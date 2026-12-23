/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ExchangeStar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.NamedChain
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.DefectTQFT.Orbifold.OrientedMoves
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.Lemmas.Duality.ConvexChart

/-!
# Realised chains keep the orientation

A named triangulation with signs is signed by a cycle of its completion when the signs make a
fundamental cycle and are the values of the cycle off the apex. An exchange changes a fundamental
cycle by a cycle in the star of the exchanged face, which bounds there; so along a chain of named
triangulations each triangulation is signed by its cycle.

## Main definitions

* `DefectTQFT.NamedTriangulation.IsSigned`: signed named triangulations.

## Main results

* `DefectTQFT.NamedTriangulation.AgreeOff.exists_signs`: signs after a change in a star.
* `DefectTQFT.NamedStep.isSigned`: the steps keep the orientation.
-/

open Finset Function AlgebraicTopology
open DefectTQFT.Away
open Canon.Stellar (baseFaces push push_push)

noncomputable section

namespace DefectTQFT

namespace NamedTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {V : Type*} {d : ℕ}

/-- A named triangulation is signed by a function on the orderings of the completion when signs
of a fundamental cycle are its values off the apex. -/
def IsSigned (o : Manifold.Orientation I W) (p : NamedTriangulation W V)
    (C : (Fin (d + 2) → Option V) → ℤ) : Prop :=
  ∃ ε : p.T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (p.T.signedChain ε) ∧
    baseCycle C = ⇑(push p.name (signedTuples p.T ε))

variable [DecidableEq V] {p q : NamedTriangulation W V}

omit [ChartedSpace H W] [IsManifold I 1 W] in
/-- The coefficient of the boundary at a simplex is the sum of the values over it. -/
theorem boundary_signedChain (p : NamedTriangulation W V) (ε : p.T.Simplex (d + 1) → ℤˣ) :
    singularChainBoundary W (d + 1) (p.T.signedChain ε) =
      ∑ t : p.T.Simplex d, Finsupp.single t.toSSet
        (∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x (p.name ∘ t.vertex))) := by
  rw [TriangulationB.singularChainBoundary_signedChain]
  refine sum_congr rfl fun t _ => congrArg _ ?_
  have h := finsum_push_signedTuples_cons (φ := p.name) (ε := ε) t 1
  simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one, comp_id] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  exact if_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ rfl rfl

omit [ChartedSpace H W] [IsManifold I 1 W] in
/-- Values `1` and `-1` on the simplices are those of signs. -/
theorem exists_signs_eq {ω : (Fin (d + 2) → V) → ℤ}
    (hmem : ∀ g, ω g ≠ 0 → Injective g ∧ univ.image g ∈ q.faces)
    (hone : ∀ g, Injective g → univ.image g ∈ q.faces → (ω g).natAbs = 1)
    (halt : ∀ g (σ : Equiv.Perm (Fin (d + 2))), ω (g ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ω g) :
    ∃ ε : q.T.Simplex (d + 1) → ℤˣ, ω = ⇑(push q.name (signedTuples q.T ε)) := by
  classical
  have himg : ∀ s : q.T.Simplex (d + 1), univ.image (q.name ∘ s.vertex) ∈ q.faces := fun s => by
    rw [← image_image, show univ.image s.vertex = s.1 from image_orderEmbOfFin_univ s.1 s.2.2]
    exact q.image_name_mem_faces s
  have hunit : ∀ s : q.T.Simplex (d + 1), IsUnit (ω (q.name ∘ s.vertex)) := fun s =>
    Int.isUnit_iff_natAbs_eq.2 (hone _ (q.name.injective.comp s.vertex.injective) (himg s))
  refine ⟨fun s => (hunit s).unit, funext fun g => ?_⟩
  by_cases hg : Injective g ∧ univ.image g ∈ q.faces
  · obtain ⟨s, π, rfl⟩ := exists_eq_comp_vertex_comp hg.1 hg.2
    rw [push_signedTuples_vertex_comp, IsUnit.unit_spec]
    exact halt (q.name ∘ s.vertex) π
  · rw [not_not.1 (mt (hmem g) hg)]
    refine Eq.symm (not_not.1 fun h0 => hg ?_)
    obtain ⟨s, π, rfl⟩ := exists_of_push_signedTuples_ne_zero h0
    refine ⟨q.name.injective.comp (s.vertex.injective.comp π.injective), ?_⟩
    rw [← comp_assoc, ← image_image, image_univ_equiv]
    exact himg s

namespace AgreeOff

variable {A Q : Finset V} (h : AgreeOff p q A Q)
include h

omit [ChartedSpace H W] [IsManifold I 1 W] in
/-- Sums over the simplices outside the stars are the same on both sides. -/
theorem sum_eq_sum {M : Type*} [AddCommMonoid M] (f : p.T.Simplex d → M) (g : q.T.Simplex d → M)
    (hf : ∀ s : p.T.Simplex d, A ⊆ s.1.image p.name → f s = 0)
    (hg : ∀ s : q.T.Simplex d, Q ⊆ s.1.image q.name → g s = 0)
    (hfg : ∀ s s', ¬A ⊆ s.1.image p.name → ¬Q ⊆ s'.1.image q.name →
      q.name ∘ s'.vertex = p.name ∘ s.vertex → s'.toSingular = s.toSingular → g s' = f s) :
    ∑ s, f s = ∑ s, g s := by
  classical
  rw [← sum_filter_of_ne (s := univ) (p := fun s : p.T.Simplex d => ¬A ⊆ s.1.image p.name)
      fun s _ hs hA => hs (hf s hA),
    ← sum_filter_of_ne (s := univ) (p := fun s : q.T.Simplex d => ¬Q ⊆ s.1.image q.name)
      fun s _ hs hQ => hs (hg s hQ)]
  refine sum_bij (fun s hs => (h.exists_simplex_eq' s (mem_filter.1 hs).2).choose)
    (fun s hs => mem_filter.2
      ⟨mem_univ _, (h.exists_simplex_eq' s (mem_filter.1 hs).2).choose_spec.1⟩)
    (fun s hs t ht e => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · have hv := (h.exists_simplex_eq' s (mem_filter.1 hs).2).choose_spec.2.1
    have hv' := (h.exists_simplex_eq' t (mem_filter.1 ht).2).choose_spec.2.1
    rw [e, hv'] at hv
    exact p.eq_of_name_comp_eq hv.symm
  · obtain ⟨s, hs, hv, -⟩ := h.exists_simplex_eq t (mem_filter.1 ht).2
    exact ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩,
      q.eq_of_name_comp_eq ((h.exists_simplex_eq' s hs).choose_spec.2.1.trans hv.symm)⟩
  · obtain ⟨hQ, hv, hT⟩ := (h.exists_simplex_eq' s (mem_filter.1 hs).2).choose_spec
    exact (hfg s _ (mem_filter.1 hs).2 hQ hv hT).symm

variable [T2Space W]

/-- **Signs after a change in a star.** Values `1` and `-1` that agree with the signs of a
fundamental cycle outside the stars and have the same boundary, none of it in the stars, are
signs of a fundamental cycle. -/
theorem exists_signs (hA0 : A.Nonempty) {o : Manifold.Orientation I W}
    {ε : p.T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε)) {ω : (Fin (d + 2) → V) → ℤ}
    (hmem : ∀ g, ω g ≠ 0 → Injective g ∧ univ.image g ∈ q.faces)
    (hone : ∀ g, Injective g → univ.image g ∈ q.faces → (ω g).natAbs = 1)
    (halt : ∀ g (σ : Equiv.Perm (Fin (d + 2))), ω (g ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ω g)
    (hag : Agree A Q (push p.name (signedTuples p.T ε)) ω)
    (hbd : ∀ f : Fin (d + 1) → V, ∑ᶠ x, ω (Fin.cons x f) =
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f))
    (hA : ∀ f : Fin (d + 1) → V, A ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0)
    (hQ : ∀ f : Fin (d + 1) → V, Q ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0) :
    ∃ ε' : q.T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (q.T.signedChain ε') ∧
      ω = ⇑(push q.name (signedTuples q.T ε')) := by
  classical
  obtain ⟨ε', he⟩ := exists_signs_eq hmem hone halt
  refine ⟨ε', ?_, he⟩
  -- the boundary is unchanged
  have hb : singularChainBoundary W (d + 1) (p.T.signedChain ε) =
      singularChainBoundary W (d + 1) (q.T.signedChain ε') := by
    rw [p.boundary_signedChain, q.boundary_signedChain]
    refine h.sum_eq_sum _ _ (fun t ht => ?_) (fun t ht => ?_) fun t t' _ _ hv hT => ?_
    · rw [hA _ (by rwa [p.image_name_vertex]), Finsupp.single_zero]
    · rw [← he, hbd, hQ _ (by rwa [q.image_name_vertex]), Finsupp.single_zero]
    · rw [show t'.toSSet = t.toSSet from congrArg _ hT, hv, ← he, hbd]
  -- the difference is carried by the star
  set T₁ : p.T.Simplex (d + 1) → singularChain W (d + 1) := fun s =>
    Finsupp.single s.toSSet (ε s : ℤ)
  set T₂ : q.T.Simplex (d + 1) → singularChain W (d + 1) := fun s =>
    Finsupp.single s.toSSet (ε' s : ℤ)
  have hcommon : ∑ s, (if A ⊆ s.1.image p.name then 0 else T₁ s) =
      ∑ s, if Q ⊆ s.1.image q.name then 0 else T₂ s := by
    refine h.sum_eq_sum _ _ (fun s hs => if_pos hs) (fun s hs => if_pos hs)
      fun s s' hAs hQs hv hT => ?_
    rw [if_neg hAs, if_neg hQs]
    simp only [T₁, T₂]
    rw [show s'.toSSet = s.toSSet from congrArg _ hT]
    refine congrArg _ ?_
    have h₂ := push_signedTuples_vertex_comp (φ := q.name) (ε := ε') s' 1
    have h₁ := push_signedTuples_vertex_comp (φ := p.name) (ε := ε) s 1
    simp only [Equiv.Perm.coe_one, comp_id, Equiv.Perm.sign_one, Units.val_one, one_mul] at h₁ h₂
    rw [← h₂, ← he, hv, hag _ (by rwa [p.image_name_vertex])
      (by rwa [← hv, q.image_name_vertex]), h₁]
  have hD : q.T.signedChain ε' - p.T.signedChain ε ∈ singularChainsIn W (p.star A) (d + 1) := by
    have e₁ : p.T.signedChain ε = (∑ s, if A ⊆ s.1.image p.name then 0 else T₁ s) +
        ∑ s, if A ⊆ s.1.image p.name then T₁ s else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp [T₁]
    have e₂ : q.T.signedChain ε' = (∑ s, if Q ⊆ s.1.image q.name then 0 else T₂ s) +
        ∑ s, if Q ⊆ s.1.image q.name then T₂ s else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp [T₂]
    rw [e₁, e₂, hcommon, add_sub_add_left_eq_sub]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun s _ => ?_)
      (Submodule.sum_mem _ fun s _ => ?_) <;> split_ifs with hs <;> try exact Submodule.zero_mem _
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
      rw [TriangulationB.Simplex.toMap_toSSet]
      exact h.mem_star s t hs
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
      rw [TriangulationB.Simplex.toMap_toSSet]
      exact p.toSingular_mem_star s t hs
  by_cases hAp : A ∈ p.faces
  · have := p.contractibleSpace_star hA0 hAp
    obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace hD
      (by rw [map_sub, hb, sub_self])
    simpa using hε.add_singularChainBoundary w hw.symm
  · -- the star is empty
    have hstar : p.star A = ∅ := Set.eq_empty_of_forall_notMem fun x => by
      rintro ⟨w, ⟨t, ⟨ht, hAt⟩, -⟩, -⟩
      exact hAp (p.isFiniteComplex_faces.mem_of_subset ht hAt)
    rw [hstar] at hD
    rw [sub_eq_zero.1 (eq_zero_of_mem_singularChainsIn_of_disjoint (Set.disjoint_empty ∅) hD hD)]
    exact hε

end AgreeOff

end NamedTriangulation

open Classical in
/-- Agreeing cycles with the same boundary are equal after an exchange. -/
theorem baseCycle_eq_of_agree {V : Type*} [DecidableEq V] {d : ℕ} {B L : Set (Finset V)}
    {ω ω' ω'' : (Fin (d + 1) → V) → ℤ} (h' : IsRelativeCycle Set.univ d L ω')
    (h'' : IsOrientation d B L ω'') {A Q : Finset V} (hA : ∀ t ∈ L, ¬A ⊆ t) (hQ : Q.Nonempty)
    (hag' : Agree A Q ω ω') (hag'' : Agree A Q ω ω'')
    (hbd : ∀ f : Fin d → V, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω'' (Fin.cons x f)) : ω' = ω'' := by
  have hδ : IsTopCycle d L fun g => ω' g + (-1) * ω'' g :=
    { mem_of_ne_zero := fun g hg => by
        by_cases h0 : ω' g = 0
        · exact h''.mem_of_ne_zero g fun e => hg (by rw [h0, e, mul_zero, add_zero])
        · exact h'.mem_of_ne_zero g h0
      finite := (h'.finite.union h''.finite).subset fun g hg => by
        by_contra hn
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hn
        exact hg (by simp [hn.1, hn.2])
      alternating := fun g σ => by rw [h'.alternating, h''.alternating]; ring
      boundary := fun f => by
        rw [finsum_add_distrib (finite_support_cons h'.finite f)
          ((finite_support_cons h''.finite f).subset fun x hx => right_ne_zero_of_mul hx),
          ← mul_finsum, hbd]
        ring }
  have h0 := (isTopCycle_zero L).eq_of_agree hδ hA hQ fun g hAg hQg => by
    rw [hag' g hAg hQg, hag'' g hAg hQg]
    simp
  funext g
  have := congrFun h0 g
  simp only [Pi.zero_apply] at this
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] [T2Space W] {V : Type*} [DecidableEq V] {G : Type*} [Group G] {d : ℕ}

open Classical in
/-- **The steps keep the orientation.** -/
theorem NamedStep.isSigned {o : Manifold.Orientation I W} {a b : NamedState W V G (d + 1)}
    (h : NamedStep a b) (ha : a.1.IsSigned o a.2.2.1) : b.1.IsSigned o b.2.2.1 := by
  obtain ⟨hpa, hpb, -, -, -, hkind⟩ := h
  obtain ⟨ε, hε, hC⟩ := ha
  rcases hkind with ⟨hmove, -, A, Q, hadm₀, he, hag, hex⟩ | ⟨h₁, -, h₂, -⟩ | ⟨π, -, h₁, -, h₂, -⟩
  · obtain ⟨hX, hs, ht, A', Q', hAQ, hadm, hoA, hoQ, he', -⟩ := id hmove
    have hmv : Move none (d + 2) a.2.1 b.2.1 := ⟨hX, A', Q', hAQ, hadm, hoA, hoQ, he'⟩
    set B : Set (Finset V) := insert ∅ (apexFaces a.2.1)
    have hbase : Pachner.IsFiniteComplex (base a.2.1) := hpa ▸ a.1.isFiniteComplex_faces
    have hBsub : B ⊆ base a.2.1 := by
      rintro t (rfl | ht)
      · exact hbase.empty_mem
      · exact hX.mem_of_subset ht (subset_insert _ _)
    have hB : Pachner.IsFiniteComplex B :=
      { empty_mem := Or.inl rfl
        mem_of_subset := fun {s t} hs hts => by
          rcases hs with rfl | hs
          · exact Or.inl (subset_empty.1 hts)
          · exact Or.inr (hX.mem_of_subset hs
              (insert_subset_insert _ (image_subset_image hts)))
        bounded := hbase.bounded.imp fun U hU t ht => hU t (hBsub ht) }
    -- the boundary is at the apex, off the exchanged face
    have hcons : ∀ f : Fin (d + 1) → V,
        univ.image (Fin.cons none (some ∘ f) : Fin (d + 2) → Option V) =
          insert none ((univ.image f).image some) := fun f => by
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    have hAnone : ∀ f : Fin (d + 1) → V, A ⊆ univ.image f → univ.image f ∉ apexFaces a.2.1 :=
      fun f hf hm => by
        have hm' := (hmv.mem_iff_of_apex_mem (mem_insert_self none _)).2 hm
        rw [he] at hm'
        exact hm'.1 ((image_subset_image hf).trans (subset_insert _ _))
    have hfin : ∀ f : Fin (d + 1) → V, univ.image f ∉ apexFaces a.2.1 →
        ∑ᶠ x, push a.1.name (signedTuples a.1.T ε) (Fin.cons x f) = 0 := fun f hf => by
      rw [← hC, finsum_baseCycle_cons hs, neg_eq_zero]
      refine not_not.1 fun hne => hf ?_
      have hm := (hs.mem_of_ne_zero _ hne).2
      rw [hcons] at hm
      exact hm
    have hor : IsOrientation (d + 1) B a.1.faces (push a.1.name (signedTuples a.1.T ε)) :=
      isOrientation_push_signedTuples fun t htB => by
        have himg : univ.image (a.1.name ∘ t.vertex) = t.1.image a.1.name := by
          rw [← image_image, show univ.image t.vertex = t.1 from
            image_orderEmbOfFin_univ t.1 t.2.2]
        have h0 := hfin (a.1.name ∘ t.vertex) fun hm => htB (Or.inr (himg ▸ hm))
        have h1 := finsum_push_signedTuples_cons (φ := a.1.name) (ε := ε) t 1
        simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one, comp_id] at h1
        exact h1 ▸ h0
    have hAB : A ∉ B := by
      rintro (hA0 | hA0)
      · exact hex.exchange.nonempty_left.ne_empty hA0
      · have hm' := (hmv.mem_iff_of_apex_mem (mem_insert_self none _)).2 hA0
        rw [he] at hm'
        exact hm'.1 (subset_insert _ _)
    obtain ⟨ω'', h'', hag'', hbd''⟩ := hor.exists_of_isExchange a.1.isFiniteComplex_faces hB
      (hpa ▸ hBsub) hex.exchange hadm₀ hAB
    have hagb : Agree A Q (push a.1.name (signedTuples a.1.T ε)) (baseCycle b.2.2.1) :=
      fun g h₁ h₂ => by
        rw [← hC]
        refine hag (some ∘ g) (fun hs' => h₁ ?_) fun hs' => h₂ ?_ <;>
        · rw [← image_image, image_subset_image_iff (Option.some_injective V)] at hs'
          exact hs'
    have hbd : ∀ f : Fin (d + 1) → V, ∑ᶠ x, baseCycle b.2.2.1 (Fin.cons x f) =
        ∑ᶠ x, push a.1.name (signedTuples a.1.T ε) (Fin.cons x f) := fun f => by
      rw [← hC, finsum_baseCycle_cons hs, finsum_baseCycle_cons ht, neg_inj]
      exact SignedMoves.eq_of_apex_mem (Relation.ReflTransGen.single hmove)
        (hcons f ▸ mem_insert_self _ _)
    have hrel := ht.isRelativeCycle_baseCycle (P := Set.univ) fun _ _ _ => Set.subset_univ _
    rw [← hpb] at hrel
    rw [← hex.faces_eq] at h''
    have heq : baseCycle b.2.2.1 = ω'' := baseCycle_eq_of_agree hrel h''
      (fun t ht' => (hex.faces_eq ▸ ht').1) hex.exchange.nonempty_right hagb hag''
      fun f => (hbd f).trans (hbd'' f).symm
    subst heq
    obtain ⟨ε', hε', he''⟩ := hex.agreeOff.exists_signs hex.exchange.nonempty_left hε
      h''.mem_of_ne_zero h''.natAbs_eq h''.alternating hagb hbd
      (fun f hf => hfin f (hAnone f hf)) fun f hf => finsum_eq_zero_of_forall_eq_zero fun x =>
        not_not.1 fun hne => hex.exchange.not_subset a.1.isFiniteComplex_faces
          (hor.mem_of_ne_zero _ hne).2 (hf.trans fun v hv => by
            obtain ⟨i, -, rfl⟩ := mem_image.1 hv
            exact mem_image.2 ⟨i.succ, mem_univ _, Fin.cons_succ _ _ _⟩)
    exact ⟨ε', hε', he''⟩
  · obtain ⟨q, t⟩ := b
    subst h₁
    exact ⟨ε, hε, by rw [show t.2.1 = _ from h₂]; exact hC⟩
  · obtain ⟨q, t⟩ := b
    subst h₁
    refine ⟨ε, hε, funext fun g => ?_⟩
    show baseCycle t.2.1 g = push (a.1.name.trans π.toEmbedding) (signedTuples a.1.T ε) g
    rw [show t.2.1 = _ from h₂]
    have e : push (a.1.name.trans π.toEmbedding) (signedTuples a.1.T ε) =
        push π (push a.1.name (signedTuples a.1.T ε)) := (push_push a.1.name π _).symm
    rw [e, show g = π ∘ (π.symm ∘ g) from funext fun i => (π.apply_symm_apply _).symm,
      Canon.Stellar.push, Finsupp.mapDomain_apply π.injective.comp_left, ← hC]
    exact congrArg a.2.2.1 (funext fun i => by simp [← Equiv.optionCongr_symm])

end DefectTQFT

end
