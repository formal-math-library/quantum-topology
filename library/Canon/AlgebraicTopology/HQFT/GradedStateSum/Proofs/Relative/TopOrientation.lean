/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Middle
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Degree
import Canon.Bridge.Proofs.Stellar.LinkedOrientation
import Canon.Lemmas.SimplicialComplex.CollaredCompletion
import Canon.Lemmas.Triangulation.Amalgam

/-!
# The tops of a cycle on a completed cone cylinder

A cycle on the completion of the cone cylinder below a common subdivision of two fillings has its
top tetrahedra as a chain on the subdivision, whose boundary lies over the bases.  If its
push-forward to the second filling is the chain of the negated signs of that filling, so is its
push-forward to the first one.

* `HQFT.StateSum.Filling.push_mapTopTop_top_eq`: the transport of the tops.
-/

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open Canon.Stellar (Label carrier carrier_nonempty baseFaces Carried verts push IsCycle IsComplex)
open scoped Manifold ContDiff

universe u v'

noncomputable section

namespace TriangulationB

/-- Negating the signs negates the chain of the positive orderings. -/
theorem orientationChain_signedOrderings_neg {X : Type u} [TopologicalSpace X]
    {T : TriangulationB X} (ε : T.Simplex 3 → ℤˣ) :
    orientationChain (T.signedOrderings fun t => -ε t) =
      -orientationChain (T.signedOrderings ε) := by
  classical
  have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have key : ∀ r : Fin 4 → Fin T.numVertices, r ∈ T.signedOrderings (fun t => -ε t) ↔
      r ∘ Equiv.swap (0 : Fin 4) 1 ∈ T.signedOrderings ε := by
    intro r
    constructor
    · rintro ⟨s, π, rfl, h⟩
      exact ⟨s, π * Equiv.swap 0 1, by rw [Equiv.Perm.coe_mul, Function.comp_assoc],
        by rw [map_mul, h, hsw]; simp⟩
    · rintro ⟨s, π, h, hπ⟩
      refine ⟨s, π * Equiv.swap 0 1, ?_, by rw [map_mul, hπ, hsw]; simp⟩
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← h, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one, Function.comp_id]
  have hinv : ∀ r : Fin 4 → Fin T.numVertices,
      (r ∘ Equiv.swap (0 : Fin 4) 1) ∘ Equiv.swap (0 : Fin 4) 1 = r := fun r =>
    funext fun i => by simp
  ext r
  rw [Finsupp.neg_apply, orientationChain_apply (Set.toFinite _),
    orientationChain_apply (Set.toFinite _), neg_sub]
  simp only [key, hinv]

end TriangulationB

namespace HQFT.StateSum

/-- A map of the top takes tuples of top vertices to such tuples. -/
theorem mapTopTop_comp_top {U V V' : Type*} (f : V → V') {m : ℕ} (s : Fin m → V) :
    (mapTopTop f ∘ fun i => ((top (s i) : CollarVertex U V) : WithTop (CollarVertex U V))) =
      fun i => ((top (f (s i)) : CollarVertex U V') : WithTop (CollarVertex U V')) :=
  rfl

/-- The tops of a pushed chain are the pushed tops. -/
theorem push_mapTopTop_apply_top {U V V' : Type*} (f : V → V') {m : ℕ}
    (Z : (Fin m → WithTop (CollarVertex U V)) →₀ ℤ)
    (hinj : Function.Injective fun (s : Fin m → V) i =>
      ((top (s i) : CollarVertex U V) : WithTop (CollarVertex U V)))
    (r : Fin m → V') :
    push (mapTopTop f) Z
        (fun i => ((top (r i) : CollarVertex U V') : WithTop (CollarVertex U V'))) =
      push f (Z.comapDomain _ hinj.injOn) r := by
  classical
  induction Z using Finsupp.induction_linear with
  | zero => simp [push]
  | add Z₁ Z₂ h₁ h₂ =>
    rw [Canon.Stellar.push_add, Finsupp.add_apply, h₁, h₂,
      Finsupp.comapDomain_add_of_injective hinj, Canon.Stellar.push_add, Finsupp.add_apply]
  | single t a =>
    by_cases ht : ∃ s : Fin m → V,
        (fun i => ((top (s i) : CollarVertex U V) : WithTop (CollarVertex U V))) = t
    · obtain ⟨s, rfl⟩ := ht
      rw [Finsupp.comapDomain_single]
      simp [push, Finsupp.single_apply, mapTopTop_comp_top, funext_iff]
    · have h0 : Finsupp.comapDomain _ (Finsupp.single t a) hinj.injOn = 0 :=
        Finsupp.ext fun s => by
          rw [Finsupp.comapDomain_apply, Finsupp.zero_apply,
            Finsupp.single_eq_of_ne fun h => ht ⟨s, h⟩]
      rw [h0]
      simp only [push, Finsupp.mapDomain_single, Finsupp.mapDomain_zero, Finsupp.zero_apply]
      refine Finsupp.single_eq_of_ne fun h => ?_
      have hc : ∀ i, ∃ v, t i = ((top v : CollarVertex U V) : WithTop (CollarVertex U V)) := by
        intro i
        have hi := congrFun h i
        simp only [Function.comp_apply] at hi
        generalize t i = q at hi ⊢
        induction q with
        | top => simp [mapTopTop] at hi
        | coe b => cases b <;> simp [mapTopTop, mapTop] at hi ⊢
      choose v hv using hc
      exact ht ⟨v, funext fun i => (hv i).symm⟩

namespace Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} {F F' : Filling W m₀ m₁}

/-- The points over a simplex of the bases lie in the boundary of the cobordism. -/
theorem mem_boundary_of_mem_closedFace (F : Filling W m₀ m₁) {σ : Finset (BaseVertex m₀ m₁)}
    (hσ : σ ∈ (baseUnion m₀ m₁).faces) (y : F.T.complex.stdRealization)
    (hy : (y : Fin F.T.numVertices → ℝ) ∈ closedFace (σ.image F.baseMap)) :
    F.T.toHomeomorph y ∈ (𝓡∂ 3).boundary W.W := by
  rw [← W.range_union]
  rcases hσ with hσ | hσ <;> obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 hσ <;>
    rw [Finset.image_image] at hy
  · have h := (TriangulationB.comp_mem_closedFace_image F.injective₀ hy).1
    exact Or.inl ⟨_, (F.apply₀ ⟨_, closedFace_subset_realization _ hs h⟩ y fun _ => rfl).symm⟩
  · have h := (TriangulationB.comp_mem_closedFace_image F.injective₁ hy).1
    exact Or.inr ⟨_, (F.apply₁ ⟨_, closedFace_subset_realization _ hs h⟩ y fun _ => rfl).symm⟩

variable {c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)}
  {g : Canon.PLHomeomorph F.T.complex F'.T.complex}
  {A : Set (Finset (Label (Fin F.T.numVertices)))}
  {e : Label (Fin F.T.numVertices) → Label (Fin F'.T.numVertices)}
  {p : Label (Fin F.T.numVertices) → Fin F.T.numVertices → ℝ}

/-- **The orientation of the tops.**  A cycle on the completion below a common subdivision whose
tops go to the chain of the negated signs of the second filling has its tops go to that of the
first one. -/
theorem push_mapTopTop_top_eq
    (hH : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
      ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
      (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W))
    (hc : ∀ y, (c y : Fin F'.T.numVertices → ℝ) = g.toFun y)
    (hA : Carried carrier (baseFaces F.T.complex) A)
    (hA' : Carried carrier (baseFaces F'.T.complex) (Finset.image e '' A))
    (hcx : IsComplex A)
    (hpos : ∀ x ∈ verts A, p x ∈ Canon.closedSimplex (carrier x) ∧
      g.toFun (p x) ∈ Canon.closedSimplex (carrier (e x)))
    (hsupp : ∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
      ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0)
    (haff : ∀ s ∈ A, ∀ a : Label (Fin F.T.numVertices) → ℝ, (∀ x ∈ s, 0 ≤ a x) →
      ∑ x ∈ s, a x = 1 → g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x))
    {π : Label (Fin F.T.numVertices) → Fin F.T.numVertices} (hπ : ∀ x, π x ∈ carrier x)
    {π' : Label (Fin F'.T.numVertices) → Fin F'.T.numVertices} (hπ' : ∀ x, π' x ∈ carrier x)
    {Z : (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices)))) →₀ ℤ}
    (hZ : IsCycle
      (collaredCompletion (baseUnion m₀ m₁) (generated A) carrier F.baseMap).faces Z)
    (hψ : ∀ s : Fin 4 → Fin F'.T.numVertices,
      push (mapTopTop fun y => π' (e y)) Z
          (fun i => ((top (s i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) =
        orientationChain (F'.T.signedOrderings fun t => -F'.sign t) s)
    (s : Fin 4 → Fin F.T.numVertices) :
    push (mapTopTop π) Z
        (fun i => ((top (s i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) =
      orientationChain (F.T.signedOrderings fun t => -F.sign t) s := by
  classical
  have : IsManifold (𝓡∂ 3) 1 W.W := IsManifold.of_le (n := ∞) (by simp)
  let N := collaredCompletion (baseUnion m₀ m₁) (generated A) carrier F.baseMap
  let up : ∀ {m : ℕ}, (Fin m → Label (Fin F.T.numVertices)) →
      Fin m → WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices))) :=
    fun t i => ((top (t i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)
  have hup : ∀ m, Function.Injective (up (m := m)) := fun m t t' h =>
    funext fun i => top_injective (WithTop.coe_injective (congrFun h i))
  let z := Z.comapDomain up (hup 4).injOn
  have hsupp' : ∀ {t}, t ∈ (-z).support → Function.Injective t ∧ Finset.univ.image t ∈ A := by
    intro t ht
    rw [Finsupp.support_neg, Finsupp.mem_support_iff, Finsupp.comapDomain_apply,
      ← Finsupp.mem_support_iff] at ht
    refine ⟨fun i j hij => hZ.injective_of_mem_support ht (by simp [up, hij]), ?_⟩
    have hN : Finset.univ.image (up t) ∈ N.faces := hZ.image_mem _ ht
    rw [show Finset.univ.image (up t) = ((Finset.univ.image t).image top).image
        ((↑) : CollarVertex (BaseVertex m₀ m₁) _ → WithTop _) by
      simp only [Finset.image_image]; rfl] at hN
    have hC := mem_collaredCompletion_image.1 hN
    have htop : topPart ((Finset.univ.image t).image top :
        Finset (CollarVertex (BaseVertex m₀ m₁) _)) = Finset.univ.image t :=
      topPart_eq_of_forall fun v => by simp
    have h := (mem_collared.1 hC).2.1
    rw [htop] at h
    exact ((mem_generated hcx).1
      (h.resolve_left (Finset.univ_nonempty.image t).ne_empty)).2
  have hmem : ∀ {t}, t ∈ (-z).support → ∀ i, t i ∈ verts A := fun ht i =>
    ⟨_, (hsupp' ht).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have halt : ∀ i j : Fin 4, i ≠ j → (-z).mapDomain (· ∘ Equiv.swap i j) = -(-z) := by
    intro i j hij
    refine Finsupp.ext fun t => ?_
    have hinv : Function.Injective fun r : Fin 4 → Label (Fin F.T.numVertices) =>
        r ∘ Equiv.swap i j := (Equiv.swap i j).surjective.injective_comp_right
    conv_lhs => rw [show t = (t ∘ Equiv.swap i j) ∘ Equiv.swap i j from
      funext fun k => by simp]
    rw [Finsupp.mapDomain_apply hinv]
    simp only [z, Finsupp.neg_apply, Finsupp.comapDomain_apply]
    rw [show up (t ∘ Equiv.swap i j) = up t ∘ Equiv.swap i j from rfl, hZ.apply_swap hij]
  have hbd : ∀ r ∈ ((-z).mapDomain Fin.tail).support, ∃ σ ∈ (baseUnion m₀ m₁).faces,
      ∀ i, r i ∈ verts A ∧ carrier (r i) ⊆ σ.image F.baseMap ∧
        carrier (e (r i)) ⊆ σ.image F'.baseMap := by
    intro r hr
    let R := Z - z.mapDomain up
    have hR : (R.mapDomain Fin.tail) (up r) = ((-z).mapDomain Fin.tail) r := by
      have hneg : ((-z).mapDomain Fin.tail) = -(z.mapDomain Fin.tail) :=
        map_neg (Finsupp.mapDomain.addMonoidHom _) z
      rw [Finsupp.mapDomain_sub, hZ.mapDomain_tail, zero_sub, hneg, ← Finsupp.mapDomain_comp,
        show Fin.tail ∘ up (m := 4) = up (m := 3) ∘ Fin.tail from rfl, Finsupp.mapDomain_comp,
        Finsupp.neg_apply, Finsupp.neg_apply, Finsupp.mapDomain_apply (hup 3)]
    rw [Finsupp.mem_support_iff, ← hR, ← Finsupp.mem_support_iff] at hr
    obtain ⟨t, ht, htr⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    have hrange : ∀ q, t ≠ up q := fun q hq => by
      refine Finsupp.mem_support_iff.1 ht ?_
      rw [hq, Finsupp.sub_apply, Finsupp.mapDomain_apply (hup 4), Finsupp.comapDomain_apply,
        sub_self]
    have htZ : t ∈ Z.support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.mapDomain_of_notMem_range z t
        fun ⟨q, hq⟩ => hrange q hq.symm, sub_zero] at ht
      exact Finsupp.mem_support_iff.2 ht
    have htail : ∀ i : Fin 3, t i.succ = up r i := fun i => congrFun htr i
    have hN : Finset.univ.image t ∈ N.faces := hZ.image_mem _ htZ
    have htmem : ∀ i, t i ∈ Finset.univ.image t := fun i =>
      Finset.mem_image_of_mem t (Finset.mem_univ i)
    have hne : t 0 ≠ ⊤ := fun h0 => by
      obtain ⟨b, -, hsub⟩ := exists_of_top_mem hN (h0 ▸ htmem 0)
      have := hsub (htail 0 ▸ htmem (0 : Fin 3).succ)
      simp [up] at this
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
    let f : Fin 4 → CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices)) :=
      Fin.cons a fun i => top (r i)
    have hf : t = fun i => (f i : WithTop _) := by
      funext i
      cases i using Fin.cases with
      | zero => exact ha.symm
      | succ i => exact htail i
    rw [show Finset.univ.image t = (Finset.univ.image f).image
        ((↑) : CollarVertex (BaseVertex m₀ m₁) _ → WithTop _) by
      rw [Finset.image_image, hf]; rfl] at hN
    obtain ⟨-, htopA, hcond⟩ := mem_collared.1 (mem_collaredCompletion_image.1 hN)
    have hri : ∀ i, r i ∈ topPart (Finset.univ.image f) := fun i =>
      mem_topPart.2 (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, by simp [f]⟩)
    have hA₁ : topPart (Finset.univ.image f) ∈ A :=
      ((mem_generated hcx).1 (htopA.resolve_left (Finset.ne_empty_of_mem (hri 0)))).2
    have ha' : a ∈ Finset.univ.image f :=
      Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [f]⟩
    obtain ⟨σ, hσ, hsub⟩ : ∃ σ ∈ (baseUnion m₀ m₁).faces,
        (topPart (Finset.univ.image f)).biUnion carrier ⊆ σ.image F.baseMap := by
      rcases a with v | u | σ
      · refine absurd ?_ (hrange (Fin.cons v r))
        rw [hf]
        funext i
        cases i using Fin.cases <;> simp [f, up]
      · rcases hcond with ⟨hb, -⟩ | ⟨-, hb, -, -⟩
        · exact absurd hb (Finset.ne_empty_of_mem (mem_bottomPart.2 ha'))
        · exact absurd ⟨_, hri 0⟩
            (hb.resolve_left (Finset.ne_empty_of_mem (mem_bottomPart.2 ha'))).1
      · rcases hcond with ⟨-, hC⟩ | ⟨hC, -, -, hle⟩
        · exact absurd hC (Finset.ne_empty_of_mem (mem_centrePart.2 ha'))
        · exact ⟨σ.1, (hC σ (mem_centrePart.2 ha')).1, (hle σ (mem_centrePart.2 ha')).2⟩
    have hsub' := (biUnion_carrier_subset_iff hH hc hA hpos hsupp hA₁ hσ).2 hsub
    refine ⟨σ, hσ, fun i => ⟨⟨_, hA₁, hri i⟩,
      (Finset.subset_biUnion_of_mem carrier (hri i)).trans hsub,
      (Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem e (hri i))).trans hsub'⟩⟩
  have hface : ∀ {t}, t ∈ (-z).support → ∀ i,
      carrier (t i) ⊆ (Finset.univ.image t).biUnion carrier := fun _ i =>
    Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hface' : ∀ {t}, t ∈ (-z).support → ∀ i,
      carrier (e (t i)) ⊆ ((Finset.univ.image t).image e).biUnion carrier := fun _ i =>
    Finset.subset_biUnion_of_mem carrier
      (Finset.mem_image_of_mem e (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hpush : ∀ {N' : ℕ} (f : Label (Fin F.T.numVertices) → Fin N') (r : Fin 4 → Fin N'),
      push (mapTopTop f) Z
          (fun i => ((top (r i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) =
        -push f (-z) r := fun f r => by
    rw [push_mapTopTop_apply_top f Z (hup 4) r,
      show push f (-z) = -push f z from map_neg (Finsupp.mapDomain.addMonoidHom _) z,
      Finsupp.neg_apply, neg_neg]
  rw [hpush, TriangulationB.orientationChain_signedOrderings_neg, Finsupp.neg_apply, neg_inj]
  refine DFunLike.congr_fun (TriangulationB.push_eq_orientationChain_of_homotopicRel
    (T := F.T) (T' := F'.T) (ψ := fun y => π' (e y)) (p := p) (q := fun y => g.toFun (p y))
    F.isFundamentalCycle F'.isFundamentalCycle halt
    (fun t ht => ⟨(Finset.univ.image t).biUnion carrier,
      (Set.mem_insert_iff.1 (hA _ (hsupp' ht).2)).resolve_left
        ((carrier_nonempty (t 0)).mono (hface ht 0)).ne_empty,
      fun i => ⟨hface ht i (hπ _), closedFace_mono (hface ht i) (hpos _ (hmem ht i)).1⟩⟩)
    (fun t ht => ⟨((Finset.univ.image t).image e).biUnion carrier,
      (Set.mem_insert_iff.1 (hA' _ ⟨_, (hsupp' ht).2, rfl⟩)).resolve_left
        ((carrier_nonempty (e (t 0))).mono (hface' ht 0)).ne_empty,
      fun i => ⟨hface' ht i (hπ' _), closedFace_mono (hface' ht i) (hpos _ (hmem ht i)).2⟩⟩)
    (fun r hr => ?_) (fun r hr => ?_) c (fun t ht w y hy => ?_) hH ?_) s
  · obtain ⟨σ, hσ, hσr⟩ := hbd r hr
    exact ⟨_, fun y hy => F.mem_boundary_of_mem_closedFace hσ y hy, fun i =>
      ⟨(hσr i).2.1 (hπ _), closedFace_mono (hσr i).2.1 (hpos _ (hσr i).1).1⟩⟩
  · obtain ⟨σ, hσ, hσr⟩ := hbd r hr
    exact ⟨_, fun y hy => F'.mem_boundary_of_mem_closedFace hσ y hy, fun i =>
      ⟨(hσr i).2.2 (hπ' _), closedFace_mono (hσr i).2.2 (hpos _ (hσr i).1).2⟩⟩
  · obtain ⟨hi, hs⟩ := hsupp' ht
    have hw : ∀ i, Function.extend t (⇑w) 0 (t i) = w i := fun i => hi.extend_apply _ _ i
    have hsum : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        (f : Label (Fin F.T.numVertices) → E),
        ∑ v ∈ Finset.univ.image t, Function.extend t (⇑w) 0 v • f v = ∑ i, w i • f (t i) :=
      fun f => by
        rw [Finset.sum_image fun i _ j _ h => hi h]
        exact Finset.sum_congr rfl fun i _ => by rw [hw]
    have h0 : ∀ v ∈ Finset.univ.image t, 0 ≤ Function.extend t (⇑w) 0 v := fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact (hw i).symm ▸ w.2.1 i
    have h1 : ∑ v ∈ Finset.univ.image t, Function.extend t (⇑w) 0 v = 1 := by
      rw [Finset.sum_image fun i _ j _ h => hi h]
      simp only [hw]
      exact w.2.2
    rw [hc, hy, ← hsum p, haff _ hs _ h0 h1, hsum]
  · refine Finsupp.ext fun r => ?_
    have h := hψ r
    rw [hpush, TriangulationB.orientationChain_signedOrderings_neg, Finsupp.neg_apply,
      neg_inj] at h
    exact h

end Filling

end HQFT.StateSum

end
