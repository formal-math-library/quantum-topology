/-
Finite unions of smooth regular arcs meeting in finitely many points.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Arc unions

An arc union is a finite set together with finitely many smooth arcs, regular inside, which
double back or meet at finitely many parameters only.  The class is closed under unions with
finite intersection and under regular maps identifying finitely many points, and an arc union is
a graph: finitely many vertices and embedded open arcs between them, pairwise disjoint.

## Main definitions and results

* `DiscEmbedding.IsArcUnion J A`: the predicate.
* `DiscEmbedding.IsArcUnion.union`, `.biUnion`, `.image`: closure properties.
* `DiscEmbedding.isArcUnion_image_Icc`, `DiscEmbedding.isArcUnion_segment`: examples.
* `DiscEmbedding.IsArcUnion.exists_graph`: vertices and edges.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A finite set with finitely many smooth arcs, regular inside, having their whole image on
`[0, 1]`, only finitely many parameters of which share their point with another one. -/
def IsArcUnion (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (A : Set M) : Prop :=
  ∃ (V : Set M) (n : ℕ) (γ : Fin n → ℝ → M), V.Finite ∧
    (∀ k, ContMDiff 𝓘(ℝ) J ∞ (γ k)) ∧
    (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) J (γ k) s)) ∧
    (∀ k s, γ k s ∈ γ k '' Icc 0 1) ∧
    {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ p' : Fin n × ℝ, p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2}.Finite ∧
    A = V ∪ ⋃ k, γ k '' Icc 0 1

/-- A reparametrisation of `[0, 1]` which stops at the ends. -/
private def clock (t : ℝ) : ℝ := (1 - Real.cos (Real.pi * t)) / 2

private theorem clock_mem (t : ℝ) : clock t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) zero_le_two,
    (div_le_one two_pos).2 (by linarith [Real.neg_one_le_cos (Real.pi * t)])⟩

private theorem contDiff_clock : ContDiff ℝ ∞ clock :=
  (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2

private theorem strictMonoOn_clock : StrictMonoOn clock (Icc 0 1) := fun x hx y hy hxy => by
  have := Real.strictAntiOn_cos (a := Real.pi * x) (b := Real.pi * y)
    ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
    ⟨mul_nonneg Real.pi_pos.le hy.1, mul_le_of_le_one_right Real.pi_pos.le hy.2⟩
    (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  unfold clock
  linarith

private theorem clock_zero : clock 0 = 0 := by simp [clock]

private theorem clock_one : clock 1 = 1 := by norm_num [clock]

private theorem clock_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : clock t ∈ Ioo (0 : ℝ) 1 :=
  ⟨clock_zero ▸ strictMonoOn_clock (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
    clock_one ▸ strictMonoOn_clock (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩

private theorem exists_clock_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, clock t = y :=
  intermediate_value_Icc zero_le_one contDiff_clock.continuous.continuousOn
    (by rwa [clock_zero, clock_one])

private theorem hasDerivAt_clock (t : ℝ) :
    HasDerivAt clock (Real.pi * Real.sin (Real.pi * t) / 2) t := by
  refine (((((hasDerivAt_id t).const_mul Real.pi).cos).const_sub 1).div_const 2).congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

/-- An affine piece of an arc, run by `clock`. -/
private def piece (a b : ℝ) (t : ℝ) : ℝ := a + clock t * (b - a)

private theorem piece_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : piece a b t ∈ Icc a b := by
  have := clock_mem t
  constructor <;> unfold piece <;> nlinarith [this.1, this.2]

private theorem piece_mem_Ioo {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    piece a b t ∈ Ioo a b := by
  have := clock_mem_Ioo ht
  constructor <;> unfold piece <;> nlinarith [this.1, this.2]

private theorem injOn_piece {a b : ℝ} (hab : a < b) : InjOn (piece a b) (Icc 0 1) :=
  fun _ hx _ hy h => strictMonoOn_clock.injOn hx hy
    (mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel h))

private theorem surjOn_piece {a b : ℝ} (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, piece a b t = y := by
  obtain ⟨t, ht, he⟩ := exists_clock_eq (y := (y - a) / (b - a))
    ⟨div_nonneg (by linarith [hy.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
  exact ⟨t, ht, by rw [piece, he, div_mul_cancel₀ _ (by linarith), add_sub_cancel]⟩

private theorem injective_mfderiv_comp_piece {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (hreg : ∀ s ∈ Ioo a b, Injective (mfderiv 𝓘(ℝ) J γ s))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ) J (fun u => γ (piece a b u)) t) := by
  have hd : HasDerivAt (piece a b) (Real.pi * Real.sin (Real.pi * t) / 2 * (b - a)) t :=
    ((hasDerivAt_clock t).mul_const (b - a)).const_add a
  have hne : Real.pi * Real.sin (Real.pi * t) / 2 * (b - a) ≠ 0 := by
    have : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (mul_lt_of_lt_one_right Real.pi_pos ht.2)
    exact (mul_pos (by positivity) (sub_pos.2 hab)).ne'
  change Injective (mfderiv 𝓘(ℝ) J (γ ∘ piece a b) t)
  rw [mfderiv_comp t (hγ.mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  refine (hreg _ (piece_mem_Ioo hab ht)).comp ?_
  exact mul_left_injective₀ (M₀ := ℝ) hne

private theorem contMDiff_comp_piece {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (a b : ℝ) :
    ContMDiff 𝓘(ℝ) J ∞ fun u => γ (piece a b u) :=
  hγ.comp ((contDiff_const.add (contDiff_clock.mul contDiff_const)).contMDiff)

namespace IsArcUnion

variable {A B : Set M}

/-- A finite set is an arc union. -/
theorem of_finite {V : Set M} (hV : V.Finite) : IsArcUnion J V :=
  ⟨V, 0, fun _ _ => Fin.elim0 ‹_›, hV, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    (finite_empty).subset fun p _ => p.1.elim0, by simp⟩

/-- An arc union is compact. -/
theorem isCompact (h : IsArcUnion J A) : IsCompact A := by
  obtain ⟨V, n, γ, hV, hγ, -, -, -, rfl⟩ := h
  exact hV.isCompact.union (isCompact_iUnion fun k => isCompact_Icc.image (hγ k).continuous)

omit [TopologicalSpace M] in
private theorem finite_fibre {n : ℕ} {γ : Fin n → ℝ → M}
    (hfin : {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ p' : Fin n × ℝ, p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2}.Finite)
    (y : M) : {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 p.2 = y}.Finite := by
  rcases (({p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 p.2 = y}) \
    {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ p' : Fin n × ℝ,
      p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2}).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact hfin.subset (sdiff_eq_empty.1 he)
  · refine (finite_singleton p).subset fun p' hp' => by_contra fun hne => hp.2 ?_
    exact ⟨hp.1.1, p', hp'.1, hne, hp'.2.trans hp.1.2.symm⟩

omit [TopologicalSpace M] in
private theorem finite_preimage {n : ℕ} {γ : Fin n → ℝ → M}
    (hfin : {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ p' : Fin n × ℝ, p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2}.Finite)
    {S : Set M} (hS : S.Finite) :
    {p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 p.2 ∈ S}.Finite :=
  (hS.biUnion fun y _ => finite_fibre hfin y).subset fun _ hp =>
    mem_iUnion₂.2 ⟨_, hp.2, hp.1, rfl⟩

/-- Two arc unions meeting in finitely many points make an arc union. -/
theorem union (hA : IsArcUnion J A) (hB : IsArcUnion J B) (hAB : (A ∩ B).Finite) :
    IsArcUnion J (A ∪ B) := by
  obtain ⟨V, n, γ, hV, hγ, hreg, hran, hfin, rfl⟩ := hA
  obtain ⟨W, m, δ, hW, hδ, hreg', hran', hfin', rfl⟩ := hB
  set η : Fin (n + m) → ℝ → M := fun k => Sum.elim γ δ (finSumFinEquiv.symm k) with hη
  set bad : Set ((Fin n ⊕ Fin m) × ℝ) :=
    (fun p : Fin n × ℝ => (Sum.inl p.1, p.2)) ''
      ({p : Fin n × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧
        ∃ p' : Fin n × ℝ, p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2} ∪
        {p | p.2 ∈ Icc (0 : ℝ) 1 ∧
          γ p.1 p.2 ∈ (V ∪ ⋃ k, γ k '' Icc 0 1) ∩ (W ∪ ⋃ k, δ k '' Icc 0 1)}) ∪
    (fun p : Fin m × ℝ => (Sum.inr p.1, p.2)) ''
      ({p : Fin m × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧
        ∃ p' : Fin m × ℝ, p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ δ p'.1 p'.2 = δ p.1 p.2} ∪
        {p | p.2 ∈ Icc (0 : ℝ) 1 ∧
          δ p.1 p.2 ∈ (V ∪ ⋃ k, γ k '' Icc 0 1) ∩ (W ∪ ⋃ k, δ k '' Icc 0 1)}) with hbad
  have hbadfin : bad.Finite := ((hfin.union (finite_preimage hfin hAB)).image _).union
    ((hfin'.union (finite_preimage hfin' hAB)).image _)
  have hU : (⋃ k, η k '' Icc (0 : ℝ) 1) =
      (⋃ k, γ k '' Icc (0 : ℝ) 1) ∪ ⋃ k, δ k '' Icc (0 : ℝ) 1 := by
    rw [hη, finSumFinEquiv.symm.surjective.iUnion_comp
      fun k => Sum.elim γ δ k '' Icc (0 : ℝ) 1, iUnion_sum]
    simp
  refine ⟨V ∪ W, n + m, η, hV.union hW, fun k => ?_, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · simp only [hη]
    rcases finSumFinEquiv.symm k with a | b
    exacts [hγ a, hδ b]
  · change ∀ s ∈ Ioo (0 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ) J (Sum.elim γ δ (finSumFinEquiv.symm k)) s)
    rcases finSumFinEquiv.symm k with a | b
    exacts [hreg a, hreg' b]
  · simp only [hη]
    rcases finSumFinEquiv.symm k with a | b
    exacts [hran a, hran' b]
  · refine (hbadfin.image fun p => (finSumFinEquiv p.1, p.2)).subset ?_
    rintro ⟨k, s⟩ ⟨hs, ⟨k', s'⟩, hs', hne, he⟩
    refine ⟨(finSumFinEquiv.symm k, s), ?_, by simp⟩
    have hne' : (finSumFinEquiv.symm k', s') ≠ (finSumFinEquiv.symm k, s) := fun h =>
      hne (by simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h; simp [h])
    simp only [hη] at he
    revert he hne'
    generalize finSumFinEquiv.symm k = a
    generalize finSumFinEquiv.symm k' = a'
    intro hne' he
    rcases a with a | a <;> rcases a' with a' | a' <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · exact Or.inl ⟨(a, s), Or.inl ⟨hs, (a', s'), hs', fun h => hne' (by simp_all), he⟩, rfl⟩
    · exact Or.inl ⟨(a, s), Or.inr ⟨hs, Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hs⟩),
        he ▸ Or.inr (mem_iUnion.2 ⟨a', mem_image_of_mem _ hs'⟩)⟩, rfl⟩
    · exact Or.inr ⟨(a, s), Or.inr ⟨hs, he ▸ Or.inr (mem_iUnion.2 ⟨a', mem_image_of_mem _ hs'⟩),
        Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hs⟩)⟩, rfl⟩
    · exact Or.inr ⟨(a, s), Or.inl ⟨hs, (a', s'), hs', fun h => hne' (by simp_all), he⟩, rfl⟩
  · rw [hU, union_union_union_comm]

/-- Finitely many arc unions meeting pairwise in finitely many points make an arc union. -/
theorem biUnion {ι : Type*} (s : Finset ι) {A : ι → Set M} (h : ∀ i ∈ s, IsArcUnion J (A i))
    (hfin : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).Finite) :
    IsArcUnion J (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using of_finite (J := J) (finite_empty (α := M))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine (h a (Finset.mem_insert_self a s)).union
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) fun i hi j hj =>
        hfin i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) ?_
    rw [inter_iUnion₂]
    exact s.finite_toSet.biUnion fun i hi => hfin a (Finset.mem_insert_self a s) i
      (Finset.mem_insert_of_mem hi) fun he => ha (he ▸ hi)

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J' : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {q : M → N}

/-- A regular map which identifies only finitely many points of an arc union carries it to an
arc union. -/
theorem image (h : IsArcUnion J A) (hq : ∀ x ∈ A, ContMDiffAt J J' ∞ q x)
    (hreg : ∀ x ∈ A, Injective (mfderiv J J' q x))
    (hfinq : {x | x ∈ A ∧ ∃ y ∈ A, y ≠ x ∧ q y = q x}.Finite) : IsArcUnion J' (q '' A) := by
  obtain ⟨V, n, γ, hV, hγ, hγr, hran, hfin, rfl⟩ := h
  have hmem : ∀ k s, γ k s ∈ V ∪ ⋃ k, γ k '' Icc (0 : ℝ) 1 := fun k s =>
    Or.inr (mem_iUnion.2 ⟨k, hran k s⟩)
  refine ⟨q '' V, n, fun k => q ∘ γ k, hV.image q,
    fun k s => (hq _ (hmem k s)).comp s (hγ k s), fun k s hs => ?_, fun k s => ?_, ?_, ?_⟩
  · rw [mfderiv_comp s ((hq _ (hmem k s)).mdifferentiableAt (by simp))
      ((hγ k).mdifferentiableAt (by simp))]
    exact (hreg _ (hmem k s)).comp (hγr k s hs)
  · obtain ⟨u, hu, hue⟩ := hran k s
    exact ⟨u, hu, congrArg q hue⟩
  · refine (hfin.union (finite_preimage hfin hfinq)).subset ?_
    rintro ⟨k, s⟩ ⟨hs, ⟨k', s'⟩, hs', hne, he⟩
    by_cases heq : γ k' s' = γ k s
    · exact Or.inl ⟨hs, (k', s'), hs', hne, heq⟩
    · exact Or.inr ⟨hs, hmem k s, γ k' s', hmem k' s', heq, he⟩
  · simp only [image_union, image_iUnion, image_comp]

/-- An arc union is a graph: finitely many vertices, and finitely many arcs between them which
are embedded and regular inside and meet everything only at their ends. -/
theorem exists_graph (h : IsArcUnion J A) :
    ∃ (V : Set M) (n : ℕ) (γ : Fin n → ℝ → M), V.Finite ∧
      (∀ k, ContMDiff 𝓘(ℝ) J ∞ (γ k)) ∧
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) J (γ k) s)) ∧
      (∀ k, γ k 0 ∈ V ∧ γ k 1 ∈ V) ∧ (∀ k, Disjoint (γ k '' Ioo 0 1) V) ∧
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ k s = γ k s' → s = s') ∧
      (Pairwise fun k l => Disjoint (γ k '' Ioo 0 1) (γ l '' Icc 0 1)) ∧
      A = V ∪ ⋃ k, γ k '' Icc 0 1 := by
  classical
  obtain ⟨V, n, γ, hV, hγ, hreg, hran, hfin, rfl⟩ := h
  -- the special parameters, as a set containing the ends
  set Sp : Set (Fin n × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ p' : Fin n × ℝ,
      p'.2 ∈ Icc (0 : ℝ) 1 ∧ p' ≠ p ∧ γ p'.1 p'.2 = γ p.1 p.2} ∪
    {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ γ p.1 p.2 ∈ V} ∪ (univ ×ˢ {0, 1}) with hSp
  have hSpfin : Sp.Finite := (hfin.union (finite_preimage hfin hV)).union
    (finite_univ.prod (toFinite _))
  have hSpI : ∀ p ∈ Sp, p.2 ∈ Icc (0 : ℝ) 1 := by
    rintro p ((hp | hp) | ⟨-, hp | hp⟩)
    · exact hp.1
    · exact hp.1
    · exact hp.symm ▸ left_mem_Icc.2 zero_le_one
    · rw [mem_singleton_iff] at hp
      rw [hp]
      exact right_mem_Icc.2 zero_le_one
  -- consecutive special parameters
  set E : Set (Fin n × ℝ × ℝ) := {e | (e.1, e.2.1) ∈ Sp ∧ (e.1, e.2.2) ∈ Sp ∧ e.2.1 < e.2.2 ∧
    ∀ u ∈ Ioo e.2.1 e.2.2, (e.1, u) ∉ Sp} with hE
  have hEfin : E.Finite := by
    refine ((hSpfin.prod hSpfin).image fun pp => (pp.1.1, pp.1.2, pp.2.2)).subset ?_
    rintro ⟨k, a, b⟩ ⟨ha, hb, -, -⟩
    exact ⟨((k, a), (k, b)), ⟨ha, hb⟩, rfl⟩
  obtain ⟨m, e, he, hEe⟩ : ∃ (m : ℕ) (e : Fin m → Fin n × ℝ × ℝ),
      Injective e ∧ range e = E := by
    refine ⟨_, fun l => (hEfin.toFinset.equivFin.symm l : Fin n × ℝ × ℝ),
      Subtype.val_injective.comp (Equiv.injective _), ?_⟩
    change range (Subtype.val ∘ hEfin.toFinset.equivFin.symm) = E
    rw [EquivLike.range_comp, Subtype.range_coe_subtype]
    ext x
    exact hEfin.mem_toFinset
  have hEk : ∀ l, e l ∈ E := fun l => hEe ▸ mem_range_self l
  set W : Set M := V ∪ (fun p : Fin n × ℝ => γ p.1 p.2) '' Sp with hW
  set δ : Fin m → ℝ → M := fun l u => γ (e l).1 (piece (e l).2.1 (e l).2.2 u) with hδ
  have hpiece : ∀ l, ∀ u ∈ Ioo (0 : ℝ) 1, ((e l).1, piece (e l).2.1 (e l).2.2 u) ∉ Sp ∧
      piece (e l).2.1 (e l).2.2 u ∈ Icc (0 : ℝ) 1 := fun l u hu => by
    obtain ⟨ha, hb, hlt, hno⟩ := hEk l
    exact ⟨hno _ (piece_mem_Ioo hlt hu), (Icc_subset_Icc (hSpI _ ha).1 (hSpI _ hb).2)
      (piece_mem hlt.le u)⟩
  -- an inner point is passed once
  have huniq : ∀ l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ p : Fin n × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      γ p.1 p.2 = δ l u → p = ((e l).1, piece (e l).2.1 (e l).2.2 u) := fun l u hu p hp hpe =>
    by_contra fun hne => (hpiece l u hu).1 (Or.inl (Or.inl ⟨(hpiece l u hu).2, p, hp, hne, hpe⟩))
  refine ⟨W, m, δ, hV.union (hSpfin.image _), fun l => contMDiff_comp_piece (hγ _) _ _,
    fun l u hu => ?_, fun l => ?_, fun l => ?_, fun l u hu u' hu' heq => ?_, fun l l' hne => ?_, ?_⟩
  · refine injective_mfderiv_comp_piece (hEk l).2.2.1 (hγ _) (fun s hs => hreg _ s ?_) hu
    exact Ioo_subset_Ioo (hSpI _ (hEk l).1).1 (hSpI _ (hEk l).2.1).2 hs
  · refine ⟨Or.inr ⟨_, (hEk l).1, ?_⟩, Or.inr ⟨_, (hEk l).2.1, ?_⟩⟩
    · simp [hδ, piece, clock_zero]
    · simp [hδ, piece, clock_one]
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ (hmem | ⟨p, hp, hpe⟩)
    · exact (hpiece l u hu).1 (Or.inl (Or.inr ⟨(hpiece l u hu).2, hmem⟩))
    · exact (hpiece l u hu).1 (huniq l u hu p (hSpI p hp) hpe ▸ hp)
  · obtain ⟨ha, hb, hlt, -⟩ := hEk l
    have := huniq l u hu ((e l).1, piece (e l).2.1 (e l).2.2 u')
      ((Icc_subset_Icc (hSpI _ ha).1 (hSpI _ hb).2) (piece_mem hlt.le u')) heq.symm
    exact injOn_piece hlt (Ioo_subset_Icc_self hu) hu' (Prod.ext_iff.1 this).2.symm
  · change Disjoint _ _
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', heq⟩
    obtain ⟨ha', hb', hlt', hno'⟩ := hEk l'
    obtain ⟨ha, hb, hlt, hno⟩ := hEk l
    have := huniq l u hu ((e l').1, piece (e l').2.1 (e l').2.2 u')
      ((Icc_subset_Icc (hSpI _ ha').1 (hSpI _ hb').2) (piece_mem hlt'.le u')) heq
    obtain ⟨hk, hp⟩ := Prod.ext_iff.1 this
    dsimp only at hk hp
    have hin := piece_mem_Ioo hlt hu
    have hin' := piece_mem hlt'.le u'
    rw [hp] at hin'
    refine hne (he (Prod.ext hk.symm (Prod.ext ?_ ?_)))
    · refine le_antisymm (le_of_not_gt fun h => hno' _ ⟨h, ?_⟩ (hk ▸ ha))
        (le_of_not_gt fun h => hno _ ⟨h, ?_⟩ (hk ▸ ha'))
      · linarith [hin.1, hin'.2]
      · linarith [hin.2, hin'.1]
    · refine le_antisymm (le_of_not_gt fun h => hno _ ⟨?_, h⟩ (hk ▸ hb'))
        (le_of_not_gt fun h => hno' _ ⟨?_, h⟩ (hk ▸ hb))
      · linarith [hin.1, hin'.2]
      · linarith [hin.2, hin'.1]
  · refine Subset.antisymm ?_ ?_
    · rintro y (hy | hy)
      · exact Or.inl (Or.inl hy)
      · obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hy
        by_cases hks : (k, s) ∈ Sp
        · exact Or.inl (Or.inr ⟨_, hks, rfl⟩)
        · set P : Finset ℝ := ((hSpfin.toFinset.filter fun p => p.1 = k).image Prod.snd) with hP
          have hmemP : ∀ u, u ∈ P ↔ (k, u) ∈ Sp := fun u => by
            simp [hP]
          have h0 : (0 : ℝ) ∈ P.filter (· < s) := Finset.mem_filter.2
            ⟨(hmemP 0).2 (Or.inr ⟨mem_univ _, Or.inl rfl⟩),
              lt_of_le_of_ne hs.1 fun h => hks (h ▸ Or.inr ⟨mem_univ _, Or.inl rfl⟩)⟩
          have h1 : (1 : ℝ) ∈ P.filter (s < ·) := Finset.mem_filter.2
            ⟨(hmemP 1).2 (Or.inr ⟨mem_univ _, Or.inr rfl⟩),
              lt_of_le_of_ne hs.2 fun h => hks (h.symm ▸ Or.inr ⟨mem_univ _, Or.inr rfl⟩)⟩
          set a := (P.filter (· < s)).max' ⟨0, h0⟩
          set b := (P.filter (s < ·)).min' ⟨1, h1⟩
          have ha := Finset.mem_filter.1 ((P.filter (· < s)).max'_mem ⟨0, h0⟩)
          have hb := Finset.mem_filter.1 ((P.filter (s < ·)).min'_mem ⟨1, h1⟩)
          have hab : (k, a, b) ∈ E := ⟨(hmemP a).1 ha.1, (hmemP b).1 hb.1, ha.2.trans hb.2,
            fun u hu hu' => by
              rcases lt_trichotomy u s with h | h | h
              · exact absurd (Finset.le_max' _ u (Finset.mem_filter.2 ⟨(hmemP u).2 hu', h⟩))
                  (not_le.2 hu.1)
              · exact hks (h ▸ hu')
              · exact absurd (Finset.min'_le _ u (Finset.mem_filter.2 ⟨(hmemP u).2 hu', h⟩))
                  (not_le.2 hu.2)⟩
          obtain ⟨l, hl⟩ := hEe.symm ▸ hab
          obtain ⟨u, hu, hus⟩ := surjOn_piece (ha.2.trans hb.2) (y := s) ⟨ha.2.le, hb.2.le⟩
          exact Or.inr (mem_iUnion.2 ⟨l, u, hu, by simp only [hδ, hl]; exact congrArg (γ k) hus⟩)
    · rintro y ((hy | ⟨p, hp, rfl⟩) | hy)
      · exact Or.inl hy
      · exact Or.inr (mem_iUnion.2 ⟨p.1, mem_image_of_mem _ (hSpI p hp)⟩)
      · obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨(e l).1, mem_image_of_mem _
          ((Icc_subset_Icc (hSpI _ (hEk l).1).1 (hSpI _ (hEk l).2.1).2)
            (piece_mem (hEk l).2.2.1.le u))⟩)

end IsArcUnion

/-- The image of an interval under a smooth injective curve, regular inside, is an arc union. -/
theorem isArcUnion_image_Icc {c : ℝ → E'} {a b : ℝ} (hab : a ≤ b) (hc : ContDiff ℝ ∞ c)
    (hinj : InjOn c (Icc a b)) (hreg : ∀ s ∈ Ioo a b, deriv c s ≠ 0) :
    IsArcUnion 𝓘(ℝ, E') (c '' Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [Icc_self, image_singleton]
    exact IsArcUnion.of_finite (finite_singleton _)
  have hreg' : ∀ s ∈ Ioo a b, Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E') c s) := fun s hs => by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
    exact smul_left_injective ℝ (hreg s hs)
  refine ⟨∅, 1, fun _ u => c (piece a b u), finite_empty,
    fun _ => contMDiff_comp_piece hc.contMDiff a b,
    fun _ s hs => injective_mfderiv_comp_piece hab hc.contMDiff hreg' hs, fun _ u => ?_,
    finite_empty.subset ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := surjOn_piece hab (piece_mem hab.le u)
    exact ⟨t, ht, by simp only [he]⟩
  · rintro ⟨k, s⟩ ⟨hs, ⟨k', s'⟩, hs', hne, he⟩
    exact (hne (Prod.ext (Subsingleton.elim _ _) (injOn_piece hab hs' hs
      (hinj (piece_mem hab.le _) (piece_mem hab.le _) he)))).elim
  · rw [empty_union, iUnion_const]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, he⟩ := surjOn_piece hab ht
      exact ⟨u, hu, by simp only [he]⟩
    · rintro _ ⟨u, -, rfl⟩
      exact mem_image_of_mem c (piece_mem hab.le u)

/-- A segment is an arc union. -/
theorem isArcUnion_segment (a b : E') : IsArcUnion 𝓘(ℝ, E') (segment ℝ a b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same]
    exact IsArcUnion.of_finite (finite_singleton a)
  have hd : ∀ s, HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const (b - a)).const_add a
  rw [segment_eq_image']
  exact isArcUnion_image_Icc zero_le_one (contDiff_const.add (contDiff_id.smul contDiff_const))
    (fun x _ y _ h => smul_left_injective ℝ (sub_ne_zero.2 hab.symm) (add_left_cancel h))
    fun s _ => by rw [(hd s).deriv]; exact sub_ne_zero.2 hab.symm

end DiscEmbedding
