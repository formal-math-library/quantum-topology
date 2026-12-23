/-
Tests for the disjoint union of two smooth manifolds.
-/
import Canon.Geometry.Manifold.SmoothDisjointUnion
import Canon.Lemmas.Manifold.SumElimDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for `Manifold.IsDisjointUnion`

The first part links the notion with Mathlib: the sum `M ⊕ M'` of two smooth manifolds is a
smooth manifold and, with its two inclusions, is a disjoint union of `M` and `M'`; a manifold
`N` with maps `ι`, `ι'` is a disjoint union exactly when `ι` and `ι'` are injective local
diffeomorphisms with complementary ranges; two disjoint unions of the same manifolds are
identified by exactly one diffeomorphism that respects the inclusions.

The second part shows that the notion carries the topological sum and its smooth structure: the
inclusions are open embeddings, a set is open exactly when its two preimages are, a map out of a
disjoint union is smooth exactly when its two restrictions are, and a disjoint union of two
nonempty manifolds is not connected.

The third part gives examples (`M + M' = M' + M`, `M + ∅ = M`, two lines) and maps that do not
present a disjoint union: two inclusions onto the same summand, the identity of the line taken
twice, the cubing map of the line (a homeomorphism that is not a diffeomorphism), the folding
map of two lines onto one, and the two exponential branches, which miss the origin.
-/

namespace Manifold

open scoped Manifold ContDiff
open Set

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners 𝕜 F G)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H N₂]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-! ### Links with Mathlib -/

/-- Mathlib's sum `M ⊕ M'` of two smooth manifolds is a smooth manifold and, with the inclusions
`Sum.inl` and `Sum.inr`, it is a disjoint union of `M` and `M'`. -/
theorem isDisjointUnion_inl_inr [IsManifold I ∞ M] [IsManifold I ∞ M'] :
    IsManifold I ∞ (M ⊕ M') ∧ IsDisjointUnion I (Sum.inl : M → M ⊕ M') Sum.inr :=
  ⟨inferInstance, Diffeomorph.refl I (M ⊕ M') ∞, by funext p; cases p <;> rfl⟩

/-- A manifold `N` with maps `ι`, `ι'` is a disjoint union of `M` and `M'` exactly when `ι` and
`ι'` are injective local diffeomorphisms whose ranges are complementary. -/
theorem isDisjointUnion_iff {ι : M → N} {ι' : M' → N} :
    IsDisjointUnion I ι ι' ↔
      IsLocalDiffeomorph I I ∞ ι ∧ IsLocalDiffeomorph I I ∞ ι' ∧
        Function.Injective ι ∧ Function.Injective ι' ∧ IsCompl (range ι) (range ι') :=
  exists_diffeomorph_eq_sumElim_iff

/-- Two disjoint unions of the same manifolds are identified by exactly one diffeomorphism that
respects the inclusions. -/
theorem IsDisjointUnion.existsUnique_diffeomorph {ι : M → N} {ι' : M' → N} {κ : M → N₂}
    {κ' : M' → N₂} (h : IsDisjointUnion I ι ι') (h₂ : IsDisjointUnion I κ κ') :
    ∃! Ψ : N ≃ₘ^∞⟮I, I⟯ N₂, ⇑Ψ ∘ ι = κ ∧ ⇑Ψ ∘ ι' = κ' := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Φ₂, hΦ₂⟩ := h₂
  have hι : ∀ x, ι x = Φ (Sum.inl x) := fun x => by rw [hΦ]; rfl
  have hι' : ∀ x, ι' x = Φ (Sum.inr x) := fun x => by rw [hΦ]; rfl
  have hκ : ∀ x, κ x = Φ₂ (Sum.inl x) := fun x => by rw [hΦ₂]; rfl
  have hκ' : ∀ x, κ' x = Φ₂ (Sum.inr x) := fun x => by rw [hΦ₂]; rfl
  refine ⟨Φ.symm.trans Φ₂, ⟨?_, ?_⟩, ?_⟩
  · funext x
    simp [hι, hκ]
  · funext x
    simp [hι', hκ']
  · rintro Ψ ⟨h1, h2⟩
    ext y
    obtain ⟨p, rfl⟩ := Φ.surjective y
    rcases p with x | x
    · have := congrFun h1 x
      simp only [Function.comp_apply, hι, hκ] at this
      simpa using this
    · have := congrFun h2 x
      simp only [Function.comp_apply, hι', hκ'] at this
      simpa using this

/-! ### The topological sum and its smooth structure -/

/-- The two inclusions of a disjoint union are open embeddings. -/
theorem IsDisjointUnion.isOpenEmbedding {ι : M → N} {ι' : M' → N} (h : IsDisjointUnion I ι ι') :
    Topology.IsOpenEmbedding ι ∧ Topology.IsOpenEmbedding ι' := by
  obtain ⟨Φ, hΦ⟩ := h
  have h1 : ι = ⇑Φ ∘ Sum.inl := by rw [hΦ]; rfl
  have h2 : ι' = ⇑Φ ∘ Sum.inr := by rw [hΦ]; rfl
  rw [h1, h2]
  exact ⟨Φ.toHomeomorph.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl,
    Φ.toHomeomorph.isOpenEmbedding.comp Topology.IsOpenEmbedding.inr⟩

/-- A disjoint union carries the topology of the topological sum: a set is open exactly when its
preimages in `M` and in `M'` are open. -/
theorem IsDisjointUnion.isOpen_iff {ι : M → N} {ι' : M' → N} (h : IsDisjointUnion I ι ι')
    (U : Set N) : IsOpen U ↔ IsOpen (ι ⁻¹' U) ∧ IsOpen (ι' ⁻¹' U) := by
  obtain ⟨Φ, hΦ⟩ := h
  have h1 : ι = ⇑Φ ∘ Sum.inl := by rw [hΦ]; rfl
  have h2 : ι' = ⇑Φ ∘ Sum.inr := by rw [hΦ]; rfl
  rw [h1, h2, ← Φ.toHomeomorph.isOpen_preimage, isOpen_sum_iff]
  rfl

/-- A disjoint union carries the smooth structure of the sum: a map out of it is smooth exactly
when its restrictions to `M` and to `M'` are smooth. -/
theorem IsDisjointUnion.contMDiff_iff {ι : M → N} {ι' : M' → N} (h : IsDisjointUnion I ι ι')
    (f : N → P) : ContMDiff I J ∞ f ↔ ContMDiff I J ∞ (f ∘ ι) ∧ ContMDiff I J ∞ (f ∘ ι') := by
  obtain ⟨Φ, hΦ⟩ := h
  have h1 : ι = ⇑Φ ∘ Sum.inl := by rw [hΦ]; rfl
  have h2 : ι' = ⇑Φ ∘ Sum.inr := by rw [hΦ]; rfl
  constructor
  · intro hf
    rw [h1, h2]
    exact ⟨hf.comp (Φ.contMDiff.comp ContMDiff.inl), hf.comp (Φ.contMDiff.comp ContMDiff.inr)⟩
  · rintro ⟨hf1, hf2⟩
    have h3 : f ∘ ⇑Φ = Sum.elim (f ∘ ι) (f ∘ ι') := by
      rw [hΦ]
      funext p
      cases p <;> rfl
    have h4 : ContMDiff I J ∞ (f ∘ ⇑Φ) := h3 ▸ hf1.sumElim hf2
    have h5 : f = (f ∘ ⇑Φ) ∘ ⇑Φ.symm := by
      funext y
      simp
    rw [h5]
    exact h4.comp Φ.symm.contMDiff

/-- A disjoint union of two nonempty manifolds is not connected. -/
theorem IsDisjointUnion.not_connectedSpace {ι : M → N} {ι' : M' → N} (h : IsDisjointUnion I ι ι')
    [Nonempty M] [Nonempty M'] : ¬ ConnectedSpace N := by
  intro hN
  obtain ⟨h1, h2, -, -, hc⟩ := (isDisjointUnion_iff I).1 h
  have hclopen : IsClopen (range ι) :=
    ⟨hc.symm.compl_eq ▸ h2.isOpen_range.isClosed_compl, h1.isOpen_range⟩
  rcases isClopen_iff.1 hclopen with h0 | h0
  · exact (range_nonempty ι).ne_empty h0
  · have h3 : range ι' = ∅ := by
      rw [← hc.compl_eq, h0, compl_univ]
    exact (range_nonempty ι').ne_empty h3

/-! ### Examples -/

/-- `M + M' = M' + M`: a disjoint union of `M` and `M'` is one of `M'` and `M`. -/
theorem isDisjointUnion_comm {ι : M → N} {ι' : M' → N} :
    IsDisjointUnion I ι ι' ↔ IsDisjointUnion I ι' ι := by
  simp only [isDisjointUnion_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, h5.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, h5.symm⟩

/-- `M + ∅ = M`: a manifold `M` is the disjoint union of itself and an empty manifold. -/
theorem isDisjointUnion_id_of_isEmpty [IsEmpty M'] (ι' : M' → M) :
    IsDisjointUnion I (id : M → M) ι' :=
  ⟨Diffeomorph.sumEmpty I M ∞, by funext p; rcases p with x | y; exacts [rfl, isEmptyElim y]⟩

end General

/-- The sum of two lines is a disjoint union of two lines with the inclusions exchanged. -/
theorem isDisjointUnion_real_inr_inl :
    IsDisjointUnion 𝓘(ℝ) (Sum.inr : ℝ → ℝ ⊕ ℝ) (Sum.inl : ℝ → ℝ ⊕ ℝ) :=
  (isDisjointUnion_comm 𝓘(ℝ)).1 (isDisjointUnion_inl_inr 𝓘(ℝ)).2

/-- The sum of two lines is a disjoint union of two lines when the first line is included with
its direction reversed. -/
theorem isDisjointUnion_real_neg_inl :
    IsDisjointUnion 𝓘(ℝ) (fun x : ℝ => (Sum.inl (-x) : ℝ ⊕ ℝ)) (Sum.inr : ℝ → ℝ ⊕ ℝ) :=
  ⟨Diffeomorph.sumCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph (Diffeomorph.refl 𝓘(ℝ) ℝ ∞),
    by funext p; cases p <;> rfl⟩

/-! ### Maps that do not present a disjoint union -/

/-- Two inclusions onto the same summand do not present the sum of two lines as a disjoint
union. -/
theorem not_isDisjointUnion_inl_inl :
    ¬ IsDisjointUnion 𝓘(ℝ) (Sum.inl : ℝ → ℝ ⊕ ℝ) (Sum.inl : ℝ → ℝ ⊕ ℝ) := by
  intro h
  obtain ⟨-, -, -, -, hc⟩ := (isDisjointUnion_iff 𝓘(ℝ)).1 h
  exact Set.disjoint_left.1 hc.disjoint ⟨0, rfl⟩ ⟨0, rfl⟩

/-- The line is not the disjoint union of two copies of itself. -/
theorem not_isDisjointUnion_id_id : ¬ IsDisjointUnion 𝓘(ℝ) (id : ℝ → ℝ) (id : ℝ → ℝ) :=
  fun h => h.not_connectedSpace 𝓘(ℝ) inferInstance

/-- The cubing map of the line, a homeomorphism which is not a diffeomorphism, is not an
inclusion of a disjoint union, whatever the second manifold and its map. -/
theorem not_isDisjointUnion_cube {M' : Type*} [TopologicalSpace M'] [ChartedSpace ℝ M']
    (ι' : M' → ℝ) : ¬ IsDisjointUnion 𝓘(ℝ) (fun x : ℝ => x ^ 3) ι' := fun h =>
  not_isLocalDiffeomorphAt_cube (((isDisjointUnion_iff 𝓘(ℝ)).1 h).1 0)

/-- The folding map of two lines onto one line is not an inclusion of a disjoint union, whatever
the second manifold and its map. -/
theorem not_isDisjointUnion_fold {M' : Type*} [TopologicalSpace M'] [ChartedSpace ℝ M']
    (ι' : M' → ℝ) : ¬ IsDisjointUnion 𝓘(ℝ) (Sum.elim id id : ℝ ⊕ ℝ → ℝ) ι' := fun h =>
  Sum.inl_ne_inr (((isDisjointUnion_iff 𝓘(ℝ)).1 h).2.2.1
    (show Sum.elim id id (Sum.inl (0 : ℝ)) = Sum.elim id id (Sum.inr (0 : ℝ)) from rfl))

/-- The two exponential branches `x ↦ eˣ` and `x ↦ -eˣ` do not present the line as a disjoint
union of two lines: they miss the origin. -/
theorem not_isDisjointUnion_exp :
    ¬ IsDisjointUnion 𝓘(ℝ) Real.exp (fun x : ℝ => -Real.exp x) := by
  intro h
  obtain ⟨-, -, -, -, hc⟩ := (isDisjointUnion_iff 𝓘(ℝ)).1 h
  have h0 : (0 : ℝ) ∈ range Real.exp ∪ range (fun x : ℝ => -Real.exp x) := by
    rw [show range Real.exp ∪ range (fun x : ℝ => -Real.exp x) = univ from
      codisjoint_iff.1 hc.codisjoint]
    exact mem_univ 0
  rcases h0 with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact (Real.exp_pos x).ne' hx
  · exact (Real.exp_pos x).ne' (neg_eq_zero.1 hx)

end Manifold
