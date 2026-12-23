/-
Frames for composites of symplectic embeddings.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique

/-!
# Composites of frames

Frames for Lagrangian subspaces of the complements of two symplectic embeddings give one for the
composite; its Gaussian factor is the product.

## Main definitions

* `FieldTheoryResults.BVBFV.joinedFrame`: the lines of two frames.

## Main results

* `FieldTheoryResults.BVBFV.isLagrangianFrame_joinedFrame`: a frame for the composite.
* `FieldTheoryResults.BVBFV.gaussianFactor_joinedFrame`: its Gaussian factor.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Matrix
open QuantisationTheory.BVBFV
open BVBFV hiding compositeDegree

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ'']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {M' : Bool × ι × ρ'' → Bool × ι × ρ' → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)} {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ} {e' f' : Fin m' → Bool × ι × ρ' → ℝ}

omit [Fintype ρ] in
/-- The image of a homogeneous vector is homogeneous. -/
theorem linearCombination_eq_zero
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    {v : Bool × ι × ρ' → ℝ} {k : ℤ} (hv : ∀ x, coordinateDegree deg' x ≠ k → v x = 0)
    (y : Bool × ι × ρ) (hy : coordinateDegree deg y ≠ k) :
    Fintype.linearCombination ℝ M v y = 0 := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : coordinateDegree deg' x = k
  · rw [Pi.smul_apply, hM x y (hx ▸ hy), smul_zero]
  · rw [hv x hx, zero_smul, Pi.zero_apply]

/-- An embedding keeps the pairing. -/
theorem IsSymplecticEmbedding.pairing (hM : IsSymplecticEmbedding n deg deg' M)
    (v w : Bool × ι × ρ' → ℝ) :
    coordinatePairing n deg (Fintype.linearCombination ℝ M v) (Fintype.linearCombination ℝ M w) =
      coordinatePairing n deg' v w := by
  simp only [Fintype.linearCombination_apply]
  exact hM.2 v w

/-- Vectors orthogonal to the rows of a matrix are orthogonal to its image. -/
theorem coordinatePairing_linearCombination {u : Bool × ι × ρ → ℝ}
    (hu : ∀ x, coordinatePairing n deg u (M x) = 0) (v : Bool × ι × ρ' → ℝ) :
    coordinatePairing n deg u (Fintype.linearCombination ℝ M v) = 0 := by
  rw [← pairingForm_apply, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_eq_zero fun x _ => by rw [map_smul, pairingForm_apply, hu, smul_zero]

/-- The lines of two frames, those of the second one embedded by `M`. -/
def joinedFrame (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) (e : Fin m → Bool × ι × ρ → ℝ)
    (e' : Fin m' → Bool × ι × ρ' → ℝ) (r : Fin (m + m')) : Bool × ι × ρ → ℝ :=
  Sum.elim e (fun s => Fintype.linearCombination ℝ M (e' s)) (finSumFinEquiv.symm r)

omit [Fintype ρ''] in
/-- **A frame for a composite of embeddings.** -/
theorem isLagrangianFrame_joinedFrame (hM : IsSymplecticEmbedding n deg deg' M)
    (h : IsLagrangianFrame n deg M L de e f) (h' : IsLagrangianFrame n deg' M' L' de' e' f') :
    IsLagrangianFrame n deg (fun x => Fintype.linearCombination ℝ M (M' x))
      (L ⊔ L'.map (Fintype.linearCombination ℝ M)) (compositeDegree de de')
      (joinedFrame M e e') (joinedFrame M f f') := by
  classical
  obtain ⟨hL, hdeg, horth, hdual, hspan⟩ := h
  obtain ⟨hL', hdeg', horth', hdual', hspan'⟩ := h'
  have hJ : ∀ (e : Fin m → Bool × ι × ρ → ℝ) (e' : Fin m' → Bool × ι × ρ' → ℝ),
      Set.range (joinedFrame M e e') =
        Set.range e ∪ Fintype.linearCombination ℝ M '' Set.range e' := fun e e' => by
    rw [show joinedFrame M e e' = Sum.elim e (fun s => Fintype.linearCombination ℝ M (e' s)) ∘
      finSumFinEquiv.symm from rfl, EquivLike.range_comp, Set.Sum.elim_range, ← Set.range_comp]
    rfl
  refine ⟨?_, fun r y => ?_, fun r x => ?_, fun r s => ?_, ?_⟩
  · rw [hJ, Submodule.span_union, hL, ← Submodule.map_span, hL']
  · obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    simp only [joinedFrame, compositeDegree, Equiv.symm_apply_apply]
    rcases r with r | s
    · exact hdeg r y
    · exact ⟨linearCombination_eq_zero hM.1 (fun x => (hdeg' s x).1) y,
        linearCombination_eq_zero hM.1 (fun x => (hdeg' s x).2) y⟩
  · obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    simp only [joinedFrame, Equiv.symm_apply_apply]
    rcases r with r | s
    · exact ⟨coordinatePairing_linearCombination (fun x => (horth r x).1) _,
        coordinatePairing_linearCombination (fun x => (horth r x).2) _⟩
    · exact ⟨(hM.pairing _ _).trans (horth' s x).1, (hM.pairing _ _).trans (horth' s x).2⟩
  · obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    simp only [joinedFrame, Equiv.symm_apply_apply, finSumFinEquiv.injective.eq_iff]
    rcases r with r | r <;> rcases s with s | s <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
    · exact hdual r s
    · exact ⟨coordinatePairing_linearCombination (fun x => (horth r x).1) _,
        coordinatePairing_linearCombination (fun x => (horth r x).1) _⟩
    · rw [coordinatePairing_symm, coordinatePairing_symm deg _ (f s)]
      exact ⟨coordinatePairing_linearCombination (fun x => (horth s x).1) _,
        coordinatePairing_linearCombination (fun x => (horth s x).2) _⟩
    · exact ⟨(hM.pairing _ _).trans (hdual' r s).1, (hM.pairing _ _).trans (hdual' r s).2⟩
  · have hM' : Set.range (fun x => Fintype.linearCombination ℝ M (M' x)) =
        Fintype.linearCombination ℝ M '' Set.range M' := Set.range_comp _ M'
    have himage : Submodule.map (Fintype.linearCombination ℝ M) ⊤ ≤
        Submodule.span ℝ (Set.range (fun x => Fintype.linearCombination ℝ M (M' x)) ∪
          Set.range (joinedFrame M e e') ∪ Set.range (joinedFrame M f f')) := by
      rw [← hspan', Submodule.map_span, Set.image_union, Set.image_union, hM', hJ, hJ]
      exact Submodule.span_mono (Set.union_subset_union (Set.union_subset_union_right _
        Set.subset_union_right) Set.subset_union_right)
    refine eq_top_iff.2 (hspan ▸ Submodule.span_le.2 (Set.union_subset (Set.union_subset ?_ ?_) ?_))
    · rintro _ ⟨x, rfl⟩
      exact himage ⟨Pi.single x 1, trivial, by
        rw [Fintype.linearCombination_apply_single, one_smul]⟩
    · rw [hJ]
      exact fun v hv => Submodule.subset_span (Or.inl (Or.inr (Or.inl hv)))
    · rw [hJ f]
      exact fun v hv => Submodule.subset_span (Or.inr (Or.inl hv))

omit [Fintype ι] [Fintype ρ''] in
/-- The degrees of the members of a composite frame. -/
theorem frameDegree_joinedMatch (z : (Bool × ι × ρ'') ⊕ Fin (m + m') ⊕ Fin (m + m')) :
    frameDegree deg'' (compositeDegree de de') z =
      Sum.elim (frameDegree deg'' de') (Sum.elim de fun r => -1 - de r)
        (compositeIndex _ m m' z) := by
  rcases z with x | r | r
  · rfl
  all_goals
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    rcases r with r | r <;>
      simp [compositeIndex, compositeDegree, frameDegree, Equiv.sumAssoc,
        Equiv.sumSumSumComm]

variable (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
  (σ' : (Bool × ι × ρ'') ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × ρ')

/-- The coordinates matched with a composite frame. -/
def joinedMatch : (Bool × ι × ρ'') ⊕ Fin (m + m') ⊕ Fin (m + m') ≃ Bool × ι × ρ :=
  (compositeIndex _ m m').trans ((σ'.sumCongr (Equiv.refl _)).trans σ)

variable (hpar : ∀ z, Even (coordinateDegree deg (σ z)) ↔ Even (frameDegree deg' de z))
  (hpar' : ∀ z, Even (coordinateDegree deg' (σ' z)) ↔ Even (frameDegree deg'' de' z))

omit [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ''] in
include hpar hpar' in
/-- A composite frame keeps the parities. -/
theorem parity_joinedMatch (z : (Bool × ι × ρ'') ⊕ Fin (m + m') ⊕ Fin (m + m')) :
    Even (coordinateDegree deg (joinedMatch σ σ' z)) ↔
      Even (frameDegree deg'' (compositeDegree de de') z) := by
  rw [frameDegree_joinedMatch]
  refine (hpar _).trans ?_
  rcases compositeIndex (Bool × ι × ρ'') m m' z with u | r | r
  exacts [hpar' u, Iff.rfl, Iff.rfl]

omit [Fintype ρ] in
include hpar' in
/-- **The Berezinian of a composite frame is the product.** -/
theorem frameBerezinian_joinedFrame
    (hM' : ∀ x y, coordinateDegree deg' y ≠ coordinateDegree deg'' x → M' x y = 0)
    (hdeg' : ∀ r y, (coordinateDegree deg' y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree deg' y ≠ -1 - de' r → f' r y = 0)) :
    frameBerezinian deg'' (compositeDegree de de') (joinedMatch σ σ')
      (fun x => Fintype.linearCombination ℝ M (M' x)) (joinedFrame M e e') (joinedFrame M f f') =
    frameBerezinian deg' de σ M e f * frameBerezinian deg'' de' σ' M' e' f' := by
  classical
  let X := Bool × ι × ρ''
  let τ := compositeIndex X m m'
  let ρ₀ : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m) ≃ (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m :=
    σ'.sumCongr (Equiv.refl _)
  let D : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m) → ℤ :=
    Sum.elim (frameDegree deg'' de') (Sum.elim de fun r => -1 - de r)
  let A₀ : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun z z' => Sum.elim M (Sum.elim e f) z (σ z')
  let A₁ : Matrix (X ⊕ Fin m' ⊕ Fin m') (X ⊕ Fin m' ⊕ Fin m') ℝ :=
    Matrix.of fun z z' => Sum.elim M' (Sum.elim e' f') z (σ' z')
  have hρ : ∀ u, Even (frameDegree deg' de (ρ₀ u)) ↔ Even (D u) := by
    rintro (u | r | r)
    exacts [hpar' u, Iff.rfl, Iff.rfl]
  have hprod : (Matrix.of fun z z' => Sum.elim (fun x => Fintype.linearCombination ℝ M (M' x))
      (Sum.elim (joinedFrame M e e') (joinedFrame M f f')) z (joinedMatch σ σ' z')) =
        (Matrix.fromBlocks A₁ 0 0 1 * A₀.submatrix ρ₀ ρ₀).submatrix τ τ := by
    have hrow : ∀ (v : Bool × ι × ρ' → ℝ) (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        Fintype.linearCombination ℝ M v (σ (ρ₀ u)) =
          ∑ y, v (σ' y) * A₀ (ρ₀ (Sum.inl y)) (ρ₀ u) := fun v u => by
      rw [Fintype.linearCombination_apply, Finset.sum_apply]
      exact (σ'.sum_comp fun x => v x * M x (σ (ρ₀ u))).symm
    have h1 : ∀ (y : (Fin m ⊕ Fin m)) (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          A₀.submatrix ρ₀ ρ₀) (Sum.inr y) u = A₀ (ρ₀ (Sum.inr y)) (ρ₀ u) := fun y u => by
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h2 : ∀ (y : X ⊕ Fin m' ⊕ Fin m') (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *
          A₀.submatrix ρ₀ ρ₀) (Sum.inl y) u =
          Fintype.linearCombination ℝ M (Sum.elim M' (Sum.elim e' f') y) (σ (ρ₀ u)) := fun y u => by
      rw [hrow, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.submatrix_apply]
      rfl
    refine Matrix.ext fun z z' => ?_
    rw [Matrix.submatrix_apply, Matrix.of_apply,
      show joinedMatch σ σ' z' = σ (ρ₀ (τ z')) from rfl]
    rcases z with x | r | r
    · rw [show τ (Sum.inl x) = Sum.inl (Sum.inl x) from rfl, h2]
      rfl
    all_goals
      obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
      rcases r with r | r
    · rw [(compositeIndex_inl X r).1, h1]
      simp [joinedFrame, A₀, ρ₀]
    · rw [(compositeIndex_inr X r).1, h2]
      simp [joinedFrame]
    · rw [(compositeIndex_inl X r).2, h1]
      simp [joinedFrame, A₀, ρ₀]
    · rw [(compositeIndex_inr X r).2, h2]
      simp [joinedFrame]
  have hkeep : ∀ i k, (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))
      i k ≠ 0 → (Even (D i) ↔ Even (D k)) := by
    rintro (i | i) (k | k) hne
    · refine Iff.trans ?_ (hpar' k)
      by_contra hk
      refine hne ?_
      show Sum.elim M' (Sum.elim e' f') i (σ' k) = 0
      rcases i with x | r | r
      · exact hM' x _ fun e => hk (by rw [e]; rfl)
      · exact (hdeg' r _).1 fun e => hk (by rw [e]; rfl)
      · exact (hdeg' r _).2 fun e => hk (by rw [e]; rfl)
    · exact absurd rfl hne
    · exact absurd rfl hne
    · by_cases h : i = k
      · rw [h]
      · exact absurd (Matrix.one_apply_ne h) hne
  have hd₀ : parityBerezinian D (A₀.submatrix ρ₀ ρ₀) = frameBerezinian deg' de σ M e f := by
    rw [← parityBerezinian_congr hρ (A₀.submatrix ρ₀ ρ₀)]
    exact (parityBerezinian_rename ρ₀ (frameDegree deg' de) A₀).trans
      (parityBerezinian_eq_frameBerezinian de σ M e f)
  have hd₁ : parityBerezinian (fun x => D (Sum.inl x)) A₁ = frameBerezinian deg'' de' σ' M' e' f' :=
    parityBerezinian_eq_frameBerezinian de' σ' M' e' f'
  have hDτ : Sum.elim (coordinateDegree deg'')
      (Sum.elim (compositeDegree de de')
        fun r => -1 - compositeDegree de de' r) = D ∘ τ :=
    funext frameDegree_joinedMatch
  rw [← parityBerezinian_eq_frameBerezinian, hprod, hDτ, parityBerezinian_rename τ D,
    parityBerezinian_mul hkeep, parityBerezinian_fromBlocks_one, hd₀, hd₁, mul_comm]

omit [Fintype ρ] in
include hpar' in
/-- **The Gaussian factor of a composite frame is the product.** -/
theorem gaussianFactor_joinedFrame
    (hM' : ∀ x y, coordinateDegree deg' y ≠ coordinateDegree deg'' x → M' x y = 0)
    (hdeg' : ∀ r y, (coordinateDegree deg' y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree deg' y ≠ -1 - de' r → f' r y = 0))
    {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}
    {Q : Matrix (Fin (m + m')) (Fin (m + m')) ℝ}
    (hQ : Q.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks q 0 0 q')
    (hev : Even (Fintype.card {r // Even (de r)}) ∧ Even (Fintype.card {r // Odd (de r)}))
    (hev' : Even (Fintype.card {r // Even (de' r)}) ∧ Even (Fintype.card {r // Odd (de' r)})) :
    gaussianFactor (compositeDegree de de') Q
        (frameBerezinian deg'' (compositeDegree de de') (joinedMatch σ σ')
          (fun x => Fintype.linearCombination ℝ M (M' x)) (joinedFrame M e e')
          (joinedFrame M f f')) =
      gaussianFactor de q (frameBerezinian deg' de σ M e f) *
        gaussianFactor de' q' (frameBerezinian deg'' de' σ' M' e' f') := by
  have hl : (fun a => compositeDegree de de' (finSumFinEquiv (Sum.inl a))) =
      de := funext fun a => by simp [compositeDegree]
  have hr : (fun b => compositeDegree de de' (finSumFinEquiv (Sum.inr b))) =
      de' := funext fun b => by simp [compositeDegree]
  rw [frameBerezinian_joinedFrame σ σ' hpar' hM' hdeg']
  refine (gaussianFactor_fromBlocks finSumFinEquiv hQ ?_ ?_ ?_).trans ?_
  · simp only [compositeDegree, Equiv.symm_apply_apply, Sum.elim_inl]
    exact hev
  · simp only [compositeDegree, Equiv.symm_apply_apply, Sum.elim_inr]
    exact hev'
  · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [hl, hr]

omit [Fintype ρ''] in
/-- Rows that are equal to those of an embedding modulo the subspace give an embedding. -/
theorem isSymplecticEmbedding_of_sub_mem (hM : IsSymplecticEmbedding n deg deg' M)
    (h : IsLagrangianFrame n deg M L de e f) {M₁ : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    (hM₁ : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M₁ x y = 0)
    (hL : ∀ x, M₁ x - M x ∈ L) : IsSymplecticEmbedding n deg deg' M₁ := by
  obtain ⟨rfl, -, horth, hdual, -⟩ := h
  have h1 : ∀ u : Bool × ι × ρ → ℝ, (∀ r, pairingForm deg n (e r) u = 0) →
      ∀ v ∈ Submodule.span ℝ (Set.range e), pairingForm deg n v u = 0 := fun u hu v hv =>
    Submodule.span_le (p := LinearMap.ker ((pairingForm deg n).flip u)).2
      (by rintro _ ⟨r, rfl⟩; exact hu r) hv
  have h2 : ∀ v ∈ Submodule.span ℝ (Set.range e), ∀ w ∈ Submodule.span ℝ (Set.range e),
      pairingForm deg n v w = 0 := fun v hv w hw => h1 w (fun r =>
    (coordinatePairing_symm deg _ _).trans (h1 (e r) (fun s => (hdual s r).1) w hw)) v hv
  refine ⟨hM₁, fun v w => ?_⟩
  have h3 : ∀ v : Bool × ι × ρ' → ℝ, ∃ u ∈ Submodule.span ℝ (Set.range e),
      ∑ x, v x • M₁ x = Fintype.linearCombination ℝ M v + u := fun v =>
    ⟨∑ x, v x • (M₁ x - M x), sum_mem fun x _ => Submodule.smul_mem _ _ (hL x), by
      simp [Fintype.linearCombination_apply, smul_sub]⟩
  have h4 : ∀ u ∈ Submodule.span ℝ (Set.range e), ∀ v,
      pairingForm deg n u (Fintype.linearCombination ℝ M v) = 0 := fun u hu v =>
    coordinatePairing_linearCombination (fun x => h1 (M x) (fun r => (horth r x).1) u hu) v
  obtain ⟨u, hu, hv⟩ := h3 v
  obtain ⟨u', hu', hw⟩ := h3 w
  rw [hv, hw, ← hM.pairing v w, ← pairingForm_apply, ← pairingForm_apply, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, h4 u hu w, h2 u hu u' hu', add_zero, add_zero,
    show pairingForm deg n (Fintype.linearCombination ℝ M v) u' = 0 from
      (coordinatePairing_symm deg _ _).trans (h4 u' hu' v), add_zero]

end FieldTheoryResults.BVBFV
