/-
Tests for the Borromean bottom tangle and its universal invariant.
-/
import Canon.Hadic.BorromeanTangle
import Canon.Diagram.Sliced.Sanity
import Canon.Lemmas.Hadic.BorromeanSlots
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.Hadic.QuadRibbonElement
import Canon.Lemmas.Hadic.UniversalInvariant

/-!
# Tests for the Borromean bottom tangle and its universal invariant

The first component of `Hadic.borromeanTangle`, the diagram:

* it is a sliced diagram of a bottom tangle with three components, its linking matrix is zero,
  and its closure draws the standard diagram of the Borromean rings with six crossings, the
  closure of the braid `(σ₁ σ₂⁻¹)³`, up to a relabelling;
* the slots along its three components: the first component meets the crossings `5`, `2`, `6`,
  `1` of Habiro's formula, the second one the crossings `1`, `4`, `2`, `3`, and the third one the
  crossing `3`, a maximum, the crossing `6`, a minimum and the crossings `4`, `5`;
* the trivial bottom tangle with three components is another diagram: it has no slots.

The second component, the universal invariant:

* for `R = ∑ α ⊗ β` it is `∑ S(α₅) β₂ S(α₆) S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ g⁻¹ S(β₆) g α₄ β₅`, and
  Habiro's formula `∑ S²(α₅) β₂ α₆ S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ S⁻²(β₆) α₄ S(β₅)` when
  `(S ⊗ S)(R) = R`, with `g⁻¹ β₆ g` for `S⁻²(β₆)`;
* for a pure tensor `R = a ⊗ b`; for `R = 1` it is `1`;
* for a Hopf algebra over the power series ring and an invertible two-tensor of the algebraic
  tensor square it is the image of the algebraic universal invariant of the diagram;
* for the functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, a quasitriangular Hopf algebra whose
  universal R-matrix is not `1`, it is `1`;
* over `ℚ⟦X⟧`, for `R = 2 (1 ⊗ 1)` it is `2⁶`, whereas for `R = 1` it is `1` as for the trivial
  bottom tangle; for twice the identity as `S` it is `2⁵`; over the matrices of order two, a
  value in which `g⁻¹` and `g` do not cancel.
-/

namespace Hadic.BorromeanTangleSanity

open PowerSeries TensorProduct Diagram Diagram.Sliced

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-! ### The diagram -/

/-- The first component is a sliced diagram of a bottom tangle with three components. -/
theorem isBottomTangle_fst_borromeanTangle (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) : IsBottomTangle (borromeanTangle k S R g).1 3 := by
  change IsBottomTangle BottomWord.borromean 3
  decide

/-- The Borromean bottom tangle is algebraically split and `0`-framed: the linking matrix of
the first component is zero. -/
theorem bottomLinkingMatrix_fst_borromeanTangle (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) : bottomLinkingMatrix (borromeanTangle k S R g).1 3 = 0 := by
  change bottomLinkingMatrix BottomWord.borromean 3 = 0
  decide

/-- The closure of the Borromean bottom tangle is the Borromean rings: the closure of the first
component draws the diagram drawn by the closure of the braid `(σ₁ σ₂⁻¹)³`, the standard
diagram of the Borromean rings with six crossings, up to a relabelling. -/
theorem toPD_closure_fst_borromeanTangle_iso (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) :
    (toPD (Sliced.closure (borromeanTangle k S R g).1 3)).Iso
      (toPD Sliced.Example.borromean) := by
  change (toPD (Sliced.closure BottomWord.borromean 3)).Iso (toPD Sliced.Example.borromean)
  rw [toPD_eq]
  exact ⟨by decide, finCongr (by decide),
    fun c => if c.val % 2 = 0 then 0 else 3, by decide, by decide⟩

/-- The fourteen slots along the three components of the Borromean bottom tangle, each with
its component and its bead.  A crossing is named by its row and its place in the row, and comes
with three marks: second leg, inverse two-tensor, strand directed upwards.  With Habiro's
numbering of the crossings, `(7, 1)`, `(3, 2)`, `(7, 2)`, `(5, 1)`, `(3, 1)`, `(5, 2)` are the
crossings `1`, …, `6`. -/
theorem beadSlots_fst_borromeanTangle (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    Hopf.beadSlots (bottomBeads (borromeanTangle k S R g).1 3) =
      [(0, Sum.inl ((3, 1), false, false, true)), (0, Sum.inl ((3, 2), true, false, false)),
        (0, Sum.inl ((5, 2), false, false, true)), (0, Sum.inl ((7, 1), true, false, true)),
        (1, Sum.inl ((7, 1), false, false, false)), (1, Sum.inl ((5, 1), true, false, false)),
        (1, Sum.inl ((3, 2), false, false, false)), (1, Sum.inl ((7, 2), true, false, true)),
        (2, Sum.inl ((7, 2), false, false, false)), (2, Sum.inr true),
        (2, Sum.inl ((5, 2), true, false, true)), (2, Sum.inr false),
        (2, Sum.inl ((5, 1), false, false, false)), (2, Sum.inl ((3, 1), true, false, false))] := by
  change Hopf.beadSlots (bottomBeads BottomWord.borromean 3) = _
  decide

/-- The trivial bottom tangle with three components has no slots: it is another diagram than
the Borromean bottom tangle. -/
theorem beadSlots_fst_borromeanTangle_ne_nil (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) :
    Hopf.beadSlots (bottomBeads (BottomWord.trivial 3) 3) = [] ∧
      Hopf.beadSlots (bottomBeads (borromeanTangle k S R g).1 3) ≠ [] := by
  change _ ∧ Hopf.beadSlots (bottomBeads BottomWord.borromean 3) ≠ []
  decide

/-! ### The universal invariant -/

/-- The universal invariant of the Borromean bottom tangle for a two-tensor `R = ∑ α ⊗ β` given
as a finite sum of pure tensors: the sum, over six summands `α₁ ⊗ β₁`, …, `α₆ ⊗ β₆` of `R`, of
`S(α₅) β₂ S(α₆) S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ g⁻¹ S(β₆) g α₄ β₅`. -/
theorem snd_borromeanTangle_sum (S : A →ₗ[k⟦X⟧] A) {ι : Type*} (s : Finset ι) (a b : ι → A)
    (g : A) :
    (borromeanTangle k S (∑ i ∈ s, tmul k (a i) (b i)) g).2 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, ∑ i₅ ∈ s, ∑ i₆ ∈ s,
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (a i₅) * b i₂ * S (a i₆) * S (b i₁), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * Ring.inverse g * S (b i₆) * g * a i₄ * b i₅]) := by
  change bottomTangleInvariant k S _ g BottomWord.borromean 3 = _
  rw [bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)]
  exact universalInvariant_sum_of_beadSlots_eq k (by decide) S s a b g

/-- Habiro's formula for the universal invariant of the Borromean bottom tangle: for
`R = ∑ α ⊗ β` with `(S ⊗ S)(R) = R`, it is the sum over six summands of `R` of
`S²(α₅) β₂ α₆ S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ (g⁻¹ β₆ g) α₄ S(β₅)`; in a ribbon Hopf algebra
`g⁻¹ β₆ g` is `S⁻²(β₆)`. -/
theorem snd_borromeanTangle_sum_of_antipode (S : A →ₗ[k⟦X⟧] A) {ι : Type*} (s : Finset ι)
    (a b : ι → A) (g : A)
    (hS : ∑ i ∈ s, tmul k (S (a i)) (S (b i)) = ∑ i ∈ s, tmul k (a i) (b i)) :
    (borromeanTangle k S (∑ i ∈ s, tmul k (a i) (b i)) g).2 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, ∑ i₅ ∈ s, ∑ i₆ ∈ s,
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (S (a i₅)) * b i₂ * a i₆ * S (b i₁), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * (Ring.inverse g * b i₆ * g) * a i₄ * S (b i₅)]) := by
  rw [snd_borromeanTangle_sum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ => ?_
  have h₆ := fun i₅ : ι => sum_toCompletion_tprod_of_sum_tmul_eq k hS
    (LinearMap.mulLeft k⟦X⟧ (S (a i₅) * b i₂) ∘ₗ LinearMap.mulRight k⟦X⟧ (S (b i₁)))
    (LinearMap.mulLeft k⟦X⟧ (a i₃ * Ring.inverse g) ∘ₗ LinearMap.mulRight k⟦X⟧ (g * a i₄ * b i₅))
    (a i₁ * b i₄ * a i₂ * S (b i₃))
  have h₅ := fun i₆ : ι => sum_toCompletion_tprod_of_sum_tmul_eq k hS
    (LinearMap.mulRight k⟦X⟧ (b i₂ * a i₆ * S (b i₁)) ∘ₗ S)
    (LinearMap.mulLeft k⟦X⟧ (a i₃ * (Ring.inverse g * b i₆ * g) * a i₄))
    (a i₁ * b i₄ * a i₂ * S (b i₃))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h₅ h₆
  calc _ = ∑ i₅ ∈ s, ∑ i₆ ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (a i₅) * b i₂ * (a i₆ * S (b i₁)), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * Ring.inverse g * (b i₆ * (g * a i₄ * b i₅))]) :=
        Finset.sum_congr rfl fun i₅ _ => by simpa only [mul_assoc] using h₆ i₅
    _ = ∑ i₆ ∈ s, ∑ i₅ ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (a i₅) * (b i₂ * a i₆ * S (b i₁)), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * (Ring.inverse g * b i₆ * g) * a i₄ * b i₅]) := by
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ i₆ ∈ s, ∑ i₅ ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (S (a i₅)) * (b i₂ * a i₆ * S (b i₁)), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * (Ring.inverse g * b i₆ * g) * a i₄ * S (b i₅)]) :=
        Finset.sum_congr rfl fun i₆ _ => (h₅ i₆).symm
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [mul_assoc]

/-- For a pure tensor `R = a ⊗ b` the universal invariant of the Borromean bottom tangle is
`S(a) b S(a) S(b) ⊗ a b a S(b) ⊗ a g⁻¹ S(b) g a b`. -/
theorem snd_borromeanTangle_tmul (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    (borromeanTangle k S (tmul k a b) g).2 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        ![S a * b * S a * S b, a * b * a * S b, a * Ring.inverse g * S b * g * a * b]) := by
  simpa using snd_borromeanTangle_sum k S ({()} : Finset Unit) (fun _ => a) (fun _ => b) g

/-- For `R = 1`, a map `S` with `S(1) = 1` and an invertible `g`, the universal invariant of the
Borromean bottom tangle is `1`. -/
theorem snd_borromeanTangle_one (S : A →ₗ[k⟦X⟧] A) (hS : S 1 = 1) {g : A} (hg : IsUnit g) :
    (borromeanTangle k S 1 g).2 = 1 := by
  rw [← tmul_one_one, snd_borromeanTangle_tmul]
  simp only [hS, mul_one, one_mul, Ring.inverse_mul_cancel g hg]
  rw [← map_one (toCompletion k _), PiTensorProduct.one_def]
  congr 2
  ext i
  fin_cases i <;> rfl

section Hopf

variable {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]

/-- For a Hopf algebra over `k⟦X⟧`, an invertible two-tensor `R` of the algebraic tensor square
and the balancing element `g = u v⁻¹`, the universal invariant of the Borromean bottom tangle
is the image in the completed tensor power of the algebraic universal invariant of its
diagram. -/
theorem snd_borromeanTangle_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H) :
    (borromeanTangle k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v)).2 =
      toCompletion k _ (Hopf.universalInvariant k⟦X⟧ R v
        (borromeanTangle k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v)).1 3) := by
  change bottomTangleInvariant k _ _ _ BottomWord.borromean 3 =
    toCompletion k _ (Hopf.universalInvariant k⟦X⟧ R v BottomWord.borromean 3)
  rw [bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)]
  exact universalInvariant_toCompletion k hR v (by decide)

end Hopf

/-! ### A quasitriangular Hopf algebra -/

attribute [local instance] QuadFun.isAdicComplete

/-- A quasitriangular Hopf algebra over `k⟦X⟧` whose universal R-matrix is not `1`: the
functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, with the coproduct of the group, the
identity as antipode and the universal R-matrix `R = ∑ (-1)^(a₁ b₂) δ_a ⊗̂ δ_b`.  The algebra is
commutative and `R² = 1`, so the universal invariant of the Borromean bottom tangle, the
product of the squares of `R` placed at the three pairs of components, is `1` for every
invertible `g`: any two components of the Borromean bottom tangle have linking number `0`. -/
theorem snd_borromeanTangle_quadFun (h2 : (2 : k) ≠ 0) {g : QuadFun k} (hg : IsUnit g) :
    IsAntipode k (QuadFun.comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id ∧
      IsUniversalRMatrix k (QuadFun.comul k) (QuadFun.rMatrix k) ∧ QuadFun.rMatrix k ≠ 1 ∧
      (borromeanTangle k LinearMap.id (QuadFun.rMatrix k) g).2 = 1 := by
  refine ⟨QuadFun.isAntipode k, QuadFun.isUniversalRMatrix k, fun h => ?_, ?_⟩
  · have h1 := congrArg (completedTensorForm k (LinearMap.proj ((1, 0) : Quad))
      (LinearMap.proj ((0, 1) : Quad))) h
    rw [QuadFun.rMatrix, QuadFun.completedTensorForm_proj_sum_smul_tmul, ← tmul_one_one,
      completedTensorForm_tmul] at h1
    have h3 : Quad.sgn (1, 0) (0, 1) = -1 := by decide
    rw [h3] at h1
    exact QuadFun.neg_one_ne_one k h2 (by simpa using h1)
  · have hsum : ∑ p : Quad × Quad,
        tmul k ((Quad.sgn p.1 p.2 : k⟦X⟧) • QuadFun.dirac k p.1) (QuadFun.dirac k p.2) =
        QuadFun.rMatrix k := by
      rw [QuadFun.rMatrix, Fintype.sum_prod_type]
      simp only [Hadic.smul_tmul]
    have h := universalInvariant_eq_one_of_beadSlots_eq_of_mul_self k
      (w := BottomWord.borromean) (by decide) (Finset.univ : Finset (Quad × Quad))
      (fun p => (Quad.sgn p.1 p.2 : k⟦X⟧) • QuadFun.dirac k p.1) (fun p => QuadFun.dirac k p.2)
      (g := g)
    rw [hsum] at h
    exact (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
      (h (QuadFun.rMatrix_mul_rMatrix k) hg)

/-! ### Values over the rational power series -/

/-- The two-tensor enters six times: over `ℚ⟦X⟧`, with the identity for `S` and `g = 1`, the
universal invariant of the Borromean bottom tangle for the invertible two-tensor `R = 2 (1 ⊗ 1)`
has the value `2⁶ = 64` under the form induced by the identity.  For `R = 1` it is `1`, the
value for the trivial bottom tangle. -/
theorem completedPowerForm_snd_borromeanTangle_two :
    IsUnit (tmul ℚ (2 : ℚ⟦X⟧) (1 : ℚ⟦X⟧)) ∧
      completedPowerForm ℚ (fun _ : Fin 3 => (LinearMap.id : ℚ⟦X⟧ →ₗ[ℚ⟦X⟧] ℚ⟦X⟧))
        (borromeanTangle ℚ LinearMap.id (tmul ℚ (2 : ℚ⟦X⟧) 1) 1).2 = 64 := by
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ℚ⟦X⟧) * C (2⁻¹ : ℚ) = 1 := by
      rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    refine ⟨⟨tmul ℚ 2 1, tmul ℚ (C (2⁻¹ : ℚ)) 1, ?_, ?_⟩, rfl⟩ <;> rw [tmul_mul_tmul, mul_one]
    · rw [h2, tmul_one_one]
    · rw [mul_comm, h2, tmul_one_one]
  · rw [snd_borromeanTangle_tmul, completedPowerForm_toCompletion_tprod]
    simp [Fin.prod_univ_three]
    norm_num

/-- The map `S` enters five times: over `ℚ⟦X⟧`, with twice the identity for `S`, `R = 1` and
`g = 1`, the universal invariant of the Borromean bottom tangle has the value `2⁵ = 32` under the
form induced by the identity. -/
theorem completedPowerForm_snd_borromeanTangle_two_smul_id :
    completedPowerForm ℚ (fun _ : Fin 3 => (LinearMap.id : ℚ⟦X⟧ →ₗ[ℚ⟦X⟧] ℚ⟦X⟧))
      (borromeanTangle ℚ ((2 : ℚ⟦X⟧) • LinearMap.id) (tmul ℚ (1 : ℚ⟦X⟧) 1) 1).2 = 32 := by
  rw [snd_borromeanTangle_tmul, completedPowerForm_toCompletion_tprod]
  simp [Fin.prod_univ_three]
  norm_num

/-! ### A value over the matrices of order two -/

/-- The inverse of the unipotent matrix `(1, 1; 0, 1)` is `(1, -1; 0, 1)`. -/
theorem ringInverse_unipotent :
    Ring.inverse (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) = !![1, -1; 0, 1] := by
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  exact Matrix.inv_eq_right_inv (by simp [Matrix.one_fin_two])

/-- The elements `g⁻¹` and `g` sit on the third strand on the two sides of `S(β₆)`: over the
matrices of order two with entries in `ℚ⟦X⟧`, with the identity for `S`, `R = 1 ⊗ b` and the
two unipotent matrices `b = (1, 0; 1, 1)` and `g = (1, 1; 0, 1)`, the universal invariant of the
Borromean bottom tangle is `b² ⊗ b² ⊗ g⁻¹ b g b`, with the value `-1` under the form induced by
the upper left entry; `g b g⁻¹ b` has the upper left entry `1`. -/
theorem completedPowerForm_snd_borromeanTangle_matrix :
    completedPowerForm ℚ
        (fun _ : Fin 3 => Matrix.entryLinearMap ℚ⟦X⟧ ℚ⟦X⟧ (0 : Fin 2) (0 : Fin 2))
        (borromeanTangle ℚ LinearMap.id
          (tmul ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) !![1, 0; 1, 1]) !![1, 1; 0, 1]).2 = -1 := by
  rw [snd_borromeanTangle_tmul, completedPowerForm_toCompletion_tprod, ringInverse_unipotent]
  simp [Fin.prod_univ_three, Matrix.one_fin_two]

end Hadic.BorromeanTangleSanity
