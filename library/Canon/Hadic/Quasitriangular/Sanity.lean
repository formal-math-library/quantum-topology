/-
Tests for topological universal R-matrices.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.QuadFun
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for topological universal R-matrices

* Link with the algebraic notion: a universal R-matrix of a Hopf algebra over `k⟦X⟧`, in the
  sense of `Hopf.IsUniversalRMatrix`, gives a universal R-matrix in the completed tensor
  square.
* A real example: Sweedler's Hopf algebra over `k⟦X⟧` with the R-matrices `R_a`, in particular
  `R_h` for `a = h`, which depends on `h` and reduces to `R_0` modulo `h`.
* The element `1` is a universal R-matrix exactly for cocommutative coproducts, and it is not
  one for Sweedler's Hopf algebra.
* `0` is never a universal R-matrix, and among the scalars of the trivial Hopf algebra `k⟦X⟧`
  only `1` is one.
* First properties: the form `R Δ(x) R⁻¹ = Δᵒᵖ(x)` of the intertwining law, the quantum
  Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`, and the counit identities
  `(ε ⊗̂ id)(R) = 1 = (id ⊗̂ ε)(R)`.
* An example that is not algebraic: on the polynomial algebra `k⟦X⟧[T]` with `T` primitive, the
  series `exp (h T ⊗̂ T)` is a universal R-matrix, and its truncation `1 + h T ⊗̂ T` is not.
* Neither of the two identities for the coproduct of `R` follows from the other conditions.
-/

namespace Hadic

open PowerSeries TensorProduct

section Link

variable (k : Type*) [CommRing k]

/-- Link with `Hopf.IsUniversalRMatrix`: for a Hopf algebra `A` over `k⟦X⟧` in the algebraic
sense, the canonical map from `A ⊗ A` to the completed tensor square sends a universal R-matrix
to a universal R-matrix for the coproduct followed by that map. -/
theorem isUniversalRMatrix_toCompletion {A : Type*} [Ring A] [HopfAlgebra k⟦X⟧ A]
    {R : A ⊗[k⟦X⟧] A} (hR : Hopf.IsUniversalRMatrix k⟦X⟧ R) :
    IsUniversalRMatrix k
      ((toCompletion k (A ⊗[k⟦X⟧] A)).comp (Bialgebra.comulAlgHom k⟦X⟧ A))
      (toCompletion k (A ⊗[k⟦X⟧] A) R) := by
  refine ⟨hR.isUnit.map _, fun x => ?_, ?_, ?_⟩
  · exact (map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _).symm.trans
      ((congrArg (toCompletion k (A ⊗[k⟦X⟧] A)) (hR.mul_comul x)).trans
        (map_mul (toCompletion k (A ⊗[k⟦X⟧] A)) _ _))
  · exact (congrArg (toCompletion k (completedTensor k A A ⊗[k⟦X⟧] A))
      (hR.map_comp_comulAlgHom_id (toCompletion k (A ⊗[k⟦X⟧] A)))).trans
        (map_mul (toCompletion k (completedTensor k A A ⊗[k⟦X⟧] A)) _ _)
  · exact (congrArg (toCompletion k (A ⊗[k⟦X⟧] completedTensor k A A))
      (hR.map_id_comp_comulAlgHom (toCompletion k (A ⊗[k⟦X⟧] A)))).trans
        (map_mul (toCompletion k (A ⊗[k⟦X⟧] completedTensor k A A)) _ _)

/-- A real example: Sweedler's four-dimensional Hopf algebra over `k⟦X⟧`, which is neither
commutative nor cocommutative, with the R-matrix
`R_a = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + ½ a (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)` for a
power series `a`. For `a = X` the R-matrix depends on `h`. -/
theorem isUniversalRMatrix_sweedler (c : k) (hc : 2 * c = 1) (a : k⟦X⟧) :
    IsUniversalRMatrix k
      ((toCompletion k (Hopf.Sweedler k⟦X⟧ ⊗[k⟦X⟧] Hopf.Sweedler k⟦X⟧)).comp
        (Bialgebra.comulAlgHom k⟦X⟧ (Hopf.Sweedler k⟦X⟧)))
      (toCompletion k (Hopf.Sweedler k⟦X⟧ ⊗[k⟦X⟧] Hopf.Sweedler k⟦X⟧)
        (Hopf.Sweedler.rMatrix (C c) a)) :=
  isUniversalRMatrix_toCompletion k
    (Hopf.Sweedler.isTriangular_rMatrix (by rw [← map_ofNat C 2, ← map_mul, hc, map_one])
      a).toIsUniversalRMatrix

/-- The R-matrices `R_a` of Sweedler's Hopf algebra over `k⟦X⟧` are distinct in the completed
tensor square: `a` is recovered from the coefficient of `x ⊗ x`. In particular `R_h ≠ R_0`. -/
theorem toCompletion_rMatrix_sweedler_injective (c : k) (hc : 2 * c = 1) (a b : k⟦X⟧)
    (h : toCompletion k (Hopf.Sweedler k⟦X⟧ ⊗[k⟦X⟧] Hopf.Sweedler k⟦X⟧)
        (Hopf.Sweedler.rMatrix (C c) a) =
      toCompletion k (Hopf.Sweedler k⟦X⟧ ⊗[k⟦X⟧] Hopf.Sweedler k⟦X⟧)
        (Hopf.Sweedler.rMatrix (C c) b)) : a = b := by
  have key : ∀ d : k⟦X⟧,
      Hopf.Sweedler.tensorCoeff Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffXLin
        (Hopf.Sweedler.rMatrix (C c) d) = C c * d := fun d => by
    simp [Hopf.Sweedler.rMatrix, Hopf.Sweedler.rTensor]
  have h1 := apply_eq_of_toCompletion_eq k _
    (Hopf.Sweedler.tensorCoeff Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffXLin) h
  rw [key, key] at h1
  have h2 : C (2 * c) * a = C (2 * c) * b := by
    rw [map_mul, mul_assoc, mul_assoc, h1]
  rwa [hc, map_one, one_mul, one_mul] at h2

end Link

section One

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The element `1` is a universal R-matrix exactly when the coproduct is cocommutative. -/
theorem isUniversalRMatrix_one_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    IsUniversalRMatrix k Δ 1 ↔ ∀ x : A, completedTensorComm k A A (Δ x) = Δ x := by
  constructor
  · intro h x
    exact ((one_mul _).symm.trans ((h.mul_comul x).trans (mul_one _))).symm
  · intro h
    refine ⟨isUnit_one, fun x => ?_, ?_, ?_⟩
    · exact (one_mul _).trans ((h x).symm.trans (mul_one _).symm)
    · exact (map_one _).trans
        ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm))
    · exact (map_one _).trans
        ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm))

/-- `0` is not a universal R-matrix, whatever the coproduct. -/
theorem not_isUniversalRMatrix_zero [Nontrivial (completedTensor k A A)]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) : ¬ IsUniversalRMatrix k Δ 0 := by
  intro h
  obtain ⟨u, hu⟩ := h.isUnit
  have h1 : (1 : completedTensor k A A) = 0 :=
    (Units.inv_mul u).symm.trans ((congrArg (↑u⁻¹ * ·) hu).trans (mul_zero _))
  exact one_ne_zero h1

/-- If `1` is a universal R-matrix for a coproduct with values in the algebraic tensor square,
the coproduct is cocommutative up to the kernel of the map to the completion. -/
theorem toCompletion_comm_of_isUniversalRMatrix_one (Δ : A →ₐ[k⟦X⟧] A ⊗[k⟦X⟧] A)
    (h : IsUniversalRMatrix k ((toCompletion k (A ⊗[k⟦X⟧] A)).comp Δ) 1) (x : A) :
    toCompletion k (A ⊗[k⟦X⟧] A) (Algebra.TensorProduct.comm k⟦X⟧ A A (Δ x)) =
      toCompletion k (A ⊗[k⟦X⟧] A) (Δ x) :=
  (completedTensorComm_toCompletion k (Δ x)).symm.trans ((isUniversalRMatrix_one_iff k _).1 h x)

/-- For Sweedler's Hopf algebra over `k⟦X⟧`, whose coproduct is not cocommutative, `1` is not a
universal R-matrix. -/
theorem not_isUniversalRMatrix_one_sweedler [Nontrivial k] :
    ¬ IsUniversalRMatrix k
      ((toCompletion k (Hopf.Sweedler k⟦X⟧ ⊗[k⟦X⟧] Hopf.Sweedler k⟦X⟧)).comp
        (Bialgebra.comulAlgHom k⟦X⟧ (Hopf.Sweedler k⟦X⟧))) 1 := by
  intro h
  have h2 := apply_eq_of_toCompletion_eq k _
    (Hopf.Sweedler.tensorCoeff Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffGLin)
    (toCompletion_comm_of_isUniversalRMatrix_one k _ h Hopf.Sweedler.x)
  simp at h2

/-- The trivial Hopf algebra `k⟦X⟧`, whose coproduct is the unit map of the completed tensor
square: a scalar `r` is a universal R-matrix only for `r = 1`. Invertibility and the first
hexagon identity give `r = r²` with `r` a unit. -/
theorem isUniversalRMatrix_algebraMap_iff (r : k⟦X⟧) :
    IsUniversalRMatrix k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧))
      (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) r) ↔ r = 1 := by
  constructor
  · intro h
    have hu : IsUnit (algebraMap k⟦X⟧ k⟦X⟧ r) :=
      (AlgHom.commutes (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
        fun _ _ => Commute.all _ _) r) ▸ h.isUnit.map (completedTensorLift k
          (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧) fun _ _ => Commute.all _ _)
    have h2 : algebraMap k⟦X⟧ (completedTensor k (completedTensor k k⟦X⟧ k⟦X⟧) k⟦X⟧) r =
        algebraMap k⟦X⟧ _ r * algebraMap k⟦X⟧ _ r :=
      (AlgHom.commutes _ r).symm.trans
        (h.comul_fst.trans (congrArg₂ (· * ·) (AlgHom.commutes _ r) (AlgHom.commutes _ r)))
    have h3 : algebraMap k⟦X⟧ k⟦X⟧ r = algebraMap k⟦X⟧ k⟦X⟧ r * algebraMap k⟦X⟧ k⟦X⟧ r :=
      (AlgHom.commutes (completedTensorLift k
        (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
          fun _ _ => Commute.all _ _) (AlgHom.id k⟦X⟧ k⟦X⟧)
            fun _ _ => Commute.all _ _) r).symm.trans
        ((congrArg _ h2).trans ((map_mul _ _ _).trans
          (congrArg₂ (· * ·) (AlgHom.commutes _ r) (AlgHom.commutes _ r))))
    exact (hu.mul_left_cancel ((mul_one _).trans h3)).symm
  · rintro rfl
    have h1 : IsUniversalRMatrix k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) 1 :=
      (isUniversalRMatrix_one_iff k _).2 fun x =>
        AlgHom.commutes (completedTensorComm k k⟦X⟧ k⟦X⟧) x
    exact (map_one (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧))).symm ▸ h1

end One

section Properties

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The definition in the form of the source: an invertible element `R` is a universal R-matrix
exactly when `R Δ(x) R⁻¹ = Δᵒᵖ(x)` for all `x`, `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_units_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (u : (completedTensor k A A)ˣ) :
    IsUniversalRMatrix k Δ (u : completedTensor k A A) ↔
      (∀ x : A, (u : completedTensor k A A) * Δ x * ((u⁻¹ : (completedTensor k A A)ˣ) :
        completedTensor k A A) = completedTensorComm k A A (Δ x)) ∧
      completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (u : completedTensor k A A) =
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (u : completedTensor k A A) *
          completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (u : completedTensor k A A) ∧
      completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (u : completedTensor k A A) =
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (u : completedTensor k A A) *
          completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (u : completedTensor k A A) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, h.comul_fst, h.comul_snd⟩
    exact (congrArg (· * ((u⁻¹ : (completedTensor k A A)ˣ) : completedTensor k A A))
      (h.mul_comul x)).trans ((mul_assoc _ _ _).trans
        ((congrArg (completedTensorComm k A A (Δ x) * ·) (Units.mul_inv u)).trans (mul_one _)))
  · rintro ⟨hc, h1, h2⟩
    refine ⟨u.isUnit, fun x => ?_, h1, h2⟩
    exact ((congrArg (· * (u : completedTensor k A A)) (hc x)).symm.trans
      ((mul_assoc _ _ _).trans
        ((congrArg ((u : completedTensor k A A) * Δ x * ·) (Units.inv_mul u)).trans
          (mul_one _)))).symm

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}

/-- A universal R-matrix intertwines `Δ ⊗̂ id` and `Δᵒᵖ ⊗̂ id` on the completed tensor square:
`R₁₂ (Δ ⊗̂ id)(y) = (Δᵒᵖ ⊗̂ id)(y) R₁₂` in `(A ⊗̂ A) ⊗̂ A`, where `R₁₂ = R ⊗̂ 1`. -/
theorem inl_mul_completedTensorMap_comul (h : IsUniversalRMatrix k Δ R)
    (y : completedTensor k A A) :
    inl k (completedTensor k A A) A R * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) y =
      completedTensorMap k ((completedTensorComm k A A).comp Δ) (AlgHom.id k⟦X⟧ A) y *
        inl k (completedTensor k A A) A R := by
  have e : (LinearMap.mulLeft k⟦X⟧ (inl k (completedTensor k A A) A R)).comp
        (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap =
      (LinearMap.mulRight k⟦X⟧ (inl k (completedTensor k A A) A R)).comp
        (completedTensorMap k ((completedTensorComm k A A).comp Δ)
          (AlgHom.id k⟦X⟧ A)).toLinearMap := by
    refine completedTensor_linearMap_ext k fun a b => ?_
    change inl k (completedTensor k A A) A R * tmul k (Δ a) b =
      tmul k (completedTensorComm k A A (Δ a)) b * inl k (completedTensor k A A) A R
    exact (tmul_mul_tmul k R (Δ a) (1 : A) b).trans
      ((congrArg₂ (tmul k) (h.mul_comul a) ((one_mul b).trans (mul_one b).symm)).trans
        (tmul_mul_tmul k (completedTensorComm k A A (Δ a)) R b (1 : A)).symm)
  exact LinearMap.congr_fun e y

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `(A ⊗̂ A) ⊗̂ A`, where
`R₁₂ = R ⊗̂ 1` and `R₁₃`, `R₂₃` are the images of `R` under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b` and
`a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`. -/
theorem yangBaxter_of_isUniversalRMatrix (h : IsUniversalRMatrix k Δ R) :
    inl k (completedTensor k A A) A R *
        (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R *
          completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R) =
      completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R *
          completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R *
        inl k (completedTensor k A A) A R := by
  have e2 : (completedTensorComm k A A).comp (inl k A A) = inr k A A := AlgHom.ext fun _ => rfl
  have e3 : (completedTensorComm k A A).comp (inr k A A) = inl k A A := AlgHom.ext fun _ => rfl
  have key : completedTensorMap k ((completedTensorComm k A A).comp Δ) (AlgHom.id k⟦X⟧ A) R =
      completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R *
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R :=
    (completedTensorMap_comp_id k (completedTensorComm k A A) Δ R).symm.trans
      ((congrArg (completedTensorMap k (completedTensorComm k A A) (AlgHom.id k⟦X⟧ A))
        h.comul_fst).trans
        ((map_mul _ _ _).trans
          (congrArg₂ (· * ·)
            ((completedTensorMap_comp_id k (completedTensorComm k A A) (inl k A A) R).trans
              (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) e2))
            ((completedTensorMap_comp_id k (completedTensorComm k A A) (inr k A A) R).trans
              (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) e3)))))
  exact (congrArg (inl k (completedTensor k A A) A R * ·) h.comul_fst.symm).trans
    ((inl_mul_completedTensorMap_comul k h R).trans
      (congrArg (· * inl k (completedTensor k A A) A R) key))

/-- The first counit identity of the source, `(ε ⊗̂ id)(R) = 1`: for an algebra map
`ε : A → k⟦X⟧` that is a left counit of the coproduct, `(ε ⊗̂ id) ∘ Δ = 1 ⊗̂ ·`. -/
theorem completedTensorMap_counit_id_of_isUniversalRMatrix (h : IsUniversalRMatrix k Δ R)
    (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ a : A, completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ a) = inr k k⟦X⟧ A a) :
    completedTensorMap k ε (AlgHom.id k⟦X⟧ A) R = 1 := by
  have f1 : (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)).comp Δ = inr k k⟦X⟧ A :=
    AlgHom.ext hε
  have f2 : (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)).comp (inl k A A) =
      (inl k k⟦X⟧ A).comp ε :=
    AlgHom.ext fun _ => rfl
  have f3 : (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)).comp (inr k A A) = inr k k⟦X⟧ A :=
    AlgHom.ext fun a => congrArg (fun r => tmul k r a) (map_one ε)
  have hP : IsUnit (completedTensorMap k (inr k k⟦X⟧ A) (AlgHom.id k⟦X⟧ A) R) :=
    h.isUnit.map _
  have hPQ : completedTensorMap k (inr k k⟦X⟧ A) (AlgHom.id k⟦X⟧ A) R =
      completedTensorMap k ((inl k k⟦X⟧ A).comp ε) (AlgHom.id k⟦X⟧ A) R *
        completedTensorMap k (inr k k⟦X⟧ A) (AlgHom.id k⟦X⟧ A) R :=
    (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) f1).symm.trans
      ((completedTensorMap_comp_id k _ Δ R).symm.trans
        ((congrArg (completedTensorMap k (completedTensorMap k ε (AlgHom.id k⟦X⟧ A))
          (AlgHom.id k⟦X⟧ A)) h.comul_fst).trans
          ((map_mul _ _ _).trans
            (congrArg₂ (· * ·)
              ((completedTensorMap_comp_id k _ (inl k A A) R).trans
                (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) f2))
              ((completedTensorMap_comp_id k _ (inr k A A) R).trans
                (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) f3))))))
  have hQ : completedTensorMap k ((inl k k⟦X⟧ A).comp ε) (AlgHom.id k⟦X⟧ A) R = 1 :=
    (hP.mul_right_cancel ((one_mul _).trans hPQ)).symm
  have hφ : ∀ r : k⟦X⟧, completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε
      (fun _ _ => Commute.all _ _) (inl k k⟦X⟧ A r) = r := fun r =>
    (completedTensorLift_tmul k (AlgHom.id k⟦X⟧ k⟦X⟧) ε (fun _ _ => Commute.all _ _) r 1).trans
      ((congrArg (r * ·) (map_one ε)).trans (mul_one r))
  have f4 : (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε fun _ _ => Commute.all _ _).comp
      ((inl k k⟦X⟧ A).comp ε) = ε :=
    AlgHom.ext fun a => hφ (ε a)
  exact (congrArg (fun φ => completedTensorMap k φ (AlgHom.id k⟦X⟧ A) R) f4).symm.trans
    ((completedTensorMap_comp_id k _ _ R).symm.trans ((congrArg _ hQ).trans (map_one _)))

/-- The second counit identity of the source, `(id ⊗̂ ε)(R) = 1`: for an algebra map
`ε : A → k⟦X⟧` that is a right counit of the coproduct, `(id ⊗̂ ε) ∘ Δ = · ⊗̂ 1`. -/
theorem completedTensorMap_id_counit_of_isUniversalRMatrix (h : IsUniversalRMatrix k Δ R)
    (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ a : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ a) = inl k A k⟦X⟧ a) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) ε R = 1 := by
  have f1 : (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε).comp Δ = inl k A k⟦X⟧ :=
    AlgHom.ext hε
  have f2 : (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε).comp (inr k A A) =
      (inr k A k⟦X⟧).comp ε :=
    AlgHom.ext fun _ => rfl
  have f3 : (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε).comp (inl k A A) = inl k A k⟦X⟧ :=
    AlgHom.ext fun a => congrArg (fun r => tmul k a r) (map_one ε)
  have hP : IsUnit (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A k⟦X⟧) R) :=
    h.isUnit.map _
  have hPQ : completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A k⟦X⟧) R =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) ((inr k A k⟦X⟧).comp ε) R *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A k⟦X⟧) R :=
    (congrArg (fun φ => completedTensorMap k (AlgHom.id k⟦X⟧ A) φ R) f1).symm.trans
      ((completedTensorMap_id_comp k _ Δ R).symm.trans
        ((congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A)
          (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε)) h.comul_snd).trans
          ((map_mul _ _ _).trans
            (congrArg₂ (· * ·)
              ((completedTensorMap_id_comp k _ (inr k A A) R).trans
                (congrArg (fun φ => completedTensorMap k (AlgHom.id k⟦X⟧ A) φ R) f2))
              ((completedTensorMap_id_comp k _ (inl k A A) R).trans
                (congrArg (fun φ => completedTensorMap k (AlgHom.id k⟦X⟧ A) φ R) f3))))))
  have hQ : completedTensorMap k (AlgHom.id k⟦X⟧ A) ((inr k A k⟦X⟧).comp ε) R = 1 :=
    (hP.mul_right_cancel ((one_mul _).trans hPQ)).symm
  have hφ : ∀ r : k⟦X⟧, completedTensorLift k ε (AlgHom.id k⟦X⟧ k⟦X⟧)
      (fun _ _ => Commute.all _ _) (inr k A k⟦X⟧ r) = r := fun r =>
    (completedTensorLift_tmul k ε (AlgHom.id k⟦X⟧ k⟦X⟧) (fun _ _ => Commute.all _ _) 1 r).trans
      ((congrArg (· * r) (map_one ε)).trans (one_mul r))
  have f4 : (completedTensorLift k ε (AlgHom.id k⟦X⟧ k⟦X⟧) fun _ _ => Commute.all _ _).comp
      ((inr k A k⟦X⟧).comp ε) = ε :=
    AlgHom.ext fun a => hφ (ε a)
  exact (congrArg (fun φ => completedTensorMap k (AlgHom.id k⟦X⟧ A) φ R) f4).symm.trans
    ((completedTensorMap_id_comp k _ _ R).symm.trans ((congrArg _ hQ).trans (map_one _)))

end Properties

section Exponential

variable (k : Type*) [CommRing k]

/-- The coproduct of the polynomial algebra `k⟦X⟧[T]` with `T` primitive sends `T` to
`T ⊗̂ 1 + 1 ⊗̂ T`. -/
theorem comul_polynomial_X :
    ((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
          (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))) (Polynomial.X : Polynomial k⟦X⟧) =
      tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) + tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) :=
  (congrArg (toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧))
    (Polynomial.aeval_X _)).trans (map_add _ _ _)

/-- An example that does not come from the algebraic tensor square: on the polynomial algebra
`k⟦X⟧[T]` with `T` primitive, `Δ T = T ⊗ 1 + 1 ⊗ T`, which is the enveloping algebra of a
one-dimensional Lie algebra, the series `R = exp (h T ⊗̂ T)` is a universal R-matrix. It has the
form of the Cartan part `exp (h ∑ cᵢⱼ Hᵢ ⊗̂ Hⱼ)` of the universal R-matrix of a quantum
group. -/
theorem isUniversalRMatrix_exp_polynomial [Algebra ℚ k] :
    IsUniversalRMatrix k
      ((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
          (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧))))
      (exp k ((X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))) := by
  have hΔ := comul_polynomial_X k
  have hc : tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) * tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) =
      tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) * tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) :=
    (inl_mul_inr k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)).trans (inr_mul_inl k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)).symm
  refine ⟨isUnit_exp_smul k _, fun x => ?_, ?_, ?_⟩
  · have hcomm : ((Algebra.TensorProduct.comm k⟦X⟧ (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)).toAlgHom).comp
          (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) + (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧))) =
        Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) + (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)) := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, Polynomial.aeval_X, map_add]
      exact add_comm _ _
    have hco : completedTensorComm k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)
        (((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
          (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))) x) =
        ((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
          (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))) x :=
      (completedTensorComm_toCompletion k _).trans
        (congrArg (toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧))
          (AlgHom.congr_fun hcomm x))
    exact (completion_mul_comm k (fun a b => mul_comm a b) _ _).trans
      (congrArg (· * exp k ((X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))) hco.symm)
  · have hcomm : Commute (tmul k (tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧)) (Polynomial.X : Polynomial k⟦X⟧))
        (tmul k (tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)) (Polynomial.X : Polynomial k⟦X⟧)) :=
      (tmul_mul_tmul k _ _ _ _).trans
        ((congrArg (fun z => tmul k z ((Polynomial.X : Polynomial k⟦X⟧) * Polynomial.X)) hc).trans
          (tmul_mul_tmul k _ _ _ _).symm)
    exact (map_exp_smul k _ _).trans
      ((congrArg (fun z => exp k ((X : k⟦X⟧) • z))
        ((congrArg (fun z => tmul k z (Polynomial.X : Polynomial k⟦X⟧)) hΔ).trans (add_tmul k _ _ _))).trans
        ((exp_smul_add k hcomm).trans
          (congrArg₂ (· * ·)
            (map_exp_smul k (completedTensorMap k (inl k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)) (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧)))
              (tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))).symm
            (map_exp_smul k (completedTensorMap k (inr k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)) (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧)))
              (tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))).symm)))
  · have hcomm : Commute (tmul k (Polynomial.X : Polynomial k⟦X⟧) (tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)))
        (tmul k (Polynomial.X : Polynomial k⟦X⟧) (tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧))) :=
      (tmul_mul_tmul k _ _ _ _).trans
        ((congrArg (fun z => tmul k ((Polynomial.X : Polynomial k⟦X⟧) * Polynomial.X) z) hc.symm).trans
          (tmul_mul_tmul k _ _ _ _).symm)
    exact (map_exp_smul k _ _).trans
      ((congrArg (fun z => exp k ((X : k⟦X⟧) • z))
        ((congrArg (fun z => tmul k (Polynomial.X : Polynomial k⟦X⟧) z) hΔ).trans
          ((tmul_add k _ _ _).trans (add_comm _ _)))).trans
        ((exp_smul_add k hcomm).trans
          (congrArg₂ (· * ·)
            (map_exp_smul k (completedTensorMap k (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧)) (inr k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)))
              (tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))).symm
            (map_exp_smul k (completedTensorMap k (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧)) (inl k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧)))
              (tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))).symm)))

/-- The whole series is needed: the truncation `1 + h T ⊗̂ T` of `exp (h T ⊗̂ T)` is not a
universal R-matrix of the polynomial algebra, the identity `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` fails at
order `h²`. -/
theorem not_isUniversalRMatrix_one_add_polynomial [Nontrivial k] :
    ¬ IsUniversalRMatrix k
      ((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) +
          (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧))))
      (1 + (X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)) := by
  intro h
  have hΔ := comul_polynomial_X k
  have hev : Polynomial.aeval (1 : k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) = 1 := Polynomial.aeval_X _
  have hev1 : Polynomial.aeval (1 : k⟦X⟧) (1 : Polynomial k⟦X⟧) = 1 := map_one _
  have v : ∀ p q : Polynomial k⟦X⟧,
      completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧)) (Polynomial.aeval (1 : k⟦X⟧))
        (fun _ _ => Commute.all _ _) (tmul k p q) =
      Polynomial.aeval (1 : k⟦X⟧) p * Polynomial.aeval (1 : k⟦X⟧) q := fun p q =>
    completedTensorLift_tmul k _ _ _ p q
  have v1 : completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧)) (Polynomial.aeval (1 : k⟦X⟧))
      (fun _ _ => Commute.all _ _)
      (((toCompletion k (Polynomial k⟦X⟧ ⊗[k⟦X⟧] Polynomial k⟦X⟧)).comp
        (Polynomial.aeval ((Polynomial.X : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : Polynomial k⟦X⟧) + (1 : Polynomial k⟦X⟧) ⊗ₜ[k⟦X⟧] (Polynomial.X : Polynomial k⟦X⟧)))) (Polynomial.X : Polynomial k⟦X⟧)) = 2 :=
    (congrArg _ hΔ).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) (v (Polynomial.X : Polynomial k⟦X⟧) 1) (v 1 (Polynomial.X : Polynomial k⟦X⟧))).trans (by rw [hev, hev1, mul_one, one_add_one_eq_two])))
  have v2 : completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧)) (Polynomial.aeval (1 : k⟦X⟧))
      (fun _ _ => Commute.all _ _) (inl k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)) = 1 :=
    (v (Polynomial.X : Polynomial k⟦X⟧) 1).trans (by rw [hev, hev1, mul_one])
  have v3 : completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧)) (Polynomial.aeval (1 : k⟦X⟧))
      (fun _ _ => Commute.all _ _) (inr k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)) = 1 :=
    (v 1 (Polynomial.X : Polynomial k⟦X⟧)).trans (by rw [hev, hev1, mul_one])
  have key : ∀ f : Polynomial k⟦X⟧ →ₐ[k⟦X⟧] completedTensor k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧),
      completedTensorLift k
          (completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧)) (Polynomial.aeval (1 : k⟦X⟧))
            fun _ _ => Commute.all _ _)
          (Polynomial.aeval (1 : k⟦X⟧)) (fun _ _ => Commute.all _ _)
          (completedTensorMap k f (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧))
            (1 + (X : k⟦X⟧) • tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))) =
        1 + X * completedTensorLift k (Polynomial.aeval (1 : k⟦X⟧))
          (Polynomial.aeval (1 : k⟦X⟧)) (fun _ _ => Commute.all _ _) (f (Polynomial.X : Polynomial k⟦X⟧)) := fun f =>
    (congrArg _ ((map_add (completedTensorMap k f (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧))) 1 _).trans
      (congrArg₂ (· + ·) (map_one _) (map_smul _ (X : k⟦X⟧) (tmul k (Polynomial.X : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧)))))).trans
      ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (map_one _)
          ((map_smul _ (X : k⟦X⟧) _).trans
            (congrArg ((X : k⟦X⟧) * ·)
              ((completedTensorLift_tmul k _ _ _ (f (Polynomial.X : Polynomial k⟦X⟧)) (Polynomial.X : Polynomial k⟦X⟧)).trans
                ((congrArg (_ * ·) hev).trans (mul_one _)))))))
  have hfin : (1 : k⟦X⟧) + X * 2 = (1 + X * 1) * (1 + X * 1) :=
    (congrArg (fun z : k⟦X⟧ => 1 + X * z) v1).symm.trans
      ((key _).symm.trans
        ((congrArg _ h.comul_fst).trans
          ((map_mul _ _ _).trans
            (congrArg₂ (· * ·)
              ((key (inl k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧))).trans (congrArg (fun z : k⟦X⟧ => 1 + X * z) v2))
              ((key (inr k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧))).trans (congrArg (fun z : k⟦X⟧ => 1 + X * z) v3))))))
  have h2 : (X : k⟦X⟧) ^ 2 = 0 := by linear_combination -hfin
  have h3 := congrArg (coeff 2) h2
  rw [coeff_X_pow_self, map_zero] at h3
  exact one_ne_zero h3

end Exponential

section Hexagons

open Quad QuadFun

/-- Each identity for the coproduct of `R` is a condition of its own.  In the functions on
`ℤ/2 × ℤ/2`, let `e` be the indicator function of `(1, 1)` and `χ` a non-trivial character.  The
involution `e ⊗̂ χ + (1 - e) ⊗̂ 1` commutes with all coproducts and satisfies
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`, but it is no universal R-matrix, as `e` is not additive; its flip fails
the other identity. -/
theorem not_isUniversalRMatrix_quad (k : Type) [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    ¬ IsUniversalRMatrix k (QuadFun.comul k)
        (tmul k (dirac k (1, 1)) (chi k (1, 0)) + tmul k (1 - dirac k (1, 1)) 1) ∧
      ¬ IsUniversalRMatrix k (QuadFun.comul k)
        (tmul k (chi k (1, 0)) (dirac k (1, 1)) + tmul k 1 (1 - dirac k (1, 1))) := by
  have h2 : (-1 : k⟦X⟧) ≠ 1 := fun h => by
    have h' := congrArg (PowerSeries.constantCoeff (R := k)) h
    rw [map_neg, map_one] at h'
    have : algebraMap ℚ k (-1) = algebraMap ℚ k 1 := by rw [map_neg, map_one]; exact h'
    exact absurd ((algebraMap ℚ k).injective this) (by norm_num)
  have hone : ∀ f g : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧, completedTensorForm k f g 1 = f 1 * g 1 :=
    fun f g => by rw [← tmul_one_one, completedTensorForm_tmul]
  have c1 : chiSgn ((1, 0) : Quad) (0, 1) = -1 := by decide
  constructor
  · intro h
    have h1 := congrArg (completedTensorForm k
      (completedTensorForm k (LinearMap.proj ((1, 0) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)
        (LinearMap.proj ((0, 1) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧))
      (LinearMap.proj ((0, 1) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)) h.comul_fst
    simp [completedTensorMap_tmul, inl_apply, inr_apply, mul_add, add_mul, tmul_mul_tmul,
      completedTensorForm_tmul, hone, completedTensorForm_proj_comul, dirac_apply, chi, c1] at h1
    exact h2 h1
  · intro h
    have h1 := congrArg (completedTensorForm k
      (LinearMap.proj ((0, 1) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)
      (completedTensorForm k (LinearMap.proj ((1, 0) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)
        (LinearMap.proj ((0, 1) : Quad) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧))) h.comul_snd
    simp [completedTensorMap_tmul, inl_apply, inr_apply, mul_add, add_mul, tmul_mul_tmul,
      completedTensorForm_tmul, hone, completedTensorForm_proj_comul, dirac_apply, chi, c1] at h1
    exact h2 h1

end Hexagons

end Hadic
