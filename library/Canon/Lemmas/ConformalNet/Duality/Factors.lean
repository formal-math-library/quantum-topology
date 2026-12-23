import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# The factors of a tensor product of nets

A tensor product of nets receives each of its factors by a natural normal homomorphism, and the
two factors commute and generate.

## Main results

* `ConformalNet.Net.TensorProduct.first`, `ConformalNet.Net.TensorProduct.second`: the factors.
* `ConformalNet.Net.TensorProduct.commute_of_factors`: the factors generate.
-/

universe u

open VonNeumannAlgebra

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The two factors of a spatial tensor product commute. -/
theorem commute_leftFactor_rightFactor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (x : M.toStarSubalgebra) (y : N.toStarSubalgebra) :
    Commute (leftFactor N x) (rightFactor M y) :=
  Subtype.ext (HilbertTensor.ext fun u v => by simp [leftFactor, rightFactor])

end VonNeumannAlgebra

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net.TensorProduct

variable {A B T : Net} (τ : TensorProduct A B T) {I J : Interval}

/-- A bijective identification of the tensor product has a normal inverse. -/
theorem exists_symm (K : Interval) :
    ∃ σ : NormalStarAlgHom (spatialTensor (A.alg K).alg (B.alg K).alg) (T.alg K).alg,
      (∀ w, τ.iso K (σ w) = w) ∧ ∀ z, σ (τ.iso K z) = z := by
  obtain ⟨σ, h₁, h₂⟩ := (τ.iso K).exists_inverse (τ.bijective K)
  exact ⟨σ, fun w => congrFun (congrArg (fun ρ => (ρ.toStarAlgHom : _ → _)) h₂) w,
    fun z => congrFun (congrArg (fun ρ => (ρ.toStarAlgHom : _ → _)) h₁) z⟩

/-- The first factor of the tensor product. -/
def first (K : Interval) : NormalStarAlgHom (A.alg K).alg (T.alg K).alg :=
  (τ.exists_symm K).choose.comp (leftFactorHom _ _)

/-- The second factor of the tensor product. -/
def second (K : Interval) : NormalStarAlgHom (B.alg K).alg (T.alg K).alg :=
  (τ.exists_symm K).choose.comp (rightFactorHom _ _)

/-- The first factor is `x ↦ x ⊗ 1`. -/
theorem iso_first (K : Interval) (x : (A.alg K).Elements) :
    τ.iso K (τ.first K x) = leftFactor _ x :=
  (τ.exists_symm K).choose_spec.1 _

/-- The second factor is `y ↦ 1 ⊗ y`. -/
theorem iso_second (K : Interval) (y : (B.alg K).Elements) :
    τ.iso K (τ.second K y) = rightFactor _ y :=
  (τ.exists_symm K).choose_spec.1 _

/-- The first factor is natural. -/
theorem map_first (f : Interval.Emb I J) (x : (A.alg I).Elements) :
    T.map f (τ.first I x) = τ.first J (A.map f x) :=
  (τ.bijective J).1 ((τ.map_left f _ x (τ.iso_first I x)).trans (τ.iso_first J _).symm)

/-- The second factor is natural. -/
theorem map_second (f : Interval.Emb I J) (y : (B.alg I).Elements) :
    T.map f (τ.second I y) = τ.second J (B.map f y) :=
  (τ.bijective J).1 ((τ.map_right f _ y (τ.iso_second I y)).trans (τ.iso_second J _).symm)

/-- The two factors commute. -/
theorem commute_first_second (K : Interval) (x : (A.alg K).Elements) (y : (B.alg K).Elements) :
    Commute (τ.first K x) (τ.second K y) :=
  (commute_leftFactor_rightFactor x y).map (τ.exists_symm K).choose.toStarAlgHom

/-- What commutes with a normal representation of both factors, and so does its adjoint, commutes
with the whole representation. -/
theorem commute_of_factors {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (K : Interval) (π : (T.alg K).Elements →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hπ : IsNormalMap fun z => π z) {S : Set (G →L[ℂ] G)} (hS : ∀ t ∈ S, star t ∈ S)
    (h₁ : ∀ x, ∀ t ∈ S, Commute t (π (τ.first K x)))
    (h₂ : ∀ y, ∀ t ∈ S, Commute t (π (τ.second K y))) (z : (T.alg K).Elements) :
    ∀ t ∈ S, Commute t (π z) := by
  obtain ⟨σ, hσ₁, hσ₂⟩ := τ.exists_symm K
  have hl : ∀ x, σ (leftFactor _ x) = τ.first K x := fun x =>
    (τ.bijective K).1 ((hσ₁ _).trans (τ.iso_first K x).symm)
  have hr : ∀ y, σ (rightFactor _ y) = τ.second K y := fun y =>
    (τ.bijective K).1 ((hσ₁ _).trans (τ.iso_second K y).symm)
  have h := IsNormalMap.apply_mem_of_generators le_rfl (π.comp σ.toStarAlgHom) (hπ.comp σ)
    (ofCommutant S) (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl,
          (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
        show t * π (σ _) = π (σ _) * t
        rw [hl]
        exact h₁ _ t ht
      · refine ⟨rightFactor _ ⟨y, hy⟩, rfl,
          (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
        show t * π (σ _) = π (σ _) * t
        rw [hr]
        exact h₂ _ t ht) (τ.iso K z)
  intro t ht
  have h' := (mem_ofCommutant_of_star_mem hS).1 h t ht
  have h'' : t * π (σ (τ.iso K z)) = π (σ (τ.iso K z)) * t := h'
  rw [hσ₂] at h''
  exact h''

end Net.TensorProduct

end ConformalNet
