import Canon.Lemmas.ComplementaryLemmas.CoherentModules.TensorExistence

/-!
# The associator of diagrams

For diagrams `a`, `b` in a monoidal infinity-category and `m` in an infinity-category tensored over
it there is an invertible homotopy from `(a b) m` to `a (b m)`.  It is natural in the shape of the
diagrams and satisfies the pentagon.

## Main results

* `ComplementaryLemmas.CoherentModules.TensorData.exists_associator`: the homotopy.
* `ComplementaryLemmas.CoherentModules.TensorData.isAssociator_res`: it is natural.
* `ComplementaryLemmas.CoherentModules.TensorData.pentagon`: the pentagon.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

namespace TensorData

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {π : M ⟶ NDelta.{u} 1} {j : ℕ}
  (hp : IsDeltaMonoidal 1 p) (𝒮 : Setting p r π j)
  {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
  {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶ (fibre π (pt j) : SSet.{u})}
  (C : TensorData (selfSetting hp).over T) (D : TensorData 𝒮.over S) {K L : SSet.{u}}

/-- The arrow from `(a b) m` to `a (b m)`, for diagrams `a`, `b` and `m`. -/
def IsAssociator (a b : K ⟶ (fibre p (pt 1) : SSet.{u})) (m : K ⟶ (fibre π (pt j) : SSet.{u}))
    (β : ob (lift (lift a b ≫ T) m ≫ S) ⟶ ob (lift a (lift b m ≫ S) ≫ S)) : Prop :=
  Operation.IsAssociator (baseFunctor (powerProj K p)) j (C.op (selfSetting hp) a b rfl)
    (D.op 𝒮 (lift a b ≫ T) m rfl) (D.op 𝒮 b m rfl) (D.op 𝒮 a (lift b m ≫ S) rfl) β

/-- The associator is natural in the shape. -/
theorem isAssociator_res {a b : K ⟶ (fibre p (pt 1) : SSet.{u})}
    {m : K ⟶ (fibre π (pt j) : SSet.{u})}
    {β : ob (lift (lift a b ≫ T) m ≫ S) ⟶ ob (lift a (lift b m ≫ S) ≫ S)}
    (hβ : IsAssociator hp 𝒮 C D a b m β) (i : L ⟶ K) :
    IsAssociator hp 𝒮 C D (i ≫ a) (i ≫ b) (i ≫ m) (res i rfl rfl β) := by
  exact (restrict 𝒮 i).isAssociator (𝒮.hasPairs K) (hasPairs_self (isDeltaMonoidal_powerProj L hp))
    (𝒮.hasPairs L) (isTensor_op _ C _) (isTensor_op _ D _) (isTensor_op _ D _) (isTensor_op _ D _)
    (isTensor_op _ C _) (isTensor_op _ D _) (isTensor_op _ D _) (isTensor_op _ D _)
    (isBaseImage_op 𝒮 hp C i rfl) (isImage_op 𝒮 D i _) (isImage_op 𝒮 D i _) (isImage_op 𝒮 D i _) hβ

/-- The associator exists. -/
theorem exists_associator (a b : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (m : K ⟶ (fibre π (pt j) : SSet.{u})) :
    ∃ (H : K ⊗ Δ[1] ⟶ (fibre π (pt j) : SSet.{u})) (h₀ : ι₀ ≫ H = lift (lift a b ≫ T) m ≫ S)
      (h₁ : ι₁ ≫ H = lift a (lift b m ≫ S) ≫ S),
        IsInvertibleTransformation H ∧ IsAssociator hp 𝒮 C D a b m (vert H h₀ h₁) := by
  have := 𝒮.quasicategory K
  obtain ⟨β, hβ, h⟩ := Operation.exists_isAssociator
    (hasPairs_self (isDeltaMonoidal_powerProj K hp)) (𝒮.hasPairs K)
    (isTensor_op (selfSetting hp) C (rfl : lift a b ≫ T = _))
    (isTensor_op 𝒮 D (rfl : lift (lift a b ≫ T) m ≫ S = _))
    (isTensor_op 𝒮 D (rfl : lift b m ≫ S = _))
    (isTensor_op 𝒮 D (rfl : lift a (lift b m ≫ S) ≫ S = _))
    (isTensor_op 𝒮 D (rfl : lift b m ≫ S = _)).right.isOver.target
  have hβ' := h.isOver
  rw [functor_comp] at hβ'
  obtain ⟨H, h₀, h₁, rfl⟩ := exists_vert hβ'
  exact ⟨H, h₀, h₁, isInvertibleTransformation_of_isIso 𝒮.isCoCartesianFibration hβ, h⟩

variable {hp 𝒮 C D} in
/-- The pentagon, for homotopies. -/
theorem pentagon {a b c : K ⟶ (fibre p (pt 1) : SSet.{u})} {m : K ⟶ (fibre π (pt j) : SSet.{u})}
    {H : K ⊗ Δ[1] ⟶ (fibre p (pt 1) : SSet.{u})} {h₀ : ι₀ ≫ H = lift (lift a b ≫ T) c ≫ T}
    {h₁ : ι₁ ≫ H = lift a (lift b c ≫ T) ≫ T}
    (hα : IsAssociator hp (selfSetting hp) C C a b c (vert H h₀ h₁))
    {H₁ H₂ H₃ H₄ : K ⊗ Δ[1] ⟶ (fibre π (pt j) : SSet.{u})}
    {a₁ : ι₀ ≫ H₁ = lift (lift (lift a b ≫ T) c ≫ T) m ≫ S}
    {b₁ : ι₁ ≫ H₁ = lift (lift a b ≫ T) (lift c m ≫ S) ≫ S}
    (e₁ : IsAssociator hp 𝒮 C D (lift a b ≫ T) c m (vert H₁ a₁ b₁))
    {a₂ : ι₀ ≫ H₂ = lift (lift a b ≫ T) (lift c m ≫ S) ≫ S}
    {b₂ : ι₁ ≫ H₂ = lift a (lift b (lift c m ≫ S) ≫ S) ≫ S}
    (e₂ : IsAssociator hp 𝒮 C D a b (lift c m ≫ S) (vert H₂ a₂ b₂))
    {a₃ : ι₀ ≫ H₃ = lift (lift a (lift b c ≫ T) ≫ T) m ≫ S}
    {b₃ : ι₁ ≫ H₃ = lift a (lift (lift b c ≫ T) m ≫ S) ≫ S}
    (e₃ : IsAssociator hp 𝒮 C D a (lift b c ≫ T) m (vert H₃ a₃ b₃))
    {a₄ : ι₀ ≫ H₄ = lift (lift b c ≫ T) m ≫ S} {b₄ : ι₁ ≫ H₄ = lift b (lift c m ≫ S) ≫ S}
    (e₄ : IsAssociator hp 𝒮 C D b c m (vert H₄ a₄ b₄)) :
    vert H₁ a₁ b₁ ≫ vert H₂ a₂ b₂ =
      vert (lift H (fst K Δ[1] ≫ m) ≫ S) (v := lift (lift a (lift b c ≫ T) ≫ T) m ≫ S)
        (by rw [← h₀]; rfl) (by rw [← h₁]; rfl) ≫
        vert H₃ a₃ b₃ ≫ vert (lift (fst K Δ[1] ≫ a) H₄ ≫ S) (by rw [← a₄]; rfl)
          (by rw [← b₄]; rfl) := by
  have k₁ := isMap_op 𝒮 D (rfl : lift (lift (lift a b ≫ T) c ≫ T) m ≫ S = _)
    (rfl : lift (lift a (lift b c ≫ T) ≫ T) m ≫ S = _) h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ m)
  have k₂ := isMap_op 𝒮 D (rfl : lift a (lift (lift b c ≫ T) m ≫ S) ≫ S = _)
    (rfl : lift a (lift b (lift c m ≫ S) ≫ S) ≫ S = _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ a) a₄ b₄
  rw [vert_fst] at k₁ k₂
  exact Operation.pentagon (hasPairs_self (isDeltaMonoidal_powerProj K hp)) (𝒮.hasPairs K)
    (isTensor_op _ C _) (isTensor_op _ C _) (isTensor_op _ C _) (isTensor_op _ C _)
    (isTensor_op _ D _) (isTensor_op _ D _) (isTensor_op _ D _) (isTensor_op _ D _)
    (isTensor_op _ D _) (isTensor_op _ D _) (isTensor_op _ D _) hα e₁ e₂ k₁ e₃ e₄ k₂
    (isTensor_op 𝒮 D (rfl : lift c m ≫ S = _)).right.isOver.target

end TensorData

end CoherentModules

end ComplementaryLemmas
