import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Associator
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique

/-!
# The unit of diagrams

The unit object of a monoidal infinity-category gives a constant diagram `e` of every shape, with
invertible homotopies from `e m` to `m` and from `a e` to `a` that are natural in the shape and
satisfy the triangle.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.UnitData`: the unit, with the object over `[0]` that it comes from.
* `ComplementaryLemmas.CoherentModules.UnitData.exists_leftUnit`,
  `ComplementaryLemmas.CoherentModules.UnitData.exists_rightUnit`: the homotopies.
* `ComplementaryLemmas.CoherentModules.UnitData.triangle`: the triangle.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {π : M ⟶ NDelta.{u} 1} {j : ℕ}

/-- A unit object, with the object over `[0]` that it comes from. -/
structure UnitData (p : A ⟶ NDelta.{u} 1) (e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌) where
  /-- The object over `[0]`. -/
  source : (Δ[0] : SSet.{u}) ⟶ (fibre p (pt 0) : SSet.{u})
  /-- The arrow to the unit object. -/
  arrow : ob source ⟶ ob (SSet.const e : Δ[0] ⟶ (fibre p (pt 1) : SSet.{u}))
  isCoOver : IsCoOver (baseFunctor (powerProj Δ[0] p)) (![0, 0] : Fin 2 → Fin 1) arrow

/-- A unit object of a monoidal infinity-category comes from an object over `[0]`. -/
theorem nonempty_unitData {e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌} (he : IsMonoidalUnit p e) :
    Nonempty (UnitData p e) := by
  obtain ⟨hp, U, y, f, hU, hf⟩ := he
  have h : AreNaturallyEquivalent (SSet.const y ≫ U : Δ[0] ⟶ _) (SSet.const e) := by
    rw [const_comp]
    exact FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge hf
  obtain ⟨ν, hν⟩ := exists_isCoOver_associated (θ := ![0, 0]) hp.isCoCartesianFibration
    (fun _ _ _ => by simp) (edgeOf_eq _ (by intro i; fin_cases i <;> rfl)) hU h
  exact ⟨⟨_, ν, hν⟩⟩

namespace UnitData

variable {e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌} (U : UnitData p e) {K L : SSet.{u}}

/-- The terminal map. -/
abbrev toPt (K : SSet.{u}) : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The unit object as a constant diagram. -/
noncomputable def map (K : SSet.{u}) :
    ob (toPt K ≫ U.source) ⟶ ob (SSet.const e : K ⟶ (fibre p (pt 1) : SSet.{u})) :=
  res (toPt K) rfl rfl U.arrow

variable (hp : IsDeltaMonoidal 1 p) (𝒮 : Setting p r π j)
  {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
  {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶ (fibre π (pt j) : SSet.{u})}
  (C : TensorData (selfSetting hp).over T) (D : TensorData 𝒮.over S) {K L : SSet.{u}}

include hp in
/-- The arrow of the unit is cocartesian. -/
theorem isCoOver_map (K : SSet.{u}) :
    IsCoOver (baseFunctor (powerProj K p)) (![0, 0] : Fin 2 → Fin 1) (U.map K) :=
  isCoOver_res hp.isCoCartesianFibration (toPt K) rfl rfl U.isCoOver

/-- The arrow from `e m` to `m`, for the unit object `e` and a diagram `m`. -/
def IsLeftUnit (m : K ⟶ (fibre π (pt j) : SSet.{u}))
    (l : ob (lift (SSet.const e) m ≫ S) ⟶ ob m) : Prop :=
  Operation.IsLeftUnit (baseFunctor (powerProj K p)) j (U.map K) (D.op 𝒮 (SSet.const e) m rfl) l

/-- The arrow from `a e` to `a`, for the unit object `e` and a diagram `a`. -/
def IsRightUnit (a : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (ρ : ob (lift a (SSet.const e) ≫ T) ⟶ ob a) : Prop :=
  Operation.IsRightUnit (baseFunctor (powerProj K p)) (U.map K)
    (C.op (selfSetting hp) a (SSet.const e) rfl) ρ

include hp in
/-- The arrow of the unit is natural in the shape. -/
theorem res_map (i : L ⟶ K) : res i rfl rfl (U.map K) = U.map L := by
  have := (isCoCartesianFibration_powerProj Δ[0] p hp.isCoCartesianFibration).quasicategory_nDelta
  exact res_res i (toPt K) rfl rfl rfl rfl rfl U.arrow

include hp in
/-- The left unit is natural in the shape. -/
theorem isLeftUnit_res {m : K ⟶ (fibre π (pt j) : SSet.{u})}
    {l : ob (lift (SSet.const e) m ≫ S) ⟶ ob m} (hl : U.IsLeftUnit 𝒮 D m l) (i : L ⟶ K) :
    U.IsLeftUnit 𝒮 D (i ≫ m) (res i rfl rfl l) := by
  have h := (TensorData.restrict 𝒮 i).isLeftUnit (𝒮.hasPairs K) (𝒮.hasPairs L)
    (hasEmpty (isDeltaMonoidal_powerProj K hp)) (hasEmpty (isDeltaMonoidal_powerProj L hp))
    (U.isCoOver_map hp K) (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D _)
    (TensorData.isImage_op 𝒮 D i _) hl
  have e : (TensorData.restrict 𝒮 i).base.map (U.map K) = U.map L := U.res_map hp i
  rw [e] at h
  exact h

/-- The right unit is natural in the shape. -/
theorem isRightUnit_res {a : K ⟶ (fibre p (pt 1) : SSet.{u})}
    {ρ : ob (lift a (SSet.const e) ≫ T) ⟶ ob a} (hρ : U.IsRightUnit hp C a ρ) (i : L ⟶ K) :
    U.IsRightUnit hp C (i ≫ a) (res i rfl rfl ρ) := by
  have h := (TensorData.restrict (selfSetting hp) i).isRightUnit
    (hasPairs_self (isDeltaMonoidal_powerProj K hp))
    (hasPairs_self (isDeltaMonoidal_powerProj L hp))
    (hasEmpty (isDeltaMonoidal_powerProj K hp)) (hasEmpty (isDeltaMonoidal_powerProj L hp))
    (U.isCoOver_map hp K) (TensorData.isTensor_op _ C _) (TensorData.isTensor_op _ C _)
    (TensorData.isBaseImage_op (selfSetting hp) hp C i rfl) hρ
  have e : (TensorData.restrict (selfSetting hp) i).base.map (U.map K) = U.map L := U.res_map hp i
  rw [e] at h
  exact h

include hp in
/-- The left unit exists. -/
theorem exists_leftUnit (m : K ⟶ (fibre π (pt j) : SSet.{u})) :
    ∃ (H : K ⊗ Δ[1] ⟶ (fibre π (pt j) : SSet.{u})) (h₀ : ι₀ ≫ H = lift (SSet.const e) m ≫ S)
      (h₁ : ι₁ ≫ H = m), IsInvertibleTransformation H ∧ U.IsLeftUnit 𝒮 D m (vert H h₀ h₁) := by
  have := 𝒮.quasicategory K
  have hE := TensorData.isTensor_op 𝒮 D (rfl : lift (SSet.const e) m ≫ S = _)
  obtain ⟨l, hl, h⟩ := Operation.exists_isLeftUnit (hasEmpty (isDeltaMonoidal_powerProj K hp))
    (𝒮.hasPairs K) (U.isCoOver_map hp K) hE hE.right.isOver.target
  have hl' := h.isOver
  rw [TensorData.functor_comp] at hl'
  obtain ⟨H, h₀, h₁, rfl⟩ := exists_vert hl'
  exact ⟨H, h₀, h₁, isInvertibleTransformation_of_isIso 𝒮.isCoCartesianFibration hl, h⟩

/-- The right unit exists. -/
theorem exists_rightUnit (a : K ⟶ (fibre p (pt 1) : SSet.{u})) :
    ∃ (H : K ⊗ Δ[1] ⟶ (fibre p (pt 1) : SSet.{u})) (h₀ : ι₀ ≫ H = lift a (SSet.const e) ≫ T)
      (h₁ : ι₁ ≫ H = a), IsInvertibleTransformation H ∧ U.IsRightUnit hp C a (vert H h₀ h₁) := by
  have := (selfSetting hp).quasicategory K
  have hE := TensorData.isTensor_op (selfSetting hp) C (rfl : lift a (SSet.const e) ≫ T = _)
  obtain ⟨l, hl, h⟩ := Operation.exists_isRightUnit (hasEmpty (isDeltaMonoidal_powerProj K hp))
    (hasPairs_self (isDeltaMonoidal_powerProj K hp)) (U.isCoOver_map hp K) hE
  obtain ⟨H, h₀, h₁, rfl⟩ := exists_vert h.isOver
  exact ⟨H, h₀, h₁, isInvertibleTransformation_of_isIso hp.isCoCartesianFibration hl, h⟩

variable {hp 𝒮 C D U} in
/-- The triangle, for homotopies. -/
theorem triangle {a : K ⟶ (fibre p (pt 1) : SSet.{u})} {m : K ⟶ (fibre π (pt j) : SSet.{u})}
    {H : K ⊗ Δ[1] ⟶ (fibre p (pt 1) : SSet.{u})} {h₀ : ι₀ ≫ H = lift a (SSet.const e) ≫ T}
    {h₁ : ι₁ ≫ H = a} (hρ : U.IsRightUnit hp C a (vert H h₀ h₁))
    {H₁ H₂ : K ⊗ Δ[1] ⟶ (fibre π (pt j) : SSet.{u})} {a₁ : ι₀ ≫ H₁ = lift (SSet.const e) m ≫ S}
    {b₁ : ι₁ ≫ H₁ = m} (hl : U.IsLeftUnit 𝒮 D m (vert H₁ a₁ b₁))
    {a₂ : ι₀ ≫ H₂ = lift (lift a (SSet.const e) ≫ T) m ≫ S}
    {b₂ : ι₁ ≫ H₂ = lift a (lift (SSet.const e) m ≫ S) ≫ S}
    (hβ : TensorData.IsAssociator hp 𝒮 C D a (SSet.const e) m (vert H₂ a₂ b₂)) :
    vert (lift H (fst K Δ[1] ≫ m) ≫ S) (u := lift (lift a (SSet.const e) ≫ T) m ≫ S)
        (v := lift a m ≫ S) (by rw [← h₀]; rfl) (by rw [← h₁]; rfl) =
      vert H₂ a₂ b₂ ≫ vert (lift (fst K Δ[1] ≫ a) H₁ ≫ S) (by rw [← a₁]; rfl)
        (by rw [← b₁]; rfl) := by
  have k₁ := TensorData.isMap_op 𝒮 D (rfl : lift (lift a (SSet.const e) ≫ T) m ≫ S = _)
    (rfl : lift a m ≫ S = _) h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ m)
  have k₂ := TensorData.isMap_op 𝒮 D (rfl : lift a (lift (SSet.const e) m ≫ S) ≫ S = _)
    (rfl : lift a m ≫ S = _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ a) a₁ b₁
  rw [vert_fst] at k₁ k₂
  exact Operation.triangle (hasEmpty (isDeltaMonoidal_powerProj K hp))
    (hasPairs_self (isDeltaMonoidal_powerProj K hp)) (𝒮.hasPairs K) (U.isCoOver_map hp K)
    (TensorData.isTensor_op _ C _) (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D _)
    (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D _) hβ hρ hl k₁ k₂

end UnitData

end CoherentModules

end ComplementaryLemmas
