import Canon.AlgebraicTopology.Chromatic.Localization

noncomputable section

universe u

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.Chromatic.Localization

/-- The zero multiplicative cohomology theory, `Aⁿ(X, Y) = 0`. It is the only kind of
`MultiplicativeCohomologyTheory` the library can build. -/
def zeroMCT : MultiplicativeCohomologyTheory.{0} where
  A _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{1})
  δ _ := { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  excision _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  additive _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul _ _ _ _ _ := 0
  one _ := 0
  one_mul _ _ _ _ := rfl
  mul_one _ _ _ _ := rfl
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  mul_comm _ _ _ _ _ _ _ _ := rfl
  map_mul := by intros; rfl
  map_one _ := rfl

/-- Obstruction: the zero theory cannot be the `E` of a Lubin–Tate spectrum. `π₀` of it is the
zero ring, which is not local. -/
theorem not_isLocalRing_zeroMCT : ¬ IsLocalRing (zeroMCT.coeff 0) := fun h ↦
  haveI : Subsingleton (zeroMCT.coeff 0) := inferInstanceAs (Subsingleton PUnit)
  not_nontrivial _ h.toNontrivial

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {P : Operad.EInfinityPair.{u}} {U : D ⥤ C} [U.LaxMonoidal]

end HT.Witnesses.AlgebraicTopology.Chromatic.Localization
