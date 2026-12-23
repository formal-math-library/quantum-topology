import Canon.AlgebraicTopology.EllipticCohomology.TMF.LevelStructure

noncomputable section

universe u

open CategoryTheory Opposite TopPair AlgebraicGeometry AlgebraicGeometry.EllipticCurve

namespace HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.LevelStructure

/-- The zero theory. -/
def zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- A ring isomorphism between zero rings. -/
def ringEquivOfSubsingleton (A B : Type*) [Semiring A] [Semiring B] [Subsingleton A]
    [Subsingleton B] : A ≃+* B where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _

end HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.LevelStructure
