import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace ProjectionWidening

/-- The constant family: every `Bord^def_1(D)` is `FGModuleCat ℚ` and every `h_*` is the identity
functor (not the print's decorated defect bordism categories).
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def constFamily : DefectBordismFamily.{0, 1, 0} 0 where
  Bord _ := FGModuleCat.{0} ℚ
  rigid _ := BraidedCategory.rigidCategoryOfRightRigidCategory
  map _ := 𝟭 _
  braided _ := inferInstance
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  isMonoidal_mapId _ := ⟨by simp, fun _ _ => by simp⟩
  isMonoidal_mapComp _ _ := ⟨by simp, fun _ _ => by simp⟩
  mapId_app _ _ := ⟨rfl, rfl⟩
  mapComp_app _ _ _ := ⟨rfl, rfl⟩

/-- `1`-dimensional defect data: line labels `Bool`, no point labels.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def boolLine : DefectData.{0} 1 :=
  (⟨(⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L}), PEmpty,
    ⟨PEmpty.elim, fun x => x.elim⟩⟩ : (defectLevel 0).NextData)

/-- `1`-dimensional defect data: line labels `Bool × Bool`, no point labels.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def pairLine : DefectData.{0} 1 :=
  (⟨(⟨Bool × Bool, ⟨(true, true)⟩⟩ : {L : Type // Nonempty L}), PEmpty,
    ⟨PEmpty.elim, fun x => x.elim⟩⟩ : (defectLevel 0).NextData)

/-- The morphism `pairLine → boolLine` that keeps the second coordinate of a line label.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def keepSnd : pairLine ⟶ boolLine :=
  ⟨fun j => match j with
    | 0 => fun x => x
    | 1 => fun x => (x : Bool × Bool).2
    | _ + 2 => fun x => x, ⟨trivial, fun x => (x : PEmpty).elim⟩⟩

/-- The morphism `pairLine → boolLine` that keeps the first coordinate of a line label.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def keepFst : pairLine ⟶ boolLine :=
  ⟨fun j => match j with
    | 0 => fun x => x
    | 1 => fun x => (x : Bool × Bool).1
    | _ + 2 => fun x => x, ⟨trivial, fun x => (x : PEmpty).elim⟩⟩

/-- The cone `(pairLine, keepSnd, keepFst)` over `(boolLine, boolLine)`: the legs swapped.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def swappedCone : BinaryFan boolLine boolLine := BinaryFan.mk keepSnd keepFst

/-- The swapped cone is a product cone, so it meets the hypothesis `IsTensorProduct` of `P`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
theorem isTensorProduct_swappedCone : DefectData.IsTensorProduct swappedCone :=
  ⟨BinaryFan.IsLimit.mk _
    (fun f g => ⟨fun j => match j with
      | 0 => fun x => f.1 0 x
      | 1 => fun x => (g.1 1 x, f.1 1 x)
      | _ + 2 => fun x => x, ⟨trivial, fun x => (f.1 0 x : PEmpty).elim⟩⟩)
    (fun f g => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, x => exact (f.1 0 x : PEmpty).elim
      | 1, _ => rfl
      | _ + 2, x => exact (x : PEmpty).elim)
    (fun f g => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, x => exact (f.1 0 x : PEmpty).elim
      | 1, _ => rfl
      | _ + 2, x => exact (x : PEmpty).elim)
    (fun f g m h₁ h₂ => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, x => exact (f.1 0 x : PEmpty).elim
      | 1, x =>
        exact Prod.ext (congrFun (congrFun (congrArg Subtype.val h₂) 1) x)
          (congrFun (congrFun (congrArg Subtype.val h₁) 1) x)
      | _ + 2, x => exact (x : PEmpty).elim)⟩

/-- The declaration holds of the instance: `P` along the swapped cone is defined, sends `M` to
`(M, M)` (the family's `h_*` are identities, so every fan gives `(M, M)`), is strong monoidal
(`instMonoidalProjection`) and
symmetric for the componentwise braiding (`projection_isBraidedMonoidal`).
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.
Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
theorem projection_swappedCone (M : constFamily.Bord swappedCone.pt) :
    (constFamily.projection swappedCone isTensorProduct_swappedCone).obj M = (M, M) ∧
      letI := DefectBordismFamily.braidedCategoryProd (C := constFamily.Bord boolLine)
        (C' := constFamily.Bord boolLine)
      (constFamily.projection swappedCone isTensorProduct_swappedCone).IsBraidedMonoidal :=
  ⟨rfl, constFamily.projection_isBraidedMonoidal swappedCone isTensorProduct_swappedCone⟩

/-- Unfolds `keepSnd` only: it says nothing of `projection`, and `IsTensorProduct` holds at this
cone. In the source, `p₁` keeps the `D`-decoration (the first coordinate) and forgets the
`D'`-decoration; the first leg of the swapped cone sends the
line label `(true, false)` to `false`, not to its first coordinate `true`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.
Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
theorem swappedCone_fst_ne_forget :
    swappedCone.fst.1 1 ((true, false) : Bool × Bool) ≠ ((true, false) : Bool × Bool).1 :=
  fun h => Bool.noConfusion (h : false = true)

/-- The morphism `boolLine → boolLine` that negates the line labels.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.

Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
def notHom : boolLine ⟶ boolLine :=
  ⟨fun j => match j with
    | 0 => fun x => x
    | 1 => fun x => (!x : Bool)
    | _ + 2 => fun x => x, ⟨trivial, fun x => (x : PEmpty).elim⟩⟩

/-- `pairingAlongFan` is defined on the diagonal fan `(boolLine, 𝟙, 𝟙)` and is the diagonal
`M ↦ (M, M)` there; that fan is no tensor product `D ⊗ D` (the pair `(𝟙, notHom)` has no
mediating map), so `DefectData.IsTensorProduct`, the module's rendering of the print's hypothesis on
the fan, fails.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, eq. (2.46), pdf p. 21.
Catalogue: qt-con-forgetful-projection-functor-on-the-tensor-product-defect-bo. -/
theorem pairingAlongFan_diag (M : constFamily.Bord boolLine) :
    (constFamily.pairingAlongFan (BinaryFan.mk (𝟙 boolLine) (𝟙 boolLine))).obj M = (M, M) ∧
      ¬ DefectData.IsTensorProduct (BinaryFan.mk (𝟙 boolLine) (𝟙 boolLine)) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨l⟩
  have h₁ := l.fac (BinaryFan.mk (𝟙 boolLine) notHom) ⟨WalkingPair.left⟩
  have h₂ := l.fac (BinaryFan.mk (𝟙 boolLine) notHom) ⟨WalkingPair.right⟩
  have e₁ := congrFun (congrFun (congrArg Subtype.val h₁) 1) (true : Bool)
  have e₂ := congrFun (congrFun (congrArg Subtype.val h₂) 1) (true : Bool)
  exact Bool.noConfusion (show true = false from e₁.symm.trans e₂)

end ProjectionWidening
