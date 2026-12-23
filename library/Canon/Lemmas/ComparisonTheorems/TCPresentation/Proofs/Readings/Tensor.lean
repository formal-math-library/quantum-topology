/-
The algebra of a finite tensor category is written by the collage of its code.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.Strings
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic

/-!
# The algebra of a finite tensor category is written by its collage

The collage on `[0]` of a finite tensor category `C` consists of the coded category that is
equivalent to `C` as a monoidal category.  So it writes the associative algebra that `C` is in the
bicategory of finitely cocomplete linear categories.

* `ComparisonTheorems.TCPresentation.tensorReading`.
-/

universe w

open CategoryTheory Bicategory Canon Simplicial SSet MonoidalCategory

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

/-- The monoidal equivalence of the code of a finite tensor category with the category, as a lax
functor to the collage of the category as a bimodule category over itself. -/
def tensorDecodeLax (S : FiniteTensorCat.{w, w, w + 1} k) :
    Published3.Links.CollagePoint S.collage ⥤ᴸ
      Published3.BimoduleCollage S.carrier S.carrier S.carrier where
  obj _ := false
  map X := S.decode.obj X.cell
  map₂ f := S.decode.map f
  map₂_id X := S.decode.map_id X.cell
  map₂_comp f g := S.decode.map_comp f g
  mapId _ := Functor.LaxMonoidal.ε S.decode
  mapComp X Y := Functor.LaxMonoidal.μ S.decode X.cell Y.cell
  mapComp_naturality_left η Y := (Functor.LaxMonoidal.μ_natural_left S.decode η Y.cell).symm
  mapComp_naturality_right X _ _ η := (Functor.LaxMonoidal.μ_natural_right S.decode X.cell η).symm
  map₂_associator X Y Z := Functor.LaxMonoidal.associativity S.decode X.cell Y.cell Z.cell
  map₂_leftUnitor X := (Functor.LaxMonoidal.left_unitality_inv S.decode X.cell).symm
  map₂_rightUnitor X := (Functor.LaxMonoidal.right_unitality_inv S.decode X.cell).symm

/-- The monoidal equivalence of the code of a finite tensor category with the category, as a
pseudofunctor. -/
def tensorDecode (S : FiniteTensorCat.{w, w, w + 1} k) :
    Published3.Links.CollagePoint S.collage ⥤ᵖ
      Published3.BimoduleCollage S.carrier S.carrier S.carrier :=
  have (a : Published3.Links.CollagePoint S.collage) : IsIso ((tensorDecodeLax S).mapId a) :=
    inferInstanceAs (IsIso (Functor.LaxMonoidal.ε S.decode))
  have {a b c : Published3.Links.CollagePoint S.collage} (f : a ⟶ b) (g : b ⟶ c) :
      IsIso ((tensorDecodeLax S).mapComp f g) :=
    (Functor.Monoidal.μIso S.decode f.cell g.cell).isIso_hom
  .mkOfLax' (tensorDecodeLax S)

/-- The cells of the collage of a finite tensor category are equivalent to the category. -/
theorem isEquivalence_tensorDecode (S : FiniteTensorCat.{w, w, w + 1} k) {i j : Fin 1} (h : i ≤ j) :
    (nodeFunctor (tensorDecode S) h).IsEquivalence :=
  inferInstanceAs S.decode.IsEquivalence

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- The algebra of a finite tensor category is written by its collage. -/
def tensorReading (C : TensorCat.FinTensorCat.{w, w, w + 1} k) :
    PointReading C.toOther.collage (hasRightExactComposition_single C).strings :=
  stringsReading (show _ ⥤ᵖ collage (.regular C) from tensorDecode C.toOther)
    (hasRightExactComposition_single C) (fun _ => C.toOther.isRightExactLinear_decode)
    (isEquivalence_tensorDecode C.toOther)

end ComparisonTheorems.TCPresentation
