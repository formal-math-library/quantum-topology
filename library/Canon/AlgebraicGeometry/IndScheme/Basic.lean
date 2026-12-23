import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Canon.AlgebraicGeometry.Prestack.ClosedEmbedding
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Sites.IsSheafFor


universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

noncomputable abbrev Scheme.affinePoints : Scheme.{u} ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj AffineScheme.forgetToScheme.op

structure IndPresentation {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u)
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  I : Type u
  [cat : SmallCategory I]
  [isFiltered : IsFiltered I]
  X : I ⥤ 𝒞
  isClosedEmbedding_map ⦃i j : I⦄ (f : i ⟶ j) : AffineScheme.IsClosedEmbedding (F.map (X.map f))
  ι : X ⋙ F ⟶ (Functor.const I).obj Y
  isColimit : IsColimit (Cocone.mk Y ι)

attribute [instance] IndPresentation.cat IndPresentation.isFiltered

def IsIndScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Nonempty (IndPresentation Scheme.affinePoints Y)

def IsIndP (P : ObjectProperty Scheme.{u}) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, P (X.X.obj i)

def IsIndAffine (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  IsIndP (fun X => IsAffine X) Y

def IsStrictIndScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, Nonempty (X.I ≌ ULift.{u} ℕ)

def IsIndSchemeLocallyAlmostFiniteType {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, ∃ q : X.X.obj i ⟶ S,
    LocallyOfFiniteType q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      Scheme.affinePoints.map q = X.ι.app i ≫ p

def IsReasonableClosedSubscheme {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {T : Scheme.{u}}
    (y : Scheme.affinePoints.obj T ⟶ Y) : Prop :=
  AffineScheme.IsClosedEmbedding y ∧ CompactSpace T ∧
    ∀ ⦃Z : Scheme.{u}⦄ (z : Scheme.affinePoints.obj Z ⟶ Y) (g : T ⟶ Z),
      AffineScheme.IsClosedEmbedding z → Scheme.affinePoints.map g ≫ z = y →
        LocallyOfFinitePresentation g

structure IsAlgebraicSpace (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop where
  isSheafFor ⦃S : AffineScheme.{u}⦄ (J : Type u) [Finite J] (T : J → AffineScheme.{u})
    (g : ∀ j, T j ⟶ S) (etale : ∀ j, Etale (AffineScheme.forgetToScheme.map (g j)))
    (surj : ∀ s : AffineScheme.forgetToScheme.obj S,
      ∃ j, ∃ t, (AffineScheme.forgetToScheme.map (g j)).base t = s) :
    Presieve.IsSheafFor X (Presieve.ofArrows T g)
  relativelyRepresentable ⦃U : Scheme.{u}⦄ (g : Scheme.affinePoints.obj U ⟶ X) :
    Scheme.affinePoints.relativelyRepresentable g
  exists_atlas : ∃ (U : Scheme.{u}) (π : Scheme.affinePoints.obj U ⟶ X),
    (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).relative Scheme.affinePoints π

structure IsQuasiCompactAlgebraicSpace (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop
    extends IsAlgebraicSpace X where
  exists_compact_atlas : ∃ (U : Scheme.{u}) (π : Scheme.affinePoints.obj U ⟶ X), CompactSpace U ∧
    (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).relative Scheme.affinePoints π

def IsIndAlgebraicSpace (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Nonempty (IndPresentation (ObjectProperty.ι fun X => IsQuasiCompactAlgebraicSpace X) Y)

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

def IsLocallyAlmostFinitePresentationOver (A : M.Alg) {Y : M.Alg ⥤ Type u}
    (p : Y ⟶ coyoneda.obj (op A)) : Prop :=
  ∀ n : ℕ, ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (B : I ⥤ (M.Coconn n)ᵒᵖ)
    (ι : B ⋙ coyoneda ⟶ (Functor.const I).obj (M.ι n ⋙ Y)),
    Nonempty (IsColimit (Cocone.mk _ ι)) ∧ ∀ i, IsFinitelyPresentable.{u}
      (Under.mk (((M.adj n).homEquiv A (B.obj i).unop).symm
        (p.app _ ((ι.app i).app (B.obj i).unop (𝟙 _)))))

end ConnectiveCommAlgebraModel

end AlgebraicGeometry
