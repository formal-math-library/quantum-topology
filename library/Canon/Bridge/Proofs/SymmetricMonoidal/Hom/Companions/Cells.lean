/-
The coherence cells of a tight comparison of tensor products, and the homomorphism data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Comparison
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Data

/-!
# Homomorphism data from tight comparisons

A coherent tight comparison of tensor products gives the data of a symmetric monoidal
homomorphism: `ω`, `γ`, `δ` and `u` are the comparisons of the markings, so they are canonical,
and they are modifications as their squares have equal cores.

## Main definitions

* `Canon.Bridge.TensorComparison.IsCoherent.data`: the homomorphism data.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.TensorComparison

open SymmetricMonoidalBicategoryData

variable {S : Type u'} [Bicategory.{w', v'} S] [SymmetricMonoidalBicategoryData S]
  {B : Type u} [Bicategory.{w, v} B] {K : TensorCompanions.{t, s} B}
  {M : SymMonCompanions K} {F : S ⥤ᵖ B} [ImageMarking K F] {T : TensorComparison M F}
  (hT : T.IsCoherent)

namespace IsCoherent

/-- The cell `ω`: the comparison of the markings. -/
def assocCell (a b c : S) :
    letI := companionsData M
    (associator (F.obj a) (F.obj b) (F.obj c)).hom ≫
        tensorHom (𝟙 (F.obj a)) (T.chiEquiv b c).hom ≫ (T.chiEquiv a (tensorObj b c)).hom ≅
      tensorHom (T.chiEquiv a b).hom (𝟙 (F.obj c)) ≫ (T.chiEquiv (tensorObj a b) c).hom ≫
        F.map (associator a b c).hom :=
  K.toCompanions.comparison _ _ (hT.assoc_app a b c)

/-- The cell `γ`: the comparison of the markings. -/
def leftCell (a : S) :
    letI := companionsData M
    tensorHom T.iotaEquiv.hom (𝟙 (F.obj a)) ≫ (T.chiEquiv unit a).hom ≫
        F.map (leftUnitor a).hom ≅
      (leftUnitor (F.obj a)).hom :=
  K.toCompanions.comparison _ _ (hT.left_app a)

/-- The cell `δ`: the comparison of the markings. -/
def rightCell (a : S) :
    letI := companionsData M
    F.map (rightUnitor a).hom ≅
      (rightUnitor (F.obj a)).hom ≫ tensorHom (𝟙 (F.obj a)) T.iotaEquiv.hom ≫
        (T.chiEquiv a unit).hom :=
  K.toCompanions.comparison _ _ (hT.right_app a)

/-- The cell `u`: the comparison of the markings. -/
def braidCell (a b : S) :
    letI := companionsData M
    (T.chiEquiv a b).hom ≫ F.map (braiding a b) ≅
      braiding (F.obj a) (F.obj b) ≫ (T.chiEquiv b a).hom :=
  K.toCompanions.comparison _ _ (hT.braid_app a b)

/-- `ω` is canonical. -/
instance isCanonical_assocCell (a b c : S) :
    K.toCompanions.IsCanonical (hT.assocCell a b c).hom :=
  Companions.isCanonical_comparison _ _ _ (hT.assoc_app a b c)

/-- `γ` is canonical. -/
instance isCanonical_leftCell (a : S) : K.toCompanions.IsCanonical (hT.leftCell a).hom :=
  Companions.isCanonical_comparison _ _ _ (hT.left_app a)

/-- `δ` is canonical. -/
instance isCanonical_rightCell (a : S) : K.toCompanions.IsCanonical (hT.rightCell a).hom :=
  Companions.isCanonical_comparison _ _ _ (hT.right_app a)

/-- `u` is canonical. -/
instance isCanonical_braidCell (a b : S) : K.toCompanions.IsCanonical (hT.braidCell a b).hom :=
  Companions.isCanonical_comparison _ _ _ (hT.braid_app a b)

/-- The homomorphism data of a coherent comparison. -/
def data : @SymmetricMonoidalHomomorphismData S _ _ B _ (companionsData M) :=
  letI := companionsData M
  { toPseudofunctor := F
    tensorComparison := T.chiEquiv
    tensorComparisonNat := fun f g => T.chiNat f g
    unitComparison := T.iotaEquiv
    associativityCell := hT.assocCell
    leftUnitCell := hT.leftCell
    rightUnitCell := hT.rightCell
    braidingCell := hT.braidCell
    tensorComparisonNat_natural := fun {a a' b b' f f₁ g g₁} η θ =>
      T.chi.naturality₂ (X := (a, b)) (Y := (a', b')) (f := f ×ₘ g) (g := f₁ ×ₘ g₁) (η ×ₘ θ)
    tensorComparisonNat_id := fun a b => Iso.ext (T.chi.naturality_id (a, b))
    tensorComparisonNat_comp := fun {a a' a'' b b' b''} f f' g g' => Iso.ext
      (Hom.comp_law_transpose (((F.prod F).comp K.tensor).mapComp
          (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g'))
        ((tensor.comp F).mapComp (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g'))
        (T.chi.naturality_comp (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g')))
    associativityCell_natural := fun {a a' b b' c c'} f g h => by
      obtain ⟨p, hp, e⟩ := hT.assoc_core f g h
      have hs := (K.toCompanions.isSquare_cell
          (M.assoc.hom.isOver ((F.map f ×ₘ F.map g) ×ₘ F.map h))).paste
        ((isSquare_tensor K (K.toCompanions.isSquare_idNat (F.map f))
            (K.toCompanions.isSquare_cell (T.chi.isOver (g ×ₘ h)))).paste
          (K.toCompanions.isSquare_cell (T.chi.isOver (f ×ₘ tensorHom g h))))
      have ht := (isSquare_tensor K (K.toCompanions.isSquare_cell (T.chi.isOver (f ×ₘ g)))
          (K.toCompanions.isSquare_idNat (F.map h))).paste
        ((K.toCompanions.isSquare_cell (T.chi.isOver (tensorHom f g ×ₘ h))).paste hp)
      exact (hs.congr e).modification ht _ _
        (hμ := hT.isCanonical_assocCell a b c) (hμ' := hT.isCanonical_assocCell a' b' c')
    leftUnitCell_natural := fun {a a'} f => by
      obtain ⟨p, hp, e⟩ := hT.left_core f
      have hs := (isSquare_tensor K T.isSquare_iota
          (K.toCompanions.isSquare_idNat (F.map f))).paste
        ((K.toCompanions.isSquare_cell (T.chi.isOver (𝟙 unit ×ₘ f))).paste hp)
      exact (hs.congr e).modification (K.toCompanions.isSquare_cell (M.left.hom.isOver (F.map f)))
        _ _ (hμ := hT.isCanonical_leftCell a) (hμ' := hT.isCanonical_leftCell a')
    rightUnitCell_natural := fun {a a'} f => by
      obtain ⟨p, hp, e⟩ := hT.right_core f
      have ht := (K.toCompanions.isSquare_cell (M.right.inv.isOver (F.map f))).paste
        ((isSquare_tensor K (K.toCompanions.isSquare_idNat (F.map f)) T.isSquare_iota).paste
          (K.toCompanions.isSquare_cell (T.chi.isOver (f ×ₘ 𝟙 unit))))
      exact (hp.congr e).modification ht _ _
        (hμ := hT.isCanonical_rightCell a) (hμ' := hT.isCanonical_rightCell a')
    braidingCell_natural := fun {a a' b b'} f g => by
      obtain ⟨p, hp, e⟩ := hT.braid_core f g
      have hs := (K.toCompanions.isSquare_cell (T.chi.isOver (f ×ₘ g))).paste hp
      have ht := (K.toCompanions.isSquare_cell (M.braid.hom.isOver (F.map f ×ₘ F.map g))).paste
        (K.toCompanions.isSquare_cell (T.chi.isOver (g ×ₘ f)))
      exact (hs.congr e).modification ht _ _
        (hμ := hT.isCanonical_braidCell a b) (hμ' := hT.isCanonical_braidCell a' b') }

end IsCoherent

end Canon.Bridge.TensorComparison
