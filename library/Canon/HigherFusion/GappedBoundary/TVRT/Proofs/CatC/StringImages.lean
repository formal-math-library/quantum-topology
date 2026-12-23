/-
The images of 1-morphisms along maps of finite pointed sets.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringBicategory
import Canon.Lemmas.FurtherProofs.CatC.HomFunctors

/-!
# Images of 1-morphisms

The images along a map of finite pointed sets preserve the composition of 1-morphisms of a diagram
of 2-categories over Segal's category `Γ`.

## Main definitions

* `FurtherProofs.CatC.StringBicat.pushFunctor r`: the images along `r`.
-/

open CategoryTheory HigherCat Bicategory

noncomputable section

namespace FurtherProofs.CatC.StringBicat

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k : SegalGamma}

/-- The images of 1-morphisms along a map of finite pointed sets, between objects that are equal to
the images. -/
def pushFunctor (r : m ⟶ k) : HomFunctor (StringBicat Q m) (StringBicat Q k)
    fun x x' => (Images.push r).obj x = x' where
  functor {x y x' y'} hx hy :=
    { obj := fun u => ⟨(Images.push r).obj u.val, (congrArg (Images.push r).obj u.source).trans hx,
        (congrArg (Images.push r).obj u.target).trans hy⟩
      map := fun a => (Images.push r).map a
      map_id := fun u => (Images.push r).map_id u.val
      map_comp := fun a b => (Images.push r).map_comp a b }
  idIso {x x'} hx := isoMk (eqToIso (congrArg CatC.one.obj hx))
  compIso hx hy hz f g := compIso ((triangle f g).push r)
  compIso_left {x y z x' y' z'} hx hy hz f f' φ g := by
    have e := Triangle.push_map (V := triangle f g) (V' := triangle f' g) r φ (𝟙 g.val)
    refine (Triangle.map_comp _ _ _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) e))
    exact ((congrArg₂ (Triangle.map _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg (𝟙 _ ≫ ·) ((Images.push r).map_id g.val).symm))).trans
        (Triangle.map_comp _ _ _ _).symm
  compIso_right {x y z x' y' z'} hx hy hz f g g' ψ := by
    have e := Triangle.push_map (V := triangle f g) (V' := triangle f g') r (𝟙 f.val) ψ
    refine (Triangle.map_comp _ _ _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) e))
    exact ((congrArg₂ (Triangle.map _ _) (congrArg (𝟙 _ ≫ ·) ((Images.push r).map_id f.val).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
        (Triangle.map_comp _ _ _ _).symm

end FurtherProofs.CatC.StringBicat

end
