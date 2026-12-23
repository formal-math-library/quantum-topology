/-
Represented displayed categories are families of categories of morphisms out of the unit.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedPushes
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringBicategory
import Canon.Lemmas.FurtherProofs.CatC.TwoVect

/-!
# Represented displayed categories as families

The objects over a point `i` and a map of finite pointed sets are the 1-morphisms from the unit to
an image of the point. They are families of objects over maps to `⟨1⟩`.

## Main definitions

* `FurtherProofs.CatC.Skeleton.homFunctor`: the 1-morphisms from the unit as objects.

## Main results

* `FurtherProofs.CatC.Skeleton.exists_family`, `bijective_comp`: objects and morphisms are
  families.
-/

open CategoryTheory CategoryTheory.Limits HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC.Skeleton

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}
  {P : Type} [Preorder P] (x : Skeleton Q m P) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

/-- The objects over `i` and `r` are the morphisms out of the unit. -/
def homFunctor (i : P) (r : m ⟶ k) : (StringBicat.of (b k) ⟶
    StringBicat.of ((Images.push r).obj (x.pt i))) ⥤ (x.represented b sc).Fib i r where
  obj u := ⟨u.val, u.source, u.target⟩
  map a := ofMap (r := r) (g := 𝟙 k) a
  map_id _ := Category.comp_id _
  map_comp {u v w} a c := (ofMap_comp_ofMap (r := r) (g := 𝟙 k) (g' := 𝟙 k)
    (u := ⟨u.val, u.source, u.target⟩) (w := ⟨v.val, v.source, v.target⟩)
      (z := ⟨w.val, w.source, w.target⟩) a c).symm

instance (i : P) (r : m ⟶ k) : (x.homFunctor b sc i r).IsEquivalence := by
  have h (u v : StringBicat.of (b k) ⟶ StringBicat.of ((Images.push r).obj (x.pt i))) :=
    ofMap_bijective (x := x) (b := b) (sc := sc) (r := r) (g := 𝟙 k)
      (u := (x.homFunctor b sc i r).obj u) (w := (x.homFunctor b sc i r).obj v)
  exact
    { faithful := ⟨fun {u v} _ _ e => (h u v).1 e⟩
      full := ⟨fun {u v} c => (h u v).2 c⟩
      essSurj := ⟨fun u => ⟨⟨u.1, u.2.1, u.2.2⟩, ⟨Iso.refl _⟩⟩⟩ }

variable {x b sc} [HasEdgeFamilies Q]
  (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)

include hb

/-- Families of objects over maps to `⟨1⟩` come from an object. -/
theorem exists_family {i : P} {k : ℕ} {r : m ⟶ k}
    (u : ∀ j : Fin k, (x.represented b sc).Ob i (r ≫ SegalGamma.segalMorphism k j)) :
    ∃ (y : (x.represented b sc).Ob i r)
      (a : ∀ j, (x.represented b sc).Hom (le_refl i) (SegalGamma.segalMorphism k j) y (u j)),
      ∀ j, (x.represented b sc).IsCocart (a j) := by
  obtain ⟨y, h₀, h₁, e⟩ := HasEdgeFamilies.exists_edge (b k) ((Images.push r).obj (x.pt i))
    (fun j => (u j).1) (fun j => (u j).2.1.trans (hb _).symm) fun j => (u j).2.2
  exact ⟨⟨y, h₀, h₁⟩, fun j => ofMap (e j).some.hom, fun j => isCocart_ofMap _ inferInstance⟩

/-- Morphisms to an object are families of morphisms to its images over maps to `⟨1⟩`. -/
theorem bijective_comp {i : P} {l : ℕ} {r : m ⟶ k} {g : k ⟶ l} {u : (x.represented b sc).Ob i r}
    {y : (x.represented b sc).Ob i (r ≫ g)}
    {z : ∀ j : Fin l, (x.represented b sc).Ob i (r ≫ g ≫ SegalGamma.segalMorphism l j)}
    (a : ∀ j, (x.represented b sc).Hom (le_refl i) (r := r ≫ g) (SegalGamma.segalMorphism l j) y
      (z j)) (ha : ∀ j, (x.represented b sc).IsCocart (a j)) :
    Function.Bijective fun (c : (x.represented b sc).Hom (le_refl i) g u y) (j : Fin l) =>
      ((x.represented b sc).comp c (a j) : (x.represented b sc).Hom (le_refl i)
        (g ≫ SegalGamma.segalMorphism l j) u (z j)) := by
  choose a' ha' using fun j => (ofMap_bijective (r := r ≫ g) (g := SegalGamma.segalMorphism l j)
    (u := y) (w := z j)).2 (a j)
  obtain rfl : (fun j => ofMap (a' j)) = a := funext ha'
  have hi j : IsIso (a' j) := isIso_of_isCocart hb _ (ha j)
  have hE := HasEdgeFamilies.existsUnique_hom (g := (Images.push g).obj u.1) (g' := y.1)
    ((congrArg (Images.push g).obj u.2.1).trans ((hb g).trans y.2.1.symm))
    ((congrArg (Images.push g).obj u.2.2).trans y.2.2.symm)
  have key (c : (Images.push g).obj u.1 ⟶ y.1) (j : Fin l) := ofMap_comp_ofMap
    (g' := SegalGamma.segalMorphism l j) (u := u) (w := y) (z := z j) c (a' j)
  constructor
  · intro c c' hc
    obtain ⟨c, rfl⟩ := ofMap_bijective.2 c
    obtain ⟨c', rfl⟩ := ofMap_bijective.2 c'
    refine congrArg ofMap ((hE fun j => (Images.push (SegalGamma.segalMorphism l j)).map c').unique
      (fun j => ?_) fun _ => rfl)
    exact (cancel_mono (a' j)).1 (ofMap_bijective.1 ((key c j).symm.trans
      ((congrFun hc j).trans (key c' j))))
  · intro d
    choose d' hd' using fun j => (ofMap_bijective (r := r) (g := g ≫ SegalGamma.segalMorphism l j)
      (u := u) (w := z j)).2 (d j)
    obtain ⟨v, hv, -⟩ := hE fun j => d' j ≫ inv (a' j)
    refine ⟨ofMap v, funext fun j => (key v j).trans (Eq.trans (congrArg ofMap ?_) (hd' j))⟩
    exact (congrArg (· ≫ a' j) (hv j)).trans ((Category.assoc _ _ _).trans
      ((congrArg (d' j ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))

end FurtherProofs.CatC.Skeleton

end
