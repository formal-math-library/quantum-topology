/-
Coherent morphisms of families on the embeddings of planes and their isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Lemmas.PrOperad.CellMap.Skeletal
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.PrTensor.OperadCells

/-!
# Algebras over the embeddings of planes, on path classes

A disk algebra with value `A` on the plane is determined by what it does on the families of
planes: a morphism of copies of `A` for every morphism of families of planes, an isomorphism for
every path class of those, and coherent comparisons for composites and identities.

* `FactorizationHomology.Bridge.planesPower`: the family of `n` copies of a category.
* `FactorizationHomology.Bridge.PlanesPseudo`: these data.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- The family of `n` copies of a category. -/
abbrev planesPower (A : Pr.{w, w, w+1} k) (n : ℕ) : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun _ : Fin n => A

/-- Composition of morphisms of families of oriented surfaces is continuous. -/
theorem continuousComp_surfaceFam :
    ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) :=
  fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z

set_option linter.checkUnivs false in
/-- Morphisms of copies of `A` for the morphisms of families of planes, isomorphisms for their
path classes and coherent comparisons for composites and identities. -/
structure PlanesPseudo (A : Pr.{w, w, w+1} k) where
  /-- The morphisms and the isomorphisms of path classes. -/
  val : ∀ m n : ℕ, FundamentalGroupoid (Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) ⥤
    (planesPower A m ⟶ planesPower A n)
  index_val : ∀ {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n),
    PrOp.Fam.Hom.index ((val m n).obj ⟨f⟩) = OperadicNerve.Fam.Hom.index f
  /-- The comparison for a composite. -/
  comp : ∀ {l m n : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (h : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n), f ≫ g = h →
      ((val l n).obj ⟨h⟩ ⟶ (val l m).obj ⟨f⟩ ≫ (val m n).obj ⟨g⟩)
  /-- The comparison for an identity. -/
  unit : ∀ n : ℕ, (val n n).obj ⟨𝟙 (Disk2Op.planes.{w + 1} n)⟩ ⟶ 𝟙 (planesPower A n)
  comp_left : ∀ {l m n : ℕ} {f f' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    (α : Path f f') (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = h)
    (e' : f' ≫ g = h') (x : (planesPower A l).total),
    cellApp ((val l n).map (X := ⟨h⟩) (Y := ⟨h'⟩) (Path.Homotopic.Quotient.mk
        (pathPostcomp continuousComp_surfaceFam α g e e'))) x ≫ cellApp (comp f' g h' e') x =
      cellApp (comp f g h e) x ≫ (PrOp.Fam.Hom.functor ((val m n).obj ⟨g⟩)).map
        (cellApp ((val l m).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk α)) x)
  comp_right : ∀ {l m n : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    {g g' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (β : Path g g')
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = h)
    (e' : f ≫ g' = h') (x : (planesPower A l).total),
    cellApp ((val l n).map (X := ⟨h⟩) (Y := ⟨h'⟩) (Path.Homotopic.Quotient.mk
        (pathPrecomp continuousComp_surfaceFam f β e e'))) x ≫ cellApp (comp f g' h' e') x =
      cellApp (comp f g h e) x ≫ cellApp ((val m n).map (X := ⟨g⟩) (Y := ⟨g'⟩)
        (Path.Homotopic.Quotient.mk β)) ((PrOp.Fam.Hom.functor ((val l m).obj ⟨f⟩)).obj x)
  assoc : ∀ {l m n p : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (h : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} p)
    (fg : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n)
    (gh : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} p)
    (d : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} p)
    (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = d) (h₄ : f ≫ gh = d)
    (x : (planesPower A l).total),
    cellApp (comp fg h d h₃) x ≫
        (PrOp.Fam.Hom.functor ((val n p).obj ⟨h⟩)).map (cellApp (comp f g fg h₁) x) =
      cellApp (comp f gh d h₄) x ≫
        cellApp (comp g h gh h₂) ((PrOp.Fam.Hom.functor ((val l m).obj ⟨f⟩)).obj x)
  unit_comp : ∀ {m n : ℕ} (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (x : (planesPower A m).total),
    cellApp (comp (𝟙 _) g g (Category.id_comp g)) x ≫
      (PrOp.Fam.Hom.functor ((val m n).obj ⟨g⟩)).map (cellApp (unit m) x) = 𝟙 _
  comp_unit : ∀ {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (x : (planesPower A m).total),
    cellApp (comp f (𝟙 _) f (Category.comp_id f)) x ≫
      cellApp (unit n) ((PrOp.Fam.Hom.functor ((val m n).obj ⟨f⟩)).obj x) = 𝟙 _

end FactorizationHomology.Bridge
