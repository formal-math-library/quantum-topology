import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.CategoryTheory.Presentable.DGCategory.TStructure

/-!
# Sections of a family of differential graded categories

A family `C·` of differential graded categories cofibered over `(Δ)`, the category of the ordered
sets `[n]` and their increasing injections, has a homotopy category of sections, as the complexes
over a family of abelian categories do.

The family is recorded in two steps: the categories of closed morphisms of degree `0` with their
push-forwards (`CofiberedOverDelta`), and the extension of the push-forwards to the morphisms of all
degrees (`CofiberedOverDelta.HomAction`).

## Main definitions

* `CofiberedOverDelta.HomAction`: the push-forwards as functors of differential graded categories;
* `CofiberedOverDelta.HomAction.Homotopic`: homotopy of morphisms of sections;
* `CofiberedOverDelta.HomAction.Ksec`: the homotopy category of sections.
-/

universe w v u

namespace CategoryTheory

open ChainDGCategory

variable {R : Type w} [CommRing R] {cfiber : ℕ → Type u} [∀ n, Category.{v} (cfiber n)]
  [∀ n, Preadditive (cfiber n)] [∀ n, Linear R (cfiber n)] [∀ n, ChainDGCategory R (cfiber n)]

/-- The structure of a family of differential graded categories cofibered over `(Δ)`, on a family
`C` of the categories of closed morphisms of degree `0`: the family `C` is coherent, and each
push-forward `α·` extends to a functor of differential graded categories. So `α·` is given on the
morphisms of every degree, is linear, keeps the degree, and commutes with the differential and with
composition. The identifications `id· ≅ id` and `(αβ)· ≅ α·β·` of the family are natural for the
morphisms of every degree.

See more: beilinson-drinfeld-hitchin p.256 -/
structure CofiberedOverDelta.HomAction
    (C : CofiberedOverDelta fun n => ZeroCycleCategory (cfiber n)) where
  /-- The identifications `id· ≅ id` and `(αβ)· ≅ α·β·` satisfy the associativity and unit laws. -/
  coherent : C.IsCoherent
  /-- The push-forward `α·` of a morphism of any degree. -/
  map {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y : ZeroCycleCategory (cfiber n)} :
    (X.obj ⟶ Y.obj) →ₗ[R] (((C.push α).obj X).obj ⟶ ((C.push α).obj Y).obj)
  /-- On closed morphisms of degree `0` it is the push-forward of the family. -/
  map_hom {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y : ZeroCycleCategory (cfiber n)}
    (f : X ⟶ Y) : map α f.hom = ((C.push α).map f).hom
  /-- `α·` respects composition. -/
  map_comp {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y Z : ZeroCycleCategory (cfiber n)}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    map α (X := X) (Y := Z) (f ≫ g) = map α (X := X) (Y := Y) f ≫ map α (X := Y) (Y := Z) g
  /-- `α·` keeps the degree. -/
  map_mem {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y : ZeroCycleCategory (cfiber n)} {i : ℤ}
    {f : X.obj ⟶ Y.obj} : f ∈ homDeg X.obj Y.obj i →
      map α f ∈ homDeg ((C.push α).obj X).obj ((C.push α).obj Y).obj i
  /-- `α·` commutes with the differential. -/
  map_d {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y : ZeroCycleCategory (cfiber n)}
    (f : X.obj ⟶ Y.obj) :
    map α (d X.obj Y.obj f) = d ((C.push α).obj X).obj ((C.push α).obj Y).obj (map α f)
  /-- `id· ≅ id` is natural for the morphisms of every degree. -/
  map_refl {n : ℕ} {X Y : ZeroCycleCategory (cfiber n)} (f : X.obj ⟶ Y.obj) :
    map (RelEmbedding.refl (· ≤ ·)) f ≫ ((C.pushId n).hom.app Y).hom =
      ((C.pushId n).hom.app X).hom ≫ f
  /-- `(αβ)· ≅ α·β·` is natural for the morphisms of every degree. -/
  map_trans {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1)) (α : Fin (n + 1) ↪o Fin (m + 1))
    {X Y : ZeroCycleCategory (cfiber l)} (f : X.obj ⟶ Y.obj) :
    map (β.trans α) f ≫ ((C.pushComp β α).hom.app Y).hom =
      ((C.pushComp β α).hom.app X).hom ≫ map α (map β f)

namespace CofiberedOverDelta.HomAction

variable {C : CofiberedOverDelta fun n => ZeroCycleCategory (cfiber n)} (A : C.HomAction)

/-- Two morphisms `f`, `g` of sections are homotopic: there are morphisms `hₙ` of degree `1`, which
commute with the structure morphisms of the sections, with `d hₙ = fₙ - gₙ`. Degrees are
homological here: the differential lowers them by one. -/
def Homotopic : HomRel C.Section := fun s t f g =>
  ∃ h : ∀ n, (s.obj n).obj ⟶ (t.obj n).obj,
    (∀ n, h n ∈ homDeg (s.obj n).obj (t.obj n).obj 1) ∧
    (∀ n, d (s.obj n).obj (t.obj n).obj (h n) = (f.app n).hom - (g.app n).hom) ∧
    ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
      A.map α (h n) ≫ (t.str α).hom = (s.str α).hom ≫ h m

/-- The homotopy category of the sections `(Mₙ, α·Mₙ → Mₘ)` of a family of differential graded
categories cofibered over `(Δ)`: its morphisms are the morphisms of sections up to homotopy.

See more: beilinson-drinfeld-hitchin p.256 -/
abbrev Ksec := Quotient A.Homotopic

end CofiberedOverDelta.HomAction

end CategoryTheory
