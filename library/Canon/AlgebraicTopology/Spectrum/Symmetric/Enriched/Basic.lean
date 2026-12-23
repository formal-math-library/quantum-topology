import Canon.AlgebraicTopology.SimplicialCategory.Functor
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra

namespace Pointed

/-- The wedge `X ∨ Y ⊆ X × Y`: the pairs with a coordinate at the basepoint.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def wedge (X Y : Pointed.{u}) : Set (X × Y) := {p | p.1 = X.point ∨ p.2 = Y.point}

/-- The relation on `X × Y` identifying all points of the wedge with each other, nothing else.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashSetoid (X Y : Pointed.{u}) : Setoid (X × Y) where
  r p q := p = q ∨ p ∈ wedge X Y ∧ q ∈ wedge X Y
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h₁ h₂ => by
    rcases h₁ with rfl | ⟨hx, hy⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨-, hz⟩
      exacts [Or.inr ⟨hx, hy⟩, Or.inr ⟨hx, hz⟩]⟩

/-- The smash product `X ∧ Y = (X × Y)/(X ∨ Y)` of pointed sets, based at the collapsed wedge.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smash (X Y : Pointed.{u}) : Pointed.{u} :=
  ⟨Quotient (smashSetoid X Y), Quotient.mk _ (X.point, Y.point)⟩

/-- The smash product `f ∧ g : X ∧ Y → X' ∧ Y'` of based maps, `[x, y] ↦ [f x, g y]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashMap {X X' Y Y' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') : smash X Y ⟶ smash X' Y' where
  toFun := Quotient.map (Prod.map f.toFun g.toFun) fun p q h => by
    have hw : ∀ p ∈ wedge X Y, Prod.map f.toFun g.toFun p ∈ wedge X' Y' := by
      rintro ⟨a, b⟩ (ha | hb)
      · exact Or.inl ((congrArg f.toFun ha).trans f.map_point)
      · exact Or.inr ((congrArg g.toFun hb).trans g.map_point)
    rcases h with rfl | ⟨hp, hq⟩
    exacts [Or.inl rfl, Or.inr ⟨hw p hp, hw q hq⟩]
  map_point := by
    change Quotient.mk _ (f.toFun X.point, g.toFun Y.point) = _
    rw [f.map_point, g.map_point]; rfl

/-- The class `[x, y] ∈ X ∧ Y` of `(x, y) ∈ X × Y` (notation plumbing).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
abbrev smashMk {X Y : Pointed.{u}} (x : X) (y : Y) : smash X Y :=
  Quotient.mk (smashSetoid X Y) (x, y)

/-- A function `f : X → Y → Z` constant at `z₀` on the wedge descends to `X ∧ Y → Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashLift {X Y : Pointed.{u}} {Z : Type w} (f : X → Y → Z) (z₀ : Z)
    (h₁ : ∀ y, f X.point y = z₀) (h₂ : ∀ x, f x Y.point = z₀) : smash X Y → Z :=
  Quotient.lift (fun p => f p.1 p.2) fun p q h => by
    have hw : ∀ p : X × Y, p ∈ wedge X Y → f p.1 p.2 = z₀ := by
      rintro ⟨x, y⟩ (hx | hy)
      · exact (congrArg (f · y) hx).trans (h₁ y)
      · exact (congrArg (f x) hy).trans (h₂ x)
    rcases h with rfl | ⟨hp, hq⟩
    exacts [rfl, (hw p hp).trans (hw q hq).symm]

/-- A class `[x, y]` with `x` or `y` at the basepoint is the basepoint of `X ∧ Y`. Serves
`smashAssocHom`, `smashAssocInv`, `smashLeftUnitor`, `smashRightUnitor`, `smashBraidHom` and
`instMonoidalCategory` (their `map_point` and well-definedness on the wedge).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
private theorem smashMk_eq_point {X Y : Pointed.{u}} {x : X} {y : Y}
    (h : x = X.point ∨ y = Y.point) : smashMk x y = (smash X Y).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- Based maps out of `X ∧ Y` agree when they agree on every class `[x, y]`. Serves `smashAssoc`,
the unitors `smashLeftUnitor` and `smashRightUnitor`, the braiding `smashBraiding`, and the laws
of `instMonoidalCategory` and `instSymmetricCategory`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem smash_hom_ext {X Y Z : Pointed.{u}} {f g : smash X Y ⟶ Z}
    (h : ∀ x y, f.toFun (smashMk x y) = g.toFun (smashMk x y)) : f = g :=
  Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun p => h p.1 p.2)

/-- Based maps out of `(X ∧ Y) ∧ Z` agree when they agree on every class `[[x, y], z]`. Serves
`smashAssoc` and the associator, triangle and hexagon laws of `instMonoidalCategory` and
`instSymmetricCategory`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
private theorem smash_hom_ext₃ {X Y Z W : Pointed.{u}} {f g : smash (smash X Y) Z ⟶ W}
    (h : ∀ x y z, f.toFun (smashMk (smashMk x y) z) = g.toFun (smashMk (smashMk x y) z)) :
    f = g :=
  smash_hom_ext fun a z => Quotient.inductionOn a fun p => h p.1 p.2 z

/-- The associativity map `(X ∧ Y) ∧ Z → X ∧ (Y ∧ Z)`, `[[x, y], z] ↦ [x, [y, z]]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashAssocHom (X Y Z : Pointed.{u}) : smash (smash X Y) Z ⟶ smash X (smash Y Z) where
  toFun := smashLift (fun a z => smashLift (fun x y => smashMk x (smashMk y z))
      (smash X (smash Y Z)).point (fun _ => smashMk_eq_point (Or.inl rfl))
      (fun _ => (congrArg (smashMk _) (smashMk_eq_point (Or.inl rfl))).trans
        (smashMk_eq_point (Or.inr rfl))) a)
    (smash X (smash Y Z)).point (fun _ => smashMk_eq_point (Or.inl rfl))
    (fun a => Quotient.inductionOn a fun _ =>
      (congrArg (smashMk _) (smashMk_eq_point (Or.inr rfl))).trans (smashMk_eq_point (Or.inr rfl)))
  map_point := smashMk_eq_point (Or.inl rfl)

/-- The inverse associativity map `X ∧ (Y ∧ Z) → (X ∧ Y) ∧ Z`, `[x, [y, z]] ↦ [[x, y], z]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashAssocInv (X Y Z : Pointed.{u}) : smash X (smash Y Z) ⟶ smash (smash X Y) Z where
  toFun := smashLift (fun x b => smashLift (fun y z => smashMk (smashMk x y) z)
      (smash (smash X Y) Z).point
      (fun _ => (congrArg (smashMk · _) (smashMk_eq_point (Or.inr rfl))).trans
        (smashMk_eq_point (Or.inl rfl)))
      (fun _ => smashMk_eq_point (Or.inr rfl)) b)
    (smash (smash X Y) Z).point
    (fun b => Quotient.inductionOn b fun _ =>
      (congrArg (smashMk · _) (smashMk_eq_point (Or.inl rfl))).trans
        (smashMk_eq_point (Or.inl rfl)))
    (fun _ => smashMk_eq_point (Or.inr rfl))
  map_point := smashMk_eq_point (Or.inr rfl)

/-- The associator `(X ∧ Y) ∧ Z ≅ X ∧ (Y ∧ Z)`, induced from `(X × Y) × Z ≅ X × (Y × Z)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashAssoc (X Y Z : Pointed.{u}) : smash (smash X Y) Z ≅ smash X (smash Y Z) where
  hom := smashAssocHom X Y Z
  inv := smashAssocInv X Y Z
  hom_inv_id := smash_hom_ext₃ fun _ _ _ => rfl
  inv_hom_id := smash_hom_ext fun _ b => Quotient.inductionOn b fun _ => rfl

/-- The unit `S⁰ = PUnit₊ = {∗, 1}` of the smash product.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
abbrev sphereZero : Pointed.{u} := typeToPointed.obj PUnit

/-- The left unitor `S⁰ ∧ X ≅ X`, `[1, x] ↦ x`, induced from `PUnit × X ≅ X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashLeftUnitor (X : Pointed.{u}) : smash sphereZero X ≅ X where
  hom := ⟨smashLift (fun a x => a.elim X.point fun _ => x) X.point (fun _ => rfl)
    (fun a => by cases a <;> rfl), rfl⟩
  inv := ⟨fun x => smashMk (some PUnit.unit) x, smashMk_eq_point (Or.inr rfl)⟩
  hom_inv_id := smash_hom_ext fun a x => by
    cases a
    · exact (smashMk_eq_point (Or.inr rfl)).trans (smashMk_eq_point (Or.inl rfl)).symm
    · rfl
  inv_hom_id := rfl

/-- The right unitor `X ∧ S⁰ ≅ X`, `[x, 1] ↦ x`, induced from `X × PUnit ≅ X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashRightUnitor (X : Pointed.{u}) : smash X sphereZero ≅ X where
  hom := ⟨smashLift (fun x a => a.elim X.point fun _ => x) X.point
    (fun a => by cases a <;> rfl) (fun _ => rfl), rfl⟩
  inv := ⟨fun x => smashMk x (some PUnit.unit), smashMk_eq_point (Or.inl rfl)⟩
  hom_inv_id := smash_hom_ext fun x a => by
    cases a
    · exact (smashMk_eq_point (Or.inl rfl)).trans (smashMk_eq_point (Or.inr rfl)).symm
    · rfl
  inv_hom_id := rfl

/-- The twist `X ∧ Y → Y ∧ X`, `[x, y] ↦ [y, x]`, induced from `X × Y ≅ Y × X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashBraidHom (X Y : Pointed.{u}) : smash X Y ⟶ smash Y X :=
  ⟨smashLift (fun x y => smashMk y x) (smash Y X).point (fun _ => smashMk_eq_point (Or.inr rfl))
    (fun _ => smashMk_eq_point (Or.inl rfl)), rfl⟩

/-- The symmetry `X ∧ Y ≅ Y ∧ X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
def smashBraiding (X Y : Pointed.{u}) : smash X Y ≅ smash Y X where
  hom := smashBraidHom X Y
  inv := smashBraidHom Y X
  hom_inv_id := smash_hom_ext fun _ _ => rfl
  inv_hom_id := smash_hom_ext fun _ _ => rfl

/-- `(Set_*, ∧, S⁰)` is a monoidal category: tensor `smash`, `f ⊗ g = smashMap f g`, unit `S⁰`,
associator and unitors induced from the cartesian ones of `Type`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
instance instMonoidalCategory : MonoidalCategory Pointed.{u} where
  tensorObj := smash
  whiskerLeft X _ _ g := smashMap (𝟙 X) g
  whiskerRight f Y := smashMap f (𝟙 Y)
  tensorHom := smashMap
  tensorUnit := sphereZero
  associator := smashAssoc
  leftUnitor := smashLeftUnitor
  rightUnitor := smashRightUnitor
  tensorHom_def _ _ := smash_hom_ext fun _ _ => rfl
  id_tensorHom_id _ _ := smash_hom_ext fun _ _ => rfl
  tensorHom_comp_tensorHom _ _ _ _ := smash_hom_ext fun _ _ => rfl
  whiskerLeft_id _ _ := smash_hom_ext fun _ _ => rfl
  id_whiskerRight _ _ := smash_hom_ext fun _ _ => rfl
  associator_naturality _ _ _ := smash_hom_ext₃ fun _ _ _ => rfl
  leftUnitor_naturality f := smash_hom_ext fun a _ => by cases a; exacts [f.map_point.symm, rfl]
  rightUnitor_naturality f := smash_hom_ext fun _ a => by cases a; exacts [f.map_point.symm, rfl]
  pentagon _ _ _ _ := smash_hom_ext fun a _ => Quotient.inductionOn a fun ⟨b, _⟩ =>
    Quotient.inductionOn b fun _ => rfl
  triangle _ _ := smash_hom_ext₃ fun _ a _ => by
    cases a
    · exact (smashMk_eq_point (Or.inr rfl)).trans (smashMk_eq_point (Or.inl rfl)).symm
    · rfl

/-- `(Set_*, ∧, S⁰)` is symmetric monoidal, with the symmetry induced from `X × Y ≅ Y × X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
instance instSymmetricCategory : SymmetricCategory Pointed.{u} where
  braiding X Y := smashBraiding X Y
  braiding_naturality_right _ _ _ _ := smash_hom_ext fun _ _ => rfl
  braiding_naturality_left _ _ := smash_hom_ext fun _ _ => rfl
  hexagon_forward _ _ _ := smash_hom_ext₃ fun _ _ _ => rfl
  hexagon_reverse _ _ _ := smash_hom_ext fun _ b => Quotient.inductionOn b fun _ => rfl
  symmetry _ _ := smash_hom_ext fun _ _ => rfl

/-- The smash product bifunctor `∧ : Set_* × Set_* → Set_*` (curried), `(X, Y) ↦ X ∧ Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
abbrev smashFunctor : Pointed.{u} ⥤ Pointed.{u} ⥤ Pointed.{u} := curriedTensor Pointed.{u}

end Pointed

namespace CategoryTheory

/-- A pointed simplicial category (Schwede's `C`): a simplicial category with a zero object, small
limits and colimits, and all tensors and cotensors by simplicial sets; `X ∧ K = (K ⊗ X)/(Δ[0] ⊗ X)`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
class PointedSimplicialCategory (C : Type u) [Category.{v} C] [SimplicialCategory C] : Prop
    extends HasZeroObject C, HasLimits C, HasColimits C, SimpliciallyPowered C

namespace SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `GC = Action C G` is a simplicial category: through `Action C G ≌ (SingleObj G ⥤ C)`,
`Map(X, Y)` is Mathlib's enriched functor-category hom, the end over `SingleObj G`, i.e. the
`G`-fixed points of `C(X, Y)` (`f` with `ρ_X(g)^* f = ρ_Y(g)_* f`); composition from `C`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
noncomputable instance actionSimplicialCategory (G : Type w) [Monoid G]
    [∀ F₁ F₂ : SingleObj G ⥤ C, Enriched.FunctorCategory.HasEnrichedHom SSet.{v} F₁ F₂] :
    SimplicialCategory (Action C G) :=
  letI := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{v} C (SingleObj G)
  let F := (Action.functorCategoryEquivalence C G).functor
  { Hom X Y := EnrichedCategory.Hom (V := SSet.{v}) (F.obj X) (F.obj Y)
    id X := eId SSet.{v} (F.obj X)
    comp X Y Z := eComp SSet.{v} (F.obj X) (F.obj Y) (F.obj Z)
    id_comp X Y := e_id_comp SSet.{v} (F.obj X) (F.obj Y)
    comp_id X Y := e_comp_id SSet.{v} (F.obj X) (F.obj Y)
    assoc W X Y Z := e_assoc SSet.{v} (F.obj W) (F.obj X) (F.obj Y) (F.obj Z)
    homEquiv := (Action.functorCategoryEquivalence C G).fullyFaithfulFunctor.homEquiv.trans
      (eHomEquiv SSet.{v})
    homEquiv_id X := (congrArg (eHomEquiv SSet.{v}) (F.map_id X)).trans (eHomEquiv_id SSet.{v} _)
    homEquiv_comp f g := (congrArg (eHomEquiv SSet.{v}) (F.map_comp f g)).trans
      (eHomEquiv_comp SSet.{v} (F.map f) (F.map g)) }

/-- A simplicial set is levelwise subsingleton at `k` once maps `𝟙 ⟶ [Δ[k], S]` are unique
(Yoneda and the tensor–hom adjunction of `SSet`). Serves `SymmetricSpectrum.mappingSpacePoint`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
private theorem subsingleton_obj_of_ihom {S : SSet.{v}} {k : SimplexCategoryᵒᵖ}
    (h : Subsingleton (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj S)) :
    Subsingleton (S.obj k) :=
  ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl S)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

variable [PointedSimplicialCategory C]

/-- In a pointed simplicial category `C(X, Z)` is a point when `Z` is a zero object:
`C(X, Z)_k ≅ C(Δ[k] ⊗ X, Z)₀` by the tensor. Serves `SymmetricSpectrum.mappingSpacePoint`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
private theorem subsingleton_level_hom_to_zero (X : C) {Z : C} (hZ : IsZero Z)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((X ⟶[SSet.{v}] Z).obj k) := by
  obtain ⟨T⟩ := EnrichedCategory.Tensored.nonempty_tensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) X
  have : Subsingleton (T.obj ⟶ Z) := ⟨fun _ _ => hZ.eq_of_tgt _ _⟩
  exact subsingleton_obj_of_ihom
    ((Iso.refl _).homCongr (T.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

/-- In a pointed simplicial category `C(Z, Y)` is a point when `Z` is a zero object:
`C(Z, Y)_k ≅ C(Z, Y^{Δ[k]})₀` by the cotensor. Serves `SymmetricSpectrum.mappingSpacePoint`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
private theorem subsingleton_level_hom_from_zero {Z : C} (hZ : IsZero Z) (Y : C)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((Z ⟶[SSet.{v}] Y).obj k) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) Y
  have : Subsingleton (Z ⟶ P.obj) := ⟨fun _ _ => hZ.eq_of_src _ _⟩
  exact subsingleton_obj_of_ihom
    ((Iso.refl _).homCongr (P.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

section Zero

open ZeroObject

variable [HasZeroMorphisms C]

/-- In a pointed simplicial category, composing with the zero map gives the zero map in every
`C_k` (it factors through `C(X, 0)_k = ∗`). Serves `SymmetricSpectrum.mappingSpacePoint`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
private theorem comp_toLevel_zero {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) X Y) :
    f ≫ (toLevel C k).map (0 : Y ⟶ W) = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_level_hom_to_zero (C := C) X (isZero_zero C) k
  rw [← zero_comp (X := Y) (f := (0 : (0 : C) ⟶ W)), ← zero_comp (X := X) (f := (0 : (0 : C) ⟶ W)),
    (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
    (congrArg (· ≫ (toLevel C k).map (0 : (0 : C) ⟶ W)) (@Subsingleton.elim _ this _ _))

/-- In a pointed simplicial category, precomposing with the zero map gives the zero map in every
`C_k` (it factors through `C(0, W)_k = ∗`). Serves `SymmetricSpectrum.mappingSpacePoint`.
See more: Schwede, Symmetric spectra, §1, unnumbered (standing hypothesis before Definition 1.1).
Catalogue: ht-def-pointed-simplicial-category. -/
private theorem toLevel_zero_comp {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) Y W) :
    (toLevel C k).map (0 : X ⟶ Y) ≫ f = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_level_hom_from_zero (C := C) (isZero_zero C) W k
  rw [← comp_zero (X := X) (f := (0 : X ⟶ (0 : C))), ← comp_zero (X := X) (Z := W)
    (f := (0 : X ⟶ (0 : C))), (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
    (congrArg ((toLevel C k).map (0 : X ⟶ (0 : C)) ≫ ·) (@Subsingleton.elim _ this _ _))

end Zero

end SimplicialCategory

namespace SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A `k`-simplex of `C(x, y)` read as a morphism `x ⟶ y` of the category `C_k` (notation plumbing).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-symmetric-spectrum-2. -/
abbrev levelHom {x y : C} {k : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{v}] y).obj k) :
    Quiver.Hom (V := EnrichedLevel C k) x y := f

/-- The iterated structure map `σᵐ : Xₙ ∧ Sᵐ → Xₙ₊ₘ` on `k`-simplices of `Δ[1]ᵐ`: `σ⁰ = 𝟙`,
`σᵐ⁺¹(t) = σᵐ(t₁, …, tₘ) ≫ σₙ₊ₘ(tₘ₊₁)` in `C_k`.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-symmetric-spectrum-2. -/
def iterStructureMap {X : ℕ → C} (σ : ∀ n, (Δ[1] : SSet.{v}) ⟶ (X n ⟶[SSet.{v}] X (n + 1)))
    (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ m, (Fin m → (Δ[1] : SSet.{v}).obj k) → Quiver.Hom (V := EnrichedLevel C k) (X n) (X (n + m))
  | 0, _ => 𝟙 _
  | m + 1, v =>
    iterStructureMap σ n k m (Fin.init v) ≫ levelHom ((σ (n + m)).app k (v (Fin.last m)))

variable (C) in
/-- A symmetric spectrum in `C`: `Σₙ`-objects `Xₙ` and based `σₙ : Xₙ ∧ S¹ → Xₙ₊₁` (a 1-simplex of
`C(Xₙ, Xₙ₊₁)` with both vertices the zero map) whose iterates `σᵐ` are `Σₙ × Σₘ`-equivariant
(`Σₘ` permuting the coordinates of `Sᵐ`, `Σₙ × Σₘ ≤ Σₙ₊ₘ` by block sum).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-symmetric-spectrum-2. -/
structure SymmetricSpectrum [HasZeroMorphisms C] where
  X : ℕ → C
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (X n)
  σ : ∀ n, (Δ[1] : SSet.{v}) ⟶ (X n ⟶[SSet.{v}] X (n + 1))
  σ_boundary : ∀ n, (SSet.boundary.{v} 1).ι ≫ σ n = toUnit _ ≫ eHomEquiv SSet.{v} 0
  equivariant : ∀ n m (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) k v,
    (toLevel C k).map (act n γ).hom ≫ iterStructureMap σ n k m (fun i => v (τ.symm i)) =
      iterStructureMap σ n k m v ≫
        (toLevel C k).map (act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom

namespace SymmetricSpectrum

variable [HasZeroMorphisms C]

/-- A morphism of symmetric spectra in `C`: `Σₙ`-equivariant `fₙ : Xₙ → Yₙ` with
`fₙ₊₁ ∘ σₙ = σₙ ∘ (fₙ ∧ S¹)`, compared as maps `Δ[1] ⟶ C(Xₙ, Yₙ₊₁)`.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-symmetric-spectrum-2. -/
structure Hom (X Y : SymmetricSpectrum C) where
  app : ∀ n, X.X n ⟶ Y.X n
  act : ∀ n γ, (X.act n γ).hom ≫ app n = app n ≫ (Y.act n γ).hom
  σ : ∀ n, X.σ n ≫ eHomWhiskerLeft SSet.{v} (X.X n) (app (n + 1)) =
    Y.σ n ≫ eHomWhiskerRight SSet.{v} (app n) (Y.X (n + 1))

/-- The category `SpC` of symmetric spectra in `C`, levelwise identities and composition.
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-symmetric-spectrum-2. -/
instance instCategory : Category (SymmetricSpectrum C) where
  Hom := SymmetricSpectrum.Hom
  id X := ⟨fun _ => 𝟙 _, fun _ _ => by simp only [Category.comp_id, Category.id_comp],
    fun _ => by simp only [eHomWhiskerLeft_id, eHomWhiskerRight_id]⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n,
    fun n γ => by rw [← Category.assoc, f.act, Category.assoc, g.act, Category.assoc],
    fun n => by
      rw [eHomWhiskerLeft_comp, ← Category.assoc, f.σ, Category.assoc,
        ← eHom_whisker_exchange, ← Category.assoc, g.σ, Category.assoc, eHomWhiskerRight_comp]⟩

variable (C) in
/-- Level cofibrations: `f` with every `fₙ`, forgetting the `Σₙ`-action, a cofibration of `C`.
See more: Schwede, Symmetric spectra, Definition 2.1.
Catalogue: ht-def-level-cofibration. -/
def levelCofibrations [CategoryWithCofibrations C] : MorphismProperty (SymmetricSpectrum C) :=
  fun _ _ f => ∀ n, cofibrations C (Hom.app f n)

/-- The simplicial set `map_C(X, Y)`, equalizer of `∏ₙ C(Xₙ, Yₙ)^{Σₙ} ⇉ ∏ₙ C(Xₙ ∧ S¹, Yₙ₊₁)^{Σₙ}`:
its `k`-simplices are `Σₙ`-fixed `fₙ ∈ C(Xₙ, Yₙ)_k`, `σₙ(t) ≫ θ^*fₙ₊₁ = θ^*fₙ ≫ σₙ(t)` (all `θ, t`).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
def mappingSpace (X Y : SymmetricSpectrum C) : SSet.{v} where
  obj k := {f : ∀ n, Quiver.Hom (V := EnrichedLevel C k) (X.X n) (Y.X n) //
    (∀ n γ, (toLevel C k).map (X.act n γ).hom ≫ f n = f n ≫ (toLevel C k).map (Y.act n γ).hom) ∧
    ∀ n j (θ : k ⟶ j) (t : (Δ[1] : SSet.{v}).obj j),
      levelHom ((X.σ n).app j t) ≫ (levelMap C θ).map (f (n + 1)) =
        (levelMap C θ).map (f n) ≫ levelHom (C := C) ((Y.σ n).app j t)}
  map {k k'} θ :=
    have hd : ∀ {a b : C} (g : a ⟶ b),
        (levelMap C θ).map ((toLevel C k).map g) = (toLevel C k').map g :=
      fun g => (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm
    ↾fun f => ⟨fun n => (levelMap C θ).map (f.1 n), fun n γ => by
        rw [← hd, ← hd]
        exact ((levelMap C θ).map_comp _ _).symm.trans
          (((levelMap C θ).congr_map (f.2.1 n γ)).trans ((levelMap C θ).map_comp _ _)),
      fun n j θ' t => by
        have e : ∀ {a b : C} (g : Quiver.Hom (V := EnrichedLevel C k) a b),
            (levelMap C (θ ≫ θ')).map g = (levelMap C θ').map ((levelMap C θ).map g) :=
          fun {a b} g => (a ⟶[SSet.{v}] b).map_comp_apply θ θ' g
        have h := f.2.2 n j (θ ≫ θ') t
        rwa [e, e] at h⟩
  map_id k := by ext f n; exact (X.X n ⟶[SSet.{v}] Y.X n).map_id_apply k (f.1 n)
  map_comp θ θ' := by ext f n; exact (X.X n ⟶[SSet.{v}] Y.X n).map_comp_apply θ θ' (f.1 n)

/-- The composition `∘ : map_C(Y, Z) ⊗ map_C(X, Y) ⟶ map_C(X, Z)` of mapping spaces, in Schwede's
order: on `k`-simplices `(g, f) ↦ (fₙ ≫ gₙ)ₙ`, composed levelwise in `C_k`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
def mappingSpaceComp (X Y Z : SymmetricSpectrum C) :
    mappingSpace Y Z ⊗ mappingSpace X Y ⟶ mappingSpace X Z where
  app k := ↾fun p => ⟨fun n => p.2.1 n ≫ p.1.1 n, fun n γ =>
      (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
        ((congrArg (· ≫ p.1.1 n) (p.2.2.1 n γ)).trans
        ((Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
        ((congrArg (p.2.1 n ≫ ·) (p.1.2.1 n γ)).trans
        (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm))),
    fun n j θ t =>
      (congrArg (levelHom (C := C) ((X.σ n).app j t) ≫ ·) ((levelMap C θ).map_comp _ _)).trans
        ((Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans
        ((congrArg (· ≫ (levelMap C θ).map (p.1.1 (n + 1))) (p.2.2.2 n j θ t)).trans
        ((Category.assoc (obj := EnrichedLevel C j) _ _ _).trans
        ((congrArg ((levelMap C θ).map (p.2.1 n) ≫ ·) (p.1.2.2 n j θ t)).trans
        ((Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans
        (congrArg (· ≫ levelHom (C := C) ((Z.σ n).app j t))
          ((levelMap C θ).map_comp _ _).symm))))))⟩
  naturality k k' θ := by
    ext p
    exact Subtype.ext (funext fun n => ((levelMap C θ).map_comp _ _).symm)

/-- The identity vertex `1_X : 𝟙 ⟶ map_C(X, X)`: the family `(𝟙 Xₙ)ₙ`, a `k`-simplex for every `k`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
def mappingSpaceId (X : SymmetricSpectrum C) : 𝟙_ SSet.{v} ⟶ mappingSpace X X where
  app k := ↾fun _ => ⟨fun n => CategoryStruct.id (obj := EnrichedLevel C k) (X.X n),
    fun n γ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun n j θ t =>
      (congrArg (levelHom (C := C) ((X.σ n).app j t) ≫ ·) ((levelMap C θ).map_id _)).trans
        ((Category.comp_id (obj := EnrichedLevel C j) _).trans
        ((Category.id_comp (obj := EnrichedLevel C j) _).symm.trans
        (congrArg (· ≫ levelHom (C := C) ((X.σ n).app j t)) ((levelMap C θ).map_id _).symm)))⟩
  naturality k k' θ := by
    ext x
    exact Subtype.ext (funext fun n => ((levelMap C θ).map_id _).symm)

/-- `SpC` is enriched in simplicial sets by the mapping spaces: `Hom := map_C`, identities
`mappingSpaceId`, composition `mappingSpaceComp` (after the symmetry, as `eComp` is diagrammatic).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
instance instEnrichedCategory : EnrichedCategory SSet.{v} (SymmetricSpectrum C) where
  Hom := mappingSpace
  id := mappingSpaceId
  comp X Y Z := (β_ _ _).hom ≫ mappingSpaceComp X Y Z
  id_comp X Y := by
    ext k f
    exact Subtype.ext (funext fun n => Category.id_comp (obj := EnrichedLevel C k) _)
  comp_id X Y := by
    ext k f
    exact Subtype.ext (funext fun n => Category.comp_id (obj := EnrichedLevel C k) _)
  assoc W X Y Z := by
    ext k ⟨f, g, h⟩
    exact Subtype.ext (funext fun n => Category.assoc (obj := EnrichedLevel C k) _ _ _)

/-- The basepoint of `map_C(X, Y)` in a pointed simplicial category: the zero family
`(0 : Xₙ → Yₙ)ₙ`, a `k`-simplex for every `k` (composition with zero is zero in every `C_k`).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
def mappingSpacePoint [PointedSimplicialCategory C] (X Y : SymmetricSpectrum C) :
    𝟙_ SSet.{v} ⟶ mappingSpace X Y where
  app k := ↾fun _ => ⟨fun n => (toLevel C k).map 0, fun n γ =>
      ((toLevel C k).map_comp _ _).symm.trans ((congrArg (toLevel C k).map
        (comp_zero.trans zero_comp.symm)).trans ((toLevel C k).map_comp _ _)),
    fun n j θ t => by
      have hd : ∀ {a b : C} (g : a ⟶ b),
          (levelMap C θ).map ((toLevel C k).map g) = (toLevel C j).map g :=
        fun g => (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm
      exact (congrArg (levelHom (C := C) ((X.σ n).app j t) ≫ ·) (hd 0)).trans
        ((comp_toLevel_zero _).trans ((toLevel_zero_comp _).symm.trans
          (congrArg (· ≫ levelHom (C := C) ((Y.σ n).app j t)) (hd 0).symm)))⟩
  naturality k k' θ := by
    ext x
    exact Subtype.ext (funext fun n =>
      NatTrans.naturality_apply (eHomEquiv SSet.{v} (0 : X.X n ⟶ Y.X n)) θ PUnit.unit)

/-- The based simplicial set `map_C(X, Y)`, based at the zero family, as an object of
`Under (𝟙_ SSet)` (the library's `PointedSSet`, whose module is not imported: its `|K|` notation
clashes with pattern matching here).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
noncomputable def basedMappingSpace [PointedSimplicialCategory C] (X Y : SymmetricSpectrum C) :
    Under (𝟙_ SSet.{v}) :=
  Under.mk (mappingSpacePoint X Y)

variable (C) in
/-- The evaluation functor `evₘ : SpC → ΣₘC`, `X ↦ Xₘ` with its `Σₘ`-action.
See more: Schwede, Symmetric spectra, Example 1.4.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
def ev (m : ℕ) : SymmetricSpectrum C ⥤ Action C (Equiv.Perm (Fin m)) where
  obj X := ⟨X.X m, (Aut.toEnd (X.X m)).comp (X.act m)⟩
  map f := ⟨Hom.app f m, Hom.act f m⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The semifree symmetric spectrum functor `Gₘ : ΣₘC → SpC`, left adjoint to `evₘ`.
See more: Schwede, Symmetric spectra, Example 1.4.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
noncomputable def semifree (m : ℕ) [(ev C m).IsRightAdjoint] :
    Action C (Equiv.Perm (Fin m)) ⥤ SymmetricSpectrum C :=
  (ev C m).leftAdjoint

variable (C) in
/-- The free symmetric spectrum functor `Fₘ : C → SpC`, left adjoint to `X ↦ Xₘ`;
`Fₘ K ≅ Gₘ(Σₘ⁺ ∧ K)`.
See more: Schwede, Symmetric spectra, Example 1.4.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
noncomputable def free (m : ℕ) [(ev C m ⋙ Action.forget C (Equiv.Perm (Fin m))).IsRightAdjoint] :
    C ⥤ SymmetricSpectrum C :=
  (ev C m ⋙ Action.forget C _).leftAdjoint

end SymmetricSpectrum

end SimplicialCategory

end CategoryTheory
