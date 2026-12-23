import Canon.Burnside.Bicategory
import Canon.Burnside.Correspondence.Sanity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tests for the Burnside 2-category

The composition convention on explicit arrows, the direction of a 2-morphism and the order
of the vertical composition on explicit correspondences, the matrix of a composite, the
classification of the 1-morphisms up to isomorphism by their matrices, the formulas for the
unit and associativity bijections and for whiskering, and the invertibility of every
2-morphism.
-/

namespace Burnside

namespace BicategorySanity

open CategoryTheory Bicategory CorrespondenceSanity

universe u

variable {W X Y Z : FiniteSet.{u}}

/-- Convention. The 1-morphisms from `X` to `Y` are the correspondences from `X` to `Y`, and
`f ≫ g` is the composite `g ∘ f` of correspondences. -/
theorem comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = Correspondence.comp g f :=
  rfl

/-- Convention. The identity 1-morphism is the identity correspondence. -/
theorem id_eq (X : FiniteSet.{u}) : 𝟙 X = Correspondence.id X :=
  rfl

/-- Example. The endomorphism of `{0, 1}` with one element, from `i` to `j`. -/
def arrow (i j : Fin 2) : ofFin 2 ⟶ ofFin 2 :=
  (⟨Fin 1, inferInstance, fun _ => i, fun _ => j⟩ : Correspondence (ofFin 2) (ofFin 2))

/-- Value. The arrow `0 → 1` followed by the arrow `1 → 1` has an element. -/
theorem nonempty_arrow_comp : Nonempty (arrow 0 1 ≫ arrow 1 1).carrier :=
  ⟨⟨((0 : Fin 1), (0 : Fin 1)), rfl⟩⟩

/-- Value. The arrow `1 → 1` followed by the arrow `0 → 1` has no element. -/
theorem isEmpty_arrow_comp : IsEmpty (arrow 1 1 ≫ arrow 0 1).carrier :=
  ⟨fun p => absurd p.2 (by decide : ¬((1 : Fin 2) = 0))⟩

/-- Value. The arrow `0 → 1` followed by the arrow `1 → 1` is the arrow `0 → 1`, up to a
2-morphism. -/
theorem nonempty_arrow_comp_hom : Nonempty (arrow 0 1 ≫ arrow 1 1 ⟶ arrow 0 1) :=
  ⟨Correspondence.Hom.mk
    { toFun := fun _ => (0 : Fin 1)
      invFun := fun _ => ⟨((0 : Fin 1), (0 : Fin 1)), rfl⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Subsingleton.elim (α := Fin 1) _ _))
      right_inv := fun _ => Subsingleton.elim (α := Fin 1) _ _ }
    (fun _ => rfl) (fun _ => rfl)⟩

/-- Value. The arrow `1 → 1` followed by the arrow `0 → 1` has no 2-morphism to the arrow
`0 → 1`. -/
theorem isEmpty_arrow_comp_hom : IsEmpty (arrow 1 1 ≫ arrow 0 1 ⟶ arrow 0 1) :=
  ⟨fun η => isEmpty_arrow_comp.false ((Correspondence.Hom.toEquiv η).symm (0 : Fin 1))⟩

/-- Example. The correspondence from a point to `{0, 1, 2}` with underlying set `{0, 1, 2}`
and target map `a ↦ a + k`. -/
def shift (k : Fin 3) : ofFin 1 ⟶ ofFin 3 :=
  (⟨Fin 3, inferInstance, fun _ => (0 : Fin 1), fun a => a + k⟩ :
    Correspondence (ofFin 1) (ofFin 3))

/-- Example. There is a 2-morphism from `shift 1` to `shift 0`. -/
theorem nonempty_shift_hom : Nonempty (shift 1 ⟶ shift 0) :=
  ⟨Correspondence.Hom.mk (Equiv.addRight 1 : Fin 3 ≃ Fin 3) (fun _ => rfl)
    (fun (a : Fin 3) => Fin.add_zero (a + 1))⟩

/-- Value. A 2-morphism from `f` to `g` is a bijection from the underlying set of `f` to that
of `g` over the target maps: every 2-morphism from `shift 1` to `shift 0` is `a ↦ a + 1`. -/
theorem toEquiv_shift (η : shift 1 ⟶ shift 0) (a : Fin 3) :
    Correspondence.Hom.toEquiv η a = (a + 1 : Fin 3) :=
  (Fin.add_zero (n := 3) (Correspondence.Hom.toEquiv η a)).symm.trans (η.target_comm a)

/-- Example. The correspondence from a point to a point with underlying set `{0, 1, 2}`. -/
def triple : ofFin 1 ⟶ ofFin 1 :=
  (⟨Fin 3, inferInstance, fun _ => (0 : Fin 1), fun _ => (0 : Fin 1)⟩ :
    Correspondence (ofFin 1) (ofFin 1))

/-- Example. A bijection of `{0, 1, 2}` is a 2-morphism from `triple` to itself. -/
def tripleHom (σ : Equiv.Perm (Fin 3)) : triple ⟶ triple :=
  Correspondence.Hom.mk σ (fun _ => rfl) (fun _ => rfl)

/-- Value. The vertical composite `η ≫ θ` is the bijection `η` followed by the bijection `θ`:
the exchange of `0` and `1` followed by the exchange of `1` and `2` sends `0` to `2`. -/
theorem comp_tripleHom_swap :
    Correspondence.Hom.toEquiv (tripleHom (Equiv.swap 0 1) ≫ tripleHom (Equiv.swap 1 2))
      (0 : Fin 3) = (2 : Fin 3) :=
  rfl

/-- Property. The matrix of `f ≫ g` is the product of the matrix of `f` and the matrix
of `g`. -/
theorem count_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) (z : Z.carrier) :
    count (f ≫ g) x z = ∑ᶠ y, count f x y * count g y z :=
  count_comp g f x z

/-- Property (Remark 4.1). Two 1-morphisms of the Burnside category are isomorphic exactly
when they have the same matrix: the isomorphism classes of correspondences from `X` to `Y`
are the matrices of natural numbers, composed by `count_comp_eq` as matrices. -/
theorem nonempty_hom_iff_count_eq (f g : X ⟶ Y) :
    Nonempty (f ⟶ g) ↔ ∀ x y, count f x y = count g x y := by
  refine ⟨fun ⟨η⟩ x y => count_eq_of_hom η x y, fun h => ?_⟩
  have := f.finite
  have := g.finite
  have hcount : ∀ (k : X ⟶ Y) (c : X.carrier × Y.carrier),
      Nat.card { a : k.carrier // (k.source a, k.target a) = c } = count k c.1 c.2 :=
    fun k c => Nat.card_congr (Equiv.subtypeEquivRight fun a =>
      (Prod.ext_iff : (k.source a, k.target a) = c ↔ k.source a = c.1 ∧ k.target a = c.2))
  have hcard : ∀ c : X.carrier × Y.carrier,
      Nat.card { a : f.carrier // (f.source a, f.target a) = c } =
        Nat.card { b : g.carrier // (g.source b, g.target b) = c } := fun c =>
    ((hcount f c).trans (h c.1 c.2)).trans (hcount g c).symm
  have he := Equiv.ofFiberEquiv_map fun c => (Finite.card_eq.1 (hcard c)).some
  exact ⟨Correspondence.Hom.mk (Equiv.ofFiberEquiv fun c => (Finite.card_eq.1 (hcard c)).some)
    (fun a => congrArg Prod.fst (he a)) (fun a => congrArg Prod.snd (he a))⟩

/-- Property. Every 2-morphism of the Burnside category is invertible. -/
theorem isIso_hom {f g : X ⟶ Y} (η : f ⟶ g) : IsIso η :=
  (Correspondence.isoOfHom η).isIso_hom

/-- Value. The vertical composite of 2-morphisms is the composite of the bijections. -/
theorem comp_toEquiv {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (a : f.carrier) :
    Correspondence.Hom.toEquiv (η ≫ θ) a = θ.toEquiv (η.toEquiv a) :=
  rfl

/-- Value. The left unitor `𝟙 X ≫ f ≅ f` is `(a, x) ↦ a`. -/
theorem leftUnitor_hom_toEquiv (f : X ⟶ Y) (a : f.carrier) (x : X.carrier)
    (h : x = f.source a) :
    Correspondence.Hom.toEquiv (λ_ f).hom ⟨(a, x), h⟩ = a :=
  rfl

/-- Value. The right unitor `f ≫ 𝟙 Y ≅ f` is `(y, a) ↦ a`. -/
theorem rightUnitor_hom_toEquiv (f : X ⟶ Y) (a : f.carrier) (y : Y.carrier)
    (h : f.target a = y) :
    Correspondence.Hom.toEquiv (ρ_ f).hom ⟨(y, a), h⟩ = a :=
  rfl

/-- Value. The associator `(f ≫ g) ≫ h ≅ f ≫ (g ≫ h)` is `(c, (b, a)) ↦ ((c, b), a)`. -/
theorem associator_hom_toEquiv (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (a : f.carrier)
    (b : g.carrier) (c : h.carrier) (hab : f.target a = g.source b)
    (hbc : g.target b = h.source c) :
    Correspondence.Hom.toEquiv (α_ f g h).hom ⟨(c, ⟨(b, a), hab⟩), hbc⟩ =
      ⟨(⟨(c, b), hbc⟩, a), hab⟩ :=
  rfl

/-- Value. Left whiskering `f ◁ η` is `(b, a) ↦ (η b, a)`. -/
theorem whiskerLeft_toEquiv (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) (a : f.carrier)
    (b : g.carrier) (hab : f.target a = g.source b) :
    (Correspondence.Hom.toEquiv (f ◁ η) ⟨(b, a), hab⟩).1 = (η.toEquiv b, a) :=
  rfl

/-- Value. Right whiskering `η ▷ h` is `(b, a) ↦ (b, η a)`. -/
theorem whiskerRight_toEquiv {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) (a : f.carrier)
    (b : h.carrier) (hab : f.target a = h.source b) :
    (Correspondence.Hom.toEquiv (η ▷ h) ⟨(b, a), hab⟩).1 = (b, η.toEquiv a) :=
  rfl

end BicategorySanity

end Burnside
