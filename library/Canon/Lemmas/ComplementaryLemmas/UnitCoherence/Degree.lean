/-
The degree of a 2-cell between 1-cells over a fixed object of a bicategory.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Degrees of 2-cells

Let `I` be an object of a bicategory. The 2-cells `𝟙 I ⟶ 𝟙 I`, the *scalars* of `I`, form a
commutative monoid. They act on every 1-cell `t : X ⟶ I`, and if `t` is an equivalence then every
2-cell `t ⟶ t` is the action of exactly one scalar.

An object is *pointed* if an equivalence `X ⟶ I` is chosen, and a 1-cell between pointed objects is
*marked* if an isomorphism of the triangle over `I` is chosen. A 2-cell between marked 1-cells then
has a *degree*, the scalar by which it differs from the identity of the triangles. Degrees are
multiplicative for vertical composition and do not see whiskerings and the coherence isomorphisms
of the bicategory.

## Main definitions

* `ComplementaryLemmas.UnitCoherence.Scalar I`: the commutative monoid of scalars.
* `ComplementaryLemmas.UnitCoherence.Pointed`, `ComplementaryLemmas.UnitCoherence.Marked`: the two choices.
* `ComplementaryLemmas.UnitCoherence.deg`: the degree of a 2-cell.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M]

/-- The scalars of an object: the 2-cells from its identity to itself. -/
@[ext] structure Scalar (I : M) : Type w where
  /-- The 2-cell. -/
  cell : 𝟙 I ⟶ 𝟙 I

/-- Scalars commute. -/
theorem scalar_comp_comm {I : M} (a b : 𝟙 I ⟶ 𝟙 I) : a ≫ b = b ≫ a := by
  have ha : a ▷ 𝟙 I = (ρ_ (𝟙 I)).hom ≫ a ≫ (ρ_ (𝟙 I)).inv := whiskerRight_id a
  have hb : 𝟙 I ◁ b = (ρ_ (𝟙 I)).hom ≫ b ≫ (ρ_ (𝟙 I)).inv := by
    rw [id_whiskerLeft, unitors_equal, unitors_inv_equal]
  have h := whisker_exchange a b
  rw [ha, hb] at h
  simpa using h.symm

/-- The scalars are a commutative monoid under composition. -/
instance (I : M) : CommMonoid (Scalar I) where
  mul a b := ⟨a.cell ≫ b.cell⟩
  one := ⟨𝟙 (𝟙 I)⟩
  mul_assoc _ _ _ := Scalar.ext (Category.assoc _ _ _)
  one_mul _ := Scalar.ext (Category.id_comp _)
  mul_one _ := Scalar.ext (Category.comp_id _)
  mul_comm a b := Scalar.ext (scalar_comp_comm a.cell b.cell)

theorem cell_one (I : M) : (1 : Scalar I).cell = 𝟙 (𝟙 I) := rfl

theorem cell_mul {I : M} (a b : Scalar I) : (a * b).cell = a.cell ≫ b.cell := rfl

section Act

variable {I X Y : M}

/-- The action of a scalar on a 1-cell into `I`. -/
def act (t : X ⟶ I) (a : Scalar I) : t ⟶ t :=
  (ρ_ t).inv ≫ t ◁ a.cell ≫ (ρ_ t).hom

theorem act_one (t : X ⟶ I) : act t 1 = 𝟙 t := by
  simp [act, cell_one]

theorem act_mul (t : X ⟶ I) (a b : Scalar I) : act t (a * b) = act t a ≫ act t b := by
  simp [act, cell_mul]

/-- The action is natural in the 1-cell. -/
theorem act_naturality {t t' : X ⟶ I} (θ : t ⟶ t') (a : Scalar I) :
    θ ≫ act t' a = act t a ≫ θ := by
  simp only [act, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The action on a composite is the whiskered action. -/
theorem whiskerLeft_act (f : X ⟶ Y) (t : Y ⟶ I) (a : Scalar I) :
    f ◁ act t a = act (f ≫ t) a := by
  simp [act]

/-- On an equivalence the action is faithful and every 2-cell is given by a scalar. -/
theorem act_bijective {t : X ⟶ I} (ht : Bicategory.IsEquivalence t) :
    Function.Bijective (act t) := by
  obtain ⟨t', ⟨η⟩, ⟨ε⟩⟩ := ht
  let P := (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence I
  have h₁ : Function.Bijective fun a : 𝟙 I ⟶ 𝟙 I => t ◁ a :=
    ⟨fun _ _ h => P.functor.map_injective h, fun b => P.functor.map_surjective b⟩
  have h₂ : Function.Bijective fun b : t ≫ 𝟙 I ⟶ t ≫ 𝟙 I => (ρ_ t).inv ≫ b ≫ (ρ_ t).hom :=
    ⟨fun _ _ h => by simpa using h, fun c => ⟨(ρ_ t).hom ≫ c ≫ (ρ_ t).inv, by simp⟩⟩
  exact (h₂.comp h₁).comp ⟨fun _ _ => Scalar.ext, fun a => ⟨⟨a⟩, rfl⟩⟩

end Act

/-- An object with a chosen equivalence to `I`. -/
class Pointed (I X : M) where
  /-- The equivalence. -/
  point (I X) : X ⟶ I
  isEquivalence (I X) : Bicategory.IsEquivalence point

open Pointed (point)

/-- A marking of a 1-cell between pointed objects: an isomorphism of the triangle over `I`. -/
class Marked (I : M) {X Y : M} [Pointed I X] [Pointed I Y] (f : X ⟶ Y) where
  /-- The isomorphism. -/
  mark (I f) : f ≫ point I Y ≅ point I X

open Marked (mark)

variable (I : M) {X Y Z W : M} [Pointed I X] [Pointed I Y] [Pointed I Z] [Pointed I W]

/-- The object `I` is pointed by its identity. -/
instance pointedSelf : Pointed I I := ⟨𝟙 I, IsEquivalence.id I⟩

/-- An identity is marked. -/
instance markedId (X : M) [Pointed I X] : Marked I (𝟙 X) := ⟨λ_ _⟩

/-- A composite of marked 1-cells is marked. -/
instance markedComp (f : X ⟶ Y) (g : Y ⟶ Z) [Marked I f] [Marked I g] : Marked I (f ≫ g) :=
  ⟨α_ f g _ ≪≫ whiskerLeftIso f (mark I g) ≪≫ mark I f⟩

/-- The chosen equivalence is marked. -/
instance markedPoint (X : M) [Pointed I X] : Marked I (point I X) := ⟨ρ_ _⟩

theorem mark_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Marked I f] [Marked I g] :
    mark I (f ≫ g) = α_ f g _ ≪≫ whiskerLeftIso f (mark I g) ≪≫ mark I f := rfl

theorem mark_id (X : M) [Pointed I X] : mark I (𝟙 X) = λ_ _ := rfl

theorem mark_point (X : M) [Pointed I X] : mark I (point I X) = ρ_ _ := rfl

section Degree

variable {f g h : X ⟶ Y} [Marked I f] [Marked I g] [Marked I h]

theorem existsUnique_deg (η : f ⟶ g) :
    ∃! a : Scalar I, η ▷ point I Y ≫ (mark I g).hom = (mark I f).hom ≫ act (point I X) a := by
  obtain ⟨a, ha⟩ := (act_bijective (Pointed.isEquivalence I X)).2
    ((mark I f).inv ≫ η ▷ point I Y ≫ (mark I g).hom)
  refine ⟨a, by simp [ha], fun b hb => ?_⟩
  refine (act_bijective (Pointed.isEquivalence I X)).1 ?_
  rw [ha, hb, Iso.inv_hom_id_assoc]

/-- The *degree* of a 2-cell between marked 1-cells: the scalar by which it differs from the
identity of the triangles over `I`. -/
noncomputable def deg (η : f ⟶ g) : Scalar I := (existsUnique_deg I η).choose

variable {I}

theorem deg_spec (η : f ⟶ g) :
    η ▷ point I Y ≫ (mark I g).hom = (mark I f).hom ≫ act (point I X) (deg I η) :=
  (existsUnique_deg I η).choose_spec.1

theorem deg_eq {η : f ⟶ g} {a : Scalar I}
    (h : η ▷ point I Y ≫ (mark I g).hom = (mark I f).hom ≫ act (point I X) a) : deg I η = a :=
  ((existsUnique_deg I η).choose_spec.2 a h).symm

/-- Two parallel 2-cells of the same degree are equal. -/
theorem eq_of_deg_eq {η θ : f ⟶ g} (h : deg I η = deg I θ) : η = θ := by
  have e := (deg_spec (I := I) η).trans ((congrArg _ (congrArg _ h)).trans (deg_spec θ).symm)
  rw [cancel_mono] at e
  obtain ⟨t', ⟨ηt⟩, ⟨εt⟩⟩ := Pointed.isEquivalence I Y
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit ηt εt).postcompEquivalence
    X).functor.map_injective e

variable (I) in
@[simp] theorem deg_id (f : X ⟶ Y) [Marked I f] : deg I (𝟙 f) = 1 :=
  deg_eq (by simp [act_one])

@[simp] theorem deg_comp (η : f ⟶ g) (θ : g ⟶ h) : deg I (η ≫ θ) = deg I η * deg I θ :=
  deg_eq (by rw [comp_whiskerRight, Category.assoc, deg_spec, reassoc_of% (deg_spec η), act_mul])

/-- The degrees of an isomorphism and of its inverse are inverse to each other. -/
theorem deg_hom_mul_deg_inv (e : f ≅ g) : deg I e.hom * deg I e.inv = 1 := by
  rw [← deg_comp, Iso.hom_inv_id, deg_id]

theorem deg_inv_mul_deg_hom (e : f ≅ g) : deg I e.inv * deg I e.hom = 1 := by
  rw [mul_comm, deg_hom_mul_deg_inv]

theorem deg_inv_eq_one {e : f ≅ g} (h : deg I e.hom = 1) : deg I e.inv = 1 := by
  simpa [h] using deg_hom_mul_deg_inv (I := I) e

end Degree

section Whisker

variable {I}

@[simp] theorem deg_whiskerLeft (f : X ⟶ Y) [Marked I f] {g h : Y ⟶ Z} [Marked I g] [Marked I h]
    (η : g ⟶ h) : deg I (f ◁ η) = deg I η :=
  deg_eq (by
    simp only [mark_comp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whisker_assoc,
      Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, deg_spec, Bicategory.whiskerLeft_comp_assoc,
      whiskerLeft_act, act_naturality])

@[simp] theorem deg_whiskerRight {f g : X ⟶ Y} [Marked I f] [Marked I g] (η : f ⟶ g) (h : Y ⟶ Z)
    [Marked I h] : deg I (η ▷ h) = deg I η :=
  deg_eq (by
    simp only [mark_comp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, deg_spec])

@[simp] theorem deg_associator_hom (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) [Marked I f] [Marked I g]
    [Marked I h] : deg I (α_ f g h).hom = 1 :=
  deg_eq (by simp [mark_comp, act_one])

@[simp] theorem deg_leftUnitor_hom (f : X ⟶ Y) [Marked I f] : deg I (λ_ f).hom = 1 :=
  deg_eq (by simp [mark_comp, mark_id, act_one])

@[simp] theorem deg_rightUnitor_hom (f : X ⟶ Y) [Marked I f] : deg I (ρ_ f).hom = 1 :=
  deg_eq (by simp [mark_comp, mark_id, act_one])

@[simp] theorem deg_associator_inv (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) [Marked I f] [Marked I g]
    [Marked I h] : deg I (α_ f g h).inv = 1 :=
  deg_inv_eq_one (deg_associator_hom f g h)

@[simp] theorem deg_leftUnitor_inv (f : X ⟶ Y) [Marked I f] : deg I (λ_ f).inv = 1 :=
  deg_inv_eq_one (deg_leftUnitor_hom f)

@[simp] theorem deg_rightUnitor_inv (f : X ⟶ Y) [Marked I f] : deg I (ρ_ f).inv = 1 :=
  deg_inv_eq_one (deg_rightUnitor_hom f)

/-- The isomorphism of a marking has degree one. -/
@[simp] theorem deg_mark_hom (f : X ⟶ Y) [Marked I f] : deg I (mark I f).hom = 1 :=
  deg_eq (by
    rw [mark_comp, mark_point, mark_point, act_one]
    change (mark I f).hom ▷ 𝟙 I ≫ (ρ_ (point I X)).hom =
      ((α_ f (point I Y) (𝟙 I)).hom ≫ f ◁ (ρ_ (point I Y)).hom ≫ (mark I f).hom) ≫ 𝟙 _
    simp)

@[simp] theorem deg_mark_inv (f : X ⟶ Y) [Marked I f] : deg I (mark I f).inv = 1 :=
  deg_inv_eq_one (deg_mark_hom f)

end Whisker

end ComplementaryLemmas.UnitCoherence
