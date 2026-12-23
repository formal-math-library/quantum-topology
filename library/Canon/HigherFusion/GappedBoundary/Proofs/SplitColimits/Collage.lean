import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.Const

/-!
# The collage of an adjunction

The collage of an adjunction `L ⊣ u` between categories `J` and `S` has the objects of both, with
the arrows `L s ⟶ j` from the object `s` to the object `j`. Forgetting the side gives a functor to
`S` with the inclusion of `S` as a section, and a transformation from the composite to the
identity which it sends to identities; applying `L` gives a functor to `J` with the inclusion of
`J` as a section, and a transformation from the identity to the composite which is the identity
on `J`. So a map out of the nerve of `S` and its restriction along `u` are compared through the
collage by deformations.

## Main definitions

* `HigherFusion.SplitColimits.Collage adj`: the collage, with `base` and `over`.
* `Collage.toRight`, `Collage.toLeft`: the functors to `S` and to `J`.
* `Collage.toRightHom`, `Collage.toLeftHom`: the two transformations.
-/

open CategoryTheory

namespace HigherFusion.SplitColimits

variable {J S : Type} [SmallCategory J] [SmallCategory S] {L : S ⥤ J} {u : J ⥤ S}

/-- The objects of the collage of an adjunction: those of the target of the left adjoint and
those of its source. -/
inductive Collage (adj : L ⊣ u) : Type
  /-- An object of the target of the left adjoint. -/
  | base (j : J) : Collage adj
  /-- An object of the source of the left adjoint. -/
  | over (s : S) : Collage adj

namespace Collage

variable (adj : L ⊣ u)

/-- The arrows of the collage. -/
def Hom : Collage adj → Collage adj → Type
  | base j, base j' => j ⟶ j'
  | over s, over s' => s ⟶ s'
  | over s, base j => L.obj s ⟶ j
  | base _, over _ => PEmpty

/-- The identities of the collage. -/
def idHom : ∀ x : Collage adj, Hom adj x x
  | base j => 𝟙 j
  | over s => 𝟙 s

/-- The composition of the collage. -/
def compHom : ∀ {x y z : Collage adj}, Hom adj x y → Hom adj y z → Hom adj x z
  | base _, base _, base _, f, g => (f ≫ g : _ ⟶ _)
  | over _, base _, base _, f, g => (f ≫ g : _ ⟶ _)
  | over _, over _, base _, f, g => (L.map f ≫ g : _ ⟶ _)
  | over _, over _, over _, f, g => (f ≫ g : _ ⟶ _)
  | base _, over _, _, f, _ => f.elim
  | base _, base _, over _, _, g => g.elim
  | over _, base _, over _, _, g => g.elim

instance : SmallCategory (Collage adj) where
  Hom := Hom adj
  id := idHom adj
  comp := compHom adj
  id_comp {x y} f := by
    cases x <;> cases y <;>
      first
      | exact f.elim
      | exact Category.id_comp f
      | exact (congrArg (· ≫ f) (L.map_id _)).trans (Category.id_comp f)
  comp_id {x y} f := by
    cases x <;> cases y <;>
      first
      | exact f.elim
      | exact Category.comp_id f
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first
      | exact f.elim
      | exact g.elim
      | exact h.elim
      | exact Category.assoc f g h
      | exact Category.assoc _ g h
      | exact (congrArg (· ≫ h) (L.map_comp f g)).trans (Category.assoc _ _ h)

/-- The inclusion of the target of the left adjoint. -/
def baseIncl : J ⥤ Collage adj where
  obj := base
  map f := f

/-- The inclusion of the source of the left adjoint. -/
def overIncl : S ⥤ Collage adj where
  obj := over
  map f := f

/-- The objects of the collage in the source of the left adjoint. -/
def toRightObj : Collage adj → S
  | base j => u.obj j
  | over s => s

/-- The arrows of the collage in the source of the left adjoint. -/
def toRightMap : ∀ {x y : Collage adj}, (x ⟶ y) → (toRightObj adj x ⟶ toRightObj adj y)
  | base _, base _, f => u.map f
  | over _, over _, f => f
  | over _, base _, f => adj.homEquiv _ _ f
  | base _, over _, f => PEmpty.elim f

/-- Forgetting the side, through the right adjoint. -/
def toRight : Collage adj ⥤ S where
  obj := toRightObj adj
  map := toRightMap adj
  map_id x := by cases x <;> first | exact u.map_id _ | rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact f.elim
      | exact g.elim
      | exact u.map_comp f g
      | exact adj.homEquiv_naturality_right f g
      | exact adj.homEquiv_naturality_left f g
      | rfl

/-- The objects of the collage in the target of the left adjoint. -/
def toLeftObj : Collage adj → J
  | base j => j
  | over s => L.obj s

/-- The arrows of the collage in the target of the left adjoint. -/
def toLeftMap : ∀ {x y : Collage adj}, (x ⟶ y) → (toLeftObj adj x ⟶ toLeftObj adj y)
  | base _, base _, f => f
  | over _, over _, f => L.map f
  | over _, base _, f => f
  | base _, over _, f => PEmpty.elim f

/-- Applying the left adjoint to the objects on its side. -/
def toLeft : Collage adj ⥤ J where
  obj := toLeftObj adj
  map := toLeftMap adj
  map_id x := by cases x <;> first | exact L.map_id _ | rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact f.elim
      | exact g.elim
      | exact L.map_comp f g
      | rfl

/-- The inclusion of `S` is a section of forgetting the side. -/
theorem overIncl_toRight : overIncl adj ⋙ toRight adj = 𝟭 S :=
  rfl

/-- The inclusion of `J` is a section of applying the left adjoint. -/
theorem baseIncl_toLeft : baseIncl adj ⋙ toLeft adj = 𝟭 J :=
  rfl

/-- Forgetting the side restricts to the right adjoint. -/
theorem baseIncl_toRight : baseIncl adj ⋙ toRight adj = u :=
  rfl

/-- The components of the transformation to the applied left adjoint. -/
def toLeftApp : ∀ x : Collage adj, x ⟶ (toLeft adj ⋙ baseIncl adj).obj x
  | base j => 𝟙 j
  | over s => 𝟙 (L.obj s)

/-- Each object maps to its image under the left adjoint. -/
def toLeftHom : 𝟭 (Collage adj) ⟶ toLeft adj ⋙ baseIncl adj where
  app := toLeftApp adj
  naturality {x y} f := by
    rcases x with j | a <;> rcases y with j' | a'
    · exact (Category.comp_id _).trans (Category.id_comp f).symm
    · exact f.elim
    · exact (Category.comp_id (obj := J) (show L.obj a ⟶ j' from f)).trans
        (Category.id_comp (obj := J) (show L.obj a ⟶ j' from f)).symm
    · exact (Category.comp_id (L.map f)).trans (Category.id_comp (L.map f)).symm

/-- On `J` the transformation to the applied left adjoint is the identity. -/
theorem toLeftHom_app_base (j : J) : (toLeftHom adj).app (base j) = 𝟙 (base j : Collage adj) :=
  rfl

/-- The components of the transformation from the image in `S`. -/
def toRightApp : ∀ x : Collage adj, (toRight adj ⋙ overIncl adj).obj x ⟶ x
  | base j => adj.counit.app j
  | over s => 𝟙 s

/-- Each object receives a map from its image in `S`. -/
def toRightHom : toRight adj ⋙ overIncl adj ⟶ 𝟭 (Collage adj) where
  app := toRightApp adj
  naturality {x y} f := by
    rcases x with j | a <;> rcases y with j' | a'
    · exact adj.counit.naturality f
    · exact f.elim
    · refine ((adj.homEquiv_counit _ _ _).symm.trans
        ((adj.homEquiv _ _).symm_apply_apply f)).trans ?_
      change (show L.obj a ⟶ j' from f) = L.map (𝟙 a) ≫ (show L.obj a ⟶ j' from f)
      rw [L.map_id, Category.id_comp]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Forgetting the side sends the transformation from the image to identities. -/
theorem toRight_map_toRightHom_app (x : Collage adj) :
    (toRight adj).map ((toRightHom adj).app x) = 𝟙 ((toRight adj).obj x) := by
  cases x with
  | base j =>
    refine (adj.homEquiv_unit _ _ _).trans ?_
    exact adj.right_triangle_components j
  | over s => rfl

end Collage

end HigherFusion.SplitColimits
