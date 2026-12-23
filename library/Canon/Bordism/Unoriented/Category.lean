/-
The unoriented bordism category.
-/
import Canon.Bordism.Unoriented.Glue
import Canon.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Mathlib.CategoryTheory.Category.Basic

/-!
# The unoriented bordism category

The closed manifolds of dimension `m` are the objects of a category whose morphisms from `M` to
`N` are the classes of bordisms of dimension `m + 1` from `M` to `N` under
`Unoriented.BordismB.Equiv`.  Two morphisms are composed by gluing bordisms along the common
boundary, and the identity of `M` is the class of the cylinder `[0, 1] × M`.

## Main definitions

* `Unoriented.BordismB.Hom M N`: the classes of bordisms from `M` to `N`.
* `Unoriented.BordismB.Hom.mk W`: the class of the bordism `W`, the morphism which `W` represents.
* `Unoriented.BordismB.Hom.IsComp f g h`: the class `h` contains a gluing of a bordism of `f` and a
  bordism of `g`.
* `Unoriented.BordismB.Hom.comp f g`: the composite, the only class `h` with
  `Unoriented.BordismB.Hom.IsComp f g h`.
* `Unoriented.BordismB.Hom.id M`: the class of the cylinder over `M`.
* `Unoriented.BordismB.ClosedManifold.category`: the bordism category.

## Implementation notes

Composition is defined by what a gluing is (`Unoriented.BordismB.IsGluing`), not by a construction of
one: two classes have exactly one composite (`Unoriented.BordismB.Hom.existsUnique_isComp`), because
two composable bordisms have a gluing (`Unoriented.BordismB.glue`) and gluings of equivalent bordisms
are equivalent.
-/

namespace Unoriented

open CategoryTheory

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P Q : ClosedManifold m}

/-- The equivalence of bordisms from `M` to `N`, as a setoid. -/
def setoid (M N : ClosedManifold m) : Setoid (BordismB M N) :=
  ⟨BordismB.Equiv, equiv_equivalence M N⟩

/-- The morphisms from `M` to `N` in the bordism category: the classes of bordisms from `M` to
`N` under `Unoriented.BordismB.Equiv`. -/
def Hom (M N : ClosedManifold m) : Type 1 :=
  Quotient (setoid M N)

namespace Hom

/-- The class of a bordism `W` from `M` to `N` under `Unoriented.BordismB.Equiv`: the morphism from
`M` to `N` of the unoriented bordism category which `W` represents. It is the morphism of the
source, whose bordisms are compact manifolds with a diffeomorphism of `M ⊔ N` with their boundary,
without collars: `W` represents the morphism of such a manifold exactly when a diffeomorphism
between them respects the identifications of the boundaries
(`Unoriented.UncollaredBordism.toHom_eq_mk_iff`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.66 -/
def mk (W : BordismB M N) : Hom M N :=
  Quotient.mk (setoid M N) W

/-- Every class of bordisms is the class of a bordism. -/
theorem exists_rep (f : Hom M N) : ∃ W : BordismB M N, mk W = f :=
  Quotient.exists_rep f

/-- The class `h` is a composite of the classes `f` and `g`: some bordism in `h` is a gluing,
along `N`, of a bordism in `f` and a bordism in `g`. -/
def IsComp (f : Hom M N) (g : Hom N P) (h : Hom M P) : Prop :=
  ∃ (W₁ : BordismB M N) (W₂ : BordismB N P) (X : BordismB M P) (j₁ : W₁.carrier → X.carrier)
    (j₂ : W₂.carrier → X.carrier), mk W₁ = f ∧ mk W₂ = g ∧ mk X = h ∧ IsGluing W₁ W₂ X j₁ j₂

/-- Two composable classes of bordisms have exactly one composite: bordisms can be glued, and
gluings of equivalent bordisms are equivalent. -/
theorem existsUnique_isComp (f : Hom M N) (g : Hom N P) : ∃! h : Hom M P, IsComp f g h := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  refine ⟨mk (glue W₁ W₂),
    ⟨W₁, W₂, glue W₁ W₂, glueInl W₁ W₂, glueInr W₁ W₂, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩, ?_⟩
  rintro _ ⟨W₁', W₂', X, j₁, j₂, h₁, h₂, rfl, hX⟩
  exact Quotient.sound
    (hX.equiv_of_equiv (isGluing_glue W₁ W₂) (Quotient.exact h₁) (Quotient.exact h₂))

/-- The composite of two classes of bordisms: the class of the gluings of a bordism in `f` and
a bordism in `g` along the common boundary. -/
def comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  Exists.choose (existsUnique_isComp f g)

/-- The composite of two classes is a composite of them. -/
theorem isComp_comp (f : Hom M N) (g : Hom N P) : IsComp f g (f.comp g) :=
  (Exists.choose_spec (existsUnique_isComp f g)).1

/-- A composite of two classes is their composite. -/
theorem comp_eq_of_isComp {f : Hom M N} {g : Hom N P} {h : Hom M P} (H : IsComp f g h) :
    f.comp g = h :=
  ((Exists.choose_spec (existsUnique_isComp f g)).2 h H).symm

/-- The identity of `M` in the bordism category: the class of the cylinder `[0, 1] × M`. -/
def id (M : ClosedManifold m) : Hom M M :=
  mk (cylinder M)

/-- Composing with the class of the cylinder over the source changes nothing. -/
theorem id_comp (f : Hom M N) : (id M).comp f = f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self W
  exact comp_eq_of_isComp ⟨cylinder M, W, W, j₁, j₂, rfl, rfl, rfl, h⟩

/-- Composing with the class of the cylinder over the target changes nothing. -/
theorem comp_id (f : Hom M N) : f.comp (id N) = f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder W
  exact comp_eq_of_isComp ⟨W, cylinder N, W, j₁, j₂, rfl, rfl, rfl, h⟩

/-- Composition of classes of bordisms is associative. -/
theorem comp_assoc (f : Hom M N) (g : Hom N P) (h : Hom P Q) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  obtain ⟨W₃, rfl⟩ := exists_rep h
  have h₁₂ := isGluing_glue W₁ W₂
  have h₂₃ := isGluing_glue W₂ W₃
  have hZ := isGluing_glue (glue W₁ W₂) W₃
  rw [comp_eq_of_isComp ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, h₁₂⟩,
    comp_eq_of_isComp ⟨W₂, W₃, _, _, _, rfl, rfl, rfl, h₂₃⟩,
    comp_eq_of_isComp ⟨_, W₃, _, _, _, rfl, rfl, rfl, hZ⟩]
  exact (comp_eq_of_isComp ⟨W₁, _, _, _, _, rfl, rfl, rfl, h₁₂.assoc h₂₃ hZ⟩).symm

end Hom

/-- The unoriented bordism category: its objects are the closed manifolds of dimension `m`, and
a morphism from `M` to `N` is a class of bordisms of dimension `m + 1` from `M` to `N` under
`Unoriented.BordismB.Equiv`.  The bordisms here have collars;
`Unoriented.UncollaredBordism.exists_toHom_uncollared` proves that the category is the one defined
without them: a morphism from `M` to `N` is a compact manifold `W` with a specified diffeomorphism
of `M ⊔ N` with the boundary of `W`, up to the diffeomorphisms compatible with the specified ones,
and the composite is given by gluing along the common boundary.  The composite of the classes of
`W₁` and `W₂` is the class of a gluing of `W₁` and `W₂`, and the identity of `M` is the class of the
cylinder `[0, 1] × M`.  In the notation of Mathlib, `f ≫ g` is `f` followed by `g`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66
Convention: objects have dimension `m` and bordisms dimension `m + 1`, so the source's `n` is `m + 1`; bordisms carry collars of their ends, so that gluing needs no choice; the identity of `M` is the class of the cylinder, unit interval times `M`; the disjoint union is a separate instance. -/
instance ClosedManifold.category : Category (ClosedManifold m) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

end BordismB

end

end Unoriented
