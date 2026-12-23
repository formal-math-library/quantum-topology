import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Naive equivariant spectra and Borel weak equivalences

For a topological group `G`, the category `Sh_G` of naive `G`-spectra of Freed–Hopkins §6.2:
spectra with an action of `G`, and equivariant maps. A map of `G`-spectra is a Borel weak
equivalence when it is a weak equivalence of the underlying spectra; the homotopy category
`ho Sh_G` is the localization at these maps, and `[X, Y]^{hG}` is its set of morphisms.

## Main definitions

* `GSpectrum G`: a naive `G`-spectrum; `GSpectrum.Hom`: an equivariant map of spectra.
* `GSpectrum.forget`: the functor `Sh_G ⥤ S` that forgets the action.
* `GSpectrum.borelWeakEquivalences G`: the Borel weak equivalences.
* `GSpectrum.BorelHomotopyCategory G`, `GSpectrum.toBorelHomotopyCategory G`: `ho Sh_G` with its
  universal homotopy functor; `GSpectrum.BorelHomotopyClasses X Y`: the set `[X, Y]^{hG}`.
* `GSpectrum.trivial G`: the functor `S ⥤ Sh_G` giving a spectrum the trivial action.
-/

universe u

open CategoryTheory
open scoped unitInterval

/-- A naive `G`-spectrum: a spectrum `{X_n, s_n}` in which each pointed space `X_n` carries a
continuous left action of `G` fixing the base point, and each structure map
`s_n : S¹ ∧ X_n → X_{n+1}` is equivariant, `G` acting trivially on `S¹`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: freed-hopkins-reflection-positivity-invertible-phases p.43
Convention: `G` is any group with a topology; the source takes a compact Lie group. -/
structure GSpectrum (G : Type u) [Group G] [TopologicalSpace G] extends SequentialSpectrum.{u} where
  /-- The action of `G` on `X_n`. -/
  act : ∀ n, G → space n → space n
  /-- The unit acts as the identity. -/
  act_one : ∀ n x, act n 1 x = x
  /-- The action of a product is the composite of the actions. -/
  act_mul : ∀ n g h x, act n (g * h) x = act n g (act n h x)
  /-- The action `G × X_n → X_n` is continuous. -/
  continuous_act : ∀ n, Continuous fun p : G × space n => act n p.1 p.2
  /-- The base point is fixed. -/
  act_base : ∀ n g, act n g (base n) = base n
  /-- The structure maps are equivariant, for the trivial action on the circle. -/
  act_structMap : ∀ n g t x, act (n + 1) g (structMap n (t, x)) = structMap n (t, act n g x)

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A map of naive `G`-spectra: a map of spectra whose maps `X_n → Y_n` are equivariant.

See more: freed-hopkins-reflection-positivity-invertible-phases p.43 -/
@[ext]
structure Hom (X Y : GSpectrum.{u} G) where
  /-- The underlying map of spectra. -/
  hom : X.toSequentialSpectrum ⟶ Y.toSequentialSpectrum
  /-- The maps `X_n → Y_n` are equivariant. -/
  hom_act : ∀ n g x, SequentialSpectrum.Hom.app hom n (X.act n g x) =
    Y.act n g (SequentialSpectrum.Hom.app hom n x)

instance : Category (GSpectrum.{u} G) where
  Hom := Hom
  id X := ⟨𝟙 X.toSequentialSpectrum, fun _ _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n a x =>
    (congrArg (SequentialSpectrum.Hom.app g.hom n) (f.hom_act n a x)).trans
      (g.hom_act n a (SequentialSpectrum.Hom.app f.hom n x))⟩

@[simp]
theorem id_hom (X : GSpectrum.{u} G) : Hom.hom (𝟙 X) = 𝟙 X.toSequentialSpectrum := rfl

@[simp]
theorem comp_hom {X Y Z : GSpectrum.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g := rfl

@[ext]
theorem hom_ext {X Y : GSpectrum.{u} G} {f g : X ⟶ Y} (h : Hom.hom f = Hom.hom g) : f = g :=
  Hom.ext h

/-- The functor `Sh_G ⥤ S` forgetting the action of `G`. -/
def forget (G : Type u) [Group G] [TopologicalSpace G] :
    GSpectrum.{u} G ⥤ SequentialSpectrum.{u} where
  obj X := X.toSequentialSpectrum
  map f := Hom.hom f

/-- The Borel weak equivalences of naive `G`-spectra: the equivariant maps that are weak
equivalences of the underlying spectra, that is, induce isomorphisms on all homotopy groups `π_n`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: freed-hopkins-reflection-positivity-invertible-phases p.39
See more: freed-hopkins-reflection-positivity-invertible-phases p.43 -/
def borelWeakEquivalences (G : Type u) [Group G] [TopologicalSpace G] :
    MorphismProperty (GSpectrum.{u} G) :=
  fun _ _ f => SequentialSpectrum.weakEquivalences ((forget G).map f)

/-- The homotopy category `ho Sh_G` of naive `G`-spectra: the localization of `Sh_G` at the Borel
weak equivalences, the target of the universal functor out of `Sh_G` that takes Borel weak
equivalences to isomorphisms.

See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: freed-hopkins-reflection-positivity-invertible-phases p.39
See more: freed-hopkins-reflection-positivity-invertible-phases p.40
See more: freed-hopkins-reflection-positivity-invertible-phases p.43 -/
abbrev BorelHomotopyCategory (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  (borelWeakEquivalences.{u} G).Localization

/-- The category structure of `ho Sh_G`. -/
noncomputable instance (G : Type u) [Group G] [TopologicalSpace G] :
    Category (BorelHomotopyCategory.{u} G) := inferInstance

/-- The universal homotopy functor `Sh_G ⥤ ho Sh_G`. -/
abbrev toBorelHomotopyCategory (G : Type u) [Group G] [TopologicalSpace G] :
    GSpectrum.{u} G ⥤ BorelHomotopyCategory.{u} G :=
  (borelWeakEquivalences G).Q

/-- The set `[X, Y]^{hG} = ho Sh_G (X, Y)` of equivariant homotopy classes of maps of `G`-spectra. -/
abbrev BorelHomotopyClasses (X Y : GSpectrum.{u} G) : Type (u + 1) :=
  (toBorelHomotopyCategory G).obj X ⟶ (toBorelHomotopyCategory G).obj Y

/-- A spectrum regarded as a naive `G`-spectrum with the trivial action, every element of `G`
acting by the identity on every space: the functor `S ⥤ Sh_G`. A map of spectra is regarded as
an equivariant map.

See more: freed-hopkins-reflection-positivity-invertible-phases p.45 -/
def trivial (G : Type u) [Group G] [TopologicalSpace G] :
    SequentialSpectrum.{u} ⥤ GSpectrum.{u} G where
  obj X :=
    { toSequentialSpectrum := X
      act := fun _ _ x => x
      act_one := fun _ _ => rfl
      act_mul := fun _ _ _ _ => rfl
      continuous_act := fun _ => continuous_snd
      act_base := fun _ _ => rfl
      act_structMap := fun _ _ _ _ => rfl }
  map f := Hom.mk f fun _ _ _ => rfl

end GSpectrum
