import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Sites.JointlySurjective
import Mathlib.CategoryTheory.Subfunctor.Basic
import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocallySpatial
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Morphism
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sites.Descent.IsStack

universe w u v

open CategoryTheory Opposite Limits Topology

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Cat.{v, v})

/-- The presheaf of isomorphisms of `X`: `S ↦ {(a, b, φ : a ≅ b)}`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def isos : Cᵒᵖ ⥤ Type v where
  obj S := Σ (a b : X.obj S), a ≅ b
  map h := TypeCat.ofHom fun e => ⟨(X.map h).toFunctor.obj e.1, (X.map h).toFunctor.obj e.2.1,
    (X.map h).toFunctor.mapIso e.2.2⟩
  map_id S := ConcreteCategory.hom_ext _ _ fun _ => by rw [X.map_id]; rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => by rw [X.map_comp]; rfl

/-- Source and target `(a, b, φ) ↦ (a, b)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
noncomputable def isosEnds : X.isos ⟶ (X ⋙ Cat.objects) ⨯ (X ⋙ Cat.objects) :=
  prod.lift { app S := TypeCat.ofHom fun e => e.1 } { app S := TypeCat.ofHom fun e => e.2.1 }

/-- A strict map `g : X → Y` acts on isomorphisms.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Remark IV.1.6.
Catalogue: nt-def-artin-v-stack-over-a-base-s. -/
def isosMap {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : X ⟶ Y) : X.isos ⟶ Y.isos where
  app S := TypeCat.ofHom fun e => ⟨(g.app S).toFunctor.obj e.1, (g.app S).toFunctor.obj e.2.1,
    (g.app S).toFunctor.mapIso e.2.2⟩
  naturality S S' h := ConcreteCategory.hom_ext _ _ fun e => by
    change (⟨(X.map h ≫ g.app S').toFunctor.obj e.1, (X.map h ≫ g.app S').toFunctor.obj e.2.1,
      (X.map h ≫ g.app S').toFunctor.mapIso e.2.2⟩ : Σ (a b : Y.obj S'), a ≅ b) =
      ⟨(g.app S ≫ Y.map h).toFunctor.obj e.1, (g.app S ≫ Y.map h).toFunctor.obj e.2.1,
      (g.app S ≫ Y.map h).toFunctor.mapIso e.2.2⟩
    rw [g.naturality h]

/-- `Isom(a, b) = T ×_{X × X} X`, `a, b ∈ X(T)`: `S ↦ {(g : S → T, φ : g^*a ≅ g^*b)}`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
noncomputable def isom {T : C} (a b : X.obj (op T)) : Cᵒᵖ ⥤ Type v :=
  pullback X.isosEnds (prod.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b))

/-- The fibre of `X → X ×_S X` over `(a, b, ψ)`: `S' ↦ {(h : S' → T, φ : h^*a ≅ h^*b) | gφ = h^*ψ}`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Remark IV.1.6.
Catalogue: nt-def-artin-v-stack-over-a-base-s. -/
noncomputable def relIsom {X S : Cᵒᵖ ⥤ Cat.{v, v}} (g : X ⟶ S) {T : C} (a b : X.obj (op T))
    (ψ : (g.app _).toFunctor.obj a ≅ (g.app _).toFunctor.obj b) : Cᵒᵖ ⥤ Type v :=
  pullback (prod.lift X.isosEnds (isosMap g)) (prod.lift
    (prod.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b)) (yonedaEquiv.symm ⟨_, _, ψ⟩))

/-- The 2-fibre product `U ×_X T` of `f : U → X` and `t : T → X`: `S ↦ {(u, g, f(u) ≅ g^*t)}`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
noncomputable def fiber {U : Cᵒᵖ ⥤ Type v} (f : U ⟶ X ⋙ Cat.objects) {T : C} (t : X.obj (op T)) :
    Cᵒᵖ ⥤ Type v :=
  pullback X.isosEnds (prod.map f (yonedaEquiv.symm t))

/-- The base change `U ×_X T → T` of `f : U → X` along `t : T → X`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
noncomputable def fiberProj {U : Cᵒᵖ ⥤ Type v} (f : U ⟶ X ⋙ Cat.objects) {T : C}
    (t : X.obj (op T)) : X.fiber f t ⟶ yoneda.obj T :=
  pullback.snd _ _ ≫ prod.snd

/-- `X` and `Y` are equivalent presheaves of groupoids: they are linked by strict maps, in either
direction, each of which is an equivalence of categories over every space.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def IsEquivalentTo (X Y : Cᵒᵖ ⥤ Cat.{v, v}) : Prop :=
  Relation.EqvGen (fun X Y => ∃ w : X ⟶ Y, ∀ T, (w.app T).toFunctor.IsEquivalence) X Y

end CategoryTheory.Functor

namespace AlgebraicGeometry.Perfectoid.PerfdData

open ComplementaryLemmas.Diamond

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- Cohomological smoothness of maps of v-sheaves ([Sch17, Def. 23.8]; `D_ét` is not available) as a
datum, with laws: isomorphisms are smooth; stable under composition and base change [Sch17, §23].
The laws do not pin the notion down: the class of all maps is also a model.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.11.
Catalogue: nt-def-cohomologically-smooth-morphism-of-artin-v-stacks. -/
structure CohomologicalSmoothness (C : Type u) [Category.{v} C] where
  /-- `f` is cohomologically smooth. -/
  IsSmooth : ∀ {F G : Cᵒᵖ ⥤ Type v}, (F ⟶ G) → Prop
  isSmooth_of_isIso {F G : Cᵒᵖ ⥤ Type v} (f : F ⟶ G) [IsIso f] : IsSmooth f
  isSmooth_comp {F G H : Cᵒᵖ ⥤ Type v} (f : F ⟶ G) (g : G ⟶ H) :
    IsSmooth f → IsSmooth g → IsSmooth (f ≫ g)
  isSmooth_pullback_snd {F G H : Cᵒᵖ ⥤ Type v} (f : F ⟶ H) (g : G ⟶ H) :
    IsSmooth f → IsSmooth (pullback.snd f g)

/-- A v-stack: a presheaf of groupoids on `Perf` satisfying descent for the v-topology.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def IsVStack (X : Cᵒᵖ ⥤ Cat.{v, v}) : Prop :=
  (∀ S, IsGroupoid (X.obj S)) ∧ X.toPseudofunctor'.IsStack P.vTopology

/-- A small v-stack: some surjective `t : T → X`, `T` perfectoid, with `T ×_X T` a small v-sheaf.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def IsSmallVStack (X : Cᵒᵖ ⥤ Cat.{v, v}) : Prop :=
  P.IsVStack X ∧ ∃ (T : C) (t : X.obj (op T))
    (h : Presheaf.IsSheaf P.vTopology (X.fiber (yonedaEquiv.symm t) t)), P.IsSmallVSheaf ⟨_, h⟩ ∧
    ∀ (T' : C) (t' : X.obj (op T')),
      Presheaf.IsLocallySurjective P.vTopology (X.fiberProj (yonedaEquiv.symm t) t')

variable (sm : CohomologicalSmoothness C) {X : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `f : U → X` is representable in locally spatial diamonds, separated and cohomologically smooth:
for every map `T → X` from a perfectoid space, `U ×_X T` is a locally spatial diamond and
`U ×_X T → T` is separated and cohomologically smooth.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def IsSeparatedSmooth {U : Cᵒᵖ ⥤ Type v} (f : U ⟶ X ⋙ Cat.objects) : Prop :=
  ∀ (T : C) (t : X.obj (op T)), IsLocallySpatialDiamond P (X.fiber f t) ∧
    P.IsSeparated (X.fiberProj f t) ∧ sm.IsSmooth (X.fiberProj f t)

/-- A chart `f : U → X`: `U` a locally spatial diamond, `f` separated, cohomologically smooth and
surjective (every `U ×_X T → T` is v-locally surjective).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def IsChart {U : Cᵒᵖ ⥤ Type v} (f : U ⟶ X ⋙ Cat.objects) : Prop :=
  IsLocallySpatialDiamond P U ∧ P.IsSeparatedSmooth sm f ∧ ∀ (T : C) (t : X.obj (op T)),
    Presheaf.IsLocallySurjective P.vTopology (X.fiberProj f t)

variable (X) in
/-- `X` has a chart `U → X`. A map of stacks `U → X` commutes with restriction up to coherent
isomorphisms only. It is the same as a strict map to a presheaf of groupoids that is equivalent to
`X`, and is given in this form.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
def HasChart : Prop :=
  ∃ (X' : Cᵒᵖ ⥤ Cat.{v, v}) (U : Cᵒᵖ ⥤ Type v) (f : U ⟶ X' ⋙ Cat.objects),
    X.IsEquivalentTo X' ∧ P.IsChart sm f

/-- An Artin v-stack: a small v-stack whose diagonal is representable in locally spatial diamonds
(every `Isom(a, b)` is one) with a chart.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-artin-stack-v-stack-analogue. -/
structure IsArtinVStack (X : Cᵒᵖ ⥤ Cat.{v, v}) : Prop where
  isSmallVStack : P.IsSmallVStack X
  isLocallySpatial_isom (T : C) (a b : X.obj (op T)) : IsLocallySpatialDiamond P (X.isom a b)
  hasChart : P.HasChart sm X

/-- An Artin v-stack `X` over a small v-stack `S`: the fibres of the relative diagonal
`X → X ×_S X` over perfectoid spaces are locally spatial diamonds, and a chart exists.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Remark IV.1.6.
Catalogue: nt-def-artin-v-stack-over-a-base-s. -/
structure IsArtinVStackOver {S : Cᵒᵖ ⥤ Cat.{v, v}} (g : X ⟶ S) : Prop where
  isSmallVStack : P.IsSmallVStack X
  isSmallVStack_base : P.IsSmallVStack S
  isLocallySpatial_relIsom (T : C) (a b : X.obj (op T))
    (ψ : (g.app _).toFunctor.obj a ≅ (g.app _).toFunctor.obj b) :
    IsLocallySpatialDiamond P (Functor.relIsom g a b ψ)
  hasChart : P.HasChart sm X

/-- `f : Y → X` of Artin v-stacks is cohomologically smooth: for some chart `g : V → Y`, `f ∘ g`
is separated and cohomologically smooth (the choice of `g` does not matter, [Sch17, 23.13]). Here
`g` is a strict map: if `Y` has a chart only in the sense of `HasChart`, then `f` is to be replaced
by an equivalent strict map first.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.11.
Catalogue: nt-def-cohomologically-smooth-morphism-of-artin-v-stacks. -/
def IsCohomologicallySmooth {Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : Y ⟶ X) : Prop :=
  ∃ (V : Cᵒᵖ ⥤ Type v) (g : V ⟶ Y ⋙ Cat.objects),
    P.IsChart sm g ∧ P.IsSeparatedSmooth sm (g ≫ Functor.whiskerRight f Cat.objects)

end AlgebraicGeometry.Perfectoid.PerfdData

/-- `K` (for `K = Rf^!𝔽_ℓ`, `f` cohomologically smooth: `f` is pure of ℓ-dimension `d`) is
concentrated in homological degree `2d`, `d ∈ ½ℤ`: cohomological degree `-2d`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.17.
Catalogue: nt-def-purity-of-dimension-for-a-cohomologically-smooth-map. -/
def DerivedCategory.IsPureOfDimension {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (K : DerivedCategory A) (d : ℚ) : Prop :=
  ∃ n : ℤ, (n : ℚ) = 2 * d ∧ ∀ i : ℤ, i ≠ -n → IsZero ((DerivedCategory.homologyFunctor A i).obj K)

/-- `S_s ⊆ S = Spa(K, K⁺)`: the generizations `t ⤳ s` of `s`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
def Spa.generizations {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}
    (s : Spa P) : Set (Spa P) := {t | t ⤳ s}
