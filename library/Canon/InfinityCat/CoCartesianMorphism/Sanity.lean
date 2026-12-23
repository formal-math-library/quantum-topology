import Canon.InfinityCat.CoCartesianMorphism
import Canon.Lemmas.FoundationalLemmas.CoCartesianExamples.ArrowTarget
import Canon.Lemmas.FoundationalLemmas.CoCartesianMorphism.TriangleCone
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EdgeColourings
import Canon.Lemmas.InfinityCat.InnerHornInclusion
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Tests for `p`-coCartesian morphisms

* For an inner fibration the `p`-coCartesian morphisms are the edges with the horn-filling
  property; a map having a coCartesian morphism is an inner fibration; the inclusion of the
  horn `Λ[2, 1]` into `Δ[2]` has no coCartesian morphism, although one of its edges has the
  horn-filling property.
* Every morphism is coCartesian for an isomorphism of simplicial sets.
* In a Kan complex every morphism is coCartesian over the point.
* In the Kan complex of the colourings of edges, a horn `Λ[2, 0]` that starts with a coCartesian
  morphism has two different fillers.
* The universal property in dimension `2`, which is the surjectivity on vertices of the map of
  slices of the source.
* For the nerve of a functor between categories the coCartesian morphisms are those of
  ordinary category theory; over the category with one object and one morphism they are the
  isomorphisms; in the nerve of the natural numbers over a point the morphism `a ≤ b` is
  coCartesian exactly when `a = b`, so `0 ≤ 1` is not.
* For the map of nerves of a monotone map of preorders, a morphism `a ≤ b` is coCartesian
  exactly when `b` is least among the elements above `a` whose image is above that of `b`; so
  over the map `n ↦ n - 1` of the natural numbers to themselves `0 ≤ 2` is coCartesian, though
  not cartesian.
* For the target functor of a category of arrows a morphism is coCartesian exactly when its side
  at the sources is invertible.
* CoCartesian morphisms compose along composable maps and are stable under base change.
* Over an ∞-category, in a triangle with coCartesian first edge the second edge is coCartesian
  exactly when the long one is, and the coCartesian morphisms over invertible ones are the
  invertible morphisms.
* The definition through slices: `f` is `p`-coCartesian exactly when `p` is an inner fibration and
  the map of slices under `f` and under its source is a trivial Kan fibration.
* The horns of all dimensions matter: in a cone over an Eilenberg–MacLane space an edge has the
  fillers of `Λ[2, 0]` and `Λ[3, 0]` and is not coCartesian.
-/

namespace InfinityCat.CoCartesianMorphismSanity

open CategoryTheory SSet Simplicial Opposite

universe v u

variable {C D : SSet.{u}}

/-! ### The two clauses of the definition -/

/-- For an inner fibration `p`, a morphism is `p`-coCartesian exactly when it is a
`p`-coCartesian edge, that is, has the horn-filling property. -/
theorem isCoCartesianMorphism_iff_isCoCartesianEdge (p : C ⟶ D) [InnerFibration p]
    (f : C _⦋1⦌) : IsCoCartesianMorphism p f ↔ IsCoCartesianEdge p f :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- A map of simplicial sets that has a coCartesian morphism is an inner fibration. -/
theorem innerFibration_of_isCoCartesianMorphism {p : C ⟶ D} {f : C _⦋1⦌}
    (h : IsCoCartesianMorphism p f) : InnerFibration p :=
  h.1

/-- The inclusion of the inner horn `Λ[2, 1]` into `Δ[2]` is not an inner fibration, so none
of the morphisms of the horn is coCartesian for it; this includes the degenerate edge at the
vertex `2`, which has the horn-filling property
(`InfinityCat.isCoCartesianEdge_horn_two_one_ι_const`). -/
theorem not_isCoCartesianMorphism_horn_two_one_ι (f : (Λ[2, 1] : SSet.{u}) _⦋1⦌) :
    ¬ IsCoCartesianMorphism (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι f :=
  fun h ↦ not_innerFibration_horn_two_one_ι h.1

/-- The form by slices: a morphism `f : c₁ ⟶ c₂` is `p`-coCartesian exactly when `p` is an inner
fibration and the map `C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}`, whose first component restricts
along the source of `f` and whose second composes with `p`, is a trivial Kan fibration. -/
theorem isCoCartesianMorphism_iff_trivialFibrations_sliceMap (p : C ⟶ D) (f : C _⦋1⦌) :
    IsCoCartesianMorphism p f ↔ InnerFibration p ∧
      SSet.trivialFibrations (FoundationalLemmas.CoCartesianSlice.sliceMap p f) :=
  FoundationalLemmas.CoCartesianSlice.isCoCartesianMorphism_iff p f

/-! ### All dimensions -/

open FoundationalLemmas.TriangleCone in
/-- In the cone over a space `K(ℤ/2, 2)`, which lies over `Δ[1]` by an inner fibration, the edge
from the cone point has the fillers of the horns `Λ[2, 0]` and `Λ[3, 0]` but is not coCartesian:
the space of morphisms out of its target is not the space of morphisms out of its source. -/
theorem not_isCoCartesianMorphism_spine : ¬ IsCoCartesianMorphism proj spine :=
  fun h ↦ not_isCoCartesianEdge_spine h.2

/-! ### Isomorphisms -/

/-- Every morphism is coCartesian for an isomorphism of simplicial sets. -/
theorem isCoCartesianMorphism_of_isIso (p : C ⟶ D) [IsIso p] (f : C _⦋1⦌) :
    IsCoCartesianMorphism p f := by
  refine ⟨⟨fun _ _ _ _ ↦ inferInstance⟩, fun n σ₀ τ h _ ↦ ⟨τ ≫ inv p, ?_, by simp⟩⟩
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-! ### Kan complexes -/

/-- In a Kan complex every morphism is coCartesian over the point: every horn `Λ[n + 2, 0]` has a
filler, and the map to the point is an inner fibration.  The fillers need not be unique, as a
Kan complex need not be the nerve of a category: the map of slices of the source is a trivial
Kan fibration there, and not an isomorphism in general. -/
theorem isCoCartesianMorphism_terminal_from_of_kanComplex (X : SSet.{u}) [KanComplex X]
    (f : X _⦋1⦌) : IsCoCartesianMorphism (Limits.terminal.from X) f := by
  refine ⟨inferInstance, fun n σ₀ τ _ _ ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling σ₀
  exact ⟨σ, hσ.symm, Limits.terminal.hom_ext _ _⟩

/-- A coCartesian morphism with a horn that has two fillers.  In the simplicial set whose
simplices are the colourings of the edges of the standard simplices by two colours, which is a
Kan complex, every morphism is coCartesian over the point, and a horn `Λ[2, 0]` that starts
with it has two different fillers.  So the fillers asked for in the definition are not unique:
the map of slices of the source is a trivial Kan fibration and not an isomorphism. -/
theorem exists_isCoCartesianMorphism_two_fillers :
    ∃ (X : SSet.{0}) (f : X _⦋1⦌) (σ₀ : (Λ[2, 0] : SSet.{0}) ⟶ X) (σ σ' : Δ[2] ⟶ X),
      IsCoCartesianMorphism (Limits.terminal.from X) f ∧ σ₀.app _ (hornInitialEdge 0) = f ∧
        Λ[2, 0].ι ≫ σ = σ₀ ∧ Λ[2, 0].ι ≫ σ' = σ₀ ∧ σ ≠ σ' := by
  obtain ⟨σ, σ', h, h', hne⟩ := exists_horn_two_zero_fillers_ne (ofColouring fun _ ↦ false)
  exact ⟨edgeColourings, _, _, σ, σ', isCoCartesianMorphism_terminal_from_of_kanComplex _ _, rfl,
    h, h', hne⟩

/-! ### The universal property in dimension two -/

/-- A `p`-coCartesian morphism `f : c₁ ⟶ c₂` has the universal property in dimension `2`: a
morphism `h` out of `c₁` factors through `f` over any `2`-simplex of the base whose faces
opposite to the vertices `2` and `1` are the images of `f` and of `h`.  In terms of slices,
the map `C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` is surjective on vertices. -/
theorem exists_two_simplex_of_isCoCartesianMorphism {p : C ⟶ D} {f : C _⦋1⦌}
    (hf : IsCoCartesianMorphism p f) (h : C _⦋1⦌) (hs : C.δ 1 h = C.δ 1 f) (τ : D _⦋2⦌)
    (h₂ : D.δ 2 τ = p.app _ f) (h₁ : D.δ 1 τ = p.app _ h) :
    ∃ σ : C _⦋2⦌, C.δ 2 σ = f ∧ C.δ 1 σ = h ∧ p.app _ σ = τ :=
  hf.2.exists_two_simplex h hs τ h₂ h₁

/-! ### Nerves of categories -/

/-- For the nerve of a functor `P : E ⥤ B` between categories, the edge of a morphism `f` is
a coCartesian morphism exactly when `f` is coCartesian in the sense of ordinary category
theory: every morphism `g` out of the source of `f` whose image factors as `P f ≫ w` factors
uniquely as `f ≫ h` with `P h = w`. -/
theorem isCoCartesianMorphism_nerveMap_iff {E B : Type u} [Category.{v} E] [Category.{v} B]
    (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsCoCartesianMorphism (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
        ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g := by
  rw [← isCoCartesianEdge_nerveMap_mk₁_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨innerFibration_nerveMap P, h⟩⟩

/-- For the map from the nerve of a category to the nerve of the category with one object and
one morphism, the coCartesian morphisms are the edges of the isomorphisms. -/
theorem isCoCartesianMorphism_nerveMap_star_iff {E : Type u} [SmallCategory E] {x y : E}
    (f : x ⟶ y) :
    IsCoCartesianMorphism (nerveMap (Functor.star E)) (ComposableArrows.mk₁ f) ↔ IsIso f := by
  rw [isCoCartesianMorphism_nerveMap_iff]
  constructor
  · intro h
    obtain ⟨g, ⟨-, hg⟩, -⟩ := h (𝟙 x) (𝟙 _) (Subsingleton.elim _ _)
    obtain ⟨k, -, hk⟩ := h f (𝟙 _) (Subsingleton.elim _ _)
    have h1 : g ≫ f = k :=
      hk _ ⟨Subsingleton.elim _ _, by rw [← Category.assoc, hg, Category.id_comp]⟩
    have h2 : 𝟙 y = k := hk _ ⟨Subsingleton.elim _ _, Category.comp_id _⟩
    exact ⟨g, hg, h1.trans h2.symm⟩
  · intro hf z g w _
    refine ⟨inv f ≫ g, ⟨Subsingleton.elim _ _, by simp⟩, fun h' hh' ↦ ?_⟩
    rw [← hh'.2, IsIso.inv_hom_id_assoc]

/-- For the nerve of the target functor `Arrow B ⥤ B` a morphism of arrows is coCartesian exactly
when its side at the sources is an isomorphism: so pushing an arrow forward by composition is
coCartesian, whether or not it is invertible. -/
theorem isCoCartesianMorphism_arrowTarget_iff {B : Type u} [SmallCategory B] {a b : Arrow B}
    (f : a ⟶ b) :
    IsCoCartesianMorphism (nerveMap (Arrow.rightFunc : Arrow B ⥤ B)) (ComposableArrows.mk₁ f) ↔
      IsIso f.left :=
  (and_iff_right (innerFibration_nerveMap _)).trans
    (FoundationalLemmas.CoCartesianExamples.isCoCartesianEdge_rightFunc_iff f)

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- For the map of nerves induced by a monotone map `φ : Q → P` of preorders, the morphism
`a ≤ b` is coCartesian exactly when `b` is least among the elements above `a` whose image is
above `φ b`. -/
theorem isCoCartesianMorphism_nerveMap_monotone_iff (φ : Q → P) (hφ : Monotone φ) {a b : Q}
    (hab : a ≤ b) :
    IsCoCartesianMorphism (nerveMap hφ.functor) (ComposableArrows.mk₁ (homOfLE hab)) ↔
      ∀ z, a ≤ z → φ b ≤ φ z → b ≤ z := by
  rw [isCoCartesianMorphism_nerveMap_iff]
  constructor
  · intro H z haz hbz
    obtain ⟨h, -, -⟩ := H (homOfLE haz)
      (homOfLE (show hφ.functor.obj b ≤ hφ.functor.obj z from hbz)) (Subsingleton.elim _ _)
    exact leOfHom h
  · intro H z g w _
    exact ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩

end Preorder

/-- In the nerve of the natural numbers over a point, the morphism `a ≤ b` is coCartesian
exactly when `a = b`. -/
theorem isCoCartesianMorphism_nerveMap_nat_punit_iff
    (hφ : Monotone fun _ : ℕ ↦ (PUnit.unit : PUnit.{1})) {a b : ℕ} (hab : a ≤ b) :
    IsCoCartesianMorphism (nerveMap hφ.functor) (ComposableArrows.mk₁ (homOfLE hab)) ↔
      a = b := by
  rw [isCoCartesianMorphism_nerveMap_monotone_iff _ hφ hab]
  exact ⟨fun H ↦ le_antisymm hab (H a (le_refl a) (le_refl _)), fun h z haz _ ↦ h ▸ haz⟩

/-- The morphism `0 ≤ 1` of the nerve of the natural numbers is not coCartesian over a
point. -/
theorem not_isCoCartesianMorphism_nerveMap_nat_zero_le_one
    (hφ : Monotone fun _ : ℕ ↦ (PUnit.unit : PUnit.{1})) :
    ¬ IsCoCartesianMorphism (nerveMap hφ.functor)
      (ComposableArrows.mk₁ (homOfLE (Nat.zero_le 1))) := by
  rw [isCoCartesianMorphism_nerveMap_nat_punit_iff hφ (Nat.zero_le 1)]
  exact Nat.zero_ne_one

/-- Over the map `n ↦ n - 1` of the natural numbers to themselves the morphism `0 ≤ 2` is
coCartesian: `2` is the least number whose image is at least `1`.  It is not cartesian, as `1`
has the image `0` and is not below `0`. -/
theorem isCoCartesianMorphism_nerveMap_pred (hφ : Monotone fun n : ℕ ↦ n - 1) :
    IsCoCartesianMorphism (nerveMap hφ.functor)
      (ComposableArrows.mk₁ (homOfLE (Nat.zero_le 2))) :=
  (isCoCartesianMorphism_nerveMap_monotone_iff _ hφ _).2 fun z _ hz ↦ by
    change 2 - 1 ≤ z - 1 at hz
    omega

/-! ### Composition and base change -/

/-- For maps `p : C ⟶ D` and `q : D ⟶ E`, a `p`-coCartesian morphism whose image is
`q`-coCartesian is coCartesian for the composite. -/
theorem isCoCartesianMorphism_comp {E : SSet.{u}} {p : C ⟶ D} {q : D ⟶ E} {f : C _⦋1⦌}
    (hf : IsCoCartesianMorphism p f) (hpf : IsCoCartesianMorphism q (p.app _ f)) :
    IsCoCartesianMorphism (p ≫ q) f := by
  refine ⟨⟨innerFibrations.comp_mem _ _ hf.1.mem hpf.1.mem⟩, fun n σ₀ τ hσ₀ he₀ ↦ ?_⟩
  obtain ⟨τ', h₁, h₂⟩ := hpf.2 n (σ₀ ≫ p) τ (by rw [Category.assoc, hσ₀])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  obtain ⟨σ, h₃, h₄⟩ := hf.2 n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, by rw [← Category.assoc, h₄, h₂]⟩

/-- Base change: in a pullback square with vertical maps `q` and `p`, a morphism of the source
of `q` whose image is `p`-coCartesian is `q`-coCartesian. -/
theorem isCoCartesianMorphism_of_isPullback {C' D' : SSet.{u}} {g' : C' ⟶ C} {q : C' ⟶ D'}
    {p : C ⟶ D} {g : D' ⟶ D} (sq : IsPullback g' q p g) (f : C' _⦋1⦌)
    (hf : IsCoCartesianMorphism p (g'.app _ f)) : IsCoCartesianMorphism q f := by
  refine ⟨⟨MorphismProperty.of_isPullback sq hf.1.mem⟩, fun n σ₀ τ hσ₀ he₀ ↦ ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := hf.2 n (σ₀ ≫ g') (τ ≫ g)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hσ₀, Category.assoc])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  refine ⟨sq.lift σ τ h₂, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, hσ₀]

/-! ### Triangles and invertible morphisms -/

/-- In a triangle of `C` whose edge from `0` to `1` is `p`-coCartesian, over an ∞-category `D`, the
edge from `1` to `2` is `p`-coCartesian exactly when the edge from `0` to `2` is. In particular a
composite of coCartesian morphisms is coCartesian. -/
theorem isCoCartesianMorphism_triangle_iff [Quasicategory D] {p : C ⟶ D} (t : C _⦋2⦌)
    (h : IsCoCartesianMorphism p (C.δ 2 t)) :
    IsCoCartesianMorphism p (C.δ 0 t) ↔ IsCoCartesianMorphism p (C.δ 1 t) :=
  ⟨fun h' ↦ ⟨h.1, IsCoCartesianEdge.long_of_triangle h.1 t h.2 h'.2⟩,
    fun h' ↦ ⟨h.1, IsCoCartesianEdge.second_of_triangle h.1 t h.2 h'.2⟩⟩

/-- For an inner fibration over an ∞-category, a morphism over an invertible morphism is
coCartesian exactly when it is invertible. -/
theorem isCoCartesianMorphism_iff_isInvertibleEdge [Quasicategory D] {p : C ⟶ D}
    [InnerFibration p] {x y : C _⦋0⦌} (e : Edge x y) (hb : D.IsInvertibleEdge (p.app _ e.edge)) :
    IsCoCartesianMorphism p e.edge ↔ C.IsInvertibleEdge e.edge :=
  ⟨fun h ↦ h.2.isInvertibleEdge_of_base h.1 e hb,
    fun h ↦ ⟨inferInstance, isCoCartesianEdge_of_isInvertibleEdge inferInstance e h⟩⟩

end InfinityCat.CoCartesianMorphismSanity
