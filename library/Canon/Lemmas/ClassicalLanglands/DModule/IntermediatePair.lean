/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionDual
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionImage
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionMeet
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionUnique

/-!
# Pairs of extensions from a locally closed subscheme

Let `f : Z → X` be an immersion of a connected smooth scheme. A pair `A`, `B` of D-modules as
`j_! L`, `j_* L` for a simple connection `L` on `Z` has a natural map `A ⟶ B`, extending an
isomorphism on `Z`, with simple image, and this map is unique up to an automorphism of `B`.

## Main results

* `ClassicalLanglands.IsExtensionPair.exists_isExtensionMap`
* `ClassicalLanglands.IsExtensionPair.simple_image`
* `ClassicalLanglands.IsExtensionPair.exists_isExtensionMap_isSimpleDModule_image`
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The sections of a D-module over an open are a simple module over the operators. -/
def IsSimpleOver (B : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) : Prop :=
  IsSimpleModule (differentialOperatorsOn X U) (sectionsModule X B U)

/-- The properties of `A = j_! L` and `B = j_* L` used in the classification: both quasi-coherent,
`A` holonomic and the dual of it again such an extension, the sections of `B` depending only on
the trace of the open on the subscheme and forming simple modules near it, and the two isomorphic
away from the boundary. -/
structure IsExtensionPair (f : Z ⟶ X) [IsImmersion f.left]
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop where
  quasicoherent : isQuasicoherentDModule X B
  holonomic : IsHolonomicDModule A
  bijective_restriction : ∀ {V V' : X.left.Opens} (h : V' ≤ V),
    (V : Set X.left) ∩ Set.range f.left ⊆ V' → Function.Bijective (B.val.map (homOfLE h).op)
  nontrivial_sections : ∀ U : X.left.Opens, IsAffineOpen U → U ≤ awayFromBoundary f →
    ((U : Set X.left) ∩ Set.range f.left).Nonempty → Nontrivial (sectionsModule X B U)
  exists_simple : ∀ x ∈ awayFromBoundary f, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
    U ≤ awayFromBoundary f ∧ (Nontrivial (sectionsModule X B U) → IsSimpleOver B U)
  exists_dual : ∃ B' : SheafOfModules.{u} (differentialOperatorSheaf X),
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj A))) ≅ B') ∧
        ∀ V : X.left.Opens, Function.Injective
          (B'.val.map (homOfLE (inf_le_left : V ⊓ awayFromBoundary f ≤ V)).op)
  iso_away : Nonempty (A.over (awayFromBoundary f) ≅ B.over (awayFromBoundary f))

variable {f : Z ⟶ X} [IsImmersion f.left]
  {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The subscheme lies away from its boundary. -/
theorem range_subset_awayFromBoundary : Set.range f.left ⊆ awayFromBoundary f :=
  subset_coborder

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- An open avoiding the boundary lies away from it. -/
theorem le_awayFromBoundary {U : X.left.Opens}
    (h : Disjoint (U : Set X.left) (closure (Set.range f.left) \ Set.range f.left)) :
    U ≤ awayFromBoundary f :=
  fun _ hx => Set.disjoint_left.1 h hx

theorem IsExtensionPair.bijective_restriction_away (h : IsExtensionPair f A B) (V : X.left.Opens) :
    Function.Bijective (B.val.map (homOfLE (inf_le_left : V ⊓ awayFromBoundary f ≤ V)).op) :=
  h.bijective_restriction inf_le_left fun _ hx => ⟨hx.1, range_subset_awayFromBoundary hx.2⟩

/-- If the sections of `N` extend uniquely from the trace on `W`, an isomorphism over `W` extends
to a map that is bijective on the sections over every open inside `W`. -/
private theorem exists_bijective_app {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {M N : SheafOfModules.{u} R}
    {W : Opens T} (h : Nonempty (M.over W ≅ N.over W))
    (hN : ∀ V : Opens T, Function.Bijective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    ∃ φ : M ⟶ N, ∀ U ≤ W, Function.Bijective (φ.val.app (op U)) := by
  obtain ⟨i⟩ := h
  obtain ⟨φ, hφ⟩ := SheafOfModules.exists_over_map_eq hN i.hom
  refine ⟨φ, fun U hU => ?_⟩
  have : IsIso (φ.over W) := hφ ▸ i.isIso_hom
  exact ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation (R.over W) (op (Over.mk (homOfLE hU)))).map (φ.over W))

/-- The pair has an extension map. -/
theorem IsExtensionPair.exists_isExtensionMap (h : IsExtensionPair f A B) :
    ∃ φ : A ⟶ B, IsExtensionMap f φ := by
  obtain ⟨φ, hφ⟩ := exists_bijective_app h.iso_away h.bijective_restriction_away
  exact ⟨φ, fun U hU => hφ U (le_awayFromBoundary hU)⟩

variable [Smooth Z.hom] [ConnectedSpace Z.left]
  (hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
    ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))))
  (hfaith : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N),
    IsHolonomicDModule M → IsHolonomicDModule N →
      (duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op = 0 → g = 0)

include hdeg hfaith in
/-- The image of an extension map of the pair is simple. -/
theorem IsExtensionPair.simple_image (h : IsExtensionPair f A B) {φ : A ⟶ B}
    (hφ : IsExtensionMap f φ) :
    Simple (image (ObjectProperty.homMk φ :
      (⟨A, h.holonomic.1.1⟩ : DModule X) ⟶ ⟨B, h.quasicoherent⟩)) := by
  have := irreducibleSpace_of_smooth (X := Z)
  choose U hU hxU hUW hsimple using fun x : awayFromBoundary f => h.exists_simple x x.2
  obtain ⟨B', ⟨e⟩, hB'⟩ := h.exists_dual
  have hzero : ∀ V : X.left.Opens, IsAffineOpen V → V ≤ awayFromBoundary f →
      Disjoint (V : Set X.left) (Set.range f.left) → Subsingleton (sectionsModule X B V) := by
    intro V _ _ hV
    have hbot : Subsingleton (sectionsModule X B ⊥) := ⟨fun s t =>
      TopCat.Sheaf.eq_of_locally_eq' ⟨_, B.isSheaf⟩ (fun i : PEmpty.{1} => i.elim) ⊥
        (fun i => i.elim) bot_le s t fun i => i.elim⟩
    exact @Function.Injective.subsingleton _ _ _ (h.bijective_restriction (bot_le : ⊥ ≤ V)
      fun x hx => (Set.disjoint_left.1 hV hx.1 hx.2).elim).1 hbot
  have hne : ¬ IsZero (B.over (awayFromBoundary f)) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
    have hz : f.left z ∈ awayFromBoundary f := range_subset_awayFromBoundary ⟨z, rfl⟩
    exact not_isZero_over_of_nontrivial (hUW ⟨_, hz⟩)
      (h.nontrivial_sections _ (hU ⟨_, hz⟩) (hUW ⟨_, hz⟩) ⟨f.left z, hxU ⟨_, hz⟩, ⟨z, rfl⟩⟩)
  have hirr : IsPreirreducible (Set.range f.left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Z.left).isPreirreducible.image _
      f.left.continuous.continuousOn
  exact IsExtensionMap.simple_image (A := ⟨A, h.holonomic.1.1⟩) (B := ⟨B, h.quasicoherent⟩)
    (φ := ObjectProperty.homMk φ) hφ disjoint_awayFromBoundary
    (fun V => (h.bijective_restriction_away V).1) hne U hU hUW
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩) hsimple
    (fun i j hi hj => exists_nontrivial_le_inf_of_isPreirreducible hirr hzero
      h.nontrivial_sections (hU i) (hU j) (hUW i) (hUW j) hi hj)
    (eq_zero_of_isZero_over_of_duality hdeg hfaith h.holonomic e hB')

include hdeg hfaith in
/-- **The forward half of the classification.** The natural map of the pair has simple image and
is unique up to an automorphism of the target. -/
theorem IsExtensionPair.exists_isExtensionMap_isSimpleDModule_image (h : IsExtensionPair f A B) :
    ∃ φ : A ⟶ B, IsExtensionMap f φ ∧ IsSimpleDModule (image φ) ∧
      ∀ ψ : A ⟶ B, IsExtensionMap f ψ → ∃ e : B ≅ B, φ ≫ e.hom = ψ := by
  obtain ⟨φ, hφ⟩ := h.exists_isExtensionMap
  have := h.simple_image hdeg hfaith hφ
  exact ⟨φ, hφ, isSimpleDModule_image_of_simple (ObjectProperty.homMk φ :
    (⟨A, h.holonomic.1.1⟩ : DModule X) ⟶ ⟨B, h.quasicoherent⟩), fun ψ hψ =>
      (hφ.existsUnique_iso_comp_eq hψ disjoint_awayFromBoundary
        h.bijective_restriction_away).exists⟩

end ClassicalLanglands
