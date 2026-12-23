/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.RationalPoints.Homogeneous
import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Mathlib.Topology.LocallyClosed

/-!
# Homogeneous locally closed subsets

Let a locally closed subset of a scheme locally of finite type over an algebraically closed field
be such that automorphisms of the scheme that preserve its closed points move any of them to any
other.  With its reduced structure it is then a smooth scheme immersed in the ambient one, as an
orbit of a group is.

## Main results

* `IsLocallyClosed.subset_of_inter_closedPoints_subset`: locally closed subsets of a Jacobson
  space are compared on closed points.
* `AlgebraicGeometry.exists_smooth_immersion_of_transitive`.
-/

universe u

noncomputable section

open CategoryTheory Topology TopologicalSpace

/-- In a Jacobson space a locally closed set contains another when it contains its closed
points. -/
theorem IsLocallyClosed.subset_of_inter_closedPoints_subset {α : Type*} [TopologicalSpace α]
    [JacobsonSpace α] {A B : Set α} (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (h : A ∩ closedPoints α ⊆ B) : A ⊆ B := by
  have hAB : A ⊆ closure B := subset_closure.trans <|
    (JacobsonSpace.closure_inter_closedPoints_eq_closure hA).ge.trans (closure_mono h)
  intro x hx
  by_contra hxB
  obtain ⟨z, ⟨hzA, hzc⟩, hz⟩ := nonempty_inter_closedPoints (Z := A ∩ (coborder B)ᶜ)
    ⟨x, hx, fun hc => hxB (closure_inter_coborder.le ⟨hAB hx, hc⟩)⟩
    (hA.inter hB.isOpen_coborder.isClosed_compl.isLocallyClosed)
  exact hzc (subset_coborder (h ⟨hzA, hz⟩))

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType X.hom]

/-- **A homogeneous locally closed subset is smooth**: it is the range of an immersion of a
smooth scheme. -/
theorem exists_smooth_immersion_of_transitive {Y : Set X.left} (hY : IsLocallyClosed Y)
    (h : ∀ x ∈ Y ∩ closedPoints X.left, ∀ y ∈ Y ∩ closedPoints X.left, ∃ σ : X ≅ X,
      (∀ z ∈ closedPoints X.left, σ.hom.left z ∈ Y ↔ z ∈ Y) ∧ σ.hom.left x = y) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ X),
      Smooth Z.hom ∧ IsImmersion f.left ∧ Set.range f.left = Y := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let W : X.left.Opens := ⟨coborder Y, hY.isOpen_coborder⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨closure Y, isClosed_closure⟩ : Closeds X.left)
  let O : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ W
  let Z : Over (Spec (CommRingCat.of k)) := Over.mk ((O.ι ≫ I.subschemeι) ≫ X.hom)
  let f : Z ⟶ X := Over.homMk (O.ι ≫ I.subschemeι) rfl
  have : IsImmersion f.left := inferInstanceAs (IsImmersion (O.ι ≫ I.subschemeι))
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
  have : IsReduced Z.left := inferInstanceAs (IsReduced (O : Scheme.{u}))
  have hrange : Set.range f.left = Y := by
    change Set.range (O.ι ≫ I.subschemeι) = Y
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    change I.subschemeι '' (I.subschemeι ⁻¹' coborder Y) = Y
    rw [Set.image_preimage_eq_inter_range, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Set.inter_comm]
    exact closure_inter_coborder
  refine ⟨Z, f, ?_, inferInstance, hrange⟩
  have : LocallyOfFiniteType Z.hom :=
    inferInstanceAs (LocallyOfFiniteType ((O.ι ≫ I.subschemeι) ≫ X.hom))
  refine smooth_of_forall_exists_iso Z.hom fun a b ha hb => ?_
  have hmem : ∀ z : Z.left, IsClosed ({z} : Set Z.left) →
      f.left z ∈ Y ∩ closedPoints X.left := fun z hz => by
    refine ⟨hrange.le ⟨z, rfl⟩, isClosed_singleton_of_isLocallyClosed_singleton ?_⟩
    rw [← Set.image_singleton (f := f.left)]
    exact hz.isLocallyClosed.image f.left.isEmbedding.isInducing f.left.isLocallyClosed_range
  obtain ⟨σ, hσ, hab⟩ := h _ (hmem a ha) _ (hmem b hb)
  have hσY : ∀ z, σ.hom.left z ∈ Y ↔ z ∈ Y := fun z => by
    have hpre : IsLocallyClosed (σ.hom.left ⁻¹' Y) := hY.preimage σ.hom.left.continuous
    exact ⟨fun hz => hpre.subset_of_inter_closedPoints_subset hY
      (fun w hw => (hσ w hw.2).1 hw.1) hz,
      fun hz => hY.subset_of_inter_closedPoints_subset hpre
      (fun w hw => (hσ w hw.2).2 hw.1) hz⟩
  have hcancel : ∀ z, σ.hom.left (σ.inv.left z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, σ.inv_hom_id, Over.id_left]
    rfl
  obtain ⟨p, hp⟩ := exists_lift_over_of_range_subset f (f ≫ σ.hom) (by
    rintro _ ⟨z, rfl⟩
    rw [hrange]
    exact (hσY _).2 (hrange.le ⟨z, rfl⟩))
  obtain ⟨q, hq⟩ := exists_lift_over_of_range_subset f (f ≫ σ.inv) (by
    rintro _ ⟨z, rfl⟩
    rw [hrange, ← hσY, Over.comp_left, Scheme.Hom.comp_apply, hcancel]
    exact hrange.le ⟨z, rfl⟩)
  have : Mono f := (Over.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (O.ι ≫ I.subschemeι)) : Mono ((Over.forget _).map f))
  let e : Z ≅ Z := ⟨p, q,
    by rw [← cancel_mono f, Category.assoc, hq, ← Category.assoc, hp, Category.assoc,
      σ.hom_inv_id, Category.comp_id, Category.id_comp],
    by rw [← cancel_mono f, Category.assoc, hp, ← Category.assoc, hq, Category.assoc,
      σ.inv_hom_id, Category.comp_id, Category.id_comp]⟩
  refine ⟨(Over.forget _).mapIso e, Over.w p, f.left.isEmbedding.injective ?_⟩
  change f.left (p.left a) = f.left b
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hp, Over.comp_left, Scheme.Hom.comp_apply, hab]

end AlgebraicGeometry

end
