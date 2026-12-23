import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SemiInert
import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.StructuredArrowDescent

/-!
# Semi-inert maps as a full subcategory of arrows

The simplicial set of arrows of a nerve is isomorphic to the nerve of the category of arrows, and
its full simplicial subsets are the nerves of the full subcategories.  So the nerve of the category
of semi-inert maps of pointed finite sets is the full simplicial subset of the arrows of
`N(Fin_*)` on those that are semi-inert in the sense of Lurie, *Higher algebra*, Definition
3.3.1.1, for the commutative operad.

## Main definitions and results

* `Checks.SemiInertArrows.arrowIso D`: the isomorphism for a category `D`.
* `Checks.SemiInertArrows.range_nerveMap_arrowIso`: its restriction to full subcategories.
* `Checks.SemiInertArrows.exists_mono_semiInertArrows`: the semi-inert maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open MonoidalClosed (uncurry_curry uncurry_eq uncurry_id_eq_ev uncurry_injective
  uncurry_natural_left)

namespace Checks.SemiInertArrows

variable {D : Type u} [Category.{0} D]

/-- An arrow is determined by its edge of the nerve. -/
theorem eq_of_mk₁_eq {a b : Arrow D}
    (h : ComposableArrows.mk₁ a.hom = ComposableArrows.mk₁ b.hom) : a = b := by
  obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  obtain ⟨a₀, a₁, f⟩ := a
  obtain ⟨b₀, b₁, g⟩ := b
  obtain rfl : a₀ = b₀ := h₁
  obtain rfl : a₁ = b₁ := h₂
  exact congrArg Arrow.mk (by simpa using h₃ : f = g)

/-- A family of arrows is determined by its cylinder. -/
theorem nerveArrowCylinder_injective {Z : SSet.{u}} :
    Function.Injective (nerveArrowCylinder : (Z ⟶ nerve (Arrow D)) → (Z ⊗ Δ[1] ⟶ nerve D)) := by
  intro M M' h
  have hv (z : Z _⦋0⦌) : M.app _ z = M'.app _ z := nerveEquiv.injective (eq_of_mk₁_eq (by
    rw [← arrowCylinder_component, ← arrowCylinder_component, h]))
  refine hom_ext_of_app_one fun z => ?_
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (M.app _ z)
  obtain ⟨a', b', f', hf'⟩ := ComposableArrows.mk₁_surjective (M'.app _ z)
  have hδ (i : Fin 2) : (nerve (Arrow D)).δ i (ComposableArrows.mk₁ f) =
      (nerve (Arrow D)).δ i (ComposableArrows.mk₁ f') := by
    rw [← hf, ← hf']
    exact (δ_naturality_apply M i z).symm.trans ((hv _).trans (δ_naturality_apply M' i z))
  obtain rfl : a = a' := congrArg nerveEquiv (hδ 1)
  obtain rfl : b = b' := congrArg nerveEquiv (hδ 0)
  have hl : (nerveMap Arrow.leftFunc).app _ (M.app _ z) =
      (nerveMap Arrow.leftFunc).app _ (M'.app _ z) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← ι₀_nerveArrowCylinder,
      ← ι₀_nerveArrowCylinder, h]
  have hr : (nerveMap Arrow.rightFunc).app _ (M.app _ z) =
      (nerveMap Arrow.rightFunc).app _ (M'.app _ z) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← ι₁_nerveArrowCylinder,
      ← ι₁_nerveArrowCylinder, h]
  rw [hf, hf', nerveMap_app_mk₁, nerveMap_app_mk₁] at hl hr
  rw [hf, hf']
  refine congrArg ComposableArrows.mk₁ (Arrow.hom_ext _ _ ?_ ?_)
  · obtain ⟨_, _, e⟩ := (mk₁_eq_mk₁_iff _ _).1 hl
    exact (by simpa using e : Arrow.leftFunc.map f = Arrow.leftFunc.map f')
  · obtain ⟨_, _, e⟩ := (mk₁_eq_mk₁_iff _ _).1 hr
    exact (by simpa using e : Arrow.rightFunc.map f = Arrow.rightFunc.map f')

variable (D) in
/-- The simplicial set of arrows of the nerve of `D` is the nerve of the category of arrows. -/
noncomputable def arrowIso : nerve (Arrow D) ≅ (ihom (Δ[1] : SSet.{u})).obj (nerve D) where
  hom := transformationArrow Arrow.leftToRight
  inv := arrowFamily (lift (snd _ _) (fst _ _) ≫ (ihom.ev _).app _)
  hom_inv_id := nerveArrowCylinder_injective (by
    refine Eq.trans ?_ (congrArg (· ≫ nerveHomotopy Arrow.leftToRight)
      (id_whiskerRight (nerve (Arrow D)) (Δ[1] : SSet.{u}))).symm
    refine (congrArg (· ≫ nerveHomotopy Arrow.leftToRight) (comp_whiskerRight _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowFamily_homotopy _)).trans ?_)
    have h : transformationArrow (Arrow.leftToRight (C := D)) ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ transformationArrow Arrow.leftToRight := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h, ← uncurry_eq, transformationArrow, uncurry_curry, comp_lift_assoc, lift_snd,
      lift_fst, lift_fst_snd])
  inv_hom_id := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, transformationArrow, uncurry_curry, uncurry_id_eq_ev]
    let G := lift (snd ((ihom (Δ[1] : SSet.{u})).obj (nerve D)) Δ[1]) (fst _ _) ≫
      (ihom.ev _).app _
    have h : Δ[1] ◁ arrowFamily G ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ arrowFamily G ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h]
    refine (congrArg (_ ≫ ·) (arrowFamily_homotopy G)).trans ?_
    rw [comp_lift_assoc, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]

/-- The arrows of the nerve with a property `P` are the nerve of the category of these arrows. -/
theorem range_nerveMap_arrowIso (P : ObjectProperty (Arrow D)) :
    Subcomplex.range (nerveMap P.ι ≫ (arrowIso D).hom) =
      InfinityCat.fullSubcomplex ((ihom (Δ[1] : SSet.{u})).obj (nerve D))
        {v | P (Arrow.mk (ComposableArrows.hom (C := D) (ihomEdge v)))} := by
  have key (y : (nerve (Arrow D)) _⦋0⦌) :
      P (Arrow.mk (ComposableArrows.hom (C := D) (ihomEdge ((arrowIso D).hom.app _ y)))) ↔
        P (nerveEquiv y) := by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective y
    exact iff_of_eq (congrArg (fun f : (nerve D) _⦋1⦌ =>
      P (Arrow.mk (ComposableArrows.hom (C := D) f)))
      (ihomEdge_curry_nerveHomotopy Arrow.leftToRight a))
  refine le_antisymm (range_le_fullSubcomplex _ fun y =>
    (key ((nerveMap P.ι).app _ y)).2 (nerveEquiv y).property) fun Δ x hx => ?_
  obtain ⟨y, rfl⟩ : ∃ y, (arrowIso D).hom.app Δ y = x :=
    ⟨(arrowIso D).inv.app Δ x, by
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]
      rfl⟩
  obtain ⟨z, rfl⟩ := (mem_range_nerveMap_ι P y).2 fun i => by
    have := hx (SimplexCategory.const _ _ i)
    rw [← NatTrans.naturality_apply] at this
    exact (key _).1 this
  exact ⟨z, rfl⟩

/-- **Semi-inert maps as arrows.** The nerve of the category of semi-inert maps embeds in the
arrows of `N(Fin_*)`, compatibly with the evaluations, as the full simplicial subset on the
semi-inert edges of the commutative operad.  The second condition on an edge, that its composites
with inert edges are inert as soon as their images in `N(Fin_*)` are, holds for every edge. -/
theorem exists_mono_semiInertArrows :
    ∃ g : semiInertArrows.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u},
      Mono g ∧ g ≫ arrowEnd NFin.{u} 0 = semiInertArrows.source ∧
      g ≫ arrowEnd NFin.{u} 1 = semiInertArrows.target ∧
      Subcomplex.range g = InfinityCat.fullSubcomplex ((ihom (Δ[1] : SSet.{u})).obj NFin.{u})
        {v | FinPtd.IsSemiInert (@ComposableArrows.hom FinPtd.{u} _ 1 (ihomEdge v)) ∧
          ∀ t : NFin.{u} _⦋2⦌, NFin.{u}.δ 2 t = ihomEdge v →
            IsInertEdgeOver (𝟙 NFin.{u}) (NFin.{u}.δ 0 t) → NFin.IsInertEdge (NFin.{u}.δ 1 t) →
              IsInertEdgeOver (𝟙 NFin.{u}) (NFin.{u}.δ 1 t)} := by
  let P : ObjectProperty (Arrow FinPtd.{u}) := fun f => FinPtd.IsSemiInert f.hom
  have := mono_nerveMap_ι P
  refine ⟨nerveMap P.ι ≫ (arrowIso FinPtd.{u}).hom, mono_comp (nerveMap P.ι) (arrowIso _).hom,
    (Category.assoc _ _ _).trans ?_, (Category.assoc _ _ _).trans ?_,
    (range_nerveMap_arrowIso P).trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun v =>
      ⟨fun h => ⟨h, fun _ _ _ ht => ⟨ht, isCoCartesianEdge_id _⟩⟩, fun h => h.1⟩))⟩
  · exact congrArg (nerveMap P.ι ≫ ·) (transformationArrow_arrowEnd_zero Arrow.leftToRight)
  · exact congrArg (nerveMap P.ι ≫ ·) (transformationArrow_arrowEnd_one Arrow.leftToRight)

end Checks.SemiInertArrows
