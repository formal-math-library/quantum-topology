/-
Stacking is a composition law on the isomorphism classes of ribbon diagrams over a surface.
-/
import Canon.Lemmas.Checks.SkeinCategory.StackIsotopy
import Canon.Lemmas.RibbonGraph.Surface.Locality.StackCuts

/-!
# The category of ribbon diagrams over a surface

Over every oriented Hausdorff surface stacking is a composition law on the isomorphism classes of
ribbon diagrams: it is associative and has units up to motions of space. So a morphism of the
category of ribbon diagrams is a linear combination of isomorphism classes of diagrams. Over the
square this is `RibbonGraphB.squareSystem_laws`.

## Main definitions

* `Checks.SkeinCategory.spaceSystem`: the ribbon diagrams over a surface up to motions of space.

## Main statements

* `Checks.SkeinCategory.spaceSystem_laws`, `Checks.SkeinCategory.surfaceSystem_laws`: the laws of
  stacking, up to motions of space and up to isomorphism.
* `Checks.SkeinCategory.toHom_eq_toHom_iff`, `Checks.SkeinCategory.exists_basis_toHom`: the
  isomorphism classes of diagrams are a basis of the morphisms of the category of ribbon diagrams.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {A B D E : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Stacking is associative up to motions of space. -/
theorem spaceIsotopic_of_isStack_assoc {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U D E} {FG : SurfaceDiagram U A D} {GH : SurfaceDiagram U B E}
    {L R : SurfaceDiagram U A E} (hFG : F.IsStack G FG) (hL : FG.IsStack H L)
    (hGH : G.IsStack H GH) (hR : F.IsStack GH R) : L.SpaceIsotopic R := by
  -- the three diagrams are slabs of the first stack
  have e₁ : L.figure.slabPart 0 (1 / 4) = F.figure := by
    have h1 := hL.slabPart_eq false (a := 0) (b := 1 / 2) le_rfl (by norm_num)
    have h2 := hFG.slabPart_eq false (a := 0) (b := 1) le_rfl le_rfl
    norm_num [level] at h1 h2 ⊢
    rw [h1, h2, F.slabPart_figure]
  have e₂ : L.figure.slabPart (1 / 4) (1 / 2) = G.figure := by
    have h1 := hL.slabPart_eq false (a := 1 / 2) (b := 1) (by norm_num) le_rfl
    have h2 := hFG.slabPart_eq true (a := 0) (b := 1) le_rfl le_rfl
    norm_num [level] at h1 h2 ⊢
    rw [h1, h2, G.slabPart_figure]
  have e₃ : L.figure.slabPart (1 / 2) 1 = H.figure := by
    have h1 := hL.slabPart_eq true (a := 0) (b := 1) le_rfl le_rfl
    norm_num [level] at h1 ⊢
    rw [h1, H.slabPart_figure]
  have hcut : L.IsCut (1 / 4) := by
    have h := hL.isCut_squeeze (top := false) (T := FG) rfl hFG.isCut_half.1 (by norm_num)
    norm_num [level] at h ⊢
    exact h
  obtain ⟨X, hX⟩ : ∃ X : SurfaceDiagram U B E, X.figure = L.figure.slabPart (1 / 4) 1 :=
    L.exists_figure_eq_slabPart hcut (L.isCut_level true) (by norm_num) (by norm_num [level]) le_rfl
      (fun x hx _ => L.fst_mem_of_mem_support hx)
      (F.isSection_of_figure_eq_slabPart (by norm_num) e₁.symm).2 (L.isSection_level true)
  obtain ⟨X₁, h1, h2⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := L) (by norm_num)
    (by norm_num) e₂.symm e₃.symm hX
  obtain ⟨X₂, h3, h4⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := L) (by norm_num)
    (by norm_num) e₁.symm hX L.slabPart_figure.symm
  exact h4.trans _ _ _ (spaceIsotopic_stack_right
    (h2.trans _ _ _ (spaceIsotopic_of_isStack h1 hGH)) h3 hR)

/-- Motions of space remove a diagram of vertical ribbons below a diagram. -/
theorem spaceIsotopic_of_isVertical_isStack {I : SurfaceDiagram U A A} (hI : I.IsVertical)
    {F H : SurfaceDiagram U A B} (h : I.IsStack F H) : H.SpaceIsotopic F := by
  obtain ⟨c, hc, hcut, -, hsec, -, hcyl, -⟩ := F.exists_collar_slabPart
  have hc1 : c < 1 := by linarith [hc.2]
  obtain ⟨X, hX⟩ := F.exists_figure_eq_slabPart hcut (F.isCut_level true) hc.1.le hc1 le_rfl
    (fun x hx _ => F.fst_mem_of_mem_support hx) hsec (F.isSection_level true)
  obtain ⟨X₁, h1, h2⟩ := SurfaceDiagram.exists_isStack_of_slabPart hc.1 hc1
    (hI.trans hcyl.symm) hX F.slabPart_figure.symm
  obtain ⟨X₂, h3⟩ := exists_isStack I X₁
  exact (spaceIsotopic_stack_right h2 h h3).trans _ _ _
    ((spaceIsotopic_of_isStack_assoc hI.isStack h1 h1 h3).symm.trans _ _ _ h2.symm)

/-- Motions of space remove a diagram of vertical ribbons above a diagram. -/
theorem spaceIsotopic_of_isStack_isVertical {I : SurfaceDiagram U B B} (hI : I.IsVertical)
    {F H : SurfaceDiagram U A B} (h : F.IsStack I H) : H.SpaceIsotopic F := by
  obtain ⟨c, hc, -, hcut, -, hsec, -, hcyl⟩ := F.exists_collar_slabPart
  have hc0 : 0 < 1 - c := by linarith [hc.2]
  have hc1 : 1 - c < 1 := by linarith [hc.1]
  obtain ⟨X, hX⟩ := F.exists_figure_eq_slabPart (F.isCut_level false) hcut le_rfl hc0 hc1.le
    (fun x hx _ => F.fst_mem_of_mem_support hx) (F.isSection_level false) hsec
  obtain ⟨X₁, h1, h2⟩ := SurfaceDiagram.exists_isStack_of_slabPart hc0 hc1
    hX (hI.trans hcyl.symm) F.slabPart_figure.symm
  obtain ⟨X₂, h3⟩ := exists_isStack X₁ I
  exact (spaceIsotopic_stack_left h2 h h3).trans _ _ _
    ((spaceIsotopic_of_isStack_assoc h1 h3 hI.isStack h1).trans _ _ _ h2.symm)

/-- The ribbon diagrams over the surface `U` up to motions of space, as a stack system. -/
abbrev spaceSystem (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : StackSystem :=
  { surfaceSystem U C with Iso := SurfaceDiagram.SpaceIsotopic }

/-- Over every oriented Hausdorff surface stacking is a composition law on the ribbon diagrams up to
motions of space, with the diagrams of vertical ribbons as units. -/
theorem spaceSystem_laws (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (spaceSystem U C).Laws where
  exists_isStack F G := exists_isStack F G
  exists_isUnit A := SurfaceDiagram.exists_isVertical A
  isStack_unique h h' := .rel _ _ (spaceIsotopic_of_isStack h h')
  isStack_congr_left r h h' := .rel _ _ (spaceIsotopic_stack_left r h h')
  isStack_congr_right r h h' := .rel _ _ (spaceIsotopic_stack_right r h h')
  isStack_assoc h₁ h₂ h₃ h₄ := .rel _ _ (spaceIsotopic_of_isStack_assoc h₁ h₂ h₃ h₄)
  isUnit_unique h h' := .rel _ _ (spaceIsotopic_of_forgetParameters_eq
    (congrArg FurtherNotions.CouponTurn.forgetParameters (h.trans h'.symm)))
  isUnit_isStack hU h := .rel _ _ (spaceIsotopic_of_isVertical_isStack hU h)
  isStack_isUnit hU h := .rel _ _ (spaceIsotopic_of_isStack_isVertical hU h)

/-- **The laws of stacking.** Over every oriented Hausdorff surface stacking is a composition law
on the isomorphism classes of ribbon diagrams, with the diagrams of vertical ribbons as units. -/
theorem surfaceSystem_laws (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (surfaceSystem U C).Laws where
  exists_isStack F G := exists_isStack F G
  exists_isUnit A := SurfaceDiagram.exists_isVertical A
  isStack_unique h h' := .rel _ _ (isomorphic_of_isStack h h')
  isStack_congr_left r h h' := .rel _ _ (isomorphic_stack_left r h h')
  isStack_congr_right r h h' := .rel _ _ (isomorphic_stack_right r h h')
  isStack_assoc h₁ h₂ h₃ h₄ := .rel _ _ (spaceIsotopic_of_isStack_assoc h₁ h₂ h₃ h₄).isomorphic
  isUnit_unique h h' := .rel _ _ (isomorphic_of_figure_eq (h'.trans h.symm))
  isUnit_isStack hU h := .rel _ _ (spaceIsotopic_of_isVertical_isStack hU h).isomorphic
  isStack_isUnit hU h := .rel _ _ (spaceIsotopic_of_isStack_isVertical hU h).isomorphic

/-! ### The categories -/

variable (k : Type w) [CommRing k]

/-- Two diagrams give the same morphism of the category of ribbon diagrams exactly when they are
isomorphic. -/
theorem toHom_eq_toHom_iff [Nontrivial k] {T T' : SurfaceDiagram U A B} :
    T.toHom k = T'.toHom k ↔ T.Isomorphic T' := by
  refine ⟨fun h => ?_, SurfaceRibbonCat.toHom_eq_of_isomorphic k⟩
  have h1 := (StackSystem.homMk_eq_homMk_iff (surfaceSystem_laws U C) T T').1
    (Finsupp.single_left_injective (one_ne_zero (α := k)) h)
  exact (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 h1

/-- **The isomorphism classes of diagrams are a basis** of the morphisms of the category of ribbon
diagrams. -/
theorem exists_basis_toHom (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ b : Module.Basis (Quot fun T T' : SurfaceDiagram U A B => T.Isomorphic T') k
      (SurfaceRibbonCat.of k A ⟶ SurfaceRibbonCat.of k B), ∀ T, b (Quot.mk _ T) = T.toHom k := by
  have hL := surfaceSystem_laws U C
  let f : Quot (SurfaceDiagram.Isomorphic (A := A) (B := B)) →
      ((surfaceSystem U C).obj A ⟶ (surfaceSystem U C).obj B) :=
    Quot.lift (fun T => (surfaceSystem U C).homMk T) fun _ _ h => StackSystem.homMk_eq_of_iso h
  have hf : Bijective f := by
    refine ⟨?_, fun g => ?_⟩
    · rintro ⟨T⟩ ⟨T'⟩ h
      exact Quot.eqvGen_sound ((StackSystem.homMk_eq_homMk_iff hL T T').1 h)
    · obtain ⟨T, rfl⟩ := StackSystem.exists_eq_homMk hL.exists_isStack hL.exists_isUnit g
      exact ⟨Quot.mk _ T, rfl⟩
  exact ⟨Finsupp.basisSingleOne.reindex (Equiv.ofBijective f hf).symm, fun T =>
    (Module.Basis.reindex_apply _ _ _).trans
      (congrFun Finsupp.coe_basisSingleOne (f (Quot.mk _ T)))⟩

end Checks.SkeinCategory

end
