/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Links2.TwoDimBordism.ConnectedSurface
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartMaps

/-!
# Surfaces with several components

Two-dimensional oriented bordisms are equivalent if and only if their components correspond, with
the same genera and the same circles of the ends on them.

## Main results

* `BordismB.equiv_of_parts`: bordisms whose parts are equivalent are equivalent.
* `BordismB.equiv_iff_components`: **the classification** of two-dimensional bordisms.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace FieldTheoryResults.RTDefect

noncomputable section

namespace BordismB

section Fibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H Y] {K : Type*} {c : LocallyConstant X K}
  {c' : LocallyConstant Y K}

/-- The map that is given on each fibre of a function. -/
def ofFibres (φ : ∀ r, fiberOpens c r → fiberOpens c' r) (x : X) : Y :=
  φ (c x) ⟨x, rfl⟩

theorem ofFibres_coe (φ : ∀ r, fiberOpens c r → fiberOpens c' r) {r : K} (x : fiberOpens c r) :
    ofFibres φ x = φ r x := by
  obtain ⟨x, hx⟩ := x
  obtain rfl : c x = r := hx
  rfl

theorem contMDiff_ofFibres {φ : ∀ r, fiberOpens c r → fiberOpens c' r}
    (hφ : ∀ r, ContMDiff I I ∞ (φ r)) : ContMDiff I I ∞ (ofFibres φ) := fun x => by
  have h : ContMDiffAt I I ∞ (fun y : fiberOpens c (c x) => ofFibres φ y) ⟨x, rfl⟩ := by
    simp only [ofFibres_coe]
    exact (contMDiff_subtype_val.comp (hφ _)) _
  exact contMDiffAt_subtype_iff.1 h

/-- Diffeomorphisms of the fibres of a function make up a diffeomorphism. -/
def diffeomorphOfFibres (φ : ∀ r, fiberOpens c r ≃ₘ^∞⟮I, I⟯ fiberOpens c' r) : X ≃ₘ^∞⟮I, I⟯ Y where
  toFun := ofFibres fun r => φ r
  invFun := ofFibres fun r => (φ r).symm
  left_inv x := (ofFibres_coe (fun r => (φ r).symm) (φ (c x) ⟨x, rfl⟩)).trans
    (congrArg Subtype.val ((φ (c x)).symm_apply_apply ⟨x, rfl⟩))
  right_inv y := (ofFibres_coe (fun r => φ r) ((φ (c' y)).symm ⟨y, rfl⟩)).trans
    (congrArg Subtype.val ((φ (c' y)).apply_symm_apply ⟨y, rfl⟩))
  contMDiff_toFun := contMDiff_ofFibres fun r => (φ r).contMDiff
  contMDiff_invFun := contMDiff_ofFibres fun r => (φ r).symm.contMDiff

theorem diffeomorphOfFibres_coe (φ : ∀ r, fiberOpens c r ≃ₘ^∞⟮I, I⟯ fiberOpens c' r) {r : K}
    (x : fiberOpens c r) : diffeomorphOfFibres φ x = φ r x :=
  ofFibres_coe (fun r => φ r) x

theorem preserves_diffeomorphOfFibres [IsManifold I ∞ X] [IsManifold I ∞ Y]
    {o : Manifold.Orientation I X} {o' : Manifold.Orientation I Y}
    {φ : ∀ r, fiberOpens c r ≃ₘ^∞⟮I, I⟯ fiberOpens c' r}
    (hφ : ∀ r, (o.restrictOpens (fiberOpens c r)).Preserves (o'.restrictOpens _) (φ r)) :
    o.Preserves o' (diffeomorphOfFibres φ) := fun x => by
  have h : (diffeomorphOfFibres φ : X → Y) ∘ (Subtype.val : fiberOpens c (c x) → X) =
      Subtype.val ∘ φ (c x) := funext (diffeomorphOfFibres_coe φ)
  exact Manifold.Orientation.PreservesAt.of_comp_right (w := (⟨x, rfl⟩ : fiberOpens c (c x)))
    (o.restrictOpens_preserves _ _) (h ▸ Manifold.Orientation.PreservesAt.comp
      (o'.restrictOpens_preserves _ _) (hφ _ _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((φ (c x)).contMDiff.mdifferentiable (by simp) _))
    ((diffeomorphOfFibres φ).contMDiff.mdifferentiable (by simp) _)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)

end Fibres

section Parts

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N} {K : Type*}
  {c : LocallyConstant W.carrier K} {c' : LocallyConstant W'.carrier K}
  {cM : LocallyConstant M.carrier K} {cN : LocallyConstant N.carrier K}

/-- **Bordisms whose parts are equivalent** are equivalent. -/
theorem equiv_of_parts (hM : ∀ x, c (W.inEnd x) = cM x) (hN : ∀ y, c (W.outEnd y) = cN y)
    (hM' : ∀ x, c' (W'.inEnd x) = cM x) (hN' : ∀ y, c' (W'.outEnd y) = cN y)
    (h : ∀ r, (bordismPart W c hM hN r).Equiv (bordismPart W' c' hM' hN' r)) : W.Equiv W' := by
  choose ψ hψ hin hout using fun r => equiv_iff_exists_boundary.1 (h r)
  exact equiv_of_boundary (diffeomorphOfFibres ψ) (preserves_diffeomorphOfFibres hψ)
    (fun x => (diffeomorphOfFibres_coe ψ ⟨_, hM x⟩).trans
      (congrArg Subtype.val (hin (cM x) ⟨x, rfl⟩)))
    fun y => (diffeomorphOfFibres_coe ψ ⟨_, hN y⟩).trans
      (congrArg Subtype.val (hout (cN y) ⟨y, rfl⟩))

end Parts

variable {M N : ClosedOrientedManifold 1} {W W' : BordismB M N}

/-- **Surfaces are classified by their components**: two-dimensional bordisms are equivalent if and
only if their components correspond, with the same genera and the same circles on them. -/
theorem equiv_iff_components :
    W.Equiv W' ↔ ∃ e : ConnectedComponents W.carrier ≃ ConnectedComponents W'.carrier,
      (∀ a, genus W' (e a) = genus W a) ∧ (∀ a, W'.compIn a = e (W.compIn a)) ∧
        ∀ a, W'.compOut a = e (W.compOut a) := by
  refine ⟨fun h => ?_, fun ⟨e, hg, hin, hout⟩ => ?_⟩
  · obtain ⟨e, h1, h2, h3⟩ := h.exists_connectedComponentsEquiv
    exact ⟨e, h3 genusData, h1, h2⟩
  · let c' : LocallyConstant W'.carrier (ConnectedComponents W'.carrier) :=
      ⟨ConnectedComponents.mk, IsLocallyConstant.iff_isOpen_fiber.2 W'.isOpen_fibre⟩
    let c : LocallyConstant W.carrier (ConnectedComponents W'.carrier) :=
      ⟨fun x => e (ConnectedComponents.mk x),
        (IsLocallyConstant.iff_isOpen_fiber.2 W.isOpen_fibre).comp e⟩
    refine equiv_of_parts (c := c) (c' := c') (cM := c'.comap W'.inEnd) (cN := c'.comap W'.outEnd)
      (fun x => (hin (ConnectedComponents.mk x)).symm)
      (fun y => (hout (ConnectedComponents.mk y)).symm) (fun _ => rfl) (fun _ => rfl) fun r => ?_
    have hr : (ConnectedComponents.mk ⁻¹' {e.symm r} : Set W.carrier) = fiberOpens c r :=
      Set.ext fun x => e.eq_symm_apply
    have h1 : Surface.IsOfType (fiberOpens c r) (genus W (e.symm r)) (endCount W (e.symm r)) 0 :=
      (isTyped W (e.symm r)).of_homeomorph (Homeomorph.setCongr hr)
    have h2 : Surface.IsOfType (fiberOpens c' r) (genus W' r) (endCount W' r) 0 := isTyped W' r
    have := h1.connectedSpace
    have := h2.connectedSpace
    refine Published2.TwoDimBordism.equiv_of_genus_eq _ _ fun a a' => ?_
    exact ((isOfType_carrier_of_connectedSpace _ a).genus_unique h1).trans
      ((hg (e.symm r)).symm.trans ((congrArg (genus W') (e.apply_symm_apply r)).trans
        (h2.genus_unique (isOfType_carrier_of_connectedSpace _ a'))))

end BordismB
