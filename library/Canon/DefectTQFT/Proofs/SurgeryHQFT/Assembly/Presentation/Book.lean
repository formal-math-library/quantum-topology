/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.Bridge.Proofs.Lescop.KnotPresentation
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Rows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.Lemmas.Kirby.SurgeryIsotopy

/-!
# Every closed connected manifold has an open book

A closed connected oriented manifold is obtained by surgery on a closed braid with the blackboard
framing; with the trivial group this is a presentation, so it has an open book.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_isXBraidSurgery_punit`: a presentation without labels.
* `DefectTQFT.SurgeryHQFT.exists_openBook`: the open book.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open OpenBook

/-- The trivial labels. -/
def punitGroupEquiv : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := 1
  left_inv _ := MulOpposite.unop_injective (Subsingleton.elim (α := FundamentalGroup PUnit PUnit.unit) _ _)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Trivial labels of the legs return to themselves along every word. -/
theorem wordRow_slotRow_punit {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : ReshetikhinTuraev.Component w → PUnit.{1}) (t : Fin n → PUnit.{1}) :
    wordRow d w (slotRow w t) = slotRow w t := by
  let ρ : PathDegree (punctured n) PUnit.{1} :=
    { deg := fun _ => 1, deg_congr := fun _ => rfl, deg_trans := fun _ _ => rfl }
  have h := wordRow_legRow ρ d (ReshetikhinTuraev.Component.mk w) w
    fun _ => Subsingleton.elim _ _
  rw [show slotRow w t = legRow ρ (ReshetikhinTuraev.Component.mk w) from
    congrArg List.ofFn (funext fun a => Prod.ext (Subsingleton.elim _ _) rfl), h]
  refine congrArg List.ofFn (funext fun k => Prod.ext (Subsingleton.elim _ _) ?_)
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- A closed connected oriented manifold is presented by surgery on a closed braid, with trivial
labels. -/
theorem exists_isXBraidSurgery_punit {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsXBraidSurgery punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit) o
        (ContinuousMap.const M PUnit.unit) := by
  obtain ⟨n, w, m, L₀, e, ⟨f, L, hL, hiso, he, hfr⟩, hs⟩ := Braid.exists_isClosureSurgery o
  obtain ⟨T₀, ε, -, -, hT₀, hlk, -⟩ := exists_roundTube hL
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := Manifold.sphereOrientation 3 }
    T₀.toSphere hT₀ (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hS : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ N.carrier N.orientation :=
    Lescop.isSurgery_of_isOrientedDehnSurgery_tube hN fun i => by
      rw [add_zero, hlk i, hfr i, he i]
  have hs' : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ M o :=
    hs.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩
  have : ConnectedSpace N.carrier := hS.connectedSpace
  have hNM : Canon.AreOrientedHomeomorphic N.orientation.toOther o.toOther := by
    exact hS.areOrientedHomeomorphic hs'
  obtain ⟨h, hh⟩ := hNM
  obtain ⟨Φ, hΦ⟩ :=
    Canon.exists_diffeomorph_of_homeomorph N.orientation.toOther o.toOther h hh
  obtain ⟨σ, hσ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  refine ⟨n, w, wordRow_slotRow_punit w _ _, m, f, L, T₀.toSphere, fun y => Φ (σ y), hL, hlk,
    hσ.comp_diffeomorph Φ ((Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ),
    ContinuousMap.const M PUnit.unit, ContinuousMap.Homotopic.refl _, fun a =>
      ⟨Path.refl _, fun s => rfl, rfl⟩⟩

/-- **The open book of a closed connected bordism between empty manifolds.** -/
theorem exists_openBook {A A' : BordismB.ClosedOrientedManifold 2} [IsEmpty A.carrier]
    [IsEmpty A'.carrier] (W : BordismB A A') [ConnectedSpace W.carrier] :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Nonempty (Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        W.orientation (ContinuousMap.const W.carrier PUnit.unit)) := by
  obtain ⟨N, hN, f, hf⟩ := W.exists_partModel ⊤ (by simp) (by simpa using isConnected_univ)
  obtain ⟨n, w, h, m, g, L, T, σ, hL, hlk, hσ, -⟩ := exists_isXBraidSurgery_punit N.orientation
  let ι : (⊤ : TopologicalSpace.Opens W.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  have hι : (W.orientation.restrictOpens ⊤).Preserves W.orientation ι :=
    W.orientation.restrictOpens_preserves ⊤
  refine ⟨n, w, nonempty_presentation _ w _ _ _ _ ⟨h, m, g, L, T, fun y => ι (f.symm (σ y)), hL,
    hlk, (hσ.comp_diffeomorph f.symm hf.diffeomorph_symm).comp_diffeomorph ι hι,
    _, ContinuousMap.Homotopic.refl _, fun a => ⟨Path.refl _, fun s => rfl, rfl⟩⟩⟩

end DefectTQFT.SurgeryHQFT

end
