import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Elbows
import Canon.Lemmas.CobordismLow.Arcs

/-!
# Tangential framings

A framed 1-bordism is tangential when the first vector of its framing is the unit vector of the
height, so that the second one carries all the turning along the curve, which is none. Tangential
bordisms are closed under gluing, disjoint union and relabelling, and two connected ones with the
same ends are isomorphic, whatever their curves.

## Main definitions

* `CobordismLow.FramedPoints.IsTangential`, `CobordismLow.FramedBordism.IsTangential`.

## Main results

* `CobordismLow.FramedBordism.IsTangential.comp`, `.disjUnion`, `.arcs`.
* `CobordismLow.FramedBordism.nonempty_iso_of_isTangential`: connected tangential bordisms with
  the same ends are isomorphic.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- The first vector of each basis is the unit vector of the height. -/
def FramedPoints.IsTangential (X : FramedPoints) : Prop :=
  ∀ x ∈ X.carrier, X.frame x 0 = (1, 0)

/-- A height-invariant map between framed surfaces keeps the height direction, so it carries a
first vector of that direction to one of that direction. -/
theorem FramedSurface.IsFramedMap.frame_zero {S T : FramedSurface}
    {ψ : ℝ × Ambient → ℝ × Ambient} (hS : S.IsHeightInvariant)
    (hF : IsFramedMap (Prod.map id ψ) S T) {p : SurfaceSpace} (hp : p ∈ S.carrier)
    (h : S.frame p 0 = (1, 0)) : T.frame (Prod.map id ψ p) 0 = (1, 0) := by
  rw [← hF.fderivWithin_frame hp 0, h]
  have hγ : HasDerivWithinAt (fun s : ℝ ↦ ((s, p.2) : SurfaceSpace))
      ((1, 0) : SurfaceSpace) univ p.1 :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have hmaps : MapsTo (fun s : ℝ ↦ ((s, p.2) : SurfaceSpace)) univ S.carrier := fun s _ ↦ by
    have := (hS.mem_frame p (s - p.1)).1.2 hp
    simpa using this
  have hc := (hF.differentiableWithinAt hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hγ hmaps
  exact (hasDerivWithinAt_univ.1 hc).unique
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))

namespace FramedBordism

variable {X X' Y Y' Z : FramedPoints}

/-- The first vector of the framing is everywhere the unit vector of the height. -/
def IsTangential (M : FramedBordism X Y) : Prop :=
  ∀ q ∈ M.toSurface.carrier, M.toSurface.frame q 0 = (1, 0)

/-- An identity of tangential points is tangential. -/
theorem isTangential_id (h : X.IsTangential) : (FramedBordism.id X).IsTangential := fun q hq ↦ by
  change (((X.frame q.2.2 0).1, ((X.frame q.2.2 0).2, (0 : Ambient))) : SurfaceSpace) = _
  rw [h _ hq]
  rfl

/-- A bordism with the surface of a tangential one is tangential. -/
theorem IsTangential.congr {M N : FramedBordism X Y} (hM : M.IsTangential)
    (h : M.toSurface = N.toSurface) : N.IsTangential := fun q hq ↦ by
  rw [← h] at hq ⊢
  exact hM q hq

/-- A composite of tangential bordisms is tangential. -/
theorem IsTangential.comp {M : FramedBordism X Y} {N : FramedBordism Y Z} (hM : M.IsTangential)
    (hN : N.IsTangential) : (M.comp N).IsTangential := fun q hq ↦ by
  rcases le_or_gt q.2.1 M.length with h | h
  · obtain ⟨hm, hf⟩ := agreeOn_comp_of_le M N q h
    rw [hf]
    exact hM q (hm.1 hq)
  · obtain ⟨hm, hf⟩ := agreeOn_comp_of_gt M N q h
    rw [hf]
    exact hN _ (hm.1 hq)

/-- A union of tangential bordisms is tangential. -/
theorem IsTangential.disjUnion {M : FramedBordism X Y} {N : FramedBordism X' Y'}
    (hM : M.IsTangential) (hN : N.IsTangential) : (M.disjUnion N).IsTangential := by
  rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · refine (congrFun (frame_disjUnion_left M.toSurface N.toSurface p) 0).trans ?_
    show surfaceShift (M.toSurface.frame p 0) = _
    rw [hM p hp]
    simp [surfaceShift_apply]
  · refine (congrFun (frame_disjUnion_right M.toSurface N.toSurface p) 0).trans ?_
    show surfaceShift (N.toSurface.frame p 0) = _
    rw [hN p hp]
    simp [surfaceShift_apply]

/-- A relabelling of a tangential bordism is tangential. -/
theorem Relabelling.isTangential {e : X.Bijection X'} {e' : Y.Bijection Y'}
    {M : FramedBordism X Y} {N : FramedBordism X' Y'} (r : Relabelling e e' M N)
    (hM : M.IsTangential) : N.IsTangential := fun q hq ↦ by
  have hp := r.isFramedMap_inv.mapsTo hq
  have h := IsFramedMap.frame_zero M.isHeightInvariant
    (ψ := fun x ↦ (x.1, r.pos x)) (r.isFramedMap.congr fun _ _ ↦ rfl) hp (hM _ hp)
  rwa [show Prod.map id (fun x : ℝ × Ambient ↦ (x.1, r.pos x))
    (overPlane (fun q ↦ r.posInv q.2) q) = q from r.right_inv hq] at h

/-- The arcs over a bijection of tangential points are tangential. -/
theorem isTangential_arcs (e : X.Bijection X') (hX : X.IsTangential) : (arcs e).IsTangential :=
  (Relabelling.arcs e).isTangential ((isTangential_id hX).congr rfl)

/-- Connected tangential framed 1-bordisms with the same ends are isomorphic. -/
theorem nonempty_iso_of_isTangential {M N : FramedBordism X Y} (hM : M.IsTangential)
    (hN : N.IsTangential) (hMc : IsPreconnected M.curve) (hNc : IsPreconnected N.curve)
    (hne : M.curve.Nonempty) (hne' : N.curve.Nonempty) : Nonempty (M ≅ N) := by
  set L := max M.length N.length + 1 with hL
  have hlM : M.length ≤ L := by linarith [le_max_left M.length N.length]
  have hlN : N.length ≤ L := by linarith [le_max_right M.length N.length]
  obtain ⟨M', φ, ψ, hc, hdet, hF, hex⟩ := exists_pullback_map
    (M := M.withLength L hlM) (N := N.withLength L hlN) rfl
    (show (0 : ℝ) < L by linarith [M.length_nonneg, le_max_left M.length N.length])
    hMc hNc hne hne'
  obtain ⟨e⟩ := nonempty_iso_of_isExactDiffeo hex
  have hM' : M'.IsTangential := fun q hq ↦ by
    have hp := hex.isFramedMap.mapsTo hq
    have h := hF.frame_zero N.isHeightInvariant hp (hN _ hp)
    rwa [show Prod.map id ψ (Prod.map id φ q) = q from
      Prod.ext rfl (hex.left_inv ((M'.mem_curve_iff q).2 hq))] at h
  have hψ : IsTurningAngle (M.withLength L hlM) M' fun _ ↦ 0 := by
    refine ⟨hc.symm, hdet, continuousOn_const, fun q hq ↦ ?_, 1, 0, one_pos, fun _ _ _ ↦ rfl⟩
    set A := changeMatrix (M.withLength L hlM).toSurface M'.toSurface q
    have h : A 0 0 • M.toSurface.frame q 0 + A 0 1 • M.toSurface.frame q 1 =
        (1 : ℝ) • M.toSurface.frame q 0 + (0 : ℝ) • M.toSurface.frame q 1 := by
      have h := congrFun (recombine_changeMatrix (S := (M.withLength L hlM).toSurface) hc.symm q) 0
      simp only [recombine, Fin.sum_univ_two] at h
      rw [show A 0 0 • M.toSurface.frame q 0 + A 0 1 • M.toSurface.frame q 1 =
        M'.toSurface.frame q 0 from h, hM' q (hc.symm ▸ hq), hM q hq]
      simp
    have h₀ := Fintype.linearIndependent_iff.1 (M.toSurface.isTangentFrame q hq).2.1
      ![A 0 0 - 1, A 0 1] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
        rw [sub_add_eq_add_sub, h]
        simp)
    have h₁ : A 0 1 = 0 := by simpa using h₀ 1
    replace h₀ : A 0 0 - 1 = 0 := by simpa using h₀ 0
    exact ⟨1, one_pos, by rw [Real.cos_zero, mul_one]; linarith,
      by rw [Real.sin_zero, mul_zero]; exact h₁⟩
  obtain ⟨i⟩ := hψ.nonempty_iso
  exact ⟨(FramedTwoCell.shapeIso M (M.withLength L hlM) rfl) ≪≫ i ≪≫ e ≪≫
    FramedTwoCell.shapeIso (N.withLength L hlN) N rfl⟩

end FramedBordism

namespace FramedModel

/-- The standard positive point is tangential. -/
theorem isTangential_positive : FramedPoints.positive.IsTangential := fun x hx ↦ by
  simp only [FramedPoints.positive, FramedPoints.singleton, Finset.mem_singleton] at hx ⊢
  simp [hx]

/-- The standard negative point is tangential. -/
theorem isTangential_negative : FramedPoints.negative.IsTangential := fun x hx ↦ by
  simp only [FramedPoints.negative, FramedPoints.singleton, Finset.mem_singleton] at hx ⊢
  simp [hx]

/-- The evaluation is tangential. -/
theorem isTangential_ev : ev.IsTangential := fun q hq ↦ by
  change (tangentialFraming isRegularFunction_elbowFn).surface.frame q 0 = _
  rw [(tangentialFraming isRegularFunction_elbowFn).frame_surface hq]
  simp [tangentialFraming, tangentialField, bandEmbed_apply]

/-- The coevaluation is tangential. -/
theorem isTangential_coev : coev.IsTangential := fun q hq ↦ by
  change (tangentialFraming isRegularFunction_neg_elbowFn).surface.frame q 0 = _
  rw [(tangentialFraming isRegularFunction_neg_elbowFn).frame_surface hq]
  simp [tangentialFraming, tangentialField, bandEmbed_apply]

end FramedModel

end CobordismLow
