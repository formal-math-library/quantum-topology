/-
The places of a side leg at a rim of an upright position, in the weights at its end.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimRead
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideSegment

/-!
# The places of a side leg at a rim

A side leg at an end of the region meets that of its own triangle on the other sheet.  Near the face
its feet are known by their weights at the corner at the end and at the other one: affine before
the segment, and on it the square of the first coordinate of the chart of the rim and the shift of
the second.  The first weight grows away from the face and the second moves at most twice as fast,
so on a short segment the weight at the pole is near two thirds and the threshold is three
quarters.  So the whole end of the leg is moved above one half.

This file is a lemma library.

## Main definitions

* `FurtherProofs.Orbifold.weightScreen`: the screen of two weights at an end.
* `FurtherProofs.Orbifold.rimWeights`: the weights of the straight piece near the face.

## Main results

* `FurtherProofs.Orbifold.exists_rimMate`: the neighbour of a side leg at a rim.
* `FurtherProofs.Orbifold.LayerPosition.exists_rimSegment`: the segment in the chart of the rim.
* `FurtherProofs.Orbifold.eventually_rimLeg_height`: the heights of the end of such a leg.
-/

open Set Filter Function Topology Metric DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.TetraSystem (faceDiffeo)
open Canon.StandardSurface (lift plane sign)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-! ### The weights at an end -/

/-- The screen with the weights `v` at the corner at the end `right` and at the other one. -/
def weightScreen (x : RegionIndex g) (right : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  (outward (regionAbove x) * (2 * (v.1 + v.2) - 1), outward right * (v.2 - v.1))

theorem sideWeights_weightScreen (x : RegionIndex g) (right : Bool) (v : ℝ × ℝ) :
    sideWeights x right (weightScreen x right v) = v := by
  cases hb : regionAbove x <;> cases right <;>
    simp [sideWeights, weightScreen, hb, outward] <;> ext <;> simp <;> ring

/-- A screen of two weights is in the room with them. -/
theorem weightScreen_mem_sideRoom {x : RegionIndex g} {right : Bool} {v : ℝ × ℝ}
    (h₁ : v.1 ∈ Icc (0 : ℝ) (1 / 50)) (h₂ : v.2 ∈ Icc (3 / 10 : ℝ) (7 / 20)) :
    weightScreen x right v ∈ sideRoom x right := by
  simp only [sideRoom, mem_ofPred_eq, sideWeights_weightScreen]
  exact ⟨h₁, h₂⟩

/-- The two corners are the ends, and with the pole all. -/
theorem sideCorners_spec (above right : Bool) :
    (sideCorners above right).1 ≠ poleIdx above ∧ (sideCorners above right).2 ≠ poleIdx above ∧
      (sideCorners above right).2 ≠ (sideCorners above right).1 ∧
      (sideCorners above right).1 = (bif right then leftIdx above else rightIdx above) ∧
      ∀ i, i ≠ (sideCorners above right).1 → i ≠ poleIdx above →
        i = (sideCorners above right).2 := by
  revert above right
  unfold sideCorners
  decide

/-- The three weights. -/
theorem pole_add_sideCorners (above right : Bool) (q : stdSimplex ℝ (Fin 3)) :
    q (poleIdx above) + q (sideCorners above right).1 + q (sideCorners above right).2 = 1 := by
  have h := stdSimplex.sum_eq_one q
  rw [Fin.sum_univ_three] at h
  cases above <;> cases right <;> simp [sideCorners, poleIdx, leftIdx, rightIdx] <;> linarith

/-- **A straight point with weight at the pole goes to the disc as the screen of its weights.** -/
theorem referenceTriangle_eq_weightScreen (x : RegionIndex g) (right : Bool)
    {q : stdSimplex ℝ (Fin 3)} (h : 31 / 100 ≤ q (poleIdx (regionAbove x))) :
    referenceTriangle g N x q = screenDisc g N x (weightScreen x right
      (q (sideCorners (regionAbove x) right).1, q (sideCorners (regionAbove x) right).2)) := by
  rw [referenceTriangle_eq_screenDisc x h]
  congr 1
  have hs := pole_add_sideCorners (regionAbove x) right q
  cases hb : regionAbove x <;> cases right <;>
    simp [weightScreen, hb, sideCorners, outward] at hs ⊢ <;> linarith

/-- The weights of the straight piece under the face at a side leg. -/
def rimWeights (x : RegionIndex g) (right : Bool) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (-w.2.2 / 4, DualModel.bary (faceDiffeo (sideLeg x right) (w.1, w.2.1, -w.2.2))
    (liftPosition (poleIdx (regionAbove x)) (sideCorners (regionAbove x) right).2))

/-- They are affine along the leg and its first direction. -/
theorem rimWeights_apply (x : RegionIndex g) (right : Bool) (u s : ℝ) :
    rimWeights x right (u, 0, s) =
      (-s / 4, 1 / 3 + outward (regionAbove x) * u + s / 12) := by
  refine Prod.ext rfl ?_
  simp only [rimWeights]
  have hb : ∀ (b r : Bool) (p : ℝ × ℝ × ℝ),
      DualModel.bary p (liftPosition (poleIdx b) (sideCorners b r).2) =
        ((1 + outward b * (layerScreen b p).1) / 2 + outward r * (layerScreen b p).2.1) / 2 :=
    fun b r p => by
    cases b <;> cases r <;>
      simp [sideCorners, liftPosition, poleIdx, leftIdx, rightIdx, layerScreen_apply,
        DualModel.bary, outward] <;> ring
  rw [hb, layerScreen_sideFace]
  cases hv : regionAbove x <;> cases right <;>
    simp [sideEnd, sideEdge, outward] <;> ring

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
  {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-- **At a rim a side leg meets that of its own triangle on the other sheet.** -/
theorem exists_rimMate {x : RegionIndex g} {c right : Bool}
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b) :
    b = (layerTetrahedron hδ hK x (!c), sideLeg x right) := by
  obtain ⟨hp, hinj⟩ := sideLeg_spec x right
  obtain ⟨x₁, c₁, hcell, -, -, hlayer⟩ :=
    doubleCollar_faces hδ hK _ (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (x₁, c₁)) (eq_layerTetrahedron_of_cell hδ hK hcell)
  obtain ⟨h₁, h₂, -, -⟩ := liftPosition_spec (!regionAbove x) (poleIdx (regionAbove x)) _ hp
  obtain ⟨b', hb', hbcore⟩ := hlayer (sideLeg x right) h₁ h₂
  obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hab)
  obtain ⟨x₀, c₀, p, -, ha2, hca, hcases⟩ :=
    doubleCollar_edge_cases hδ hK hab (layerTetrahedron_notCore hδ hK x c) hbcore
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (x₀, c₀)) (eq_layerTetrahedron_of_cell hδ hK hca)
  obtain rfl := hinj p ha2
  rcases hcases with ⟨-, hb2, hcb⟩ | ⟨x', p', hsome, -⟩
  · exact Prod.ext (eq_layerTetrahedron_of_cell hδ hK hcb) hb2
  · rw [hx] at hsome
    simp at hsome

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

omit hK in
/-- The profile is nonnegative on a straight triangle. -/
theorem referenceTriangle_profile_nonneg (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3))
    (hδ : IsRegionPattern g δ) : 0 ≤ planeProfile g (referenceTriangle g N x q) :=
  hN x q ▸ hδ.profile_nonneg x q

/-- **The weight at the pole of a foot over a straight triangle.** -/
theorem cornerWeight_lift (x : RegionIndex g) (c : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x))
      (lift g c (referenceTriangle g N x q)) = q (poleIdx (regionAbove x)) := by
  rw [← hN, ← doublePattern_tri hδ hK, doublePattern_cornerWeight, if_pos rfl]

/-- **The straight piece under the face**: its height, and its foot by the weights. -/
theorem sew_side_place (x : RegionIndex g) (c right : Bool)
    (b : Fin (doubleCollar hδ hK).card × Fin 4) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h : w.2.2 ≤ 0) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface ((doubleCollar hδ hK).sew
        (layerTetrahedron hδ hK x c, sideLeg x right) b w)).1 : ℝ) =
      7 / 8 - (layerScreen (regionAbove x)
        (faceDiffeo (sideLeg x right) (w.1, w.2.1, -w.2.2))).2.2 / 2 ∧
    ∃ q : stdSimplex ℝ (Fin 3),
      (BordismB.cylinderDiffeomorph (atomSurface g).surface ((doubleCollar hδ hK).sew
          (layerTetrahedron hδ hK x c, sideLeg x right) b w)).2 =
        lift g c (referenceTriangle g N x q) ∧
      rimWeights x right w = (q (sideCorners (regionAbove x) right).1,
        q (sideCorners (regionAbove x) right).2) := by
  have hp := (TetraSystem.faceDiffeo_mem_openStar (sideLeg x right)
    (TetraSystem.reflect_mem_ball hw) (show 0 ≤ -w.2.2 by linarith)).1
  rw [(doubleCollar hδ hK).sew_of_le _ _ h, TetraSystem.faceMap]
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp
  obtain ⟨he, ho, -, hlr, -⟩ := sideCorners_spec (regionAbove x) right
  refine ⟨e₁, _, e₂, ?_⟩
  rw [collapse_apply_other _ _ he, collapse_apply_other _ _ ho, hlr]
  refine Prod.ext ?_ rfl
  show -w.2.2 / 4 = DualModel.bary (faceDiffeo (sideLeg x right) _) (sideLeg x right)
  rw [TetraSystem.bary_faceDiffeo_self]

namespace LayerPosition

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀)

omit hN in
/-- **The segment at a side leg at a rim**, by the parameter of the sewn chart on its axis: in the
chart of the rim, with the first direction of the face along the shift; the chart and the root of
the profile grow towards the sheet. -/
theorem exists_rimSegment {x : RegionIndex g} {c right : Bool}
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hr : P.legLength ≤ 17 / 400) :
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    let z := fun w => P.straight ((doubleCollar hδ hK).sew a b w)
    ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ × ℝ), γ 0 = 0 ∧
      ∀ s ∈ Ioo (-P.legLength) P.legLength,
        z (0, 0, s) = rimPlace Δ (γ s) ∧
        (|(γ s).2.2| < 1 / 24 ∧ ∀ᶠ y in 𝓝 (γ s), ∃ q : stdSimplex ℝ (Fin 3),
          Δ (y.1 ^ 2, y.2.1) = referenceTriangle g N x q ∧
            q (sideCorners (regionAbove x) right).1 = y.1 ^ 2 ∧
            q (sideCorners (regionAbove x) right).2 = 1 / 3 + y.2.1) ∧
        (∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
          z =ᶠ[𝓝 (0, 0, s)] rimPlace Δ ∘ Γ ∧ Γ (0, 0, s) = γ s ∧ HasFDerivAt Γ L (0, 0, s) ∧
            (L (1, 0, 0)).1 = 0 ∧ (L (1, 0, 0)).2.1 = outward (regionAbove x)) ∧
        ∃ d v h, 0 < -(outward c * d) ∧ HasDerivAt γ (d, v) s ∧ |v.1| ≤ 2 * |d| ∧
          0 < -(outward c * h) ∧
          HasDerivAt (fun u => incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
            (z (0, 0, u))).2 2) h s := by
  intro a z
  obtain ⟨he, ho, hoe, hlr, huniq⟩ := sideCorners_spec (regionAbove x) right
  set k : ℝ := -outward c
  have hkk : k * k = 1 := by cases c <;> simp [k, outward]
  have hmem : ∀ {s : ℝ}, s ∈ Ioo (-P.legLength) P.legLength →
      k * s ∈ Ioo (-P.legLength) P.legLength := fun {s} hs => by
    cases c <;> simp [k, outward] at hs ⊢ <;> constructor <;> linarith
  have hball : ∀ {s : ℝ}, s ∈ Ioo (-P.legLength) P.legLength →
      ((0 : ℝ), (0 : ℝ), s) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := fun {s} hs => by
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff, abs_lt]
    exact ⟨by norm_num, by norm_num, by linarith [hs.1], by linarith [hs.2]⟩
  -- both bends in the parameter of the axis
  suffices ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (κ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), κ ≤ 2 ∧ γ 0 = 0 ∧
      ∀ u ∈ Ioo (-P.legLength) P.legLength,
        z (0, 0, k * u) = rimPlace Δ (γ u) ∧
        (|(γ u).2.2| < 1 / 24 ∧ ∀ᶠ y in 𝓝 (γ u), ∃ q : stdSimplex ℝ (Fin 3),
          Δ (y.1 ^ 2, y.2.1) = referenceTriangle g N x q ∧
            q (sideCorners (regionAbove x) right).1 = y.1 ^ 2 ∧
            ∀ i, i ≠ (sideCorners (regionAbove x) right).1 → i ≠ poleIdx (regionAbove x) →
              q i = 1 / 3 + y.2.1) ∧
        (∃ d v, 0 < d ∧ HasDerivAt γ (d, v) u ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun u =>
          incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
            (rimPlace Δ (γ u))).2 2) h u) ∧
        ∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
          z =ᶠ[𝓝 (0, 0, k * u)] rimPlace Δ ∘ Γ ∧ Γ (0, 0, k * u) = γ u ∧
            HasFDerivAt Γ L (0, 0, k * u) ∧ (L (1, 0, 0)).1 = 0 ∧
            (L (1, 0, 0)).2.1 = outward (regionAbove x) by
    obtain ⟨Δ, κ, γ, hκ, hγ0, hγ⟩ := this
    refine ⟨Δ, fun s => γ (k * s), by simp [hγ0], fun s hs => ?_⟩
    obtain ⟨hz, ⟨hband, hq⟩, ⟨d, v, hd, hder, hv, h, hh, hheight⟩, htrans⟩ := hγ _ (hmem hs)
    have hks : k * (k * s) = s := by rw [← mul_assoc, hkk, one_mul]
    rw [hks] at hz htrans
    have hline : HasDerivAt (fun u => k * u) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    refine ⟨hz, ⟨hband, hq.mono fun y ⟨q, h₁, h₂, h₃⟩ => ⟨q, h₁, h₂, h₃ _ hoe ho⟩⟩, htrans,
      k * d, k • v, k * h, ?_, (hder.scomp s hline).congr_deriv rfl, ?_, ?_, ?_⟩
    · linarith [show -(outward c * (k * d)) = k * k * d by simp only [k]; ring, hkk ▸ (one_mul d)]
    · rw [show |k * d| = d by
        rw [abs_mul, show |k| = 1 by simp [k, DualModel.abs_outward], one_mul, abs_of_pos hd]]
      calc |(k • v).1| = |v.1| := by
            simp [abs_mul, show |k| = 1 by simp [k, DualModel.abs_outward]]
        _ ≤ κ * d := (norm_fst_le v).trans hv
        _ ≤ 2 * d := mul_le_mul_of_nonneg_right hκ hd.le
    · linarith [show -(outward c * (k * h)) = k * k * h by simp only [k]; ring, hkk ▸ (one_mul h)]
    · refine (((hheight.scomp s hline).congr_deriv (smul_eq_mul _ _))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.eventually_mem hs] with u hu
      have hku : k * (k * u) = u := by rw [← mul_assoc, hkk, one_mul]
      have e := (hγ _ (hmem hu)).1
      rw [hku] at e
      exact congrArg (fun p => incl (BordismB.cylinderDiffeomorph (atomSurface g).surface p).2 2) e
  -- the first direction of the face
  have hfirst : DualModel.bary (faceDiffeo (sideLeg x right) (1, 0, 0))
      (liftPosition (poleIdx (regionAbove x)) (sideCorners (regionAbove x) right).2) - 1 / 3 =
        outward (regionAbove x) := by
    have h := congrArg Prod.snd (rimWeights_apply x right 1 0)
    simp only [rimWeights, neg_zero] at h
    rw [h]
    ring
  have hb := exists_rimMate hx hab
  have hna := layerTetrahedron_notCore hδ hK x c
  have hnb : ¬ IsCollarCore hδ hK b.1 := by rw [hb]; exact layerTetrahedron_notCore hδ hK x (!c)
  have hout := (doubleCollar hδ hK).outgoing_mate hab
  cases ha : (doubleCollar hδ hK).outgoing a
  · -- the bend is made from the other sheet
    have hba := (doubleCollar hδ hK).mate_symm a b hab
    rw [ha] at hout
    rcases P.straight_line b a hba hnb hna (by simpa using hout) with
      ⟨y, c', l, Δ, κ, γ, -, hl, -, hcell, -, -, -, hκ, hγ0, hline⟩ |
      ⟨y, y', c', l, l', χ, F, G, γ, hsome, hl, -, hcell, -⟩ <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
        (a₁ := (x, !c)) (a₂ := (y, c'))
        ((congrArg Prod.fst hb).symm.trans (eq_layerTetrahedron_of_cell hδ hK hcell))
       rw [hb] at hl
       obtain rfl := (sideLeg_spec x right).2 l hl)
    swap
    · rw [hx] at hsome
      simp at hsome
    rw [← hlr] at hline
    have ek : ∀ u : ℝ, u • ((0 : ℝ), (0 : ℝ), if (!c) then (-1 : ℝ) else 1) =
        ((0 : ℝ), (0 : ℝ), -(k * u)) := fun u => by
      cases c <;> simp [k, outward]
    refine ⟨Δ, κ, γ, hκ, hγ0, fun u hu => ?_⟩
    obtain ⟨e, hq, ⟨d, v, hd, hder, hv, h, hh, hheight, -⟩, Γ, L, hΓ, hΓ₀, hL, hLw⟩ := hline u hu
    rw [ek] at e hΓ hΓ₀ hL
    set R : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
    have hR0 : R (0, 0, k * u) = (0, 0, -(k * u)) := by simp [R]
    have hzR : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12),
        z w = P.straight ((doubleCollar hδ hK).sew b a (R w)) := fun w hw => by
      simp only [z, R]
      rw [← TetraSystem.sew_symm hab hw]
      rfl
    refine ⟨(hzR _ (hball (hmem hu))).trans (by rw [hR0]; exact e), hq,
      ⟨d, v, hd, hder, hv, h, hh, hheight⟩, Γ ∘ R, L.comp R, ?_, by simpa [hR0] using hΓ₀,
      (hR0.symm ▸ hL).comp _ R.hasFDerivAt, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (hball (hmem hu)),
        (R.continuous.tendsto' _ _ hR0).eventually hΓ] with w hw hw'
      rw [hzR w hw]
      exact hw'
    · have e1 : R (1, 0, 0) = (1, 0, 0) := by simp [R]
      simp only [ContinuousLinearMap.comp_apply, e1]
      obtain ⟨h₁, h₂⟩ := hLw (1, 0, 0) rfl
      exact ⟨h₁, ((h₂ _ hoe ho).1.trans (by rw [hb]; exact hfirst))⟩
  · -- the bend is made from this sheet
    rcases P.straight_line a b hab hna hnb ha with
      ⟨y, c', l, Δ, κ, γ, -, hl, -, hcell, -, -, -, hκ, hγ0, hline⟩ |
      ⟨y, y', c', l, l', χ, F, G, γ, hsome, hl, -, hcell, -⟩ <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
        (a₁ := (x, c)) (a₂ := (y, c')) (eq_layerTetrahedron_of_cell hδ hK hcell)
       obtain rfl := (sideLeg_spec x right).2 l hl)
    swap
    · rw [hx] at hsome
      simp at hsome
    rw [← hlr] at hline
    have ek : ∀ u : ℝ, u • ((0 : ℝ), (0 : ℝ), if c then (-1 : ℝ) else 1) =
        ((0 : ℝ), (0 : ℝ), k * u) := fun u => by
      cases c <;> simp [k, outward]
    refine ⟨Δ, κ, γ, hκ, hγ0, fun u hu => ?_⟩
    obtain ⟨e, hq, ⟨d, v, hd, hder, hv, h, hh, hheight, -⟩, Γ, L, hΓ, hΓ₀, hL, hLw⟩ := hline u hu
    rw [ek] at e hΓ hΓ₀ hL
    obtain ⟨h₁, h₂⟩ := hLw (1, 0, 0) rfl
    exact ⟨e, hq, ⟨d, v, hd, hder, hv, h, hh, hheight⟩, Γ, L, hΓ, hΓ₀, hL, h₁,
      (h₂ _ hoe ho).1.trans hfirst⟩

/-- **The segment is short and flat**: the weight at the end is at most a quarter of its length and
the shift at most twice its root. -/
theorem rimSegment_bounds {x : RegionIndex g} {c right : Bool}
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hr : P.legLength ≤ 17 / 400) {Δ : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (hγ0 : γ 0 = 0)
    (hγ : ∀ s ∈ Ioc (-P.legLength) 0,
      P.straight ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, sideLeg x right) b
          (0, 0, s)) = rimPlace Δ (γ s) ∧
        (∃ q : stdSimplex ℝ (Fin 3), Δ ((γ s).1 ^ 2, (γ s).2.1) = referenceTriangle g N x q ∧
          q (sideCorners (regionAbove x) right).1 = (γ s).1 ^ 2) ∧
        ∃ d v, 0 < -(outward c * d) ∧ HasDerivAt γ (d, v) s ∧ |v.1| ≤ 2 * |d|)
    {s : ℝ} (hs : s ∈ Ioc (-P.legLength) 0) :
    (γ s).1 ^ 2 ≤ P.legLength / 4 ∧ |(γ s).2.1| ≤ 2 * |(γ s).1| ∧
      (s < 0 → 0 < outward c * (γ s).1) := by
  choose! d v hd hder hv using fun u hu => (hγ u hu).2.2
  have hmem : ∀ {u : ℝ}, u ∈ Ioc (-P.legLength) 0 → Icc u 0 ⊆ Ioc (-P.legLength) 0 :=
    fun hu t ht => ⟨hu.1.trans_le ht.1, ht.2⟩
  have habs : ∀ u ∈ Ioc (-P.legLength) 0, |d u| = -(outward c * d u) := fun u hu => by
    have := hd u hu
    rcases eq_or_ne c true with rfl | hc
    · simp [outward] at this ⊢
      linarith
    · simp [Bool.eq_false_iff.2 hc, outward] at this ⊢
      linarith
  have hd₁ : ∀ u ∈ Ioc (-P.legLength) 0, HasDerivAt (fun t => (γ t).1) (d u) u := fun u hu =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u (hder u hu)
  have hd₂ : ∀ u ∈ Ioc (-P.legLength) 0, HasDerivAt (fun t => (γ t).2.1) (v u).1 u := fun u hu =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u (hder u hu))
  -- the first coordinate grows towards the sheet, the shift follows
  have hmono : ∀ m : ℝ, |m| ≤ 1 → ∀ u ∈ Ioc (-P.legLength) 0,
      m * (γ u).2.1 ≤ outward c * (2 * (γ u).1) ∧
        MonotoneOn (fun t => m * (γ t).2.1 - outward c * (2 * (γ t).1)) (Icc u 0) := by
    intro m hm u hu
    have hM : MonotoneOn (fun t => m * (γ t).2.1 - outward c * (2 * (γ t).1)) (Icc u 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (((hder t (hmem hu ht)).continuousAt.snd.fst.const_mul m).sub
          ((((hder t (hmem hu ht)).continuousAt.fst).const_mul 2).const_mul
            (outward c))).continuousWithinAt)
        (fun t ht => (((hd₂ t (hmem hu (interior_subset ht))).const_mul m).sub
          (((hd₁ t (hmem hu (interior_subset ht))).const_mul 2).const_mul
            (outward c))).hasDerivWithinAt) fun t ht => ?_
      have ht' := hmem hu (interior_subset ht)
      have h₁ := abs_le.1 ((abs_mul m (v t).1).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) hm).trans (hv t ht')))
      rw [habs t ht'] at h₁
      linarith [h₁.1]
    refine ⟨?_, hM⟩
    have := hM ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2
    simp only [hγ0, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at this
    linarith
  have hsign : ∀ u ∈ Ioc (-P.legLength) 0, 0 ≤ outward c * (γ u).1 := fun u hu => by
    have := (hmono 0 (by simp) u hu).1
    linarith
  refine ⟨?_, ?_, fun hs0 => ?_⟩
  swap
  · have h₁ := (hmono 1 (by simp) s hs).1
    have h₂ := (hmono (-1) (by simp) s hs).1
    have e : |(γ s).1| = outward c * (γ s).1 := by
      rw [← abs_of_nonneg (hsign s hs), abs_mul, DualModel.abs_outward, one_mul]
    rw [e, abs_le]
    constructor <;> linarith
  swap
  · have hsm : StrictMonoOn (fun t => -(outward c * (γ t).1)) (Icc s 0) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun t ht => (((hder t (hmem hs ht)).continuousAt.fst).const_mul _).neg.continuousWithinAt)
        (fun t ht => ((hd₁ t (hmem hs (interior_subset ht))).const_mul
          _).neg.hasDerivWithinAt)
        fun t ht => hd t (hmem hs (interior_subset ht))
    have := hsm ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs0
    simp only [hγ0, Prod.fst_zero, mul_zero, neg_zero] at this
    linarith
  -- the weight at the start of the segment
  set r := P.legLength
  have hr0 : 0 < r := P.legLength_mem.1
  obtain ⟨-, qₛ, hfoot, hweights⟩ := sew_side_place hN x c right b
    (w := ((0 : ℝ), (0 : ℝ), -r)) (by
      simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, abs_neg, max_lt_iff,
        abs_of_pos hr0]
      exact ⟨by norm_num, by norm_num, by linarith⟩) (show -r ≤ 0 by linarith)
  rw [rimWeights_apply, mul_zero, add_zero, neg_neg, Prod.mk.injEq] at hweights
  obtain ⟨hqe, hqo⟩ := hweights
  choose! q hq hqe' using fun u hu => (hγ u hu).2.1
  set F := Filter.map q (𝓝[>] (-r))
  obtain ⟨q₀, hq₀⟩ := exists_clusterPt_of_compactSpace F
  -- its image is the place at the start
  have hlim : Tendsto (fun u => referenceTriangle g N x (q u)) (𝓝[>] (-r))
      (𝓝 (referenceTriangle g N x qₛ)) := by
    set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
    have hplane : Continuous fun p => plane (g := g) (e p).2 :=
      (show Continuous (plane (g := g)) by unfold plane; fun_prop).comp e.continuous.snd
    have hsew : ContinuousAt (fun u : ℝ => P.straight ((doubleCollar hδ hK).sew
        (layerTetrahedron hδ hK x c, sideLeg x right) b (0, 0, u))) (-r) := by
      refine P.straight.continuous.continuousAt.comp (((TetraSystem.continuousOn_sew hab
        ).continuousAt (isOpen_ball.mem_nhds ?_)).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt)
      simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, abs_neg,
        max_lt_iff, abs_of_pos hr0]
      exact ⟨by norm_num, by norm_num, by linarith⟩
    have h := ((hplane.continuousAt.comp hsew).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (-r))))
    simp only [comp_apply] at h
    rw [(P.straight_sew_side _ b hab ⟨by linarith, le_rfl⟩).self_of_nhds, hfoot,
      plane_sheet (referenceTriangle_profile_nonneg hN x qₛ hδ)] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show -r < 0 by linarith)] with u hu
    rw [comp_apply, (hγ u hu).1, rimPlace, SurfacePattern.cylinderDiffeomorph_level, hq u hu,
      plane_sheet (referenceTriangle_profile_nonneg hN x _ hδ)]
  have hcont : Continuous (referenceTriangle g N x) := by
    have := (δ x).continuous
    rwa [show ⇑(δ x) = referenceTriangle g N x from funext (hN x)] at this
  have himg : referenceTriangle g N x q₀ = referenceTriangle g N x qₛ :=
    eq_of_nhds_neBot ((hq₀.map hcont.continuousAt tendsto_map).mono hlim).neBot
  have hpos : ∀ l, 0 < (qₛ : stdSimplex ℝ (Fin 3)) l := fun l => by
    have hsum := pole_add_sideCorners (regionAbove x) right qₛ
    obtain ⟨-, -, -, -, huniq⟩ := sideCorners_spec (regionAbove x) right
    by_cases h₁ : l = (sideCorners (regionAbove x) right).1
    · rw [h₁, ← hqe]; linarith
    by_cases h₂ : l = poleIdx (regionAbove x)
    · rw [h₂]; linarith
    rw [huniq l h₁ h₂, ← hqo]
    linarith
  obtain ⟨-, rfl⟩ := hδ.eq_of_eq x x qₛ q₀ hpos (by rw [hN, hN, himg])
  -- the weight only grows towards the start
  have hclosed : IsClosed {p : stdSimplex ℝ (Fin 3) |
      (γ s).1 ^ 2 ≤ p (sideCorners (regionAbove x) right).1} :=
    isClosed_le continuous_const ((continuous_apply _).comp continuous_subtype_val)
  have hev : ∀ᶠ p in F, (γ s).1 ^ 2 ≤ p (sideCorners (regionAbove x) right).1 := by
    rw [eventually_map]
    filter_upwards [Ioo_mem_nhdsGT hs.1] with u hu
    have hu' : u ∈ Ioc (-r) 0 := ⟨hu.1, hu.2.le.trans hs.2⟩
    rw [hqe' u hu', ← sq_abs (γ s).1, ← sq_abs (γ u).1]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h := ((hmono 0 (by simp) u hu').2 ⟨le_rfl, hu'.2⟩ ⟨hu.2.le, hs.2⟩ hu.2.le)
    simp only [zero_mul, zero_sub] at h
    rw [show |(γ s).1| = outward c * (γ s).1 by
        rw [← abs_of_nonneg (hsign s hs), abs_mul, DualModel.abs_outward, one_mul],
      show |(γ u).1| = outward c * (γ u).1 by
        rw [← abs_of_nonneg (hsign u hu'), abs_mul, DualModel.abs_outward, one_mul]]
    linarith
  have := hclosed.closure_subset (hq₀.mem_closure_of_mem _ hev)
  simp only [mem_ofPred_eq] at this
  linarith

end LayerPosition

omit hN

/-- **The ends of the side legs at the rims are moved above one half**, for short ends. -/
theorem eventually_rimLeg_height (g : ℕ) :
    ∀ᶠ N in atTop, ∀ᶠ w₁ in 𝓝[<] (2 / 3 : ℝ), ∀ w₂ ∈ Ioo w₁ (2 / 3 : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
        (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks r₀ d σ : ℝ} (P : LayerPosition A N Ks ε η r₀)
        (S : LayerSeparation P d w₁ w₂ σ), 0 < d → d ≤ 1 / 100 →
      ∀ x c right, regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
        ∀ t ∈ Icc (19 / 20 : ℝ) 1,
          1 / 2 < S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∧
            S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t < 1 := by
  refine Eventually.of_forall fun N => Eventually.of_forall fun w₁ w₂ hw₂ =>
    Eventually.of_forall fun ε => ?_
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 17 / 400 ∧ η / 4 + √η < 2 / 3 - w₂ := by
    refine nhdsWithin_le_nhds ((eventually_lt_nhds (by norm_num)).and ?_)
    exact ((by fun_prop : Continuous fun η : ℝ => η / 4 + √η).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (by linarith [hw₂.2]))
  filter_upwards [hsmall] with η ⟨hη, hηw⟩
  intro δ hδ hK hN A Ks r₀ d σ P S hd hd' x c right hx t ht
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  obtain ⟨hr₀, hrη, -⟩ := P.legLength_mem
  have hr : P.legLength ≤ 17 / 400 := by linarith
  obtain ⟨x₁, c₁, hcell, -, -, hlayer⟩ :=
    doubleCollar_faces hδ hK _ (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (x₁, c₁)) (eq_layerTetrahedron_of_cell hδ hK hcell)
  obtain ⟨h₁, h₂, -, -⟩ := liftPosition_spec (!regionAbove x) (poleIdx (regionAbove x)) _
    (sideLeg_spec x right).1
  obtain ⟨b, hab, -⟩ := hlayer (sideLeg x right) h₁ h₂
  have hab' := hab
  rw [exists_rimMate hx hab] at hab'
  set s := 17 / 20 * (t - 1) with hs_def
  have hs : s ∈ Icc (-(17 / 400) : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) t =
      P.straight ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, sideLeg x right) b
        (0, 0, s)) := by
    rw [P.legPlace_eq_sew hab (by linarith [ht.1]) (by linarith [ht.2]), exists_rimMate hx hab]
    exact (P.map_sew_side hab' (s := s) (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)).self_of_nhds
  -- it is enough that the threshold is under the height
  suffices h : S.threshold (e (P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) t)).2 <
      (e (P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) t)).1 ∧
      ((e (P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) t)).1 : ℝ) < 1 by
    obtain ⟨h₁, h₂⟩ := S.moved_height_mem (z := P.legPlace _ t)
      ⟨(S.threshold_mem _).1.1.trans h.1, h.2⟩
    exact ⟨h₂ h.1, h₁.2⟩
  rw [hmap]
  rcases le_or_gt s (-P.legLength) with hle | hgt
  · rw [(P.straight_sew_side _ b hab ⟨hs.1, hle⟩).self_of_nhds]
    obtain ⟨hh, q, hfoot, hq⟩ := sew_side_place hN x c right b (w := ((0 : ℝ), (0 : ℝ), s)) (by
      simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff,
        abs_of_nonpos hs.2]
      exact ⟨by norm_num, by norm_num, by linarith [hs.1]⟩) hs.2
    rw [hh, hfoot, layerScreen_sideFace]
    have hW : ((1 - -s) • sideEnd (regionAbove x) right +
        (0 : ℝ) • sideEdge (regionAbove x) right).2.2 = (1 + s) / 12 := by
      simp [sideEnd]
      ring
    rw [hW]
    rw [rimWeights_apply, mul_zero, add_zero, Prod.mk.injEq] at hq
    have hθ := S.threshold_le (lift g c (referenceTriangle g N x q)) (regionAbove x) (by
      rw [cornerWeight_lift hN]
      linarith [pole_add_sideCorners (regionAbove x) right q, hq.1, hq.2, hs.1, hs.2])
    constructor <;> linarith [hs.1, hs.2]
  · obtain ⟨Δ, γ, hγ0, hγ⟩ := P.exists_rimSegment hx hab hr
    have hsr : s ∈ Ioc (-P.legLength) 0 := ⟨hgt, hs.2⟩
    obtain ⟨hb₁, hb₂, -⟩ := P.rimSegment_bounds hN hab hr (Δ := Δ) hγ0 (fun u hu => by
      obtain ⟨h₁, ⟨-, h₂⟩, -, d', v', -, h₄, h₅, h₆, -⟩ := hγ u ⟨hu.1, by linarith [hu.2]⟩
      exact ⟨h₁, h₂.self_of_nhds.imp fun q hq => ⟨hq.1, hq.2.1⟩, d', v', h₄, h₅, h₆⟩) hsr
    obtain ⟨hz, ⟨hband, hnear⟩, -⟩ := hγ s ⟨hgt, by linarith [hs.2]⟩
    obtain ⟨q, hq, hqe, hqo⟩ := hnear.self_of_nhds
    obtain ⟨hb₀, hb₁'⟩ := abs_lt.1 hband
    simp only at hz
    rw [hz, rimPlace, SurfacePattern.cylinderDiffeomorph_level]
    simp only [hq]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    have hroot : |(γ s).1| ≤ √(η / 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : 2 * √(η / 4) = √η := by
      rw [show η / 4 = η * (1 / 2) ^ 2 by ring, Real.sqrt_mul (by linarith),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [S.threshold_high (lift g (decide (0 ≤ (γ s).1)) (referenceTriangle g N x q))
      (regionAbove x) (by
        rw [cornerWeight_lift hN]
        linarith [pole_add_sideCorners (regionAbove x) right q, (abs_le.1 hb₂).2])]
    constructor
    · show 3 / 4 < 5 / 6 + (γ s).2.2
      linarith
    · show 5 / 6 + (γ s).2.2 < 1
      linarith

end FurtherProofs.Orbifold

end
