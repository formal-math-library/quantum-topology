/-
The pieces at the upper sites of the loop of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.InteriorPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Apex
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Drawing

/-!
# The pieces at the upper sites

At the top of the loop of a cap lies one coupon left upwards by three ribbons, at each of the
highest points one left downwards by two, all upright in the window.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_piece_apex`: these pieces.
-/

open CategoryTheory Set Metric RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar)

variable (ring : Bool)

/-- A plane square turned with the coordinates at a site. -/
theorem place_add_rise_smul_boxSquare (i : Fin 4) (L h s ζ : ℝ) (q : ℝ × ℝ) :
    place i + rise i • boxSquare L h s ζ q =
      place i + rise i • boxSquare L h s ζ (0, 0) +
        !₂[2 * L * (rise i * s) * q.1, 2 * h * (rise i * ζ) * q.2] := by
  rw [boxSquare_apply, boxSquare_apply]
  ext k
  fin_cases k <;> simp <;> ring

/-- Two rays of a site leave the rectangle at different places. -/
theorem injective_apexInv_slot {i : Fin 4} (hi : ring = true ∨ i ≠ 0) :
    Function.Injective fun j : Fin (size ring i) =>
      apexInv i (polar (centre i) (slotRadius ring i j) (rayAngle ring i j (slotRadius ring i j)))
          0 := by
  intro j j' e
  have e' : apexInv i
      (polar (centre i) (slotRadius ring i j) (rayAngle ring i j (slotRadius ring i j))) =
      apexInv i (polar (centre i) (slotRadius ring i j')
          (rayAngle ring i j' (slotRadius ring i j'))) := by
    ext k
    fin_cases k
    · exact e
    · exact ((apex_before ring hi ⟨(slotRadius_mem ring i j).1.le, le_rfl⟩).2.2 rfl).trans
        ((apex_before ring hi ⟨(slotRadius_mem ring i j').1.le, le_rfl⟩).2.2 rfl).symm
  have hp := (Function.LeftInverse.injective (apexMap_apexInv i)) e'
  have hd := congrArg (fun p => dist p (centre i)) hp
  simp only [Net.dist_polar, abs_of_pos (slotRadius_mem ring i _).1] at hd
  rw [← hd] at hp
  exact separated_rayAngle ring i _ (Ioo_subset_Icc_self (slotRadius_mem ring i j))
    (smul_right_injective Plane (slotRadius_mem ring i j).1.ne' (add_left_cancel hp))

/-- At its slot a ray leaves the rectangle upwards. -/
theorem derivWithin_apexInv_pos {i : Fin 4} (hi : ring = true ∨ i ≠ 0) (j : ℕ) :
    0 < derivWithin (fun ρ => apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)))
      (Icc 0 (discRadius ring i)) (slotRadius ring i j) 1 := by
  have hm := slotRadius_mem ring i j
  have hu : UniqueDiffWithinAt ℝ (Icc 0 (discRadius ring i)) (slotRadius ring i j) :=
    uniqueDiffOn_Icc (discRadius_mem ring i).1 _ (Ioo_subset_Icc_self hm)
  by_cases hj : IsExit ring i j
  · obtain ⟨-, hrise⟩ := slotRadius_exit ring hi hj
    have h : HasDerivAt (fun ρ => apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)))
        (!₂[0, 1] : Plane) (slotRadius ring i j) := by
      have h' := (((hasDerivAt_id' (slotRadius ring i j)).smul_const (!₂[0, 1] : Plane)))
      rw [one_smul] at h'
      refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)
      have hx : place i 0 = 0 := by rcases hj.1 with rfl | ⟨-, rfl⟩ <;> simp [place]
      simp only [apexInv_windowRay, windowRay_exit ring hj, hrise, one_smul]
      ext k
      fin_cases k <;> simp [hx]
    rw [h.hasDerivWithinAt.derivWithin hu]
    simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_windowRay ring hj (ρ := slotRadius ring i j)
    ⟨by linarith [hm.1], by linarith [hm.2, (discRadius_mem ring i).2]⟩
  have h : HasDerivAt (fun ρ => apexInv i (polar (centre i) ρ (rayAngle ring i j ρ)))
      (rise i • (c * raySign j) • loopVel (rayTime i j (slotRadius ring i j)))
          (slotRadius ring i j) :=
    (hd.sub_const (place i)).const_smul (rise i)
  rw [h.hasDerivWithinAt.derivWithin hu]
  have hpos := rise_loopVel_pos ring (i := i) (j := j) (d := slotWidth ring i j)
    ⟨(slotWidth_mem ring i j).1, (slotWidth_mem ring i j).2.le⟩
  rw [← two_arcsin_slotRadius ring hj] at hpos
  simp only [PiLp.smul_apply, smul_eq_mul, rayTime]
  calc (0 : ℝ) < c * (rise i *
        (raySign j *
          loopVel (vertexAngle i + raySign j * (2 * Real.arcsin (slotRadius ring i j / 4))) 1)) :=
        mul_pos hc hpos
    _ = _ := by ring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}
  {Ψ : Plane → Y.carrier} {G : Set Y.carrier}
  {e : OpenPartialHomeomorph Y.carrier (EuclideanHalfSpace 2)}

omit [RightRigidCategory C] in
/-- **The pieces at the upper sites**, and at the bottom round a circle. -/
theorem exists_piece_apex (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y.carrier)
    (hsrc : e.source = Ψ '' window ring)
    (hcoord : ∀ z ∈ window ring, e.extend (𝓡∂ 2) (Ψ z) = toDisc z)
    (c : BoundaryCollar Y.carrier)
    (hΨ : ∀ z ∈ window ring, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z)
    (hinj : InjOn Ψ (window ring))
    (hpos : ∀ z ∈ window ring, IsPositivePair Y.orientation (Ψ z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 1 1)))
    (hint : MapsTo Ψ (window ring) ((𝓡∂ 2).interior Y.carrier))
    (hpush : ∀ z ∈ window ring, c.push (Ψ z) = Ψ z)
    (hG : ∀ z ∈ window ring, Ψ z ∈ G ↔ z ∈ figure ring) {i : Fin 4}
    (hi : ring = true ∨ i ≠ 0) :
    ∃ P : Piece c G (disc ring he hsrc hcoord i).openPart ∅ (Ψ (place i))
        (disc ring he hsrc hcoord i) (fun j : Fin (size ring i) => rayAngle ring i j),
      P.a = (fun j : Fin (size ring i) => slotRadius ring i j) ∧
      (∀ j, P.out j = decide (i = 0 ∨ i = 1)) ∧
      (∀ d, ∀ q ∈ unitSquare,
        P.part.plaque d q = Ψ (place i + boxSquare (apexWidth i) (apexHeight i) 1 1 q)) ∧
      IsEmpty P.part.Inner := by
  set W := disc ring he hsrc hcoord i with hW
  obtain ⟨hL, hh, hLL, hhh⟩ := apex_pos i
  have hn : size ring i = if !decide (i = 0 ∨ i = 1) then 2 else 3 := by
    fin_cases i <;> cases ring <;> simp [size] at hi ⊢
  have hbefore : ∀ j : ℕ, ∀ ρ ∈ Icc 0 (slotRadius ring i j), _ := fun j ρ hρ =>
    apex_before ring hi (j := j) hρ
  obtain ⟨P, ha, hout, hplaque, hne⟩ := exists_piece_square c
    (isStar_disc ring he hsrc hcoord hinj hG i)
    (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := carrier_disc_subset ring he hsrc hcoord i hy
      exact hint hz)
    (!decide (i = 0 ∨ i = 1)) hn (contDiff_apexMap i) (contDiff_apexInv i) (apexInv_apexMap i)
    (apexMap_apexInv i) hL hh hLL hhh (mapsTo_apexMap ring hi)
    (a := fun j : Fin (size ring i) => slotRadius ring i j) (fun j => slotRadius_mem ring i j)
    (fun j => (hbefore j _ ⟨(slotRadius_mem ring i j).1.le, le_rfl⟩).1)
        (injective_apexInv_slot ring hi)
    (fun j => by
      ext k
      fin_cases k
      · rfl
      · exact (hbefore j _ ⟨(slotRadius_mem ring i j).1.le, le_rfl⟩).2.2 rfl)
    (fun j ρ hρ => ⟨(hbefore j ρ ⟨hρ.1, hρ.2.le⟩).1, (hbefore j ρ ⟨hρ.1, hρ.2.le⟩).2.1 hρ.2⟩)
    (fun j ρ hρ hmem => absurd (hmem.2)
      (not_le.2 (lt_of_lt_of_le (apex_after ring hi hρ) (le_abs_self _))))
    (fun j => derivWithin_apexInv_pos ring hi j)
  have hc : W.centrePt = Ψ (place i) := centrePt_disc ring he hsrc hcoord i
  have key : ∀ d, ∀ q ∈ unitSquare,
      P.part.plaque d q = Ψ (place i + boxSquare (apexWidth i) (apexHeight i) 1 1 q) := by
    intro d
    obtain ⟨s, hs, hq⟩ := hplaque d
    set ζ := outward (!(!decide (i = 0 ∨ i = 1))) with hζ
    have hζa : |ζ| = 1 := by rw [hζ]; cases decide (i = 0 ∨ i = 1) <;> simp [outward]
    set o : Plane := place i + rise i • boxSquare (apexWidth i) (apexHeight i) s ζ (0, 0)
    set l := 2 * apexWidth i * (rise i * s)
    set h := 2 * apexHeight i * (rise i * ζ)
    have himg := (image_boxSquare hs hζa hL hh).1
    have hpt : ∀ q ∈ unitSquare,
        o + !₂[l * q.1, h * q.2] ∈ window ring ∧ P.part.plaque d q = Ψ (o + !₂[l * q.1, h * q.2])
            := by
      intro q hq'
      have hb : boxSquare (apexWidth i) (apexHeight i) s ζ q ∈
          Net.box (apexWidth' i) (apexHeight' i) := by
        have := himg.le (mem_image_of_mem _ hq')
        exact ⟨this.1.trans hLL.le, this.2.trans hhh.le⟩
      have hd : dist (apexMap i (boxSquare (apexWidth i) (apexHeight i) s ζ q)) (centre i) ≤
          discRadius ring i := (mem_ball.1 (mapsTo_apexMap ring hi hb)).le
      rw [← place_add_rise_smul_boxSquare]
      have hbx := fromDisc_mem_window ring hd
      rw [apexMap, fromDisc_toDisc] at hbx
      refine ⟨hbx, (hq q hq').trans ?_⟩
      rw [coord_symm_disc ring he hsrc hcoord hd, apexMap, fromDisc_toDisc, hpush _ hbx]
    suffices hlh : 0 < l * h by
      have hζr : rise i * ζ = 1 := by fin_cases i <;> simp [rise, hζ, outward]
      have hsr : rise i * s = 1 := by
        rcases (abs_eq one_pos.le).1 (show |rise i * s| = 1 by
          rw [abs_mul, hs, mul_one]; fin_cases i <;> simp [rise]) with e | e
        · exact e
        · simp only [l, h, hζr, e] at hlh
          nlinarith
      intro q hq'
      rw [(hpt q hq').2, ← place_add_rise_smul_boxSquare]
      congr 2
      simp only [boxSquare_apply]
      ext k
      fin_cases k <;> simp
      · linear_combination (apexWidth i * (2 * q.1 - 1)) * hsr
      · linear_combination (apexHeight i * (2 * q.2 - 1)) * hζr
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
    have hA : ∀ q, o + !₂[l * q.1, h * q.2] = affineSquare o !₂[l, 0] !₂[0, h] q := fun q => by
      ext k
      fin_cases k <;> simp [affineSquare, mul_comm]
    set V : Set Plane := {z | |z 0 - place i 0| < apexWidth' i ∧
      |z 1 - place i 1| < apexHeight' i} with hV
    have hVe : V = (fun z : Plane => z 0 - place i 0) ⁻¹' Ioo (-apexWidth' i) (apexWidth' i) ∩
        (fun z : Plane => z 1 - place i 1) ⁻¹' Ioo (-apexHeight' i) (apexHeight' i) := by
      ext z
      simp [hV, abs_lt]
    have hVo : IsOpen V := hVe ▸ (isOpen_Ioo.preimage (by fun_prop)).inter
      (isOpen_Ioo.preimage (by fun_prop))
    have hVc : Convex ℝ V := by
      have e : V = (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap ⁻¹'
            ball (place i 0) (apexWidth' i) ∩
          (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap ⁻¹'
            ball (place i 1) (apexHeight' i) := by
        ext z
        simp [hV, Real.dist_eq]
      exact e ▸ ((convex_ball _ _).linear_preimage _).inter ((convex_ball _ _).linear_preimage _)
    have hVw : V ⊆ window ring := fun z hz => by
      have h1 : |rise i| = 1 := by fin_cases i <;> simp [rise]
      have hb : rise i • (z - place i) ∈ Net.box (apexWidth' i) (apexHeight' i) := by
        constructor <;> simp [abs_mul, h1] <;> linarith [hz.1, hz.2]
      have hm := fromDisc_mem_window ring (mem_ball.1 (mapsTo_apexMap ring hi hb)).le
      rwa [apexMap, fromDisc_toDisc, smul_smul, rise_mul_self, one_smul, add_sub_cancel] at hm
    have hVne : V.Nonempty := ⟨place i, by
      obtain ⟨_, _, _, _⟩ := apex_pos i
      constructor <;> simp <;> linarith⟩
    have hD := isDrawingMap_window hVo hVc hVne (fun z hz => hΨ z (hVw hz)) (hinj.mono hVw)
    have hmaps : MapsTo (affineSquare o !₂[l, 0] !₂[0, h]) unitSquare V := fun q hq' => by
      rw [← hA q, ← place_add_rise_smul_boxSquare]
      have := himg.le (mem_image_of_mem _ hq')
      have h1 : |rise i| = 1 := by fin_cases i <;> simp [rise]
      constructor <;> simp [abs_mul, h1] <;> linarith [this.1, this.2]
    have hp := P.part.plaque_positive d _ h00
    have hsd : ∀ v, squareDeriv (P.part.plaque d) (0, 0) v =
        squareDeriv (Ψ ∘ affineSquare o !₂[l, 0] !₂[0, h]) (0, 0) v := fun v => by
      unfold squareDeriv
      rw [mfderivWithin_congr (fun q hq' => (hpt q hq').2.trans (congrArg Ψ (hA q)))
        ((hpt _ h00).2.trans (congrArg Ψ (hA _)))]
      rfl
    rw [hsd, hsd, hD.squareDeriv_affineSquare hmaps h00, hD.squareDeriv_affineSquare hmaps h00,
      (hpt _ h00).2.trans (congrArg Ψ (hA _))] at hp
    simp only [one_smul, zero_smul, add_zero, zero_add] at hp
    set z := affineSquare o !₂[l, 0] !₂[0, h] (0, 0)
    obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair Y.orientation (Ψ z)
    have hp' : 0 < σ * area (drawDeriv Ψ V z !₂[l, 0]) (drawDeriv Ψ V z !₂[0, h]) :=
      (hσ _ _).1 hp
    have hone : 0 < σ * area (drawDeriv Ψ V z (EuclideanSpace.single 0 1))
        (drawDeriv Ψ V z (EuclideanSpace.single 1 1)) := by
      rw [show drawDeriv Ψ V z = mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z from
        mfderivWithin_of_isOpen hVo (hmaps h00)]
      exact (hσ _ _).1 (hpos z (hVw (hmaps h00)))
    rw [area_eq_mul_area, ← mul_assoc] at hp'
    have := (mul_pos_iff_of_pos_left hone).1 hp'
    simpa [area] using this
  have hout' : ∀ j, P.out j = decide (i = 0 ∨ i = 1) := fun j => (hout j).trans (by simp)
  clear hplaque hout
  revert P
  rw [hc]
  exact fun P ha hne key hout' => ⟨P, ha, hout', key, hne⟩

end DefectTQFT.FRS.CapPiece

end
