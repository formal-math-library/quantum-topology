/-
Curves with two chords on a bordered diagram of genus two.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.BorderedFloer.DiscCurves
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.GenusTwo.Triangles
import Canon.Lemmas.RiemannSurface.NonvanishingDisc

/-!
# Curves with two chords

On the diagram of genus two, two triangles on a sheet are an embedded curve with two chords at the
same height.  The chords may be abutting or linked.

## Main results

* `BorderedFloer.GenusTwo.nonempty_moduliSpace_abutting`: a curve with two abutting chords.
* `BorderedFloer.GenusTwo.nonempty_moduliSpace_linked`: a curve with two linked chords.
-/

open Set Complex

noncomputable section

namespace BorderedFloer.GenusTwo

open Canon.Models DiscCurves

/-- **Two triangles** that do not meet are a curve. -/
theorem nonempty_moduliSpace {l l' : Fin 2 → Fin 4} (hl : Function.Injective l)
    (hl' : Function.Injective l') (hb : ∀ j, IsBetween j (l j)) (hb' : ∀ j, IsBetween j (l' j))
    (hlt : ∀ j, l j < l' j)
    (hne : ∀ z : ℂ, ‖z‖ < 1 → triangleMap (im_conj_cross_mul (hb 0) (hb' 0) (hlt 0)) z ≠
      triangleMap (im_conj_cross_mul (hb 1) (hb' 1) (hlt 1)) z) :
    ∃ n, (diagram.moduliSpace (structureFamily diagram) (generator hl hb) (generator hl' hb') n
      [{(Fin.castAdd 4 (l 0), Fin.castAdd 4 (l' 0)),
        (Fin.castAdd 4 (l 1), Fin.castAdd 4 (l' 1))}]).Nonempty := by
  have : IsEmpty (Fin diagram.alphaCount) := inferInstanceAs (IsEmpty (Fin 0))
  have : Nonempty (Fin diagram.genus) := inferInstanceAs (Nonempty (Fin 2))
  have key := isEmbeddedCurve_discs (H := diagram) (x := generator hl hb) (y := generator hl' hb')
    (c := fun j : Fin 2 => (Fin.castAdd 4 (l j), Fin.castAdd 4 (l' j)))
    (u := fun j : Fin 2 => triangle (im_conj_cross_mul (hb j) (hb' j) (hlt j)))
    (fun j => continuous_triangle _ (cross_mem_disc (hb j)) (cross_mem_disc (hb' j)))
    (fun j c z hz => mdifferentiableAt_triangle _ (cross_mem_disc (hb j)) (cross_mem_disc (hb' j)) c
      hz)
    (congrArg range (funext fun j => congrArg sheet (triangleMap_spec _).2.2.2.2.2.2.2.1.symm))
    (congrArg range (funext fun j => congrArg sheet (triangleMap_spec _).2.2.2.2.2.2.2.2.2.symm))
    (fun j q hq hy => by
      rw [matching_castAdd, matching_castAdd]
      exact (triangle_boundary (hb j) (hb' j) (hlt j) hq).1 hy)
    (fun j q hq => (triangle_boundary (hb j) (hb' j) (hlt j) hq).2)
    (fun j q => (triangle_eq_puncture_iff _).trans
      (CayleyDisc.val_injective.eq_iff (b := TriangleCurve.vertex)))
    (fun j => hasChord_triangle (hb j) (hb' j) (hlt j) rfl)
    (fun i j e => hl ((matching_castAdd _).symm.trans (e.trans (matching_castAdd _))))
    (fun i j e => hl' ((matching_castAdd _).symm.trans (e.trans (matching_castAdd _))))
    (fun j => triangle_notMem_baseRegion (hb j) (hb' j) (hlt j))
    (fun i j q hij hq => sheet_injective.ne (by
      replace hij : (i : Fin 2) ≠ j := hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hne _ hq, (hne _ hq).symm, absurd rfl hij]))
  have := key.source.1
  have := key.source.2
  obtain ⟨V, hV, hJ⟩ := structureFamily_mem (H := diagram)
  obtain ⟨n, hn, -⟩ := CurveLocalDegree.exists_isDomain hJ (Strips.isSimpleCurve_of_isCurve key)
  obtain ⟨m, hm, -⟩ := key.exists_mem structureFamily_mem hn
  have e : ({(Fin.castAdd 4 (l 0), Fin.castAdd 4 (l' 0)),
      (Fin.castAdd 4 (l 1), Fin.castAdd 4 (l' 1))} : Finset (Fin (4 * 2) × Fin (4 * 2))) =
        Finset.univ.image fun j : Fin 2 => (Fin.castAdd 4 (l j), Fin.castAdd 4 (l' j)) := by
    ext
    simp [Fin.exists_fin_two, eq_comm]
  exact ⟨n, m, e ▸ hm⟩

theorem cross_im (j : Fin 2) (i : Fin 4) : (cross j i).im =
    1 / (1 - mark (betaEnds j).1 * mark (betaEnds j).2 +
      mark i.castSucc * (mark (betaEnds j).1 + mark (betaEnds j).2)) := by
  rw [cross, div_ofReal_im]
  simp

theorem cross_re (j : Fin 2) (i : Fin 4) :
    (cross j i).re = mark i.castSucc * (cross j i).im := by
  rw [cross, div_ofReal_re, div_ofReal_im]
  simp [div_eq_mul_inv]

/-- The points of the segment from zero to a crossing. -/
theorem of_mem_segment {j : Fin 2} {i : Fin 4} (h : IsBetween j i) {w : ℂ}
    (hw : w ∈ segment ℝ 0 (cross j i)) : 0 ≤ w.im ∧ w.re = mark i.castSucc * w.im := by
  obtain ⟨s, t, hs, ht, -, rfl⟩ := hw
  simp only [smul_zero, zero_add, real_smul, re_ofReal_mul, im_ofReal_mul, cross_re]
  exact ⟨mul_nonneg ht (cross_im_pos h).le, mul_left_comm _ _ _⟩

/-- **A curve with two abutting chords.** -/
theorem nonempty_moduliSpace_abutting : ∃ J x y n, ∃ a b c : Fin (4 * 2), a < b ∧ b < c ∧
    (diagram.moduliSpace J x y n [{(a, b), (b, c)}]).Nonempty := by
  have hb : ∀ j, IsBetween j (![0, 1] j) := fun j => by
    fin_cases j <;> exact ⟨by decide, by decide⟩
  have hb' : ∀ j, IsBetween j (![1, 2] j) := fun j => by
    fin_cases j <;> exact ⟨by decide, by decide⟩
  have hlt : ∀ j, (![0, 1] : Fin 2 → Fin 4) j < ![1, 2] j := by decide
  have hne : ∀ z : ℂ, ‖z‖ < 1 → triangleMap (im_conj_cross_mul (hb 0) (hb' 0) (hlt 0)) z ≠
      triangleMap (im_conj_cross_mul (hb 1) (hb' 1) (hlt 1)) z := fun z hz e => by
    -- the triangles lie on the two sides of a ray
    obtain ⟨s, t, hs, ht, -, e₀⟩ := (triangleMap_spec (im_conj_cross_mul (hb 0) (hb' 0)
      (hlt 0))).2.2.2.1.le (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
    obtain ⟨s', t', hs', ht', -, e₁⟩ := (triangleMap_spec (im_conj_cross_mul (hb 1) (hb' 1)
      (hlt 1))).2.2.2.1.le (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
    rw [e₀, e₁] at e
    have hre := congrArg re e
    have him := congrArg im e
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, cross_re] at hre him
    replace hre : s * (mark 0 * (cross 0 0).im) + t * (mark 1 * (cross 0 1).im) =
      s' * (mark 1 * (cross 1 1).im) + t' * (mark 2 * (cross 1 2).im) := hre
    replace him : s * (cross 0 0).im + t * (cross 0 1).im =
      s' * (cross 1 1).im + t' * (cross 1 2).im := him
    have h0 : 0 < s * (cross 0 0).im := mul_pos hs (cross_im_pos (hb 0))
    have h1 : 0 < t' * (cross 1 2).im := mul_pos ht' (cross_im_pos (hb' 1))
    obtain ⟨m0, m1, m2, -⟩ := mark_eq
    rw [m0, m1, m2] at hre
    linarith
  obtain ⟨n, hn⟩ := nonempty_moduliSpace (by decide) (by decide) hb hb' hlt hne
  exact ⟨_, _, _, n, 0, 1, 2, by decide, by decide, hn⟩

/-- **A curve with two linked chords.** -/
theorem nonempty_moduliSpace_linked : ∃ J x y n, ∃ a b c d : Fin (4 * 2), a < b ∧ b < c ∧ c < d ∧
    (diagram.moduliSpace J x y n [{(a, c), (b, d)}]).Nonempty := by
  have hb : ∀ j, IsBetween j (![0, 1] j) := fun j => by
    fin_cases j <;> exact ⟨by decide, by decide⟩
  have hb' : ∀ j, IsBetween j (![2, 3] j) := fun j => by
    fin_cases j <;> exact ⟨by decide, by decide⟩
  have hlt : ∀ j, (![0, 1] : Fin 2 → Fin 4) j < ![2, 3] j := by decide
  have hne : ∀ z : ℂ, ‖z‖ < 1 → triangleMap (im_conj_cross_mul (hb 0) (hb' 0) (hlt 0)) z ≠
      triangleMap (im_conj_cross_mul (hb 1) (hb' 1) (hlt 1)) z := fun z hz => by
    set h₀ := im_conj_cross_mul (hb 0) (hb' 0) (hlt 0)
    set h₁ := im_conj_cross_mul (hb 1) (hb' 1) (hlt 1)
    obtain ⟨c0, -, d0, -, -, u0, l0, v0, -⟩ := triangleMap_spec h₀
    obtain ⟨c1, -, d1, -, -, u1, l1, v1, -⟩ := triangleMap_spec h₁
    obtain ⟨m0, m1, m2, m3, m4⟩ := mark_eq
    have p00 : 0 < (cross 0 0).im := cross_im_pos (hb 0)
    have p02 : 0 < (cross 0 2).im := cross_im_pos (hb' 0)
    have p11 : 0 < (cross 1 1).im := cross_im_pos (hb 1)
    have p13 : 0 < (cross 1 3).im := cross_im_pos (hb' 1)
    refine (sub_ne_zero.1 (RiemannSurface.ne_zero_of_boundary (c1.sub c0) (d1.sub d0)
      (e := -cross 0 2) ?_ (fun w hw r hr e => ?_) ⟨1, by simp, ?_⟩ hz)).symm
    · exact neg_ne_zero.2 fun h => p02.ne' (by rw [h, zero_im])
    · have hre := congrArg re e
      have him := congrArg im e
      simp only [Pi.sub_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, neg_re, neg_im,
        cross_re] at hre him
      replace hre : (triangleMap h₁ w).re - (triangleMap h₀ w).re =
        r * -(mark 2 * (cross 0 2).im) := hre
      have hr2 := mul_pos hr p02
      rcases le_total 0 w.im with hy | hy
      · rcases le_total 0 w.re with hx | hx
        · have e0 : (triangleMap h₀ w).re = mark 0 * (triangleMap h₀ w).im :=
            (of_mem_segment (hb 0) ((u0 w hw hy).1 hx)).2
          obtain ⟨e1, e2⟩ := of_mem_segment (hb 1) ((u1 w hw hy).1 hx)
          replace e2 : (triangleMap h₁ w).re = mark 1 * (triangleMap h₁ w).im := e2
          rw [e0, e2, m0, m1, m2] at hre
          linarith
        · have e0 : (triangleMap h₀ w).re = mark 2 * (triangleMap h₀ w).im :=
            (of_mem_segment (hb' 0) ((u0 w hw hy).2 hx)).2
          have e1 : (triangleMap h₁ w).re = mark 3 * (triangleMap h₁ w).im :=
            (of_mem_segment (hb' 1) ((u1 w hw hy).2 hx)).2
          rw [e0, e1, m2, m3] at hre
          have e2 : (triangleMap h₁ w).im = 0 := by linarith
          have e3 : triangleMap h₁ w = 0 := Complex.ext (by rw [e1, e2, mul_zero, zero_re]) e2
          rw [(triangleMap_eq_zero_iff h₀ hw.le).2 ((triangleMap_eq_zero_iff h₁ hw.le).1 e3), e3]
            at him
          simp only [zero_im, sub_zero] at him
          linarith
      · obtain ⟨s, t, hs, ht, hst, e0⟩ := l0 w hw hy
        obtain ⟨s', t', hs', ht', hst', e1⟩ := l1 w hw hy
        have i00 : (cross 0 0).im = 1 := (cross_im 0 0).trans (by
          show 1 / (1 - mark 0 * mark 4 + mark 0 * (mark 0 + mark 4)) = 1
          rw [m0, m4]; norm_num)
        have i02 : (cross 0 2).im = 4 / 29 := (cross_im 0 2).trans (by
          show 1 / (1 - mark 0 * mark 4 + mark 2 * (mark 0 + mark 4)) = 4 / 29
          rw [m0, m2, m4]; norm_num)
        have i11 : (cross 1 1).im = 625 / 626 := (cross_im 1 1).trans (by
          show 1 / (1 - mark 1 * mark 3 + mark 1 * (mark 1 + mark 3)) = 625 / 626
          rw [m1, m3]; norm_num)
        have i13 : (cross 1 3).im = 1 / 17 := (cross_im 1 3).trans (by
          show 1 / (1 - mark 1 * mark 3 + mark 3 * (mark 1 + mark 3)) = 1 / 17
          rw [m1, m3]; norm_num)
        have a0 := congrArg re e0
        have b0 := congrArg im e0
        have a1 := congrArg re e1
        have b1 := congrArg im e1
        simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, cross_re] at a0 b0 a1 b1
        replace a0 : s * (mark 0 * (cross 0 0).im) + t * (mark 2 * (cross 0 2).im) =
          (triangleMap h₀ w).re := a0
        replace b0 : s * (cross 0 0).im + t * (cross 0 2).im = (triangleMap h₀ w).im := b0
        replace a1 : s' * (mark 1 * (cross 1 1).im) + t' * (mark 3 * (cross 1 3).im) =
          (triangleMap h₁ w).re := a1
        replace b1 : s' * (cross 1 1).im + t' * (cross 1 3).im = (triangleMap h₁ w).im := b1
        rw [← a0, ← a1, m0, m1, m2, m3, i00, i02, i11, i13] at hre
        rw [← b0, ← b1, i00, i02, i11, i13] at him
        linarith
    · rw [Pi.sub_apply, v1, v0]
      intro h
      have hre := congrArg re h
      rw [sub_re, cross_re, cross_re, zero_re] at hre
      replace hre : mark 1 * (cross 1 1).im - mark 0 * (cross 0 0).im = 0 := hre
      rw [m0, m1] at hre
      linarith
  obtain ⟨n, hn⟩ := nonempty_moduliSpace (by decide) (by decide) hb hb' hlt hne
  exact ⟨_, _, _, n, 0, 1, 2, 3, by decide, by decide, by decide, hn⟩

end BorderedFloer.GenusTwo

end
