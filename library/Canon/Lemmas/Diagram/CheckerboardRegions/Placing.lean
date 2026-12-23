/-
Drawing a code with the colours of a given checkerboard colouring.
-/
import Canon.Lemmas.BarNatan.Realization.Redraw
import Canon.Lemmas.Diagram.CheckerboardRegions.Connected
import Canon.Lemmas.Diagram.LinkOfCode

/-!
# Every checkerboard colouring of a code can be drawn

The pieces of a plane diagram can be moved into small discs about different points of a line, such
that a chosen side of each piece becomes its outside: this is done by inversions at points next to
these sides.  The chosen sides then lie in one region.  So a code has a drawing for which a given
checkerboard colouring gives the colours at the corners.

## Main results

* `Diagram.exists_isConformal_inversion`: the inversions.
* `Diagram.PD.IsMarking.exists_isCornerColouring`: a drawing with given colours.
* `Diagram.PD.isCheckerboardColouring_iff_exists_planeDiagram`: **the checkerboard colourings of a
  code are those of the drawn diagrams with this code**.
-/

open Set Filter ComplexCurve AdditionalLemmas Diagram.RawPD.ComplexDrawing
open scoped Topology

noncomputable section

namespace Diagram

variable {k : ℕ} {D : PlaneDiagram k} {rep : Fin k → ℕ} {p u : ℕ → ℂ}

/-- **The pieces of a plane diagram can be moved apart**: into small discs about different points of
the real axis, each by an inversion at a given point off the diagram. -/
theorem exists_isConformal_inversion (hrep : ∀ i j s t, D i s = D j t → rep i = rep j)
    (hp : ∀ n i t, planeToComplex (D i t) ≠ p n) (hu : ∀ n, u n ≠ 0) :
    ∃ s > (0 : ℝ), (∀ i t, ‖s * u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹‖ ≤ 1 / 4) ∧
      IsConformal D (fun i z => rep i + s * u (rep i) * (z - p (rep i))⁻¹)
        fun i t => -(s * u (rep i) * ((planeToComplex (D i t) - p (rep i)) ^ 2)⁻¹) := by
  have hne : ∀ i t, planeToComplex (D i t) - p (rep i) ≠ 0 := fun i t => sub_ne_zero.2 (hp _ _ _)
  have hbdd : ∀ i, ∃ M, ∀ t, ‖u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹‖ ≤ M := fun i => by
    have h1 : Function.Periodic (fun t => u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹)
        (2 * Real.pi) := fun t => by simp only [D.periodic i t]
    have h2 : Continuous fun t => u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹ :=
      continuous_const.mul (((planeToComplex.continuous.comp (D.contDiff i).continuous).sub
        continuous_const).inv₀ (hne i))
    obtain ⟨M, hM⟩ := (h1.isBounded_of_continuous (by positivity) h2).exists_norm_le
    exact ⟨M, fun t => hM _ ⟨t, rfl⟩⟩
  choose M hM using hbdd
  set S := 1 + ∑ i, |M i|
  have hS : 0 < S := by positivity
  have hs : (0 : ℝ) < (4 * S)⁻¹ := by positivity
  have hs0 : (((4 * S)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hdisc : ∀ i t, ‖((4 * S)⁻¹ : ℝ) * u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹‖ ≤
      1 / 4 := fun i t => by
    have h1 : M i ≤ S := (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (M j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ (by positivity)]
    linarith [hM i t]
  refine ⟨_, hs, hdisc, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i j s t => ?_,
    fun i j s t e => ?_⟩
  · exact contDiffAt_const.add (contDiffAt_const.mul
      ((contDiffAt_id.sub contDiffAt_const).inv (hne i t)))
  · have h1 := ((((hasDerivAt_id (planeToComplex (D i t))).sub_const (p (rep i))).inv
      (hne i t)).const_mul (((4 * S)⁻¹ : ℝ) * u (rep i))).const_add (rep i : ℂ)
    refine h1.congr_deriv ?_
    simp only [id]
    ring
  · exact neg_ne_zero.2
      (mul_ne_zero (mul_ne_zero hs0 (hu _)) (inv_ne_zero (pow_ne_zero 2 (hne i t))))
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · have hij : rep i = rep j := by
        have h1 : ((rep i : ℂ) - rep j) = ((4 * S)⁻¹ : ℝ) * u (rep j) *
            (planeToComplex (D j t) - p (rep j))⁻¹ - ((4 * S)⁻¹ : ℝ) * u (rep i) *
              (planeToComplex (D i s) - p (rep i))⁻¹ := by linear_combination e
        have h2 : ‖((rep i : ℂ) - rep j)‖ < 1 := by
          rw [h1]
          refine (norm_sub_le _ _).trans_lt ?_
          linarith [hdisc i s, hdisc j t]
        have h3 : ((rep i : ℂ) - rep j) = (((rep i : ℤ) - (rep j : ℤ) : ℤ) : ℂ) := by push_cast; rfl
        rw [h3, Complex.norm_intCast, ← Int.cast_abs] at h2
        have h4 : |(rep i : ℤ) - (rep j : ℤ)| < 1 := by exact_mod_cast h2
        rw [Int.abs_lt_one_iff] at h4
        omega
      simp only [hij] at e
      rw [add_right_inj, mul_right_inj' (mul_ne_zero hs0 (hu _)), inv_inj, sub_left_inj] at e
      exact planeToComplex_injective e
    · simp only [hrep i j s t e, e]
  · simp only [hrep i j s t e, e]

/-- A preconnected set off a plane diagram has one colour. -/
theorem PlaneDiagram.IsCheckerboardColouring.eq_of_isPreconnected
    {f : EuclideanSpace ℝ (Fin 2) → Bool} (hf : D.IsCheckerboardColouring f)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsPreconnected S) (hD : ∀ i t, D i t ∉ S)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) (hy : y ∈ S) : f y = f x := by
  have hsub : S ⊆ (⋃ i, range (D i))ᶜ := fun z hz hz' => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz'
    exact hD i t hz
  exact hf.1 x y (hS.subset_connectedComponentIn hx hsub hy)

namespace PD

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- There is a point on the right of the arc of a dart that is joined to the arc by a segment off
the diagram. -/
theorem IsMarking.exists_rightPoint_ne (h : P.IsMarking o D comp par) (d : P.Dart) :
    ∃ a > 0, (∀ t ∈ Ioc 0 a, D (comp d) (par d + o.toRaw.sgn d * t) ∉ D.crossings) ∧
      ∃ ρ > 0, ∀ r ∈ Ioc 0 ρ, ∀ i t, D i t ≠ rightPoint o D comp par d a r := by
  obtain ⟨A, hc, hv, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  obtain ⟨q, hq⟩ := A.exists_isRightOf d
  have hmid := half_lt_self (A.len_pos d)
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_rightPoint_mem hc hv hq ⟨half_pos (A.len_pos d), hmid⟩)
  have hρ' : (0 : ℝ) < ρ := hρ
  refine ⟨A.len d / 2, half_pos (A.len_pos d), fun t ht => notMem_crossings_arc hc
    ⟨ht.1, ht.2.trans_lt hmid⟩, ρ / 2, half_pos hρ', fun r hr i t e => ?_⟩
  exact connectedComponentIn_subset _ _ (hsub ⟨hr.1, hr.2.trans_lt (half_lt_self hρ')⟩)
    ⟨i, t, (hc i t).trans (congrArg planeToComplex e)⟩

/-- **The side at which a piece is inverted lies in the outer region**: after the inversion the
points on the right of the arc have the colour of the upper half plane. -/
theorem apply_rightPoint_movedDiagram {s : ℝ} (hs : 0 < s)
    (hdisc : ∀ i t, ‖s * u (rep i) * (planeToComplex (D i t) - p (rep i))⁻¹‖ ≤ 1 / 4)
    (hconf : IsConformal D (fun i z => rep i + s * u (rep i) * (z - p (rep i))⁻¹)
      fun i t => -(s * u (rep i) * ((planeToComplex (D i t) - p (rep i)) ^ 2)⁻¹))
    (hp : ∀ n i t, planeToComplex (D i t) ≠ p n) {d : P.Dart} {a ρ : ℝ} (hρ : 0 < ρ)
    (hseg : ∀ r ∈ Ioc 0 ρ, ∀ i t, D i t ≠ rightPoint o D comp par d a r)
    (hpd : p (rep (comp d)) = planeToComplex (rightPoint o D comp par d a ρ))
    (hud : u (rep (comp d)) = -(ρ * (o.toRaw.sgn d *
      planeToComplex (deriv (D (comp d)) (par d + o.toRaw.sgn d * a)))))
    {f : EuclideanSpace ℝ (Fin 2) → Bool} (hf : (movedDiagram D hconf).IsCheckerboardColouring f)
    {r : ℝ} (hr : 0 < r) :
    f (rightPoint o (movedDiagram D hconf) comp par d a r) = f !₂[0, 1] := by
  rw [planeToComplex_rightPoint] at hpd
  set D' := movedDiagram D hconf
  set n := rep (comp d) with hn
  set x := planeToComplex (D (comp d) (par d + o.toRaw.sgn d * a)) with hx
  set v := planeToComplex (deriv (D (comp d)) (par d + o.toRaw.sgn d * a)) with hv
  set g := (o.toRaw.sgn d : ℂ) * v with hg
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hg0 : g ≠ 0 := mul_ne_zero (by rcases o.toRaw.sgn_eq_or d with e | e <;> simp [e])
    fun e => D.deriv_ne_zero _ _ (planeToComplex_injective (e.trans (map_zero _).symm))
  -- the points next to the moved arc lie on a ray
  have hpt : planeToComplex (rightPoint o D' comp par d a r) =
      n + (s * (1 + r / ρ) : ℝ) * Complex.I := by
    have h1 : planeToComplex (D' (comp d) (par d + o.toRaw.sgn d * a)) =
        n + s * u n * (x - p n)⁻¹ := planeToComplex_movedDiagram _ _ _ _
    have h2 : planeToComplex (deriv (D' (comp d)) (par d + o.toRaw.sgn d * a)) =
        -(s * u n * ((x - p n) ^ 2)⁻¹) * v :=
      (congrArg planeToComplex (hconf.deriv_complexToPlane _ _)).trans
        (planeToComplex_complexToPlane _)
    have h3 : (o.toRaw.sgn d : ℂ) * (-(s * u n * ((x - p n) ^ 2)⁻¹) * v) =
        -(s * u n * ((x - p n) ^ 2)⁻¹) * g := by rw [hg]; ring
    have h4 : x - p n = ρ * (Complex.I * g) := by rw [hpd]; ring
    rw [planeToComplex_rightPoint, h1, h2, h3, h4, hud]
    push_cast
    field_simp
    linear_combination -(s * (ρ + r) : ℂ) * Complex.I_sq
  have hmoved : ∀ j t, ∃ w : ℂ, ‖w‖ ≤ 1 / 4 ∧ planeToComplex (D' j t) = rep j + w ∧
      w = s * u (rep j) * (planeToComplex (D j t) - p (rep j))⁻¹ := fun j t =>
    ⟨_, hdisc j t, planeToComplex_movedDiagram _ _ _ _, rfl⟩
  -- the ray misses the moved curves
  have hray : ∀ j t, D' j t ∉ {y : EuclideanSpace ℝ (Fin 2) | y 0 = n ∧ s < y 1} := by
    rintro j t ⟨h0, h1⟩
    obtain ⟨w, hw, e, hwu⟩ := hmoved j t
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp only [planeToComplex_re, planeToComplex_im, Complex.add_re, Complex.add_im,
      Complex.natCast_re, Complex.natCast_im, zero_add] at e0 e1
    have hj : rep j = n := by
      have h2 := (Complex.abs_re_le_norm w).trans hw
      rw [show w.re = (((n : ℤ) - (rep j : ℤ) : ℤ) : ℝ) by push_cast; linarith] at h2
      have h3 : |(n : ℤ) - (rep j : ℤ)| < 1 := by
        have h4 : ((|(n : ℤ) - (rep j : ℤ)| : ℤ) : ℝ) < 1 := by
          rw [Int.cast_abs]
          linarith
        exact_mod_cast h4
      rw [Int.abs_lt_one_iff] at h3
      omega
    rw [hj] at e0 hwu
    have hy : s < w.im := e1 ▸ h1
    have hy0 : 0 < w.im := hs.trans hy
    have hwI : w = w.im * Complex.I := Complex.ext (by simp; linarith) (by simp)
    have hyc : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
    have hsy : s / w.im < 1 := (div_lt_one hy0).2 hy
    refine hseg (ρ * (1 - s / w.im)) ⟨mul_pos hρ (sub_pos.2 hsy), ?_⟩ j t
      (planeToComplex_injective ?_)
    · nlinarith [mul_pos hρ (div_pos hs hy0)]
    · have h7 : planeToComplex (rightPoint o D comp par d a (ρ * (1 - s / w.im))) =
          x + (ρ * (1 - s / w.im) : ℝ) * -(Complex.I * g) := planeToComplex_rightPoint _ _ _ _ _
      have h5 : planeToComplex (D j t) - p n = s * u n / (w.im * Complex.I) := by
        have hzp : planeToComplex (D j t) - p n ≠ 0 := sub_ne_zero.2 (hp n j t)
        rw [← hwI, eq_div_iff (hwI ▸ mul_ne_zero hyc Complex.I_ne_zero), hwu]
        field_simp
      rw [h7, ← sub_add_cancel (planeToComplex (D j t)) (p n), h5, hpd, hud]
      push_cast
      field_simp
      linear_combination -(ρ * s * g : ℂ) * Complex.I_sq
  -- so does the upper half plane
  have hup : ∀ j t, D' j t ∉ {y : EuclideanSpace ℝ (Fin 2) | 1 / 4 < y 1} := fun j t h1 => by
    obtain ⟨w, hw, e, -⟩ := hmoved j t
    have e1 := congrArg Complex.im e
    simp only [planeToComplex_im, Complex.add_im, Complex.natCast_im, zero_add] at e1
    have h2 : 1 / 4 < (D' j t) 1 := h1
    linarith [(Complex.abs_im_le_norm w).trans hw, le_abs_self w.im]
  have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e0 := congrArg Complex.re hpt
  have e1 := congrArg Complex.im hpt
  simp only [planeToComplex_re, planeToComplex_im, Complex.add_re, Complex.add_im,
    Complex.natCast_re, Complex.natCast_im, zero_add, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at e0 e1
  refine (hf.eq_of_isPreconnected ((convex_hyperplane (hlin 0) (n : ℝ)).inter
    (convex_halfSpace_gt (hlin 1) s)).isPreconnected hray (x := !₂[(n : ℝ), 1 + s])
      ⟨by simp, by simp⟩ ⟨e0, ?_⟩).trans
    (hf.eq_of_isPreconnected (convex_halfSpace_gt (hlin 1) (1 / 4)).isPreconnected hup
      (by simp; norm_num) (by simp; linarith))
  show s < _
  rw [e1]
  nlinarith [mul_pos hs (div_pos hr hρ)]

/-- **A code can be drawn with the colours of a given checkerboard colouring.** -/
theorem IsMarking.exists_isCornerColouring (h : P.IsMarking o D comp par) {χ : P.Dart → Bool}
    (hχ : P.IsCheckerboardColouring χ) :
    ∃ (D' : PlaneDiagram k) (f : EuclideanSpace ℝ (Fin 2) → Bool), P.IsMarking o D' comp par ∧
      D'.IsCheckerboardColouring f ∧ P.IsCornerColouring o D' comp par f χ := by
  -- the pieces, with numbers
  obtain ⟨N, hN⟩ := exists_injective_nat (Set P.Crossing)
  set rep : Fin k → ℕ := fun i =>
    N {c | ∃ d, comp d = i ∧ Relation.ReflTransGen P.Adj d.1 c}
  have hrep : ∀ i j s t, D i s = D j t → rep i = rep j := fun i j s t e => by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨d, d', hdd, rfl, rfl⟩ := h.exists_darts_of_meets hij ⟨_, ⟨s, rfl⟩, t, e.symm⟩
    refine congrArg N (ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨b, hb, hbc⟩
      exact ⟨d', rfl, hdd ▸ (h.reflTransGen_adj_of_comp_eq hb.symm).trans hbc⟩
    · rintro ⟨b, hb, hbc⟩
      exact ⟨d, rfl, hdd ▸ (h.reflTransGen_adj_of_comp_eq hb.symm).trans hbc⟩
  have hreach : ∀ d d', rep (comp d) = rep (comp d') → Relation.ReflTransGen P.Adj d.1 d'.1 :=
    fun d d' e => by
      obtain ⟨b, hb, hbd⟩ := (hN e).symm.subset (⟨d', rfl, .refl⟩ : d'.1 ∈ {c | ∃ b, comp b =
        comp d' ∧ Relation.ReflTransGen P.Adj b.1 c})
      exact (h.reflTransGen_adj_of_comp_eq hb.symm).trans hbd
  -- a dart with colour `false` on every piece, and the centre of the inversion on its right
  have hex : ∀ n, ∃ p u : ℂ, (∀ i t, planeToComplex (D i t) ≠ p) ∧ u ≠ 0 ∧
      ((∃ d, rep (comp d) = n) → ∃ d a ρ, rep (comp d) = n ∧ χ d = false ∧ 0 < a ∧
        (∀ t ∈ Ioc 0 a, D (comp d) (par d + o.toRaw.sgn d * t) ∉ D.crossings) ∧ 0 < ρ ∧
        (∀ r ∈ Ioc 0 ρ, ∀ i t, D i t ≠ rightPoint o D comp par d a r) ∧
        p = planeToComplex (rightPoint o D comp par d a ρ) ∧ u = -(ρ * (o.toRaw.sgn d *
          planeToComplex (deriv (D (comp d)) (par d + o.toRaw.sgn d * a))))) := fun n => by
    by_cases hn : ∃ d, rep (comp d) = n
    · obtain ⟨d₀, hd₀⟩ := hn
      obtain ⟨d, hd, hχd⟩ : ∃ d, rep (comp d) = n ∧ χ d = false := by
        cases e : χ d₀
        · exact ⟨d₀, hd₀, e⟩
        · exact ⟨P.edge d₀, by rw [h.comp_edge, hd₀], by rw [hχ.2, e]; rfl⟩
      obtain ⟨a, ha, hfree, ρ, hρ, hseg⟩ := h.exists_rightPoint_ne d
      refine ⟨_, _, fun i t e => hseg ρ ⟨hρ, le_rfl⟩ i t (planeToComplex_injective e), ?_,
        fun _ => ⟨d, a, ρ, hd, hχd, ha, hfree, hρ, hseg, rfl, rfl⟩⟩
      have hsgn : (o.toRaw.sgn d : ℂ) ≠ 0 := by rcases o.toRaw.sgn_eq_or d with e | e <;> simp [e]
      refine neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (mul_ne_zero hsgn ?_))
      exact fun e => D.deriv_ne_zero _ _ (planeToComplex_injective (e.trans (map_zero _).symm))
    · obtain ⟨A, hc, -⟩ := h.toRaw.exists_complexDrawing
      obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 (isCompact_support A).ne_univ
      exact ⟨z, 1, fun i t e => hz ⟨i, t, (hc i t).trans e⟩, one_ne_zero, fun h => absurd h hn⟩
  choose p u hp hu hex using hex
  obtain ⟨s, hs, hdisc, hconf⟩ := exists_isConformal_inversion hrep hp hu
  have h' : P.IsMarking o (movedDiagram D hconf) comp par := hconf.crossesAlike.isMarking h
  obtain ⟨f, hf, hf0⟩ : ∃ f, (movedDiagram D hconf).IsCheckerboardColouring f ∧
      f !₂[0, 1] = false := by
    obtain ⟨f, hf⟩ := (movedDiagram D hconf).exists_isCheckerboardColouring
    cases e : f !₂[0, 1]
    · exact ⟨f, hf, e⟩
    · exact ⟨_, hf.not, by simp [e]⟩
  obtain ⟨χ', hχ', hc', harc⟩ := exists_arcColour h' hf
  refine ⟨_, f, h', hf, (funext fun e => ?_ : χ' = χ) ▸ hc'⟩
  obtain ⟨d, a, ρ, hd, hχd, ha, hfree, hρ, hseg, hpd, hud⟩ := hex _ ⟨e, rfl⟩
  refine hχ'.eq_of_reachable hχ (hreach d e hd) ?_
  rw [← hd] at hpd hud
  obtain ⟨r, h1, h2⟩ := ((harc d a ha fun t ht => (hconf.crossesAlike.mem_crossings_iff _ _).not.2
    (hfree t ht)).and self_mem_nhdsWithin).exists
  rw [← h1, apply_rightPoint_movedDiagram hs hdisc hconf hp hρ hseg hpd hud hf h2, hf0, hχd]

/-- **The checkerboard colourings of a code are those of the drawn diagrams with this code**: a
colouring of the corners is one exactly when it gives the colours at the corners for a checkerboard
colouring of the regions of some plane diagram with the code `P`. -/
theorem isCheckerboardColouring_iff_exists_planeDiagram (P : PD) (χ : P.Dart → Bool) :
    P.IsCheckerboardColouring χ ↔
      ∃ (o : P.Orientation) (k : ℕ) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
        (par : P.Dart → ℝ) (f : EuclideanSpace ℝ (Fin 2) → Bool),
        P.IsMarking o D comp par ∧ D.IsCheckerboardColouring f ∧
          P.IsCornerColouring o D comp par f χ := by
  constructor
  · intro hχ
    obtain ⟨o⟩ := P.nonempty_orientation
    obtain ⟨k, -, D, ⟨comp, par, h⟩, -⟩ := P.exists_isDiagramOf o
    obtain ⟨D', f, h'⟩ := h.exists_isCornerColouring hχ
    exact ⟨o, k, D', comp, par, f, h'⟩
  · rintro ⟨o, k, D, comp, par, f, h, hf, hχ⟩
    exact (existsUnique_isCornerColouring h hf).2 χ hχ

end PD

end Diagram

end
