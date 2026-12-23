/-
The profile of the used part of a planar block over the plane.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Stars
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Deepened

/-!
# The profile of a planar block

Some arcs of a block whose ribbons have disjoint shadows, and the fingers that they end in.  Seen
along the verticals their tubes and the deepened cones of the fingers span over each point of the
plane one interval round a common middle.  The plane is so divided into the nodes of the fingers,
the rims of the arcs and the free points, over which nothing is spanned.

## Main definitions

* `Canon.CraneYetter.HasPlanarShadows`: the wide strips of the arcs are embedded and apart;
* `Canon.CraneYetter.uprightParam`: the parameter of a height on the upright part of an arc;
* `Canon.CraneYetter.usedSlots`: the strands of a finger at which used arcs end;
* `Canon.CraneYetter.blockCap`: what the deepened cones span on one side of their middle;
* `Canon.CraneYetter.blockNode`, `usedRim`, `blockFree`: the pattern of the plane.

## Main results

* `Canon.CraneYetter.exists_blockProfile`: the middle and the height of the tubes, as continuous
  functions on the plane.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The strips of the arcs `J`, half as wide again, are embedded in the plane and apart. -/
def HasPlanarShadows (B : BlockArcs) (J : Finset (Fin 10)) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ q q' : ℝ × ℝ, |q.2| ≤ 3 / 2 → |q'.2| ≤ 3 / 2 →
    stripPoint B i q = stripPoint B j q' → i = j ∧ q = q'

/-- The parameter at which an arc passes a height on its upright part at one end. -/
def uprightParam (e : Bool) (y : ℝ) : ℝ := cond e (y - 43 / 2) (45 / 2 - y)

/-- The strands of a finger at which the arcs `J` end. -/
def usedSlots (B : BlockArcs) (J : Finset (Fin 10)) (k : Fin 5) : Finset (Fin 4) :=
  Finset.univ.filter fun m => ∃ j ∈ J, ∃ e, B.endAt j e = (k, m)

/-- What the deepened cones at the fingers `K` span over a point on one side of their middle. -/
def blockCap (K : Finset (Fin 5)) (up : Bool) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ K, (cond up capHigh capLow) (x.1 - 16 * (k : ℕ)) x.2

/-- The node of a finger in the plane of the block. -/
def blockNode (B : BlockArcs) (J : Finset (Fin 10)) (k : Fin 5) : Set (ℝ × ℝ) :=
  {x | (x.1 - 16 * ((k : ℕ) : ℝ), x.2) ∈ nodePatch (usedSlots B J k)}

/-- The rim of an arc: the points of its strip up to the bottoms of the cones over which the cones
span no more than the tube. -/
def usedRim (B : BlockArcs) (K : Finset (Fin 5)) (j : Fin 10) : Set (ℝ × ℝ) :=
  {x | x.2 ≤ 383 / 16 ∧
    ∃ q ∈ stripBox, stripPoint B j q = x ∧ blockCap K false x ≤ stripHeight B j q}

/-- The points of the plane over which nothing is spanned. -/
def blockFree (B : BlockArcs) (K : Finset (Fin 5)) (J : Finset (Fin 10)) : Set (ℝ × ℝ) :=
  {x | blockCap K false x = 0 ∧
    ∀ j ∈ J, ∀ q ∈ stripBox, stripPoint B j q = x → stripHeight B j q = 0}

/-- An arc is upright above its box. -/
theorem ribbonTube_upright (B : BlockArcs) (j : Fin 10) (e : Bool) {y : ℝ} (hy : 45 / 2 ≤ y)
    (w : ℂ) : ribbonTube (B.arc j) (uprightParam e y, w) =
      !₂[16 * ((B.endAt j e).1 : ℕ) + (strandPlace (B.endAt j e).2).1 + (strandShift e w).1, y,
        (strandPlace (B.endAt j e).2).2 + (strandShift e w).2] := by
  cases e
  · rw [(B.ribbonTube_eq j _ w).1 (by simp [uprightParam]; linarith)]
    ext i; fin_cases i <;> simp [uprightParam]
  · rw [(B.ribbonTube_eq j _ w).2 (by simp [uprightParam]; linarith)]
    ext i; fin_cases i <;> simp [uprightParam]; ring

/-- A point of a tube above the box is on an upright part. -/
theorem exists_uprightParam (B : BlockArcs) (j : Fin 10) {p : ℝ × ℂ} (hp : |p.2.re| ≤ 3 / 2)
    (hy : 229 / 10 ≤ ribbonTube (B.arc j) p 1) :
    ∃ e, p.1 = uprightParam e (ribbonTube (B.arc j) p 1) := by
  obtain ⟨s, w⟩ := p
  rcases le_or_gt s 0 with h | h
  · refine ⟨false, ?_⟩
    rw [(B.ribbonTube_eq j s w).1 h]
    simp [uprightParam]
  rcases le_or_gt 1 s with h' | h'
  · refine ⟨true, ?_⟩
    rw [(B.ribbonTube_eq j s w).2 h']
    simp [uprightParam]
    ring
  exfalso
  have hm := (B.arc_mem j s ⟨h.le, h'.le⟩).2.1.2
  have hn : |shadowNormal (deriv (B.arc j) s) 1| ≤ 1 := by
    simp [shadowNormal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_mul_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
  have : tubeRadius * w.re * shadowNormal (deriv (B.arc j) s) 1 ≤ 3 / 500 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, tubeRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 250)]
    nlinarith [mul_le_mul hp hn (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  simp [ribbonTube] at hy
  linarith

theorem stripPoint_upright (B : BlockArcs) (j : Fin 10) (e : Bool) {y : ℝ} (hy : 45 / 2 ≤ y)
    (a : ℝ) : stripPoint B j (uprightParam e y, a) =
      (16 * ((B.endAt j e).1 : ℕ) + (strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1,
        y) := by
  simp [stripPoint, groundPoint, ribbonTube_upright B j e hy]

theorem abs_strandShift_fst (e : Bool) (w : ℂ) :
    |(strandShift e w).1| = tubeRadius * |w.re| := by
  cases e <;> simp [strandShift, abs_mul, tubeRadius]

/-- A point of a strip above the box is in the column of a used strand. -/
theorem exists_column (B : BlockArcs) {J : Finset (Fin 10)} {j : Fin 10} (hj : j ∈ J) {q : ℝ × ℝ}
    (hq : |q.2| ≤ 3 / 2) (hy : 229 / 10 ≤ (stripPoint B j q).2) :
    ∃ e, q.1 = uprightParam e (stripPoint B j q).2 ∧
      (B.endAt j e).2 ∈ usedSlots B J (B.endAt j e).1 ∧
      |(stripPoint B j q).1 - 16 * ((B.endAt j e).1 : ℕ) - (strandPlace (B.endAt j e).2).1| =
        tubeRadius * |q.2| := by
  obtain ⟨e, he⟩ := exists_uprightParam B j (p := (q.1, (q.2 : ℂ))) (by simpa using hq)
    (by simpa [stripPoint, groundPoint] using hy)
  change q.1 = uprightParam e (stripPoint B j q).2 at he
  refine ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, e, rfl⟩, ?_⟩
  have h := stripPoint_upright B j e (y := (stripPoint B j q).2) (by linarith) q.2
  rw [← he] at h
  rw [show stripPoint B j q = _ from h]
  simp [add_sub_cancel_left, abs_strandShift_fst, add_assoc]

/-- The parameters of a strip over the upright parts, up to its top. -/
theorem uprightParam_mem_stripBox {e : Bool} {y a : ℝ} (hy : 45 / 2 ≤ y)
    (hy' : y ≤ 383 / 16 + 1 / 1000) (ha : |a| ≤ 1) : (uprightParam e y, a) ∈ stripBox := by
  refine ⟨?_, abs_le.1 ha⟩
  cases e <;> simp only [uprightParam, cond_true, cond_false] <;> constructor <;> linarith

theorem snd_stripPoint_le (B : BlockArcs) (j : Fin 10) {q : ℝ × ℝ} (hq : q ∈ stripBox) :
    (stripPoint B j q).2 ≤ 383 / 16 + 1 / 1000 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  rcases le_or_gt (stripPoint B j q).2 (229 / 10) with h | h
  · linarith
  obtain ⟨e, he, -, -⟩ := exists_column B (J := Finset.univ) (Finset.mem_univ j)
    (by linarith [abs_le.2 h3]) h.le
  cases e <;> simp only [uprightParam, cond_true, cond_false] at he <;> linarith

/-- The cones span nothing away from their discs and low down. -/
theorem cap_eq_zero {x y : ℝ} (h : 3 / 80 ≤ |x| ∨ y ≤ 23) (up : Bool) :
    (cond up capHigh capLow) x y = 0 := by
  have key : capLow x y = 0 ∧ capHigh x y = 0 := by
    rcases lt_or_ge |x| (3 / 80) with hx | hx
    · have hy := h.resolve_left (not_le.2 hx)
      have hs : capShare x y = 0 := by
        rw [capShare, if_pos (by linarith), max_eq_left (sub_nonpos.2 ((one_le_div
          (capHalf_pos hx)).2 (by linarith [capHalf_le x])))]
      simp [capLow, capHigh, hs]
    · simp [capLow, capHigh, capHalf_eq_zero hx, capMiddle_eq_zero hx]
  cases up
  exacts [key.1, key.2]

theorem blockCap_of_near {K : Finset (Fin 5)} {k : Fin 5} (hk : k ∈ K) {x : ℝ × ℝ}
    (h : |x.1 - 16 * (k : ℕ)| ≤ 1) (up : Bool) :
    blockCap K up x = (cond up capHigh capLow) (x.1 - 16 * (k : ℕ)) x.2 :=
  Finset.sum_eq_single k (fun l _ hl => cap_eq_zero (.inl (le_of_not_gt fun hlt =>
    hl (finger_unique (hlt.le.trans (by norm_num)) h))) up) fun hn => absurd hk hn

theorem blockCap_eq_zero {K : Finset (Fin 5)} {x : ℝ × ℝ}
    (h : ∀ k ∈ K, 23 ≤ x.2 → 1 < |x.1 - 16 * (k : ℕ)|) (up : Bool) : blockCap K up x = 0 :=
  Finset.sum_eq_zero fun k hk => cap_eq_zero ((le_or_gt x.2 23).symm.imp
    (fun hy => (show (3 : ℝ) / 80 ≤ 1 by norm_num).trans (h k hk hy.le).le) id) up

theorem continuous_blockCap (K : Finset (Fin 5)) (up : Bool) : Continuous (blockCap K up) :=
  continuous_finsetSum _ fun k _ => by
    have : Continuous fun x : ℝ × ℝ => (x.1 - 16 * ((k : ℕ) : ℝ), x.2) := by fun_prop
    cases up
    exacts [continuous_capLow.comp this, continuous_capHigh.comp this]

theorem continuous_capCentre : Continuous fun p : ℝ × ℝ => capCentre p.1 p.2 := by
  refine Continuous.if_le (continuous_capMiddle.comp continuous_fst)
    continuous_capMiddle_mul_capShare continuous_snd continuous_const fun p hp => ?_
  rcases lt_or_ge |p.1| (3 / 80) with h | h
  · simp [capShare, hp]
  · simp [capMiddle_eq_zero h]

/-- Above the box the common middle is the middle of the cone. -/
theorem sum_capCentre_of_near {K : Finset (Fin 5)} {k : Fin 5} (hk : k ∈ K) {x : ℝ × ℝ}
    (h : |x.1 - 16 * (k : ℕ)| ≤ 1) :
    ∑ l ∈ K, capCentre (x.1 - 16 * (l : ℕ)) x.2 = capCentre (x.1 - 16 * (k : ℕ)) x.2 :=
  Finset.sum_eq_single k (fun l _ hl => by
    have := capMiddle_eq_zero (le_of_not_gt fun hlt : |x.1 - 16 * (l : ℕ)| < 3 / 80 =>
      hl (finger_unique (hlt.le.trans (by norm_num)) h))
    simp [capCentre, this]) fun hn => absurd hk hn

/-- **The profile.** A middle and a height of the tubes, continuous on the plane: on the strips
they are those of the tubes, and above the box those of the cones and upright tubes. -/
theorem exists_blockProfile {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
    (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J) :
    ∃ H M : ℝ × ℝ → ℝ, Continuous H ∧ Continuous M ∧
      (∀ j ∈ J, ∀ q ∈ stripBox, H (stripPoint B j q) = stripHeight B j q) ∧
      (∀ x, (∀ j ∈ J, ∀ q ∈ stripBox, stripPoint B j q ≠ x) → H x = 0) ∧
      (∀ j ∈ J, ∀ q ∈ stripBox, (stripPoint B j q).2 ≤ 383 / 16 →
        M (stripPoint B j q) = B.arc j q.1 2) ∧
      (∀ k ∈ K, ∀ x : ℝ × ℝ, |x.1 - 16 * (k : ℕ)| ≤ 1 → 23 ≤ x.2 →
        H x = slotHeight (usedSlots B J k) (x.1 - 16 * (k : ℕ)) x.2 ∧
          M x = capCentre (x.1 - 16 * (k : ℕ)) x.2) ∧
      ∀ x : ℝ × ℝ, 25 ≤ x.2 → M x = 0 := by
  classical
  have hbox : stripBox ⊆ {q | |q.2| ≤ 3 / 2} := fun q hq => by
    show |q.2| ≤ 3 / 2
    linarith [abs_le.2 hq.2]
  have hheight : ∀ j : Fin 10, ∃ H : ℝ × ℝ → ℝ, Continuous H ∧ (j ∈ J →
      (∀ q ∈ stripBox, H (stripPoint B j q) = stripHeight B j q) ∧
      ∀ x, x ∉ stripPoint B j '' stripBox → H x = 0) := by
    intro j
    by_cases hj : j ∈ J
    swap
    · exact ⟨0, continuous_const, fun h => absurd h hj⟩
    obtain ⟨H, h1, h2, h3⟩ := exists_extendZero (isCompact_Icc.prod isCompact_Icc)
      (continuous_stripPoint B j)
      (fun a ha b hb e => (hinj j hj j hj a b (hbox ha) (hbox hb) e).2)
      (continuous_stripHeight B j).continuousOn (K := stripBox) (fun q hq hni => by
        rw [stripBox, interior_prod_eq, interior_Icc, interior_Icc] at hni
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
        rcases eq_or_lt_of_le (abs_le.2 ⟨h3, h4⟩) with ha | ha
        · rw [stripHeight, ← sq_abs, ha]; simp
        obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
        have hend : q.1 = uprightParam false (383 / 16 + 1 / 1000) ∨
            q.1 = uprightParam true (383 / 16 + 1 / 1000) := by
          simp only [uprightParam, cond_true, cond_false]
          by_contra! h
          exact hni ⟨⟨lt_of_le_of_ne h1 fun e => h.1 (by rw [← e]; norm_num),
            lt_of_le_of_ne h2 fun e => h.2 (by rw [e]; norm_num)⟩, ha1, ha2⟩
        have : (stripPoint B j q).2 = 383 / 16 + 1 / 1000 := by
          rcases hend with h | h <;>
            rw [show q = (q.1, q.2) from rfl, h, stripPoint_upright B j _ (by norm_num)]
        rw [stripHeight, this, sub_self, mul_zero, show unitClamp 0 = 0 by simp [unitClamp],
          mul_zero])
    exact ⟨H, h1, fun _ => ⟨h2, h3⟩⟩
  choose Hj hHc hHj using hheight
  set taper : ℝ × ℝ → ℝ := fun q => unitClamp (2 * (3 / 2 - |q.2|)) *
    (unitClamp (4 * (q.1 + 2)) * unitClamp (4 * (3 - q.1))) with htaper
  have hmid : ∀ j : Fin 10, ∃ M : ℝ × ℝ → ℝ, Continuous M ∧ (j ∈ J →
      (∀ q ∈ Icc (-2 : ℝ) 3 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2),
        M (stripPoint B j q) = taper q * B.arc j q.1 2) ∧
      ∀ x, x ∉ stripPoint B j '' (Icc (-2 : ℝ) 3 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) → M x = 0) := by
    intro j
    by_cases hj : j ∈ J
    swap
    · exact ⟨0, continuous_const, fun h => absurd h hj⟩
    obtain ⟨M, h1, h2, h3⟩ := exists_extendZero
      (K := Icc (-2 : ℝ) 3 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) (isCompact_Icc.prod isCompact_Icc)
      (continuous_stripPoint B j)
      (fun a ha b hb e => (hinj j hj j hj a b (abs_le.2 ha.2) (abs_le.2 hb.2) e).2)
      (v := fun q => taper q * B.arc j q.1 2)
      (ContinuousOn.mul (by rw [htaper]; fun_prop)
        ((PiLp.continuous_apply 2 _ 2).comp ((B.contDiff_arc j).continuous.comp
          continuous_fst)).continuousOn)
      (fun q hq hni => by
        rw [interior_prod_eq, interior_Icc, interior_Icc] at hni
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
        refine mul_eq_zero_of_left ?_ _
        rcases eq_or_lt_of_le (abs_le.2 ⟨h3, h4⟩) with ha | ha
        · simp [htaper, ha, unitClamp]
        obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
        rcases eq_or_lt_of_le h1 with e | h1
        · simp [htaper, ← e, unitClamp]
        rcases eq_or_lt_of_le h2 with e | h2
        · simp [htaper, e, unitClamp]
        exact absurd ⟨⟨h1, h2⟩, ha1, ha2⟩ hni)
    exact ⟨M, h1, fun _ => ⟨h2, h3⟩⟩
  choose Mj hMc hMj using hmid
  refine ⟨fun x => ∑ j ∈ J, Hj j x,
    fun x => (1 - unitClamp (10 * (x.2 - 229 / 10))) * ∑ j ∈ J, Mj j x +
      unitClamp (10 * (x.2 - 229 / 10)) * ∑ k ∈ K, capCentre (x.1 - 16 * (k : ℕ)) x.2,
    continuous_finsetSum _ fun j _ => hHc j, ?_, fun j hj q hq => ?_, fun x hx => ?_,
    fun j hj q hq hqy => ?_, fun k hk x hx hy => ?_, fun x hy => ?_⟩
  · refine ((continuous_const.sub (by fun_prop)).mul (continuous_finsetSum _ fun j _ => hMc j)).add
      ((by fun_prop : Continuous fun x : ℝ × ℝ => unitClamp (10 * (x.2 - 229 / 10))).mul
        (continuous_finsetSum _ fun k _ => continuous_capCentre.comp
          (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1 - 16 * ((k : ℕ) : ℝ), x.2))))
  · show ∑ i ∈ J, Hj i (stripPoint B j q) = _
    rw [Finset.sum_eq_single j (fun i hi hne => (hHj i hi).2 _ ?_) (fun h => absurd hj h),
      (hHj j hj).1 q hq]
    rintro ⟨q', hq', e⟩
    exact hne (hinj i hi j hj q' q (hbox hq') (hbox hq) e).1
  · exact Finset.sum_eq_zero fun j hj => (hHj j hj).2 x fun ⟨q, hq, e⟩ => hx j hj q hq e
  · have hwide : q ∈ Icc (-2 : ℝ) 3 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2) :=
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    have hsum : ∑ i ∈ J, Mj i (stripPoint B j q) = B.arc j q.1 2 := by
      rw [Finset.sum_eq_single j (fun i hi hne => (hMj i hi).2 _ ?_) (fun h => absurd hj h),
        (hMj j hj).1 q hwide]
      · have ha := abs_le.2 hq.2
        have h1 := hq.1.1
        have h2 := hq.1.2
        simp only [htaper, unitClamp]
        rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
        simp
      rintro ⟨q', hq', e⟩
      exact hne (hinj i hi j hj q' q (abs_le.2 hq'.2) (hbox hq) e).1
    show _ * ∑ i ∈ J, Mj i (stripPoint B j q) + _ = _
    rw [hsum]
    rcases le_or_gt (stripPoint B j q).2 (229 / 10) with h | h
    · rw [show unitClamp (10 * ((stripPoint B j q).2 - 229 / 10)) = 0 by
        simp only [unitClamp]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]]
      ring
    obtain ⟨e, he, -, hcol⟩ := exists_column B hj (hbox hq) h.le
    have hcol' : |(stripPoint B j q).1 - 16 * ((B.endAt j e).1 : ℕ) -
        (strandPlace (B.endAt j e).2).1| ≤ tubeRadius :=
      hcol.trans_le (mul_le_of_le_one_right (by norm_num [tubeRadius]) (abs_le.2 hq.2))
    rw [sum_capCentre_of_near (hJK j hj e) ((abs_slot_lt _ hcol').le.trans (by norm_num)),
      capCentre, if_pos hqy, capMiddle_strand _ hcol']
    have : B.arc j q.1 2 = (strandPlace (B.endAt j e).2).2 := by
      have h0 := congrArg (fun v : E => v 2)
        (ribbonTube_upright B j e (y := (stripPoint B j q).2) (by linarith) 0)
      rw [← he] at h0
      simpa [ribbonTube, strandShift] using h0
    rw [this]
    ring
  · refine ⟨?_, ?_⟩
    · show ∑ j ∈ J, Hj j x = _
      by_cases hcol : ∃ m ∈ usedSlots B J k,
          |x.1 - 16 * (k : ℕ) - (strandPlace m).1| ≤ tubeRadius ∧ x.2 ≤ 383 / 16 + 1 / 1000
      · obtain ⟨m, hm, hm', hy'⟩ := hcol
        obtain ⟨j, hj, e, he⟩ := (Finset.mem_filter.1 hm).2
        set a := (if e then -1 else 1) * (x.1 - 16 * (k : ℕ) - (strandPlace m).1) / tubeRadius
        have ha : |a| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius]),
            div_le_one (by norm_num [tubeRadius])]
          cases e <;> simpa using hm'
        have hq := uprightParam_mem_stripBox (e := e) (by linarith : (45 : ℝ) / 2 ≤ x.2) hy' ha
        have hx' : stripPoint B j (uprightParam e x.2, a) = x := by
          rw [stripPoint_upright B j e (by linarith), he]
          refine Prod.ext ?_ rfl
          cases e <;> simp [a, strandShift, tubeRadius] <;> ring
        rw [Finset.sum_eq_single j (fun i hi hne => (hHj i hi).2 _ ?_) (fun h => absurd hj h)]
        · rw [slotHeight_of_mem hm hm', ← hx', (hHj j hj).1 _ hq, stripHeight, hx']
          have : a ^ 2 = ((x.1 - 16 * (k : ℕ) - (strandPlace m).1) / tubeRadius) ^ 2 := by
            cases e <;> simp [a, div_pow]; ring
          simp only [this]
        rintro ⟨q', hq', e'⟩
        exact hne (hinj i hi j hj q' _ (hbox hq') (hbox hq) (e'.trans hx'.symm)).1
      · have hnone : ∀ j ∈ J, ∀ q ∈ stripBox, stripPoint B j q ≠ x := by
          intro j hj q hq e'
          obtain ⟨e, he, hm, hcol'⟩ := exists_column B hj (hbox hq) (by rw [e']; linarith)
          have hd := hcol'.trans_le (mul_le_of_le_one_right (by norm_num [tubeRadius])
            (abs_le.2 hq.2))
          rw [e'] at hd
          obtain rfl := finger_unique (k := (B.endAt j e).1) (l := k) (x := x.1)
            ((abs_slot_lt _ hd).le.trans (by norm_num)) hx
          exact hcol ⟨_, hm, hd, e' ▸ snd_stripPoint_le B j hq⟩
        rw [Finset.sum_eq_zero fun j hj => (hHj j hj).2 x fun ⟨q, hq, e⟩ => hnone j hj q hq e]
        rcases le_or_gt x.2 (383 / 16 + 1 / 1000) with hy' | hy'
        · exact (slotHeight_eq_zero (fun m hm => le_of_not_ge fun h => hcol ⟨m, hm, h, hy'⟩) _).symm
        · refine (Finset.sum_eq_zero fun m _ => ?_).symm
          rw [show unitClamp (1000 * (383 / 16 + 1 / 1000 - x.2)) = 0 by
            simp only [unitClamp]; rw [min_eq_right (by linarith), max_eq_left (by linarith)],
            mul_zero]
    · show _ + _ * ∑ l ∈ K, _ = _
      rw [show unitClamp (10 * (x.2 - 229 / 10)) = 1 by
        simp only [unitClamp]; rw [min_eq_left (by linarith)]; simp,
        sum_capCentre_of_near hk hx]
      ring
  · show _ + _ * ∑ l ∈ K, _ = _
    rw [show unitClamp (10 * (x.2 - 229 / 10)) = 1 by
        simp only [unitClamp]; rw [min_eq_left (by linarith)]; simp,
      show ∑ l ∈ K, capCentre (x.1 - 16 * ((l : ℕ) : ℝ)) x.2 = 0 from
        Finset.sum_eq_zero fun l _ => ?_]
    · ring
    rw [capCentre, if_neg (by linarith), capShare, if_neg (by linarith),
      show coneRadiusAt x.2 = 0 from max_eq_left (by linarith), zero_pow two_ne_zero, zero_sub,
      sqrt_eq_zero'.2 (by linarith [sq_nonneg (x.1 - 16 * ((l : ℕ) : ℝ))]), zero_div, mul_zero]

end Canon.CraneYetter

end
