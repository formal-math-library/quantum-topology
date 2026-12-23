import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.ShallowWall

/-!
# The collars after a step of flattening

A deeper collar keeps half its width: in this band the correction divides by the rate by which
the push multiplies, so a vector of the link pushed and corrected is moved along the band of the
link alone and keeps its value.  Near a shallower wall push and correction are those of its
stratum.

## Main results

* `CobordismSingularities.Extend.isCollared_deepWall`: the collars of the deeper walls.
* `CobordismSingularities.Extend.exists_isCollared_shallowWall`: those of the shallower walls.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ}

/-- The rate at the preimage of a pushed coordinate is the rate at the coordinate. -/
theorem pushRate_pushInv_push {W a y : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (ha' : a ≤ 3 * W) :
    pushRate W a (pushInv W a (push W a y)) = pushRate W a y := by
  rcases le_or_gt a y with h | h
  · rw [push_of_le ha h, pushInv_pushLine hW ha]
  · have hz : pushLine W a a = 0 := by rw [pushLine_of_le hW ha', sub_self]
    rw [push_eq_zero hW ha' h.le, ← hz, pushInv_pushLine hW ha, pushRate_of_le hW ha',
      pushRate_of_le hW (h.le.trans ha')]

/-- Dividing a pushed point and vector by the rate moves the coordinate alone. -/
theorem correctLink_pushPair {c : ℕ} {W a : ℝ} (hW : 0 < W) (ha : 0 ≤ a) (ha' : a ≤ 3 * W)
    (e : PointVector) :
    correctLink c (pushRate W a (pushInv W a (push W a (e.1 c))))⁻¹ (pushPair c W a e) =
      (update e.1 c (push W a (e.1 c)), e.2) := by
  rw [pushRate_pushInv_push hW ha ha']
  refine Prod.ext rfl ?_
  simp [correctLink, pushPair,
    inv_mul_cancel_left₀ (one_pos.trans_le (one_le_pushRate hW ha _)).ne']

/-- The push at a coordinate commutes with setting another one. -/
theorem movePush_update {c r : ℕ} (hne : r ≠ c) (W : ℝ) (d : ExtSimplex l → ℝ) (y : PointVector)
    (t : (Fin n → ℝ) × ExtSimplex l) (v : Fin n → ℝ) (a b : ℝ) :
    movePush c W d ((update y.1 r a, t), (update y.2 r b, v)) =
      ((update (pushPair c W (d t.2) y).1 r a, t),
        (update (pushPair c W (d t.2) y).2 r b, v)) := by
  simp [movePush, setPt, pushPair, update_of_ne hne.symm, update_comm hne]

variable {K : Fin n → ℕ} {X : SingularityShape n k} {p : X.toStructured.Tuple m K l} {β : Fin m}
  {i₀ i : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}

/-- **Along the band of a wide link the push and its inverse keep the values.** -/
theorem update_push_mem_link (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)}
    {q : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i₀.isLt.le))).Total}
    (hw : IsWideLink X i q.1.2.2.proj.ofTopology (4 * W))
    (hq : q ∈ X.toStructured.link i (upIndex hi j)) {δ u u' : ℝ} (hW : 0 < W) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 3 * W) (hu : 0 ≤ u) (hu' : push W δ u = u')
    (hq1 : q.1.1.1 (radialCoord i i₀) = u ∨ q.1.1.1 (radialCoord i i₀) = u') :
    (((update q.1.1.1 (radialCoord i i₀) u, q.1.1.2), q.1.2), q.2) ∈
        X.toStructured.link i (upIndex hi j) ∧
      (((update q.1.1.1 (radialCoord i i₀) u', q.1.1.2), q.1.2), q.2) ∈
        X.toStructured.link i (upIndex hi j) := by
  rcases lt_or_ge u (4 * W) with h | h
  · have h' : u' < 4 * W := hu' ▸ (push_le hδ W hu).trans_lt h
    have hlt : q.1.1.1 (radialCoord i i₀) < 4 * W := hq1.elim (·.trans_lt h) (·.trans_lt h')
    exact ⟨update_mem_link hX hi hw hq hlt hu h,
      update_mem_link hX hi hw hq hlt (hu' ▸ push_nonneg ..) h'⟩
  · have he : u' = u := hu' ▸ push_of_ge hW hδ (by linarith) h
    rw [he] at hq1 ⊢
    obtain rfl : q.1.1.1 (radialCoord i i₀) = u := hq1.elim id id
    simp only [update_eq_self, and_self]
    exact hq

/-- **A deeper collar keeps half its width.** -/
theorem isCollared_deepWall (h : IsCorrectable p i₀ A W d) (hi : i₀ < i)
    (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    X.toStructured.IsCollared i (upIndex hi j) (fun _ => A / 2) (p.strata i.succ β)
      (flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β)
      (deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β)) := by
  intro z hlt
  have hA := h.flat.pos
  have hW := h.depth.pos
  have hne : radialCoord k i ≠ radialCoord k i₀ := fun he => by
    have := i.isLt
    have : (i₀ : ℕ) < i := hi
    simp only [radialCoord] at he
    omega
  obtain ⟨δ, -, hδ, htr⟩ := exists_cornerTranslate h.length_le h.isLink hi (by linarith : 0 < W)
    (p := p) (β := β) (fun z hz => (h.wide i hi β z hz).mono X (by linarith)) j
  have hcol := h.flat.collared i hi (upIndex hi j) β
  rw [flatStrata_castLE]
  constructor
  · rintro ⟨h0, ⟨⟨z₀, hz₀, hz₀1⟩, hz⟩⟩
    dsimp only at hz₀1 hz
    obtain ⟨hd0, -⟩ := h.depth.mem z.1.1.2.2
    have h3 := h.depth.le_three z.1.1.2.2
    have hyi : (movePush (radialCoord k i₀) W d z.1).1.1 (radialCoord k i) =
        z.1.1.1 (radialCoord k i) := setPt_of_ne hne _ _
    obtain ⟨zS, -, zE, -, a, b, hq, ha, hra, -, -, hy⟩ := exists_bandVector hcol hz₀
      (show z₀.1.1.1 (radialCoord k i) < A by rw [hz₀1, hyi]; linarith)
    rw [hz₀1] at hy hra
    rw [hyi] at hra
    have ht : zS.1.1.2 = z.1.1.2 := (congrArg (fun y : FamilyVector n l => y.1.2) hy).symm
    have hv : zS.1.2.2 = z.1.2.2 := (congrArg (fun y : FamilyVector n l => y.2.2) hy).symm
    have hC := correctVec_bandVector_of_le_half h hi hq ha (hra.trans_le hlt.le) b
    rw [← hy] at hC
    have hq' : (zS.1, correctLink (radialCoord i i₀) (pushRate W (d zS.1.1.2.2)
        (pushInv W (d zS.1.1.2.2) (zE.1.1.1 (radialCoord i i₀))))⁻¹ zE.1.1) ∈
          wallSource p i (upIndex hi j) β := by
      refine correct_mem_wallSource h hi hq fun h4 => ?_
      obtain ⟨hd, -⟩ := h.depth.mem zS.1.1.2.2
      have he : pushInv W (d zS.1.1.2.2) (zE.1.1.1 (radialCoord i i₀)) =
          zE.1.1.1 (radialCoord i i₀) := by
        conv_lhs => rw [← pushLine_of_ge hW h4 (d zS.1.1.2.2)]
        exact pushInv_pushLine hW hd _
      rw [he, pushRate_of_ge hW h4, inv_one]
    obtain ⟨zS', hS', zE', hE', a', b', hq₁, -, -, hb', hval, hz'⟩ := exists_bandVector hcol hz
      (show (correctVec p i₀ A W d j β (movePush (radialCoord k i₀) W d z.1)).1.1
          (radialCoord k i) < A by
        rw [hC, (bandVector_radial _ _ _).1, hra]; linarith)
    dsimp only at hz' hval
    obtain ⟨hsrc, rfl, rfl⟩ := bandVector_injective hq' hq₁ (hC.symm.trans hz')
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hsrc
    dsimp only at e1 e2
    -- the point and vector of the new wall
    let ynew : PointVector :=
      (update z.1.1.1 (radialCoord k i) 0, update z.1.2.1 (radialCoord k i) 0)
    obtain ⟨-, -, hw1, hw2⟩ := wallFun_proj hq
    have hpush : pushPair (radialCoord k i₀) W (d z.1.1.2.2) ynew =
        wallFun p i (upIndex hi j) β (zS.1, zE.1.1) := by
      have hm := movePush_update hne W d ynew z.1.1.2 z.1.2.2 (z.1.1.1 (radialCoord k i))
        (z.1.2.1 (radialCoord k i))
      simp only [ynew, update_idem, update_eq_self] at hm
      rw [show ((((z.1.1.1, z.1.1.2), (z.1.2.1, z.1.2.2))) : FamilyVector n l) = z.1 from rfl,
        hy] at hm
      simp only [bandVector, setCoord, wallImage, Prod.mk.injEq] at hm
      exact Prod.ext
        (eq_of_update_eq hm.1.1.symm (by rw [(pushPair_of_ne _ W hne _ _).1, hw1]; simp [ynew]))
        (eq_of_update_eq hm.2.1.symm (by rw [(pushPair_of_ne _ W hne _ _).2, hw2]; simp [ynew]))
    set H := z.1.1.1 (radialCoord k i₀) with hH
    set u := zE.1.1.1 (radialCoord i i₀) with hu_def
    have hu0 : 0 ≤ u :=
      coord_nonneg_of_mem (q := (zS.1, zE.1.1)) h.isLink hi j (h.wide i hi β) hW hq
    have hbox : zS.1.1.2 ∈ boxFamily p.intervals := by
      rw [ht, ← show z₀.1.1.2 = z.1.1.2 from congrArg (fun y => y.1.2) hz₀1]
      exact p.subset_box _ β hz₀
    have hlowH : u = 0 → H ≤ d z.1.1.2.2 ∧ z.1.2.1 (radialCoord k i₀) =
        zE.1.1.2 (radialCoord i i₀) := fun hu => by
      obtain ⟨-, h1, h2, -⟩ := htr (zS.1, zE.1.1) hq (hu.trans_lt (hδ _ hbox).1)
      rw [← hpush, pushPair_fst_apply] at h1
      rw [← hpush, pushPair_snd_apply] at h2
      simp only [ynew, update_of_ne hne.symm] at h1 h2
      have hle : H ≤ d z.1.1.2.2 := by
        by_contra hc
        exact (push_pos hW hd0 h3 (not_le.1 hc)).ne' (h1.trans hu)
      rw [pushRate_of_le hW (hle.trans h3), one_mul] at h2
      exact ⟨hle, h2⟩
    set u₁ := if u = 0 then H else pushInv W (d z.1.1.2.2) u with hu₁
    obtain ⟨hu₁0, hpu, hlow⟩ : 0 ≤ u₁ ∧ push W (d z.1.1.2.2) u₁ = u ∧
        (u₁ ≤ d z.1.1.2.2 → u = 0 ∧ u₁ = H) := by
      rw [hu₁]
      split_ifs with hu
      · exact ⟨h0, by rw [push_eq_zero hW h3 (hlowH hu).1, hu], fun _ => ⟨hu, rfl⟩⟩
      · have := lt_pushInv hW hd0 h3 (lt_of_le_of_ne hu0 (Ne.symm hu))
        exact ⟨hd0.trans this.le, by rw [push_of_le hd0 this.le, pushLine_pushInv hW hd0],
          fun hle => absurd hle (not_le.2 this)⟩
    have hlab : zE'.1.2.2.proj = zS'.2.proj := by rw [hb']
    have hlink := (update_push_mem_link h.isLink hi (hlab.symm ▸ h.wide i hi β zS' hS') hE' hW hd0
      h3 hu₁0 hpu (Or.inr (by rw [← e2]; exact hu_def.symm))).1
    have hrate : (pushRate W (d zS.1.1.2.2) (pushInv W (d zS.1.1.2.2) u))⁻¹ =
        (pushRate W (d z.1.1.2.2) u₁)⁻¹ := by
      rw [ht, ← hpu, pushRate_pushInv_push hW hd0 h3]
    have hr0 : pushRate W (d z.1.1.2.2) u₁ ≠ 0 :=
      (one_pos.trans_le (one_le_pushRate hW hd0 _)).ne'
    have hwall : ((zS.1, (update zE'.1.1.1 (radialCoord i i₀) u₁, zE'.1.1.2)), ynew) ∈
        deepWall (radialCoord k i₀) (radialCoord i i₀) W d (p.walls i (upIndex hi j) β) := by
      refine ⟨by simpa using hu₁0, ?_, fun hle => ?_⟩
      · rw [mem_walls_iff]
        have he : pushPair (radialCoord i i₀) W (d zS.1.1.2.2)
            (update zE'.1.1.1 (radialCoord i i₀) u₁, zE'.1.1.2) = zE.1.1 := by
          rw [← e2, hrate, ht]
          simp only [pushPair, correctLink, update_self, update_idem, hpu]
          rw [mul_inv_cancel_left₀ hr0]
          exact Prod.ext (update_eq_self _ _) (update_eq_self _ _)
        dsimp only
        rw [he, ht]
        exact ⟨hq, hpush.symm⟩
      · rw [ht] at hle
        obtain ⟨hu, hu1⟩ := hlow (by simpa using hle)
        obtain ⟨hle', hvec⟩ := hlowH hu
        refine ⟨by simp [ynew, update_of_ne hne.symm, hu1, hH], ?_⟩
        rw [← e2, hrate]
        simp [ynew, update_of_ne hne.symm, correctLink, hvec,
          pushRate_of_le hW ((hu1.trans_le hle').trans h3)]
    rw [e1] at hwall ht hv
    refine ⟨zS', hS', (((update zE'.1.1.1 (radialCoord i i₀) u₁, zE'.1.1.2), zE'.1.2), zE'.2),
      hlink, ynew, hwall, a, b, ha, hb', ?_, ?_, hval.symm⟩
    · rw [ht, single_add_eq_update (show ynew.1 (radialCoord k i) = 0 from update_self ..),
        update_idem, hra, update_eq_self]
    · rw [hv, single_add_eq_update (show ynew.2 (radialCoord k i) = 0 from update_self ..),
        update_idem]
      have hb : b = (movePush (radialCoord k i₀) W d z.1).2.1 (radialCoord k i) := by
        rw [hy, (bandVector_radial _ _ _).2]
      rw [hb, show (movePush (radialCoord k i₀) W d z.1).2.1 (radialCoord k i) =
        z.1.2.1 (radialCoord k i) from update_of_ne hne _ _, update_eq_self]
  · rintro ⟨zS, hS, zE, hE, y, ⟨hu0, hold, hlow⟩, a, b, ha, hb, h1, h2, h3'⟩
    obtain ⟨hq, hval⟩ := mem_walls_iff.1 hold
    dsimp only at hu0 hlow hq hval
    obtain ⟨-, -, hw1, hw2⟩ := wallFun_proj hq
    have hy1 : y.1 (radialCoord k i) = 0 := by
      rw [← hw1, hval, (pushPair_of_ne _ W hne _ _).1]
    have hy2 : y.2 (radialCoord k i) = 0 := by
      rw [← hw2, hval, (pushPair_of_ne _ W hne _ _).2]
    rw [single_add_eq_update hy1] at h1
    rw [single_add_eq_update hy2] at h2
    obtain ⟨hd0, -⟩ := h.depth.mem zS.1.1.2.2
    have h3 := h.depth.le_three zS.1.1.2.2
    have hra : a < A / 2 := by
      rw [show z.1.1.1 = _ from congrArg Prod.fst h1] at hlt
      simpa using hlt
    have hmove : movePush (radialCoord k i₀) W d z.1 = bandVector p i (upIndex hi j) β
        (zS.1, pushPair (radialCoord i i₀) W (d zS.1.1.2.2) zE.1.1) a b := by
      rw [show z.1 = ((update y.1 (radialCoord k i) a, zS.1.1.2),
        (update y.2 (radialCoord k i) b, zS.1.2.2)) from Prod.ext h1 h2, movePush_update hne,
        ← hval]
      rfl
    have hH : 0 ≤ z.1.1.1 (radialCoord k i₀) := by
      rw [show z.1.1.1 = update y.1 (radialCoord k i) a from congrArg Prod.fst h1,
        update_of_ne hne.symm]
      rcases le_or_gt (zE.1.1.1 (radialCoord i i₀)) (d zS.1.1.2.2) with hle | hgt
      · exact (hlow hle).1.symm ▸ hu0
      · by_contra hc
        have h0 : (wallFun p i (upIndex hi j) β
            (zS.1, pushPair (radialCoord i i₀) W (d zS.1.1.2.2) zE.1.1)).1
              (radialCoord k i₀) = 0 := by
          rw [hval, pushPair_fst_apply, push_eq_zero hW h3 (by linarith)]
        have := coord_eq_zero_of_wallFun h.length_le h.isLink hi hq h0
        rw [pushPair_fst_apply] at this
        exact (push_pos hW hd0 h3 hgt).ne' this
    obtain ⟨w, hw⟩ := exists_mem_strata_bandVector (h.regular i (upIndex hi j)) hcol hq ha
      (by linarith) b
    refine ⟨hH, ⟨⟨_, hw, hmove.symm⟩, ?_⟩⟩
    dsimp only
    rw [hmove, correctVec_bandVector_of_le_half h hi hq ha hra.le]
    dsimp only
    rw [pushPair_fst_apply, correctLink_pushPair hW hd0 h3]
    have hlab : zE.1.2.2.proj = zS.2.proj := by rw [hb]
    have hlink := (update_push_mem_link h.isLink hi (hlab.symm ▸ h.wide i hi β zS hS) hE hW hd0
      h3 hu0 rfl (Or.inl rfl)).2
    have hq₁ : (zS.1, (update zE.1.1.1 (radialCoord i i₀)
        (push W (d zS.1.1.2.2) (zE.1.1.1 (radialCoord i i₀))), zE.1.1.2)) ∈
          wallSource p i (upIndex hi j) β := ⟨zS, hS, _, hlink, hlab, rfl⟩
    exact (hcol (bandVector p i (upIndex hi j) β _ a b, z.2)
      ((bandVector_radial _ _ _).1.trans_lt (by linarith))).2
      ⟨zS, hS, _, hlink, _, mem_walls_iff.2 ⟨hq₁, rfl⟩, a, b, ha, hb,
        congrArg Prod.fst (bandVector_eq hq₁ _ _), congrArg Prod.snd (bandVector_eq hq₁ _ _), h3'⟩

/-- The triples of a pushed stratum. -/
theorem mem_flatStrata_iff {j : Fin ((i₀ : ℕ) + 1)}
    {z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i₀.isLt.le)) l} :
    z ∈ flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β ↔
      0 ≤ z.1.1.1 (radialCoord k i₀) ∧
        movePush (radialCoord k i₀) W d z.1 ∈ cornerVectors p j β ∧
        (correctVec p i₀ A W d j β (movePush (radialCoord k i₀) W d z.1), z.2) ∈
          p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β := by
  rw [flatStrata_castLE]
  rfl

/-- **A shallower collar is pushed.** -/
theorem exists_isCollared_shallowWall (h : IsCorrectable p i₀ A W d) (hi : i < i₀)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      X.toStructured.IsCollared i j ε (flatStrata p i₀ A W d i.succ β)
        (flatStrata p i₀ A W d (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
        (shallowWall (radialCoord k i₀) W d (p.walls i j β)) := by
  obtain ⟨εc, hcc, hcpos, hcol⟩ := p.2.2.2.2.1 i j β
  obtain ⟨εs, hsc, hspos, hsh⟩ := exists_correctVec_shallow h hi j β
  refine ⟨fun t => min (εc t) (εs t), hcc.inf hsc, fun t ht => lt_min (hcpos t ht) (hspos t ht),
    fun z hlt => ?_⟩
  obtain ⟨hlc, hls⟩ := lt_min_iff.1 hlt
  have hc := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i₀ from hi) i₀.isLt
  have hne : radialCoord k i ≠ radialCoord k i₀ := fun he =>
    _root_.CobordismSingularities.radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _)
      (he ▸ hc)
  constructor
  · intro hz
    obtain ⟨h0, ⟨z₀, hz₀, hz₀1⟩, hz'⟩ :=
      (mem_flatStrata_iff (j := j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le)))).1 hz
    have hyi : (movePush (radialCoord k i₀) W d z.1).1.1 (radialCoord k i) =
        z.1.1.1 (radialCoord k i) := setPt_of_ne hne _ _
    obtain ⟨zS, -, zE, -, a, b, hq, ha, hra, -, -, hy⟩ := exists_bandVector hcol hz₀
      (show z₀.1.1.1 (radialCoord k i) < εc z₀.1.1.2 by rw [hz₀1, hyi]; exact hlc)
    rw [hz₀1] at hy hra
    rw [hyi] at hra
    have ht : zS.1.1.2 = z.1.1.2 := (congrArg (fun y : FamilyVector n l => y.1.2) hy).symm
    have hy₁ : zS.1 ∈ cornerVectors p
        (⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ : Fin ((i₀ : ℕ) + 1)) β := by
      obtain ⟨zq, hzq, hq1, -⟩ := mem_wallSource_iff.1 hq
      exact ⟨zq, hzq, hq1⟩
    obtain ⟨hsame, hC⟩ := hsh _ hq
    have hC := hC a b ha (by rw [ht, hra]; exact hls)
    rw [← hy] at hC
    obtain ⟨zS', hS', zE', hE', a', b', hq₁, -, -, hb', hval, hz''⟩ := exists_bandVector hcol hz'
      (show (correctVec p i₀ A W d _ β (movePush (radialCoord k i₀) W d z.1)).1.1
          (radialCoord k i) < εc (correctVec p i₀ A W d _ β
            (movePush (radialCoord k i₀) W d z.1)).1.2 by
        rw [hC, (bandVector_radial _ _ _).1, hra]
        exact hlc.trans_eq (congrArg εc (ht.symm.trans
          (congrArg (fun t : TotalInf n l => t.2) (correctVec_fst h hy₁).1).symm)))
    dsimp only at hz'' hval
    obtain ⟨hsrc, rfl, rfl⟩ := bandVector_injective hsame hq₁ (hC.symm.trans hz'')
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hsrc
    dsimp only at e1 e2
    let ynew : PointVector :=
      (update z.1.1.1 (radialCoord k i) 0, update z.1.2.1 (radialCoord k i) 0)
    obtain ⟨hw, hw', hw1, hw2⟩ := wallFun_proj hq
    have hm := movePush_update hne W d ynew z.1.1.2 z.1.2.2 (z.1.1.1 (radialCoord k i))
      (z.1.2.1 (radialCoord k i))
    simp only [ynew, update_idem, update_eq_self] at hm
    rw [show ((((z.1.1.1, z.1.1.2), (z.1.2.1, z.1.2.2))) : FamilyVector n l) = z.1 from rfl,
      hy] at hm
    simp only [bandVector, setCoord, wallImage, Prod.mk.injEq] at hm
    have hpush : pushPair (radialCoord k i₀) W (d z.1.1.2.2) ynew =
        wallFun p i j β (zS.1, zE.1.1) := Prod.ext
      (eq_of_update_eq hm.1.1.symm (by rw [(pushPair_of_ne _ W hne _ _).1, hw1]; simp [ynew]))
      (eq_of_update_eq hm.2.1.symm (by rw [(pushPair_of_ne _ W hne _ _).2, hw2]; simp [ynew]))
    let yS : FamilyVector n l :=
      ((update zS.1.1.1 (radialCoord k i₀) (z.1.1.1 (radialCoord k i₀)), z.1.1.2),
        (update zS.1.2.1 (radialCoord k i₀) (z.1.2.1 (radialCoord k i₀)), z.1.2.2))
    have hyS : movePush (radialCoord k i₀) W d yS = zS.1 := by
      have g1 := congrFun hw (radialCoord k i₀)
      have g2 := congrFun hw' (radialCoord k i₀)
      rw [indicator_of_mem hc, ← hpush, pushPair_fst_apply] at g1
      rw [indicator_of_mem hc, ← hpush, pushPair_snd_apply] at g2
      simp only [ynew, update_of_ne hne.symm] at g1 g2
      have hv : zS.1.2.2 = z.1.2.2 := (congrArg (fun y : FamilyVector n l => y.2.2) hy).symm
      simp only [movePush, setPt, yS, update_self, update_idem]
      rw [g1, g2, update_eq_self, update_eq_self, ← ht, ← hv]
    refine ⟨(yS, zS'.2), (mem_flatStrata_iff (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩)).2
      ⟨by simpa [yS] using h0, ?_⟩, zE', hE', ynew, ?_, a, b, ha, hb', ?_, ?_, hval.symm⟩
    · dsimp only
      rw [hyS, e1]
      exact ⟨hy₁, hS'⟩
    · refine ⟨by simpa [yS] using h0, ?_, by simp [ynew, yS, update_of_ne hne.symm],
        by simp [ynew, yS, update_of_ne hne.symm]⟩
      rw [mem_walls_iff]
      dsimp only
      rw [hyS, ← e2]
      exact ⟨hq, hpush.symm⟩
    · rw [single_add_eq_update (show ynew.1 (radialCoord k i) = 0 from update_self ..),
        update_idem, hra, update_eq_self]
    · rw [single_add_eq_update (show ynew.2 (radialCoord k i) = 0 from update_self ..),
        update_idem]
      have hb : b = (movePush (radialCoord k i₀) W d z.1).2.1 (radialCoord k i) := by
        rw [hy, (bandVector_radial _ _ _).2]
      rw [hb, show (movePush (radialCoord k i₀) W d z.1).2.1 (radialCoord k i) =
        z.1.2.1 (radialCoord k i) from update_of_ne hne _ _, update_eq_self]
  · rintro ⟨zS, hS, zE, hE, y, ⟨h0, hold, hr1, -⟩, a, b, ha, hb, h1, h2, h3'⟩
    obtain ⟨hq, hval⟩ := mem_walls_iff.1 hold
    dsimp only at h0 hr1 hq hval
    obtain ⟨-, hyS, hS'⟩ := (mem_flatStrata_iff (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩)).1 hS
    obtain ⟨-, -, hw1, hw2⟩ := wallFun_proj hq
    have hy1 : y.1 (radialCoord k i) = 0 := by
      rw [← hw1, hval, (pushPair_of_ne _ W hne _ _).1]
    have hy2 : y.2 (radialCoord k i) = 0 := by
      rw [← hw2, hval, (pushPair_of_ne _ W hne _ _).2]
    rw [single_add_eq_update hy1] at h1
    rw [single_add_eq_update hy2] at h2
    have ht : z.1.1.2 = zS.1.1.2 := (congrArg Prod.snd h1 :)
    rw [ht, show z.1.1.1 = update y.1 (radialCoord k i) a from congrArg Prod.fst h1,
      update_self] at hlc hls
    have hmove : movePush (radialCoord k i₀) W d z.1 = bandVector p i j β
        (movePush (radialCoord k i₀) W d zS.1, zE.1.1) a b := by
      rw [show z.1 = ((update y.1 (radialCoord k i) a, zS.1.1.2),
        (update y.2 (radialCoord k i) b, zS.1.2.2)) from Prod.ext h1 h2, movePush_update hne,
        ← hval]
      rfl
    obtain ⟨hsame, hC⟩ := hsh _ hq
    obtain ⟨w, hw⟩ := exists_mem_strata_bandVector (h.regular i j) hcol hq ha hlc b
    refine (mem_flatStrata_iff (j := j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le)))).2
      ⟨?_, ⟨_, hw, hmove.symm⟩, ?_⟩
    · rw [show z.1.1.1 = update y.1 (radialCoord k i) a from congrArg Prod.fst h1,
        update_of_ne hne.symm, hr1]
      exact h0
    · rw [hmove]
      refine (hcol _ ?_).2 ⟨_, hS', zE, hE, wallFun p i j β
        (correctVec p i₀ A W d ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ β
          (movePush (radialCoord k i₀) W d zS.1), zE.1.1), mem_walls_iff.2 ⟨hsame, rfl⟩, a, b, ha,
        hb, ?_, ?_, h3'⟩
      · dsimp only
        rw [hC a b ha hls, (bandVector_radial _ _ _).1]
        exact hlc.trans_eq
          (congrArg εc (congrArg (fun t : TotalInf n l => t.2) (correctVec_fst h hyS).1).symm)
      · exact (congrArg Prod.fst (hC a b ha hls)).trans
          (congrArg Prod.fst (bandVector_eq hsame _ _))
      · exact (congrArg Prod.snd (hC a b ha hls)).trans
          (congrArg Prod.snd (bandVector_eq hsame _ _))

end CobordismSingularities.Extend
