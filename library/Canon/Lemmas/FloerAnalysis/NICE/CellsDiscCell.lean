/-
Maps of the square onto the closed regions of a nice pair with their edges as sides.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscSquare
import Canon.Lemmas.FloerAnalysis.NICE.CellsEdge
import Canon.Lemmas.Surface.PolygonSurface.DiscPolygon

/-!
# Cells

A cell map of a corner carries the square onto the closed region of the corner and its sides onto
the edges met from that corner on, each at the time of its points.  For a square region it is one
to one inside, for a bigon region it folds the square twice by the half turn.  A closed region
that is an embedded disc with the edges in its boundary circle has one.

## Main results

* `FloerAnalysis.Cells.CurvePair.IsCellMap`: the cell maps.
* `FloerAnalysis.Cells.CurvePair.exists_isCellMap`: existence.
-/

noncomputable section

open Set Metric Topology Surface
open scoped Real

namespace FloerAnalysis.Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- A map of the square about the origin onto the closed region of a corner, with the edges of
the following corners as sides, one to one inside up to the half turn at a bigon. -/
structure IsCellMap (a : P.Dart) (Q : ℂ → S) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn Q (box 1 1)
  /-- Its sides are the edges. -/
  apply_squareSide : ∀ (k : ℕ), ∀ y ∈ Icc (-1 : ℝ) 1,
    Q (squareSide k y) = P.edgePath ((⇑P.dartMap.next)^[k] a) (sideTime y)
  /-- The open square covers the region. -/
  image_interior : Q '' interior (box 1 1) = P.cornerRegion a
  /-- The square covers the closed region. -/
  image_box : Q '' box 1 1 = closure (P.cornerRegion a)
  /-- Inside only a half turn at a bigon keeps the image. -/
  fibre : ∀ v ∈ interior (box 1 1), ∀ w ∈ interior (box 1 1), Q v = Q w →
    w = v ∨ (P.dartMap.next (P.dartMap.next a) = a ∧ w = -v)
  /-- At a bigon the half turn keeps the image. -/
  apply_neg : P.dartMap.next (P.dartMap.next a) = a → ∀ v ∈ box 1 1, Q (-v) = Q v

variable {P}

/-- Read from the opposite corner a cell map is turned by a half turn. -/
theorem IsCellMap.opposite {a : P.Dart} {Q : ℂ → S} (hQ : P.IsCellMap a Q) :
    P.IsCellMap (P.dartMap.next (P.dartMap.next a)) fun v => Q (-v) := by
  have hneg : (fun v : ℂ => -v) '' box 1 1 = box 1 1 :=
    Subset.antisymm (image_subset_iff.2 fun v hv => neg_mem_box hv)
      fun v hv => ⟨-v, neg_mem_box hv, neg_neg v⟩
  have hint : ∀ v ∈ interior (box (1 : ℝ) 1), -v ∈ interior (box (1 : ℝ) 1) := fun v hv => by
    simpa [mem_interior_box] using hv
  have hint' : (fun v : ℂ => -v) '' interior (box 1 1) = interior (box 1 1) :=
    Subset.antisymm (image_subset_iff.2 hint) fun v hv => ⟨-v, hint v hv, neg_neg v⟩
  have hreg : P.cornerRegion (P.dartMap.next (P.dartMap.next a)) = P.cornerRegion a := by
    rw [P.cornerRegion_next, P.cornerRegion_next]
  refine ⟨hQ.continuousOn.comp continuous_neg.continuousOn fun v hv => neg_mem_box hv,
    fun k y hy => ?_, ?_, ?_, fun v hv w hw h => ?_, fun h v hv => ?_⟩
  · rw [show -squareSide k y = squareSide (k + 2) y by rw [squareSide, squareSide, pow_add, Complex.I_sq]; ring, hQ.apply_squareSide _ y hy,
      Function.iterate_add_apply]
    rfl
  · rw [← image_image Q, hint', hQ.image_interior, hreg]
  · rw [← image_image Q, hneg, hQ.image_box, hreg]
  · rcases hQ.fibre _ (hint v hv) _ (hint w hw) h with e | ⟨e, e'⟩
    · exact Or.inl (neg_injective e)
    · exact Or.inr ⟨by rw [e, e], neg_injective e'⟩
  · refine hQ.apply_neg ?_ (-v) (neg_mem_box hv)
    exact P.dartMap.next.injective (P.dartMap.next.injective h)

/-- A corner ends its edge where the next corner starts. -/
theorem edgePath_one_eq_next (a : P.Dart) :
    P.edgePath a 1 = P.edgePath (P.dartMap.next a) 0 := by
  rw [P.edgePath_one, P.edgePath_zero, P.dartMap_next]

variable (P)

/-- **Cell maps exist**: a closed region that is an embedded disc, with the edges of the orbit of
a bigon or square corner in its circle and the crossings of the orbit distinct, has a cell map. -/
theorem exists_isCellMap {a : P.Dart} {n : ℕ} (hn : n = 2 ∨ n = 4)
    (hper : ∀ k : ℕ, (⇑P.dartMap.next)^[k] a = a ↔ n ∣ k)
    (hinj : ∀ k < n, ∀ l < n,
      ((⇑P.dartMap.next)^[k] a).1 = ((⇑P.dartMap.next)^[l] a).1 → k = l)
    {Φ : ℂ → S} (hΦ : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (closedBall 0 1))
    (hball : Φ '' ball 0 1 = P.cornerRegion a)
    (hclosed : Φ '' closedBall 0 1 = closure (P.cornerRegion a))
    (hedge : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      P.edgePath ((⇑P.dartMap.next)^[k] a) t ∈ Φ '' sphere 0 1) :
    ∃ Q, P.IsCellMap a Q := by
  classical
  have : NeZero n := ⟨by omega⟩
  set D := closure (P.cornerRegion a)
  set B := Φ '' sphere 0 1
  have hBD : B ⊆ D := hclosed ▸ image_mono sphere_subset_closedBall
  -- the ball pair
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ D := fun z hz =>
    hclosed ▸ mem_image_of_mem Φ hz
  let g : closedBall (0 : ℂ) 1 → D := fun z => ⟨Φ z, hmem z z.2⟩
  have hgbij : Function.Bijective g := by
    refine ⟨fun z w h => Subtype.ext (hΦi z.2 w.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨z, hz, rfl⟩ := hclosed.symm ▸ hx
    exact ⟨⟨z, hz⟩, rfl⟩
  let eD := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgbij)
    (hΦ.domRestrict.subtype_mk fun z => hmem z z.2)
  have hpair : BallCut.IsBallPair ℂ D B := by
    refine ⟨eD.symm, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := eD.surjective x
    rw [eD.symm_apply_apply]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = (z : ℂ) := hΦi (sphere_subset_closedBall hw) z.2 hwz
      exact this ▸ mem_sphere_zero_iff_norm.1 hw
    · exact fun h => ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
  -- the arcs
  set N := (⇑P.dartMap.next) with hN
  have hmod : ∀ k : ℕ, N^[k % n] a = N^[k] a := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k n, Function.iterate_add_apply,
      (hper (n * (k / n))).2 (dvd_mul_right _ _)]
  set c : Fin n → ℝ → S := fun l => P.edgePath (N^[l] a)
  have hjoin : ∀ l, c l 1 = c (l + 1) 0 := fun l => by
    simp only [c, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [hmod, Function.iterate_succ_apply']
    exact edgePath_one_eq_next _
  set label : S → S ⊕ Set P.Dart := fun q =>
    if q ∈ P.crossings then Sum.inl q else Sum.inr {b | ∃ t ∈ Ioo (0 : ℝ) 1, P.edgePath b t = q}
  set v : Fin n → S ⊕ Set P.Dart := fun l => Sum.inl ((N^[l] a).1 : S)
  set e : Fin n → S ⊕ Set P.Dart := fun l => Sum.inr {N^[l] a, P.flipDart (N^[l] a)}
  have hv : ∀ l, label (c l 0) = v l := fun l => by
    simp only [label, c, v, P.edgePath_zero, if_pos (N^[l] a).1.2]
  have he : ∀ l, ∀ t ∈ Ioo (0 : ℝ) 1, label (c l t) = e l := fun l t ht => by
    simp only [label, c, e, if_neg (P.edgePath_not_mem_crossings _ ht)]
    congr 1
    ext b
    constructor
    · rintro ⟨s, hs, h⟩
      rcases P.eq_or_eq_flipDart_of_edgePath_eq ht hs h.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨t, ht, rfl⟩
      · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          rw [P.edgePath_flipDart, sub_sub_cancel]⟩
  have hidx : ∀ {k l : Fin n}, (N^[k] a).1 = (N^[l] a).1 → k = l := fun h =>
    Fin.ext (hinj _ (Fin.is_lt _) _ (Fin.is_lt _) h)
  have hlab : Function.Injective (Sum.elim v e) := by
    rintro (k | k) (l | l) h <;> simp only [Sum.elim_inl, Sum.elim_inr, v, e, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg _ (hidx (Subtype.ext h))
    · by_contra hne
      have hkl : k ≠ l := fun e => hne (congrArg _ e)
      have hk : N^[k] a ∈ ({N^[l] a, P.flipDart (N^[l] a)} : Set P.Dart) := h ▸ mem_insert _ _
      rcases hk with hk | hk
      · exact hkl (hidx (congrArg Prod.fst hk))
      have h1 : ∀ i : Fin n, (P.flipDart (N^[i] a)).1 = (N^[(i + 1 : Fin n)] a).1 := fun i => by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hmod, Function.iterate_succ_apply',
          hN, P.dartMap_next]
      have e1 : k = l + 1 := hidx ((congrArg Prod.fst hk).trans (h1 l))
      have e2 : l = k + 1 := hidx (by
        rw [← h1, hk, P.flipDart_flipDart])
      rcases hn with rfl | rfl
      · have e3 : N (N^[l] a) = P.flipDart (N^[l] a) := by
          rw [← hk, e1, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hmod,
            Function.iterate_succ_apply']
        rw [hN, P.dartMap_next, Prod.ext_iff] at e3
        simp at e3
        exact absurd e3 (by decide)
      · rw [e1] at e2
        rw [Fin.ext_iff, Fin.val_add, Fin.val_add, Fin.val_one'] at e2
        omega
  obtain ⟨h, hc, hhi, hhD, hhB, hrim⟩ := Surface.exists_polygon_of_arcs hpair c
    (fun l => (P.continuous_edgePath _).continuousOn)
    (fun l t ht t' ht' => P.eq_of_edgePath_eq _ ht ht')
    (fun l t ht => ⟨hBD (hedge l t ht), hedge l t ht⟩) hjoin label v e hv he hlab
  -- the map of the square
  set m := 4 / n
  have hm : n * m = 4 ∧ m ≠ 0 := by rcases hn with rfl | rfl <;> simp [m]
  have hpow : ∀ {z : ℂ}, z ∈ box 1 1 → squareCoord z ^ m ∈ closedBall (0 : ℂ) 1 := fun hz => by
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (squareCoord_mem_closedBall hz))
  have hpowb : ∀ {z : ℂ}, z ∈ interior (box 1 1) → squareCoord z ^ m ∈ ball (0 : ℂ) 1 := fun hz => by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (squareCoord_mem_ball hz)) hm.2
  have hdiv : m = 1 ∧ n = 4 ∨ m = 2 ∧ n = 2 := by rcases hn with rfl | rfl <;> simp [m]
  have hsurj : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ z ∈ box 1 1, squareCoord z ^ m = w := by
    intro w hw
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, u ^ m = w := IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hm.2)
    obtain ⟨z, hz, hzu⟩ := exists_squareCoord_eq (w := u) (by
      rw [mem_closedBall_zero_iff, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hm.2] at hw
      simpa using hw)
    exact ⟨z, hz, by rw [hzu]⟩
  have hin : ∀ {z : ℂ}, z ∈ box 1 1 → squareCoord z ^ m ∈ ball (0 : ℂ) 1 →
      z ∈ interior (box 1 1) := fun {z} _ hb => by
    rw [mem_ball_zero_iff, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) hm.2,
      norm_squareCoord, ← mem_ball_zero_iff,
      ← image_boxHomeomorph_interior (ha := one_pos) (hb := one_pos)] at hb
    exact (Homeomorph.injective _).mem_set_image.1 hb
  have hR : h '' ball 0 1 = P.cornerRegion a := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ : h z ∈ Φ '' closedBall 0 1 := by
        rw [hclosed]; exact hhD ▸ mem_image_of_mem h (ball_subset_closedBall hz)
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with h1 | h1
      · exact absurd ⟨w, mem_sphere_zero_iff_norm.2 h1, hwz⟩ (hhB z hz)
      · exact hball ▸ ⟨w, mem_ball_zero_iff.2 h1, hwz⟩
    · intro hx
      obtain ⟨z, hz, hzx⟩ : x ∈ h '' closedBall 0 1 := hhD.symm ▸ subset_closure hx
      refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_),
        hzx⟩
      obtain ⟨t, ht, rfl⟩ := exists_rim_eq (NeZero.ne n) h1
      obtain ⟨w, hw, hwx⟩ := hball.symm ▸ hx
      have hl : ⌊t⌋₊ < n := (Nat.floor_lt ht.1).2 ht.2
      have hu : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [Nat.floor_le ht.1], by linarith [Nat.lt_floor_add_one t]⟩
      have e1 := hrim ⟨_, hl⟩ _ hu
      simp only [add_sub_cancel] at e1
      obtain ⟨w', hw', hwx'⟩ := hedge ⌊t⌋₊ _ hu
      have : w = w' := hΦi (ball_subset_closedBall hw) (sphere_subset_closedBall hw')
        (by rw [hwx, hwx', ← hzx, e1])
      rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw'] at hw
      exact lt_irrefl _ hw
  have hbigon : P.dartMap.next (P.dartMap.next a) = a ↔ n = 2 := by
    rcases hn with rfl | rfl
    · exact iff_of_true ((hper 2).2 dvd_rfl) rfl
    · exact iff_of_false (fun h => absurd ((hper 2).1 h) (by decide)) (by decide)
  refine ⟨fun z => h (squareCoord z ^ m),
    hc.comp (continuous_squareCoord.pow m).continuousOn fun z hz => hpow hz, fun k y hy => ?_,
    ?_, ?_, fun z hz w hw he => ?_, fun hb z hz => ?_⟩
  · have hu := sideTime_mem_Icc hy
    have e1 : squareCoord (squareSide k y) ^ m = rim n (((k % n : ℕ) : ℝ) + sideTime y) := by
      rw [squareCoord_squareSide k hy, rim_mod_add (NeZero.ne n)]
      rcases hdiv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · rw [pow_one]
      · exact rim_two_mul_sq 2 _
    rw [e1, hrim ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ _ hu]
    simp only [c, hmod]
    rfl
  · rw [← image_image h, ← hR]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun z hz => hpowb hz) fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hsurj w (ball_subset_closedBall hw)
    exact ⟨z, hin hz hw, rfl⟩
  · rw [← image_image h, show closure (P.cornerRegion a) = D from rfl, ← hhD]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 fun z hz => hpow hz) hsurj
  · have e := hhi (hpow (interior_subset hz)) (hpow (interior_subset hw)) he
    rcases hdiv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at e
    · rw [pow_one, pow_one] at e
      exact Or.inl (injective_squareCoord e).symm
    · rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e | e
      · exact Or.inl (injective_squareCoord e).symm
      · refine Or.inr ⟨hbigon.2 h2, ?_⟩
        rw [← squareCoord_neg] at e
        exact (neg_eq_iff_eq_neg.1 (injective_squareCoord e).symm)
  · have h1 : m = 2 := by rw [show m = 4 / n from rfl, hbigon.1 hb]
    simp only [squareCoord_neg, h1, neg_sq]

end CurvePair

end FloerAnalysis.Cells
