/-
Walls over the paired chords of the gaps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellPoints
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape
import Canon.Lemmas.SkeinStructure.Guts.BallSlabs
import Canon.Lemmas.SkeinStructure.Guts.SquareRim

/-!
# The walls

Two paired chords and the two segments between their ends make a closed curve on the sphere of
their ball, one for each parameter, and the curves of different pairs are disjoint.  So they are
the rims of disjoint slabs, whose squares are the walls.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.Mating.rim`: the curves on the rim of the square.

## Main results

* `SkeinStructure.Guts.DiscSystem.nonempty_wallFamily`: every mating has walls.
-/

open Set Metric Topology Filter TopManifold BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

private theorem turn_turn (r : Bool) (u : I) : turn r (turn r u) = u := by
  cases r <;> simp [turn]

private theorem turn_endPoint_bif (r e : Bool) :
    turn r (endPoint e) = endPoint (bif r then !e else e) := by
  cases r <;> cases e <;> simp [turn, endPoint]

private theorem continuous_turn (r : Bool) : Continuous (turn r) := by
  cases r
  exacts [continuous_id, unitInterval.continuous_symm]

/-- The point on the chord of a gap moves continuously with the parameters. -/
theorem continuous_gapSide (q : D.gaps) :
    Continuous fun p : ℝ × I => D.gapSide q p.1 p.2 := by
  refine (continuous_side _ _).comp (Continuous.subtype_mk ?_ _)
  simp only [rimAt, gapStart, gapStop, cellWidth, AffineMap.lineMap_apply_module]
  fun_prop

/-- The chord of a gap meets the rim of its disc at its ends only. -/
theorem norm_gapPoint_eq_one_iff (hD : D.IsPrime) (q : D.gaps) {t : ℝ} (ht : |t| ≤ 1) (u : I) :
    ‖(D.gapPoint q t u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hu
    have h0 : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu.1
    have h1 : (u : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hu.2
    have hmem : (D.gapPoint q t u : ℂ) ∈ openSegment ℝ
        (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 t q.1.2.2))
        (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 t q.1.2.2)) := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨u, ⟨h0, h1⟩, rfl⟩
    have := openSegment_subset_ball_of_ne (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le)
      (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le)
      (rimAt_gapStart_ne hD q.2.1.1 q.2.2.1 (q.2.1.2 _ q.2.2.1) ht) hmem
    exact (mem_ball_zero_iff.1 this).ne h
  · rintro (rfl | rfl) <;> simp [gapPoint, norm_rimAt]

/-- A point on the chords of the gaps determines the gap and both parameters. -/
theorem gapSide_inj (hX : IsPared P) (hD : D.IsPrime) {q q' : D.gaps} {t t' : ℝ} {u u' : I}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : D.gapSide q t u = D.gapSide q' t' u') :
    q' = q ∧ t' = t ∧ u' = u := by
  obtain ⟨hside, hz⟩ := side_inj h
  have h12 : (q'.1.2, t') = (q.1.2, t) := by
    by_contra hne
    exact disjoint_gapPoint hX hD (congrArg Prod.fst hside).symm ht ht' hne u u' hz
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h12
  obtain rfl : q' = q := Subtype.ext (Prod.ext hside.symm h1)
  refine ⟨rfl, rfl, Subtype.ext ?_⟩
  have hne := rimAt_gapStart_ne hD q'.2.1.1 q'.2.2.1 (q'.2.1.2 _ q'.2.2.1) ht
  exact ((AffineMap.lineMap_injective ℝ hne) (congrArg Subtype.val hz)).symm

/-- Whether a point of the square is on its rim. -/
private def OnRim (p : I × I) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

namespace Mating

variable (M : Mating D)

/-- The paired chords and the segments between their ends at the parameter `t`, on the rim of
the square. -/
def rim (q : D.gaps) (p : (I × I) × ℝ) : X :=
  if p.1.1 = 0 then D.gapSide q p.2 p.1.2
  else if p.1.1 = 1 then D.gapSide (M.mate q) p.2 (turn (M.rev q) p.1.2)
  else M.seg q (decide (p.1.2 = 1)) (p.2, p.1.1)

variable {M} {q : D.gaps} {t : ℝ}

/-- The first side is the chord of the gap. -/
theorem rim_zero (u : I) : M.rim q ((0, u), t) = D.gapSide q t u := by
  simp [rim]

/-- The second side is the paired chord. -/
theorem rim_one (u : I) :
    M.rim q ((1, u), t) = D.gapSide (M.mate q) t (turn (M.rev q) u) := by
  simp [rim]

/-- The other sides are the segments. -/
theorem rim_endPoint (ht : |t| ≤ 1) (e : Bool) (a : I) :
    M.rim q ((a, endPoint e), t) = M.seg q e (t, a) := by
  simp only [rim]
  split_ifs with h0 h1
  · rw [h0, M.seg_zero q e ht]
  · rw [h1, M.seg_one q e ht]
  · congr 1
    cases e <;> simp [endPoint]

/-- A point of the rim is on a chord, or inside a segment. -/
private theorem rim_cases (ht : |t| ≤ 1) {p : I × I} (hp : OnRim p) :
    (p.1 = 0 ∧ M.rim q (p, t) = D.gapSide q t p.2) ∨
      (p.1 = 1 ∧ M.rim q (p, t) = D.gapSide (M.mate q) t (turn (M.rev q) p.2)) ∨
      ∃ e, p.2 = endPoint e ∧ p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ M.rim q (p, t) = M.seg q e (t, p.1) := by
  obtain ⟨a, u⟩ := p
  by_cases h0 : a = 0
  · subst h0
    exact Or.inl ⟨rfl, rim_zero u⟩
  by_cases h1 : a = 1
  · subst h1
    exact Or.inr (Or.inl ⟨rfl, rim_one u⟩)
  obtain ⟨e, rfl⟩ : ∃ e, u = endPoint e := by
    rcases (hp.resolve_left h0).resolve_left h1 with h | h
    exacts [⟨false, by simpa [endPoint] using h⟩, ⟨true, by simpa [endPoint] using h⟩]
  exact Or.inr (Or.inr ⟨e, rfl, h0, h1, rim_endPoint ht e a⟩)

/-- The paired gap has the same rim, turned. -/
private theorem rim_mate (ht : |t| ≤ 1) {p : I × I} (hp : OnRim p) :
    M.rim (M.mate q) (p, t) =
      M.rim q ((unitInterval.symm p.1, turn (M.rev q) p.2), t) := by
  obtain ⟨a, u⟩ := p
  rcases rim_cases (M := M) (q := M.mate q) ht hp with ⟨h, e⟩ | ⟨h, e⟩ | ⟨c, h, -, -, e⟩
  · rw [e, show a = 0 from h]
    simp [rim_one, turn_turn]
  · rw [e, show a = 1 from h]
    simp [rim_zero, M.mate_mate, M.rev_mate]
  · rw [e, show u = endPoint c from h, turn_endPoint_bif, rim_endPoint ht]
    have := M.seg_mate q (bif M.rev q then !c else c) ht a
    cases hr : M.rev q <;> simpa [hr] using this

/-- **Rims meet only as the rims of paired gaps do.** -/
private theorem eq_of_rim_eq (hX : IsPared P) (hD : D.IsPrime) {q' : D.gaps} {t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {p p' : I × I} (hp : OnRim p) (hp' : OnRim p')
    (h : M.rim q (p, t) = M.rim q' (p', t')) :
    t' = t ∧ ((q' = q ∧ p' = p) ∨
      (q' = M.mate q ∧ p' = (unitInterval.symm p.1, turn (M.rev q) p.2))) := by
  have hseg : ∀ {q : D.gaps} {e : Bool} {t : ℝ} {a : I}, |t| ≤ 1 → a ≠ 0 → a ≠ 1 →
      ∀ r s v, M.seg q e (t, a) ≠ D.gapSide r s v :=
    fun ht h0 h1 r s v h => ((M.seg_mem _ _ ht _).2.2 ⟨_, _, _, h⟩).elim h0 h1
  obtain ⟨a, u⟩ := p
  obtain ⟨a', u'⟩ := p'
  rcases rim_cases (M := M) (q := q) ht hp with ⟨e0, e⟩ | ⟨e0, e⟩ | ⟨c, e0, n0, n1, e⟩ <;>
    rcases rim_cases (M := M) (q := q') ht' hp' with ⟨e0', e'⟩ | ⟨e0', e'⟩ | ⟨c', e0', n0', n1', e'⟩ <;>
    rw [e, e'] at h <;> simp only at e0 e0' h <;> subst e0 <;> subst e0'
  · obtain ⟨rfl, rfl, rfl⟩ := gapSide_inj hX hD ht ht' h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨hq, rfl, hu⟩ := gapSide_inj hX hD ht ht' h
    obtain rfl : q' = M.mate q := by rw [← hq, M.mate_mate]
    rw [M.rev_mate] at hu
    exact ⟨rfl, Or.inr ⟨rfl, by rw [← hu, turn_turn, unitInterval.symm_zero]⟩⟩
  · exact absurd h.symm (hseg ht' n0' n1' _ _ _)
  · obtain ⟨hq, rfl, hu⟩ := gapSide_inj hX hD ht ht' h
    exact ⟨rfl, Or.inr ⟨hq, by rw [hu, unitInterval.symm_one]⟩⟩
  · obtain ⟨hq, rfl, hu⟩ := gapSide_inj hX hD ht ht' h
    obtain rfl : q' = q := by rw [← M.mate_mate q', hq, M.mate_mate]
    refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
    rw [← turn_turn (M.rev q') u', hu, turn_turn]
  · exact absurd h.symm (hseg ht' n0' n1' _ _ _)
  · exact absurd h (hseg ht n0 n1 _ _ _)
  · exact absurd h (hseg ht n0 n1 _ _ _)
  · obtain ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := M.seg_inj ht ht' h
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, by rw [turn_endPoint_bif]⟩⟩

/-- The rims move continuously with the parameter. -/
private theorem continuousOn_rim (q : D.gaps) :
    ContinuousOn (M.rim q) ({p | OnRim p} ×ˢ Icc (-1) 1) := by
  have hside : ∀ c : I, IsClosed ({p | p.1.1 = c ∧ p.2 ∈ Icc (-1 : ℝ) 1} : Set ((I × I) × ℝ)) :=
    fun c => (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  have hend : ∀ c : I, IsClosed ({p | p.1.2 = c ∧ p.2 ∈ Icc (-1 : ℝ) 1} : Set ((I × I) × ℝ)) :=
    fun c => (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  have h0 : ContinuousOn (M.rim q) {p | p.1.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
    refine (((continuous_gapSide q).comp (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst))).continuousOn).congr ?_
    rintro ⟨⟨a, u⟩, t⟩ ⟨rfl : a = 0, -⟩
    exact rim_zero u
  have h1 : ContinuousOn (M.rim q) {p | p.1.1 = 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
    refine (((continuous_gapSide (M.mate q)).comp (continuous_snd.prodMk
      ((continuous_turn (M.rev q)).comp (continuous_snd.comp continuous_fst)))).continuousOn).congr ?_
    rintro ⟨⟨a, u⟩, t⟩ ⟨rfl : a = 1, -⟩
    exact rim_one u
  have he : ∀ e, ContinuousOn (M.rim q) {p | p.1.2 = endPoint e ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
    intro e
    refine (((M.seg q e).continuous.comp (continuous_snd.prodMk
      (continuous_fst.comp continuous_fst))).continuousOn).congr ?_
    rintro ⟨⟨a, u⟩, t⟩ ⟨rfl : u = endPoint e, ht⟩
    exact rim_endPoint (abs_le.2 ht) e a
  refine ((h0.union_of_isClosed h1 (hside _) (hside _)).union_of_isClosed
    ((he false).union_of_isClosed (he true) (hend _) (hend _)) ((hside _).union (hside _))
    ((hend _).union (hend _))).mono ?_
  rintro p ⟨h | h | h | h, ht⟩
  exacts [Or.inl (Or.inl ⟨h, ht⟩), Or.inl (Or.inr ⟨h, ht⟩),
    Or.inr (Or.inl ⟨by simpa [endPoint] using h, ht⟩),
    Or.inr (Or.inr ⟨by simpa [endPoint] using h, ht⟩)]

end Mating

/-- The ball of a gap. -/
private def gapBall (q : D.gaps) : Set X :=
  connectedComponentIn D.cut (D.gapSide q 0 0)

/-- **Every mating has walls.** -/
theorem nonempty_wallFamily (hX : IsPared P) (hD : D.IsPrime) (M : Mating D) :
    Nonempty (WallFamily M) := by
  classical
  have := hX.t2Space
  obtain ⟨h, hh⟩ := exists_squareChart
  let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : ℝ)
  have hgI : ∀ t, g t ∈ Ioo (-1 : ℝ) 1 := fun t => (orderIsoIooNegOneOne ℝ t).2
  let width : ℝ → ℝ := fun t => g t / 2
  have hwidth : ∀ t, |width t| ≤ 1 := fun t => by
    obtain ⟨h1, h2⟩ := hgI t
    exact abs_le.2 ⟨by simp only [width]; linarith, by simp only [width]; linarith⟩
  -- the bands
  set R := sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  let sq : ℂ → I × I := fun z =>
    if hz : ‖z‖ ≤ 1 then h.symm ⟨z, mem_closedBall_zero_iff.2 hz⟩ else (0, 0)
  have hsq : ∀ z : closedBall (0 : ℂ) 1, sq z = h.symm z := fun z => by
    simp only [sq, dif_pos (mem_closedBall_zero_iff.1 z.2)]
  have hsqc : ContinuousOn sq (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact h.symm.continuous.congr fun z => (hsq z).symm
  let β : D.gaps → ℂ × ℝ → X := fun q r => M.rim q (sq r.1, 2 * r.2)
  have hmem : ∀ r ∈ R, OnRim (sq r.1) ∧ |2 * r.2| ≤ 1 := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    refine ⟨?_, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    rw [hsq ⟨z, sphere_subset_closedBall hz⟩]
    exact (hh _).1 (by rw [h.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hz)
  have hβ : ∀ q, ContinuousOn (β q) R := fun q => by
    refine (M.continuousOn_rim q).comp ?_ fun r hr => ⟨(hmem r hr).1, abs_le.1 (hmem r hr).2⟩
    exact (hsqc.comp continuous_fst.continuousOn fun r hr => sphere_subset_closedBall hr.1).prodMk
      (by fun_prop)
  have hβeq : ∀ {q q' : D.gaps} {r r' : ℂ × ℝ}, r ∈ R → r' ∈ R → β q r = β q' r' →
      (q' = q ∧ r' = r) ∨ q' = M.mate q := by
    intro q q' r r' hr hr' e
    obtain ⟨h2, hcase⟩ := M.eq_of_rim_eq hX hD (hmem r hr).2 (hmem r' hr').2 (hmem r hr).1
      (hmem r' hr').1 e
    refine hcase.imp (fun ⟨hq, hp⟩ => ⟨hq, Prod.ext ?_ (by linarith)⟩) And.left
    rw [hsq ⟨r.1, sphere_subset_closedBall hr.1⟩, hsq ⟨r'.1, sphere_subset_closedBall hr'.1⟩] at hp
    exact congrArg Subtype.val (h.symm.injective hp)
  have hmate : ∀ q, M.mate q ≠ q := fun q e => M.mate_side_ne q (by rw [e])
  have hβi : ∀ q, InjOn (β q) R := fun q r hr r' hr' e =>
    ((hβeq hr hr' e).resolve_right fun hq => hmate q hq.symm).2.symm
  -- the rims are on the spheres of the balls
  have hrimT : ∀ q (p : I × I) (t : ℝ), |t| ≤ 1 → OnRim p → M.rim q (p, t) ∈ D.cut ∩
      (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) := fun q p t ht hp => by
    rcases Mating.rim_cases (M := M) (q := q) ht hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨c, -, -, -, e⟩ <;> rw [e]
    iterate 2 exact ⟨side_mem_cut _ _ _, Or.inr (mem_iUnion₂.2 ⟨_, _, mem_range_self _⟩)⟩
    obtain ⟨hF, hP, -⟩ := M.seg_mem q c ht p.1
    exact ⟨(face_subset _ hF).2, Or.inl (hX.subset_boundary hP.1)⟩
  have hRpre : IsPreconnected R :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod isPreconnected_Icc
  have hrimB : ∀ q (p : I × I) (t : ℝ), |t| ≤ 1 → OnRim p → M.rim q (p, t) ∈ gapBall q := by
    intro q p t ht hp
    have key : ∀ (p : I × I) (t : ℝ), |t| ≤ 1 → OnRim p → M.rim q (p, t) ∈ β q '' R :=
      fun p t ht hp => ⟨(h p, t / 2), ⟨mem_sphere_zero_iff_norm.2 ((hh p).2 hp),
        by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, by
        simp only [β, hsq, h.symm_apply_apply]
        congr 2
        ring⟩
    refine (hRpre.image _ (hβ q)).subset_connectedComponentIn ?_ ?_ (key p t ht hp)
    · rw [← Mating.rim_zero (M := M)]
      exact key _ _ (by simp) (Or.inl rfl)
    · rintro _ ⟨r, hr, rfl⟩
      exact (hrimT _ _ _ (hmem r hr).2 (hmem r hr).1).1
  have hball : ∀ q, gapBall (M.mate q) = gapBall q := fun q => by
    have h1 := hrimB q (1, turn (M.rev q) 0) 0 (by simp) (Or.inr (Or.inl rfl))
    rw [Mating.rim_one, turn_turn] at h1
    exact (connectedComponentIn_eq h1).symm
  -- one slab for each pair
  let e := (Finite.exists_equiv_fin D.gaps).choose_spec.some
  let lead : D.gaps → Prop := fun q => e q < e (M.mate q)
  have hlead : ∀ q, ¬ lead q → lead (M.mate q) := fun q hq => by
    show e (M.mate q) < e (M.mate (M.mate q))
    rw [M.mate_mate]
    exact lt_of_le_of_ne (not_lt.1 hq) fun h => hmate q (e.injective h)
  have hlead' : ∀ q, lead q → ¬ lead (M.mate q) := fun q hq hq' => by
    have h' : e (M.mate q) < e (M.mate (M.mate q)) := hq'
    rw [M.mate_mate] at h'
    exact lt_asymm hq h'
  have := Fintype.ofFinite D.gaps
  let T : Set X := boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)
  have hslabs : ∀ K : Set X, ∃ c : D.gaps → closedBall (0 : ℂ) 1 × ℝ → X,
      ∀ q, lead q → gapBall q = K → (IsEmbedding (c q) ∧ range (c q) ⊆ K ∧
        IsClosed (K \ range (c q)) ∧ (∀ p, c q p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) ∧
        ∀ p, ‖(p.1 : ℂ)‖ = 1 → c q p = β q (p.1, g p.2 / 4)) ∧
        ∀ q', lead q' → gapBall q' = K → q' ≠ q → Disjoint (range (c q)) (range (c q')) := by
    intro K
    by_cases hK : ∃ q : D.gaps, gapBall q = K
    swap
    · exact ⟨fun q p => β q (p.1, 0), fun q _ hq => absurd ⟨q, hq⟩ hK⟩
    obtain ⟨q₀, rfl⟩ := hK
    obtain ⟨c, hc, hd⟩ := exists_disjoint_slabs
      (B := gapBall q₀) (isBallPair_component hX.isManifold (side_mem_cut _ _ _)) β
      (Finset.univ.filter fun q => lead q ∧ gapBall q = gapBall q₀)
      (fun q _ => hβ q) (fun q _ => hβi q)
      (fun q hq r hr => ⟨(Finset.mem_filter.1 hq).2.2 ▸
          hrimB _ _ _ (hmem r hr).2 (hmem r hr).1,
        (hrimT _ _ _ (hmem r hr).2 (hmem r hr).1).2⟩)
      (fun q hq q' hq' hne => disjoint_left.2 fun x ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩ => by
        rcases hβeq hr hr' (hx.trans hx'.symm) with ⟨h, -⟩ | h
        · exact hne h.symm
        · subst h
          exact hlead' q (Finset.mem_filter.1 hq).2.1 (Finset.mem_filter.1 hq').2.1)
    refine ⟨c, fun q hq hqK => ?_⟩
    have hm : q ∈ Finset.univ.filter fun q => lead q ∧ gapBall q = gapBall q₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hqK⟩
    obtain ⟨c1, c2, c3, c4, -, c6⟩ := hc q hm
    exact ⟨⟨c1, c2, c3, c4, c6⟩, fun q' hq' hqK' hne => hd hm
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq', hqK'⟩) hne.symm⟩
  choose c hc using hslabs
  let slab : D.gaps → (I × I) × ℝ → X := fun q p => c (gapBall q) q (h p.1, p.2)
  let flip : Bool → ((I × I) × ℝ) ≃ₜ ((I × I) × ℝ) := fun r =>
    { toFun := fun p => ((unitInterval.symm p.1.1, turn r p.1.2), p.2)
      invFun := fun p => ((unitInterval.symm p.1.1, turn r p.1.2), p.2)
      left_inv := fun p => by simp [turn_turn]
      right_inv := fun p => by simp [turn_turn]
      continuous_toFun := by have := continuous_turn r; fun_prop
      continuous_invFun := by have := continuous_turn r; fun_prop }
  let wall : D.gaps → (I × I) × ℝ → X := fun q =>
    if lead q then slab q else slab (M.mate q) ∘ flip (M.rev q)
  have hwl : ∀ q, lead q → wall q = slab q := fun q hq => if_pos hq
  have hwn : ∀ q, ¬ lead q → wall q = slab (M.mate q) ∘ flip (M.rev q) := fun q hq => if_neg hq
  have hflip : ∀ (r : Bool) (p : (I × I) × ℝ), OnRim ((flip r) p).1 ↔ OnRim p.1 := by
    rintro r ⟨⟨a, u⟩, t⟩
    cases r <;>
      simp [flip, OnRim, turn, unitInterval.symm_eq_zero, unitInterval.symm_eq_one] <;> tauto
  have hrange : ∀ q, ∃ q', lead q' ∧ gapBall q' = gapBall q ∧ range (wall q) = range (slab q') ∧
      (q' = q ∨ q' = M.mate q) := fun q => by
    by_cases hq : lead q
    · exact ⟨q, hq, rfl, by rw [hwl q hq], Or.inl rfl⟩
    · exact ⟨M.mate q, hlead q hq, hball q,
        by rw [hwn q hq, (flip (M.rev q)).surjective.range_comp], Or.inr rfl⟩
  have hslab : ∀ q, range (slab q) = range (c (gapBall q) q) := fun q =>
    ((h.surjective.prodMap Function.surjective_id).range_comp (c (gapBall q) q))
  have hsub : ∀ q, range (wall q) ⊆ gapBall q := fun q => by
    obtain ⟨q', hq', hb, hr, -⟩ := hrange q
    rw [hr, hslab, ← hb]
    exact (hc _ q' hq' rfl).1.2.1
  have hwT : ∀ q p, (wall q p ∈ T ↔ OnRim p.1) ∧
      (OnRim p.1 → wall q p = M.rim q (p.1, width p.2)) := by
    have key : ∀ q, lead q → ∀ p, (slab q p ∈ T ↔ OnRim p.1) ∧
        (OnRim p.1 → slab q p = M.rim q (p.1, width p.2)) := fun q hq p => by
      obtain ⟨⟨-, -, -, hT, hβ'⟩, -⟩ := hc _ q hq rfl
      refine ⟨(hT _).trans (hh _), fun hp => ?_⟩
      show c (gapBall q) q (h p.1, p.2) = _
      rw [hβ' (h p.1, p.2) ((hh _).2 hp)]
      simp only [β, hsq, h.symm_apply_apply, width]
      congr 2
      ring
    intro q p
    by_cases hq : lead q
    · rw [hwl q hq]
      exact key q hq p
    · rw [hwn q hq]
      obtain ⟨k1, k2⟩ := key _ (hlead q hq) (flip (M.rev q) p)
      refine ⟨k1.trans (hflip _ _), fun hp => (k2 ((hflip _ _).2 hp)).trans ?_⟩
      have e := Mating.rim_mate (M := M) (q := q) (t := width p.2) (hwidth _)
        ((hflip (M.rev q) p).2 hp)
      simpa [flip, turn_turn] using e
  have hwrim : ∀ q p, OnRim p.1 → wall q p = M.rim q (p.1, width p.2) := fun q p => (hwT q p).2
  have hbd : ∀ q p, wall q p ∈ boundary 3 X → p.1.2 = 0 ∨ p.1.2 = 1 := fun q p hb => by
    have hp := (hwT q p).1.1 (Or.inl hb)
    rw [hwrim q p hp] at hb
    rcases Mating.rim_cases (M := M) (q := q) (hwidth p.2) hp with
      ⟨-, e⟩ | ⟨-, e⟩ | ⟨b, hb', -, -, -⟩
    · rw [e] at hb
      exact (norm_gapPoint_eq_one_iff hD q (hwidth _) _).1 ((D.slab_mem_boundary_iff _ _).1 hb)
    · rw [e] at hb
      have := (norm_gapPoint_eq_one_iff hD _ (hwidth _) _).1 ((D.slab_mem_boundary_iff _ _).1 hb)
      revert this
      cases M.rev q <;> simp [turn, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
    · cases b <;> simp [hb', endPoint]
  have hwend : ∀ q p, (p.1.2 = 0 ∨ p.1.2 = 1) → ∃ e, p.1.2 = endPoint e ∧
      wall q p = M.seg q e (width p.2, p.1.1) := fun q p hp => by
    obtain ⟨e, he⟩ : ∃ e, p.1.2 = endPoint e := by
      rcases hp with h | h
      exacts [⟨false, by simpa [endPoint] using h⟩, ⟨true, by simpa [endPoint] using h⟩]
    refine ⟨e, he, ?_⟩
    rw [hwrim q p (Or.inr (Or.inr hp))]
    conv_lhs => rw [show p.1 = (p.1.1, endPoint e) from Prod.ext rfl he]
    exact Mating.rim_endPoint (hwidth _) e _
  refine ⟨{
    width := width
    wall := wall
    continuous_width := ?_
    strictMono_width := ?_
    width_zero := ?_
    abs_width_le := hwidth
    isEmbedding_wall := fun q => ?_
    isOpen_wall := fun q => ?_
    range_wall_subset := hsub
    wall_left := fun q u t => (hwrim q _ (Or.inl rfl)).trans (Mating.rim_zero _)
    wall_right := fun q u t => (hwrim q _ (Or.inr (Or.inl rfl))).trans (Mating.rim_one _)
    wall_end := fun q b a t => (hwrim q _ (Or.inr (Or.inr (by cases b <;> simp [endPoint])))).trans
      (Mating.rim_endPoint (hwidth _) _ _)
    wall_mate := fun q a u t => ?_
    mem_boundary_iff := fun q p => ⟨hbd q p, fun hp => ?_⟩
    mem_iff := fun q p => ⟨fun hp => hbd q p (hX.subset_boundary hp), fun hp => ?_⟩
    notMem_parabolic := fun q p hp => ?_
    side_mem := fun q p ⟨i, b, z, hz⟩ => ?_
    disjoint_wall := fun q q' h1 h2 => ?_ }⟩
  · exact (continuous_subtype_val.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous).div_const 2
  · exact fun a b hab => div_lt_div_of_pos_right
      (show g a < g b from (orderIsoIooNegOneOne ℝ).strictMono hab) two_pos
  · have h0 : g 0 = 0 := by
      simp only [g, orderIsoIooNegOneOne]
      exact zero_div (1 + |(0 : ℝ)|)
    simp [width, h0]
  · have key : ∀ q, lead q → IsEmbedding (slab q) := fun q hq =>
      (hc _ q hq rfl).1.1.comp (h.isEmbedding.prodMap IsEmbedding.id)
    by_cases hq : lead q
    · exact (hwl q hq).symm ▸ key q hq
    · exact (hwn q hq).symm ▸ (key _ (hlead q hq)).comp (flip (M.rev q)).isEmbedding
  · obtain ⟨q', hq', hb, hr, -⟩ := hrange q
    obtain ⟨⟨-, hK, hcl, -, -⟩, -⟩ := hc _ q' hq' rfl
    rw [hr, hslab, show range (c (gapBall q') q') =
        gapBall q' \ (gapBall q' \ range (c (gapBall q') q')) by
      rw [sdiff_sdiff_cancel_left hK], preimage_sdiff]
    refine IsOpen.sdiff (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      (hcl.preimage continuous_subtype_val)
    rw [mem_nhds_subtype_iff_nhdsWithin, image_preimage_eq_inter_range, Subtype.range_coe]
    refine inter_mem ?_ self_mem_nhdsWithin
    rw [gapBall, connectedComponentIn_eq hx]
    exact connectedComponentIn_cut_mem_nhdsWithin hX.isManifold x.2
  · by_cases hq : lead q
    · rw [hwl q hq, hwn _ (hlead' q hq)]
      simp [flip, M.mate_mate, M.rev_mate]
    · rw [hwl _ (hlead q hq), hwn q hq]
      simp [flip, turn_turn]
  · obtain ⟨e, -, he⟩ := hwend q p hp
    exact he ▸ hX.subset_boundary (M.seg_mem q e (hwidth _) _).2.1.1
  · obtain ⟨e, -, he⟩ := hwend q p hp
    exact he ▸ (M.seg_mem q e (hwidth _) _).2.1.1
  · have hb : wall q p ∈ boundary 3 X := closure_minimal sdiff_subset
      (isClosed_boundary_of_forall_exists_chart hX.isManifold.exists_halfSpace_chart) hp
    obtain ⟨e, -, he⟩ := hwend q p (hbd q p hb)
    exact (M.seg_mem q e (hwidth _) _).2.1.2 (he ▸ hp)
  · have hp := (hwT q p).1.1 (hz ▸ Or.inr (mem_iUnion₂.2 ⟨i, b, mem_range_self z⟩))
    rw [hwrim q p hp] at hz
    rcases Mating.rim_cases (M := M) (q := q) (hwidth p.2) hp with
      ⟨e0, -⟩ | ⟨e0, -⟩ | ⟨c, -, -, -, e⟩
    · exact Or.inl e0
    · exact Or.inr e0
    · exact (M.seg_mem q c (hwidth _) _).2.2 ⟨i, b, z, e ▸ hz⟩
  · obtain ⟨r, hr, hb, hrr, hrq⟩ := hrange q
    obtain ⟨r', hr', hb', hrr', hrq'⟩ := hrange q'
    rw [hrr, hrr', hslab, hslab]
    have hne : r' ≠ r := by
      rintro rfl
      rcases hrq with rfl | rfl <;> rcases hrq' with e | e
      · exact h1 e.symm
      · exact h2 ((M.mate_mate q').symm.trans (congrArg M.mate e.symm))
      · exact h2 e.symm
      · exact h1 ((M.mate_mate q').symm.trans ((congrArg M.mate e.symm).trans (M.mate_mate q)))
    by_cases hK : gapBall r' = gapBall r
    · rw [hK]
      exact (hc _ r hr rfl).2 r' hr' hK hne
    · refine Disjoint.mono (hc _ r hr rfl).1.2.1 (hc _ r' hr' rfl).1.2.1
        (disjoint_left.2 fun x hx hx' => hK ?_)
      exact (connectedComponentIn_eq hx').trans (connectedComponentIn_eq hx).symm

end SkeinStructure.Guts.DiscSystem

end
