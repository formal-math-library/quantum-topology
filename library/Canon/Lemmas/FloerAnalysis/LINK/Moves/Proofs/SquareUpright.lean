/-
Upright upper axes in the square.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareFlatten

/-!
# Upright upper axes

The upper axes of a state with flat lower axes are straightened one after the other.  Along a
shortest stair through the square off the other upper axes the first vertical segment is split
off by a short inserted lower pair, whose further point is then pushed to the next corner: this
adds a flat lower axis and an upright upper one and shortens the stair.

## Main definitions

* `FloerAnalysis.Link.IsUpright π α β T`: the upper axes of the pairs in `T` are vertical.

## Main results

* `FloerAnalysis.Link.ReachesDrawing.exists_upright`: flat lower and upright upper axes.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)

/-- The upper axes of the pairs in `T` are vertical segments. -/
def IsUpright {k : ℕ} (π : Equiv.Perm (Fin k)) (α β : Fin k → ℂ → ℂ) (T : Finset (Fin k)) : Prop :=
  ∀ i ∈ T, (α i 1).re = (α (π i) (-1)).re ∧
    β i '' axisSeg = segment ℝ (α i 1) (α (π i) (-1))

/-- More pairs may share abscissae. -/
theorem IsFlat.mono {k : ℕ} {π : Equiv.Perm (Fin k)} {α : Fin k → ℂ → ℂ} {T T' : Finset (Fin k)}
    (h : IsFlat π α T) (hT : T ⊆ T') : IsFlat π α T' :=
  { h with cross := fun i m e => ⟨(h.cross i m e).1, hT (h.cross i m e).2⟩ }

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ} {N : SplittingNode M}
  {ι : AngleTorus → M.carrier} {s : OnComponents r} {L : Knot.Link (𝓡 3) M.carrier r}

/-- **The abscissa of the basepoint is reached**: an upper axis becomes vertical. -/
theorem exists_upright_last (hι : IsTorusFrame N ι) {k : ℕ} {comp : Fin k → Fin r}
    {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ} {T : Finset (Fin k)} {j : Fin k}
    (h : ReachesDrawing s L N ι comp π α β)
    (hU : IsUpright π α β T) (hre : (α j 1).re = (α (π j) (-1)).re)
    (hseg : segment ℝ (α (π j) (-1)) (α j 1) ⊆
      unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg) :
    ∃ β', ReachesDrawing s L N ι comp π α β' ∧ IsUpright π α β' (insert j T) := by
  have hab : α j 1 ≠ α (π j) (-1) := by
    rw [← h.1.upper.left j, ← h.1.upper.right j]
    exact h.1.upper.left_ne_right j
  obtain ⟨ζ, hd, hl, hr, hi⟩ := exists_segmentAxis hab
  have hζ : ζ '' axisSeg ⊆ unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg := by
    rw [hi, segment_symm]; exact hseg
  refine ⟨_, h.reroute_upper hι (i := j) ⟨_, hd, subset_univ _⟩ (hl.trans (h.1.upper.left j).symm)
    (hr.trans (h.1.upper.right j).symm) (hζ.trans sdiff_subset)
    (fun m hm => disjoint_left.2 fun p hp hpm => (hζ hp).2 (mem_iUnion₂.2 ⟨m, hm, hpm⟩)),
    fun i hi' => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simpa using ⟨hre, hi⟩
  · simpa [hij] using hU i ((Finset.mem_insert.1 hi').resolve_left hij)

/-- A strip of the open set about the horizontal segment of a corner misses finitely many
heights. -/
theorem exists_strip {R : Set ℂ} (hRo : IsOpen R) {Fy : Finset ℝ} {b : ℂ} {x y : ℝ}
    (hy : y ∉ Fy) (hx : x ≠ b.re) (hH : segment ℝ (⟨b.re, y⟩ : ℂ) ⟨x, y⟩ ⊆ R) :
    ∃ ε > 0, ∀ σ ∈ Icc (1 : ℝ) (1 + 2 * ε), ∀ t ∈ uIcc x b.re,
      (⟨t, b.im + σ * (y - b.im)⟩ : ℂ) ∈ R ∧ b.im + σ * (y - b.im) ∉ Fy := by
  set D := y - b.im with hDdef
  have hev : ∀ᶠ σ in 𝓝 (1 : ℝ), ∀ t ∈ uIcc x b.re,
      (⟨t, b.im + σ * D⟩ : ℂ) ∈ R ∧ b.im + σ * D ∉ Fy := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℝ × ℝ => ((⟨z.2, b.im + z.1 * D⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk (continuous_const.add (continuous_fst.mul continuous_const)))
    have h1 : (⟨t, b.im + 1 * D⟩ : ℂ) ∈ R := by
      refine hH ?_
      rw [show b.im + 1 * D = y by simp [hDdef]]
      rcases eq_or_ne x b.re with e | -
      · exact absurd e hx
      rw [segment_eq_image']
      refine ⟨(t - b.re) / (x - b.re), ?_, ?_⟩
      · rcases lt_or_gt_of_ne hx with hl | hl
        · rw [uIcc_of_le hl.le] at ht
          exact ⟨div_nonneg_of_nonpos (by linarith [ht.2]) (by linarith), by
            rw [div_le_one_of_neg (by linarith)]; linarith [ht.1]⟩
        · rw [uIcc_of_ge hl.le] at ht
          exact ⟨div_nonneg (by linarith [ht.1]) (by linarith), by
            rw [div_le_one (by linarith)]; linarith [ht.2]⟩
      · have hx' := sub_ne_zero.2 hx
        refine Complex.ext ?_ ?_ <;>
          simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
            Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> field_simp <;> ring
    have h2 : b.im + 1 * D ∉ Fy := by simpa [hDdef] using hy
    have hc2 : Continuous fun z : ℝ × ℝ => b.im + z.1 * D := by fun_prop
    exact (hc.continuousAt.eventually_mem (x := ((1 : ℝ), t)) (hRo.mem_nhds h1)).and
      (hc2.continuousAt.eventually_mem (x := ((1 : ℝ), t))
        (Fy.finite_toSet.isClosed.isOpen_compl.mem_nhds h2))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε₀ / 4, by positivity, fun σ hσ => hball ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hσ.1)]
  linarith [hσ.2]

/-- Just beyond a height finitely many heights are missed. -/
theorem exists_gap (Fy : Finset ℝ) (y : ℝ) {D : ℝ} (hD : D ≠ 0) :
    ∃ τ > 0, ∀ σ ∈ Ioo (0 : ℝ) τ, y + σ * D ∉ Fy := by
  have hfin : ((fun σ => y + σ * D) ⁻¹' (Fy : Set ℝ) \ {0}).Finite :=
    (Fy.finite_toSet.preimage fun σ _ σ' _ e =>
      mul_right_cancel₀ hD (add_left_cancel e)).subset sdiff_subset
  obtain ⟨τ, hτ, hτ'⟩ := Metric.mem_nhds_iff.1
    (hfin.isClosed.isOpen_compl.mem_nhds (x := (0 : ℝ)) fun h => h.2 rfl)
  exact ⟨τ, hτ, fun σ hσ hm => hτ' (mem_ball_zero_iff.2 (by
    rw [Real.norm_eq_abs, abs_of_pos hσ.1]; exact hσ.2)) ⟨hm, hσ.1.ne'⟩⟩

/-- **A vertical end is split off.**  An upper axis is rerouted to run straight to its further end
from just beyond the height `y`, and a short lower pair is inserted there, so that the straight
segment up to that height becomes the upper axis of the new pair. -/
theorem exists_split (hι : IsTorusFrame N ι) {k : ℕ} {comp : Fin k → Fin r}
    {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ} (h : ReachesDrawing s L N ι comp π α β)
    {j : Fin k} {b : ℂ} (hb : α (π j) (-1) = b) (hne : (α j 1).re ≠ b.re) {Fy : Finset ℝ}
    (hoffα : ∀ p : ℂ, p.im ∉ Fy → ∀ i, p ∉ α i '' axisSeg) {R : Set ℂ}
    (hR : R = unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg) {y ε : ℝ}
    (hD : y - b.im ≠ 0) (hε : 0 < ε)
    (hPR : ∀ σ ∈ Icc (0 : ℝ) (1 + 2 * ε), (⟨b.re, b.im + σ * (y - b.im)⟩ : ℂ) ∈ R)
    (hPF : ∀ σ ∈ Icc (1 : ℝ) (1 + 2 * ε), b.im + σ * (y - b.im) ∉ Fy) :
    ∃ (π' : Equiv.Perm (Fin (k + 1))) (α' β' : Fin (k + 1) → ℂ → ℂ),
      ReachesDrawing s L N ι (Fin.snoc comp (comp (π j))) π' α' β' ∧
      (∀ i, π' i.castSucc = if i = j then Fin.last k else (π i).castSucc) ∧
      π' (Fin.last k) = (π j).castSucc ∧
      (∀ i, α' i.castSucc (-1) = α i (-1) ∧ α' i.castSucc 1 = α i 1 ∧
        α' i.castSucc '' axisSeg = α i '' axisSeg) ∧
      α' (Fin.last k) (-1) = ⟨b.re, b.im + (1 + ε) * (y - b.im)⟩ ∧
      α' (Fin.last k) 1 = ⟨b.re, y⟩ ∧
      (∀ i, i ≠ j → β' i.castSucc '' axisSeg = β i '' axisSeg) ∧
      β' (Fin.last k) '' axisSeg = segment ℝ b ⟨b.re, y⟩ := by
  obtain ⟨hRo, hRc⟩ : IsOpen R ∧ IsPreconnected R := hR ▸
    isPreconnected_diff_axisSet _ (fun m _ => h.1.upper.isDisc m)
      (h.1.upper.disjoint.set_pairwise _) isOpen_unitSquare convex_unitSquare.isPreconnected
      fun m _ => h.1.upper_subset m
  have hjR : β j '' axisSeg ⊆ R := fun p hp => hR ▸ ⟨h.1.upper_subset j hp, fun hm => by
    simp only [mem_iUnion] at hm
    obtain ⟨m, hm, hpm⟩ := hm
    exact disjoint_left.1 (h.1.upper.disjoint hm) hpm hp⟩
  set D := y - b.im with hDdef
  obtain ⟨τ, hτ, hτF⟩ := exists_gap Fy b.im hD
  set P : ℝ → ℂ := fun σ => ⟨b.re, b.im + σ * D⟩ with hP
  have hP1 : P 1 = ⟨b.re, y⟩ := Complex.ext rfl (by simp [P, hDdef])
  have hPV : P '' Icc 0 1 = segment ℝ b ⟨b.re, y⟩ := by
    rw [segment_eq_image']
    exact image_congr fun σ _ => Complex.ext (by simp [P]) (by simp [P, hDdef])
  have hl1 : (0 : ℝ) < 1 + 2 * ε := by positivity
  set u := 1 - 2 * (1 + ε) / (1 + 2 * ε) with hudef
  set v := 1 - 2 / (1 + 2 * ε) with hvdef
  have hu : -1 < u := by
    have : 2 * (1 + ε) / (1 + 2 * ε) < 2 := by rw [div_lt_iff₀ hl1]; linarith
    rw [hudef]; linarith
  have huv : u < v := by
    have : 2 / (1 + 2 * ε) < 2 * (1 + ε) / (1 + 2 * ε) :=
      div_lt_div_of_pos_right (by linarith) hl1
    rw [hudef, hvdef]; linarith
  have hv : v < 1 := by
    have : 0 < 2 / (1 + 2 * ε) := by positivity
    rw [hvdef]; linarith
  have hq : P (1 + 2 * ε) ≠ b := fun e => hl1.ne' (by
    simpa [P, hD] using congrArg Complex.im e)
  have hqseg : segment ℝ (P (1 + 2 * ε)) b ⊆ R := by
    rw [segment_symm, segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    refine (congrArg (· ∈ R) ?_).mpr (hPR (θ * (1 + 2 * ε))
      ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩)
    exact Complex.ext (by simp [P]) (by simp [P]; ring)
  have ha : α j 1 ∉ segment ℝ (P (1 + 2 * ε)) b := fun hm => hne <| by
    obtain ⟨c, c', -, -, hcc, e⟩ := hm
    rw [← e]
    simp [P, ← add_mul, hcc]
  obtain ⟨ζ, hζd, hζl, hζr, hζR, hζs⟩ := exists_straightEndAxis hRo hRc hq hqseg
    (h.1.upper.left j ▸ hjR (mem_image_of_mem _ mem_axisSeg_ends.1)) ha hu (huv.trans hv)
  have hζP : ∀ t ∈ Icc u 1, ζ (t : ℝ) = P ((1 - t) / 2 * (1 + 2 * ε)) := fun t ht => by
    rw [hζs t ht]
    exact Complex.ext (by simp [P]) (by simp [P]; ring)
  have hRsq : R ⊆ unitSquare := hR ▸ sdiff_subset
  have h₁ := h.reroute_upper hι (i := j) ⟨_, hζd, subset_univ _⟩
    (hζl.trans (h.1.upper.left j).symm) (hζr.trans ((h.1.upper.right j).trans hb).symm)
    (hζR.trans hRsq) fun m hm => disjoint_left.2 fun p hp hpm =>
      (hR ▸ hζR hp).2 (mem_iUnion₂.2 ⟨m, hm, hpm⟩)
  have hsv : (1 - v) / 2 * (1 + 2 * ε) = 1 := by rw [hvdef]; field_simp; ring
  have hsu : (1 - u) / 2 * (1 + 2 * ε) = 1 + ε := by rw [hudef]; field_simp; ring
  obtain ⟨π', α', β', hins, hπ, hπl, hA, hAz, hAw, hAl, hB, -, hBl⟩ :=
    h₁.insert hι j hu huv hv (fun i => by
      rw [update_self]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hm
      rw [hζP t ⟨ht.1, ht.2.trans hv.le⟩] at hm
      refine hoffα _ (hPF _ ⟨?_, ?_⟩) i hm
      · nlinarith [ht.2, hsv]
      · nlinarith [ht.1, hsu])
      (d := 1 - 2 * τ / (1 + 2 * ε)) (by
        have : 0 < 2 * τ / (1 + 2 * ε) := by positivity
        linarith) fun i => by
      rw [update_self]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hm
      have ht1 := lt_of_le_of_lt (le_max_left _ _) ht.1
      have ht2 := lt_of_le_of_lt (le_max_right _ _) ht.1
      rw [hζP t ⟨huv.le.trans ht2.le, ht.2.le⟩] at hm
      refine hoffα _ (hτF _ ⟨mul_pos (by linarith [ht.2]) hl1, ?_⟩) i hm
      have h3 : (1 - t) < 2 * τ / (1 + 2 * ε) := by linarith
      rw [lt_div_iff₀ hl1] at h3
      linarith
  rw [update_self] at hAz hAw hAl hBl
  rw [hζP u ⟨le_rfl, (huv.trans hv).le⟩, hsu] at hAz
  rw [hζP v ⟨huv.le, hv.le⟩, hsv, hP1] at hAw
  have hVimg : β' (Fin.last k) '' axisSeg = segment ℝ b ⟨b.re, y⟩ := by
    rw [hBl, ← hPV]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨_, ⟨mul_nonneg (by linarith [ht.2]) hl1.le, ?_⟩,
        (hζP t ⟨huv.le.trans ht.1, ht.2⟩).symm⟩
      nlinarith [ht.1, hsv]
    · rintro _ ⟨σ, hσ, rfl⟩
      have h3 : 2 * σ / (1 + 2 * ε) ≤ 2 / (1 + 2 * ε) :=
        div_le_div_of_nonneg_right (by linarith [hσ.2]) hl1.le
      have h4 : 0 ≤ 2 * σ / (1 + 2 * ε) := by have := hσ.1; positivity
      refine ⟨_, ⟨1 - 2 * σ / (1 + 2 * ε), ⟨by rw [hvdef]; linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hζP _ ⟨by linarith [huv.le], by linarith⟩]
      congr 1
      field_simp
      ring
  exact ⟨π', α', β', hins, hπ, hπl, hA, hAz, hAw, fun i hi => by simpa [hi] using hB i hi, hVimg⟩

/-- **One corner of the stair.**  A lower pair is inserted: its upper axis is the first vertical
segment of the stair, its lower axis the first horizontal one. -/
theorem exists_corner_step (hι : IsTorusFrame N ι) {k : ℕ} {comp : Fin k → Fin r}
    {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ} (h : ReachesDrawing s L N ι comp π α β)
    {j : Fin k} {b : ℂ} (hb : α (π j) (-1) = b) (hne : (α j 1).re ≠ b.re)
    {T : Finset (Fin k)} (hflat : IsFlat π α T) {Fy : Finset ℝ} (hFy : ∀ i, (α i 1).im ∈ Fy)
    {R : Set ℂ} (hR : R = unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg) {x y : ℝ}
    (hy : y ∉ Fy) (hx : x ≠ b.re) (hV : segment ℝ b ⟨b.re, y⟩ ⊆ R)
    (hH : segment ℝ (⟨b.re, y⟩ : ℂ) ⟨x, y⟩ ⊆ R) :
    ∃ (π' : Equiv.Perm (Fin (k + 1))) (α' β' : Fin (k + 1) → ℂ → ℂ),
      ReachesDrawing s L N ι (Fin.snoc comp (comp (π j))) π' α' β' ∧
      (∀ i, π' i.castSucc = if i = j then Fin.last k else (π i).castSucc) ∧
      π' (Fin.last k) = (π j).castSucc ∧
      (∀ i, α' i.castSucc (-1) = α i (-1) ∧ α' i.castSucc 1 = α i 1 ∧
        α' i.castSucc '' axisSeg = α i '' axisSeg) ∧
      α' (Fin.last k) (-1) = ⟨x, y⟩ ∧ α' (Fin.last k) 1 = ⟨b.re, y⟩ ∧
      α' (Fin.last k) '' axisSeg = segment ℝ (⟨x, y⟩ : ℂ) ⟨b.re, y⟩ ∧
      (∀ i, i ≠ j → β' i.castSucc '' axisSeg = β i '' axisSeg) ∧
      β' (Fin.last k) '' axisSeg = segment ℝ (⟨b.re, y⟩ : ℂ) b := by
  have hRo : IsOpen R := hR ▸ (isPreconnected_diff_axisSet _ (fun m _ => h.1.upper.isDisc m)
    (h.1.upper.disjoint.set_pairwise _) isOpen_unitSquare convex_unitSquare.isPreconnected
    fun m _ => h.1.upper_subset m).1
  have hRsq : R ⊆ unitSquare := hR ▸ sdiff_subset
  have hbim : b.im ∈ Fy := by rw [← hb, hflat.im_eq]; exact hFy _
  have hD : y - b.im ≠ 0 := sub_ne_zero.2 fun e => hy (e ▸ hbim)
  have hoffα : ∀ p : ℂ, p.im ∉ Fy → ∀ i, p ∉ α i '' axisSeg := fun p hp i hpi =>
    hp (hflat.im_eq_of_mem hpi ▸ hFy i)
  obtain ⟨ε, hε, hstrip⟩ := exists_strip hRo hy hx hH
  set D := y - b.im with hDdef
  set P : ℝ → ℂ := fun σ => ⟨b.re, b.im + σ * D⟩ with hP
  have hPV : P '' Icc 0 1 = segment ℝ b ⟨b.re, y⟩ := by
    rw [segment_eq_image']
    exact image_congr fun σ _ => Complex.ext (by simp [P]) (by simp [P, hDdef])
  obtain ⟨π', α', β', hins, hπ, hπl, hA, hAz, hAw, hB, hVimg⟩ := exists_split hι h hb hne hoffα hR
    hD hε (fun σ hσ => by
      rcases le_total σ 1 with h1 | h1
      · exact hV (hPV ▸ mem_image_of_mem P ⟨hσ.1, h1⟩)
      · exact (hstrip σ ⟨h1, hσ.2⟩ _ right_mem_uIcc).1)
    fun σ hσ => (hstrip σ hσ _ right_mem_uIcc).2
  -- push the new further point to the corner
  set V := segment ℝ b ⟨b.re, y⟩
  set O := R \ ((⋃ i, α i '' axisSeg) ∪ V) with hO
  have hcpt : ∀ p q : ℂ, IsCompact (segment ℝ p q) := fun p q => by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hOo : IsOpen O := hRo.sdiff ((isClosed_iUnion_of_finite fun i =>
    let ⟨_, hd, hs⟩ := h.1.lower.isDisc i
    (isCompact_image_axisSeg hd hs).isClosed).union (hcpt _ _).isClosed)
  set G := segment ℝ (P (1 + ε)) ⟨x, y⟩
  have hGO : G ⊆ O := by
    rintro p ⟨c, c', hc, hc', hcc, rfl⟩
    have ec : c = 1 - c' := by linarith
    subst ec
    set σ := 1 + (1 - c') * ε with hσ
    set t := b.re + c' * (x - b.re) with ht
    have e : (1 - c') • P (1 + ε) + c' • (⟨x, y⟩ : ℂ) = ⟨t, b.im + σ * D⟩ :=
      Complex.ext (by simp [P, ht]; ring) (by simp [P, hσ, hDdef]; ring)
    rw [e]
    have h3 := hstrip σ ⟨le_add_of_nonneg_right (mul_nonneg hc hε.le), by
      rw [hσ]; nlinarith⟩ t (by
      rw [ht]
      rcases le_total x b.re with hl | hl
      · rw [uIcc_of_le hl]; constructor <;> nlinarith
      · rw [uIcc_of_ge hl]; constructor <;> nlinarith)
    refine ⟨h3.1, ?_⟩
    rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hoffα _ h3.2 i hi
    · obtain ⟨σ', hσ', e'⟩ := hPV.symm ▸ hm
      have e1 : b.re = t := congrArg Complex.re e'
      have e2 : σ' = σ := mul_right_cancel₀ hD (add_left_cancel (congrArg Complex.im e'))
      have hc0 : c' = 0 := by
        rcases mul_eq_zero.1 (show c' * (x - b.re) = 0 by linarith) with h4 | h4
        exacts [h4, absurd h4 (sub_ne_zero.2 hx)]
      rw [hσ, hc0] at e2
      linarith [hσ'.2]
  obtain ⟨δ, hδ, hδO⟩ := (hcpt _ _).exists_thickening_subset_open hOo hGO
  obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_isSupportedFamily_apply_eq isOpen_thickening
    ((convex_segment (P (1 + ε)) (⟨x, y⟩ : ℂ)).thickening δ).isPreconnected
    (self_subset_thickening hδ _ (left_mem_segment ℝ _ _))
    (self_subset_thickening hδ _ (right_mem_segment ℝ _ _))
  have hΘO := hΘ.mono hδO
  have h₂ := hins.push hι (hΘO.mono (sdiff_subset.trans hRsq))
  have hfixV : ∀ p ∈ V, Θ 1 p = p := fun p hp => hΘO.eq_of_notMem 1 fun hm => hm.2 (Or.inr hp)
  have hfixA : ∀ i, ∀ p ∈ α i '' axisSeg, Θ 1 p = p := fun i p hp =>
    hΘO.eq_of_notMem 1 fun hm => hm.2 (Or.inl (mem_iUnion.2 ⟨i, hp⟩))
  have hfixB : ∀ i ≠ j, ∀ p ∈ β i '' axisSeg, Θ 1 p = p := fun i hi p hp =>
    hΘO.eq_of_notMem 1 fun hm => (hR ▸ hm.1).2 (mem_iUnion₂.2 ⟨i, hi, hp⟩)
  have hAimg : ∀ i, (Θ 1 ∘ α' i.castSucc) '' axisSeg = α i '' axisSeg := fun i => by
    rw [image_comp, (hA i).2.2]
    exact (image_congr (hfixA i)).trans (image_id' _)
  obtain ⟨γ, hγd, hγl, hγr, hγi⟩ :=
    exists_segmentAxis (show (⟨x, y⟩ : ℂ) ≠ ⟨b.re, y⟩ from fun e => hx (congrArg Complex.re e))
  have hw : Θ 1 (α' (Fin.last k) 1) = ⟨b.re, y⟩ := by
    rw [hAw]; exact hfixV _ (right_mem_segment ℝ _ _)
  have hz : Θ 1 (α' (Fin.last k) (-1)) = ⟨x, y⟩ := by rw [hAz, hΘ1]
  have h₃ := h₂.reroute_lower hι (i := Fin.last k) ⟨_, hγd, subset_univ _⟩ (hγl.trans hz.symm)
    (hγr.trans hw.symm) (by rw [hγi, segment_symm]; exact hH.trans hRsq) fun m hm => by
      induction m using Fin.lastCases with
      | last => exact absurd rfl hm
      | cast i =>
        rw [hAimg, hγi]
        exact disjoint_left.2 fun p hp =>
          hoffα p (by rw [im_eq_of_mem_segment hp]; exact hy) i
  refine ⟨π', _, _, h₃, hπ, hπl, fun i => ?_, by simp [hγl], by simp [hγr], by simp [hγi],
    fun i hi => ?_, ?_⟩
  · rw [update_of_ne (Fin.castSucc_lt_last i).ne]
    refine ⟨?_, ?_, hAimg i⟩
    · rw [comp_apply, (hA i).1]; exact hfixA i _ (mem_image_of_mem _ mem_axisSeg_ends.1)
    · rw [comp_apply, (hA i).2.1]; exact hfixA i _ (mem_image_of_mem _ mem_axisSeg_ends.2)
  · rw [image_comp, hB i hi]
    exact (image_congr (hfixB i hi)).trans (image_id' _)
  · rw [image_comp, hVimg, segment_symm ℝ (⟨b.re, y⟩ : ℂ) b]
    exact (image_congr hfixV).trans (image_id' _)

/-- **One upper axis is straightened** along a stair. -/
theorem exists_upright_one (hι : IsTorusFrame N ι) : ∀ (n : ℕ) {k : ℕ} {comp : Fin k → Fin r}
    {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ} {T : Finset (Fin k)} {j : Fin k}
    {Fx Fy : Finset ℝ}, ReachesDrawing s L N ι comp π α β → j ∉ T → IsFlat π α (insert j T) →
    IsUpright π α β T → (∀ i, (α i 1).re ∈ Fx ∧ (α i 1).im ∈ Fy) →
    (∀ i ≠ π j, (α i (-1)).re ∈ Fx) → (n = 0 ∨ (α (π j) (-1)).re ≠ (α j 1).re) →
    IsStair (unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg) (α j 1) Fx Fy n
      (α (π j) (-1)) →
    ∃ (k' : ℕ) (comp' : Fin k' → Fin r) (π' : Equiv.Perm (Fin k')) (α' β' : Fin k' → ℂ → ℂ)
      (T' : Finset (Fin k')), ReachesDrawing s L N ι comp' π' α' β' ∧ IsFlat π' α' T' ∧
      IsUpright π' α' β' T' ∧ T'ᶜ.card + 1 = Tᶜ.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k comp π α β T j Fx Fy h hj hF hU hFxy hFz hn hst
    by_cases hsmall : ∃ m < n, IsStair (unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg)
        (α j 1) Fx Fy m (α (π j) (-1))
    · obtain ⟨m, hm, hm'⟩ := hsmall
      exact ih m hm h hj hF hU hFxy hFz (Or.inr (hn.resolve_left (Nat.ne_zero_of_lt hm))) hm'
    rcases n with _ | n
    · obtain ⟨β', h', hU'⟩ := exists_upright_last hι h hU hst.1.symm hst.2
      refine ⟨k, comp, π, α, β', insert j T, h', hF, hU', ?_⟩
      rw [Finset.compl_insert, Finset.card_erase_add_one (Finset.mem_compl.2 hj)]
    have hba := hn.resolve_left n.succ_ne_zero
    obtain ⟨y, x, hy, hxb, hxF, hV, hH, hrest⟩ := exists_first_step hst
      (fun m hm hm' => hsmall ⟨m, Nat.lt_succ_of_le hm, hm'⟩) hba
    obtain ⟨π', α', β', h', hπ, hπl, hA, hAz, hAw, hAl, hB, hBl⟩ := exists_corner_step hι h rfl
      hba.symm hF (fun i => (hFxy i).2) rfl hy hxb hV hH
    set T' : Finset (Fin (k + 1)) := insert (Fin.last k) (T.map Fin.castSuccEmb)
    have hT' : ∀ i : Fin k, i.castSucc ∈ T' ↔ i ∈ T := fun i => by
      simp [T', (Fin.castSucc_lt_last i).ne]
    have hπj : π' j.castSucc = Fin.last k := by rw [hπ, if_pos rfl]
    have hπi : ∀ i, i ≠ j → π' i.castSucc = (π i).castSucc := fun i hi => by rw [hπ, if_neg hi]
    have hy' : ∀ i, (α i 1).im ≠ y := fun i e => hy (e ▸ (hFxy i).2)
    have hcol : ∀ i, (α i 1).re ≠ (α (π j) (-1)).re := fun i e => hba (by
      obtain rfl := π.injective (hF.cross i _ e).1
      exact e.symm)
    have hxz : ∀ i, x ≠ (α i (-1)).re := fun i => by
      rcases eq_or_ne i (π j) with rfl | hi
      · exact hxb
      · rcases hxF with ⟨rfl, -⟩ | hxF
        · exact fun e => hi (hF.cross j i e).1.symm
        · exact fun e => hxF (e ▸ hFz i hi)
    have hxw : ∀ i, (α i 1).re = x → i = j := fun i e => by
      rcases hxF with ⟨rfl, -⟩ | hxF
      · exact hF.col e
      · exact absurd (e ▸ (hFxy i).1) hxF
    have hF' : IsFlat π' α' (insert j.castSucc T') := by
      refine ⟨fun m => ?_, fun m => ?_, fun m m' e => ?_, fun m m' e => ?_, fun m m' e => ?_,
        fun m m' e => ?_⟩
      · induction m using Fin.lastCases with
        | last => rw [hAz, hAw]
        | cast i => rw [(hA i).1, (hA i).2.1]; exact hF.im_eq i
      · induction m using Fin.lastCases with
        | last => rw [hAl, hAz, hAw]
        | cast i => rw [(hA i).1, (hA i).2.1, (hA i).2.2]; exact hF.image_eq i
      all_goals induction m using Fin.lastCases
      all_goals induction m' using Fin.lastCases
      all_goals try simp only [hAw, hAz, (hA _).1, (hA _).2.1] at e
      -- heights, abscissae of basepoints and of further points
      · rfl
      · exact absurd e.symm (hy' _)
      · exact absurd e (hy' _)
      · exact congrArg Fin.castSucc (hF.row e)
      · rfl
      · exact absurd e.symm (hcol _)
      · exact absurd e (hcol _)
      · exact congrArg Fin.castSucc (hF.col e)
      · rfl
      · exact absurd e (hxz _)
      · exact absurd e.symm (hxz _)
      · exact congrArg Fin.castSucc (hF.col_left e)
      · exact absurd e.symm hxb
      · rename_i i'
        exact ⟨by rw [hπl, hF.col_left e],
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · rename_i i
        obtain rfl := hxw i e
        exact ⟨hπj, Finset.mem_insert_self _ _⟩
      · rename_i i i'
        obtain ⟨h1, h2⟩ := hF.cross i i' e
        have hij : i ≠ j := fun h3 => hba (by rw [← h3, h1, e])
        exact ⟨by rw [hπi i hij, h1], Finset.mem_insert_of_mem
          ((hT' i).2 ((Finset.mem_insert.1 h2).resolve_left hij))⟩
    have hU' : IsUpright π' α' β' T' := fun m hm => by
      induction m using Fin.lastCases with
      | last => rw [hπl, (hA _).1, hAw, hBl]; exact ⟨rfl, rfl⟩
      | cast i =>
        have hi := (hT' i).1 hm
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        rw [hπi i hij, (hA _).1, (hA _).2.1, hB i hij]
        exact hU i hi
    have hreg : unitSquare \ ⋃ m ∈ ({j.castSucc}ᶜ : Set (Fin (k + 1))), β' m '' axisSeg =
        (unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg) \
          segment ℝ (α (π j) (-1)) ⟨(α (π j) (-1)).re, y⟩ := by
      rw [sdiff_sdiff]
      congr 1
      ext p
      simp only [mem_union, mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨m, hm, hp⟩
        induction m using Fin.lastCases with
        | last => rw [hBl, segment_symm] at hp; exact Or.inr hp
        | cast i =>
          have hij : i ≠ j := fun e => hm (congrArg Fin.castSucc e)
          exact Or.inl ⟨i, hij, hB i hij ▸ hp⟩
      · rintro (⟨i, hij, hp⟩ | hp)
        · exact ⟨i.castSucc, fun e => hij (Fin.castSucc_injective _ e), (hB i hij).symm ▸ hp⟩
        · exact ⟨Fin.last k, (Fin.castSucc_lt_last j).ne', by rwa [hBl, segment_symm]⟩
    obtain ⟨k', comp', π'', α'', β'', T'', h'', hF'', hU'', hcard⟩ := ih n n.lt_succ_self
      (j := j.castSucc) (T := T') (Fx := insert (α (π j) (-1)).re Fx) (Fy := insert y Fy) h'
      (fun hm => hj ((hT' j).1 hm)) hF' hU'
      (fun m => by
        induction m using Fin.lastCases with
        | last => rw [hAw]; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        | cast i =>
          rw [(hA i).2.1]
          exact ⟨Finset.mem_insert_of_mem (hFxy i).1, Finset.mem_insert_of_mem (hFxy i).2⟩)
      (fun m hm => by
        induction m using Fin.lastCases with
        | last => exact absurd hπj.symm hm
        | cast i =>
          rw [(hA i).1]
          rcases eq_or_ne i (π j) with rfl | hi
          exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hFz i hi)])
      (by
        rw [hπj, hAz, (hA j).2.1]
        exact hxF.imp (·.2) fun hxF (e : x = (α j 1).re) => hxF (e ▸ (hFxy j).1))
      (by rw [hπj, hAz, (hA j).2.1, hreg]; exact hrest)
    refine ⟨k', comp', π'', α'', β'', T'', h'', hF'', hU'', hcard.trans ?_⟩
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [fun i : Fin k => (Fin.castSucc_lt_last i).ne]),
      Finset.card_map]
    omega

/-- **Flat lower and upright upper axes.** -/
theorem ReachesDrawing.exists_upright (hι : IsTorusFrame N ι) {k : ℕ} {comp : Fin k → Fin r}
    {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ} (h : ReachesDrawing s L N ι comp π α β) :
    ∃ (k' : ℕ) (comp' : Fin k' → Fin r) (π' : Equiv.Perm (Fin k')) (α' β' : Fin k' → ℂ → ℂ),
      ReachesDrawing s L N ι comp' π' α' β' ∧ IsFlat π' α' Finset.univ ∧
      IsUpright π' α' β' Finset.univ := by
  obtain ⟨α₀, β₀, h₀, hF₀⟩ := h.exists_flat hι
  suffices H : ∀ (c : ℕ) {k : ℕ} {comp : Fin k → Fin r} {π : Equiv.Perm (Fin k)}
      {α β : Fin k → ℂ → ℂ} {T : Finset (Fin k)}, ReachesDrawing s L N ι comp π α β →
      IsFlat π α T → IsUpright π α β T → Tᶜ.card = c →
      ∃ (k' : ℕ) (comp' : Fin k' → Fin r) (π' : Equiv.Perm (Fin k')) (α' β' : Fin k' → ℂ → ℂ),
        ReachesDrawing s L N ι comp' π' α' β' ∧ IsFlat π' α' Finset.univ ∧
        IsUpright π' α' β' Finset.univ from
    H _ h₀ hF₀ (fun i hi => absurd hi (Finset.notMem_empty i)) rfl
  intro c
  induction c with
  | zero =>
    intro k comp π α β T h hF hU hc
    obtain rfl : T = Finset.univ := (Finset.compl_eq_empty_iff T).1 (Finset.card_eq_zero.1 hc)
    exact ⟨k, comp, π, α, β, h, hF, hU⟩
  | succ c ih =>
    intro k comp π α β T h hF hU hc
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < Tᶜ.card by omega)
    rw [Finset.mem_compl] at hj
    obtain ⟨hRo, hRc⟩ := isPreconnected_diff_axisSet ({j}ᶜ : Set (Fin k))
      (fun m _ => h.1.upper.isDisc m) (h.1.upper.disjoint.set_pairwise _) isOpen_unitSquare
      convex_unitSquare.isPreconnected fun m _ => h.1.upper_subset m
    have hjR : ∀ p ∈ β j '' axisSeg,
        p ∈ unitSquare \ ⋃ m ∈ ({j}ᶜ : Set (Fin k)), β m '' axisSeg := fun p hp =>
      ⟨h.1.upper_subset j hp, fun hm => by
        simp only [mem_iUnion] at hm
        obtain ⟨m, hm, hpm⟩ := hm
        exact disjoint_left.1 (h.1.upper.disjoint hm) hpm hp⟩
    set Fx : Finset ℝ := Finset.univ.image (fun i => (α i 1).re) ∪
      (Finset.univ.erase (π j)).image fun i => (α i (-1)).re
    have hb : (α (π j) (-1)).re ∉ Fx := by
      simp only [Fx, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun i _ e => hj (π.injective (hF.cross i _ e).1 ▸ (hF.cross i _ e).2),
        fun i hi e => (Finset.mem_erase.1 hi).1 (hF.col_left e)⟩
    have ha : (α j 1).re ∈ Fx := Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (α i 1).re) (Finset.mem_univ j))
    obtain ⟨n, hn⟩ := exists_isStair hRo hRc
      (h.1.upper.left j ▸ hjR _ (mem_image_of_mem _ mem_axisSeg_ends.1))
      (h.1.upper.right j ▸ hjR _ (mem_image_of_mem _ mem_axisSeg_ends.2)) Fx
      (Finset.univ.image fun i => (α i 1).im) ha hb
    obtain ⟨k', comp', π', α', β', T', h', hF', hU', hcard⟩ := exists_upright_one hι n h hj
      (hF.mono (Finset.subset_insert _ _)) hU
      (fun i => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (fun i => (α i 1).re)
          (Finset.mem_univ i)),
        Finset.mem_image_of_mem (fun i => (α i 1).im) (Finset.mem_univ i)⟩)
      (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (α i (-1)).re)
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)))
      (Or.inr fun e => hb (e ▸ ha)) hn
    exact ih h' hF' hU' (by omega)

end FloerAnalysis.Link

end
