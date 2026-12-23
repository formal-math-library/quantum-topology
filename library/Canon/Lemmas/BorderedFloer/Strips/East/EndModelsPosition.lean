/-
The position of the collision in late curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsApart
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelData
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyBranch
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSource

/-!
# The position of a collision

Let curves with a sequence of sets of chords tend to a curve whose sequence is the join of the
levels `l` and `l + 1`, unbranched near the heights of the limit.  Every height of the limit is
approached, one of them by two neighbouring levels and the others by one, and the chords of the
limit are theirs; as joins at two positions give different sequences, the lower of the two levels
is `l`.

## Main results

* `BorderedFloer.Strips.East.exists_collapse`: monotone surjections that lose one index.
* `BorderedFloer.Strips.East.tendsto_collision_height`: the height of the lower level.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

/-- **Losing one index.**  A monotone surjection onto one index fewer joins one pair of
neighbours. -/
theorem exists_collapse {N : ℕ} {f : Fin (N + 1) → Fin N} (hm : Monotone f)
    (hs : Function.Surjective f) :
    ∃ p : ℕ, p < N ∧ ∀ c : Fin (N + 1), (f c : ℕ) = if (c : ℕ) ≤ p then (c : ℕ) else c - 1 := by
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases hne.lt_or_gt with h | h
    exacts [⟨a, b, h, he⟩, ⟨b, a, h, he.symm⟩]
  have ha : (a : ℕ) < N := by have := b.2; rw [Fin.lt_def] at hab; omega
  let a' : Fin (N + 1) := ⟨a + 1, by omega⟩
  have ha' : f a' = f a := le_antisymm
    ((hm (show a' ≤ b by simp only [Fin.le_def, a']; exact hab)).trans he.ge)
    (hm (by simp [Fin.le_def, a']))
  have hg : f ∘ a'.succAbove = id := by
    have hgm : Monotone (f ∘ a'.succAbove) := hm.comp (Fin.strictMono_succAbove a').monotone
    have hgs : Function.Surjective (f ∘ a'.succAbove) := fun j => by
      obtain ⟨c, rfl⟩ := hs j
      by_cases hc : c = a'
      · obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq (x := a)
          (show a ≠ a' by simp [Fin.ext_iff, a'])
        exact ⟨d, by rw [Function.comp_apply, hd, hc, ha']⟩
      · obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hc
        exact ⟨d, congrArg f hd⟩
    have hsm := hgm.strictMono_of_injective (Finite.injective_iff_surjective.2 hgs)
    exact (hsm.range_inj strictMono_id).1 (by rw [hgs.range_eq, range_id])
  have hval : ∀ d, (f (a'.succAbove d) : ℕ) = d := fun d => congrArg Fin.val (congrFun hg d)
  refine ⟨a, ha, fun c => ?_⟩
  split_ifs with hc
  · have hd : a'.succAbove ⟨c, by omega⟩ = c := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, a']; omega)]
      rfl
    have h := hval ⟨c, by omega⟩
    rwa [hd] at h
  · by_cases hc' : c = a'
    · have hd : a'.succAbove ⟨a, ha⟩ = a := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, a'])]
        rfl
      have h := hval ⟨a, ha⟩
      rw [hd] at h
      rw [hc', ha', h]
      simp [a']
    · have hc1 : (a : ℕ) + 1 < c := by
        have : (c : ℕ) ≠ a + 1 := fun e => hc' (Fin.ext e)
        omega
      have hd : a'.succAbove ⟨c - 1, by omega⟩ = c := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, a']; omega)]
        exact Fin.ext (by simp; omega)
      have h := hval ⟨c - 1, by omega⟩
      rwa [hd] at h

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {U : Set H.Surface} {Js : H.StructureFamily} {x y : H.Generator} {dom : H.Surface → ℤ}
  {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- **Heights are approached.**  Where a limit has a chord at `T` and late curves are unbranched
near it, some late height is near `T`. -/
theorem exists_index_near {M : ℕ} {B : Set ℂ}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hh : IsLimitMap H Js M (fun n => translate ((fun _ => (0 : ℝ)) n) (wn n)) (stripForm w) B)
    (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hs : IsSimpleCurve H Js x y L Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hsn : ∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    {tn : ℕ → Fin ρs.length → ℝ} (hcov : ∀ n, ∀ q ∈ En n, ∃ i, vn n q = 1 + tn n i * Complex.I)
    {T R : ℝ} (hR : 0 < R) (hfull : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (T + 0) ζ}.ncard = H.genus)
    {P : Fin ρs.length → Prop} (hnear : ∀ᶠ n in atTop, ∀ i, |tn n i - 0 - T| < R → P i)
    {d : Fin (4 * k) × Fin (4 * k)}
    (hd : ∃ q ∈ E, v q = 1 + T * Complex.I ∧ H.HasChord u q d) : ∃ i, P i := by
  by_contra hno
  push Not at hno
  obtain ⟨N₀, hcT, hfull', hnear'⟩ := exists_translated_data (c := fun _ => (0 : ℝ))
    hsn hwn hcov hfull (P := fun _ => False) (hnear.mono fun n hn i hi => hno i (hn i hi))
  have hψ : StrictMono fun n => N₀ + n := fun _ _ h => Nat.add_lt_add_left h _
  obtain ⟨ψ, m, cs, lev, -, -, -, -, -, -, hchords, -⟩ := exists_merged_chords
    (hh.comp hψ) hJ hU hpU
    (fun n => (hcT _ (Nat.le_add_right _ _)).1) (fun n => (hcT _ (Nat.le_add_right _ _)).2) hs hw
    (fun _ _ => rfl) (lt_min hR one_pos) (min_le_right _ _)
    (fun n => hfull' _ (Nat.le_add_right _ _)) (K := 0) (s := fun _ => finZeroElim)
    (fun _ => fun a => a.elim0) (fun a => a.elim0) fun n q hq hqT => by
      obtain ⟨i, hi, -⟩ := hnear' _ (Nat.le_add_right _ _) q hq hqT
      exact hi.elim
  obtain ⟨i, hi, -⟩ := (hchords d).1 hd
  exact (lev i ⟨0, hi⟩).elim0

/-- **The sequence of the limit.**  Where the late levels tend to the heights of the limit and
are unbranched there, one neighbouring pair of levels tends to one height, and the limit carries
the sequence with these two joined, without loss. -/
theorem exists_collision_at {M : ℕ} {B : Set ℂ}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hh : IsLimitMap H Js M (fun n => translate ((fun _ => (0 : ℝ)) n) (wn n)) (stripForm w) B)
    (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    {t : Fin L.length → ℝ} (ht : StrictMono t)
    (hiffL : ∀ (j : Fin L.length) c, c ∈ L[(j : ℕ)] ↔
      ∃ q ∈ E, v q = 1 + t j * Complex.I ∧ H.HasChord u q c)
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    {tn : ℕ → Fin ρs.length → ℝ} (htn : ∀ n, StrictMono (tn n))
    (hcov : ∀ n, ∀ q ∈ En n, ∃ i, vn n q = 1 + tn n i * Complex.I)
    (hiff : ∀ n (i : Fin ρs.length) c, c ∈ ρs[(i : ℕ)] ↔
      ∃ q ∈ En n, vn n q = 1 + tn n i * Complex.I ∧ H.HasChord (un n) q c)
    (hlen : L.length + 1 = ρs.length) {a₀ : ℝ}
    (hgap : ∀ j j', j ≠ j' → 3 * a₀ < |t j - t j'|) (ha₀ : 0 < a₀)
    {f : Fin ρs.length → Fin L.length}
    (hconv : ∀ i, Tendsto (fun n => tn n i) atTop (𝓝 (t (f i))))
    (hfull : ∀ j, ∃ R > 0, ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t j) ζ}.ncard = H.genus) :
    ∃ (p : ℕ) (hp : p < L.length),
      (∀ c : Fin ρs.length, (f c : ℕ) = if (c : ℕ) ≤ p then (c : ℕ) else c - 1) ∧
      L = ρs.take p ++ joinChordSets (ρs[p]'(by omega)) (ρs[p + 1]'(by omega)) ::
        ρs.drop (p + 2) ∧
      (joinChordSets (ρs[p]'(by omega)) (ρs[p + 1]'(by omega))).card +
        (composablePairs (ρs[p]'(by omega)) (ρs[p + 1]'(by omega))).card =
          (ρs[p]'(by omega)).card + (ρs[p + 1]'(by omega)).card := by
  classical
  have hs := isSimpleCurve_of_isCurve hc
  have hsn := fun n => isSimpleCurve_of_isCurve (hcn n)
  have hfm : Monotone f := fun i i' hii =>
    ht.le_iff_le.1 (le_of_tendsto_of_tendsto' (hconv i) (hconv i') fun n => (htn n).monotone hii)
  -- late curves near one height
  have hradius : ∀ j, ∃ R > 0,
      (∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t j + 0) ζ}.ncard = H.genus) ∧
      ∀ᶠ n in atTop, ∀ i, |tn n i - 0 - t j| < R → f i = j := by
    intro j
    obtain ⟨R, hR, hR'⟩ := hfull j
    refine ⟨min R a₀, lt_min hR ha₀, ?_, ?_⟩
    · filter_upwards [hR'] with n hn ζ hζ hi
      rw [add_zero]
      exact hn ζ (hζ.trans_le (min_le_left _ _)) hi
    · filter_upwards [eventually_all.2 fun i =>
        Metric.tendsto_nhds.1 (hconv i) a₀ ha₀] with n hn i hi
      by_contra hne
      rw [sub_zero] at hi
      linarith [hgap _ _ hne, hi.trans_le (min_le_right R a₀),
        abs_sub_le (t (f i)) (tn n i) (t j), abs_sub_comm (t (f i)) (tn n i),
        show |tn n i - t (f i)| < a₀ from by simpa [Real.dist_eq] using hn i]
  -- every height of the limit is approached
  have hfs : Function.Surjective f := fun j => by
    obtain ⟨R, hR, hfullj, hnearj⟩ := hradius j
    obtain ⟨c, hc'⟩ := hc.nonempty_chords _ (List.getElem_mem (l := L) j.2)
    exact exists_index_near hh hU hpU hJ hs hw (fun n => hsn n) (fun n => hwn n)
      (fun n => hcov n) hR hfullj hnearj ((hiffL j c).1 hc')
  -- one pair is joined
  obtain ⟨p, hp, hfp⟩ := exists_collapse (f := f ∘ Fin.cast hlen)
    (hfm.comp fun a b hab => hab) (hfs.comp fun a => ⟨Fin.cast hlen.symm a, rfl⟩)
  have hfv : ∀ c : Fin ρs.length, (f c : ℕ) = if (c : ℕ) ≤ p then (c : ℕ) else c - 1 := fun c => by
    simpa using hfp (Fin.cast hlen.symm c)
  let p₀ : Fin ρs.length := ⟨p, by omega⟩
  let p₁ : Fin ρs.length := ⟨p + 1, by omega⟩
  have hjoin : (∀ d, d ∈ joinChordSets (ρs[p]'p₀.2) (ρs[p + 1]'p₁.2) ↔
      ∃ q ∈ E, v q = 1 + t ⟨p, hp⟩ * Complex.I ∧ H.HasChord u q d) ∧
      (joinChordSets (ρs[p]'p₀.2) (ρs[p + 1]'p₁.2)).card +
        (composablePairs (ρs[p]'p₀.2) (ρs[p + 1]'p₁.2)).card =
          (ρs[p]'p₀.2).card + (ρs[p + 1]'p₁.2).card := by
    obtain ⟨R, hR, hfullj, hnearj⟩ := hradius ⟨p, hp⟩
    have h₀ : f p₀ = ⟨p, hp⟩ := Fin.ext (by rw [hfv]; simp [p₀])
    have h₁ : f p₁ = ⟨p, hp⟩ := Fin.ext (by rw [hfv]; simp [p₁])
    have hn₀ : Tendsto (fun n => tn n p₀ - (fun _ => (0 : ℝ)) n) atTop (𝓝 (t ⟨p, hp⟩)) := by
      simpa [h₀] using hconv p₀
    have hn₁ : Tendsto (fun n => tn n p₁ - (fun _ => (0 : ℝ)) n) atTop (𝓝 (t ⟨p, hp⟩)) := by
      simpa [h₁] using hconv p₁
    have hl : ∀ᶠ n in atTop, ∀ i, |tn n i - (fun _ => (0 : ℝ)) n - t ⟨p, hp⟩| < R →
        i = p₀ ∨ i = p₁ := by
      refine hnearj.mono fun n hn i hi => ?_
      have := congrArg Fin.val (hn i hi)
      rw [hfv] at this
      change _ = p at this
      simp only [p₀, p₁, Fin.ext_iff]
      split_ifs at this <;> omega
    have hlt : p₀ < p₁ := Nat.lt_succ_self p
    have key := joinChordSets_eq_of_full (c := fun _ => (0 : ℝ)) (t := tn) hh hJ hU hpU hsn hwn htn
      hcov hiff hs hw (fun _ _ => rfl) hR hfullj hlt hn₀ hn₁ hl
    exact key
  have hsingle : ∀ (c : Fin ρs.length) (j : Fin L.length), f c = j → (j : ℕ) ≠ p →
      ∀ d, d ∈ ρs[(c : ℕ)] ↔ d ∈ L[(j : ℕ)] := fun c j hcj hjp d => by
    obtain ⟨R, hR, hfullj, hnearj⟩ := hradius j
    refine (mem_chords_iff_of_full (c := fun _ => (0 : ℝ)) (t := tn) hh hJ hU hpU (fun n =>
      hsn n) (fun n => hwn n)
      (fun n => hcov n) (fun n => hiff n) hs hw (fun _ _ => rfl) hR hfullj (l := c) ?_
      (hnearj.mono fun n hn i hi => ?_) d).trans (hiffL j d).symm
    · simpa [hcj] using hconv c
    · have h1 := congrArg Fin.val (hn i hi)
      have h2 := congrArg Fin.val hcj
      rw [hfv] at h1 h2
      refine Fin.ext ?_
      split_ifs at h1 h2 <;> omega
  have hL' : L = ρs.take p ++ joinChordSets (ρs[p]'p₀.2) (ρs[p + 1]'p₁.2) :: ρs.drop (p + 2) := by
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => Finset.ext fun d => ?_
    rcases lt_trichotomy j p with hj | rfl | hj
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      exact (hsingle ⟨j, by omega⟩ ⟨j, h1⟩ (Fin.ext (by rw [hfv]; simp [hj.le])) hj.ne d).symm
    · rw [List.getElem_append_right (by simp)]
      simp only [List.length_take, Nat.min_eq_left (show j ≤ ρs.length by omega), Nat.sub_self,
        List.getElem_cons_zero]
      exact (hiffL ⟨j, h1⟩ d).trans (hjoin.1 d).symm
    · obtain ⟨r, rfl⟩ : ∃ r, j = p + 1 + r := ⟨_, (Nat.add_sub_of_le hj).symm⟩
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (show p ≤ ρs.length by omega),
        show p + 1 + r - p = r + 1 by omega, List.getElem_cons_succ, List.getElem_drop]
      exact (hsingle ⟨p + 2 + r, by omega⟩ ⟨p + 1 + r, h1⟩
        (Fin.ext (by rw [hfv]; simp [show ¬ p + 2 + r ≤ p by omega]))
        (by simp; omega) d).symm
  exact ⟨p, hp, hfv, hL', hjoin.2⟩

/-- **The lower level of the collision.**  Where late curves with a sequence of chords tend to a
curve with the join at `l` and are unbranched near its heights, the height of the level `l` tends
to that of the join. -/
theorem tendsto_collision_height (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {l : ℕ}
    {hl : l + 1 < ρs.length} {hlL : l < L.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    {t : Fin L.length → ℝ} (ht : StrictMono t) (hE : ∀ q ∈ E, ∃ j, v q = 1 + t j * Complex.I)
    (hfull : ∀ j, ∃ R > 0, ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t j) ζ}.ncard = H.genus)
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hdn : ∀ n, H.IsDomain (un n) dom)
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) {tn : ℕ → Fin ρs.length → ℝ}
    (htn : ∀ n, StrictMono (tn n))
    (hcov : ∀ n, ∀ q ∈ En n, ∃ i, vn n q = 1 + tn n i * Complex.I)
    (hiff : ∀ n (i : Fin ρs.length) c, c ∈ ρs[(i : ℕ)] ↔
      ∃ q ∈ En n, vn n q = 1 + tn n i * Complex.I ∧ H.HasChord (un n) q c) :
    Tendsto (fun n => tn n ⟨l, by omega⟩) atTop (𝓝 (t ⟨l, hlL⟩)) := by
  classical
  have hlen : L.length + 1 = ρs.length := by
    have e := congrArg List.length hL
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at e
    omega
  have hs := isSimpleCurve_of_isCurve hc
  have hsn := fun n => isSimpleCurve_of_isCurve (hcn n)
  obtain ⟨W, hW⟩ := Adjunction.exists_isAngularField (H := H)
  obtain ⟨M, K, hMK⟩ := exists_curveMap_bounds (hU.mem_nhds hpU) hJ hW x y dom ρs
  obtain ⟨B, hlm⟩ := exists_isLimitMap_of_tendsto hc hw (M := M)
    (fun n => ⟨x, y, ρs, (hMK (wn n) ⟨_, _, _, _, _, _, _, _, hcn n, hdn n, hwn n⟩).1⟩) hlim
  -- the chords of the limit at its heights
  obtain ⟨t', ht', -, hiff', -⟩ := hs.exists_height_data hc.nonempty_chords hw
  obtain rfl : t' = t := by
    refine (ht'.range_inj ht).1 (eq_of_subset_of_ncard_le (range_subset_iff.2 fun i => ?_) ?_)
    · obtain ⟨c, hc'⟩ := hc.nonempty_chords _ (List.getElem_mem (l := L) i.2)
      obtain ⟨q, hq, hqv, -⟩ := (hiff' i c).1 hc'
      obtain ⟨j, hj⟩ := hE q hq
      exact ⟨j, by simpa using congrArg Complex.im (hj.symm.trans hqv)⟩
    · rw [ncard_range_of_injective ht.injective, ncard_range_of_injective ht'.injective]
  -- the limit meets the puncture at its heights only and at neither end
  obtain ⟨hpts, hbot, htop⟩ :
      (∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm w (1, s)) → ∃ j, t' j = s) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w (-Complex.I)) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w Complex.I) := by
    obtain ⟨w', hw', hp, -, ⟨-, hb⟩, -, ht''⟩ := hs.toIsCurveData.exists_isTautological
    obtain rfl := hw.unique hw'
    refine ⟨fun s hs' => ?_, fun h => (x.2.1 ((hb _).1 h)).1.2 rfl,
      fun h => (y.2.1 ((ht'' _).1 h)).1.2 rfl⟩
    obtain ⟨q, -, hqv, hqu⟩ := (hp (1, s) (by simp) _).1 hs'
    obtain ⟨j, hj⟩ := hE q ((hs.eq_puncture_iff q).1 hqu)
    exact ⟨j, by simpa using congrArg Complex.im (hj.symm.trans hqv)⟩
  have hnear : ∀ a > 0, ∀ᶠ n in atTop, ∀ i, ∃ j, |tn n i - t' j| < a := fun a ha =>
    (eventually_height_near hlim hpts htop hbot ha).mono fun n hn i => hn _ <| by
      obtain ⟨c, hc'⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) i.2)
      obtain ⟨q, hq, hqv, -⟩ := (hiff n i c).1 hc'
      obtain ⟨w', hw', hp, -⟩ := (hsn n).toIsCurveData.exists_isTautological
      rw [(hwn n).unique hw']
      exact (hp (1, tn n i) (by simp) _).2 ⟨q, fun h =>
        disjoint_left.1 (hsn n).punctures.2.2.2 h hq,
        by simpa using hqv, ((hsn n).eq_puncture_iff q).2 hq⟩
  obtain ⟨a₀, ha₀, hgap⟩ : ∃ a₀ > 0, ∀ j j', j ≠ j' → 3 * a₀ < |t' j - t' j'| := by
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ j j', j ≠ j' → 3 * a < |t' j - t' j'| :=
      eventually_all.2 fun j => eventually_all.2 fun j' => by
        by_cases hjj : j = j'
        · exact .of_forall fun a h => absurd hjj h
        · exact ((((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
            (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 fun h => hjj (ht.injective h))))).filter_mono
              nhdsWithin_le_nhds).mono fun a ha _ => ha
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨a, ha, h⟩
  -- along a subsequence each level has one height of the limit
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  let F : ℕ → Fin ρs.length → Fin L.length := fun n i =>
    if h : ∃ j, |tn (ns n) i - t' j| < a₀ then h.choose else ⟨l, hlL⟩
  obtain ⟨f, hf⟩ := Finite.exists_infinite_fiber F
  rw [Set.infinite_coe_iff] at hf
  obtain ⟨χ, hχ, hχf⟩ := extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => F n = f)).2 hf)
  obtain ⟨θ, hθ, hψ⟩ := strictMono_subseq_of_tendsto_atTop (hns.comp hχ.tendsto_atTop)
  set ψ : ℕ → ℕ := fun n => ns (χ (θ n)) with hψdef
  replace hψ : StrictMono ψ := hψ
  refine ⟨fun n => χ (θ n), ?_⟩
  have hconv : ∀ i, Tendsto (fun n => tn (ψ n) i) atTop (𝓝 (t' (f i))) := fun i => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hnear (min ε a₀) (lt_min hε ha₀))] with n hn
    obtain ⟨j, hj⟩ := hn i
    have hex : ∃ j, |tn (ns (χ (θ n))) i - t' j| < a₀ := ⟨j, hj.trans_le (min_le_right _ _)⟩
    have hch := hex.choose_spec
    have hfi : hex.choose = f i := by
      rw [← hχf (θ n)]
      simp only [F, dif_pos hex]
    rw [hfi] at hch
    obtain rfl : j = f i := by_contra fun hne => by
      linarith [hgap _ _ hne, abs_sub_le (t' j) (tn (ψ n) i) (t' (f i)),
        abs_sub_comm (t' j) (tn (ψ n) i), hj.trans_le (min_le_right ε a₀), hch,
        show tn (ψ n) i = tn (ns (χ (θ n))) i from rfl]
    simpa [Real.dist_eq] using hj.trans_le (min_le_left _ _)
  have hh : IsLimitMap H Js M (fun n => translate ((fun _ => (0 : ℝ)) n) (wn (ψ n)))
      (stripForm w) B := by
    simpa only [Orbits.translate_zero] using hlm.comp hψ
  obtain ⟨p, hp, hfv, hL', hcard'⟩ := exists_collision_at hh hU hpU hJ hc hw ht hiff'
    (fun n => hcn (ψ n)) (fun n => hwn (ψ n)) (fun n => htn (ψ n)) (fun n => hcov (ψ n))
    (fun n => hiff (ψ n)) hlen hgap ha₀ hconv fun j =>
      (hfull j).imp fun R hR => ⟨hR.1, hψ.tendsto_atTop.eventually hR.2⟩
  let p₀ : Fin ρs.length := ⟨p, by omega⟩
  have hne : ∀ ρ ∈ ρs, ρ.Nonempty := (hcn 0).nonempty_chords
  obtain rfl : p = l := by
    rcases lt_trichotomy p l with h | h | h
    · exact absurd (hL'.symm.trans hL) (collide_ne_collide hm hne (by omega) h hcard')
    · exact h
    · exact absurd (hL.symm.trans hL') (collide_ne_collide hm hne hl h hcard)
  have hpl : f p₀ = ⟨p, hlL⟩ := Fin.ext (by rw [hfv]; simp [p₀])
  simpa only [hpl] using hconv p₀

end BorderedFloer.Strips.East

end
