/-
The class of a disk that is near a chain of disks.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.CPT.CloseArcs
import Canon.Lemmas.FloerAnalysis.CPT.PathCut
import Canon.Lemmas.FloerAnalysis.CPT.StripArcs

/-!
# Classes of chains

A Whitney disk which, read at the times of the strip, is near a chain of disks on windows of time
and near their common ends between the windows has the class of the composite of the chain.  Hence
along a sequence of disks that converges to a chain the class is eventually this composite.

## Main results

* `FloerAnalysis.CPT.ShortPaths.homotopic_concat`: the criterion for paths of arcs.
* `FloerAnalysis.IsChainLimit.eventually_classEquiv_eq`: the class of a sequence that converges to
  a chain.
-/

open Set Topology Filter unitInterval HeegaardFloer
open scoped Real

namespace FloerAnalysis.CPT

/-! ### Translations in time -/

/-- The map of parameters that is the translation of time by `a`. -/
noncomputable def shiftMap (a : ℝ) (t : I) : I :=
  ⟨(t : ℝ) * Real.exp (π * a) / ((t : ℝ) * Real.exp (π * a) + (1 - (t : ℝ))), by
    have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    have h2 : 0 ≤ (t : ℝ) * Real.exp (π * a) := mul_nonneg t.2.1 (Real.exp_pos _).le
    exact ⟨div_nonneg h2 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩⟩

/-- The translation of time is continuous in the parameter. -/
theorem continuous_shiftMap (a : ℝ) : Continuous (shiftMap a) := by
  refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) _
  intro h
  have h1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have h2 : 0 ≤ (t : ℝ) * Real.exp (π * a) := mul_nonneg t.2.1 (Real.exp_pos _).le
  have ht : (t : ℝ) = 1 := by linarith
  rw [ht] at h
  linarith [Real.exp_pos (π * a)]

/-- The translation fixes the two ends. -/
theorem shiftMap_ends (a : ℝ) : shiftMap a 0 = 0 ∧ shiftMap a 1 = 1 := by
  constructor <;> exact Subtype.ext (by simp [shiftMap])

/-- The translation adds `a` to the time. -/
theorem shiftMap_timeParam (a T : ℝ) : shiftMap a (timeParam T) = timeParam (T + a) := by
  refine Subtype.ext ?_
  have h : Real.exp (-(π * (T + a))) = Real.exp (-(π * T)) / Real.exp (π * a) := by
    rw [← Real.exp_sub]
    ring_nf
  simp only [shiftMap, coe_timeParam, h]
  have h1 := Real.exp_pos (-(π * T))
  have h2 := Real.exp_pos (π * a)
  have h3 : Real.exp (π * a) + Real.exp (-(π * T)) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [← add_mul, mul_inv_cancel₀ h3]

/-- The parameters of times are strictly between `0` and `1`. -/
theorem coe_timeParam_mem (T : ℝ) : (timeParam T : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- The parameter increases with the time. -/
theorem coe_timeParam_le_iff {T T' : ℝ} : (timeParam T : ℝ) ≤ timeParam T' ↔ T ≤ T' :=
  Real.sigmoid_le_iff.trans (mul_le_mul_iff_of_pos_left Real.pi_pos)

/-! ### The criterion for paths of arcs -/

variable {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W] {Ta Tb : Set X}

/-- Two arcs are nearer than `r` at every parameter, distances being measured through `e`. -/
def ArcNear (e : X → W) (r : ℝ) (f g : ArcSpace Ta Tb) : Prop :=
  ∀ s, dist (e (f.1 s)) (e (g.1 s)) < r

variable {e : X → W}

/-- Arcs near a third one are near each other. -/
theorem ArcNear.trans_right {r r' r'' : ℝ} {f g h : ArcSpace Ta Tb} (hf : ArcNear e r f h)
    (hg : ArcNear e r' g h) (hr : r + r' ≤ r'') : ArcNear e r'' f g := fun s => by
  linarith [hf s, hg s, dist_triangle_right (e (f.1 s)) (e (g.1 s)) (e (h.1 s))]

/-- A larger radius allows more. -/
theorem ArcNear.mono {r r' : ℝ} {f g : ArcSpace Ta Tb} (hf : ArcNear e r f g) (hr : r ≤ r') :
    ArcNear e r' f g := fun s => (hf s).trans_le hr

/-- Radii for a set of short paths: pairs nearer than `δ + ε` are joined, and the paths between
pairs nearer than `ε` stay within `δ` of their end. -/
structure Radii (P : ShortPaths Ta Tb) (e : X → W) (δ ε : ℝ) : Prop where
  /-- The smaller radius is positive. -/
  pos : 0 < ε
  /-- The radii are ordered. -/
  le : ε ≤ δ
  /-- Near pairs are joined. -/
  mem : ∀ p q, dist (e p) (e q) < δ + ε → (p, q) ∈ P.domain
  /-- Short paths stay near their end. -/
  path : ∀ p q, dist (e p) (e q) < ε → ∀ s τ, dist (e (P.path (s, τ, p, q))) (e q) < δ

/-- In a compact space the points nearer than some radius lie in a given open set around the
diagonal. -/
theorem exists_radius {Y Z : Type*} [TopologicalSpace Y] [MetricSpace Z] [CompactSpace Y]
    {e : Y → Z} (he : Continuous e) (hinj : Function.Injective e) {O : Set (Y × Y)}
    (hO : IsOpen O) (hd : ∀ y, (y, y) ∈ O) : ∃ δ > 0, ∀ p q, dist (e p) (e q) < δ → (p, q) ∈ O := by
  rcases (Oᶜ : Set (Y × Y)).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun p q _ => not_not.1 fun hn => h.subset (show (p, q) ∈ Oᶜ from hn)⟩
  obtain ⟨a, ha, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h
    (f := fun a => dist (e a.1) (e a.2)) (by fun_prop : Continuous _).continuousOn
  refine ⟨dist (e a.1) (e a.2), dist_pos.2 fun hae => ha ?_, fun p q hpq => ?_⟩
  · have hy : a = (a.1, a.1) := Prod.ext rfl (hinj hae).symm
    rw [hy]
    exact hd _
  · by_contra hpq'
    exact (hmin (show (p, q) ∈ Oᶜ from hpq')).not_gt hpq

/-- Radii exist when a continuous injective map of a compact space measures the distances. -/
theorem exists_radii {X Z : Type*} [TopologicalSpace X] [MetricSpace Z] [CompactSpace X]
    {Ta Tb : Set X} (P : ShortPaths Ta Tb) {e : X → Z} (he : Continuous e)
    (hinj : Function.Injective e) : ∃ δ ε, Radii P e δ ε := by
  obtain ⟨δ₀, hδ₀, hdom⟩ := exists_radius he hinj P.isOpen P.self_mem
  obtain ⟨W, hW⟩ : ∃ W : Set ((I × I) × X × X), W =
      {b | b.2 ∈ P.domain} ∩
        (fun b => dist (e (P.path (b.1.1, b.1.2, b.2))) (e b.2.2)) ⁻¹' Iio (δ₀ / 2) := ⟨_, rfl⟩
  have hWopen : IsOpen W := by
    rw [hW]
    refine ContinuousOn.isOpen_inter_preimage ?_ (P.isOpen.preimage continuous_snd) isOpen_Iio
    refine continuous_dist.comp_continuousOn ((he.comp_continuousOn ?_).prodMk
      (by fun_prop : Continuous fun b : (I × I) × X × X => e b.2.2).continuousOn)
    exact P.continuousOn.comp (by fun_prop : Continuous fun b : (I × I) × X × X =>
      (b.1.1, b.1.2, b.2)).continuousOn fun b hb => hb
  obtain ⟨η, hη, hηO⟩ := exists_radius he hinj (isOpen_setOf_forall_mem hWopen) fun x k => by
    rw [hW]
    exact ⟨P.self_mem x, by simp [P.const, half_pos hδ₀]⟩
  refine ⟨δ₀ / 2, min η (δ₀ / 2), lt_min hη (half_pos hδ₀), min_le_right _ _,
    fun p q h => hdom p q (by linarith [min_le_right η (δ₀ / 2)]), fun p q h s τ => ?_⟩
  have := hηO p q (h.trans_le (min_le_left _ _)) (s, τ)
  rw [hW] at this
  exact this.2

namespace ShortPaths

variable (P : ShortPaths Ta Tb)

/-- The short paths at every parameter, as a path of arcs. -/
noncomputable def betweenPath {f g : ArcSpace Ta Tb} (h : ∀ s, (f.1 s, g.1 s) ∈ P.domain) :
    Path f g where
  toFun := P.between f g h
  continuous_toFun := by
    have hc : Continuous fun p : I × I => P.path (p.2, p.1, f.1 p.2, g.1 p.2) :=
      P.continuous_path continuous_snd continuous_fst (f.1.continuous.comp continuous_snd)
        (g.1.continuous.comp continuous_snd) fun p => h p.2
    exact Continuous.subtype_mk ((⟨_, hc⟩ : C(I × I, X)).curry.continuous) _
  source' := Subtype.ext (ContinuousMap.ext fun s => (P.endpoints s _ _ (h s)).1)
  target' := Subtype.ext (ContinuousMap.ext fun s => (P.endpoints s _ _ (h s)).2)

variable {P} {δ ε : ℝ}

/-- Paths of arcs that are near at every time of the strip are homotopic. -/
theorem homotopic_of_arcNear (hP : Radii P e δ ε) {f g : ArcSpace Ta Tb} (γ γ' : Path f g)
    (h : ∀ T, ArcNear e (δ + ε) (γ (timeParam T)) (γ' (timeParam T))) : γ.Homotopic γ' := by
  refine P.homotopic_of_forall_mem γ γ' fun t s => ?_
  by_cases h0 : t = 0
  · rw [h0, γ.source, γ'.source]
    exact P.self_mem _
  by_cases h1 : t = 1
  · rw [h1, γ.target, γ'.target]
    exact P.self_mem _
  obtain ⟨T, rfl⟩ := exists_timeParam_eq h0 h1
  exact hP.mem _ _ (h T s)

/-- **A path of arcs near a chain is homotopic to the composite of the chain.**  On the window
`|T - c i| ≤ R` the path `γ` is near the translate of `v i`; `v i` is near its ends outside
`|T| ≤ R`; and between and beyond the windows `γ` is near the point there, with the larger
radius allowed after the last window. -/
theorem homotopic_concat (hP : Radii P e δ ε) {m : ℕ} (g : Fin (m + 1) → ArcSpace Ta Tb)
    (γ : Path (g 0) (g (Fin.last m))) (v : ∀ i : Fin m, Path (g i.castSucc) (g i.succ))
    (c : Fin m → ℝ) {R : ℝ} (hR : 0 < R) (hgap : ∀ i j, i < j → c i + 2 * R ≤ c j)
    (hwin : ∀ i T, c i - R ≤ T → T ≤ c i + R →
      ArcNear e ε (γ (timeParam T)) (v i (timeParam (T - c i))))
    (hbot : ∀ i, ∀ T ≤ -R, ArcNear e ε (v i (timeParam T)) (g i.castSucc))
    (htop : ∀ i, ∀ T ≥ R, ArcNear e ε (v i (timeParam T)) (g i.succ))
    (hneck : ∀ j T, (∀ i : Fin m, i.castSucc < j → c i + R ≤ T) →
      (∀ i : Fin m, j ≤ i.castSucc → T ≤ c i - R) →
      ArcNear e δ (γ (timeParam T)) (g j) ∧
        (j ≠ Fin.last m → ArcNear e ε (γ (timeParam T)) (g j))) :
    γ.Homotopic (Path.concat g v) := by
  induction m with
  | zero =>
    refine (homotopic_of_arcNear hP γ (Path.refl (g 0)) fun T => ?_).trans
      (by rw [Path.concat_zero])
    exact (hneck 0 T (fun i => i.elim0) fun i => i.elim0).1.mono (by linarith [hP.pos])
  | succ m ih =>
    set T₀ := c (Fin.last m) - R with hT₀
    -- the path is near the point before the last window at the time of the cut
    have hcut : ArcNear e ε (γ (timeParam T₀)) (g (Fin.last m).castSucc) := by
      refine (hneck (Fin.last m).castSucc T₀ (fun i hi => ?_) fun i hi => ?_).2
        (Fin.castSucc_ne_last _)
      · linarith [hgap i (Fin.last m) (Fin.castSucc_lt_castSucc_iff.1 hi)]
      · rw [show i = Fin.last m from le_antisymm (Fin.le_last i)
          (Fin.castSucc_le_castSucc_iff.1 hi)]
    have hjoin : ∀ s, ((γ (timeParam T₀)).1 s, (g (Fin.last m).castSucc).1 s) ∈ P.domain :=
      fun s => hP.mem _ _ ((hcut s).trans_le (by linarith [hP.pos, hP.le]))
    obtain ⟨L, Rp, hLR, hL₁, hL₂, hR₁, hR₂⟩ := exists_cut (coe_timeParam_mem T₀).1
      (coe_timeParam_mem T₀).2 γ (P.betweenPath hjoin)
    have hrange : ∀ f ∈ range (P.betweenPath hjoin), ArcNear e δ f (g (Fin.last m).castSucc) := by
      rintro f ⟨τ, rfl⟩ s
      exact hP.path _ _ (hcut s) s τ
    refine hLR.trans ?_
    rw [Path.concat_succ]
    refine Path.Homotopic.hcomp ?_ ?_
    · -- the part before the cut
      refine ih (g ∘ Fin.castSucc) L (fun i => v i.castSucc) (c ∘ Fin.castSucc)
        (fun i j hij => hgap _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)) (fun i T h1 h2 => ?_)
        (fun i T hT => hbot i.castSucc T hT) (fun i T hT => ?_) fun j T h1 h2 => ?_
      · have hlt := hgap i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
        simp only [Function.comp_apply] at h1 h2
        erw [hL₁ _ (coe_timeParam_le_iff.2 (by linarith))]
        exact hwin i.castSucc T h1 h2
      · exact htop i.castSucc T hT
      · simp only [Function.comp_apply] at h1 h2 ⊢
        rcases le_total T T₀ with hT | hT
        · erw [hL₁ _ (coe_timeParam_le_iff.2 hT)]
          have h := hneck j.castSucc T (fun i hi => ?_) fun i hi => ?_
          · exact ⟨(h.2 (Fin.castSucc_ne_last j)).mono hP.le,
              fun _ => h.2 (Fin.castSucc_ne_last j)⟩
          · have hij : i < j := Fin.castSucc_lt_castSucc_iff.1 hi
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
            exact h1 k hij
          · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
            · exact h2 k (Fin.castSucc_le_castSucc_iff.1 hi)
            · exact hT
        · obtain rfl : j = Fin.last m := by
            by_contra hj
            obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 hj
            have := h2 k hk.ge
            have hgk := hgap k.castSucc (Fin.last m) (Fin.castSucc_lt_last k)
            linarith
          exact ⟨hrange _ (hL₂ _ (coe_timeParam_le_iff.2 hT)), fun hne => absurd rfl hne⟩
    · -- the part after the cut
      refine Path.Homotopic.trans ?_ (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _
        (continuous_shiftMap (-(c (Fin.last m)))) (shiftMap_ends _).1 (shiftMap_ends _).2⟩)
      refine homotopic_of_arcNear hP _ _ fun T => ?_
      simp only [Path.coe_reparam, Function.comp_apply, shiftMap_timeParam, ← sub_eq_add_neg]
      rcases le_total T T₀ with hT | hT
      · exact (hrange _ (hR₁ _ (coe_timeParam_le_iff.2 hT))).trans_right
          (hbot _ _ (by linarith)) le_rfl
      rw [hR₂ _ (coe_timeParam_le_iff.2 hT)]
      rcases le_total T (c (Fin.last m) + R) with hT' | hT'
      · exact (hwin _ T hT hT').mono (by linarith [hP.pos, hP.le])
      · refine (hneck (Fin.last (m + 1)) T (fun i _ => ?_) fun i hi => ?_).1.trans_right
          (htop _ _ (by linarith)) le_rfl
        · rcases (Fin.le_last i).eq_or_lt with rfl | hi
          · linarith
          · linarith [hgap i _ hi]
        · exact absurd hi (Fin.castSucc_lt_last i).not_ge

end ShortPaths

end FloerAnalysis.CPT

namespace FloerAnalysis

open CPT

variable {X W : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace W] {Ta Tb : Set X}

/-- **The class of a chain limit.**  If Whitney disks `u n`, read on the strip, converge to the
chain of the Whitney disks `w i`, then eventually the class of `u n` is the composite of the
classes of the chain, in the paths of arcs. -/
theorem IsChainLimit.eventually_classEquiv_eq (P : CPT.ShortPaths Ta Tb) {e : X → W}
    (he : Continuous e) (hinj : Function.Injective e) {m : ℕ} {p : Fin (m + 1) → X}
    (hp : ∀ j, p j ∈ Ta ∩ Tb)
    (u : ℕ → {u : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p 0) (p (Fin.last m)) u})
    (w : ∀ i : Fin m, {w : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p i.castSucc) (p i.succ) w})
    {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (u n).1 z)) m (e ∘ p)
      (fun i z => e (stripForm (w i).1 z)) c) :
    ∀ᶠ n in atTop, WhitneyPath.classEquiv (hp 0) (hp (Fin.last m)) (Quot.mk _ (u n)) =
      Path.Homotopic.Quotient.mk (Path.concat (fun j => WhitneyPath.constArc (p j) (hp j))
        fun i => timePath (w i)) := by
  obtain ⟨δ, ε, hP⟩ := exists_radii P he hinj
  obtain ⟨R₀, hR₀⟩ := h.neck ε hP.pos
  choose Rb hRb using fun i => h.end_bot i ε hP.pos
  choose Rt hRt using fun i => h.end_top i ε hP.pos
  obtain ⟨R, hR, hRR₀, hRi⟩ : ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∀ i, Rb i ≤ R ∧ Rt i ≤ R := by
    refine ⟨1 + |R₀| + ∑ i, (|Rb i| + |Rt i|), by positivity, ?_, fun i => ?_⟩
    · have : 0 ≤ ∑ i, (|Rb i| + |Rt i|) := by positivity
      linarith [le_abs_self R₀]
    · have := Finset.single_le_sum (f := fun i => |Rb i| + |Rt i|) (fun j _ => by positivity)
        (Finset.mem_univ i)
      constructor <;> linarith [abs_nonneg R₀, le_abs_self (Rb i), le_abs_self (Rt i),
        abs_nonneg (Rb i), abs_nonneg (Rt i)]
  have hgap : ∀ᶠ n in atTop, ∀ a : Fin m × Fin m, a.1 < a.2 → c n a.1 + 2 * R ≤ c n a.2 :=
    eventually_all.2 fun a => by
      by_cases ha : a.1 < a.2
      · filter_upwards [(h.gap a.1 a.2 ha).eventually_ge_atTop (2 * R)] with n hn _ using by linarith
      · exact Eventually.of_forall fun n h' => absurd h' ha
  have hwin : ∀ᶠ n in atTop, ∀ i : Fin m, ∀ z ∈ stripBox (-R) R,
      dist (e (stripForm (u n).1 (z.1, z.2 + c n i))) (e (stripForm (w i).1 z)) < ε :=
    eventually_all.2 fun i => h.tendsto i R ε hP.pos
  filter_upwards [hgap, hwin, hR₀] with n hgap hwin hneck
  rw [classEquiv_mk]
  refine Path.Homotopic.Quotient.eq.2 (CPT.ShortPaths.homotopic_concat hP
    (fun j => WhitneyPath.constArc (p j) (hp j)) (timePath (u n)) (fun i => timePath (w i))
    (c n) hR (fun i j hij => hgap (i, j) hij) (fun i T h1 h2 s => ?_) (fun i T hT s => ?_)
    (fun i T hT s => ?_) fun j T h1 h2 => ?_)
  · rw [timePath_timeParam, timePath_timeParam]
    have := hwin i ((s : ℝ), T - c n i) ⟨s.2, by linarith, by linarith⟩
    simpa using this
  · rw [timePath_timeParam]
    exact hRb i ((s : ℝ), T) ⟨s.2, by simpa using hT.trans (by linarith [(hRi i).1])⟩
  · rw [timePath_timeParam]
    exact hRt i ((s : ℝ), T) ⟨s.2, by simpa using ((hRi i).2.trans hT)⟩
  · have : ArcNear e ε (timePath (hx := hp 0) (hy := hp (Fin.last m)) (u n) (timeParam T))
        (WhitneyPath.constArc (p j) (hp j) : ArcSpace Ta Tb) := fun s => by
      rw [timePath_timeParam]
      exact hneck j ((s : ℝ), T) ⟨s.2, mem_univ _⟩
        (fun i hi => by change c n i + R₀ ≤ T; linarith [h1 i hi])
        (fun i hi => by change T ≤ c n i - R₀; linarith [h2 i hi])
    exact ⟨this.mono hP.le, fun _ => this⟩

end FloerAnalysis

namespace FloerAnalysis

open CPT

/-- A sequence of Whitney disks that converges to one disk, in the sense of chains, eventually
has its class. -/
theorem IsChainLimit.eventually_mk_eq {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace W] {Ta Tb : Set X} (P : CPT.ShortPaths Ta Tb) {e : X → W}
    (he : Continuous e) (hinj : Function.Injective e) {p : Fin 2 → X}
    (hp : ∀ j, p j ∈ Ta ∩ Tb)
    (u : ℕ → {u : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p 0) (p (Fin.last 1)) u})
    (w : ∀ i : Fin 1, {w : C(Metric.closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk Ta Tb (p i.castSucc) (p i.succ) w})
    {c : ℕ → Fin 1 → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (u n).1 z)) 1 (e ∘ p)
      (fun i z => e (stripForm (w i).1 z)) c) :
    ∀ᶠ n in atTop, (Quot.mk _ (u n) : WhitneyClass Ta Tb (p 0) (p (Fin.last 1))) =
      Quot.mk _ (w 0) := by
  filter_upwards [h.eventually_classEquiv_eq P he hinj hp u w] with n hn
  apply (WhitneyPath.classEquiv (hp 0) (hp (Fin.last 1))).injective
  rw [hn]
  refine (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.concat_one _ _)).trans ?_
  exact (classEquiv_mk (hx := hp (Fin.castSucc 0)) (hy := hp (Fin.succ 0)) (w 0)).symm

end FloerAnalysis
