/-
The sources of the curves near a collision of levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Heights
import Canon.Lemmas.BorderedFloer.Strips.East.CollisionChords
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsCarried
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLevel
import Canon.Lemmas.BorderedFloer.Strips.Generic.Constancy
import Canon.Lemmas.BorderedFloer.Strips.Source.Universality

/-!
# The sources of the curves near a collision

Let curves with a sequence of sets of chords tend to a curve with one level fewer, of embedded
index one less, the lower of two neighbouring levels staying at the height of a split level.
Then for the late curves the upper one tends to that height from above, every sheet of the level
carries at the two heights the chords of the split, the other levels tend to their heights with
the punctures on their sheets, and the sources are the deformed source of the limit with the
punctures of the split.

## Main results

* `BorderedFloer.Strips.eventually_height_near`: late punctures are near those of the limit.
* `BorderedFloer.Strips.eventually_ncard_fibre`: late curves branch only in the branch discs.
* `BorderedFloer.Strips.East.LevelSplit.IsSplitAlong.endDirection_edge`: the rays of the limit.
* `BorderedFloer.Strips.East.IsSheetLog.exists_extreme_chords`: the first and the last chord of
  a sheet.
* `BorderedFloer.Strips.East.LevelSplit.IsSplitAlong.exists_deformedSource`: the sources.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis AlgebraicTopology SectorPuncture

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Where maps of the disc converge to a map that meets the puncture on the edge at one at given
heights only and at neither end, late maps meet it there only near these heights. -/
theorem eventually_height_near
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hlim : Tendsto wn atTop (𝓝 w)) {κ : Type*} {t : κ → ℝ}
    (hpt : ∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm w (1, s)) → ∃ j, t j = s)
    (htop : H.puncture ∉ SymmetricProductSpace.points (diskExtension w Complex.I))
    (hbot : H.puncture ∉ SymmetricProductSpace.points (diskExtension w (-Complex.I))) {a : ℝ}
    (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm (wn n) (1, s)) →
      ∃ j, |s - t j| < a := by
  set O : Set (SymmetricProductSpace H.Surface H.genus) :=
    {b | H.puncture ∈ SymmetricProductSpace.points b}ᶜ
  have hO : IsOpen O := (isClosed_puncture_mem H).isOpen_compl
  have hend : ∀ c ∈ closedBall (0 : ℂ) 1, diskExtension w c ∈ O →
      ∃ δ > 0, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ closedBall c δ → w z ∈ O := by
    intro c hc hcO
    rw [StripDisc.diskExtension_apply hc] at hcO
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1
      (w.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hcO))
    exact ⟨δ / 2, half_pos hδ, fun z hz => hδO (show z ∈ ball ⟨c, hc⟩ δ by
      rw [mem_ball, Subtype.dist_eq]; exact (mem_closedBall.1 hz).trans_lt (half_lt_self hδ))⟩
  obtain ⟨δ₁, hδ₁, hO₁⟩ := hend Complex.I (by simp) htop
  obtain ⟨δ₂, hδ₂, hO₂⟩ := hend (-Complex.I) (by simp) hbot
  obtain ⟨R₁, hR₁⟩ := StripDisc.exists_forall_stripMap_mem_top (closedBall_mem_nhds _ hδ₁)
  obtain ⟨R₂, hR₂⟩ := StripDisc.exists_forall_stripMap_mem_bot (closedBall_mem_nhds _ hδ₂)
  have hre : ∀ s : ℝ, (((1 : ℝ) : ℂ) + s * Complex.I).re ∈ Icc (0 : ℝ) 1 := fun s => by simp
  have hcont : Continuous fun s : ℝ => stripMap (((1 : ℝ) : ℂ) + s * Complex.I) :=
    continuous_iff_continuousAt.2 fun s => ((StripDisc.contDiffAt_stripMap (n := 0)
      (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (hre s).1 (hre s).2)).continuousAt).comp
        (f := fun s : ℝ => ((1 : ℝ) : ℂ) + s * Complex.I) (by fun_prop)
  have hmid : IsCompact (Icc (-R₂) R₁ \ ⋃ j, ball (t j) a) :=
    isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_ball)
  set K₀ : Set ℂ := closedBall Complex.I δ₁ ∪ closedBall (-Complex.I) δ₂ ∪
    (fun s : ℝ => stripMap (((1 : ℝ) : ℂ) + s * Complex.I)) '' (Icc (-R₂) R₁ \ ⋃ j, ball (t j) a)
  have hK₀ : IsClosed K₀ :=
    (isClosed_closedBall.union isClosed_closedBall).union (hmid.image hcont).isClosed
  have hK : IsCompact {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ K₀} :=
    (hK₀.preimage continuous_subtype_val).isCompact
  have hmap : MapsTo w {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ K₀} O := by
    rintro z ((hz | hz) | ⟨s, hs, hz⟩)
    · exact hO₁ z hz
    · exact hO₂ z hz
    · intro hp
      obtain ⟨j, hj⟩ := hpt s (by
        rw [stripForm, show stripMap (((1 : ℝ) : ℂ) + s * Complex.I) = z from hz,
          StripDisc.diskExtension_apply z.2]
        exact hp)
      exact hs.2 (mem_iUnion.2 ⟨j, by rw [hj]; exact mem_ball_self ha⟩)
  filter_upwards [hlim.eventually (ContinuousMap.eventually_mapsTo hK hO hmap)] with n hn s hs
  by_contra hfar
  push Not at hfar
  have hball := StripDisc.stripMap_mem_closedBall (hre s)
  rw [stripForm, StripDisc.diskExtension_apply hball] at hs
  refine hn (show stripMap (((1 : ℝ) : ℂ) + s * Complex.I) ∈ K₀ from ?_) hs
  rcases le_or_gt R₁ s with h1 | h1
  · exact .inl (.inl (hR₁ _ (hre s) (by simpa using h1)))
  rcases le_or_gt R₂ (-s) with h2 | h2
  · exact .inl (.inr (hR₂ _ (hre s) (by simpa using h2)))
  refine .inr ⟨s, ⟨⟨by linarith, h1.le⟩, ?_⟩, rfl⟩
  simp only [mem_iUnion, mem_ball, Real.dist_eq, not_exists, not_lt]
  exact hfar

/-- **Late curves branch only in the branch discs.**  Curves with one level more and the index
one more that tend to a curve have full fibres away from its branch values. -/
theorem eventually_ncard_fibre {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {V : Set H.Surface} {Js : H.StructureFamily}
    {x y : H.Generator} {dom : H.Surface → ℤ}
    {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {Xn : ℕ → Type}
    [∀ n, TopologicalSpace (Xn n)] [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
    {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hdom : H.IsDomain u dom) (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y dom ρs = H.embeddedIndex x y dom L + 1)
    (hord : ∀ i, 2 ≤ D.order i)
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → (∀ i, σ ≤ ‖c - D.value i‖) →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus := by
  have hre := fun (c : ℂ) (hc : c.re ∈ Icc (0 : ℝ) 1) =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le hc)
  have hA : IsEmbeddedApproximationOn H (closedBall 0 1) Js (fun _ => Js) x y L x y ρs Pm Pp E u v w
      Pmn Ppn En un vn :=
    { curve := isSimpleCurve_of_isCurve hc
      tautological := hw
      curves := fun n => isSimpleCurve_of_isCurve (hcn n)
      converges := ⟨wn, hwn, fun ζ hζ => tendsto_fibreValues (hlim.comp tendsto_fst)
        (tendsto_snd.mono_right nhdsWithin_le_nhds) (mem_closedBall_zero_iff.1 hζ)
        ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun a ha =>
          mem_closedBall_zero_iff.1 ha)⟩
      embedded := hc
      embeddeds := hcn
      structures := tendsto_const_nhds }
  have hsc := hA.curve
  have hscn := hA.curves
  have := hsc.source.1
  have := hsc.source.2
  obtain ⟨W, hW⟩ := Adjunction.exists_isAngularField (H := H)
  have hι : twiceIotaSequence ρs = twiceIotaSequence L := by
    have hlen' : (L.length : ℚ) + 1 = ρs.length := by exact_mod_cast hlen
    simp only [AnalyticBorderedDiagram.embeddedIndex] at hindex
    exact_mod_cast (show (twiceIotaSequence ρs : ℚ) = twiceIotaSequence L by linarith)
  have hχ : ∀ᶠ n in atTop, eulerCharacteristic (Xn n) = eulerCharacteristic X :=
    (hlim.eventually (hsc.eventually_isDomain hw hJ hdom)).mono fun n hn =>
      eulerCharacteristic_eq_of_twiceIota hι hV hW hJ hJ hc (hcn n) hdom
        (hn (Xn n) Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n) (hscn n) hJ (hwn n))
  obtain ⟨r, bb, Ψb, hr, hbb, hΨb, hlimb⟩ := hA.exists_branchLifts (D := D)
    (fun c hc => hre c (Ioo_subset_Icc_self hc)) hJ (fun _ => hJ) hord
  filter_upwards [hχ, hA.eventually_exists_ramified D (fun i => (hr i).1) hbb hΨb hlimb hσ]
    with n hn ⟨T, hT, hsum⟩ c hc hcσ
  refine (hscn n).ncard_eq_of_ramification_le (fun c hc => (hT c hc).1) (le_trans ?_ hsum) hc
    fun hcT => ?_
  · have h1 := (hscn n).eulerCharacteristic_eq
    rw [hn, hsc.eulerCharacteristic_eq] at h1
    have h2 := hsc.ramification_le D
    omega
  · obtain ⟨i, hi⟩ := (hT c hcT).2
    exact (hcσ i).not_gt hi

namespace East

/-- A monotone map onto an interval of indices moves no faster than its argument. -/
private theorem val_le_of_monotone {N m : ℕ} {f : Fin N → Fin m} (hf : Monotone f)
    (hs : Function.Surjective f) {a b : Fin N} (hab : a ≤ b) :
    (f b : ℕ) ≤ f a + ((b : ℕ) - a) := by
  classical
  have hsub : Finset.Icc (f a) (f b) ⊆ (Finset.Icc a b).image f := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨x, rfl⟩ := hs j
    refine Finset.mem_image.2 ?_
    rcases lt_or_ge x a with hxa | hax
    · exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩, le_antisymm h1 (hf hxa.le)⟩
    rcases lt_or_ge b x with hbx | hxb
    · exact ⟨b, Finset.mem_Icc.2 ⟨hab, le_rfl⟩, le_antisymm (hf hbx.le) h2⟩
    · exact ⟨x, Finset.mem_Icc.2 ⟨hax, hxb⟩, rfl⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Fin.card_Icc] at h
  omega

namespace IsSheetLog

variable {X : Type} {u : X → H.Surface} {σ : ℂ → X} {R θ : ℝ} {Q : Finset ℝ}
  {c : ℝ → Fin (4 * k) × Fin (4 * k)} {g : ℂ → ℂ}

/-- The direction on the axis counts the chords above. -/
theorem endDirection_eq (h : IsSheetLog H u σ R θ Q c g) {s : ℝ} (hs : |s| < R) (hsQ : s ∉ Q) :
    endDirection H (u (σ s)) =
      Complex.exp (((θ + π * ∑ q ∈ Q.filter (s < ·), exponent H (c q) : ℝ) : ℂ) * Complex.I) := by
  have hne : (‖H.endChart (u (σ s))‖ : ℂ) ≠ 0 := by
    rw [h.2.2.1 s ⟨by simpa using hs, by simp⟩ fun q hq e =>
      hsQ (Complex.ofReal_injective e ▸ hq)]
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
  rw [endDirection]
  nth_rewrite 1 [h.exp_arg_eq hs hsQ]
  exact mul_div_cancel_left₀ _ hne

/-- **The first and the last chord.**  A sheet whose two sides run on different rays has a
puncture between them; its first chord begins on the lower ray and its last ends on the upper. -/
theorem exists_extreme_chords (h : IsSheetLog H u σ R θ Q c g) {b : ℝ} (hb : |b| < R)
    (hQ : ∀ q ∈ Q, |q| < b) {p p' : Fin (4 * k)} (hpp : p ≠ p')
    (hlo : endDirection H (u (σ (-b : ℝ))) = Complex.exp ((H.angle p : ℂ) * Complex.I))
    (hhi : endDirection H (u (σ (b : ℝ))) = Complex.exp ((H.angle p' : ℂ) * Complex.I)) :
    ∃ q₀ ∈ Q, ∃ q₁ ∈ Q, (∀ q ∈ Q, q₀ ≤ q ∧ q ≤ q₁) ∧ (c q₀).1 = p ∧ (c q₁).2 = p' := by
  classical
  have htopE : Q.filter (b < ·) = ∅ := Finset.filter_eq_empty_iff.2 fun q hq =>
    not_lt.2 (abs_lt.1 (hQ q hq)).2.le
  have hbotA : Q.filter (-b < ·) = Q := Finset.filter_true_of_mem fun q hq =>
    (abs_lt.1 (hQ q hq)).1
  rw [h.endDirection_eq (by rwa [abs_neg]) fun hq => by
    linarith [(abs_lt.1 (hQ _ hq)).1], hbotA] at hlo
  rw [h.endDirection_eq hb fun hq => lt_irrefl b ((le_abs_self b).trans_lt (hQ _ hq)),
    htopE, Finset.sum_empty, mul_zero, add_zero] at hhi
  have hne : Q.Nonempty := by
    by_contra hQe
    rw [Finset.not_nonempty_iff_eq_empty.1 hQe, Finset.sum_empty, mul_zero, add_zero, hhi] at hlo
    exact hpp (injective_exp_angle hlo).symm
  refine ⟨_, Q.min'_mem hne, _, Q.max'_mem hne,
    fun q hq => ⟨Q.min'_le q hq, Q.le_max' q hq⟩, injective_exp_angle (H := H) ?_,
    injective_exp_angle (H := H) ?_⟩
  · set q₀ := Q.min' hne
    have hins : Q = insert q₀ (Q.filter (q₀ < ·)) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun hq => (Q.min'_le q hq).eq_or_lt.elim (fun e => .inl e.symm) fun e => .inr ⟨hq, e⟩,
        fun hq => hq.elim (fun e => e ▸ Q.min'_mem hne) And.left⟩
    have hsum : θ + π * ∑ q ∈ Q, exponent H (c q) =
        θ + π * ∑ q ∈ Q.filter (q₀ < ·), exponent H (c q) +
          (H.angle (c q₀).1 - H.angle (c q₀).2) := by
      conv_lhs => rw [hins, Finset.sum_insert (by simp)]
      rw [mul_add, exponent, mul_div_cancel₀ _ Real.pi_pos.ne']
      ring
    show Complex.exp _ = Complex.exp _
    rw [← hlo, hsum, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← (h.2.2.2 q₀ (Q.min'_mem hne)).2.2, ← Complex.exp_add]
    push_cast
    ring_nf
  · show Complex.exp _ = Complex.exp _
    rw [(h.2.2.2 _ (Q.max'_mem hne)).2.2, ← hhi,
      Finset.filter_eq_empty_iff.2 fun q hq => not_lt.2 (Q.le_max' q hq)]
    simp

end IsSheetLog

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {S : LevelSplit M t₀}
  {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}

namespace LevelSplit.IsSplitAlong

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- An exponent is nonzero exactly when its two ends differ. -/
theorem exps_ne_zero_iff (hS : S.IsSplitAlong ρ σ pt md tp) {q : X} (hq : q ∈ S.level) :
    (S.exps q 0 ≠ 0 ↔ pt q ≠ md q) ∧ (S.exps q 1 ≠ 0 ↔ md q ≠ tp q) := by
  obtain ⟨-, hb₁, hb₀⟩ := hS.angles q hq
  have key : ∀ (e : ℝ) (a a' : Fin (4 * k)), π * e = H.angle a - H.angle a' →
      (e ≠ 0 ↔ a ≠ a') := fun e a a' h => by
    rw [ne_eq, ne_eq, ← H.angle_spec.1.injective.eq_iff, ← sub_eq_zero (a := H.angle a), ← h]
    simp [Real.pi_pos.ne']
  exact ⟨key _ _ _ hb₀, key _ _ _ hb₁⟩

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The two sides of a sheet of the level run on the rays of its first and its last end, which
differ. -/
theorem endDirection_edge (hS : S.IsSplitAlong ρ σ pt md tp) {q : X} (hq : q ∈ S.level) {s : ℝ}
    (hs : |s| < S.radius) (hs0 : s ≠ 0) :
    pt q ≠ tp q ∧ u (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s)) ≠ H.puncture ∧
      endDirection H (u (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s))) =
        Complex.exp ((H.angle (if s < 0 then pt q else tp q) : ℂ) * Complex.I) := by
  have hd := S.isMergeDisc hq
  obtain ⟨hz, -, -, -⟩ := edgePoint_spec hq hs
  obtain ⟨ha, hb₁, hb₀⟩ := hS.angles q hq
  have hpt : H.angle (pt q) = H.angle (tp q) + π * ∑ j, S.exps q j := by
    rw [Fin.sum_univ_two, mul_add]
    linarith
  have hx : ((1 : ℝ), t₀ + s) ∈ mergeRegion t₀ S.radius := by
    refine ⟨le_rfl, ?_⟩
    rw [edgeCoord_one, add_sub_cancel_left, Complex.norm_real]
    exact hs
  have he : edgeCoord t₀ ((1 : ℝ), t₀ + s) = (s : ℂ) := by
    rw [edgeCoord_one, add_sub_cancel_left]
  have hc : M.centre (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s)) =
      u (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + s)) :=
    M.isCentre.eqOn_east _ ⟨q, hd.puncture.2.1, hq.1⟩ (M.cover.mem_nbhd hz.1)
  have hv := hd.value _ hx
  rw [hc, he, upperPower_of_ne _ (by exact_mod_cast hs0), ← Complex.exp_add] at hv
  refine ⟨fun e => ?_, fun h => ?_, ?_⟩
  · rw [e] at hpt
    exact hd.exponent_pos.ne' (by
      have : π * ∑ j, S.exps q j = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left Real.pi_pos.ne')
  · rw [h, H.endChart_spec.2.1] at hv
    exact Complex.exp_ne_zero _ hv.symm
  rw [endDirection, hv, exp_div_norm]
  congr 3
  have hg : (S.holo q (s : ℂ)).im = 0 :=
    hd.holomorphic.2 _ (by simpa using hs) (Complex.ofReal_im s)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, hg, mul_zero, mul_one, zero_mul, add_zero]
  split_ifs with hneg
  · rw [upperLog_im_of_neg (by simp) (by simpa using hneg), hpt, ha]
    ring
  · rw [upperLog_im_of_pos (by simp)
      (by simpa using lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hs0)), ha]
    ring

variable {Js : H.StructureFamily} {x y : H.Generator}
  {dom : H.Surface → ℤ} {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- **The sources near a collision.**  Late curves with the sequence of chords are, for small
parameters vanishing at the level, maps of the deformed source of the merged curve with the
punctures of the split at offsets zero and a small positive one. -/
theorem exists_deformedSource
    {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)} {t : Fin L.length → ℝ} {l : ℕ}
    {hlL : l < L.length} {S : LevelSplit M (t ⟨l, hlL⟩)} {hl : l + 1 < ρs.length}
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hdom : H.IsDomain u dom) (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y dom ρs = H.embeddedIndex x y dom L + 1)
    (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, v q = M.data.centre j)
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w))
    (hlevel : ∀ n, ∃ (tn : Fin ρs.length → ℝ)
      (lab : En n → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono tn ∧ BijOn lab univ {c | c.2 ∈ ρs[(c.1 : ℕ)]'c.1.isLt} ∧
      (∀ q : En n, vn n q = 1 + tn (lab q).1 * Complex.I ∧ H.HasChord (un n) q (lab q).2) ∧
      tn ⟨l, by omega⟩ = t ⟨l, hlL⟩) :
    ∃ (b : ℕ → M.data.Parameter) (d : ℕ → ℝ) (Φ : ∀ n, X → Xn n),
      Tendsto b atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (b n).2 ⟨l, hlL⟩ = 0 ∧ 0 < d n ∧ IsHomeomorph (Φ n) ∧
        Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  let i₀ : Fin L.length := ⟨l, hlL⟩
  let l₀ : Fin ρs.length := ⟨l, by omega⟩
  let l₁ : Fin ρs.length := ⟨l + 1, hl⟩
  choose tn lab htn hlab hlabv htn₀ using hlevel
  have hre := fun (c : ℂ) (hc : c.re ∈ Icc (0 : ℝ) 1) =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le hc)
  have hA : IsEmbeddedApproximationOn H (closedBall 0 1) Js (fun _ => Js) x y L x y ρs Pm Pp E u v w
      Pmn Ppn En un vn :=
    { curve := isSimpleCurve_of_isCurve hc
      tautological := hw
      curves := fun n => isSimpleCurve_of_isCurve (hcn n)
      converges := ⟨wn, hwn, fun ζ hζ => tendsto_fibreValues (hlim.comp tendsto_fst)
        (tendsto_snd.mono_right nhdsWithin_le_nhds) (mem_closedBall_zero_iff.1 hζ)
        ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun a ha =>
          mem_closedBall_zero_iff.1 ha)⟩
      embedded := hc
      embeddeds := hcn
      structures := tendsto_const_nhds }
  have hsc := hA.curve
  have hscn := hA.curves
  have := hsc.source.1
  have := hsc.source.2
  -- late curves branch only in the branch discs
  obtain ⟨r, bb, Ψb, hr, hbb, hΨb, hlimb⟩ := hA.exists_branchLifts (D := M.data)
    (fun c hc => hre c (Ioo_subset_Icc_self hc)) hJ (fun _ => hJ) hord
  have hfulln := fun (σ : ℝ) (hσ : 0 < σ) =>
    eventually_ncard_fibre M.data hV hJ hc hw hdom hlen hindex hord hcn hwn hlim hσ
  -- the sheets at the levels
  obtain ⟨R, Sh, Shn, ⟨hR, hR1, hR1', hRbump⟩, hSh, hShi, hEsheet, hShn, hlimS⟩ :=
    hA.toIsApproximationOn.exists_levelSheets hre ht hcentre hE one_pos
      (fun j q hq _ p hf hu => (eq_of_completion_eq hc hu.symm hf.symm fun h => hq (.inr h)).symm)
      fun σ hσ _ => (hfulln σ hσ).mono fun n hn c hc _ => hn c hc
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  have hreal : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ Dsc := fun s hs => ofReal_mem_halfDisc hs
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have heast : ∀ t' s : ℝ, eastPoint t' (s : ℂ) = 1 + ((t' + s : ℝ) : ℂ) * Complex.I :=
    fun t' s => by simp [eastPoint]; ring
  have hv0 : ∀ j i, v (Sh j i 0) = 1 + t j * Complex.I := fun j i => by
    rw [((hSh j i).lifts 0 h0D).2, eastPoint, mul_zero, add_zero]
  have hjeq : ∀ {j j'}, (1 : ℂ) + t j * Complex.I = 1 + t j' * Complex.I → j = j' := fun h =>
    ht.injective (by simpa using congrArg Complex.im h)
  have hlev : ∀ i, Sh i₀ i 0 ∈ E → Sh i₀ i 0 ∈ S.level := fun i h => ⟨h, hv0 i₀ i⟩
  have hlev' : ∀ q ∈ S.level, ∃ i, Sh i₀ i 0 = q ∧ Sh i₀ i 0 ∈ E := fun q hq => by
    obtain ⟨j, i, rfl⟩ := hEsheet q hq.1
    obtain rfl : j = i₀ := hjeq ((hv0 j i).symm.trans hq.2)
    exact ⟨i, rfl, hq.1⟩
  -- every level has a sheet with a puncture
  obtain ⟨τ, labL, hτ, hlabL, hlabLv⟩ := hc.chords
  have hsheetE : ∀ j, ∃ i, Sh j i 0 ∈ E := by
    have hpick : ∀ j', ∃ j i, Sh j i 0 ∈ E ∧ t j = τ j' := fun j' => by
      obtain ⟨c, hcl⟩ := hc.nonempty_chords _ (List.getElem_mem (l := L) j'.2)
      obtain ⟨q, -, hq⟩ := hlabL.surjOn (show (j', c) ∈ {e | e.2 ∈ L[(e.1 : ℕ)]} from hcl)
      obtain ⟨j, i, hji⟩ := hEsheet q q.2
      refine ⟨j, i, hji ▸ q.2, ?_⟩
      have := congrArg Complex.im ((hv0 j i).symm.trans ((congrArg v hji).trans (hlabLv q).1))
      simpa [hq] using this
    choose φ i hi hφ using hpick
    have hinj : Function.Injective φ := fun a b hab =>
      hτ.injective (by rw [← hφ a, ← hφ b, hab])
    intro j
    obtain ⟨j', rfl⟩ := (Finite.injective_iff_surjective.1 hinj) j
    exact ⟨i j', hi j'⟩
  -- the limit near the puncture
  obtain ⟨w', hw', hpts, hbot, htop⟩ :
      ∃ w', IsTautological H Pm Pp u v w' ∧
        (∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm w' (1, s)) →
          ∃ j, t j = s) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w' (-Complex.I)) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w' Complex.I) := by
    obtain ⟨w', hw', hp, -, ⟨-, hb⟩, -, ht'⟩ := hsc.toIsCurveData.exists_isTautological
    refine ⟨w', hw', fun s hs => ?_, fun h => (x.2.1 ((hb _).1 h)).1.2 rfl,
      fun h => (y.2.1 ((ht' _).1 h)).1.2 rfl⟩
    obtain ⟨q, -, hqv, hqu⟩ := (hp (1, s) (by simp) _).1 hs
    obtain ⟨j, hj⟩ := hE q ((hsc.eq_puncture_iff q).1 hqu)
    exact ⟨j, by simpa [hcentre] using congrArg Complex.im (hj.symm.trans hqv)⟩
  obtain rfl : w' = w := hw'.unique hw
  have hheight : ∀ n, ∀ q ∈ En n, ∀ s : ℝ, vn n q = 1 + s * Complex.I →
      H.puncture ∈ SymmetricProductSpace.points (stripForm (wn n) (1, s)) := fun n q hq s hs => by
    obtain ⟨w', hw', hp, -⟩ := (hscn n).toIsCurveData.exists_isTautological
    rw [(hwn n).unique hw']
    exact (hp (1, s) (by simp) _).2 ⟨q, fun h => disjoint_left.1 (hscn n).punctures.2.2.2 h hq,
      by simpa using hs, ((hscn n).eq_puncture_iff q).2 hq⟩
  -- radii
  have hnearS : ∀ j i, ∃ r > 0, r ≤ R ∧ (Sh j i 0 ∈ E → ∀ ζ ∈ ball (0 : ℂ) r ∩
      {ζ : ℂ | 0 ≤ ζ.im}, u (Sh j i ζ) ∈ H.endChart.source) ∧ ∀ᶠ n in atTop,
      ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
        (Sh j i 0 ∈ E → un n (Shn n j i ζ) ∈ V ∩ H.endChart.source) ∧
        (Sh j i 0 ∉ E → un n (Shn n j i ζ) ≠ H.puncture) := by
    intro j i
    by_cases hji : Sh j i 0 ∈ E
    · have hp : u (Sh j i 0) = H.puncture := (hsc.eq_puncture_iff _).2 hji
      have hmem : V ∩ H.endChart.source ∈ 𝓝 (u (Sh j i 0)) := by
        rw [hp]; exact inter_mem hV (H.endChart.open_source.mem_nhds H.endChart_spec.1)
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hlimS j i 0 h0D).eventually hmem)
      obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 (hpb.and
        (((hsc.continuous.1.comp_continuousOn (hSh j i).continuousOn) 0 h0D).eventually hmem))
      refine ⟨min r₀ R, lt_min hr₀ hR, min_le_right _ _, fun _ ζ hζ => ?_,
        hpa.mono fun n hn ζ hζ => ⟨fun _ => hab hn ?_, fun h => absurd hji h⟩⟩
      · exact (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
          ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩).2.2
      · exact (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
          ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩).1
    · obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hlimS j i 0 h0D).eventually
        (isClosed_singleton.isOpen_compl.mem_nhds fun h : u (Sh j i 0) = H.puncture =>
          hji ((hsc.eq_puncture_iff _).1 h)))
      obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 hpb
      exact ⟨min r₀ R, lt_min hr₀ hR, min_le_right _ _, fun h => absurd h hji,
        hpa.mono fun n hn ζ hζ => ⟨fun h => absurd h hji, fun _ => hab hn
          (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
            ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩)⟩⟩
  choose rad hrad hradR hradu hradn using hnearS
  have hedge : ∀ i, ∃ r > 0, Sh i₀ i 0 ∈ E → ∀ s : ℝ, |s| < r → |s| < S.radius ∧
      chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + s) = Sh i₀ i s := by
    intro i
    by_cases hi : Sh i₀ i 0 ∈ E
    swap
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
    have hq := hlev i hi
    have hd := S.isMergeDisc hq
    have hpos : |(0 : ℝ)| < S.radius := by simpa using hd.radius.1
    have hz0 : chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + 0) = Sh i₀ i 0 :=
      (hd.east _ ⟨le_rfl, by
        rw [edgeCoord_one, add_sub_cancel_left, Complex.norm_real]; exact hpos⟩).2
        (by rw [edgeCoord_one, add_sub_cancel_left, Complex.ofReal_zero])
    obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.eventually_nhds_iff.1
      ((((continuousAt_edgePoint hq hpos).tendsto).eventually
        (hz0.symm ▸ (hSh i₀ i).isolated 0 h0D)).and
        ((continuous_abs.tendsto (0 : ℝ)).eventually
          ((gt_mem_nhds (show |(0 : ℝ)| < S.radius from hpos)).and
            (gt_mem_nhds (show |(0 : ℝ)| < R by simpa using hR)))))
    refine ⟨r₀, hr₀, fun _ s hs => ?_⟩
    obtain ⟨hiso, hsS, hsR⟩ := hr₀s (y := s) (by simpa [Real.dist_eq] using hs)
    exact ⟨hsS, (hiso s (hreal s hsR) ((edgePoint_spec hq hsS).2.2.2.trans (heast _ _).symm)).symm⟩
  choose redge hredge hedgeS using hedge
  obtain ⟨a₀, ha₀, hgap, haR, harad, haedge⟩ : ∃ a₀ > 0,
      (∀ j j', j ≠ j' → 4 * a₀ < |t j - t j'|) ∧ 4 * a₀ < R ∧ (∀ j i, 4 * a₀ < rad j i) ∧
      ∀ i, 4 * a₀ < redge i := by
    have hsmall : ∀ {c : ℝ}, 0 < c → ∀ᶠ a in 𝓝[>] (0 : ℝ), 4 * a < c := fun hc =>
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (gt_mem_nhds hc) |>.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ j j', j ≠ j' → 4 * a < |t j - t j'|) ∧ 4 * a < R ∧
        (∀ j i, 4 * a < rad j i) ∧ ∀ i, 4 * a < redge i := by
      refine (eventually_all.2 fun j => eventually_all.2 fun j' => ?_).and ((hsmall hR).and
        ((eventually_all.2 fun j => eventually_all.2 fun i => hsmall (hrad j i)).and
          (eventually_all.2 fun i => hsmall (hredge i))))
      by_cases hjj : j = j'
      · exact .of_forall fun a h => absurd hjj h
      · exact (hsmall (abs_pos.2 (sub_ne_zero.2 fun h => hjj (ht.injective h)))).mono
          fun a ha _ => ha
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨a, ha, h⟩
  -- the heights of the levels
  set up : Fin L.length → Fin ρs.length := fun j =>
    ⟨if (j : ℕ) ≤ l then j else j + 1, by have := j.2; split_ifs <;> omega⟩ with hup
  set δ : ℕ → Fin L.length → ℝ := fun n j => tn n (up j) - t j
  set d : ℕ → ℝ := fun n => tn n l₁ - t i₀
  have hd0 : ∀ n, 0 < d n := fun n => by
    have := htn n (show l₀ < l₁ from Nat.lt_succ_self l)
    simp only [d]; linarith [htn₀ n]
  have hδl : ∀ n, δ n i₀ = 0 := fun n => by
    simp only [δ, sub_eq_zero]
    rw [show up i₀ = l₀ from Fin.ext (by simp [hup, i₀, l₀])]
    exact htn₀ n
  have hkey : ∀ a, 0 < a → a ≤ a₀ → ∀ᶠ n in atTop, (∀ j, |δ n j| < a) ∧ d n < a ∧
      ∀ q', q' ∈ En n ↔ (∃ j i, j ≠ i₀ ∧ Sh j i 0 ∈ E ∧ Shn n j i (δ n j) = q') ∨
        ∃ i, Sh i₀ i 0 ∈ E ∧ ∃ e : Fin 2, S.exps (Sh i₀ i 0) e ≠ 0 ∧
          Shn n i₀ i ((![0, d n] : Fin 2 → ℝ) e) = q' := by
    intro a ha haa
    have hdir : ∀ i (s : ℝ), Sh i₀ i 0 ∈ E → |s| = a → ∀ᶠ n in atTop,
        endDirection H (un n (Shn n i₀ i s)) =
          Complex.exp ((H.angle (if s < 0 then pt (Sh i₀ i 0) else tp (Sh i₀ i 0)) : ℂ) *
            Complex.I) := by
      intro i s hi hsa
      have hs0 : s ≠ 0 := fun h => ha.ne' (by simpa [h] using hsa.symm)
      obtain ⟨hsS, hedgeq⟩ := hedgeS i hi s (by linarith [haedge i])
      obtain ⟨-, hne, hval⟩ := hS.endDirection_edge (hlev i hi) hsS hs0
      rw [hedgeq] at hne hval
      have hsR : |s| < R := by linarith
      have hsD : (s : ℂ) ∈ ball (0 : ℂ) (rad i₀ i) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
        ofReal_mem_halfDisc (by linarith [harad i₀ i])
      have hpt : Tendsto (fun n => un n (Shn n i₀ i s)) atTop (𝓝 (u (Sh i₀ i s))) :=
        (hlimS i₀ i _ (hreal s hsR)).comp (tendsto_id.prodMk
          (tendsto_const_pure.mono_right (pure_le_nhdsWithin (hreal s hsR))))
      have hsrc := hradu i₀ i hi _ hsD
      have hlimd := ((continuousAt_endDirection hsrc hne).tendsto).comp hpt
      rw [hval] at hlimd
      have hfin := ((finite_range fun p => Complex.exp ((H.angle p : ℂ) * Complex.I)).sdiff
        (t := {Complex.exp ((H.angle (if s < 0 then pt (Sh i₀ i 0) else tp (Sh i₀ i 0)) : ℂ) *
          Complex.I)})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [hlimd.eventually hfin, hradn i₀ i, hShn,
        hpt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)] with n h1 h2 h3 h4
      by_contra hne'
      exact h1 ⟨endDirection_mem_range ((h2 _ hsD).1 hi).2 h4
        (mem_alphaSet_of_isSheet (hscn n) hR1 ((h3 i₀).1 i) hsR), hne'⟩
    have hex : ∀ j i, ∀ᶠ n in atTop, Sh j i 0 ∈ E →
        ∃ s : ℝ, |s| ≤ a / 2 ∧ Shn n j i s ∈ En n := fun j i => by
      by_cases hji : Sh j i 0 ∈ E
      · exact (hA.toIsApproximationOn.eventually_exists_puncture hV hJ hR hR1 (hSh j i) hji
          (hlabLv ⟨_, hji⟩).2 (hShn.mono fun n hn => (hn j).1 i) (hlimS j i) (half_pos ha)).mono
            fun n ⟨s, h1, _, h2⟩ _ => ⟨s, h1, h2⟩
      · exact .of_forall fun n h => absurd h hji
    have hdirs : ∀ i, ∀ᶠ n in atTop, Sh i₀ i 0 ∈ E →
        endDirection H (un n (Shn n i₀ i ((-a : ℝ) : ℂ))) =
          Complex.exp ((H.angle (pt (Sh i₀ i 0)) : ℂ) * Complex.I) ∧
        endDirection H (un n (Shn n i₀ i (a : ℂ))) =
          Complex.exp ((H.angle (tp (Sh i₀ i 0)) : ℂ) * Complex.I) := fun i => by
      by_cases hi : Sh i₀ i 0 ∈ E
      · filter_upwards [hdir i (-a) hi (by rw [abs_neg, abs_of_pos ha]),
          hdir i a hi (abs_of_pos ha)] with n h1 h2 _
        exact ⟨by simpa [ha] using h1, by simpa [ha.not_gt] using h2⟩
      · exact .of_forall fun n h => absurd h hi
    filter_upwards [hShn, eventually_height_near hlim hpts htop hbot ha,
      eventually_all.2 fun j => eventually_all.2 fun i => hradn j i,
      eventually_all.2 fun j => eventually_all.2 fun i => hex j i, eventually_all.2 hdirs]
      with n hsh hnear hrn hexn hdn
    -- the levels of the late curve lie near those of the limit
    have hclose : ∀ i', ∃ j, |tn n i' - t j| < a := fun i' => by
      obtain ⟨c, hcl⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) i'.2)
      obtain ⟨q, -, hq⟩ := (hlab n).surjOn (show (i', c) ∈ {e | e.2 ∈ ρs[(e.1 : ℕ)]} from hcl)
      exact hnear _ (hheight n q q.2 _ (by rw [(hlabv n q).1, hq]))
    choose f hf using hclose
    have huniq : ∀ i' j, |tn n i' - t j| < 3 * a → f i' = j := fun i' j h => by
      by_contra hne
      have h1 := hgap _ _ hne
      have h2 := abs_sub_le (t (f i')) (tn n i') (t j)
      rw [abs_sub_comm (t (f i')) (tn n i')] at h2
      linarith [hf i']
    have hfm : Monotone f := fun i' i'' hii => by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := (abs_lt.1 (hf i')).1
      have h2 := (abs_lt.1 (hf i'')).2
      have h3 := (htn n).monotone hii
      have h4 := hgap _ _ hlt.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 (ht hlt))] at h4
      linarith
    have hat : ∀ j i, ∀ s : ℝ, |s| < R → Shn n j i s ∈ En n → ∀ hq' : Shn n j i s ∈ En n,
        tn n (lab n ⟨_, hq'⟩).1 = t j + s := fun j i s hs _ hq' => by
      have h := ((hlabv n ⟨_, hq'⟩).1).symm.trans
        ((((hsh j).1 i).lifts _ (hreal s hs)).2.trans (heast _ _))
      simpa using congrArg Complex.im h
    have hfs : Function.Surjective f := fun j => by
      obtain ⟨i, hi⟩ := hsheetE j
      obtain ⟨s, hs, hse⟩ := hexn j i hi
      refine ⟨(lab n ⟨_, hse⟩).1, huniq _ _ ?_⟩
      rw [hat j i s (by linarith) hse hse, add_sub_cancel_left]
      linarith
    have hfl : f l₀ = i₀ := huniq _ _ (by rw [htn₀ n, sub_self, abs_zero]; linarith)
    have hfl' : (f l₀ : ℕ) = l := by rw [hfl]
    have hlen' : ∀ i' : Fin ρs.length, (f i' : ℕ) ≤ i' ∧ (i' : ℕ) ≤ f i' + 1 := fun i' => by
      have hpos : 0 < ρs.length := by omega
      have hbot : (f ⟨0, hpos⟩ : ℕ) = 0 := by
        obtain ⟨a', ha'⟩ := hfs ⟨0, by omega⟩
        have : (f ⟨0, hpos⟩ : ℕ) ≤ f a' := hfm (Nat.zero_le _)
        rw [ha'] at this
        exact Nat.le_zero.1 this
      have htop : (f ⟨ρs.length - 1, by omega⟩ : ℕ) = L.length - 1 := by
        obtain ⟨a', ha'⟩ := hfs ⟨L.length - 1, by omega⟩
        have h1 : (f a' : ℕ) ≤ f ⟨ρs.length - 1, by omega⟩ :=
          hfm (Nat.le_sub_one_of_lt a'.2)
        rw [ha'] at h1
        have h2 := (f ⟨ρs.length - 1, by omega⟩).2
        simp only at h1
        omega
      have h1 := val_le_of_monotone hfm hfs
        (show (⟨0, hpos⟩ : Fin ρs.length) ≤ i' from Nat.zero_le _)
      have h2 := val_le_of_monotone hfm hfs
        (show i' ≤ ⟨ρs.length - 1, by omega⟩ from Nat.le_sub_one_of_lt i'.2)
      simp only at h1 h2
      have := i'.2
      omega
    -- the sheets of the level
    have hlv : ∀ i, Sh i₀ i 0 ∈ E →
        (Shn n i₀ i ((0 : ℝ) : ℂ) ∈ En n ↔ pt (Sh i₀ i 0) ≠ md (Sh i₀ i 0)) ∧
        (md (Sh i₀ i 0) ≠ tp (Sh i₀ i 0) → d n < a) ∧
        (d n < a → (Shn n i₀ i (d n : ℂ) ∈ En n ↔ md (Sh i₀ i 0) ≠ tp (Sh i₀ i 0))) := by
      intro i hi
      set q := Sh i₀ i 0
      have hq : q ∈ S.level := hlev i hi
      have h2a : 2 * a < R := by linarith
      have hsheet := ((hsh i₀).1 i).mono h2a.le
      have hsub : ball (0 : ℂ) (2 * a) ⊆ ball 0 (rad i₀ i) :=
        ball_subset_ball (by linarith [harad i₀ i])
      let cn : ℝ → Fin (4 * k) × Fin (4 * k) := fun s =>
        if h : Shn n i₀ i s ∈ En n then (lab n ⟨_, h⟩).2 else (pt q, tp q)
      obtain ⟨Q, θ, g, hQ, hlog⟩ := hsheet.exists_log (hscn n).toIsCurveData (by linarith)
        (fun s hs b hb e => (hJ.2 s hs).2 b hb e)
        (fun ζ hζ => (hrn i₀ i ζ ⟨hsub hζ.1, hζ.2⟩).1 hi) (c := cn)
        fun s _ hse => by simp only [cn, dif_pos hse]; exact (hlabv n ⟨_, hse⟩).2
      have hQ' : ∀ s ∈ Q, |s| < a ∧
          ((s = 0 ∧ cn s ∈ ρs[l]) ∨ (s = d n ∧ cn s ∈ ρs[l + 1])) := by
        intro s hs
        obtain ⟨hs2, hse⟩ := (hQ s).1 hs
        have hts := hat i₀ i s (hs2.trans h2a) hse hse
        have hmem := (hlab n).mapsTo (mem_univ ⟨_, hse⟩)
        simp only [cn, dif_pos hse]
        generalize lab n ⟨_, hse⟩ = e at hts hmem ⊢
        have hfe : f e.1 = i₀ := huniq _ _ (by rw [hts, add_sub_cancel_left]; linarith)
        refine ⟨by have := hf e.1; rwa [hfe, hts, add_sub_cancel_left] at this, ?_⟩
        obtain ⟨h1, h2⟩ := hlen' e.1
        rw [hfe] at h1 h2
        simp only [i₀] at h1 h2
        by_cases he : (e.1 : ℕ) = l
        · refine .inl ⟨?_, by simpa [he] using hmem⟩
          rw [show e.1 = l₀ from Fin.ext he, htn₀ n] at hts
          linarith
        · have he' : (e.1 : ℕ) = l + 1 := by omega
          refine .inr ⟨?_, by simpa [he'] using hmem⟩
          rw [show e.1 = l₁ from Fin.ext he'] at hts
          simp only [d]; linarith
      have hQ0 : Shn n i₀ i ((0 : ℝ) : ℂ) ∈ En n ↔ (0 : ℝ) ∈ Q := by
        rw [hQ, abs_zero]; simp [ha]
      obtain ⟨q₀, hq₀, q₁, hq₁, hord', hfirst, hlast⟩ := hlog.exists_extreme_chords (b := a)
        (by rw [abs_of_pos ha]; linarith) (fun s hs => (hQ' s hs).1)
        (hS.endDirection_edge hq (show |S.radius / 2| < S.radius by
          rw [abs_of_pos (half_pos (S.isMergeDisc hq).radius.1)]
          exact half_lt_self (S.isMergeDisc hq).radius.1)
          (half_pos (S.isMergeDisc hq).radius.1).ne').1
        (hdn i hi).1 (hdn i hi).2
      have hlo : ∀ s ∈ Q, s = 0 → (cn s).1 = pt q → pt q ≠ md q ∧ (cn s).2 = md q :=
        fun s hs h0 h1 => by
          obtain ⟨hsa, ⟨-, he⟩ | ⟨e, -⟩⟩ := hQ' s hs
          · obtain ⟨q', hq', hne, heq⟩ := (hS.lower _).1 he
            obtain rfl : q' = q := hS.apart.1 hq' hq
              (congrArg Z.matching ((congrArg Prod.fst heq).trans h1))
            exact ⟨hne, (congrArg Prod.snd heq).symm⟩
          · linarith [hd0 n]
      have hhi : ∀ s ∈ Q, s = d n → (cn s).2 = tp q → md q ≠ tp q ∧ (cn s).1 = md q :=
        fun s hs h0 h1 => by
          obtain ⟨hsa, ⟨e, -⟩ | ⟨-, he⟩⟩ := hQ' s hs
          · linarith [hd0 n]
          · obtain ⟨q', hq', hne, heq⟩ := (hS.upper _).1 he
            obtain rfl : q' = q := hS.apart.2.2 hq' hq
              (congrArg Z.matching ((congrArg Prod.snd heq).trans h1))
            exact ⟨hne, (congrArg Prod.fst heq).symm⟩
      have hkind : ∀ s ∈ Q, s = 0 ∨ s = d n := fun s hs =>
        (hQ' s hs).2.imp And.left And.left
      have hlower : (0 : ℝ) ∈ Q ↔ pt q ≠ md q := by
        refine ⟨fun h0 => ?_, fun hne => by_contra fun h0 => ?_⟩
        · obtain rfl : q₀ = 0 := (hkind q₀ hq₀).resolve_right fun e => by
            linarith [(hord' 0 h0).1, hd0 n]
          exact (hlo 0 h0 rfl hfirst).1
        · have hall : ∀ s ∈ Q, s = d n := fun s hs =>
            (hkind s hs).resolve_left fun e => h0 (e ▸ hs)
          have he := (hhi q₁ hq₁ (hall q₁ hq₁) hlast).2
          rw [hall q₁ hq₁, ← hall q₀ hq₀, hfirst] at he
          exact hne he
      have hupper : d n ∈ Q ↔ md q ≠ tp q := by
        refine ⟨fun h1 => ?_, fun hne => by_contra fun h1 => ?_⟩
        · obtain rfl : q₁ = d n := (hkind q₁ hq₁).resolve_left fun e => by
            linarith [(hord' _ h1).2, hd0 n]
          exact (hhi _ h1 rfl hlast).1
        · have hall : ∀ s ∈ Q, s = 0 := fun s hs =>
            (hkind s hs).resolve_right fun e => h1 (e ▸ hs)
          have he := (hlo q₀ hq₀ (hall q₀ hq₀) hfirst).2
          rw [hall q₀ hq₀, ← hall q₁ hq₁, hlast] at he
          exact hne he.symm
      refine ⟨hQ0.trans hlower, fun hne => ?_, fun hda => ?_⟩
      · have h := (hQ' _ (hupper.2 hne)).1
        rwa [abs_of_pos (hd0 n)] at h
      · rw [← hupper, hQ, abs_of_pos (hd0 n)]
        exact (and_iff_right (by linarith)).symm
    -- the upper level joins
    have hda : d n < a := by
      obtain ⟨e, he⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) hl)
      obtain ⟨q, hq, hne, -⟩ := (hS.upper e).1 he
      obtain ⟨i, rfl, hi⟩ := hlev' q hq
      exact (hlv i hi).2.1 hne
    have hfl₁ : (f l₁ : ℕ) = l := by
      rw [huniq l₁ i₀ (by
        show |d n| < 3 * a
        rw [abs_of_pos (hd0 n)]; linarith)]
    have hfold : ∀ i' : Fin ρs.length, (f i' : ℕ) = if (i' : ℕ) ≤ l then (i' : ℕ) else i' - 1 :=
      fun i' => by
      obtain ⟨h1, h2⟩ := hlen' i'
      split_ifs with hi'
      · have := val_le_of_monotone hfm hfs (show i' ≤ l₀ from hi')
        simp only [hfl', l₀] at this
        omega
      · have := val_le_of_monotone hfm hfs (show l₁ ≤ i' from Nat.succ_le_of_lt (not_le.1 hi'))
        simp only [hfl₁, l₁] at this
        omega
    have hfup : ∀ j, f (up j) = j := fun j => Fin.ext (by
      rw [hfold]; simp only [hup]; split_ifs <;> omega)
    have hupf : ∀ i', f i' ≠ i₀ → i' = up (f i') := fun i' hne => by
      have hne' : (f i' : ℕ) ≠ l := fun h => hne (Fin.ext h)
      refine Fin.ext ?_
      simp only [hup]
      have h := hfold i'
      split_ifs at h ⊢ <;> omega
    have hδa : ∀ j, |δ n j| < a := fun j => by
      have := hf (up j)
      rwa [hfup j] at this
    refine ⟨hδa, hda, fun q' => ⟨fun hq' => ?_, ?_⟩⟩
    · -- a late puncture
      set i' := (lab n ⟨q', hq'⟩).1
      have hs : |tn n i' - t (f i')| < R := by linarith [hf i']
      have hp : vn n q' = eastPoint (t (f i')) ((tn n i' - t (f i') : ℝ) : ℂ) := by
        rw [heast, add_sub_cancel, (hlabv n ⟨q', hq'⟩).1]
      obtain ⟨i, hi⟩ : ∃ i, Shn n (f i') i ((tn n i' - t (f i') : ℝ) : ℂ) = q' := by
        obtain ⟨hfib, hline, -⟩ := (hscn n).fibre_bounds
        set c := eastPoint (t (f i')) ((tn n i' - t (f i') : ℝ) : ℂ)
        have hc1 : c.re = 1 := by simp [c]
        have heq : range (fun i => Shn n (f i') i ((tn n i' - t (f i') : ℝ) : ℂ)) =
            {p | p ∉ Pmn n ∪ Ppn n ∧ vn n p = c} := by
          refine eq_of_subset_of_ncard_le (range_subset_iff.2 fun i =>
            ((hsh (f i')).1 i).lifts _ (hreal _ hs)) (le_of_eq ?_) (hfib c (by simp [hc1])).1
          rw [hline c (.inr hc1), ← image_univ,
            ncard_image_of_injective _ ((hsh (f i')).2 _ (hreal _ hs)), ncard_univ, Nat.card_fin]
        exact heq.ge ⟨fun h => disjoint_left.1 (hscn n).punctures.2.2.2 h hq', hp⟩
      have hsmall : ((tn n i' - t (f i') : ℝ) : ℂ) ∈
          ball (0 : ℂ) (rad (f i') i) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
        ofReal_mem_halfDisc (by linarith [hf i', harad (f i') i])
      have hiE : Sh (f i') i 0 ∈ E := by_contra fun h => (hrn _ i _ hsmall).2 h
        (((hscn n).eq_puncture_iff _).2 (hi ▸ hq'))
      by_cases hj : f i' = i₀
      · rw [hj] at hi hiE hs
        refine .inr ⟨i, hiE, ?_⟩
        obtain ⟨hl0, -, hl1⟩ := hlv i hiE
        obtain ⟨hx0, hx1⟩ := hS.exps_ne_zero_iff (hlev i hiE)
        have hval : (f i' : ℕ) = l := by rw [hj]
        have h := hfold i'
        by_cases he : (i' : ℕ) = l
        · refine ⟨0, hx0.2 (hl0.1 ?_), ?_⟩
          all_goals rw [show i' = l₀ from Fin.ext he, htn₀ n, sub_self] at hi
          · rw [hi]; exact hq'
          · simpa using hi
        · have he' : i' = l₁ := Fin.ext (by simp only [l₁]; split_ifs at h <;> omega)
          rw [he'] at hi
          refine ⟨1, hx1.2 ((hl1 hda).1 ?_), by simpa [d] using hi⟩
          rw [show d n = tn n l₁ - t i₀ from rfl, hi]
          exact hq'
      · refine .inl ⟨f i', i, hj, hiE, ?_⟩
        simpa only [δ, ← hupf i' hj] using hi
    · rintro (⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, e, he, rfl⟩)
      · obtain ⟨s, hs, hse⟩ := hexn j i hi
        have hts := hat j i s (by linarith) hse hse
        generalize lab n ⟨_, hse⟩ = e at hts
        have hfe : f e.1 = j := huniq _ _ (by rw [hts, add_sub_cancel_left]; linarith)
        have hup' := hupf e.1 (by rwa [hfe])
        rw [hfe] at hup'
        rw [show δ n j = s by simp only [δ, ← hup', hts]; ring]
        exact hse
      · obtain ⟨hl0, -, hl1⟩ := hlv i hi
        obtain ⟨hx0, hx1⟩ := hS.exps_ne_zero_iff (hlev i hi)
        obtain rfl | rfl : e = 0 ∨ e = 1 := (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) e
        · simpa using hl0.2 (hx0.1 he)
        · simpa using (hl1 hda).2 (hx1.1 he)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε =>
    (hkey (min ε a₀) (lt_min hε ha₀) (min_le_right _ _)).mono fun n hn => by
      simpa [Real.dist_eq] using (hn.1 j).trans_le (min_le_left _ _)
  have hdlim : Tendsto d atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε =>
    (hkey (min ε a₀) (lt_min hε ha₀) (min_le_right _ _)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hd0 n)]
      exact hn.2.1.trans_le (min_le_left _ _)
  -- the lifts on the pieces
  obtain ⟨K', Ψ', hK'c, hK's, hK'p, hΨ', hval⟩ := hA.toIsApproximationOn.exists_pieces_of_selected
    hcentre hsep hR hR1' hRbump hSh hShi (sel := univ)
    (hShn.mono fun n hn j => ⟨fun i _ => (hn j).1 i, fun ζ hζ => ((hn j).2 ζ hζ).injOn⟩)
    (fun j i _ => hlimS j i) hδ hbb
  obtain ⟨K, Ψ, hK, hK'K, hKc, hΨ, heq⟩ :=
    hA.exists_lifts_of_pieces hr hbb hδ hΨb hlimb hK'c (fun p hp => (hK'p p hp).2.1) hΨ'
  have hmemK : ∀ j i, ∀ s : ℝ, |s| ≤ R / 2 → Sh j i s ∈ K' ∧
      ∀ n, Ψ n (Sh j i s) = Shn n j i ((s + δ n j : ℝ) : ℂ) := fun j i s hs => by
    have hmem : (s : ℂ) ∈ closedBall (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have hin : Sh j i s ∈ K' := (hK's j i (mem_univ _)).2 ⟨_, hmem, rfl⟩
    refine ⟨hin, fun n => ?_⟩
    rw [heq n hin, hval n j i (mem_univ _) _ hmem, Complex.ofReal_add]
  have hKE : ∀ q ∈ E, K ∈ 𝓝 q := fun q hq => by
    obtain ⟨j, i, rfl⟩ := hEsheet q hq
    exact mem_of_superset (hK's j i (mem_univ _)).1 hK'K
  have hpoint : ∀ n, d n < a₀ → ∀ i, Sh i₀ i 0 ∈ E → ∀ e : Fin 2,
      chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + (![0, d n] : Fin 2 → ℝ) e) ∈ K ∧
        Ψ n (chartPoint (M.cover.chart (S.chart (Sh i₀ i 0)))
          (1, t i₀ + (![0, d n] : Fin 2 → ℝ) e)) = Shn n i₀ i ((![0, d n] : Fin 2 → ℝ) e) := by
    intro n hn i hi e
    have hsmall : |(![0, d n] : Fin 2 → ℝ) e| < a₀ := by
      obtain rfl | rfl : e = 0 ∨ e = 1 := (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) e
      · simpa using ha₀
      · simpa [abs_of_pos (hd0 n)] using hn
    obtain ⟨h1, h2⟩ := hmemK i₀ i _ (show |(![0, d n] : Fin 2 → ℝ) e| ≤ R / 2 by linarith)
    simp only [(hedgeS i hi _ (show |(![0, d n] : Fin 2 → ℝ) e| < redge i by
      linarith [haedge i])).2]
    exact ⟨hK'K h1, by rw [h2, hδl, add_zero]⟩
  have hΨE : ∀ᶠ n in atTop, S.splitEast ![0, d n] ⊆ K ∧ Ψ n '' S.splitEast ![0, d n] = En n := by
    filter_upwards [hkey a₀ ha₀ le_rfl] with n ⟨_, hda, hEn⟩
    have hold : ∀ j i, Ψ n (Sh j i 0) = Shn n j i (δ n j) := fun j i => by
      simpa using (hmemK j i 0 (by rw [abs_zero]; linarith)).2 n
    refine ⟨?_, ?_⟩
    · rintro z (⟨hz, -⟩ | ⟨q, hq, e, -, rfl⟩)
      · exact mem_of_mem_nhds (hKE z hz)
      · obtain ⟨i, rfl, hi⟩ := hlev' q hq
        exact (hpoint n hda i hi e).1
    ext q'
    constructor
    · rintro ⟨z, ⟨hz, hzl⟩ | ⟨q, hq, e, he, rfl⟩, rfl⟩
      · obtain ⟨j, i, rfl⟩ := hEsheet z hz
        exact (hEn _).2 (.inl ⟨j, i, fun h => hzl (by rw [h]; exact hlev i (h ▸ hz)), hz,
          (hold j i).symm⟩)
      · obtain ⟨i, rfl, hi⟩ := hlev' q hq
        exact (hEn _).2 (.inr ⟨i, hi, e, he, (hpoint n hda i hi e).2.symm⟩)
    · intro hq'
      rcases (hEn q').1 hq' with ⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, e, he, rfl⟩
      · exact ⟨_, .inl ⟨hi, fun h => hj (hjeq ((hv0 j i).symm.trans h.2))⟩, hold j i⟩
      · exact ⟨_, .inr ⟨_, hlev i hi, e, he, rfl⟩, (hpoint n hda i hi e).2⟩
  obtain ⟨Φ, hΦ, hlimΦ⟩ := hA.toIsApproximationOn.exists_homeomorphs (hbb.prodMk_nhds hδ) hK
    (S := E ∪ range fun i => (M.data.disc i).symm 0)
    (fun q hq => hq.elim (hKE q) fun ⟨i, hi⟩ => hi ▸ hKc i) (fun i => .inr (mem_range_self i))
    (fun q hq p hf hu => (eq_of_completion_eq hc hu.symm hf.symm fun h => hq (.inl h)).symm) hΨ
    (F := fun n => S.splitEast ![0, d n]) hΨE
  exact ⟨_, d, Φ, hbb.prodMk_nhds hδ, hdlim,
    hΦ.mono fun n hn => ⟨hδl n, hd0 n, hn⟩, hlimΦ⟩

end LevelSplit.IsSplitAlong

end East

end BorderedFloer.Strips
