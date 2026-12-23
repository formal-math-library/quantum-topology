/-
The heights at east infinity of the maps through a collision.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGap
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsCarried

/-!
# The heights through a collision

With offsets `(0, d)` and the height component of the level zero the maps through a collision have
punctures at the heights `t₀` and `t₀ + d` and no others near `t₀`, and all their heights are near
those of the merged curve.  So a translation between two of these height sets is none, and the two
offsets are equal: the offset is a function of the orbit.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.IsSplitAlong.exists_exps_ne_zero`: both levels occur.
* `BorderedFloer.Strips.East.LevelSplit.exists_eventually_heights`: the heights.
* `BorderedFloer.Strips.East.eq_zero_of_shift`: no translation.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Strips.East

/-- **No translation.**  Two sets near a finite set of numbers and with only `t₀, t₀ + d` and only
`t₀, t₀ + d'` near `t₀` are no translates of each other unless by zero and with `d = d'`. -/
theorem eq_zero_of_shift {A H₁ H₂ : Set ℝ} (hA : A.Finite) (hA₀ : A.Nonempty) {ε t₀ d d' τ : ℝ}
    (hd : 0 < d) (hd' : 0 < d') (hdε : d < ε / 4)
    (h₁ : t₀ ∈ H₁ ∧ t₀ + d ∈ H₁ ∧ (∀ t ∈ H₁, |t - t₀| < ε → t = t₀ ∨ t = t₀ + d) ∧
      (∀ t ∈ H₁, ∃ a ∈ A, |t - a| < ε / 8) ∧ ∀ a ∈ A, ∃ t ∈ H₁, |t - a| < ε / 8)
    (h₂ : t₀ ∈ H₂ ∧ t₀ + d' ∈ H₂ ∧ (∀ t ∈ H₂, |t - t₀| < ε → t = t₀ ∨ t = t₀ + d') ∧
      (∀ t ∈ H₂, ∃ a ∈ A, |t - a| < ε / 8) ∧ ∀ a ∈ A, ∃ t ∈ H₂, |t - a| < ε / 8)
    (hτ : ∀ t, t ∈ H₁ ↔ t + τ ∈ H₂) : τ = 0 ∧ d = d' := by
  obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A id hA hA₀
  obtain ⟨h1a, h1b, h1u, h1n, h1c⟩ := h₁
  obtain ⟨h2a, h2b, h2u, h2n, h2c⟩ := h₂
  have hlow : -(ε / 4) ≤ τ := by
    obtain ⟨t, ht, hta⟩ := h1c a₀ ha₀
    obtain ⟨a, ha, hat⟩ := h2n _ ((hτ t).1 ht)
    have := hmin a ha
    simp only [id] at this
    linarith [(abs_lt.1 hta).2, (abs_lt.1 hat).1]
  have hhigh : τ ≤ ε / 4 := by
    obtain ⟨t, ht, hta⟩ := h2c a₀ ha₀
    obtain ⟨a, ha, hat⟩ := h1n (t - τ) ((hτ _).2 (by simpa using ht))
    have := hmin a ha
    simp only [id] at this
    linarith [(abs_lt.1 hta).2, (abs_lt.1 hat).1]
  rcases h2u _ ((hτ t₀).1 h1a) (abs_lt.2 ⟨by linarith, by linarith⟩) with h | h <;>
    rcases h2u _ ((hτ (t₀ + d)).1 h1b) (abs_lt.2 ⟨by linarith, by linarith⟩) with h' | h' <;>
    exact ⟨by linarith, by linarith⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace LevelSplit

/-- Both levels have a puncture. -/
theorem IsSplitAlong.exists_exps_ne_zero {S : LevelSplit M t₀}
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {p m r : X → Fin (4 * k)}
    (hS : S.IsSplitAlong ρ σ p m r) (hρ : ρ.Nonempty) (hσ : σ.Nonempty) (j : Fin 2) :
    ∃ q ∈ S.level, S.exps q j ≠ 0 := by
  have key : ∀ (e : ℝ) (a a' : Fin (4 * k)), π * e = H.angle a - H.angle a' → a ≠ a' → e ≠ 0 :=
    fun e a a' h hne he => hne (H.angle_spec.1.injective (by simp [he] at h; linarith))
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
  · obtain ⟨q, hq, hne, -⟩ := (hS.lower _).1 hρ.choose_spec
    exact ⟨q, hq, key _ _ _ (hS.angles q hq).2.2 hne⟩
  · obtain ⟨q, hq, hne, -⟩ := (hS.upper _).1 hσ.choose_spec
    exact ⟨q, hq, key _ _ _ (hS.angles q hq).2.1 hne⟩

variable (S : LevelSplit M t₀)

/-- **The heights.**  For small offsets and parameters without height component at the level the
punctures of the maps lie at `t₀`, at `t₀ + d` and near the other heights of the merged curve. -/
theorem exists_eventually_heights [BorderedRiemannSurface X] [CompactSpace X] (hfin : E.Finite)
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (hre : ∀ q ∈ E, (v q).re = 1) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    (hnz : ∀ j, ∃ q ∈ S.level, S.exps q j ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ᶠ a : ℝ × M.data.Parameter in 𝓝 (0, 0), a.2.2 c₀ = 0 →
      ∀ Ht : Set ℝ, (∀ t : ℝ, t ∈ Ht ↔
          ∃ z ∈ S.splitEast ![0, a.1], M.data.deform a.2 z = 1 + t * Complex.I) →
        |a.1| < ε / 4 ∧ t₀ ∈ Ht ∧ t₀ + a.1 ∈ Ht ∧
          (∀ t ∈ Ht, |t - t₀| < ε → t = t₀ ∨ t = t₀ + a.1) ∧
          (∀ t ∈ Ht, ∃ r ∈ (fun q => (v q).im) '' E, |t - r| < ε / 8) ∧
          ∀ r ∈ (fun q => (v q).im) '' E, ∃ t ∈ Ht, |t - r| < ε / 8 := by
  have hev : ∀ q ∈ E, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      q ∈ S.level ∨ 2 * ε ≤ |(v q).im - t₀| := fun q hq => by
    by_cases hl : q ∈ S.level
    · exact .of_forall fun ε => .inl hl
    · have hne : (v q).im ≠ t₀ := fun he => hl ⟨hq, Complex.ext (by simp [hre q hq]) (by simp [he])⟩
      refine ((ge_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))).filter_mono
        nhdsWithin_le_nhds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ |(v q).im - t₀| / 2).mono
        fun ε hε => .inr (by linarith)
  obtain ⟨ε, hε, hall⟩ := (eventually_mem_nhdsWithin.and
    ((Filter.eventually_all_finite hfin).2 hev)).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, ?_⟩
  obtain ⟨hρ0, -, hρR⟩ := S.innerRadius_spec
  have hd : ∀ᶠ a : ℝ × M.data.Parameter in 𝓝 (0, 0),
      |a.1| < min (ε / 8) (min (M.data.bump c₀).rIn S.innerRadius) :=
    (continuous_fst.abs.tendsto' ((0 : ℝ), (0 : M.data.Parameter)) 0 (by simp)).eventually
      (gt_mem_nhds (lt_min (by linarith) (lt_min (M.data.bump c₀).rIn_pos hρ0)))
  have hb := (continuous_snd.tendsto ((0 : ℝ), (0 : M.data.Parameter))).eventually
    (M.data.eventually_dist_deform_le (show (0 : ℝ) < ε / 16 by linarith))
  filter_upwards [hd, hb] with ⟨d, b⟩ hd hb hbc Ht hHt
  simp only [lt_min_iff] at hd
  have hnear : ∀ q ∈ E, M.data.deform b q = 1 + ((M.data.deform b q).im : ℂ) * Complex.I ∧
      |(M.data.deform b q).im - (v q).im| < ε / 8 := fun q hq => by
    refine ⟨Complex.ext ?_ (by simp), ?_⟩
    · rw [M.data.deform_of_mem_boundary b (hEb hq), re_heightShift, hre q hq]
      simp
    · have := hb q
      rw [← Complex.sub_im]
      exact ((Complex.abs_im_le_norm _).trans
        ((dist_eq_norm _ _).symm.trans_le (hb q))).trans_lt (by linarith)
  have hsR : ∀ j, |(![0, d] : Fin 2 → ℝ) j| < S.radius := fun j => by
    fin_cases j <;> simp <;> linarith [abs_nonneg d]
  have hedge : ∀ q ∈ S.level, ∀ j,
      M.data.deform b (chartPoint (M.cover.chart (S.chart q)) (1, t₀ + (![0, d] : Fin 2 → ℝ) j)) =
        1 + ((t₀ + (![0, d] : Fin 2 → ℝ) j : ℝ) : ℂ) * Complex.I := fun q hq j => by
    obtain ⟨-, -, h1, h2⟩ := edgePoint_spec (S := S) hq (hsR j)
    have hdist : dist (1 + ((t₀ + (![0, d] : Fin 2 → ℝ) j : ℝ) : ℂ) * Complex.I)
        (M.data.centre c₀) ≤ (M.data.bump c₀).rIn := by
      rw [dist_eq_norm]
      conv_lhs => rw [hc₀]
      fin_cases j
      · simp [(M.data.bump c₀).rIn_pos.le]
      · simp [add_mul, Complex.norm_real, hd.2.1.le]
    rw [M.data.deform_of_mem_boundary b h1, h2, heightShift_of_dist_le _ b.2 (l := c₀) hdist
      fun l' hl' => le_of_lt <| not_le.1 fun h => disjoint_left.1 (hsep hl') (mem_closedBall.2 h)
        (mem_closedBall.2 (hdist.trans (M.data.bump c₀).rIn_lt_rOut.le)), hbc]
    simp
  have hin : ∀ j, t₀ + (![0, d] : Fin 2 → ℝ) j ∈ Ht := fun j => by
    obtain ⟨q, hq, hj⟩ := hnz j
    exact (hHt _).2 ⟨_, .inr ⟨q, hq, j, hj, rfl⟩, hedge q hq j⟩
  have hcases : ∀ t ∈ Ht, (∃ q ∈ E, q ∉ S.level ∧ t = (M.data.deform b q).im) ∨
      ∃ q ∈ S.level, ∃ j, t = t₀ + (![0, d] : Fin 2 → ℝ) j := fun t ht => by
    obtain ⟨z, hz, he⟩ := (hHt t).1 ht
    rcases hz with ⟨hzE, hzl⟩ | ⟨q, hq, j, -, rfl⟩
    · exact .inl ⟨z, hzE, hzl, by rw [he]; simp⟩
    · exact .inr ⟨q, hq, j, by simpa using congrArg Complex.im (he.symm.trans (hedge q hq j))⟩
  refine ⟨by linarith, by simpa using hin 0, by simpa using hin 1, fun t ht htε => ?_,
    fun t ht => ?_, ?_⟩
  · rcases hcases t ht with ⟨q, hq, hql, rfl⟩ | ⟨q, -, j, rfl⟩
    · have h1 := (hall q hq).resolve_left hql
      have h2 := (hnear q hq).2
      have h3 := abs_sub_le (v q).im (M.data.deform b q).im t₀
      rw [abs_sub_comm] at h2
      linarith
    · fin_cases j <;> simp
  · rcases hcases t ht with ⟨q, hq, -, rfl⟩ | ⟨q, hq, j, rfl⟩
    · exact ⟨_, ⟨q, hq, rfl⟩, (hnear q hq).2⟩
    · refine ⟨_, ⟨q, hq.1, rfl⟩, ?_⟩
      fin_cases j <;> simp [hq.2] <;> linarith
  · rintro _ ⟨q, hq, rfl⟩
    by_cases hql : q ∈ S.level
    · refine ⟨t₀, by simpa using hin 0, ?_⟩
      simp [hql.2, hε]
    · exact ⟨_, (hHt _).2 ⟨q, .inl ⟨hq, hql⟩, (hnear q hq).1⟩, (hnear q hq).2⟩

end LevelSplit

end BorderedFloer.Strips.East
