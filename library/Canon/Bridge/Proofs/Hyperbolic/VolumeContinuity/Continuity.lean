import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.CuspBand
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.FiniteVolumeCusps
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.LimitGroup

/-!
# Continuity of the volume at a limit group of finite covolume

If the groups of a sequence of complete structures have the group of a structure of finite volume
as their limit along an ultrafilter, their volumes tend to its volume. A compact part of a
fundamental set keeps disjoint translates, which bounds the volumes below. In each cusp the bands
of two near translations have volume as small as wished up to the groups; together with a compact
set they eventually reach every orbit, and an open neighbourhood of a fundamental set reaches
every orbit of that compact set. This bounds the volumes above, with or without an orientation.

## Main results

* `Hyperbolic.IsLimitGroup.tendsto_volume`: the volumes tend to the volume of the limit.
-/

noncomputable section

open MeasureTheory Set Topology Filter Metric
open scoped MatrixGroups ENNReal NNReal

namespace Hyperbolic

open UpperHalfSpace (toOther)
open Canon.UpperHalfSpace3 (hyperbolicMeasure frameTranslation)

/-- Integer powers of converging isometries converge to the powers. -/
theorem tendsto_zpow_apply {α : Type*} {l : Filter α}
    {δ : α → UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, Tendsto (fun n => δ n p) l (𝓝 (g p))) (i : ℤ) (p : UpperHalfSpace) :
    Tendsto (fun n => (δ n ^ i) p) l (𝓝 ((g ^ i) p)) := by
  induction i using Int.induction_on generalizing p with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    simp only [zpow_add_one]
    exact tendsto_mul_apply (h := g) ih h p
  | pred k ih =>
    simp only [zpow_sub_one]
    exact tendsto_mul_apply (h := ⇑g⁻¹) ih (tendsto_inv_apply h) p

/-- The corresponding isometries converge jointly when the isometries converge. -/
theorem tendsto_isometryGroupEquiv_apply {α : Type*} {l : Filter α}
    {δ : α → UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, Tendsto (fun n => δ n p) l (𝓝 (g p))) (q : Canon.UpperHalfSpace3) :
    Tendsto (fun x : α × Canon.UpperHalfSpace3 => isometryGroupEquiv (δ x.1) x.2) (l ×ˢ 𝓝 q)
      (𝓝 (isometryGroupEquiv g q)) :=
  (toOther.continuous.tendsto _).comp ((tendsto_apply_of_tendsto h (toOther.symm q)).comp
    (tendsto_fst.prodMk ((toOther.symm.continuous.tendsto q).comp tendsto_snd)))

/-- The square of an isometry is a Poincaré extension. -/
theorem isometryGroupEquiv_sq_mem_range (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    isometryGroupEquiv (e ^ 2) ∈ Canon.UpperHalfSpace3.toIsometryEquiv.range := by
  rw [map_pow, pow_two]
  by_cases he : isometryGroupEquiv e ∈ Canon.UpperHalfSpace3.toIsometryEquiv.range
  · exact mul_mem he he
  · exact Canon.UpperHalfSpace3.mul_mem_range_of_notMem he he

/-- An isometry that translates in a coordinate corresponds to the translation in the frame. -/
theorem isometryGroupEquiv_eq_frameTranslation {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SL(2, ℂ)} {a : ℂ} (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift a p) :
    isometryGroupEquiv γ = frameTranslation g a :=
  IsometryEquiv.ext fun q => by
    obtain ⟨p, rfl⟩ := (MulAction.surjective g).comp toOther.surjective q
    rw [Function.comp_apply, ← UpperHalfSpace.toOther_smul, isometryGroupEquiv_apply, h,
      frameTranslation, Canon.UpperHalfSpace3.toIsometryEquiv_apply, UpperHalfSpace.toOther_smul,
      UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift, mul_smul, mul_smul, inv_smul_smul]

namespace CompleteStructure

variable {Y : Type*} [TopologicalSpace Y]

/-- The part of a horoball of a cusp up to a height is compact up to the translations, so the
translates of a compact set and of the deeper horoballs reach every point. -/
theorem exists_isCompact_cover (T : CompleteStructure Y) {k : ℕ} {g : Fin k → SL(2, ℂ)}
    {a b : Fin k → ℂ} {m l : Fin k → T.Γ} (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i).1 (g i • p) = g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i).1 (g i • p) = g i • UpperHalfSpace.shift (b i) p)
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ T.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)) (H : Fin k → ℝ) :
    ∃ K' : Set Canon.UpperHalfSpace3, IsCompact K' ∧
      ∀ q, ∃ γ ∈ otherGroup T.Γ, γ q ∈ K' ∨ ∃ i, H i < ((g i)⁻¹ • γ q).height := by
  have hP : ∀ i, IsCompact ((fun p => g i • p) '' range fun s : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ×
      Icc (1 : ℝ) (max 1 (H i)) => (⟨s.1.1 • a i + s.2.1.1 • b i, s.2.2.1,
        one_pos.trans_le s.2.2.2.1⟩ : Canon.UpperHalfSpace3)) := fun i =>
    (isCompact_range (Canon.UpperHalfSpace3.continuous_mk (by fun_prop) (by fun_prop) _)).image
      (continuous_const_smul _)
  refine ⟨toOther '' K ∪ ⋃ i, (fun p => g i • p) '' range fun s : Icc (0 : ℝ) 1 ×
      Icc (0 : ℝ) 1 × Icc (1 : ℝ) (max 1 (H i)) => (⟨s.1.1 • a i + s.2.1.1 • b i, s.2.2.1,
        one_pos.trans_le s.2.2.2.1⟩ : Canon.UpperHalfSpace3),
    (hK.image toOther.continuous).union (isCompact_iUnion hP), fun q => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov (toOther.symm q)
  have hγ' : isometryGroupEquiv γ ∈ otherGroup T.Γ := ⟨γ, hγ, rfl⟩
  rcases hp with hp | hp
  · exact ⟨_, hγ', .inl (.inl ⟨_, hp, rfl⟩)⟩
  obtain ⟨i, ⟨x, hx, hxq⟩⟩ := mem_iUnion.1 hp
  by_cases hH : H i < x.t
  · refine ⟨_, hγ', .inr ⟨i, ?_⟩⟩
    show H i < ((g i)⁻¹ • toOther (γ (toOther.symm q))).height
    rw [← hxq, UpperHalfSpace.toOther_smul, inv_smul_smul]
    exact hH
  set L := basisOfLinearIndependentOfCardEqFinrank (hab i)
    (by simp [Complex.finrank_real_complex]) with hL
  set u : ℤ := -⌊L.repr x.z 0⌋
  set v : ℤ := -⌊L.repr x.z 1⌋
  have hT : isometryGroupEquiv ((m i).1 ^ u * (l i).1 ^ v) =
      frameTranslation (g i) (u * a i + v * b i) := by
    rw [map_mul, map_zpow, map_zpow, isometryGroupEquiv_eq_frameTranslation (hm i),
      isometryGroupEquiv_eq_frameTranslation (hl i), Canon.UpperHalfSpace3.frameTranslation_add]
  refine ⟨isometryGroupEquiv ((m i).1 ^ u * (l i).1 ^ v) * isometryGroupEquiv γ,
    mul_mem ⟨_, mul_mem (zpow_mem (m i).2 _) (zpow_mem (l i).2 _), rfl⟩ hγ',
    .inl (.inr (mem_iUnion.2 ⟨i, _, ⟨(⟨Int.fract (L.repr x.z 0), Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, ⟨Int.fract (L.repr x.z 1), Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, ⟨x.t, hx.le, le_max_of_le_right (not_lt.1 hH)⟩), rfl⟩, ?_⟩))⟩
  rw [IsometryEquiv.mul_apply, hT]
  refine inv_smul_eq_iff.1 ?_ |>.symm
  rw [Canon.UpperHalfSpace3.inv_smul_frameTranslation]
  show Canon.UpperHalfSpace3.translationMatrix _ • (g i)⁻¹ • toOther (γ (toOther.symm q)) = _
  rw [← hxq, UpperHalfSpace.toOther_smul, inv_smul_smul]
  refine Canon.UpperHalfSpace3.ext ?_ ?_
  · rw [Canon.UpperHalfSpace3.translationMatrix_smul_base, UpperHalfSpace.toOther_base]
    conv_lhs => rw [← L.sum_repr x.z]
    simp [Fin.sum_univ_two, hL, u, v, Complex.real_smul, ← Int.self_sub_floor]
    ring
  · rw [Canon.UpperHalfSpace3.translationMatrix_smul_height]
    rfl

end CompleteStructure

namespace IsLimitGroup

variable {𝒰 : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {Y : Type*}
  [TopologicalSpace Y] {S : ∀ n, CompleteStructure (X n)} {T : CompleteStructure Y}
  (h : IsLimitGroup 𝒰 (fun n => (S n).Γ) T.Γ)

include h

/-- Eventually the volumes exceed every bound below the volume of the limit. -/
theorem eventually_lt_volume {c : ℝ≥0∞} (hT : T.volume < ⊤) (hc : c < T.volume) :
    ∀ᶠ n in 𝒰, c < (S n).volume := by
  have hU := T.isUniformizingGroup
  have := hU.countable
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (Canon.UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  obtain ⟨D, hDm, hD⟩ := hU.exists_measurableSet_existsUnique
  have hvol := T.volume_eq_hyperbolicMeasure (.mk' hDm.nullMeasurableSet hD)
  rw [hvol] at hc hT
  obtain ⟨C', hCD, hC', hcC⟩ := hDm.exists_lt_isCompact_of_ne_top hT.ne hc
  set C := toOther ⁻¹' C'
  have hC : IsCompact C := toOther.toHomeomorph.isCompact_preimage.2 hC'
  set o := UpperHalfSpace.mk 0 1 one_pos
  have hdisj : ∀ᶠ n in 𝒰, ∀ δ ∈ (S n).Γ, δ ≠ 1 → ∀ p ∈ C, δ p ∉ C := by
    by_contra hne
    have hbad : ∀ᶠ n in 𝒰, ∃ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∃ p,
        δ ∈ (S n).Γ ∧ δ ≠ 1 ∧ p ∈ C ∧ δ p ∈ C := by
      refine (Ultrafilter.eventually_not.2 hne).mono fun n hn => ?_
      push Not at hn
      obtain ⟨δ, h1, h2, p, h3, h4⟩ := hn
      exact ⟨δ, p, h1, h2, h3, h4⟩
    obtain ⟨δ, hδ⟩ := hbad.choice
    obtain ⟨p, hp⟩ := hδ.choice
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall o
    obtain ⟨g, hg, hlim⟩ := h.exists_mem_tendsto (o := o) (C := R + R)
      (hp.mono fun n hn => hn.1) (hp.mono fun n hn => (dist_triangle _ (δ n (p n)) _).trans
        (add_le_add (by rw [(δ n).dist_eq, dist_comm]; exact mem_closedBall.1 (hR hn.2.2.1))
          (mem_closedBall.1 (hR hn.2.2.2))))
    obtain ⟨x, hx, hpx⟩ := hC.ultrafilter_le_nhds (𝒰.map p)
      (le_principal_iff.2 (hp.mono fun n hn => hn.2.2.1))
    have hgx : g x ∈ C := hC.isClosed.mem_of_tendsto
      ((tendsto_apply_of_tendsto hlim x).comp (tendsto_id.prodMk hpx))
      (hp.mono fun n hn => hn.2.2.2)
    have hg1 : g = 1 := congrArg Subtype.val ((otherGroupEquiv T.Γ).injective (a₁ := ⟨g, hg⟩)
      (a₂ := 1) ((hD (toOther x)).unique (by rw [otherGroupEquiv_smul]; exact hCD hgx)
        (by rw [map_one, one_smul]; exact hCD hx)))
    obtain ⟨ρ, hρ, hρn⟩ := h.2.2 o
    have hlo := hlim o
    rw [hg1] at hlo
    obtain ⟨n, h1, h2, h3⟩ := (hp.and (hρn.and (hlo.eventually (ball_mem_nhds _ hρ)))).exists
    exact ((h2 _ h1.1 h1.2.1).trans_lt (mem_ball.1 h3)).false
  filter_upwards [hdisj] with n hn
  rw [← image_preimage_eq C' toOther.surjective] at hcC
  rw [UpperHalfSpace.hyperbolicMeasure_image_toOther hC.measurableSet] at hcC
  refine hcC.trans_le (le_iSup₂_of_le C ⟨hC.measurableSet, fun g hg hne => ?_⟩ le_rfl)
  exact disjoint_left.2 fun y ⟨p, hp, hy⟩ hy' => hn g hg hne p hp (hy ▸ hy')

/-- Every element of the limit group is the joint limit of the corresponding elements. -/
theorem exists_tendsto_other {γ : Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3}
    (hγ : γ ∈ otherGroup T.Γ) :
    ∃ d : ℕ → Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3,
      (∀ᶠ n in 𝒰, d n ∈ otherGroup (S n).Γ) ∧ ∀ q, Tendsto
        (fun x : ℕ × Canon.UpperHalfSpace3 => d x.1 x.2) (↑𝒰 ×ˢ 𝓝 q) (𝓝 (γ q)) := by
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨δ, hδ, hlim⟩ := h.1 g hg
  exact ⟨fun n => isometryGroupEquiv (δ n), hδ.mono fun n hn => ⟨_, hn, rfl⟩,
    tendsto_isometryGroupEquiv_apply hlim⟩

/-- If every orbit of the limit group meets a set near which points eventually lie in `A`, the
translates of `A` eventually hold every compact set. -/
theorem eventually_forall_mem {A : ℕ → Set Canon.UpperHalfSpace3}
    {Q : Set Canon.UpperHalfSpace3} (hQ : IsCompact Q)
    (hA : ∀ q ∈ Q, ∃ γ ∈ otherGroup T.Γ, ∀ᶠ x in (↑𝒰 : Filter ℕ) ×ˢ 𝓝 (γ q), x.2 ∈ A x.1) :
    ∀ᶠ n in 𝒰, ∀ q ∈ Q, ∃ δ ∈ otherGroup (S n).Γ, δ q ∈ A n := by
  refine (Filter.Eventually.curry (hQ.mem_prod_nhdsSet_of_forall
    (s := {x : ℕ × Canon.UpperHalfSpace3 | ∃ δ ∈ otherGroup (S x.1).Γ, δ x.2 ∈ A x.1})
    fun q hq => ?_)).mono fun n hn q hq => hn.self_of_nhdsSet q hq
  obtain ⟨γ, hγ, hev⟩ := hA q hq
  obtain ⟨d, hd, hlim⟩ := h.exists_tendsto_other hγ
  filter_upwards [hd.prod_inl (𝓝 q), (tendsto_fst.prodMk (hlim q)).eventually hev] with x h1 h2
  exact ⟨_, h1, h2⟩

/-- At every cusp there are bands: regions that eventually contain the points high in the cusp and
boxes of small measure that receive them. -/
theorem exists_band {g : SL(2, ℂ)} {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) {m l : T.Γ}
    (hm : ∀ p, m.1 (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l.1 (g • p) = g • UpperHalfSpace.shift b p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (H : ℝ) (W Box : ℕ → Set Canon.UpperHalfSpace3) (C : Set Canon.UpperHalfSpace3) (η : ℝ),
      IsCompact C ∧ 0 < η ∧
      (∀ᶠ n in 𝒰, hyperbolicMeasure (Box n) ≤ ε) ∧
      (∀ᶠ n in 𝒰, ∀ q ∈ W n, ∃ δ ∈ otherGroup (S n).Γ, δ q ∈ Box n) ∧
      (∀ p : Canon.UpperHalfSpace3, H < (g⁻¹ • p).height →
        ∀ᶠ x in (↑𝒰 : Filter ℕ) ×ˢ 𝓝 p, x.2 ∈ W x.1) ∧
      ∀ᶠ n in 𝒰, ∀ q, (∃ q' ∈ W n, dist q q' < η) →
        q ∈ W n ∨ ∃ δ ∈ otherGroup (S n).Γ, δ q ∈ C := by
  obtain ⟨δ₁, hδ₁, hlim₁⟩ := h.1 _ m.2
  obtain ⟨δ₂, hδ₂, hlim₂⟩ := h.1 _ l.2
  have hml : Commute m.1 l.1 := isometryGroupEquiv.injective <| by
    rw [map_mul, map_mul, isometryGroupEquiv_eq_frameTranslation hm,
      isometryGroupEquiv_eq_frameTranslation hl, Canon.UpperHalfSpace3.frameTranslation_mul,
      Canon.UpperHalfSpace3.frameTranslation_mul, add_comm]
  have hFT : ∀ i j : ℤ, isometryGroupEquiv ((m.1 ^ 2) ^ i * (l.1 ^ 2) ^ j) =
      frameTranslation g (i * (a + a) + j * (b + b)) := fun i j => by
    rw [map_mul, map_zpow, map_zpow, map_pow, map_pow, pow_two, pow_two,
      isometryGroupEquiv_eq_frameTranslation hm, isometryGroupEquiv_eq_frameTranslation hl,
      Canon.UpperHalfSpace3.frameTranslation_mul, Canon.UpperHalfSpace3.frameTranslation_mul,
      Canon.UpperHalfSpace3.frameTranslation_add]
  have hsq₁ : ∀ p, Tendsto (fun n => (δ₁ n ^ 2) p) 𝒰 (𝓝 ((m.1 ^ 2) p)) := fun p => by
    simp only [pow_two]
    exact tendsto_mul_apply (h := m.1) hlim₁ hlim₁ p
  have hsq₂ : ∀ p, Tendsto (fun n => (δ₂ n ^ 2) p) 𝒰 (𝓝 ((l.1 ^ 2) p)) := fun p => by
    simp only [pow_two]
    exact tendsto_mul_apply (h := l.1) hlim₂ hlim₂ p
  have hlimE : ∀ (i j : ℤ) p, Tendsto (fun n => ((δ₁ n ^ 2) ^ i * (δ₂ n ^ 2) ^ j) p) 𝒰
      (𝓝 (((m.1 ^ 2) ^ i * (l.1 ^ 2) ^ j) p)) := fun i j p =>
    tendsto_mul_apply (tendsto_zpow_apply hsq₁ i) (tendsto_zpow_apply hsq₂ j) p
  have hab2 : LinearIndependent ℝ ![a + a, b + b] := by
    rw [LinearIndependent.pair_iff] at hab ⊢
    intro s t hst
    obtain ⟨h1, h2⟩ := hab (2 * s) (2 * t) (by rw [← hst]; module)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨H, W, Box, C, η, hC, hη, hBox, hWBox, hhigh, hnear⟩ :=
    Canon.UpperHalfSpace3.exists_band (l := (↑𝒰 : Filter ℕ))
      (G := fun n => otherGroup (S n).Γ ⊓ Canon.UpperHalfSpace3.toIsometryEquiv.range)
      (E := fun i j n => isometryGroupEquiv ((δ₁ n ^ 2) ^ i * (δ₂ n ^ 2) ^ j)) (g := g)
      (fun i j q => by
        rw [← hFT]
        exact tendsto_isometryGroupEquiv_apply (hlimE i j) q)
      (fun n => (S n).isUniformizingGroup.of_le inf_le_left) (fun n => inf_le_right) hab2
      (fun i j => by
        filter_upwards [hδ₁, hδ₂, h.eventually_commute hδ₁ hδ₂ hlim₁ hlim₂ hml] with n h1 h2 h3
        refine ⟨⟨⟨_, mul_mem (zpow_mem (pow_mem h1 2) i) (zpow_mem (pow_mem h2 2) j), rfl⟩, ?_⟩,
          Commute.map ?_ isometryGroupEquiv⟩
        · rw [map_mul, map_zpow, map_zpow]
          exact mul_mem (zpow_mem (isometryGroupEquiv_sq_mem_range _) i)
            (zpow_mem (isometryGroupEquiv_sq_mem_range _) j)
        · rw [zpow_one, zpow_zero, mul_one]
          exact ((Commute.refl (δ₁ n ^ 2)).zpow_left i).mul_left
            ((h3.symm.pow_pow 2 2).zpow_left j))
      hε
  exact ⟨H, W, Box, C, η, hC, hη, hBox,
    hWBox.mono fun n hn q hq => (hn q hq).imp fun δ hδ => ⟨hδ.1.1, hδ.2⟩, hhigh,
    hnear.mono fun n hn q hq => (hn q hq).imp_right fun ⟨δ, hδ, hδC⟩ => ⟨δ, hδ.1, hδC⟩⟩

/-- Eventually the volumes are below every bound above the volume of the limit. -/
theorem eventually_volume_lt (hT : T.volume < ⊤) {c : ℝ≥0∞} (hc : T.volume < c) :
    ∀ᶠ n in 𝒰, (S n).volume < c := by
  have hU := T.isUniformizingGroup
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (Canon.UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have := hU.countable
  obtain ⟨D, hDm, hD⟩ := hU.exists_measurableSet_existsUnique
  have hvol := T.volume_eq_hyperbolicMeasure (.mk' hDm.nullMeasurableSet hD)
  obtain ⟨r, hr, hrc⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc
  obtain ⟨k, g, a, b, m, l, hab, hm, hl, K, hK, hcov⟩ := T.exists_translations_cover hT
  set ε : ℝ≥0∞ := (r : ℝ≥0∞) / (k + 1)
  have hε : 0 < ε := ENNReal.div_pos (by simpa using hr.ne') (by simp)
  obtain ⟨O, hDO, hO, hμO⟩ := D.exists_isOpen_lt_add (hvol ▸ hT).ne hε.ne'
  choose H W Box C η hC hη hBox hWBox hhigh hnear using fun i =>
    h.exists_band (hab i) (hm i) (hl i) hε
  obtain ⟨K', hK', hcov'⟩ := T.exists_isCompact_cover hab hm hl hK hcov H
  obtain ⟨e, he, heη⟩ : ∃ e, 0 < e ∧ ∀ i, e ≤ η i :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      nhdsWithin_le_nhds (eventually_le_nhds (hη i)))).exists (f := 𝓝[>] (0 : ℝ))
  set K₀ := cthickening 1 (K' ∪ {default})
  have hK₀ : IsCompact K₀ := (hK'.union isCompact_singleton).cthickening
  have hQ : IsCompact (cthickening e K₀ ∪ ⋃ i, C i) :=
    hK₀.cthickening.union (isCompact_iUnion hC)
  have hstep := h.eventually_forall_mem (A := fun n => K₀ ∪ ⋃ i, W i n) hQ fun q _ => by
    obtain ⟨γ, hγ, hq | ⟨i, hi⟩⟩ := hcov' q
    · refine ⟨γ, hγ, (tendsto_snd.eventually (ball_mem_nhds (γ q) one_pos)).mono fun x hx => ?_⟩
      exact .inl (mem_cthickening_of_dist_le _ (γ q) _ _ (.inl hq) (mem_ball.1 hx).le)
    · exact ⟨γ, hγ, (hhigh i _ hi).mono fun x hx => .inr (mem_iUnion.2 ⟨i, hx⟩)⟩
  have hopen := h.eventually_forall_mem (A := fun _ => O) hK₀ fun q _ => by
    obtain ⟨γ, hγ, -⟩ := hD q
    exact ⟨γ.1, γ.2, tendsto_snd.eventually (hO.mem_nhds (hDO hγ))⟩
  filter_upwards [hstep, hopen, eventually_all.2 hnear, eventually_all.2 hBox,
    eventually_all.2 hWBox] with n hn hnO hnW hnB hnWB
  have huniv : univ ⊆ {q | ∃ δ ∈ otherGroup (S n).Γ, δ q ∈ K₀ ∪ ⋃ i, W i n} := by
    refine Canon.UpperHalfSpace3.subset_of_isPreconnected_of_forall_dist_lt isPreconnected_univ he
      ?_ ⟨default, trivial, 1, one_mem _, .inl (self_subset_cthickening _ (.inr rfl))⟩
    rintro x - ⟨δ, hδ, hx⟩ x' - hd
    have hback : (∃ δ' ∈ otherGroup (S n).Γ, δ' (δ x') ∈ K₀ ∪ ⋃ i, W i n) →
        ∃ δ' ∈ otherGroup (S n).Γ, δ' x' ∈ K₀ ∪ ⋃ i, W i n := fun ⟨δ', hδ', hx'⟩ =>
      ⟨δ' * δ, mul_mem hδ' hδ, hx'⟩
    refine hback ?_
    rw [← δ.dist_eq] at hd
    rcases hx with hx | hx
    · exact hn _ (.inl (mem_cthickening_of_dist_le _ (δ x) _ _ hx hd.le))
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases hnW i (δ x') ⟨δ x, hi, hd.trans_le (heη i)⟩ with h1 | ⟨δ', hδ', h1⟩
    · exact ⟨1, one_mem _, .inr (mem_iUnion.2 ⟨i, h1⟩)⟩
    · obtain ⟨δ'', hδ'', h2⟩ := hn _ (.inr (mem_iUnion.2 ⟨i, h1⟩))
      exact ⟨δ'' * δ', mul_mem hδ'' hδ', h2⟩
  have hU' := (S n).isUniformizingGroup
  obtain ⟨s, -, hs⟩ := hU'.exists_isFundamentalDomain
  rw [(S n).volume_eq_hyperbolicMeasure hs]
  calc hyperbolicMeasure s ≤ hyperbolicMeasure (O ∪ ⋃ i, Box i n) := by
        refine hU'.measure_le hs fun q => ?_
        obtain ⟨δ, hδ, hq⟩ := huniv (mem_univ q)
        rcases hq with hq | hq
        · obtain ⟨δ', hδ', hq'⟩ := hnO _ hq
          exact ⟨⟨δ' * δ, mul_mem hδ' hδ⟩, .inl hq'⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
          obtain ⟨δ', hδ', hq'⟩ := hnWB i _ hi
          exact ⟨⟨δ' * δ, mul_mem hδ' hδ⟩, .inr (mem_iUnion.2 ⟨i, hq'⟩)⟩
    _ ≤ hyperbolicMeasure O + ∑ i, hyperbolicMeasure (Box i n) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ T.volume + ε + k * ε := by
        refine add_le_add (hvol ▸ hμO.le) ((Finset.sum_le_sum fun i _ => hnB i).trans ?_)
        simp
    _ = T.volume + r := by
        rw [add_assoc, add_comm ε, ← add_one_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
    _ < c := hrc

/-- The volumes tend to the volume of the limit, when this is finite. -/
theorem tendsto_volume (hT : T.volume < ⊤) :
    Tendsto (fun n => (S n).volume) 𝒰 (𝓝 T.volume) :=
  tendsto_order.2 ⟨fun _ hc => h.eventually_lt_volume hT hc,
    fun _ hc => h.eventually_volume_lt hT hc⟩

end IsLimitGroup

end Hyperbolic

end
