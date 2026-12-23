/-
Coefficients of maps that have small random thresholds.
-/
import Canon.Lemmas.BareCurves.ContinuousAlong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Random thresholds

Let non-negative coefficients `κ` be continuous functions of points `y`, and consider the points
that solve an equation with their own coefficients.  The coefficients have small changes such that
all solutions lie on finitely many charts, where the coefficients are the positive parts of
Lipschitz functions minus constants.  So a property that holds on each chart for almost all
constants holds at all solutions.

## Main definition

* `BareCurves.IsSameAlong`: points that functions continuous along filters do not separate.

## Main result

* `BareCurves.exists_thresholds`
-/

open Filter MeasureTheory Metric Set Topology

namespace BareCurves

/-- If each ultrafilter that refines a filter contains a member of a family of sets, then finitely
many of them cover a set in the filter. -/
private theorem exists_finite_eventually {X K : Type*} {F : Filter X} {I : Set K} {D : K → Set X}
    (h : ∀ U : Ultrafilter X, ↑U ≤ F → ∃ k ∈ I, D k ∈ U) :
    ∃ t ⊆ I, t.Finite ∧ ∀ᶠ x in F, ∃ k ∈ t, x ∈ D k := by
  have h₁ : Disjoint F (⨅ k : I, 𝓟 (D k)ᶜ) := by
    rw [disjoint_iff]
    by_contra hne
    have : NeBot (F ⊓ ⨅ k : I, 𝓟 (D k)ᶜ) := ⟨hne⟩
    have hU := Ultrafilter.of_le (F ⊓ ⨅ k : I, 𝓟 (D k)ᶜ)
    obtain ⟨k, hk, hD⟩ := h _ (hU.trans inf_le_left)
    exact Ultrafilter.compl_mem_iff_notMem.1
      (hU.trans (inf_le_right.trans (iInf_le _ ⟨k, hk⟩)) (mem_principal_self _)) hD
  obtain ⟨t, ht, h₂⟩ := (hasBasis_iInf_principal_finite _).disjoint_iff_right.1 h₁
  exact ⟨Subtype.val '' t, by simp, ht.image _, mem_of_superset h₂ fun x hx => by simpa using hx⟩

/-- Functions with locally Lipschitz coordinates. -/
private theorem locallyLipschitzOn_pi {X ι : Type*} [PseudoEMetricSpace X] [Fintype ι] {s : Set X}
    {f : X → ι → ℝ} (h : ∀ j, LocallyLipschitzOn s fun x => f x j) : LocallyLipschitzOn s f := by
  intro x hx
  choose K t ht hK using fun j => h j hx
  refine ⟨∑ j, K j, ⋂ j, t j, iInter_mem.2 ht, fun y hy z hz => edist_pi_le_iff.2 fun j => ?_⟩
  refine (hK j (mem_iInter.1 hy j) (mem_iInter.1 hz j)).trans ?_
  gcongr
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

variable {Y K : Type*} (l : K → Filter Y) (y₀ : K → Y)

/-- No function that is continuous along the filters separates `y` and `y'`. -/
def IsSameAlong (y y' : Y) : Prop :=
  ∀ G : Y → ℝ, IsContinuousAlong l y₀ G → G y = G y'

variable {l y₀} {A : Type*} {d : A → ℕ} {r : A → ℝ} {c : ∀ α, (Fin (d α) → ℝ) → Y}

/-- Functions that are continuous along the filters are near ones that are Lipschitz on finitely
many charts. -/
private theorem exists_isContinuousAlong_locallyLipschitzOn
    (hc : ∀ α, ∀ z ∈ closedBall (0 : Fin (d α) → ℝ) (r α), ∀ G : Y → ℝ, IsContinuousAlong l y₀ G →
      ContinuousAt (G ∘ c α) z)
    (hsep : ∀ α β, ∀ z ∈ closedBall (0 : Fin (d α) → ℝ) (r α),
      ∀ z' ∈ closedBall (0 : Fin (d β) → ℝ) (r β),
      ¬ IsSameAlong l y₀ (c α z) (c β z') → ∃ g : Y → ℝ, g (c α z) ≠ g (c β z') ∧
        (∀ γ, LocallyLipschitzOn (closedBall 0 (r γ)) (g ∘ c γ)) ∧
        ∀ γ δ, ∀ z ∈ closedBall (0 : Fin (d γ) → ℝ) (r γ),
          ∀ z' ∈ closedBall (0 : Fin (d δ) → ℝ) (r δ),
          IsSameAlong l y₀ (c γ z) (c δ z') → g (c γ z) = g (c δ z'))
    {𝒞 : Set A} (h𝒞 : 𝒞.Finite) {G : Y → ℝ} (hG : IsContinuousAlong l y₀ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G' : Y → ℝ, IsContinuousAlong l y₀ G' ∧ (∀ y, |G' y - G y| ≤ δ) ∧
      ∀ α ∈ 𝒞, LocallyLipschitzOn (closedBall 0 (r α)) (G' ∘ c α) := by
  have := h𝒞.to_subtype
  have (n : ℕ) (r : ℝ) : CompactSpace (closedBall (0 : Fin n → ℝ) r) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 r)
  let M := Σ α : 𝒞, closedBall (0 : Fin (d α) → ℝ) (r α)
  let u : M → Y := fun x => c x.1 x.2
  let B : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {s | (∀ α, LocallyLipschitz fun z => s ⟨α, z⟩) ∧
        ∀ x x', IsSameAlong l y₀ (u x) (u x') → s x = s x'}
      mul_mem' := fun ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ =>
        ⟨fun α => (contDiff_mul (𝕜 := ℝ)).locallyLipschitz.comp ((h₁ α).prodMk (h₁' α)),
          fun x x' h => congrArg₂ (· * ·) (h₂ x x' h) (h₂' x x' h)⟩
      add_mem' := fun ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ => ⟨fun α => (h₁ α).add (h₁' α),
        fun x x' h => congrArg₂ (· + ·) (h₂ x x' h) (h₂' x x' h)⟩
      algebraMap_mem' := fun a => ⟨fun _ => .const a, fun _ _ _ => rfl⟩ }
  have hB (x x' : M) : (∀ s ∈ B, s x = s x') ↔
      ∀ G : Y → ℝ, IsContinuousAlong l y₀ G → G (u x) = G (u x') := by
    refine ⟨fun h => by_contra fun h' => ?_, fun h s hs => hs.2 x x' h⟩
    obtain ⟨g, hg, hgL, hgs⟩ := hsep x.1 x'.1 x.2 x.2.2 x'.2 x'.2.2 h'
    have hgc (α : A) : LocallyLipschitz fun z : closedBall (0 : Fin (d α) → ℝ) (r α) => g (c α z) :=
      locallyLipschitzOn_iff_restrict.1 (hgL α)
    exact hg (h ⟨fun x => g (u x), continuous_sigma_iff.2 fun α => (hgc α).continuous⟩
      ⟨fun α => hgc α, fun x x' => hgs _ _ _ x.2.2 _ x'.2.2⟩)
  obtain ⟨G', hG', h₁, s, hs, h₂⟩ := exists_isContinuousAlong_mem (c := u) (fun G hG =>
    continuous_sigma_iff.2 fun α => continuous_iff_continuousAt.2 fun z =>
      (hc α z z.2 G hG).comp continuousAt_subtype_val) hB hG hδ
  refine ⟨G', hG', h₁, fun α hα => locallyLipschitzOn_iff_restrict.2 ?_⟩
  have e : (closedBall 0 (r α)).domRestrict (G' ∘ c α) = fun z => s ⟨⟨α, hα⟩, z⟩ :=
    funext fun z => h₂ ⟨⟨α, hα⟩, z⟩
  exact e ▸ hs.1 ⟨α, hα⟩

variable {ι : Type} [Fintype ι] {Ω : Type*} {κ φ : Y → ι → ℝ} {S : (ι → ℝ) → Y → Ω → Prop}
  {I : Set K} {e : ∀ α, (Fin (d α) → ℝ) → ι → ℝ}
  {Q : ∀ α, ((Fin (d α) → ℝ) → ι → ℝ) → (Fin (d α) → ℝ) → (ι → ℝ) → Prop}
  {B : ∀ α, (Fin (d α) → ℝ) → Y → Ω → Prop}

/-- **Random thresholds.**  The coefficients `κ` have small changes `max 0 (h - τ)`, zero where `κ`
and `φ` are, such that each solution with these coefficients lies on a chart, where it is related to
it by `B`, and has the property `Q`, which holds on each chart for almost all constants `τ`. -/
theorem exists_thresholds (hκ : IsContinuousAlong l y₀ κ) (hφ : IsContinuousAlong l y₀ φ)
    (hκ0 : ∀ y j, 0 ≤ κ y j) (hφ0 : ∀ y j, φ y j ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ U : Ultrafilter ((ι → ℝ) × Y), Tendsto
        (fun x : (ι → ℝ) × Y => x.1 - κ x.2) U (𝓝 0) →
        (∀ᶠ x in (U : Filter ((ι → ℝ) × Y)), ∃ ω, S x.1 x.2 ω) →
          ∃ k ∈ I, Tendsto Prod.snd (U : Filter ((ι → ℝ) × Y)) (l k))
    (hc : ∀ α, ∀ z ∈ closedBall (0 : Fin (d α) → ℝ) (r α), ∀ G : Y → ℝ, IsContinuousAlong l y₀ G →
      ContinuousAt (G ∘ c α) z)
    (hsep : ∀ α β, ∀ z ∈ closedBall (0 : Fin (d α) → ℝ) (r α),
      ∀ z' ∈ closedBall (0 : Fin (d β) → ℝ) (r β),
      ¬ IsSameAlong l y₀ (c α z) (c β z') → ∃ g : Y → ℝ, g (c α z) ≠ g (c β z') ∧
        (∀ γ, LocallyLipschitzOn (closedBall 0 (r γ)) (g ∘ c γ)) ∧
        ∀ γ δ, ∀ z ∈ closedBall (0 : Fin (d γ) → ℝ) (r γ),
          ∀ z' ∈ closedBall (0 : Fin (d δ) → ℝ) (r δ),
          IsSameAlong l y₀ (c γ z) (c δ z') → g (c γ z) = g (c δ z'))
    (hchart : ∀ k ∈ I, ∃ 𝒞 : Set A, 𝒞.Finite ∧ ∀ᶠ x in 𝓝 (κ (y₀ k)) ×ˢ l k, ∀ ω, S x.1 x.2 ω →
      (∀ j, κ (y₀ k) j ≠ 0 ∨ φ (y₀ k) j ≠ 0 → x.1 j ≠ 0) →
      (∀ j, x.1 j ≠ 0 → κ x.2 j ≠ 0 ∨ φ x.2 j ≠ 0) →
        ∃ α ∈ 𝒞, ∃ z ∈ ball (0 : Fin (d α) → ℝ) (r α), e α z = x.1 ∧
          IsSameAlong l y₀ (c α z) x.2 ∧ B α z x.2 ω)
    (hQ : ∀ α (f : (Fin (d α) → ℝ) → ι → ℝ), LocallyLipschitzOn (ball 0 (r α)) f →
      ∀ᵐ τ : ι → ℝ, ∀ z ∈ ball (0 : Fin (d α) → ℝ) (r α), (∀ j, e α z j = max 0 (f z j - τ j)) →
        Q α f z τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Y → ι → ℝ) (τ : ι → ℝ), IsContinuousAlong l y₀ h ∧
      (∀ y j, |max 0 (h y j - τ j) - κ y j| ≤ ε) ∧
      (∀ y j, κ y j = 0 → φ y j = 0 → h y j < τ j) ∧
      ∀ y ω, S (fun j => max 0 (h y j - τ j)) y ω → ∃ α, ∃ z ∈ ball (0 : Fin (d α) → ℝ) (r α),
        IsSameAlong l y₀ (c α z) y ∧ B α z y ω ∧ (∀ j, e α z j = max 0 (h y j - τ j)) ∧
          Q α (h ∘ c α) z τ := by
  choose! 𝒞 h𝒞 hch using hchart
  -- finitely many charts
  obtain ⟨t, htI, ht, hcov⟩ := exists_finite_eventually (I := I)
    (F := comap (fun x : (ι → ℝ) × Y => x.1 - κ x.2) (𝓝 0) ⊓ 𝓟 {x | ∃ ω, S x.1 x.2 ω})
    (D := fun k => {x | (∀ ω, S x.1 x.2 ω → (∀ j, κ (y₀ k) j ≠ 0 ∨ φ (y₀ k) j ≠ 0 → x.1 j ≠ 0) →
      (∀ j, x.1 j ≠ 0 → κ x.2 j ≠ 0 ∨ φ x.2 j ≠ 0) →
        ∃ α ∈ 𝒞 k, ∃ z ∈ ball (0 : Fin (d α) → ℝ) (r α), e α z = x.1 ∧
          IsSameAlong l y₀ (c α z) x.2 ∧ B α z x.2 ω) ∧
      (∀ j, κ (y₀ k) j ≠ 0 → x.1 j ≠ 0) ∧ ∀ j, φ (y₀ k) j ≠ 0 → φ (y₀ k) j / 2 < φ x.2 j})
    fun U hU => by
      have h₁ := tendsto_iff_comap.2 (hU.trans inf_le_left)
      have h₂ : {x : (ι → ℝ) × Y | ∃ ω, S x.1 x.2 ω} ∈ U :=
        hU.trans inf_le_right (mem_principal_self _)
      obtain ⟨k, hk, h₃⟩ := hlim U h₁ h₂
      have h₄ : Tendsto Prod.fst (U : Filter ((ι → ℝ) × Y)) (𝓝 (κ (y₀ k))) := by
        simpa using h₁.add ((hκ k).comp h₃)
      refine ⟨k, hk, ?_⟩
      filter_upwards [(h₄.prodMk h₃).eventually (hch k hk), h₂, eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 ((tendsto_pi_nhds.1 h₄ j).eventually_ne (b₂ := 0)),
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h : φ (y₀ k) j ≠ 0 =>
          (tendsto_pi_nhds.1 ((hφ k).comp h₃) j).eventually_const_lt (half_lt_self
            ((hφ0 _ j).1.lt_of_ne' h))] with x h₁ h₂ h₃ h₄
      exact ⟨h₁, h₃, h₄⟩
  rw [eventually_inf_principal, eventually_comap] at hcov
  obtain ⟨η, hη, hcov⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hcov
  -- a bound below the values
  obtain ⟨b, hb, hb1, hbφ⟩ : ∃ b > (0 : ℝ), b ≤ 1 ∧ ∀ k ∈ t, ∀ j, φ (y₀ k) j ≠ 0 →
      b ≤ φ (y₀ k) j / 2 := by
    have h : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ≤ 1 ∧ ∀ k ∈ t, ∀ j, φ (y₀ k) j ≠ 0 → b ≤ φ (y₀ k) j / 2 :=
      nhdsWithin_le_nhds ((eventually_le_nhds one_pos).and ((eventually_all_finite ht).2 fun k _ =>
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h =>
          eventually_le_nhds (half_pos ((hφ0 _ j).1.lt_of_ne' h))))
    obtain ⟨b, h, hb⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨b, hb, h⟩
  obtain ⟨s, hs, hsε, hsη⟩ : ∃ s > 0, 2 * s ≤ ε ∧ 2 * s ≤ η :=
    ⟨min ε η / 2, by positivity, by linarith [min_le_left ε η], by linarith [min_le_right ε η]⟩
  have hsb : s * b ≤ s := mul_le_of_le_one_right hs.le hb1
  -- the functions and the constants
  have hfin : (⋃ k ∈ t, 𝒞 k).Finite := ht.biUnion fun k hk => h𝒞 k (htI hk)
  choose h hh hhκ hhL using fun j => exists_isContinuousAlong_locallyLipschitzOn hc hsep hfin
    (G := fun y => κ y j + s * φ y j) (fun k => (tendsto_pi_nhds.1 (hκ k) j).add
      ((tendsto_pi_nhds.1 (hφ k) j).const_mul s)) (δ := s * b / 4) (by positivity)
  obtain ⟨τ, hτQ, hτ⟩ := (Measure.dense_of_ae ((ae_ball_iff hfin.countable).2 fun α hα =>
    hQ α (fun z j => h j (c α z)) ((locallyLipschitzOn_pi fun j => hhL j α hα).mono
      ball_subset_closedBall))).exists_mem_open (isOpen_set_pi finite_univ fun j _ =>
        isOpen_Ioo (a := s * b / 4) (b := 2 * (s * b / 4))) (univ_pi_nonempty_iff.2 fun j =>
          nonempty_Ioo.2 (by linarith [mul_pos hs hb]))
  have hτ₁ (j : ι) : s * b / 4 < τ j := (hτ j (mem_univ j)).1
  have hτ₂ (j : ι) : τ j < 2 * (s * b / 4) := (hτ j (mem_univ j)).2
  have h₀ (y : Y) (j : ι) (hκ : κ y j = 0) (hφ : φ y j = 0) : h j y < τ j := by
    have := (abs_le.1 (hhκ j y)).2
    rw [hκ, hφ] at this
    linarith [hτ₁ j]
  have h₁ (y : Y) (j : ι) : |max 0 (h j y - τ j) - κ y j| ≤ 2 * s := by
    have h₁ := abs_le.1 (hhκ j y)
    have h₂ := mul_le_of_le_one_right hs.le (hφ0 y j).2
    have h₃ := mul_nonneg hs.le (hφ0 y j).1
    rw [abs_le]
    constructor
    · linarith [le_max_right 0 (h j y - τ j), hτ₂ j]
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [hκ0 y j]) (by linarith [hτ₁ j])
  refine ⟨fun y j => h j y, τ, fun k => tendsto_pi_nhds.2 fun j => hh j k,
    fun y j => (h₁ y j).trans hsε, h₀, fun y ω hy => ?_⟩
  obtain ⟨k, hk, h₂, h₃, h₄⟩ := hcov (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg
    hη.le).2 fun j => (h₁ y j).trans hsη))
    (fun j => max 0 (h j y - τ j), y) rfl ⟨ω, hy⟩
  obtain ⟨α, hα, z, hz, hez, hzy, hB⟩ := h₂ ω hy (fun j hj => by
    rcases hj with hj | hj
    · exact h₃ j hj
    · have h₅ := mul_le_mul_of_nonneg_left ((hbφ k hk j hj).trans (h₄ j hj).le) hs.le
      refine (lt_max_of_lt_right ?_).ne'
      linarith [(abs_le.1 (hhκ j y)).1, hκ0 y j, hτ₂ j, mul_pos hs hb]) fun j hj => by
    by_contra! h
    exact hj (max_eq_left (sub_nonpos.2 (h₀ y j h.1 h.2).le))
  refine ⟨α, z, hz, hzy, hB, congrFun hez, hτQ α (mem_biUnion hk hα) z hz fun j => ?_⟩
  rw [hez, hzy (h j) (hh j)]

end BareCurves
