/-
Straightening the collars of attached discs.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Straightening collars

Discs attached to a set which leave framed circles in turned directions leave them, after an
ambient move near the circles, in any directions of the same winding, and are still attached, as
soon as the rays swept while turning miss the set.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_straighten`: the moved discs.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] {κ : Type*}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

omit [T2Space M] in
/-- A collar whose circle a move fixes near is kept. -/
theorem PlumbedDiscs.HasCollar.of_eqOn {D D' : PlumbedDiscs J M κ} {i : κ} {A : ℂ × ℂ → M}
    (hA : IsTube J circlePeriods A) {c : ℂ → ℂ} (hc : ∀ z, ‖c z‖ = 1)
    (h : D.HasCollar i fun p => A (p.1, c p.1 * p.2)) {Φ : M → M} {K : Set M} (hK : IsClosed K)
    (hΦ : ∀ x ∉ K, Φ x = x) (hD : ∀ p, D'.toFun i p = Φ (D.toFun i p))
    (hline : ∀ s : ℝ, A (s, 0) ∉ K) : D'.HasCollar i fun p => A (p.1, c p.1 * p.2) := by
  obtain ⟨r, hr, hr0 : 0 < r⟩ :=
    ((hA.eventually_mem hK.isOpen_compl hline).and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, h⟩ := h
  refine ⟨min η (r / 2), lt_min hη (half_pos hr0), fun s ρ v hρ hv => ?_⟩
  rw [lt_min_iff] at hρ hv
  rw [hD, h s ρ v hρ.1 hv.1]
  refine hΦ _ (hr _ _ ((Complex.abs_re_le_norm v).trans_lt (by linarith)) ?_)
  rw [norm_mul, hc, one_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  linarith [Complex.abs_im_le_norm v]

variable [CompleteSpace EM] [IsManifold J ∞ M] [IsManifold J 1 M]
  {o : Manifold.Orientation J M} {A : κ → ℂ × ℂ → M} {X : Set M}

/-- One circle. -/
theorem PlumbedDiscs.exists_straighten_one [Finite κ] (D : PlumbedDiscs J M κ)
    (hatt : D.AttachedTo X) (ho : D.PreservesOrientation ν o)
    (hA : ∀ k, IsTube J circlePeriods (A k))
    (hdisj : Pairwise fun k l => ∀ s t : ℝ, A k (s, 0) ≠ A l (t, 0))
    {c : κ → ℂ → ℂ} (hc : ∀ k z, ‖c k z‖ = 1)
    (hcol : ∀ k, D.HasCollar k fun p => A k (p.1, c k p.1 * p.2)) (k : κ) {g : ℝ → ℂ}
    (hg : ∀ z : ℂ, c k z = g z.re) {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hper : ∀ z (n : ℤ), β (z + n) = β z)
    (hfree : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ s : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      A k ((s : ℂ), Complex.exp ((t * β s : ℝ) * Complex.I) * g s * ρ) ∉ X)
    {W : Set M} (hW : IsOpen W) (hAW : ∀ s : ℝ, A k (s, 0) ∈ W) :
    ∃ (D' : PlumbedDiscs J M κ) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, Φ x = x) ∧ (∀ i p, D'.toFun i p = Φ (D.toFun i p)) ∧
      (D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign) ∧
      D'.AttachedTo X ∧ D'.PreservesOrientation ν o ∧
      (D'.HasCollar k fun p => A k (p.1, Complex.exp (β p.1 * Complex.I) * c k p.1 * p.2)) ∧
      ∀ l ≠ k, D'.HasCollar l fun p => A l (p.1, c l p.1 * p.2) := by
  classical
  obtain ⟨η, hη, hcolk⟩ := hcol k
  obtain ⟨ρ₁, hρ₁, hfree⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hfree
  set ρ₀ := min (min η ρ₁) 1 / 2 with hρ₀def
  have hρ₀ : 0 < ρ₀ := half_pos (lt_min (lt_min hη hρ₁) one_pos)
  have hρη : ρ₀ < η := by
    linarith [min_le_left (min η ρ₁) 1, min_le_left η ρ₁, lt_min (lt_min hη hρ₁) one_pos]
  have hρ₁' : ρ₀ ≤ ρ₁ := by
    linarith [min_le_left (min η ρ₁) 1, min_le_right η ρ₁]
  have hρ1 : ρ₀ < 1 := by linarith [min_le_right (min η ρ₁) 1]
  set Z : Set M := (fun x => D.toFun k (x, 0)) '' closedBall 0 (1 - ρ₀) ∪
    ⋃ l ∈ ({k}ᶜ : Set κ), D.disc l with hZ
  have hcont : ∀ i, ContinuousOn (fun x : ℂ => D.toFun i (x, 0)) (closedBall 0 1) := fun i =>
    (D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩
  have hZc : IsClosed Z := ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
      ((hcont k).mono (closedBall_subset_closedBall (by linarith)))).isClosed.union
    ((({k}ᶜ : Set κ).toFinite.isCompact_biUnion fun l _ =>
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hcont l)).isClosed)
  have hrim : ∀ l (s : ℝ), D.toFun l (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
      A l (s, 0) := fun l s => by
    obtain ⟨e, he, h⟩ := hcol l
    have := h s 0 0 (by simpa using he) (by simpa using he)
    simpa [show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using this
  have hAX : ∀ l (s : ℝ), A l (s, 0) ∈ X := fun l s => by
    rw [← hrim]
    exact (hatt l _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le)).2
      (Complex.norm_exp_ofReal_mul_I _)
  have hlineZ : ∀ s : ℝ, A k (s, 0) ∉ Z := fun s hs => by
    rcases hs with ⟨x, hx, he⟩ | hs
    · have h1 : ‖x‖ ≤ 1 - ρ₀ := mem_closedBall_zero_iff.1 hx
      have := (hatt k x (mem_closedBall_zero_iff.2 (by linarith))).1 (by
        rw [show D.toFun k (x, 0) = _ from he]; exact hAX k s)
      linarith
    · obtain ⟨l, hl, x, hx, he⟩ := mem_iUnion₂.1 hs
      have h1 := (hatt l x hx).1 (by rw [show D.toFun l (x, 0) = _ from he]; exact hAX k s)
      have hxe : x = Complex.exp ((2 * Real.pi * (Complex.arg x / (2 * Real.pi)) : ℝ) * Complex.I) := by
        rw [show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by field_simp]
        simpa [h1] using (Complex.norm_mul_exp_arg_mul_I x).symm
      rw [hxe] at he
      exact hdisj hl _ s ((hrim l _).symm.trans he)
  have hcol' : D.HasCollar k fun p => A k (p.1, g p.1.re * p.2) := by
    simpa only [← hg] using hcol k
  obtain ⟨D', Φ, K, hK, hKW, hΦK, hΦA, hD, hrad, hpairs, hsign, hD'⟩ :=
    D.exists_collarRephase (hA k) (fun s => by simpa [hg] using hc k (s : ℂ)) hcol' hβ hper
      (hW.inter hZc.isOpen_compl) fun s => ⟨hAW s, hlineZ s⟩
  have hfix : ∀ i x, D.toFun i (x, 0) ∈ Z → D'.toFun i (x, 0) = D.toFun i (x, 0) := fun i x hx => by
    rw [hD]
    exact hΦK _ fun hm => (hKW hm).1.2 hx
  have hother : ∀ l ≠ k, ∀ x ∈ closedBall (0 : ℂ) 1, D.toFun l (x, 0) ∈ Z := fun l hl x hx =>
    Or.inr (mem_iUnion₂.2 ⟨l, hl, x, hx, rfl⟩)
  refine ⟨D', Φ, K, hK, fun x hx => (hKW hx).1.1, hΦK, hD, ⟨hrad, hpairs, hsign⟩,
    fun i x hx => ?_, fun i p hp => ?_, by simpa only [hg] using hD', fun l hl => ?_⟩
  · rcases ne_or_eq i k with hi | rfl
    · rw [hfix i x (hother i hi x hx)]
      exact hatt i x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    rcases le_or_gt ‖x‖ (1 - ρ₀) with hle | hlt
    · rw [hfix i x (Or.inl ⟨x, mem_closedBall_zero_iff.2 hle, rfl⟩)]
      exact hatt i x hx
    set s := Complex.arg x / (2 * Real.pi) with hs
    have hxe : x = ((1 - (1 - ‖x‖) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      rw [sub_sub_cancel, hs,
        show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by field_simp]
      exact (Complex.norm_mul_exp_arg_mul_I x).symm
    have hcx := hcolk s (1 - ‖x‖) 0 (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by simpa using hη)
    rw [← hxe] at hcx
    obtain ⟨t, ht, hΦt⟩ := hΦA ((s : ℂ)) (g s * ((1 - ‖x‖ : ℝ) : ℂ))
    have he : D'.toFun i (x, 0) = A i ((s : ℂ),
        Complex.exp ((t * β s : ℝ) * Complex.I) * g s * ((1 - ‖x‖ : ℝ) : ℂ)) := by
      rw [hD, hcx]
      simp only [hg, Complex.zero_re, Complex.zero_im, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
        show (⟨1 - ‖x‖, 0⟩ : ℂ) = ((1 - ‖x‖ : ℝ) : ℂ) from rfl, Complex.ofReal_re]
      rw [hΦt, mul_assoc]
    rw [he]
    rcases hx1.lt_or_eq with hx1 | hx1
    · exact iff_of_false (hfree ⟨sub_pos.2 hx1, by linarith⟩ s t ht) hx1.ne
    · refine iff_of_true ?_ hx1
      simp [hx1, hAX i s]
  · have h0 : D.toFun i (0, 0) ∈ Z := by
      rcases ne_or_eq i k with hi | rfl
      · exact hother i hi 0 (mem_closedBall_self zero_le_one)
      · exact Or.inl ⟨0, mem_closedBall_self (by linarith), rfl⟩
    have hp0 : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D'.radius :=
      ⟨mem_ball_self two_pos, mem_ball_self D'.radius_pos⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected
      ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
      (fun q hq => ((D'.contMDiffOn i).contMDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
      (D'.bijective_mfderiv i) hp0
      ((ho i _ (hrad ▸ hp0)).congr_of_eventuallyEq ?_) hp
    have hd : ContinuousAt (D.toFun i) ((0 : ℂ), (0 : ℂ)) :=
      (D.contMDiffOn i).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds (hrad ▸ hp0))
    filter_upwards [hd.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds
      fun hm => (hKW hm).1.2 h0)] with q hq
    rw [hD, hΦK _ hq]
  · exact (hcol l).of_eqOn (hA l) (hc l) hK.isClosed hΦK (hD l) fun s hs =>
      (hKW hs).1.2 (hrim l s ▸ hother l hl _
        (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le))

/-- **Straightening.**  Attached discs leave their circles in any directions of the same winding
after a move near the circles, if the swept rays miss what the discs are attached to. -/
theorem PlumbedDiscs.exists_straighten [Finite κ] (D : PlumbedDiscs J M κ)
    (hatt : D.AttachedTo X) (ho : D.PreservesOrientation ν o)
    (hA : ∀ k, IsTube J circlePeriods (A k))
    (hdisj : Pairwise fun k l => ∀ s t : ℝ, A k (s, 0) ≠ A l (t, 0))
    {g : κ → ℝ → ℂ} (hg : ∀ k s, ‖g k s‖ = 1) {β : κ → ℂ → ℝ} (hβ : ∀ k, ContDiff ℝ ∞ (β k))
    (hper : ∀ k z (n : ℤ), β k (z + n) = β k z)
    (hcol : ∀ k, D.HasCollar k fun p => A k (p.1, g k p.1.re * p.2))
    (hfree : ∀ k, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ s : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      A k ((s : ℂ), Complex.exp ((t * β k s : ℝ) * Complex.I) * g k s * ρ) ∉ X)
    {W : Set M} (hW : IsOpen W) (hAW : ∀ k (s : ℝ), A k (s, 0) ∈ W) :
    ∃ (D' : PlumbedDiscs J M κ) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, Φ x = x) ∧ (∀ i p, D'.toFun i p = Φ (D.toFun i p)) ∧
      (D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign) ∧
      D'.AttachedTo X ∧ D'.PreservesOrientation ν o ∧
      ∀ k, D'.HasCollar k fun p =>
        A k (p.1, Complex.exp (β k p.1 * Complex.I) * g k p.1.re * p.2) := by
  classical
  cases nonempty_fintype κ
  let c : Finset κ → κ → ℂ → ℂ := fun t k z =>
    if k ∈ t then Complex.exp (β k z * Complex.I) * g k z.re else g k z.re
  suffices ∀ t : Finset κ, ∃ (D' : PlumbedDiscs J M κ) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, Φ x = x) ∧ (∀ i p, D'.toFun i p = Φ (D.toFun i p)) ∧
      (D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign) ∧
      D'.AttachedTo X ∧ D'.PreservesOrientation ν o ∧
      ∀ k, D'.HasCollar k fun p => A k (p.1, c t k p.1 * p.2) by
    simpa [c] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨D, Diffeomorph.refl J M ∞, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl,
      fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, hatt, ho, by simpa [c] using hcol⟩
  | @insert k t hk ih =>
    obtain ⟨D₁, Φ₁, K₁, hK₁, hKW₁, hΦ₁, hD₁, ⟨hr₁, hp₁, hs₁⟩, hatt₁, ho₁, hcol₁⟩ := ih
    have hc : ∀ l z, ‖c t l z‖ = 1 := fun l z => by
      simp only [c]
      split_ifs <;> simp [Complex.norm_exp_ofReal_mul_I, hg]
    obtain ⟨D₂, Φ₂, K₂, hK₂, hKW₂, hΦ₂, hD₂, ⟨hr₂, hp₂, hs₂⟩, hatt₂, ho₂, hk₂, hl₂⟩ :=
      D₁.exists_straighten_one hatt₁ ho₁ hA hdisj hc hcol₁ k (g := g k) (fun z => if_neg hk)
        (hβ k) (hper k) (hfree k) hW (hAW k)
    refine ⟨D₂, Φ₁.trans Φ₂, K₁ ∪ K₂, hK₁.union hK₂, union_subset hKW₁ hKW₂, fun x hx => ?_,
      fun i p => by rw [hD₂, hD₁]; rfl, ⟨hr₂.trans hr₁, hp₂.trans hp₁, hs₂.trans hs₁⟩, hatt₂, ho₂,
      fun l => ?_⟩
    · show Φ₂ (Φ₁ x) = x
      rw [hΦ₁ x fun h => hx (Or.inl h), hΦ₂ x fun h => hx (Or.inr h)]
    · rcases eq_or_ne l k with rfl | hl
      · simpa [c, hk] using hk₂
      · simpa [c, hl] using hl₂ l hl

end DiscEmbedding
