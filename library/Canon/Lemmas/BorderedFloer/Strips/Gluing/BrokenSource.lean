/-
Late curves near a broken curve live on the two levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenHeights
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLevel

/-!
# The sources of curves near a broken curve

Let translates of late embedded curves converge about two centres that drift apart to two embedded
curves that meet at a generator, with values near its crossings in between, and let their Euler
characteristic be that of the glued source.  Then for parameters tending to zero their sources
consist of the part of the first level below three quarters of the neck and that of the second
above one quarter, matched over the neck, their projections to the strip being the deformed
projections moved to the centres, and their values converge uniformly on both parts.

## Main results

* `BorderedFloer.Strips.exists_brokenSource`: **the broken source**.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

/-- Values converging on parts of a compact source converge uniformly on them. -/
theorem eventually_forall_mem_of_tendsto {X S : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace S] {Y : ℕ → Type*} {u : X → S} (hu : Continuous u) {A : ℕ → Set X}
    {f : ∀ n, X → Y n} {g : ∀ n, Y n → S}
    (h : ∀ p, Tendsto (fun a : ℕ × X => g a.1 (f a.1 a.2))
      (atTop ×ˢ 𝓝 p ⊓ 𝓟 {a : ℕ × X | a.2 ∈ A a.1}) (𝓝 (u p)))
    {W : Set (S × S)} (hW : IsOpen W) (hd : ∀ a, (a, a) ∈ W) :
    ∀ᶠ n in atTop, ∀ p ∈ A n, (u p, g n (f n p)) ∈ W := by
  suffices hall : ∀ᶠ n in atTop, ∀ p ∈ (univ : Set X), p ∈ A n → (u p, g n (f n p)) ∈ W from
    hall.mono fun n hn p hp => hn p (mem_univ p) hp
  refine isCompact_univ.induction_on
    (p := fun s => ∀ᶠ n in atTop, ∀ p ∈ s, p ∈ A n → (u p, g n (f n p)) ∈ W)
    (.of_forall fun n p hp => hp.elim) (fun s t hst h' => h'.mono fun n hn p hp => hn p (hst hp))
    (fun s t hs ht => (hs.and ht).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p _ => ?_
  obtain ⟨B, C, hB, hC, hpB, hpC, hBC⟩ := isOpen_prod_iff.1 hW _ _ (hd (u p))
  have h1 := (eventually_inf_principal.1 ((h p).eventually (hC.mem_nhds hpC))).and
    (tendsto_snd.eventually (hu.continuousAt.eventually (hB.mem_nhds hpB)))
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
  exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn a ha haA =>
    hBC (mk_mem_prod (hab hn ha).2 ((hab hn ha).1 haA))⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X₁ : Type} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 2) X₁]
  {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y z : H.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm₁ Pp₁ E₁ : Set X₁} {u₁ : X₁ → H.Surface} {v₁ : X₁ → ℂ}
  {Pm₂ Pp₂ E₂ : Set X₂} {u₂ : X₂ → H.Surface} {v₂ : X₂ → ℂ}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {c₁ c₂ : ℕ → ℝ}
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The sheets of one level at its heights, from lifts at its branch discs and the absence of
other branching. -/
theorem IsEmbeddedApproximationOn.exists_sheets {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x' y' : H.Generator} {O : Set ℂ}
    {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {ι : Type*} [Fintype ι] {D : DeformationData v ι (Fin ρs.length)} {vm : ∀ n, Xn n → ℂ}
    (hA : IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vm)
    (hO : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → toDisc c ∈ O)
    {t : Fin ρs.length → ℝ} (ht : StrictMono t) (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l)
    (hfulln : ∀ σ > 0, ∀ C : ℝ, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → |c.im| ≤ C →
      (∀ i, σ ≤ ‖c - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vm n q = c}.ncard = H.genus) :
    ∃ (R : ℝ) (S : Fin ρs.length → Fin H.genus → ℂ → X)
      (Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n),
      (0 < R ∧ R ≤ 1 ∧ R < 2 ∧ ∀ l, R ≤ (D.bump l).rIn) ∧
      (∀ l i, East.IsSheet Pm Pp v (t l) R (S l i)) ∧
      (∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S l i ζ) ∧
      (∀ q ∈ E, ∃ l i, S l i 0 = q) ∧
      (∀ᶠ n in atTop, ∀ l, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vm n) (t l) R (Sn n l i)) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n l i ζ) ∧
      ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ))) :=
  hA.exists_levelSheets hO ht hcentre hEt two_pos
    (fun _ q hq _ p hf hu => by
      have := hA.borderedRiemannSurface
      have := hA.compactSpace
      exact (eq_of_completion_eq hA.embedded hu.symm hf.symm fun h => hq (.inr h)).symm) hfulln

/-- **The broken source.** -/
theorem exists_brokenSource
    (hA₁ : IsEmbeddedApproximationOn H (closedBall 0 1 \ {-1}) J Jn x z ρs₁ x y (ρs₁ ++ ρs₂)
      Pm₁ Pp₁ E₁ u₁ v₁ w₁ Pmn Ppn En un fun n q => vn n q - c₁ n * Complex.I)
    (hA₂ : IsEmbeddedApproximationOn H (closedBall 0 1 \ {1}) J Jn z y ρs₂ x y (ρs₁ ++ ρs₂)
      Pm₂ Pp₂ E₂ u₂ v₂ w₂ Pmn Ppn En un fun n q => vn n q - c₂ n * Complex.I)
    (hapart : Tendsto (fun n => c₂ n - c₁ n) atTop atTop)
    (hgap : ∀ O : H.Surface → Set H.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) → ∃ R : ℝ, ∀ᶠ n in atTop,
      ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c₁ n + R ≤ c.im → c.im ≤ c₂ n - R →
        ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hχ : ∀ᶠ n in atTop, AlgebraicTopology.eulerCharacteristic (Xn n) =
      AlgebraicTopology.eulerCharacteristic X₁ + AlgebraicTopology.eulerCharacteristic X₂ - H.genus)
    {D₁ : DeformationData v₁ ι₁ (Fin ρs₁.length)} (hord₁ : ∀ i, 2 ≤ D₁.order i)
    {t₁ : Fin ρs₁.length → ℝ} (ht₁ : StrictMono t₁)
    (hcentre₁ : ∀ l, D₁.centre l = 1 + t₁ l * Complex.I)
    (hsep₁ : Pairwise fun l l' => Disjoint (closedBall (D₁.centre l) (D₁.bump l).rOut)
      (closedBall (D₁.centre l') (D₁.bump l').rOut))
    (hEt₁ : ∀ q ∈ E₁, ∃ l, v₁ q = D₁.centre l)
    {D₂ : DeformationData v₂ ι₂ (Fin ρs₂.length)} (hord₂ : ∀ i, 2 ≤ D₂.order i)
    {t₂ : Fin ρs₂.length → ℝ} (ht₂ : StrictMono t₂)
    (hcentre₂ : ∀ l, D₂.centre l = 1 + t₂ l * Complex.I)
    (hsep₂ : Pairwise fun l l' => Disjoint (closedBall (D₂.centre l) (D₂.bump l).rOut)
      (closedBall (D₂.centre l') (D₂.bump l').rOut))
    (hEt₂ : ∀ q ∈ E₂, ∃ l, v₂ q = D₂.centre l) :
    ∃ (b₁ : ℕ → D₁.Parameter) (b₂ : ℕ → D₂.Parameter) (Φ₁ : ∀ n, X₁ → Xn n)
      (Φ₂ : ∀ n, X₂ → Xn n),
      Tendsto b₁ atTop (𝓝 0) ∧ Tendsto b₂ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        let L := D₁.lowerPart (b₁ n) Pm₁ Pp₁ (3 / 2 * ((c₂ n - c₁ n) / 2))
        let U := D₂.upperPart (b₂ n) Pm₂ Pp₂ (-(3 / 2 * ((c₂ n - c₁ n) / 2)))
        (ContinuousOn (Φ₁ n) L ∧ InjOn (Φ₁ n) L) ∧ (ContinuousOn (Φ₂ n) U ∧ InjOn (Φ₂ n) U) ∧
        E₁ ⊆ L ∧ E₂ ⊆ U ∧
        Φ₁ n '' Pm₁ = Pmn n ∧ Φ₂ n '' Pp₂ = Ppn n ∧ Φ₁ n '' E₁ ∪ Φ₂ n '' E₂ = En n ∧
        (∀ r ∈ L, (Φ₁ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X₁) ∧
          (r ∉ Pm₁ → Φ₁ n r ∉ Pmn n ∪ Ppn n ∧
            vn n (Φ₁ n r) = D₁.deform (b₁ n) r + c₁ n * Complex.I)) ∧
        (∀ r ∈ U, (Φ₂ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X₂) ∧
          (r ∉ Pp₂ → Φ₂ n r ∉ Pmn n ∪ Ppn n ∧
            vn n (Φ₂ n r) = D₂.deform (b₂ n) r + c₂ n * Complex.I)) ∧
        Φ₁ n '' L ∪ Φ₂ n '' U = univ) ∧
      (∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ a, (a, a) ∈ W) → ∀ᶠ n in atTop,
        (∀ r ∈ D₁.lowerPart (b₁ n) Pm₁ Pp₁ (3 / 2 * ((c₂ n - c₁ n) / 2)),
          (u₁ r, un n (Φ₁ n r)) ∈ W) ∧
        ∀ r ∈ D₂.upperPart (b₂ n) Pm₂ Pp₂ (-(3 / 2 * ((c₂ n - c₁ n) / 2))),
          (u₂ r, un n (Φ₂ n r)) ∈ W) ∧
      ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' → ∃ N ∈ 𝓝 q, ∃ N' ∈ 𝓝 q', ∀ᶠ n in atTop,
        ∀ r ∈ N ∩ D₁.lowerPart (b₁ n) Pm₁ Pp₁ (3 / 2 * ((c₂ n - c₁ n) / 2)),
        ∀ r' ∈ N' ∩ D₂.upperPart (b₂ n) Pm₂ Pp₂ (-(3 / 2 * ((c₂ n - c₁ n) / 2))),
          D₁.deform (b₁ n) r + c₁ n * Complex.I = D₂.deform (b₂ n) r' + c₂ n * Complex.I →
            Φ₁ n r = Φ₂ n r' := by
  classical
  have := hA₁.borderedRiemannSurface
  have := hA₁.compactSpace
  have := hA₂.borderedRiemannSurface
  have := hA₂.compactSpace
  have := fun n => (hA₁.curves n).source.1
  have := fun n => (hA₁.curves n).source.2
  have hO₁ : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → toDisc c ∈ closedBall (0 : ℂ) 1 \ {-1} := fun c hc =>
    ⟨mem_closedBall_zero_iff.2 (norm_toDisc_le hc), (toDisc_ne hc).2⟩
  have hO₂ : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → toDisc c ∈ closedBall (0 : ℂ) 1 \ {1} := fun c hc =>
    ⟨mem_closedBall_zero_iff.2 (norm_toDisc_le hc), (toDisc_ne hc).1⟩
  have habs : Tendsto (fun n => |c₂ n - c₁ n|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp hapart
  -- the branch discs and the absence of other branching
  obtain ⟨r₁, bb₁, Ψb₁, hr₁, hbb₁, hΨb₁, hlimb₁⟩ := hA₁.exists_branchLifts (D := D₁)
    (fun c hc => hO₁ c (Ioo_subset_Icc_self hc)) hJ hJn hord₁
  obtain ⟨r₂, bb₂, Ψb₂, hr₂, hbb₂, hΨb₂, hlimb₂⟩ := hA₂.exists_branchLifts (D := D₂)
    (fun c hc => hO₂ c (Ioo_subset_Icc_self hc)) hJ hJn hord₂
  have hT₁ := fun σ (hσ : σ > 0) =>
    hA₁.eventually_exists_ramified D₁ (fun i => (hr₁ i).1) hbb₁ hΨb₁ hlimb₁ hσ
  have hT₂ := fun σ (hσ : σ > 0) =>
    hA₂.eventually_exists_ramified D₂ (fun i => (hr₂ i).1) hbb₂ hΨb₂ hlimb₂ hσ
  have hfull₁ := eventually_unbranched_pair hA₁.curve hA₂.curve hA₁.curves D₁ D₂ habs hχ hT₁ hT₂
  have hfull₂ := eventually_unbranched_pair hA₂.curve hA₁.curve hA₂.curves D₂ D₁
    (habs.congr fun n => abs_sub_comm _ _) (hχ.mono fun n hn => hn.trans (by ring)) hT₂ hT₁
  -- the sheets and the heights
  obtain ⟨R₁, S₁, Sn₁, ⟨hR₁, hR1₁, -, hRb₁⟩, hS₁, hSi₁, hES₁, hSn₁, hlim₁⟩ :=
    hA₁.exists_sheets hO₁ ht₁ hcentre₁ hEt₁ hfull₁
  obtain ⟨R₂, S₂, Sn₂, ⟨hR₂, hR1₂, -, hRb₂⟩, hS₂, hSi₂, hES₂, hSn₂, hlim₂⟩ :=
    hA₂.exists_sheets hO₂ ht₂ hcentre₂ hEt₂ hfull₂
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hEn⟩ := exists_pairHeights hA₁.toIsApproximationOn
    hA₂.toIsApproximationOn habs hV hJ hJ hA₁.embedded.nonempty_chords
    hA₂.embedded.nonempty_chords ht₁ ht₂ hR₁ hR1₁ hR₂ hR1₂ hS₁ hES₁ hS₂ hES₂ hSn₁ hSn₂ hlim₁ hlim₂
  set b₁ : ℕ → D₁.Parameter := fun n => (bb₁ n, δ₁ n)
  set b₂ : ℕ → D₂.Parameter := fun n => (bb₂ n, δ₂ n)
  have hb₁ : Tendsto b₁ atTop (𝓝 0) := hbb₁.prodMk_nhds hδ₁
  have hb₂ : Tendsto b₂ atTop (𝓝 0) := hbb₂.prodMk_nhds hδ₂
  set h : ℕ → ℝ := fun n => 3 / 2 * ((c₂ n - c₁ n) / 2)
  have hh : ∀ R : ℝ, ∀ᶠ n in atTop, R ≤ h n ∧ h n + R ≤ c₂ n - c₁ n := fun R => by
    filter_upwards [hapart.eventually (eventually_ge_atTop (4 * |R|))] with n hn
    simp only [h]
    exact ⟨by linarith [le_abs_self R, abs_nonneg R], by linarith [le_abs_self R, abs_nonneg R]⟩
  set L : ℕ → Set X₁ := fun n => D₁.lowerPart (b₁ n) Pm₁ Pp₁ (h n)
  set U : ℕ → Set X₂ := fun n => D₂.upperPart (b₂ n) Pm₂ Pp₂ (-h n)
  -- the windows over the neck
  have hneck : ∀ (e : ℕ → ℝ) (Q : ℝ → ℕ → ℂ → Prop),
      (∀ R, ∀ᶠ n in atTop, ∀ c, Q R n c → c₁ n + R ≤ c.im + e n ∧ c.im + e n ≤ c₂ n - R) →
      ∀ O : H.Surface → Set H.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) → ∃ R, ∀ᶠ n in atTop,
        ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → Q R n c →
          ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q - e n * Complex.I = c ∧ un n q ∈ O a :=
    fun e Q hQ O hO => by
    obtain ⟨R, hR⟩ := hgap O hO
    refine ⟨R, ?_⟩
    filter_upwards [hR, hQ R] with n hn hQn c hc hcQ a ha
    obtain ⟨q, h1, h2, h3⟩ := hn (c + e n * Complex.I) (by simpa using hc)
      (by simpa using (hQn c hcQ).1) (by simpa using (hQn c hcQ).2) a ha
    exact ⟨q, h1, by rw [h2, add_sub_cancel_right], h3⟩
  have hneck₁ := hneck c₁ (fun R n c => R ≤ c.im ∧ c.im ≤ h n) fun R =>
    (hh R).mono fun n hn c hc => ⟨by linarith [hc.1], by linarith [hc.2, hn.2]⟩
  have hneck₂ := hneck c₂ (fun R n c => -h n ≤ c.im ∧ c.im ≤ -R) fun R =>
    (hh R).mono fun n hn c hc => ⟨by linarith [hc.1, hn.2], by linarith [hc.2]⟩
  -- the maps of the levels
  obtain ⟨Φ₁, hΦ₁, hval₁⟩ := hA₁.exists_levelMap hcentre₁ hsep₁ hR₁ hRb₁ hS₁ hSi₁ hES₁ hSn₁ hlim₁
    hr₁ hbb₁ hδ₁ hΨb₁ hlimb₁ (A := L)
    ((hb₁.eventually (D₁.eventually_isClosed_parts hA₁.isStripMap)).mono fun n hn => (hn (h n)).1)
    fun r₀ hr₀ N hN => by
      have hr₀P : r₀ ∈ Pp₁ := hA₁.isStripMap.completion_eq_neg_one_iff.1 (by_contra fun hne =>
        hr₀ ⟨mem_closedBall_zero_iff.2 (hA₁.isStripMap.isDiscMap.norm_le r₀), hne⟩)
      have ha₀ : u₁ r₀ ∈ z.1 := hA₁.curve.asymptotic.2.2 ▸ mem_image_of_mem u₁ hr₀P
      refine exists_nhds_existsUnique_at_end D₁ (vn := fun n q => vn n q - c₁ n * Complex.I)
        hA₁.curves (b := b₁) (Q := fun R n c => R ≤ c.im ∧ c.im ≤ h n) hneck₁ (A := L) ha₀
        (fun R => ?_) hN
      filter_upwards [D₁.eventually_le_im_deform hA₁.isStripMap (hb₁.comp tendsto_fst) hr₀P
        tendsto_snd R, tendsto_fst.eventually (hb₁.eventually
          (D₁.eventually_re_deform_mem hA₁.isStripMap))] with a ha hre haA
      have hA' := haA.resolve_left ha.1
      have hP : a.2 ∉ Pm₁ ∪ Pp₁ := fun h => h.elim ha.1 hA'.1
      exact ⟨hP, hre _ hP, ha.2 hA'.1, hA'.2⟩
  obtain ⟨Φ₂, hΦ₂, hval₂⟩ := hA₂.exists_levelMap hcentre₂ hsep₂ hR₂ hRb₂ hS₂ hSi₂ hES₂ hSn₂ hlim₂
    hr₂ hbb₂ hδ₂ hΨb₂ hlimb₂ (A := U)
    ((hb₂.eventually (D₂.eventually_isClosed_parts hA₂.isStripMap)).mono fun n hn =>
      (hn (-h n)).2)
    fun r₀ hr₀ N hN => by
      have hr₀P : r₀ ∈ Pm₂ := hA₂.isStripMap.completion_eq_one_iff.1 (by_contra fun hne =>
        hr₀ ⟨mem_closedBall_zero_iff.2 (hA₂.isStripMap.isDiscMap.norm_le r₀), hne⟩)
      have ha₀ : u₂ r₀ ∈ z.1 := hA₂.curve.asymptotic.1.2 ▸ mem_image_of_mem u₂ hr₀P
      refine exists_nhds_existsUnique_at_end D₂ (vn := fun n q => vn n q - c₂ n * Complex.I)
        hA₂.curves (b := b₂) (Q := fun R n c => -h n ≤ c.im ∧ c.im ≤ -R) hneck₂ (A := U) ha₀
        (fun R => ?_) hN
      filter_upwards [D₂.eventually_im_deform_le hA₂.isStripMap (hb₂.comp tendsto_fst) hr₀P
        tendsto_snd (-R), tendsto_fst.eventually (hb₂.eventually
          (D₂.eventually_re_deform_mem hA₂.isStripMap))] with a ha hre haA
      have hA' := haA.resolve_left ha.1
      have hP : a.2 ∉ Pm₂ ∪ Pp₂ := fun h => h.elim hA'.1 ha.1
      exact ⟨hP, hre _ hP, hA'.2, ha.2 hA'.1⟩
  refine ⟨b₁, b₂, Φ₁, Φ₂, hb₁, hb₂, ?_, fun W hW hd => ?_, ?_⟩
  rotate_left
  · exact (eventually_forall_mem_of_tendsto hA₁.curve.continuous.1 hval₁ hW hd).and
      (eventually_forall_mem_of_tendsto hA₂.curve.continuous.1 hval₂ hW hd)
  · -- matched over the neck
    intro q hq q' hq' hu
    obtain ⟨O, hO, hOd⟩ := (CurvePunctures.finite_generator z).t2_separation
    obtain ⟨R, hR⟩ := hneck₁ O fun a _ => (hO a).2.mem_nhds (hO a).1
    have ha : u₁ q ∈ z.1 := hA₁.curve.asymptotic.2.2 ▸ mem_image_of_mem u₁ hq
    have h1 := (eventually_inf_principal.1 ((hval₁ q).eventually
      ((hO (u₁ q)).2.mem_nhds (hO (u₁ q)).1))).and (D₁.eventually_le_im_deform hA₁.isStripMap
        (hb₁.comp tendsto_fst) hq (tendsto_snd (f := (atTop : Filter ℕ))) R)
    have h2 := (eventually_inf_principal.1 ((hval₂ q').eventually
      ((hO (u₁ q)).2.mem_nhds (hu ▸ (hO (u₁ q)).1)))).and (D₂.eventually_im_deform_le
        hA₂.isStripMap (hb₂.comp tendsto_fst) hq' (tendsto_snd (f := (atTop : Filter ℕ))) (-R))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
    obtain ⟨pa', hpa', pb', hpb', hab'⟩ := eventually_prod_iff.1 h2
    refine ⟨{r | pb r}, hpb, {r | pb' r}, hpb', ?_⟩
    filter_upwards [hpa, hpa', hR, hΦ₁, hΦ₂,
      hb₁.eventually (D₁.eventually_re_deform_mem hA₁.isStripMap)]
      with n hn hn' hex ⟨_, _, hp₁, _⟩ ⟨_, _, hp₂, _⟩ hre r ⟨hr, hrL⟩ r' ⟨hr', hrU⟩ he
    obtain ⟨hv1, hm1, hi1⟩ := hab hn hr
    obtain ⟨hv2, hm2, hi2⟩ := hab' hn' hr'
    have hLr := hrL.resolve_left hm1
    have hUr := hrU.resolve_left hm2
    have hP : r ∉ Pm₁ ∪ Pp₁ := fun h => h.elim hm1 hLr.1
    have hP' : r' ∉ Pm₂ ∪ Pp₂ := fun h => h.elim hUr.1 hm2
    obtain ⟨hn1, hv1'⟩ := (hp₁ r hrL).2.2.1 hP
    obtain ⟨hn2, hv2'⟩ := (hp₂ r' hrU).2.2.1 hP'
    have hwin : R ≤ (D₁.deform (b₁ n) r).im ∧ (D₁.deform (b₁ n) r).im ≤ h n := ⟨hi1 hLr.1, hLr.2⟩
    have huniq := (hA₁.curves n).existsUnique_over_crossing
      (fun a ha b hb hne => hOd ha hb hne) (hre _ hP) (hex _ (hre _ hP) hwin) _ ha
    have hfib := fun p => Set.ext_iff.1
      ((hA₁.curves n).isStripMap.completion_fibre (hre _ hP)) p
    refine huniq.unique ⟨(hfib _).2 ⟨hn1, hv1'⟩, hv1 hrL⟩ ⟨(hfib _).2 ⟨hn2, ?_⟩, hv2 hrU⟩
    show vn n (Φ₂ n r') - c₁ n * Complex.I = D₁.deform (b₁ n) r
    linear_combination hv2' - he
  -- what holds late
  have hfinE : E₁.Finite ∧ E₂.Finite := ⟨hA₁.curve.punctures.1.subset subset_union_right,
    hA₂.curve.punctures.1.subset subset_union_right⟩
  have hdE₁ : ∀ q ∈ E₁, q ∉ Pm₁ ∪ Pp₁ := fun q hq h =>
    disjoint_left.1 hA₁.curve.punctures.2.2.2 h hq
  have hdE₂ : ∀ q ∈ E₂, q ∉ Pm₂ ∪ Pp₂ := fun q hq h =>
    disjoint_left.1 hA₂.curve.punctures.2.2.2 h hq
  have hE₁ : ∀ᶠ n in atTop, E₁ ⊆ L n :=
    (hfinE.1.eventually_all (l := atTop) (p := fun q n => q ∈ L n)).2 fun q hq => by
      filter_upwards [D₁.eventually_abs_im_deform_le hA₁.isStripMap hb₁ (hdE₁ q hq),
        hh (|(v₁ q).im| + 1)] with n hn hhn
      exact .inr ⟨fun h' => hdE₁ q hq (.inr h'), ((abs_le.1 hn).2).trans hhn.1⟩
  have hE₂ : ∀ᶠ n in atTop, E₂ ⊆ U n :=
    (hfinE.2.eventually_all (l := atTop) (p := fun q n => q ∈ U n)).2 fun q hq => by
      filter_upwards [D₂.eventually_abs_im_deform_le hA₂.isStripMap hb₂ (hdE₂ q hq),
        hh (|(v₂ q).im| + 1)] with n hn hhn
      exact .inr ⟨fun h' => hdE₂ q hq (.inl h'), (neg_le_neg hhn.1).trans (abs_le.1 hn).1⟩
  filter_upwards [hΦ₁, hΦ₂, hE₁, hE₂, hEn,
    hb₁.eventually (D₁.eventually_continuous_completion_deform hA₁.isStripMap),
    hb₂.eventually (D₂.eventually_continuous_completion_deform hA₂.isStripMap),
    hb₁.eventually (D₁.eventually_isClosed_parts hA₁.isStripMap),
    hb₂.eventually (D₂.eventually_isClosed_parts hA₂.isStripMap),
    hapart.eventually (eventually_gt_atTop 0)]
    with n ⟨hc₁, hi₁, hp₁, hS0₁⟩ ⟨hc₂, hi₂, hp₂, hS0₂⟩ hEL hEU hn ⟨_, B₁, hB₁, hBd₁⟩
      ⟨_, B₂, hB₂, hBd₂⟩ hcl₁ hcl₂ hpos
  have hg₁ : Pm₁.ncard = H.genus := by
    rw [← hA₁.curve.asymptotic.1.1.ncard_image, hA₁.curve.asymptotic.1.2,
      CurveProjection.ncard_generator]
  have hg₂ : Pm₂.ncard = H.genus := by
    rw [← hA₂.curve.asymptotic.1.1.ncard_image, hA₂.curve.asymptotic.1.2,
      CurveProjection.ncard_generator]
  have hgn : (Pmn n).ncard = H.genus ∧ (Ppn n).ncard = H.genus := by
    constructor
    · rw [← (hA₁.curves n).asymptotic.1.1.ncard_image, (hA₁.curves n).asymptotic.1.2,
        CurveProjection.ncard_generator]
    · rw [← (hA₁.curves n).asymptotic.2.1.ncard_image, (hA₁.curves n).asymptotic.2.2,
        CurveProjection.ncard_generator]
  have hnm : ∀ r ∈ L n, r ∉ Pm₁ → r ∉ Pm₁ ∪ Pp₁ := fun r hr hm h =>
    h.elim hm (hr.resolve_left hm).1
  have hnp : ∀ r ∈ U n, r ∉ Pp₂ → r ∉ Pm₂ ∪ Pp₂ := fun r hr hm h =>
    h.elim (hr.resolve_left hm).1 hm
  have hmn : (Pmn n).Finite ∧ (Ppn n).Finite :=
    ⟨(hA₁.curves n).isStripMap.finite.subset subset_union_left,
      (hA₁.curves n).isStripMap.finite.subset subset_union_right⟩
  have hPm : Φ₁ n '' Pm₁ = Pmn n := by
    have hsub : Pm₁ ⊆ L n := fun r hr => .inl hr
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun r hr => (hp₁ r (hsub hr)).1.2 hr) ?_
      hmn.1
    rw [(hi₁.mono hsub).ncard_image, hg₁, hgn.1]
  have hPp : Φ₂ n '' Pp₂ = Ppn n := by
    have hsub : Pp₂ ⊆ U n := fun r hr => .inl hr
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun r hr => (hp₂ r (hsub hr)).2.1.2 hr) ?_
      hmn.2
    rw [(hi₂.mono hsub).ncard_image, ← hA₂.curve.asymptotic.2.1.ncard_image,
      hA₂.curve.asymptotic.2.2, CurveProjection.ncard_generator, hgn.2]
  refine ⟨⟨hc₁, hi₁⟩, ⟨hc₂, hi₂⟩, hEL, hEU, hPm, hPp, ?_, fun r hr => ⟨(hp₁ r hr).2.2.2,
    fun hm => ⟨((hp₁ r hr).2.2.1 (hnm r hr hm)).1,
      sub_eq_iff_eq_add.1 ((hp₁ r hr).2.2.1 (hnm r hr hm)).2⟩⟩,
    fun r hr => ⟨(hp₂ r hr).2.2.2, fun hm => ⟨((hp₂ r hr).2.2.1 (hnp r hr hm)).1,
      sub_eq_iff_eq_add.1 ((hp₂ r hr).2.2.1 (hnp r hr hm)).2⟩⟩, ?_⟩
  · ext q
    rw [hn q]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨l, i, rfl⟩ := hES₁ p hp
        exact .inl ⟨l, i, hp, (hS0₁ l i hp).symm⟩
      · obtain ⟨l, i, rfl⟩ := hES₂ p hp
        exact .inr ⟨l, i, hp, (hS0₂ l i hp).symm⟩
    · rintro (⟨l, i, hp, rfl⟩ | ⟨l, i, hp, rfl⟩)
      · exact .inl ⟨_, hp, hS0₁ l i hp⟩
      · exact .inr ⟨_, hp, hS0₂ l i hp⟩
  · refine eq_univ_of_forall fun q => ?_
    by_cases hm : q ∈ Pmn n
    · obtain ⟨r, hr, rfl⟩ := hPm.ge hm
      exact .inl ⟨r, .inl hr, rfl⟩
    by_cases hp : q ∈ Ppn n
    · obtain ⟨r, hr, rfl⟩ := hPp.ge hp
      exact .inr ⟨r, .inl hr, rfl⟩
    have hq : q ∉ Pmn n ∪ Ppn n := fun h => h.elim hm hp
    rcases lt_or_ge ((vn n q).im - c₁ n) (h n) with hlo | hhi
    · refine .inl (subset_image_of_lift (hA₁.curves n) hB₁
        (fun c hc hcB => (hBd₁ c hc hcB).trans hg₁)
        (hcl₁ (h n)).1 hc₁ hi₁ (fun r hr h => (hp₁ r hr).2.2.1 h) isOpen_Iio
        (fun r hr hlt => .inr ⟨fun h => hr (.inr h), le_of_lt hlt⟩) ⟨hq, ?_⟩)
      simpa using hlo
    · refine .inr (subset_image_of_lift (hA₂.curves n) hB₂
        (fun c hc hcB => (hBd₂ c hc hcB).trans hg₂)
        (hcl₂ (-h n)).2 hc₂ hi₂ (fun r hr h => (hp₂ r hr).2.2.1 h) isOpen_Ioi
        (fun r hr hlt => .inr ⟨fun h => hr (.inl h), le_of_lt hlt⟩) ⟨hq, ?_⟩)
      simp only [h] at hhi ⊢
      simp only [mem_Ioi, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith

end BorderedFloer.Strips
