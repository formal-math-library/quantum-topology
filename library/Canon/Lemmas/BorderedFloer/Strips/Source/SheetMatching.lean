/-
Sheets of nearby curves over a half disc on the edge match those of the curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation

/-!
# Matching sheets over a half disc

Over a half disc at the edge where late nearby curves are unbranched their sheets are numbered as
those of the curve, so that their values converge.  Off the puncture the number is fixed by the
value, and a connected set carries it along; the sheets that go to the puncture at the centre are
the ones left over there.

## Main results

* `BorderedFloer.Strips.IsApproximationOn.exists_matched_sheets`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- The upper half disc without its centre is connected. -/
theorem isPreconnected_halfDisc_diff (R : ℝ) :
    IsPreconnected ((ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0}) := by
  have h : (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioo 0 R ×ˢ Icc 0 π) := by
    ext z
    constructor
    · rintro ⟨⟨hz, hzi⟩, hz0⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩,
        Complex.arg_nonneg_iff.2 hzi, Complex.arg_le_pi z⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [abs_of_pos hr.1, hr.2, Complex.norm_exp_ofReal_mul_I]
      · show 0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im
        simp [Complex.exp_ofReal_mul_I_im,
          mul_nonneg hr.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
      · simp [hr.1.ne', Complex.exp_ne_zero]
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_Icc).image _ (by fun_prop)

/-- If open sets cover a preconnected set, no two of them meeting on it, one of them contains
it. -/
theorem exists_subset_of_isPreconnected {α β : Type*} [TopologicalSpace α] [Finite β] {W : Set α}
    (hW : IsPreconnected W) (hne : W.Nonempty) {U : β → Set α}
    (hU : ∀ j, ∀ z ∈ W, z ∈ U j → U j ∈ 𝓝[W] z) (hcov : ∀ z ∈ W, ∃! j, z ∈ U j) :
    ∃ j, W ⊆ U j := by
  classical
  have : Nonempty β := ⟨(hcov _ hne.some_mem).exists.choose⟩
  set f : α → β := fun z => if h : ∃ j, z ∈ U j then h.choose else Classical.arbitrary β
  have hf : ∀ z ∈ W, z ∈ U (f z) := fun z hz => by
    simp only [f, dif_pos (hcov z hz).exists]
    exact (hcov z hz).exists.choose_spec
  let : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  have hc : ContinuousOn f W := fun z hz => by
    rw [ContinuousWithinAt, nhds_discrete β]
    refine tendsto_pure.2 ?_
    filter_upwards [hU _ z hz (hf z hz), self_mem_nhdsWithin] with a ha haW
    exact (hcov a haW).unique (hf a haW) ha
  refine ⟨f hne.some, fun z hz => ?_⟩
  rw [← hW.constant hc hz hne.some_mem]
  exact hf z hz

namespace IsApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The matched sheets.** -/
theorem exists_matched_sheets
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) {t R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      StripCover.toDisc (East.eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, East.IsSheet Pm Pp v t R (S i))
    (hSi : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ)
    (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
      v q = East.eastPoint t ζ → ∃ i, S i ζ = q)
    (hSE : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ i, S i ζ ∈ E → ζ = 0)
    (hsep : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ i, S i ζ ∉ E → ∀ q,
      StripCover.completion v Pm Pp q = StripCover.completion v Pm Pp (S i ζ) →
        u q = u (S i ζ) → q = S i ζ)
    (hfull : ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint t ζ}.ncard = H.genus) :
    ∃ Sn : ∀ n, Fin H.genus → ℂ → Xn n,
      (∀ᶠ n in atTop, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) t R (Sn n i)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n i ζ) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pmn n ∪ Ppn n →
          vn n q = East.eastPoint t ζ → ∃ i, Sn n i ζ = q) ∧
      ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i ζ))) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hsc := hA.curve
  have hscn := hA.curves
  have hre : ∀ ζ ∈ Dsc, (East.eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    East.eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2
  -- some numbering of the sheets of the late curves
  set Pr : ∀ n, (Fin H.genus → ℂ → Xn n) → Prop := fun n T =>
    (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) t R (T i)) ∧
      (∀ ζ ∈ Dsc, Function.Injective fun i => T i ζ) ∧
      ∀ ζ ∈ Dsc, ∀ q, q ∉ Pmn n ∪ Ppn n → vn n q = East.eastPoint t ζ → ∃ i, T i ζ = q
  have hne : ∀ n, Fin H.genus → Nonempty (Xn n) := fun n i => by
    have h1 : (Pmn n).ncard = H.genus := by
      rw [← (hscn n).asymptotic.1.1.ncard_image, (hscn n).asymptotic.1.2,
        CurveProjection.ncard_generator]
    exact ⟨(nonempty_of_ncard_ne_zero (s := Pmn n) (by have := i.2; omega)).some⟩
  set T : ∀ n, Fin H.genus → ℂ → Xn n := fun n i ζ =>
    have := hne n i
    if h : ∃ T, Pr n T then h.choose i ζ else Classical.arbitrary _
  have hT : ∀ᶠ n in atTop, Pr n (T n) := by
    filter_upwards [hfull] with n hn
    have hex : ∃ T, Pr n T := East.exists_sheets (hscn n).toIsCurveData hR hR1 hn
    have : T n = hex.choose := funext fun i => funext fun ζ => by simp only [T, dif_pos hex]
    rw [this]
    exact hex.choose_spec
  -- one entry near a value off the puncture
  have huniq : ∀ i, ∀ ζ ∈ Dsc, S i ζ ∉ E → ∀ N ∈ 𝓝 (u (S i ζ)), ∃ N' ⊆ N, IsOpen N' ∧
      u (S i ζ) ∈ N' ∧ ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] ζ,
        ∃! j, un a.1 (T a.1 j a.2) ∈ N' := by
    intro i ζ hζ hE N hN
    obtain ⟨hP, hv⟩ := (hS i).lifts ζ hζ
    have hsimple : DiscBranchedCover.IsSimplePoint (StripCover.completion v Pm Pp) (S i ζ) := by
      refine ⟨S i '' Dsc ∩ (Pm ∪ Pp)ᶜ, inter_mem ?_
        (hA.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hP), ?_⟩
      · have := (hS i).image_mem_nhds hsc.toIsCurveData hζ (univ_mem (f := 𝓝 ζ))
        rwa [univ_inter] at this
      · rintro _ ⟨⟨a, ha, rfl⟩, haP⟩ _ ⟨⟨b, hb, rfl⟩, hbP⟩ hab
        rw [StripCover.IsStripMap.completion_of_notMem haP,
          StripCover.IsStripMap.completion_of_notMem hbP] at hab
        have h1 := StripCover.toDisc_inj (hA.isStripMap.strip _ haP)
          (hA.isStripMap.strip _ hbP) hab
        rw [((hS i).lifts a ha).2, ((hS i).lifts b hb).2] at h1
        rw [East.eastPoint_injective t h1]
    obtain ⟨N', hN', ho, hm, hev⟩ := hA.exists_nhds_existsUnique D (b := fun _ => 0)
      tendsto_const_nhds (by
        rw [StripCover.IsStripMap.completion_of_notMem hP, hv]
        exact hO ζ hζ) hsimple (hsep ζ hζ i hE) hN
    refine ⟨N', hN', ho, hm, ?_⟩
    have ht : Tendsto (fun a : ℕ × ℂ => (a.1, S i a.2)) (atTop ×ˢ 𝓝[Dsc] ζ)
        (atTop ×ˢ 𝓝 (S i ζ)) :=
      tendsto_fst.prodMk (((hS i).continuousOn ζ hζ).tendsto.comp tendsto_snd)
    filter_upwards [ht.eventually hev, tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ)),
      tendsto_fst.eventually hT] with a ha haD haT
    obtain ⟨haP, hav⟩ := (hS i).lifts a.2 haD
    have hiff : ∀ q, StripCover.completion (vn a.1) (Pmn a.1) (Ppn a.1) q =
        StripCover.completion (D.deform 0) Pm Pp (S i a.2) ↔
          q ∉ Pmn a.1 ∪ Ppn a.1 ∧ vn a.1 q = East.eastPoint t a.2 := fun q => by
      rw [DeformationData.deform_zero, StripCover.IsStripMap.completion_of_notMem haP, hav]
      exact Set.ext_iff.1 ((hscn a.1).isStripMap.completion_fibre (hre a.2 haD)) q
    obtain ⟨q, ⟨hq, hqN⟩, hqu⟩ := ha
    obtain ⟨hqP, hqv⟩ := (hiff q).1 hq
    obtain ⟨j, rfl⟩ := haT.2.2 a.2 haD q hqP hqv
    exact ⟨j, hqN, fun j' hj' => haT.2.1 a.2 haD
      (hqu _ ⟨(hiff _).2 ((haT.1 j').lifts a.2 haD), hj'⟩)⟩
  -- near each point the entry stays on one sheet
  have hcover : ∀ i, ∀ ζ ∈ Dsc, S i ζ ∉ E → ∀ N ∈ 𝓝 (u (S i ζ)), ∃ N' ⊆ N, IsOpen N' ∧
      ∃ W : Set ℂ, IsOpen W ∧ ζ ∈ W ∧ (∀ ζ' ∈ W ∩ Dsc, u (S i ζ') ∈ N') ∧
        ∀ᶠ n in atTop, ∃ j, ∀ ζ' ∈ W ∩ Dsc, ∀ j', un n (T n j' ζ') ∈ N' ↔ j' = j := by
    intro i ζ hζ hE N hN
    obtain ⟨N', hN', ho, hm, hev⟩ := huniq i ζ hζ hE N hN
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
    have hin : ∀ᶠ ζ' in 𝓝[Dsc] ζ, pb ζ' ∧ u (S i ζ') ∈ N' :=
      hpb.and (((hA.curve.continuous.1.comp_continuousOn (hS i).continuousOn) ζ hζ).eventually_mem
        (ho.mem_nhds hm))
    obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhdsWithin_iff.1 hin
    refine ⟨N', hN', ho, ball ζ d, isOpen_ball, mem_ball_self hd,
      fun ζ' hζ' => (hdsub hζ').2, ?_⟩
    have hpre : IsPreconnected (ball ζ d ∩ Dsc) :=
      ((convex_ball ζ d).inter ((convex_ball _ _).inter (convex_halfSpace_im_ge 0))).isPreconnected
    filter_upwards [hpa, hT] with n hn hTn
    have hcov : ∀ ζ' ∈ ball ζ d ∩ Dsc, ∃! j, un n (T n j ζ') ∈ N' := fun ζ' hζ' =>
      hab hn (hdsub hζ').1
    obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected hpre ⟨ζ, mem_ball_self hd, hζ⟩
      (U := fun j => {ζ' | un n (T n j ζ') ∈ N'}) (fun j ζ' hζ' hmem =>
        ((((hA.curves n).continuous.1.comp_continuousOn (hTn.1 j).continuousOn).mono
          inter_subset_right) ζ' hζ').eventually_mem (ho.mem_nhds hmem)) hcov
    exact ⟨j, fun ζ' hζ' j' => ⟨fun h => (hcov ζ' hζ').unique h (hj hζ'),
      fun h => h ▸ hj hζ'⟩⟩
  -- the numbering, fixed at one point inside
  set ζ₀ : ℂ := (R / 2 : ℝ) * Complex.I
  have hζ₀ : ζ₀ ∈ Dsc :=
    ⟨by simp [ζ₀, abs_of_pos hR, hR], show (0 : ℝ) ≤ ζ₀.im by simp [ζ₀]; linarith⟩
  have hζ₀0 : ζ₀ ≠ 0 := by simp [ζ₀, hR.ne']
  have hzne : ∀ ζ ∈ Dsc, ζ ≠ 0 → ∀ i, S i ζ ∉ E := fun ζ hζ h0 i hE => h0 (hSE ζ hζ i hE)
  have hdist : ∀ ζ ∈ Dsc, ∀ i l, i ≠ l → S i ζ ∉ E → u (S i ζ) ≠ u (S l ζ) :=
    fun ζ hζ i l hil hE hu => hil <| hSi ζ hζ <| (hsep ζ hζ i hE _ (by
      rw [StripCover.IsStripMap.completion_of_notMem ((hS i).lifts ζ hζ).1,
        StripCover.IsStripMap.completion_of_notMem ((hS l).lifts ζ hζ).1,
        ((hS i).lifts ζ hζ).2, ((hS l).lifts ζ hζ).2]) hu.symm).symm
  obtain ⟨O₀, hO₀, hO₀d⟩ := (finite_range fun i => u (S i ζ₀)).t2_separation
  choose N₀ hN₀sub hN₀o hN₀m hN₀ev using fun i =>
    huniq i ζ₀ hζ₀ (hzne ζ₀ hζ₀ hζ₀0 i) (O₀ (u (S i ζ₀))) ((hO₀ _).2.mem_nhds (hO₀ _).1)
  set π₀ : ℕ → Fin H.genus → Fin H.genus := fun n i =>
    if h : ∃ j, un n (T n j ζ₀) ∈ N₀ i then h.choose else i
  have hπ : ∀ᶠ n in atTop, Function.Bijective (π₀ n) ∧
      ∀ i j, un n (T n j ζ₀) ∈ N₀ i ↔ j = π₀ n i := by
    have hev : ∀ᶠ n in atTop, ∀ i, ∃! j, un n (T n j ζ₀) ∈ N₀ i := eventually_all.2 fun i => by
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hN₀ev i)
      exact hpa.mono fun n hn => hab hn (hpb.self_of_nhdsWithin hζ₀)
    filter_upwards [hev] with n hn
    have hspec : ∀ i, un n (T n (π₀ n i) ζ₀) ∈ N₀ i := fun i => by
      simp only [π₀, dif_pos (hn i).exists]
      exact (hn i).exists.choose_spec
    refine ⟨(Finite.injective_iff_bijective).1 fun i l h => ?_,
      fun i j => ⟨fun hj => (hn i).unique hj (hspec i), fun hj => hj ▸ hspec i⟩⟩
    by_contra hne
    exact disjoint_left.1 (hO₀d (mem_range_self i) (mem_range_self l)
      (hdist ζ₀ hζ₀ i l hne (hzne ζ₀ hζ₀ hζ₀0 i))) (hN₀sub i (hspec i))
        (hN₀sub l (h ▸ hspec l))
  set G : Fin H.genus → Set ℂ := fun i => {ζ | Tendsto (fun a : ℕ × ℂ =>
    un a.1 (T a.1 (π₀ a.1 i) a.2)) (atTop ×ˢ 𝓝[Dsc] ζ) (𝓝 (u (S i ζ)))}
  -- a point whose sheet is right makes its neighbours' sheets right
  have hspread : ∀ i (N' : Set H.Surface) (W : Set ℂ), IsOpen N' → IsOpen W →
      (∀ ζ' ∈ W ∩ Dsc, u (S i ζ') ∈ N') →
      (∀ᶠ n in atTop, ∀ ζ' ∈ W ∩ Dsc, ∀ j', un n (T n j' ζ') ∈ N' ↔ j' = π₀ n i) →
      ∀ ζ ∈ W ∩ Dsc, S i ζ ∉ E → ζ ∈ G i := by
    intro i N' W hN'o hWo hin hiff ζ hζ hE
    refine tendsto_nhds.2 fun M hMo hM => ?_
    obtain ⟨M', hM', -, W', hW'o, hζW', -, hev⟩ :=
      hcover i ζ hζ.2 hE (M ∩ N') (inter_mem (hMo.mem_nhds hM) (hN'o.mem_nhds (hin ζ hζ)))
    filter_upwards [tendsto_fst.eventually (hev.and hiff),
      tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ)),
      tendsto_snd.eventually (nhdsWithin_le_nhds ((hWo.inter hW'o).mem_nhds ⟨hζ.1, hζW'⟩))]
      with a ⟨⟨j, hj⟩, hN'⟩ haD haW
    have h1 := (hj a.2 ⟨haW.2, haD⟩ j).2 rfl
    have h2 := (hN' a.2 ⟨haW.1, haD⟩ j).1 (hM' h1).2
    show un a.1 (T a.1 (π₀ a.1 i) a.2) ∈ M
    rw [← h2]
    exact (hM' h1).1
  -- right everywhere off the puncture
  have hgood : ∀ i, ∀ ζ ∈ Dsc, S i ζ ∉ E → ζ ∈ G i := by
    intro i
    set Di := {ζ ∈ Dsc | S i ζ ∉ E}
    have hDi : IsPreconnected Di := by
      by_cases h0 : S i 0 ∈ E
      · rw [show Di = Dsc \ {0} from Set.ext fun ζ => ⟨fun h => ⟨h.1, fun h' => h.2 (by
          rw [mem_singleton_iff.1 h']; exact h0)⟩, fun h => ⟨h.1, hzne ζ h.1 h.2 i⟩⟩]
        exact isPreconnected_halfDisc_diff R
      · rw [show Di = Dsc from Set.ext fun ζ => ⟨fun h => h.1, fun h => ⟨h, fun hE =>
          h0 ((hSE ζ h i hE) ▸ hE)⟩⟩]
        exact ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)).isPreconnected
    set U := ⋃₀ {W : Set ℂ | IsOpen W ∧ W ∩ Di ⊆ G i}
    set U' := ⋃₀ {W : Set ℂ | IsOpen W ∧ Disjoint (W ∩ Di) (G i)}
    have hloc : ∀ ζ ∈ Di, ∃ W : Set ℂ, IsOpen W ∧ ζ ∈ W ∧
        ((W ∩ Di ⊆ G i) ∨ Disjoint (W ∩ Di) (G i)) := by
      intro ζ hζ
      obtain ⟨N', -, hN'o, W, hWo, hζW, hin, hev⟩ := hcover i ζ hζ.1 hζ.2 univ univ_mem
      refine ⟨W, hWo, hζW, ?_⟩
      by_cases hmeet : ∃ ζ₁ ∈ W ∩ Di, ζ₁ ∈ G i
      · obtain ⟨ζ₁, hζ₁, hG₁⟩ := hmeet
        refine Or.inl fun ζ' hζ' => hspread i N' W hN'o hWo hin ?_ ζ' ⟨hζ'.1, hζ'.2.1⟩ hζ'.2.2
        obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
          (hG₁.eventually (hN'o.mem_nhds (hin ζ₁ ⟨hζ₁.1, hζ₁.2.1⟩)))
        filter_upwards [hev, hpa] with n ⟨j, hj⟩ hn ζ' hζ' j'
        rw [hj ζ' hζ' j',
          (hj ζ₁ ⟨hζ₁.1, hζ₁.2.1⟩ _).1 (hab hn (hpb.self_of_nhdsWithin hζ₁.2.1))]
      · exact Or.inr (disjoint_left.2 fun ζ' h h' => hmeet ⟨ζ', h, h'⟩)
    have h₀ : ζ₀ ∈ G i := by
      refine tendsto_nhds.2 fun M hMo hM => ?_
      obtain ⟨M', hM', -, W, hWo, hζW, -, hev⟩ := hcover i ζ₀ hζ₀ (hzne ζ₀ hζ₀ hζ₀0 i)
        (M ∩ N₀ i) (inter_mem (hMo.mem_nhds hM) ((hN₀o i).mem_nhds (hN₀m i)))
      filter_upwards [tendsto_fst.eventually (hev.and hπ),
        tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ₀)),
        tendsto_snd.eventually (nhdsWithin_le_nhds (hWo.mem_nhds hζW))]
        with a ⟨⟨j, hj⟩, hπa⟩ haD haW
      have hjπ := (hπa.2 i j).1 (hM' ((hj ζ₀ ⟨hζW, hζ₀⟩ j).2 rfl)).2
      show un a.1 (T a.1 (π₀ a.1 i) a.2) ∈ M
      rw [← hjπ]
      exact (hM' ((hj a.2 ⟨haW, haD⟩ j).2 rfl)).1
    intro ζ hζ hE
    by_contra hnot
    have hcover' : Di ⊆ U ∪ U' := fun ζ' hζ' => by
      obtain ⟨W, hWo, hW, h | h⟩ := hloc ζ' hζ'
      · exact Or.inl ⟨W, ⟨hWo, h⟩, hW⟩
      · exact Or.inr ⟨W, ⟨hWo, h⟩, hW⟩
    have h0U : (Di ∩ U).Nonempty := by
      refine ⟨ζ₀, ⟨hζ₀, hzne ζ₀ hζ₀ hζ₀0 i⟩, ?_⟩
      obtain ⟨W, hWo, hW, h | h⟩ := hloc ζ₀ ⟨hζ₀, hzne ζ₀ hζ₀ hζ₀0 i⟩
      · exact ⟨W, ⟨hWo, h⟩, hW⟩
      · exact absurd h₀ (disjoint_left.1 h ⟨hW, hζ₀, hzne ζ₀ hζ₀ hζ₀0 i⟩)
    have hζU : (Di ∩ U').Nonempty := by
      refine ⟨ζ, ⟨hζ, hE⟩, ?_⟩
      obtain ⟨W, hWo, hW, h | h⟩ := hloc ζ ⟨hζ, hE⟩
      · exact absurd (h ⟨hW, hζ, hE⟩) hnot
      · exact ⟨W, ⟨hWo, h⟩, hW⟩
    obtain ⟨ζ', hζ', ⟨W, ⟨-, hW⟩, hζW⟩, W', ⟨-, hW'⟩, hζW'⟩ :=
      hDi U U' (isOpen_sUnion fun W hW => hW.1) (isOpen_sUnion fun W hW => hW.1) hcover' h0U hζU
    exact disjoint_left.1 hW' ⟨hζW', hζ'⟩ (hW ⟨hζW, hζ'⟩)
  refine ⟨fun n i => T n (π₀ n i), ?_, fun i ζ hζ => ?_⟩
  · filter_upwards [hT, hπ] with n hTn hπn
    refine ⟨fun i => hTn.1 _, fun ζ hζ i l h => hπn.1.1 (hTn.2.1 ζ hζ h), fun ζ hζ q hq hv => ?_⟩
    obtain ⟨j, rfl⟩ := hTn.2.2 ζ hζ q hq hv
    obtain ⟨i, rfl⟩ := hπn.1.2 j
    exact ⟨i, rfl⟩
  by_cases hE : S i ζ ∈ E
  · obtain rfl := hSE ζ hζ i hE
    refine tendsto_nhds.2 fun M hMo hM => ?_
    have hp : u (S i 0) = H.puncture := (hA.curve.eq_puncture_iff _).2 hE
    obtain ⟨O', hO', hO'd⟩ := (finite_range fun l => u (S l 0)).t2_separation
    set M' := M ∩ O' (u (S i 0))
    -- the other entries have their own neighbourhoods
    have hrest : ∀ l, S l 0 ∉ E → ∃ N' ⊆ O' (u (S l 0)), IsOpen N' ∧ u (S l 0) ∈ N' ∧
        ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] 0,
          ∀ j, un a.1 (T a.1 j a.2) ∈ N' → j = π₀ a.1 l := by
      intro l hl
      obtain ⟨N', hN', ho, hm, hev⟩ :=
        huniq l 0 hζ hl (O' (u (S l 0))) ((hO' _).2.mem_nhds (hO' _).1)
      refine ⟨N', hN', ho, hm, ?_⟩
      filter_upwards [hev, (hgood l 0 hζ hl).eventually (ho.mem_nhds hm)] with a ha hl' j hj
      exact ha.unique hj hl'
    choose! N' hN'sub hN'o hN'm hN'ev using hrest
    set U := M' ∪ ⋃ l ∈ {l | S l 0 ∉ E}, N' l
    have hUo : IsOpen U := (hMo.inter (hO' _).2).union (isOpen_biUnion fun l hl => hN'o l hl)
    obtain ⟨wn, hwn, hwlim⟩ := hA.converges
    have h0re := hre 0 hζ
    have htd : Tendsto (fun a : ℕ × ℂ => StripCover.toDisc (East.eastPoint t a.2))
        (atTop ×ˢ 𝓝[Dsc] 0) (𝓝 (StripCover.toDisc (East.eastPoint t 0))) := by
      have h1 : ContinuousAt StripCover.toDisc (East.eastPoint t 0) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (StripCover.exp_add_I_ne_zero h0re)
      exact (h1.tendsto.comp ((East.continuous_eastPoint t).tendsto 0)).comp
        (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have hnorm : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] 0,
        ‖StripCover.toDisc (East.eastPoint t a.2)‖ ≤ 1 :=
      (tendsto_snd.eventually (eventually_mem_nhdsWithin (a := (0 : ℂ)))).mono fun a ha =>
        StripCover.norm_toDisc_le (hre a.2 ha)
    have hall : ∀ b ∈ SymmetricProductSpace.points
        (fibreValues H w (StripCover.toDisc (East.eastPoint t 0))), b ∈ U := fun b hb => by
      obtain ⟨q, hq, rfl⟩ := (hsc.mem_fibreValues_iff hA.tautological
        (StripCover.norm_toDisc_le h0re) b).1 hb
      obtain ⟨hqP, hqv⟩ := (hA.isStripMap.completion_fibre h0re).subset hq
      obtain ⟨l, rfl⟩ := hSall 0 hζ q hqP hqv
      by_cases hl : S l 0 ∈ E
      · refine Or.inl ?_
        rw [(hA.curve.eq_puncture_iff _).2 hl, ← hp]
        exact ⟨hM, (hO' _).1⟩
      · exact Or.inr (mem_biUnion (show l ∈ {l | S l 0 ∉ E} from hl) (hN'm l hl))
    have hev := ((hwlim _ (hO 0 hζ)).comp (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2
      ⟨htd, hnorm.mono fun a ha => mem_closedBall_zero_iff.2 ha⟩))).eventually
        ((SymmetricProductSpace.isOpen_setOf_forall_mem hUo).mem_nhds hall)
    have hothers : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] 0, ∀ l, S l 0 ∉ E →
        ∀ j, un a.1 (T a.1 j a.2) ∈ N' l → j = π₀ a.1 l := eventually_all.2 fun l => by
      by_cases hl : S l 0 ∈ E
      · exact Eventually.of_forall fun a h => absurd hl h
      · exact (hN'ev l hl).mono fun a ha _ => ha
    filter_upwards [hev, hothers, hnorm, tendsto_fst.eventually (hT.and hπ),
      tendsto_snd.eventually (eventually_mem_nhdsWithin (a := (0 : ℂ)))]
      with a ha ho hn ⟨hTa, hπa⟩ haD
    obtain ⟨hjP, hjv⟩ := (hTa.1 (π₀ a.1 i)).lifts a.2 haD
    rcases ha _ (((hscn a.1).mem_fibreValues_iff (hwn a.1) hn _).2
      ⟨_, (StripCover.IsStripMap.completion_of_notMem hjP).trans (congrArg _ hjv), rfl⟩) with h | h
    · exact h.1
    · obtain ⟨l, hl, hmem⟩ := mem_iUnion₂.1 h
      exact absurd hE (show S i 0 ∉ E by rw [hπa.1.1 (ho l hl _ hmem)]; exact hl)
  · exact hgood i ζ hζ hE

end IsApproximationOn

end BorderedFloer.Strips
