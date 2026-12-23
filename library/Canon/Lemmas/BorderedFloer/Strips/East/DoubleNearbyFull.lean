/-
The fibres of late curves off the centre of a level where a branch value runs in.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbySheets
import Canon.Lemmas.BorderedFloer.Strips.Source.Glue

/-!
# Counting the fibres near a merged level

Where the values of the limit curve on its sheets differ, late curves have a point near each of
them, so as many as they can have over a point.  Hence a late curve that is unbranched near a
level but for one point is so over every smaller half disc of the limit.  A sheet of late curves
has its puncture at their height exactly when the sheet of the limit has one, and small
deformations of the projection keep the degree.

## Main results

* `BorderedFloer.Strips.IsApproximationOn.eventually_full_of_values`: full fibres by values.
* `BorderedFloer.Strips.IsEmbeddedApproximationOn.eventually_full_halfDisc`: the half disc.
* `BorderedFloer.Strips.IsApproximationOn.eventually_puncture_iff`: the punctures.
* `BorderedFloer.Strips.DeformationData.eventually_deform_fibre`: the deformed fibres.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- **The deformed fibres.**  For small parameters the deformed projection has as many points over
all but finitely many points of the strip as there are punctures at the lower end, and never
more. -/
theorem DeformationData.eventually_deform_fibre {X : Type*} [TopologicalSpace X]
    [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {P Q : Set X}
    (hv : IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter),
      (∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → {q | q ∉ P ∪ Q ∧ D.deform b q = c}.Finite ∧
        {q | q ∉ P ∪ Q ∧ D.deform b q = c}.ncard ≤ P.ncard) ∧
      ∃ B : Set ℂ, B.Finite ∧ ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c ∉ B →
        {q | q ∉ P ∪ Q ∧ D.deform b q = c}.ncard = P.ncard := by
  filter_upwards [D.eventually_exists_adapted hv] with b hb
  obtain ⟨C, hC1, hC2⟩ := hb
  have hs : @BorderedRiemannSurface X _ C :=
    @BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC1
  obtain ⟨d, hd, -, hle, -, B, hB, hBd⟩ := @IsStripMap.exists_degree X _ C _ _ _ hC2 hs _
  exact ⟨fun c hc => ⟨(hle c hc).1, (hle c hc).2.trans hd.ge⟩, B, hB,
    fun c hc hcB => (hBd c hc hcB).trans hd.symm⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {t R : ℝ} {δ : ℕ → ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace IsApproximationOn

variable (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
include hA

/-- **Full fibres by values.**  Over a compact part of a half disc where the values on the sheets
differ and no other point of the fibre shares one, late curves have `g` points over every point. -/
theorem eventually_full_of_values (D : DeformationData v ι κ) (hR1 : R ≤ 1)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, toDisc (East.eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, East.IsSheet Pm Pp v t R (S i)) {L : Set ℂ}
    (hL : IsCompact L) (hLD : L ⊆ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im})
    (hdist : ∀ ζ ∈ L, Function.Injective fun i => u (S i ζ))
    (hsep : ∀ ζ ∈ L, ∀ i q, completion v Pm Pp q = completion v Pm Pp (S i ζ) →
      u q = u (S i ζ) → q = S i ζ) :
    ∀ᶠ n in atTop, ∀ ζ ∈ L,
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint t ζ}.ncard = H.genus := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.2
  refine hL.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ ζ ∈ A, ζ ∈ L →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint t ζ}.ncard = H.genus)
    (.of_forall fun n ζ hζ => hζ.elim)
    (fun A B hAB hB => hB.mono fun n hn ζ hζ => hn ζ (hAB hζ))
    (fun A B h₁ h₂ => (h₁.and h₂).mono fun n hn ζ hζ => hζ.elim (hn.1 ζ) (hn.2 ζ))
    (fun ζ₀ hζ₀ => ?_) |>.mono fun n hn ζ hζ => hn ζ hζ hζ
  obtain ⟨U, hU, hUd⟩ := (finite_range fun i => u (S i ζ₀)).t2_separation
  choose N hNU _ _ hev using fun i => hA.exists_nhds_existsUnique D
    (tendsto_const_nhds (x := (0 : D.Parameter))) (r₀ := S i ζ₀)
    (by
      rw [StripCover.IsStripMap.completion_of_notMem ((hS i).lifts ζ₀ (hLD hζ₀)).1,
        ((hS i).lifts ζ₀ (hLD hζ₀)).2]
      exact hO ζ₀ (hLD hζ₀))
    ((hS i).isSimplePoint hA.curve (hLD hζ₀)) (hsep ζ₀ hζ₀ i)
    ((hU (u (S i ζ₀))).2.mem_nhds (hU (u (S i ζ₀))).1)
  have hlim : ∀ i, Tendsto (fun a : ℕ × ℂ => (a.1, S i a.2)) (atTop ×ˢ 𝓝[L] ζ₀)
      (atTop ×ˢ 𝓝 (S i ζ₀)) := fun i =>
    tendsto_fst.prodMk ((((hS i).continuousOn ζ₀ (hLD hζ₀)).mono hLD).tendsto.comp tendsto_snd)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    eventually_prod_iff.1 (eventually_all.2 fun i => (hlim i).eventually (hev i))
  refine ⟨{ζ | pb ζ}, hpb, hpa.mono fun n hn ζ hζ hζL => ?_⟩
  choose q hq using fun i => show ∃ q : Xn n, completion (vn n) (Pmn n) (Ppn n) q =
      completion (D.deform 0) Pm Pp (S i ζ) ∧ un n q ∈ N i from (hab hn hζ i).exists
  have hre := East.eastPoint_mem_strip t ((mem_ball_zero_iff.1 (hLD hζL).1).le.trans hR1)
    (hLD hζL).2
  have hmem : ∀ i, q i ∈ {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint t ζ} := fun i =>
    ((hA.curves n).isStripMap.completion_fibre hre).subset <| (hq i).1.trans <| by
      rw [DeformationData.deform_zero, StripCover.IsStripMap.completion_of_notMem
        ((hS i).lifts ζ (hLD hζL)).1, ((hS i).lifts ζ (hLD hζL)).2]
  have hinj : Function.Injective q := fun i l e => hdist ζ₀ hζ₀ <| by
    by_contra hne
    exact disjoint_left.1 (hUd (mem_range_self i) (mem_range_self l) hne) (hNU i (hq i).2)
      (hNU l (e ▸ (hq l).2))
  obtain ⟨hfin, hle⟩ := (hA.curves n).fibre_bounds.1 _ hre
  refine hle.antisymm ?_
  calc H.genus = (range q).ncard := by
        rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ _ := ncard_le_ncard (range_subset_iff.2 hmem) hfin

/-- **The punctures.**  Where the late punctures near a level are at one height tending to it, a
late sheet passes a puncture at that height exactly when the sheet it follows does at the
level. -/
theorem eventually_puncture_iff {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hR : 0 < R)
    (hR1 : R ≤ 1) {σ : ℂ → X} (hσ : East.IsSheet Pm Pp v t R σ) {σn : ∀ n, ℂ → Xn n}
    (hσn : ∀ᶠ n in atTop, East.IsSheet (Pmn n) (Ppn n) (vn n) t R (σn n))
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (σn a.1 a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (σ ζ))))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hheight : ∀ᶠ n in atTop, ∀ q ∈ En n, |(vn n q).im - t| < R →
      vn n q = 1 + (t + δ n : ℝ) * Complex.I) :
    ∀ᶠ n in atTop, (σn n (δ n) ∈ En n ↔ σ 0 ∈ E) := by
  have hDsc : ∀ᶠ n in atTop, (δ n : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    (Metric.tendsto_nhds.1 hδ R hR).mono fun n hn =>
      ofReal_mem_halfDisc (by simpa [Real.dist_eq] using hn)
  by_cases hE : σ 0 ∈ E
  · obtain ⟨τ, lab, -, -, hlabv⟩ := hA.curve.chords
    filter_upwards [hA.eventually_exists_puncture hV hJ hR hR1 hσ hE (hlabv ⟨_, hE⟩).2 hσn hlim hR,
      hσn, hheight] with n ⟨s, _, hsR, hsE⟩ hs hh
    refine iff_of_true ?_ hE
    have hvs := (hs.lifts _ (ofReal_mem_halfDisc hsR)).2
    have h1 := hh _ hsE (by rw [hvs]; simpa [East.eastPoint] using hsR)
    rw [hvs] at h1
    have hsδ : s = δ n := by simpa [East.eastPoint] using congrArg Complex.im h1
    exact hsδ ▸ hsE
  · have h1 : Tendsto (fun n => un n (σn n (δ n))) atTop (𝓝 (u (σ 0))) :=
      (hlim 0 ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩).comp
        (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
          ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hδ, hDsc⟩))
    exact (h1.eventually_ne fun h => hE ((hA.curve.eq_puncture_iff _).1 h)).mono fun n hn =>
      iff_of_false (fun h => hn (((hA.curves n).eq_puncture_iff _).2 h)) hE

end IsApproximationOn

namespace IsEmbeddedApproximationOn

/-- **The half disc.**  If late curves are unbranched over small half discs at their height but
for one point, they are so over every smaller half disc of the sheets. -/
theorem eventually_full_halfDisc
    (hA : IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) (hR1 : R ≤ 1)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, toDisc (East.eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, East.IsSheet Pm Pp v t R (S i))
    (hSi : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ)
    (hSE : ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, S i ζ ∈ E → ζ = 0)
    (hδ : Tendsto δ atTop (𝓝 0)) {b : ℕ → ℂ} {r ρ : ℝ} (hr : 0 < r)
    (hfull : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ < r → 0 ≤ ζ.im → ζ ≠ b n →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint (t + δ n) ζ}.ncard = H.genus)
    (hρ : ρ < R) :
    ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → 0 ≤ ζ.im → ζ ≠ b n →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint (t + δ n) ζ}.ncard = H.genus := by
  set L : Set ℂ := closedBall 0 ((ρ + R) / 2) ∩ {ζ : ℂ | r / 2 ≤ ‖ζ‖ ∧ 0 ≤ ζ.im}
  have hLc : IsCompact L := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const Complex.continuous_im))
  have hLD : L ⊆ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun ζ hζ =>
    ⟨closedBall_subset_ball (by linarith) hζ.1, hζ.2.2⟩
  have hne : ∀ ζ ∈ L, ∀ i, S i ζ ∉ E := fun ζ hζ i h => by
    have h1 := hζ.2.1
    rw [hSE i ζ (hLD hζ) h, norm_zero] at h1
    linarith
  have hdist : ∀ ζ ∈ L, Function.Injective fun i => u (S i ζ) := fun ζ hζ i l hu =>
    hSi ζ (hLD hζ) <| eq_of_completion_eq hA.embedded hu (by
      rw [StripCover.IsStripMap.completion_of_notMem ((hS i).lifts ζ (hLD hζ)).1,
        StripCover.IsStripMap.completion_of_notMem ((hS l).lifts ζ (hLD hζ)).1,
        ((hS i).lifts ζ (hLD hζ)).2, ((hS l).lifts ζ (hLD hζ)).2]) (hne ζ hζ i)
  filter_upwards [hfull, Metric.tendsto_nhds.1 hδ (min (r / 2) ((R - ρ) / 2))
      (lt_min (half_pos hr) (by linarith)),
    hA.toIsApproximationOn.eventually_full_of_values D hR1 hO hS hLc hLD hdist
      fun ζ hζ i q hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm (hne ζ hζ i)).symm]
    with n hn hd hval ζ hζ hi hb
  rcases lt_or_ge ‖ζ‖ r with h | h
  · exact hn ζ h hi hb
  have hδn : ‖(δ n : ℂ)‖ < min (r / 2) ((R - ρ) / 2) := by simpa [Real.dist_eq] using hd
  rw [lt_min_iff] at hδn
  have hpt : East.eastPoint (t + δ n) ζ = East.eastPoint t (ζ + δ n) := by
    simp only [East.eastPoint]
    push_cast
    ring
  have h1 : ‖ζ‖ ≤ ‖ζ + δ n‖ + ‖(δ n : ℂ)‖ := by
    simpa using norm_sub_le (ζ + δ n) (δ n : ℂ)
  rw [hpt]
  exact hval _ ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith [hδn.2])),
    by linarith [hδn.1], show (0 : ℝ) ≤ (ζ + δ n).im by simpa using hi⟩

end IsEmbeddedApproximationOn

end BorderedFloer.Strips
