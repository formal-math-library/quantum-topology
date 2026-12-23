/-
Lifts of the shifted sheets at the levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts

/-!
# The lifts at the levels

Over a small half disc at the height of a level the deformed projection of a curve is the translate
of the projection, so converging sheets of nearby curves, read through the translations, are lifts
of it.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_levelRadius`: the radius.
* `BorderedFloer.Strips.DeformationData.deform_sheet`: the deformed projection on a sheet.
* `BorderedFloer.Strips.isLift_level`: the lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  {Pmn Ppn : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype κ] (D : DeformationData v ι κ) {t : κ → ℝ}

namespace DeformationData

/-- **The radius.** Small half discs at the levels are in the discs of the cut-offs, apart from
each other and from the branch values, and the curve is unbranched over them. -/
theorem exists_levelRadius [Finite ι] (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (ht : Function.Injective t) :
    ∃ R, 0 < R ∧ R ≤ 1 ∧ (∀ l, R ≤ (D.bump l).rIn) ∧ (∀ i, 2 * R ≤ 1 - (D.value i).re) ∧
      (∀ l l', l ≠ l' → 2 * R ≤ |t l - t l'|) ∧
      ∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        {q | q ∉ Pm ∪ Pp ∧ v q = East.eastPoint (t l) ζ}.ncard = H.genus := by
  have := h.source.2
  obtain ⟨-, hline, hbad⟩ := h.fibre_bounds
  set bad := {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧
    {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard ≠ H.genus}
  have hre : ∀ i, (D.value i).re < 1 := fun i => by
    have h0t : (0 : ℂ) ∈ (D.disc i).target :=
      D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
    have hp := (D.disc i).map_target h0t
    have h1 := (h.isStripMap.re_mem_Ioo (D.inside i _ hp)).2
    rwa [D.eq_pow i _ hp, (D.disc i).right_inv h0t, zero_pow (D.order_pos i).ne', add_zero] at h1
  have hfull : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ l, ∀ ζ ∈ ball (0 : ℂ) R,
      East.eastPoint (t l) ζ ∉ bad := by
    refine eventually_all.2 fun l => ?_
    have hnot : East.eastPoint (t l) 0 ∉ bad := fun hb => hb.2 (hline _ (Or.inr (by simp)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((East.continuous_eastPoint (t l)).continuousAt.preimage_mem_nhds
        (hbad.isClosed.isOpen_compl.mem_nhds hnot))
    exact ((ge_mem_nhds hr).filter_mono nhdsWithin_le_nhds : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ≤ r).mono
      fun R hR ζ hζ => hball (ball_subset_ball hR hζ)
  have hsmall : ∀ {a : ℝ}, 0 < a → ∀ᶠ R in 𝓝[>] (0 : ℝ), 2 * R ≤ a := fun {a} ha =>
    ((ge_mem_nhds (half_pos ha)).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ R in 𝓝[>] (0 : ℝ), R ≤ a / 2).mono fun R hR => by linarith
  obtain ⟨R, hR, h1, h2, h3, h4, h5⟩ := (eventually_mem_nhdsWithin.and
    (((ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ R in 𝓝[>] (0 : ℝ), R ≤ 1).and ((eventually_all.2 fun l => hsmall (D.bump l).rIn_pos).and
      ((eventually_all.2 fun i => hsmall (sub_pos.2 (hre i))).and
      ((eventually_all.2 fun p : κ × κ => eventually_imp_distrib_left.2 fun hp : p.1 ≠ p.2 =>
        hsmall (abs_pos.2 (sub_ne_zero.2 (ht.ne hp)))).and hfull))))).exists
  refine ⟨R, hR, h1, fun l => by linarith [h2 l, (show (0 : ℝ) < R from hR)], h3,
    fun l l' hl => h4 (l, l') hl, fun l ζ hζ => ?_⟩
  by_contra hne
  exact h5 l ζ hζ.1
    ⟨East.eastPoint_mem_strip (t l) ((mem_ball_zero_iff.1 hζ.1).le.trans h1) hζ.2, hne⟩

/-- A point over a disc of a cut-off is off the cores, and the deformed projection is there the
translate. -/
theorem deform_sheet (hsep : Pairwise fun l l' =>
      Disjoint (closedBall (D.centre l) (D.bump l).rOut)
        (closedBall (D.centre l') (D.bump l').rOut))
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (b : D.Parameter) {l : κ} {p : X} {ζ : ℂ} (hv : v p = East.eastPoint (t l) ζ)
    (hζ : ‖ζ‖ ≤ (D.bump l).rIn) :
    (∀ i, p ∉ (D.disc i).source) ∧ D.deform b p = East.eastPoint (t l) (ζ + b.2 l) := by
  have hd : dist (v p) (D.centre l) ≤ (D.bump l).rIn := by
    rw [hv, dist_eq_norm, show East.eastPoint (t l) ζ - D.centre l = Complex.I * ζ by
      rw [hcentre, East.eastPoint]; ring]
    simpa using hζ
  have hnot : ∀ i, p ∉ (D.disc i).source := fun i hi =>
    ((D.separated i p hi l).trans hd).not_gt (D.bump l).rIn_lt_rOut
  refine ⟨hnot, ?_⟩
  rw [D.deform_of_notMem_core b fun i hi => hnot i (D.core_subset i hi),
    heightShift_of_dist_le _ _ hd fun l' hl' => ?_, hv, East.eastPoint, East.eastPoint]
  · ring
  · by_contra hlt
    exact disjoint_left.1 (hsep hl') (mem_closedBall.2 (not_le.1 hlt).le)
      (mem_closedBall.2 (hd.trans (D.bump l).rIn_lt_rOut.le))

end DeformationData

/-- The half disc coordinate of a point over a level. -/
def levelCoord (v : X → ℂ) (c : ℂ) (p : X) : ℂ :=
  -Complex.I * (v p - c)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- On a point over the half disc it is the point. -/
theorem levelCoord_eq {s : ℝ} {p : X} {ζ : ℂ} (hv : v p = East.eastPoint s ζ) :
    levelCoord v (1 + s * Complex.I) p = ζ := by
  rw [levelCoord, hv, East.eastPoint]
  linear_combination (-ζ) * Complex.I_mul_I

variable {D}

/-- **The lifts on a sheet.** Converging sheets, read through the translations, are lifts. -/
theorem isLift_level (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I) {l : κ} {R : ℝ} (hR : 0 < R)
    (hRb : R ≤ (D.bump l).rIn) {σ : ℂ → X} (hσ : East.IsSheet Pm Pp v (t l) R σ)
    {b : ℕ → D.Parameter} (hb : Tendsto b atTop (𝓝 0)) {σn : ∀ n, ℂ → Xn n}
    (hσn : ∀ᶠ n in atTop, East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) R (σn n))
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (σn a.1 a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (σ ζ)))) :
    IsLift Pm Pp u D b Pmn Ppn un vn (σ '' (closedBall 0 (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}))
      fun n p => σn n (levelCoord v (D.centre l) p + (b n).2 l) := by
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  set Dh : Set ℂ := closedBall (0 : ℂ) (R / 2) ∩ {ζ | 0 ≤ ζ.im}
  have hsub : Dh ⊆ Dsc :=
    inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hR))
  have hcoord : ∀ ζ ∈ Dsc, levelCoord v (D.centre l) (σ ζ) = ζ := fun ζ hζ => by
    rw [hcentre]
    exact levelCoord_eq (hσ.lifts ζ hζ).2
  set c := levelCoord v (D.centre l)
  have hcc : ContinuousOn c (Pm ∪ Pp)ᶜ :=
    continuousOn_const.mul (h.continuous.2.sub continuousOn_const)
  have hKP : σ '' Dh ⊆ (Pm ∪ Pp)ᶜ :=
    image_subset_iff.2 fun ζ hζ => (hσ.lifts ζ (hsub hζ)).1
  have hcK : MapsTo c (σ '' Dh) Dh := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rwa [hcoord ζ (hsub hζ)]
  have hδ : Tendsto (fun n => (((b n).2 l : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (((continuous_apply l).comp continuous_snd).tendsto (0 : D.Parameter) |>.comp hb)
    simpa [Function.comp_def] using this
  have hshift : ∀ᶠ n in atTop, ∀ ζ ∈ Dh, ζ + ((b n).2 l : ℂ) ∈ Dsc := by
    filter_upwards [hδ.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 2 by simpa using hR))]
      with n hn ζ hζ
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_),
      show (0 : ℝ) ≤ (ζ + ((b n).2 l : ℂ)).im by simpa using hζ.2⟩
    linarith [mem_closedBall_zero_iff.1 hζ.1]
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [hσn, hshift] with n hn hsh
    refine ⟨hn.continuousOn.comp ((hcc.mono hKP).add continuousOn_const) fun p hp =>
      hsh _ (hcK hp), ?_, ?_⟩
    · rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩ he
      simp only [hcoord ζ (hsub hζ), hcoord ζ' (hsub hζ')] at he
      have h1 := congrArg (vn n) he
      rw [(hn.lifts _ (hsh ζ hζ)).2, (hn.lifts _ (hsh ζ' hζ')).2] at h1
      rw [add_right_cancel (East.eastPoint_injective _ h1)]
    · rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨hP, hv⟩ := hσ.lifts ζ (hsub hζ)
      obtain ⟨hPn, hvn⟩ := hn.lifts _ (hsh ζ hζ)
      simp only [hcoord ζ (hsub hζ)]
      rw [IsStripMap.completion_of_notMem hP, IsStripMap.completion_of_notMem hPn, hvn,
        (D.deform_sheet hsep hcentre (b n) hv ((mem_ball_zero_iff.1 (hsub hζ).1).le.trans hRb)).2]
  · have h1 : Tendsto (fun a : ℕ × X => (a.1, c a.2 + ((b a.1).2 l : ℂ)))
        (atTop ×ˢ 𝓝[σ '' Dh] p) (atTop ×ˢ 𝓝[Dsc] c p) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := ((((hcc.mono hKP) p hp).tendsto).comp
          (tendsto_snd (f := (atTop : Filter ℕ)))).add (hδ.comp tendsto_fst)
        simpa using this
      · filter_upwards [tendsto_fst.eventually hshift,
          tendsto_snd.eventually (eventually_mem_nhdsWithin (a := p))] with a ha ham
        exact ha _ (hcK ham)
    have h2 := (hlim _ (hsub (hcK hp))).comp h1
    obtain ⟨ζ, hζ, rfl⟩ := hp
    rwa [hcoord ζ (hsub hζ)] at h2

end BorderedFloer.Strips
