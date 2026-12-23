/-
Lifts of the unfolded power to nearby curves at a branch disc.
-/
import Canon.Lemmas.Analysis.Complex.NearIdentity
import Canon.Lemmas.Analysis.Complex.UnfoldingNormalForm
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchDisc
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchStraighten

/-!
# The piece of a nearby curve at a branch disc

In coordinates in which the piece of a late curve at a branch disc is holomorphic the projection to
the strip is near the power, so it is the unfolded power by one small parameter at a coordinate
near the identity.  This gives a lift of the unfolded power whose values on the surface converge.

## Main results

* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_branchPiece`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover EuclideanHalfSpace BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- Holomorphic functions converging uniformly to a power on a disc are, on a smaller disc, the
unfolded power read through maps converging to the identity. -/
theorem exists_unfolded_inverse {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) {Hf : ℕ → ℂ → ℂ}
    (hgood : ∀ᶠ n in atTop, ContinuousOn (Hf n) (closedBall 0 r) ∧
      DifferentiableOn ℂ (Hf n) (ball 0 r))
    (hlim : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, ‖Hf n z - z ^ m‖ < η) :
    ∃ (b : ℕ → Fin (m - 1) → ℂ) (g : ℕ → ℂ → ℂ), Tendsto b atTop (𝓝 0) ∧
      TendstoUniformlyOn g id atTop (closedBall 0 (r / 4)) ∧
      ∀ᶠ n in atTop, ContinuousOn (g n) (closedBall 0 (r / 4)) ∧
        InjOn (g n) (closedBall 0 (r / 4)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r / 4),
          g n z ∈ closedBall (0 : ℂ) (r / 2) ∧
            Hf n (g n z) = z ^ m + ∑ j, b n j * z ^ (j : ℕ) := by
  classical
  set good := fun n => ContinuousOn (Hf n) (closedBall 0 r) ∧
    DifferentiableOn ℂ (Hf n) (ball 0 r)
  have hHc : ∀ n, good n → Continuous ((closedBall (0 : ℂ) r).domRestrict (Hf n)) :=
    fun n hn => continuousOn_iff_continuous_domRestrict.1 hn.1
  set X₁ := DiscAlgebra.coordinate r
  set He : ℕ → DiscAlgebra r := fun n =>
    if h : good n then ⟨⟨_, hHc n h⟩, Hf n, h.2, fun _ => rfl⟩ else X₁ ^ m
  have hHe : ∀ η > 0, ∀ᶠ n in atTop, ‖He n - X₁ ^ m‖ < η := fun η hη => by
    filter_upwards [hgood, hlim (η / 2) (half_pos hη)] with n hn hn'
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    show ‖((He n - X₁ ^ m : DiscAlgebra r) : C(closedBall (0 : ℂ) r, ℂ))‖ ≤ η / 2
    refine (ContinuousMap.norm_le _ (half_pos hη).le).2 fun z => ?_
    simp only [He, dif_pos (show good n from hn)]
    simpa [X₁] using (hn' z z.2).le
  obtain ⟨δ, hδ, huniq, hsmall⟩ := DiscAlgebra.exists_normalForm (r := r) hm hr
  set nf : ℕ → DiscAlgebra r → (Fin (m - 1) → ℂ) → Prop := fun n φ b =>
    ‖φ - X₁‖ < δ ∧ ‖b‖ < δ ∧ He n = φ ^ m + ∑ j, b j • φ ^ (j : ℕ)
  set p : ℕ → DiscAlgebra r × (Fin (m - 1) → ℂ) := fun n =>
    if h : ∃ q : DiscAlgebra r × (Fin (m - 1) → ℂ), nf n q.1 q.2 then h.choose else (X₁, 0)
  have hp : ∀ ε > 0, ∀ᶠ n in atTop, ‖(p n).1 - X₁‖ < ε ∧ ‖(p n).2‖ < ε ∧
      He n = (p n).1 ^ m + ∑ j, (p n).2 j • (p n).1 ^ (j : ℕ) := by
    intro ε hε
    obtain ⟨η, hη, hsol⟩ := hsmall (min ε δ) (lt_min hε hδ)
    filter_upwards [hHe η hη] with n hn
    obtain ⟨φ, b, hφ, hb, hHφ⟩ := hsol _ hn
    have hex : ∃ q : DiscAlgebra r × (Fin (m - 1) → ℂ), nf n q.1 q.2 :=
      ⟨(φ, b), hφ.trans_le (min_le_right _ _), hb.trans_le (min_le_right _ _), hHφ⟩
    have hspec : nf n (p n).1 (p n).2 := by
      simp only [p, dif_pos hex]
      exact hex.choose_spec
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ hspec.1 hspec.2.1 (hφ.trans_le (min_le_right _ _))
      (hb.trans_le (min_le_right _ _)) (hspec.2.2.symm.trans hHφ)
    exact ⟨h1 ▸ hφ.trans_le (min_le_left _ _), h2 ▸ hb.trans_le (min_le_left _ _), hspec.2.2⟩
  choose φ hφd hφv using fun n => (p n).1.2
  have hφc : ∀ n, ContinuousOn (φ n) (closedBall 0 r) := fun n => by
    rw [continuousOn_iff_continuous_domRestrict, show (closedBall (0 : ℂ) r).domRestrict (φ n) =
      ((p n).1 : C(closedBall (0 : ℂ) r, ℂ)) from funext (hφv n)]
    exact map_continuous _
  set ε : ℕ → ℝ := fun n => ‖(p n).1 - X₁‖ + 1 / (n + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]
    refine Tendsto.add (Metric.tendsto_nhds.2 fun η hη => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hp η hη] with n hn
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact hn.1
  have hnear : ∀ n, ∀ z ∈ closedBall (0 : ℂ) r, ‖φ n z - z‖ ≤ ε n := fun n z hz => by
    rw [hφv n ⟨z, hz⟩]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact ContinuousMap.norm_coe_le_norm ((p n).1 - X₁ : DiscAlgebra r).1 ⟨z, hz⟩
  set gP : ℕ → (ℂ → ℂ) → Prop := fun n g => ContinuousOn g (closedBall 0 (r / 4)) ∧
    ∀ z ∈ closedBall (0 : ℂ) (r / 4), g z ∈ closedBall (0 : ℂ) (r / 2) ∧ φ n (g z) = z ∧
      ‖g z - z‖ ≤ ε n
  set g : ℕ → ℂ → ℂ := fun n => if h : ∃ g, gP n g then h.choose else id
  have hg : ∀ᶠ n in atTop, gP n (g n) := by
    filter_upwards [hεlim.eventually (ge_mem_nhds (show (0 : ℝ) < r / 8 by positivity))] with n hn
    have hex : ∃ g, gP n g := Complex.exists_inverse_of_near_id (hεpos n) (by linarith)
      (hφd n) (hφc n) (hnear n)
    simp only [g, dif_pos hex]
    exact hex.choose_spec
  refine ⟨fun n => (p n).2, g, tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2
    fun η hη => (hp η hη).mono fun n hn => ?_), ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_norm]
    exact hn.2.1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hg, hεlim.eventually (gt_mem_nhds hη)] with n hgn hεn z hz
    rw [id, dist_comm, dist_eq_norm]
    exact (hgn.2 z hz).2.2.trans_lt hεn
  filter_upwards [hg, hgood, hp δ hδ] with n hgn hgd hpn
  refine ⟨hgn.1, fun a ha a' ha' h => ?_, fun z hz => ⟨(hgn.2 z hz).1, ?_⟩⟩
  · rw [← (hgn.2 a ha).2.1, h, (hgn.2 a' ha').2.1]
  set q : closedBall (0 : ℂ) r :=
    ⟨g n z, closedBall_subset_closedBall (half_le_self hr.le) (hgn.2 z hz).1⟩
  have hval := congrArg (fun F : DiscAlgebra r => (F : C(closedBall (0 : ℂ) r, ℂ)) q) hpn.2.2
  simp only [He, dif_pos (show good n from hgd)] at hval
  have hq : ((p n).1 : C(closedBall (0 : ℂ) r, ℂ)) q = z := (hφv n q).symm.trans (hgn.2 z hz).2.1
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    Subalgebra.coe_smul, ContinuousMap.add_apply, ContinuousMap.pow_apply,
    ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, hq] at hval
  exact hval

namespace IsEmbeddedApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {i : ι}
  {ϑ : OpenPartialHomeomorph ℂ ℂ} {R ρ : ℝ}

/-- **The lift at a branch disc.** Late curves have, for small parameters tending to zero, lifts of
the unfolded power on one disc, with values on the surface near those of the limit. -/
theorem exists_branchPiece (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w
    Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : IsBranchCoordinate J Pm Pp u D i ϑ R ρ) :
    ∃ r₀ > 0, r₀ < (D.cut i).rIn ∧ closedBall (0 : ℂ) r₀ ⊆ ϑ.source ∧
      ∃ (b : ℕ → Fin (D.order i - 1) → ℂ) (θ : ℕ → ℂ → ℂ),
        Tendsto b atTop (𝓝 0) ∧ TendstoUniformlyOn θ id atTop (closedBall 0 r₀) ∧
        ∀ᶠ n in atTop, ContinuousOn (θ n) (closedBall 0 r₀) ∧ ∃ Ψ : ℂ → Xn n,
          ContinuousOn Ψ (closedBall 0 r₀) ∧ InjOn Ψ (closedBall 0 r₀) ∧
          ∀ z ∈ closedBall (0 : ℂ) r₀, θ n z ∈ ϑ.source ∧ Ψ z ∈ (𝓡∂ 2).interior (Xn n) ∧
            Ψ z ∉ Pmn n ∪ Ppn n ∧
            vn n (Ψ z) = D.value i + (z ^ D.order i + ∑ j, b n j * z ^ (j : ℕ)) ∧
            un n (Ψ z) = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ (θ n z)) := by
  classical
  have := hA.borderedRiemannSurface
  have := fun n => (hA.curves n).source.2
  set Φ := D.disc i
  set c₀ := D.value i
  set m := D.order i
  set c := chartAt ℂ (u (Φ.symm 0))
  obtain ⟨R₂, ρ₁, hR₂, hR₂R, -, -, hpow, -, hsheet, hclose⟩ := hA.exists_branchSheet hO hJ hJn hc
  have hR₂s : closedBall (0 : ℂ) R₂ ⊆ ϑ.source :=
    (closedBall_subset_closedBall hR₂R.le).trans hc.radius.2.2
  -- the projection to the strip as a function of the surface coordinate
  set Pr : ∀ n, OpenPartialHomeomorph (Xn n) ℂ → Prop := fun n T => T.target = ball 0 R₂ ∧
    (∀ y, y ∈ T.source ↔ y ∉ Pmn n ∪ Ppn n ∧ ‖vn n y - c₀‖ < ρ₁ ∧
      ∃ z ∈ ball (0 : ℂ) R₂, un n y = c.symm (ϑ z)) ∧
    (∀ y ∈ T.source, y ∈ (𝓡∂ 2).interior (Xn n) ∧ un n y = c.symm (ϑ (T y))) ∧
    (∀ e ∈ atlas (EuclideanHalfSpace 2) (Xn n), ∀ a : ℂ, 0 < a.im →
      ofComplex a ∈ e.target → param e a ∈ T.source →
        ContDiffAt ℝ ∞ (fun b => T (param e b)) a ∧
          Function.Bijective (fderiv ℝ (fun b => T (param e b)) a)) ∧
    ContDiffOn ℝ ∞ (fun z => vn n (T.symm z)) (ball 0 R₂)
  set G : ℕ → ℂ → ℂ := fun n z =>
    if h : ∃ T, Pr n T then vn n (h.choose.symm z) else 0
  have hG : ∀ᶠ n in atTop, ∃ T, Pr n T ∧ ∀ z, G n z = vn n (T.symm z) :=
    hsheet.mono fun n hn => ⟨hn.choose, hn.choose_spec, fun z => dif_pos hn⟩
  obtain ⟨r, hr, hrR, e, hesymm, he⟩ := exists_straightening (J := J) hJ.1 (fun n =>
    (hJn n).1) hA.structures hc.smooth
    hc.smooth_symm hc.target_subset (c₀ := c₀) (m := m) hR₂ hR₂s hc.equation (G := G)
    (hG.mono fun n ⟨T, hT, hGT⟩ => hT.2.2.2.2.congr fun z _ => hGT z)
    fun δ hδ => by
      filter_upwards [hG, hclose δ hδ] with n ⟨T, hT, hGT⟩ hn z hz
      have hy : T.symm z ∈ T.source := T.map_target (hT.1.symm ▸ hz)
      obtain ⟨hyP, hyv, -⟩ := (hT.2.1 _).1 hy
      rw [hGT z]
      refine hn _ hyP z (ball_subset_closedBall hz) hyv.le ?_
      rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hz)]
  set r₂ := r / 2
  have hr₂ : 0 < r₂ := half_pos hr
  have hr₂R : closedBall (0 : ℂ) r₂ ⊆ closedBall 0 R₂ :=
    closedBall_subset_closedBall ((half_le_self hr.le).trans hrR.le)
  have hinside : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) r₂, (e n).symm w ∈ ball (0 : ℂ) r := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hesymm r₂ hr₂] with n hn w hw
    have h1 := hn w (hr₂R hw)
    rw [id, dist_comm, dist_eq_norm] at h1
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' ((e n).symm w) w, show r = r₂ +
      r₂ from (add_halves r).symm]
  -- in the new coordinates it is holomorphic
  set Hf : ℕ → ℂ → ℂ := fun n w => G n ((e n).symm w) - c₀
  set good := fun n => ContinuousOn (Hf n) (closedBall 0 r₂) ∧
    DifferentiableOn ℂ (Hf n) (ball 0 r₂)
  have hgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [hG, he, hinside] with n ⟨T, hT, hGT⟩ ⟨hes, hebij, hehol⟩ hin
    have hball : ball (0 : ℂ) r ⊆ ball 0 R₂ := ball_subset_ball hrR.le
    have hGc : ContinuousOn (G n) (ball 0 R₂) :=
      (hT.2.2.2.2.congr fun z _ => hGT z).continuousOn
    refine ⟨(hGc.comp (e n).symm.continuous.continuousOn fun w hw => hball (hin w hw)).sub
      continuousOn_const, fun w hw => ?_⟩
    refine (DifferentiableAt.sub_const ?_ c₀).differentiableWithinAt
    set z := (e n).symm w
    have hz : z ∈ ball (0 : ℂ) r := hin w (ball_subset_closedBall hw)
    set q := T.symm z
    have hqT : q ∈ T.source := T.map_target (hT.1.symm ▸ hball hz)
    set C := chartAt (EuclideanHalfSpace 2) q
    have hC : C ∈ atlas (EuclideanHalfSpace 2) (Xn n) := chart_mem_atlas _ q
    have hqC : q ∈ C.source := mem_chart_source _ q
    set a := coord C q
    have ha : 0 < a.im := (coord_im_nonneg C q).lt_of_ne' fun h => by
      have hi := (hT.2.2.1 q hqT).1
      rw [← ModelWithCorners.compl_boundary] at hi
      exact hi ((coord_im_eq_zero_iff hC hqC).1 h)
    have hat : ofComplex a ∈ C.target := (coord_mem_half C hqC).2
    have hpa : param C a = q := param_coord C hqC
    set F := fun b => T (param C b)
    have hFa : F a = z := by simp only [F, hpa, q, T.right_inv (hT.1.symm ▸ hball hz)]
    set O := {b : ℂ | 0 < b.im ∧ ofComplex b ∈ C.target} ∩
      param C ⁻¹' (T.source ∩ T ⁻¹' ball 0 r)
    have hO : O ∈ 𝓝 a := inter_mem (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target C)).mem_nhds ⟨ha, hat⟩)
      (((continuousOn_param C).continuousAt ((isOpen_preimage_target C).mem_nhds hat)
        ).preimage_mem_nhds ((T.isOpen_inter_preimage isOpen_ball).mem_nhds (by
          rw [hpa]
          exact ⟨hqT, by rw [mem_preimage, T.right_inv (hT.1.symm ▸ hball hz)]; exact hz⟩)))
    have hcurve := (hA.curves n).isSurfaceCurveOn_param (hJn n) hC
    have hhol : ∀ b ∈ interior O, DifferentiableAt ℂ (e n ∘ F) b := by
      intro b hb
      obtain ⟨⟨hb0, hbt⟩, hbT, hbr⟩ := interior_subset hb
      obtain ⟨hFs, -⟩ := hT.2.2.2.1 C hC b hb0 hbt hbT
      have hFd : DifferentiableAt ℝ F b := hFs.differentiableAt (by simp)
      have hts : F b ∈ ϑ.source := hR₂s (ball_subset_closedBall (hball hbr))
      have hval : ∀ b' ∈ O, (⇑c ∘ un n ∘ param C) b' = ϑ (F b') ∧
          un n (param C b') ∈ c.source := fun b' hb' => by
        have h1 := (hT.2.2.1 _ hb'.2.1).2
        have h2 := hc.target_subset (ϑ.map_source (hR₂s
          (ball_subset_closedBall (hball hb'.2.2))))
        exact ⟨by show c (un n (param C b')) = _; rw [h1, c.right_inv h2],
          by rw [h1]; exact c.map_target h2⟩
      have hev : (⇑c ∘ un n ∘ param C) =ᶠ[𝓝 b] fun b' => ϑ (F b') := by
        filter_upwards [isOpen_interior.mem_nhds hb] with b' hb'
        exact (hval b' (interior_subset hb')).1
      have heq := hcurve.fderiv_chartAt_apply_I
        (show b ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ C.target}
        from ⟨hb0, hbt⟩) (a₀ := u (Φ.symm 0)) (hval b (interior_subset hb)).2
      have hϑd : DifferentiableAt ℝ ϑ (F b) :=
        (hc.smooth.differentiableOn (by simp)).differentiableAt (ϑ.open_source.mem_nhds hts)
      have hfd : fderiv ℝ (⇑c ∘ un n ∘ param C) b = (fderiv ℝ ϑ (F b)).comp (fderiv ℝ F b) := by
        rw [hev.fderiv_eq]
        exact fderiv_comp b hϑd hFd
      change fderiv ℝ (⇑c ∘ un n ∘ param C) b Complex.I = PathCoefficients.coefficients (Jn n)
        (u (Φ.symm 0)) ((vn n (param C b)).re, (⇑c ∘ un n ∘ param C) b)
          (fderiv ℝ (⇑c ∘ un n ∘ param C) b 1) at heq
      rw [hfd, (hval b (interior_subset hb)).1] at heq
      refine hehol F b hFd hbr ?_
      rw [hGT, show T.symm (F b) = param C b from T.left_inv hbT]
      exact heq
    have hA' : AnalyticAt ℂ (e n ∘ F) a :=
      DifferentiableOn.analyticAt (s := interior O)
        (fun b hb => (hhol b hb).differentiableWithinAt) (interior_mem_nhds.2 hO)
    have hne : deriv (e n ∘ F) a ≠ 0 := by
      intro h0
      obtain ⟨hFs, hFb⟩ := hT.2.2.2.1 C hC a ha hat (by rw [hpa]; exact hqT)
      have h1 := fderiv_comp a (hes.differentiable (by simp) (F a))
        (hFs.differentiableAt (by simp))
      have h2 : fderiv ℝ (⇑(e n) ∘ F) a 1 = 0 := by
        rw [(hA'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp [h0]
      rw [h1, ContinuousLinearMap.comp_apply] at h2
      exact one_ne_zero (hFb.1 (((hebij (F a)).1 (h2.trans (map_zero _).symm)).trans
        (map_zero _).symm))
    set L := (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph
      (⇑(e n) ∘ F)
    have hL : (L : ℂ → ℂ) = e n ∘ F :=
      (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph_coe
    have haL : a ∈ L.source :=
      (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
    have hLa : L a = w := by rw [hL, Function.comp_apply, hFa]; exact (e n).apply_symm_apply w
    have hwL : w ∈ L.target := hLa ▸ L.map_source haL
    have hsa : L.symm w = a := by rw [← hLa, L.left_inv haL]
    have hLd : DifferentiableAt ℂ L.symm w := (L.hasDerivAt_symm hwL hne (by
      rw [hsa, hL]; exact hA'.differentiableAt.hasDerivAt)).differentiableAt
    have hf : DifferentiableAt ℂ (fun b => vn n (param C b)) a :=
      ((hA.curves n).isStripMap.holomorphic C hC).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_preimage_target C)).mem_nhds ⟨ha, hat⟩)
    refine ((hsa.symm ▸ hf : DifferentiableAt ℂ (fun b => vn n (param C b)) (L.symm w)).comp w
      hLd).congr_of_eventuallyEq ?_
    filter_upwards [L.open_target.mem_nhds hwL, (L.continuousAt_symm hwL).preimage_mem_nhds
      (hsa.symm ▸ hO)] with w' hw' hbO
    have h1 : e n (F (L.symm w')) = w' := by
      have := L.right_inv hw'
      rwa [hL] at this
    show G n ((e n).symm w') = vn n (param C (L.symm w'))
    conv_lhs => rw [← h1]
    rw [Homeomorph.symm_apply_apply, hGT]
    exact congrArg (vn n) (T.left_inv hbO.2.1)
  have hHlim : ∀ η > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) r₂, ‖Hf n w - w ^ m‖ < η := by
    intro η hη
    obtain ⟨δ, hδ, hpowc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : ℂ) R₂).uniformContinuousOn_of_continuous
        (continuous_pow m).continuousOn) (η / 2) (half_pos hη)
    filter_upwards [hG, hclose (η / 2) (half_pos hη), hinside,
      Metric.tendstoUniformlyOn_iff.1 hesymm δ hδ] with n ⟨T, hT, hGT⟩ hn hin hen w hw
    set z := (e n).symm w
    have hz : z ∈ ball (0 : ℂ) R₂ := ball_subset_ball hrR.le (hin w hw)
    have hy : T.symm z ∈ T.source := T.map_target (hT.1.symm ▸ hz)
    obtain ⟨hyP, hyv, -⟩ := (hT.2.1 _).1 hy
    have h1 := hn _ hyP z (ball_subset_closedBall hz) hyv.le
      (by rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hz)])
    have h2 := hpowc z (ball_subset_closedBall hz) w (hr₂R hw)
      (by rw [dist_comm]; exact hen w (hr₂R hw))
    rw [dist_eq_norm] at h2
    calc ‖Hf n w - w ^ m‖ = ‖(vn n (T.symm z) - (c₀ + z ^ m)) + (z ^ m - w ^ m)‖ := by
          simp only [Hf, hGT, z]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  obtain ⟨b, g, hb, hglim, hg⟩ := exists_unfolded_inverse (D.order_pos i) hr₂ hgood hHlim
  have hr₀ : 0 < r₂ / 4 := by positivity
  have hr₂half : closedBall (0 : ℂ) (r₂ / 2) ⊆ closedBall 0 r₂ :=
    closedBall_subset_closedBall (half_le_self hr₂.le)
  have hr₀R : r₂ / 4 ≤ R₂ := ((div_le_self hr₂.le (by norm_num)).trans
    (half_le_self hr.le)).trans hrR.le
  refine ⟨r₂ / 4, hr₀, (hr₀R.trans hR₂R.le).trans_lt hc.radius.2.1,
    (closedBall_subset_closedBall hr₀R).trans hR₂s, b, fun n z => (e n).symm (g n z), hb, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hg, Metric.tendstoUniformlyOn_iff.1 hesymm (η / 2) (half_pos hη),
      Metric.tendstoUniformlyOn_iff.1 hglim (η / 2) (half_pos hη)] with n hgn hen hgl z hz
    refine (dist_triangle _ (g n z) _).trans_lt ?_
    exact (add_lt_add (hgl z hz) (hen _ (hr₂R (hr₂half (hgn.2.2 z hz).1)))).trans_eq (add_halves η)
  filter_upwards [hg, hinside, hG] with n hgn hin ⟨T, hT, hGT⟩
  have hθc : ContinuousOn (fun z => (e n).symm (g n z)) (closedBall 0 (r₂ / 4)) :=
    (e n).symm.continuous.comp_continuousOn hgn.1
  have hmem : ∀ z ∈ closedBall (0 : ℂ) (r₂ / 4), (e n).symm (g n z) ∈ ball (0 : ℂ) R₂ :=
    fun z hz => ball_subset_ball hrR.le (hin _ (hr₂half (hgn.2.2 z hz).1))
  refine ⟨hθc, fun z => T.symm ((e n).symm (g n z)),
    T.continuousOn_symm.comp hθc fun z hz => hT.1.symm ▸ hmem z hz, ?_, fun z hz => ?_⟩
  · intro a ha a' ha' hab
    exact hgn.2.1 ha ha' ((e n).symm.injective
      (T.symm.injOn (show _ ∈ T.target from hT.1.symm ▸ hmem a ha)
        (show _ ∈ T.target from hT.1.symm ▸ hmem a' ha') hab))
  have hy : T.symm ((e n).symm (g n z)) ∈ T.source := T.map_target (hT.1.symm ▸ hmem z hz)
  refine ⟨hR₂s (ball_subset_closedBall (hmem z hz)), (hT.2.2.1 _ hy).1, ((hT.2.1 _).1 hy).1, ?_,
    by rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hmem z hz)]⟩
  have hval := (hgn.2.2 z hz).2
  simp only [Hf, hGT] at hval
  linear_combination hval

end IsEmbeddedApproximationOn

end BorderedFloer.Strips
