/-
The velocities of the points of the tuples of a holomorphic disc are bounded.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Bounds for the velocities of the points of a disc

A holomorphic disc of unordered tuples moves in a family of charts. Where two points of a tuple
meet their velocities are not bounded. But the curve that is swept out by the tuples is smooth
there, and it moves with bounded speed: the velocities are bounded up to motions along the disc.

## Main results

* `FloerAnalysis.GenericCurves.exists_bound_pointVelocity`: near simple points.
* `FloerAnalysis.GenericCurves.exists_norm_pointVelocity_le`: along a clean disc.
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology
open FloerAnalysis.TR hiding stripMap
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ}
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ φ' : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {r r' : ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The only point of a tuple in a disc, in terms of its coordinate. -/
theorem exists_points_eq_symm_coordinate {s : SymmetricProductSpace S d}
    (hs : s ∈ onePoint φ c r d) : ∃ t, points s = φ.symm (c + coordinate φ c r s) ::ₘ t ∧
      φ.symm (c + coordinate φ c r s) ∈ φ.source ∧
      φ (φ.symm (c + coordinate φ c r s)) = c + coordinate φ c r s ∧
      ∀ q ∈ t, q ∈ φ.source → r < ‖φ q - c‖ := by
  obtain ⟨q, t, hq, hqs, hqr, ht⟩ := hs
  rw [coordinate_eq hq hqs hqr ht, add_sub_cancel, φ.left_inv hqs]
  exact ⟨t, hq, hqs, rfl, ht⟩

/-- The only point of a tuple in a disc, in another chart, is a zero of the local polynomial. -/
private theorem eventually_localPoly_eq_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target)
    (hc' : closedBall c' r' ⊆ φ'.target) {s : SymmetricProductSpace S d}
    (hs : s ∈ onePoint φ c r d) (hp' : φ.symm (c + coordinate φ c r s) ∈ φ'.source)
    (hpr : ‖φ' (φ.symm (c + coordinate φ c r s)) - c'‖ < r') :
    ∀ᶠ t in 𝓝 s, localPoly φ' c' r' t (φ' (φ.symm (c + coordinate φ c r t))) = 0 := by
  obtain ⟨-, -, h0, h1, -⟩ := exists_points_eq_symm_coordinate hs
  have h2 := (isOpen_onePoint (d := d) hc).mem_nhds hs
  have h3 : ContinuousAt (fun t => φ.symm (c + coordinate φ c r t)) s :=
    ContinuousAt.comp (g := φ.symm) (f := fun t => c + coordinate φ c r t) (x := s)
      (φ.continuousAt_symm (h1 ▸ φ.map_source h0))
        (continuousAt_const.add ((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt h2))
  filter_upwards [h2, h3.eventually ((φ'.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hp', mem_ball_iff_norm.2 hpr⟩)] with t ht ht'
  obtain ⟨_, h4, -⟩ := exists_points_eq_symm_coordinate ht
  rw [localPoly_eq_zero_iff hc' ht'.2, φ'.left_inv ht'.1, h4]
  exact Multiset.mem_cons_self _ _

/-- The velocity of the only point of a tuple in a disc, in terms of the local polynomial. -/
private theorem fderiv_localPoly_mul_pointVelocity
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc' : closedBall c' r' ⊆ φ'.target)
    {w : ℂ → SymmetricProductSpace S d} {ζ : ℂ} (hw : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) w ζ)
    (hs : w ζ ∈ onePoint φ c r d) {p : S} (hp : φ.symm (c + coordinate φ c r (w ζ)) = p)
    (hp' : p ∈ φ'.source) (hpr : ‖φ' p - c'‖ < r')
    (hP : DifferentiableAt ℂ (fun a : ℂ × ℂ => localPoly φ' c' r' (w a.1) a.2) (ζ, φ' p))
    {x : ℝ × ℝ} {v₀ : Fin d → ℂ} (hq : Φ (x, v₀) = w ζ)
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun v => Φ (x, v)) v₀)
    (hK : DifferentiableAt ℝ (fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ (x, b.1)) b.2)
      (v₀, φ' p)) (v : Fin d → ℂ) :
    fderiv ℂ (fun a : ℂ × ℂ => localPoly φ' c' r' (w a.1) a.2) (ζ, φ' p) (1, 0) *
        pointVelocity Φ φ c r (x, v₀) v =
      fderiv ℝ (fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ (x, b.1)) b.2) (v₀, φ' p)
        (v, 0) * deriv (fun ζ => coordinate φ c r (w ζ)) ζ := by
  obtain ⟨-, -, hps, hpc, -⟩ := exists_points_eq_symm_coordinate hs
  have h0 := eventually_localPoly_eq_zero hφ hc hc' hs (hp ▸ hp') (hp ▸ hpr)
  rw [hp] at hps hpc
  have hco := (contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint (d := d) hc).mem_nhds hs)
  -- the change of coordinates
  have hψ : HasDerivAt (φ' ∘ φ.symm) (deriv (φ' ∘ φ.symm) (φ p)) (c + coordinate φ c r (w ζ)) := by
    rw [← hpc]
    refine DifferentiableAt.hasDerivAt (mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (φ p) ?_ ((contMDiffAt_symm_of_mem_maximalAtlas hφ
        (φ.map_source hps)).mdifferentiableAt (by simp))))
    rw [φ.left_inv hps]
    exact (contMDiffAt_of_mem_maximalAtlas hφ' hp').mdifferentiableAt (by simp)
  set ψ' := deriv (φ' ∘ φ.symm) (φ p)
  have hψ0 : (φ' ∘ φ.symm) (c + coordinate φ c r (w ζ)) = φ' p := congrArg φ' hp
  -- the motion along the curve
  have h1 : HasDerivAt (fun ζ => coordinate φ c r (w ζ))
      (deriv (fun ζ => coordinate φ c r (w ζ)) ζ) ζ :=
    (mdifferentiableAt_iff_differentiableAt.1
      ((hco.mdifferentiableAt (by simp)).comp ζ hw)).hasDerivAt
  have h2 : HasDerivAt (fun ζ => (ζ, (φ' ∘ φ.symm) (c + coordinate φ c r (w ζ))))
      (1, ψ' * deriv (fun ζ => coordinate φ c r (w ζ)) ζ) ζ :=
    (hasDerivAt_id ζ).prodMk (hψ.comp ζ (h1.const_add c))
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq ζ hP.hasFDerivAt h2 (Prod.ext rfl hψ0.symm)
  have h4 := h3.unique ((hasDerivAt_const ζ (0 : ℂ)).congr_of_eventuallyEq
    (hw.continuousAt.eventually h0))
  -- the motion along the fields
  have h5 : HasFDerivAt (fun v => coordinate φ c r (Φ (x, v))) (pointVelocity Φ φ c r (x, v₀))
      v₀ := by
    have h6 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (coordinate φ c r) (Φ (x, v₀)) := by
      rw [hq]
      exact ⟨hco.1, (hco.2.restrict_scalars ℝ).of_le le_top⟩
    exact (mdifferentiableAt_iff_differentiableAt.1
      ((h6.mdifferentiableAt (by simp)).comp v₀ hΦ)).hasFDerivAt
  have h6 : HasFDerivAt (fun v => (v, (φ' ∘ φ.symm) (c + coordinate φ c r (Φ (x, v)))))
      ((ContinuousLinearMap.id ℝ _).prod (ψ' • pointVelocity Φ φ c r (x, v₀))) v₀ :=
    (hasFDerivAt_id v₀).prodMk (HasDerivAt.comp_hasFDerivAt_of_eq v₀ hψ (h5.const_add c)
      (by rw [hq]))
  have h7 := HasFDerivAt.comp (g := fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ (x, b.1)) b.2)
    (g' := fderiv ℝ (fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ (x, b.1)) b.2) (v₀, φ' p))
    v₀ (by rw [hq, hψ0]; exact hK.hasFDerivAt) h6
  have h8 := h7.unique ((hasFDerivAt_const (0 : ℂ) v₀).congr_of_eventuallyEq
    (hΦ.continuousAt.eventually (p := fun t =>
      localPoly φ' c' r' t (φ' (φ.symm (c + coordinate φ c r t))) = 0) (by beta_reduce; rwa [hq])))
  -- both derivatives in the variable of the polynomial
  have h9 := (HasFDerivAt.comp (φ' p) hK.hasFDerivAt (hasFDerivAt_prodMk_right v₀ (φ' p))).unique
    (((hP.hasFDerivAt.comp (φ' p) (hasFDerivAt_prodMk_right ζ (φ' p))).restrictScalars ℝ
      ).congr_of_eventuallyEq (.of_forall fun z => by
        simp only [Function.comp_apply, hq]))
  set P := fderiv ℂ (fun a : ℂ × ℂ => localPoly φ' c' r' (w a.1) a.2) (ζ, φ' p)
  set K := fderiv ℝ (fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ (x, b.1)) b.2) (v₀, φ' p)
  have h10 (z : ℂ) : P (0, z) = z * P (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have h11 (z : ℂ) : K (0, z) = P (0, z) := DFunLike.congr_fun h9 z
  have h12 (a : ℂ) : P (1, a) = P (1, 0) + P (0, a) := by rw [← map_add]; simp
  have h13 (a : ℂ) : K (v, a) = K (v, 0) + K (0, a) := by rw [← map_add]; simp
  have h14 : K (v, ψ' * pointVelocity Φ φ c r (x, v₀) v) = 0 := DFunLike.congr_fun h8 v
  rw [h12, h10] at h4
  rw [h13, h11, h10] at h14
  linear_combination pointVelocity Φ φ c r (x, v₀) v * h4 -
    deriv (fun ζ => coordinate φ c r (w ζ)) ζ * h14

/-- **Near a clean point** the velocities are bounded by the motion along the disc. -/
private theorem exists_norm_pointVelocity_le_of_clean (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc' : closedBall c' r' ⊆ φ'.target) {p₀ : S}
    (hp' : p₀ ∈ φ'.source) (hpr : ‖φ' p₀ - c'‖ < r')
    (hs : ∀ q ∈ points (stripForm u (ζ₀.re, ζ₀.im)), q ∈ φ'.source → ‖φ' q - c'‖ ≠ r')
    {F : ℂ × ℂ →L[ℂ] ℂ} (hF : HasFDerivAt (fun a : ℂ × ℂ =>
      localPoly φ' c' r' (stripForm u (a.1.re, a.1.im)) a.2) F (ζ₀, φ' p₀)) (hF0 : F (1, 0) ≠ 0) :
    ∃ C, ∀ᶠ a : ℂ × S in 𝓝 (ζ₀, p₀), ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → stripForm u (a.1.re, a.1.im) ∈ onePoint φ c r d →
      φ.symm (c + coordinate φ c r (stripForm u (a.1.re, a.1.im))) = a.2 → ∀ v,
        ‖pointVelocity Φ φ c r ((a.1.re, a.1.im), CR.rep ξ (a.1.re, a.1.im)) v‖ ≤ C * ‖v‖ *
          ‖deriv (fun ζ => coordinate φ c r (stripForm u (ζ.re, ζ.im))) a.1‖ := by
  have hstrip (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) : (ζ.re, ζ.im) ∈ strip :=
    ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
  have hopen : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  obtain ⟨w, hw⟩ : ∃ w : ℂ → SymmetricProductSpace S d, w = fun ζ => stripForm u (ζ.re, ζ.im) :=
    ⟨_, rfl⟩
  have hw' (ζ) : stripForm u (ζ.re, ζ.im) = w ζ := (congrFun hw ζ).symm
  have hdw (ζ) (hζ : ζ ∈ verticalStrip 0 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω w ζ :=
    hw ▸ contMDiffAt_stripForm hhol hζ
  simp_rw [hw'] at hF hs ⊢
  -- the local polynomial along the disc
  have hP : ContDiffAt ℂ ω (fun a : ℂ × ℂ => localPoly φ' c' r' (w a.1) a.2) (ζ₀, φ' p₀) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ζ₀, φ' p₀)
      (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ' c' r' a.1 a.2)
      (f := fun a : ℂ × ℂ => (w a.1, a.2)) (contMDiffAt_localPoly hφ' hc' hs (φ' p₀))
      (((hdw ζ₀ hζ₀).comp (ζ₀, φ' p₀) contDiffAt_fst.contMDiffAt).prodMk
        contDiffAt_snd.contMDiffAt))
  have hP1 : ∀ᶠ a in 𝓝 (ζ₀, φ' p₀), ‖F (1, 0)‖ / 2 <
      ‖fderiv ℂ (fun a : ℂ × ℂ => localPoly φ' c' r' (w a.1) a.2) a (1, 0)‖ := by
    refine (((hP.fderiv_right (m := ω) (by simp)).clm_apply
      contDiffAt_const).continuousAt.norm).eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hF.fderiv]
    exact half_lt_self (norm_pos_iff.2 hF0)
  -- the local polynomial in the chart family
  obtain ⟨q, hq⟩ : ∃ q : ℂ → (ℝ × ℝ) × (Fin d → ℂ),
    q = fun ζ => ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) := ⟨_, rfl⟩
  have hq' (ζ) : ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) = q ζ := (congrFun hq ζ).symm
  have hqV (ζ) (hζ : ζ ∈ verticalStrip 0 1) : q ζ ∈ V :=
    hq ▸ h.subset_source ⟨hstrip ζ hζ, hξ.mem_ball _⟩
  have hqw (ζ) (hζ : ζ ∈ verticalStrip 0 1) : Φ (q ζ) = w ζ := by
    rw [← hq', ← hw', hξ.2 _ (hstrip ζ hζ)]
  have hK : ContDiffAt ℝ ∞ (fun b : ((ℝ × ℝ) × (Fin d → ℂ)) × ℂ => localPoly φ' c' r' (Φ b.1) b.2)
      (q ζ₀, φ' p₀) := by
    have h1 := contMDiffAt_localPoly hφ' hc' (s := Φ (q ζ₀)) (by rwa [hqw ζ₀ hζ₀]) (φ' p₀)
    have h2 : ContMDiffAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun a : SymmetricProductSpace S d × ℂ => localPoly φ' c' r' a.1 a.2)
        (Φ (q ζ₀), φ' p₀) := ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
    have h3 := h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (hqV ζ₀ hζ₀))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (q ζ₀, φ' p₀)
      (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ' c' r' a.1 a.2)
      (f := fun b : ((ℝ × ℝ) × (Fin d → ℂ)) × ℂ => (Φ b.1, b.2)) h2
      ((h3.comp (q ζ₀, φ' p₀) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt))
  obtain ⟨C, hC⟩ : ∃ C, ‖fderiv ℝ (fun b : ((ℝ × ℝ) × (Fin d → ℂ)) × ℂ =>
    localPoly φ' c' r' (Φ b.1) b.2) (q ζ₀, φ' p₀)‖ < C := exists_gt _
  have hK1 := ((hK.fderiv_right (m := ∞) (by simp)).continuousAt.norm.eventually
    (gt_mem_nhds hC)).and ((hK.of_le (m := 1) (by simp)).eventually (by simp))
  have hqc : ContinuousAt (fun a : ℂ × S => (q a.1, φ' a.2)) (ζ₀, p₀) := by
    refine ContinuousAt.prodMk (ContinuousAt.comp (x := (ζ₀, p₀)) (g := q) (f := Prod.fst) ?_
      continuousAt_fst) (ContinuousAt.comp (x := (ζ₀, p₀)) (g := φ') (f := Prod.snd)
        (φ'.continuousAt hp') continuousAt_snd)
    rw [hq]
    refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp (g := CR.rep ξ)
      (f := fun ζ : ℂ => (ζ.re, ζ.im)) ((CR.continuousOn_rep ξ).continuousAt ?_) (by fun_prop))
    exact prod_mem_nhds (Icc_mem_nhds hζ₀.1 hζ₀.2) univ_mem
  have hwc : ContinuousAt (fun a : ℂ × S => (a.1, φ' a.2)) (ζ₀, p₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := (ζ₀, p₀)) (g := φ') (f := Prod.snd)
      (φ'.continuousAt hp') continuousAt_snd)
  refine ⟨C / (‖F (1, 0)‖ / 2), ?_⟩
  filter_upwards [hqc.eventually hK1, hwc.eventually (hP1.and ((hP.of_le (m := 1) (by
    simp)).eventually (by simp))), continuousAt_fst.eventually (hopen.mem_nhds hζ₀),
    continuousAt_snd.eventually ((φ'.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hp', mem_ball_iff_norm.2 hpr⟩)] with a ha1 ha2 ha3 ha4 φ hφ c r hc hs hp v
  have hΦ := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (hqV a.1 ha3))).mdifferentiableAt
    (by simp)
  have hd := ha1.2.differentiableAt one_ne_zero
  rw [← hq'] at hΦ hd
  have h1 : HasFDerivAt (fun v : Fin d → ℂ => ((a.1.re, a.1.im), v))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (CR.rep ξ (a.1.re, a.1.im)) :=
    hasFDerivAt_prodMk_right _ _
  have h2 : HasFDerivAt (fun b : (Fin d → ℂ) × ℂ => (((a.1.re, a.1.im), b.1), b.2))
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)).prodMap (ContinuousLinearMap.id ℝ ℂ))
      (CR.rep ξ (a.1.re, a.1.im), φ' a.2) :=
    HasFDerivAt.prodMap (CR.rep ξ (a.1.re, a.1.im), φ' a.2) h1 (hasFDerivAt_id _)
  have h3 := HasFDerivAt.comp (CR.rep ξ (a.1.re, a.1.im), φ' a.2) hd.hasFDerivAt h2
  have h4 := congrArg norm (fderiv_localPoly_mul_pointVelocity (Φ := Φ) hφ hc hφ' hc'
    ((hdw a.1 ha3).mdifferentiableAt (by simp)) hs hp ha4.1 (mem_ball_iff_norm.1 ha4.2)
    (ha2.2.differentiableAt one_ne_zero) (x := (a.1.re, a.1.im))
    (v₀ := CR.rep ξ (a.1.re, a.1.im)) (by rw [hq', hqw _ ha3])
    (hΦ.comp _ h1.differentiableAt.mdifferentiableAt) h3.differentiableAt v)
  have h5 : fderiv ℝ (fun b : (Fin d → ℂ) × ℂ => localPoly φ' c' r' (Φ ((a.1.re, a.1.im), b.1)) b.2)
      (CR.rep ξ (a.1.re, a.1.im), φ' a.2) (v, 0) = fderiv ℝ (fun b : ((ℝ × ℝ) × (Fin d → ℂ)) × ℂ =>
        localPoly φ' c' r' (Φ b.1) b.2) (((a.1.re, a.1.im), CR.rep ξ (a.1.re, a.1.im)), φ' a.2)
          ((0, v), 0) := DFunLike.congr_fun h3.fderiv (v, 0)
  have h6 := ContinuousLinearMap.le_of_opNorm_le _ (hq' a.1 ▸ ha1.1.le) ((0, v), (0 : ℂ))
  rw [h5, norm_mul, norm_mul] at h4
  rw [Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero, max_eq_right (norm_nonneg v),
    max_eq_left (norm_nonneg v)] at h6
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (half_pos (norm_pos_iff.2 hF0)), mul_comm]
  exact (mul_le_mul_of_nonneg_right ha2.1.le (norm_nonneg _)).trans
    (h4.trans_le (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)))

/-- Where the tuples are in a closed set of tuples with one point in a disc of the surface, the
velocities of this point are bounded. -/
theorem exists_bound_pointVelocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {N : Set (SymmetricProductSpace S d)} (hN : IsClosed N)
    (hN' : N ⊆ onePoint φ c r d) :
    ∃ C, ∀ q ∈ strip, stripForm u q ∈ N → ‖pointVelocity Φ φ c r (q, CR.rep ξ q)‖ ≤ C := by
  obtain ⟨r₀, hr₀, hle⟩ := hξ.1
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r₀ with hB₀
  have hB₀c : IsCompact B₀ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 r₀)
  have hB₀V : B₀ ⊆ V := fun b hb => h.subset_source
    ⟨⟨hb.1.1, mem_univ _⟩, closedBall_subset_ball hr₀ hb.2⟩
  have hBc : IsCompact (B₀ ∩ Φ ⁻¹' N) := hB₀c.of_isClosed_subset
    ((h.contMDiffOn.continuousOn.mono hB₀V).preimage_isClosed_of_isClosed hB₀c.isClosed hN)
    inter_subset_left
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn
    ((contDiffOn_pointVelocity h hφ hc).continuousOn.mono fun b hb => ⟨hB₀V hb.1, hN' hb.2⟩)
  refine ⟨C, fun q hq hqN => ?_⟩
  -- the chart family does not depend on the time beyond `R`
  have hqV : (q, CR.rep ξ q) ∈ V := h.subset_source ⟨hq, hξ.mem_ball q⟩
  have hV : ∀ᶠ v in 𝓝 (CR.rep ξ q), (q, v) ∈ V :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.isOpen_source.mem_nhds hqV)
  obtain ⟨t, ht, hΦ⟩ : ∃ t ∈ Icc (-(R + 1)) (R + 1),
      ∀ᶠ v in 𝓝 (CR.rep ξ q), Φ (q, v) = Φ ((q.1, t), v) := by
    have hR := h.time_nonneg
    rcases lt_or_ge (R + 1) q.2 with hq2 | hq2
    · exact ⟨R + 1, ⟨by linarith, le_rfl⟩, hV.mono fun v hv =>
        (h.static_pos (q, v) (R + 1) hv (by simp only; linarith) (by linarith)).2⟩
    rcases lt_or_ge q.2 (-(R + 1)) with hq3 | hq3
    · exact ⟨-(R + 1), ⟨le_rfl, by linarith⟩, hV.mono fun v hv =>
        (h.static_neg (q, v) (-(R + 1)) hv (by simp only; linarith) (by linarith)).2⟩
    · exact ⟨q.2, ⟨hq3, hq2⟩, .of_forall fun _ => rfl⟩
  have hb := hC ((q.1, t), CR.rep ξ q) ⟨⟨⟨hq.1, ht⟩, mem_closedBall_zero_iff.2 (hle q)⟩, by
    rwa [mem_preimage, ← hΦ.self_of_nhds, ← hξ.2 q hq]⟩
  rwa [pointVelocity, Filter.EventuallyEq.fderiv_eq (hΦ.mono fun v hv =>
    congrArg (coordinate φ c r) hv)]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
open Polynomial in
/-- The local polynomial has a double zero at a double point of the tuple. -/
private theorem hasDerivAt_localPoly_of_mem {s : SymmetricProductSpace S d} {q : S} {t : Multiset S}
    (hs : points s = q ::ₘ t) (hq : q ∈ t) (hqs : q ∈ φ.source) (hqr : ‖φ q - c‖ < r) :
    HasDerivAt (localPoly φ c r s) 0 (φ q) := by
  classical
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hq
  set Q : ℂ[X] := (t.map fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then X - C (φ p) else 1).prod
  have h (z : ℂ) : localPoly φ c r s z = (z - φ q) ^ 2 * Q.eval z := by
    rw [localPoly, hs, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      if_pos ⟨hqs, hqr⟩, ← mul_assoc, ← sq, eval_multiset_prod, Multiset.map_map]
    refine congrArg (fun x => _ * Multiset.prod x) (Multiset.map_congr rfl fun p _ => ?_)
    rw [Function.comp_apply]
    split_ifs <;> simp
  rw [funext h]
  exact ((((hasDerivAt_id (φ q)).sub_const (φ q)).pow 2).mul
    (Q.hasDerivAt (φ q))).congr_deriv (by simp)

omit [Nonempty S] in
/-- A small disc about a point without the points of a given tuple. -/
private theorem exists_disc_of_notMem {q : S} {t : Multiset S} (hq : q ∉ t) :
    ∃ r > 0, closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
      ∀ q' ∈ t, q' ∉ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r := by
  classical
  have h1 : IsOpen {q' | q' ∉ t} := by
    have h2 := (t.toFinset.finite_toSet.isClosed (X := S)).isOpen_compl
    convert h2 using 1
    ext
    simp
  obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1
    (((chartAt ℂ q).isOpen_inter_preimage_symm h1).mem_nhds ⟨mem_chart_target ℂ q, by
      rwa [mem_preimage, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]⟩)
  refine ⟨r, hr, fun z hz => (h2 hz).1, ?_⟩
  rintro _ hq' ⟨z, hz, rfl⟩
  exact (h2 hz).2 hq'

/-- The velocities of the points in the part `O` of the curve of the disc `u` are bounded, up to
motions along the disc. -/
private def HasVelocityBound (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (ξ : StripSections d p) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (z : S)
    (O : Set (ℂ × S)) : Prop :=
  ∃ (C : ℝ) (D : Set (OpenPartialHomeomorph S ℂ × ℂ × ℝ)), D.Finite ∧
    (∀ k ∈ D, k.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall k.2.1 k.2.2 ⊆ k.1.target ∧
      z ∉ k.1.symm '' closedBall k.2.1 k.2.2) ∧
    ∀ ζ ∈ verticalStrip 0 1, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d →
      (stripMap ζ, φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im)))) ∈ O →
      let q : (ℝ × ℝ) × (Fin d → ℂ) := ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
      (∀ v, ‖pointVelocity Φ φ c r q v‖ ≤
        C * ‖v‖ * ‖deriv (fun ζ => coordinate φ c r (stripForm u (ζ.re, ζ.im))) ζ‖) ∨
      ∃ k ∈ D, stripForm u (ζ.re, ζ.im) ∈ onePoint k.1 k.2.1 k.2.2 d ∧
        φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im))) =
          k.1.symm (k.2.1 + coordinate k.1 k.2.1 k.2.2 (stripForm u (ζ.re, ζ.im))) ∧
        ∀ v, ‖pointVelocity Φ k.1 k.2.1 k.2.2 q v‖ ≤ C * ‖v‖

omit [RiemannSurface S] [Nonempty S] in
/-- A condition on tuples near one in the disc, and on points near a given one. -/
private theorem eventually_diskExtension {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    {P : SymmetricProductSpace S d → Prop} (hP : ∀ᶠ s in 𝓝 (diskExtension u w), P s) (q : S)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : ∀ᶠ a : ℂ × S in 𝓝[closedBall 0 1 ×ˢ univ] (w, q),
      P (diskExtension u a.1) ∧ a.2 ∈ (chartAt ℂ q).source ∧
        ‖chartAt ℂ q a.2 - chartAt ℂ q q‖ < r₀ := by
  have h1 : ContinuousWithinAt (diskExtension u ∘ Prod.fst) (closedBall 0 1 ×ˢ (univ : Set S))
      (w, q) := (StripDisc.continuousOn_diskExtension w hw).comp continuousWithinAt_fst
    fun a ha => ha.1
  exact (h1.eventually hP).and ((continuousWithinAt_snd.eventually
    (((chartAt ℂ q).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ q, mem_ball_self hr₀⟩)).mono fun a ha => ⟨ha.1, mem_ball_iff_norm.1 ha.2⟩)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The tuple at a point of the plane that is in the strip. -/
private theorem stripForm_re_im (ζ : ℂ) :
    stripForm u (ζ.re, ζ.im) = diskExtension u (stripMap ζ) :=
  congrArg (fun z => diskExtension u (stripMap z)) (re_add_im ζ)

omit [Nonempty S] in
/-- Near a pair of a parameter and a point that is not in its tuple there is nothing to bound. -/
private theorem hasVelocityBound_of_notMem {z q : S} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    (hq : q ∉ points (diskExtension u w)) :
    ∃ O ∈ 𝓝[closedBall 0 1 ×ˢ univ] (w, q), HasVelocityBound Φ ξ u z O := by
  classical
  obtain ⟨r₀, hr₀, hc₀, hd⟩ := exists_disc_of_notMem hq
  have h1 (q') (h : q' ∈ points (diskExtension u w)) (hs : q' ∈ (chartAt ℂ q).source) :
      r₀ < ‖chartAt ℂ q q' - chartAt ℂ q q‖ := not_le.1 fun hle =>
    hd q' h ⟨_, mem_closedBall_iff_norm.2 hle, (chartAt ℂ q).left_inv hs⟩
  refine ⟨_, eventually_diskExtension hw (eventually_countP_eq hc₀ fun q' h hs =>
    (h1 q' h hs).ne') q hr₀, 0, ∅, finite_empty, by simp, fun ζ hζ φ hφ c r hc hs ha => ?_⟩
  obtain ⟨t, ht, -⟩ := exists_points_eq_symm_coordinate hs
  rw [stripForm_re_im] at ht ha
  refine absurd ha.1.2 (ne_of_gt ?_)
  rw [Multiset.countP_eq_zero.2 fun q' h h' => h'.2.not_gt (h1 q' h h'.1), Multiset.countP_pos]
  exact ⟨_, ht ▸ Multiset.mem_cons_self _ _, ha.2⟩

/-- The velocities are bounded near a simple point of a tuple that is not `z`. -/
private theorem hasVelocityBound_of_simple (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) [CompactSpace S] {z q : S} {t : Multiset S} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (hq : points (diskExtension u w) = q ::ₘ t) (hqt : q ∉ t)
    (hqz : q ≠ z) : ∃ O ∈ 𝓝[closedBall 0 1 ×ˢ univ] (w, q), HasVelocityBound Φ ξ u z O := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨r₀, hr₀, hc₀, hd⟩ := exists_disc_of_notMem (t := z ::ₘ t)
    (Multiset.mem_cons.not.2 (not_or.2 ⟨hqz, hqt⟩))
  have h1 : diskExtension u w ∈ onePoint (chartAt ℂ q) (chartAt ℂ q q) r₀ d := by
    refine ⟨q, t, hq, mem_chart_source ℂ q, by rwa [sub_self, norm_zero], fun q' h hs =>
      not_le.1 fun hle => hd q' (Multiset.mem_cons_of_mem h)
        ⟨_, mem_closedBall_iff_norm.2 hle, (chartAt ℂ q).left_inv hs⟩⟩
  obtain ⟨N, hN, hNc, hN'⟩ := exists_mem_nhds_isClosed_subset ((isOpen_onePoint hc₀).mem_nhds h1)
  obtain ⟨C, hC⟩ :=
    exists_bound_pointVelocity h hξ (IsManifold.chart_mem_maximalAtlas q) hc₀ hNc hN'
  refine ⟨_, eventually_diskExtension hw hN q hr₀, C, {(chartAt ℂ q, chartAt ℂ q q, r₀)},
    finite_singleton _, ?_, fun ζ hζ φ hφ c r hc hs ha => .inr ⟨_, rfl, ?_⟩⟩
  · rintro _ rfl
    exact ⟨IsManifold.chart_mem_maximalAtlas q, hc₀, hd z (Multiset.mem_cons_self _ _)⟩
  · obtain ⟨t₁, h3, -⟩ := exists_points_eq_symm_coordinate hs
    have h4 : stripForm u (ζ.re, ζ.im) ∈ N := stripForm_re_im (u := u) ζ ▸ ha.1
    obtain ⟨t₂, h5, -, -, h6⟩ := exists_points_eq_symm_coordinate (hN' h4)
    refine ⟨hN' h4, ?_, fun v => ContinuousLinearMap.le_of_opNorm_le _
      (hC (ζ.re, ζ.im) ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩ h4) v⟩
    refine (Multiset.mem_cons.1 (h5 ▸ h3 ▸ Multiset.mem_cons_self _ _)).resolve_right fun h7 =>
      (h6 _ h7 ha.2.1).not_gt ha.2.2

/-- The velocities are bounded near a clean point that is `z` or a multiple point of its tuple. -/
private theorem hasVelocityBound_of_clean (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {z q : S} {t : Multiset S} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    (hq : points (stripForm u (ζ₀.re, ζ₀.im)) = q ::ₘ t) (hqt : q ∈ t ∨ q = z)
    (hc : IsCleanPoint z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ₀ q) :
    ∃ O ∈ 𝓝 (stripMap ζ₀, q), HasVelocityBound Φ ξ u z O := by
  obtain ⟨φ', hφ', c', r', hc', hqs, hqr, hne, F, hF, hF0, hF1⟩ := hc
  obtain ⟨C, hC⟩ := exists_norm_pointVelocity_le_of_clean h hhol hξ hζ₀ hφ' hc' hqs hqr hne hF (by
    obtain hqt | rfl := hqt
    · have h1 := (hF.comp_hasDerivAt (φ' q) ((hasDerivAt_const (φ' q) ζ₀).prodMk
        (hasDerivAt_id _))).unique (hasDerivAt_localPoly_of_mem hq hqt hqs hqr)
      refine fun h2 => hF0 (ContinuousLinearMap.ext fun a => ?_)
      rw [show a = a.1 • ((1, 0) : ℂ × ℂ) + a.2 • (0, 1) by simp, map_add, map_smul, map_smul, h2]
      simpa using .inr h1
    · exact (hF1 rfl).1)
  have h1 : ContinuousAt stripInv (stripMap ζ₀) :=
    (differentiableOn_stripInv.continuousOn).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_stripMap_lt hζ₀.1 hζ₀.2)))
  have h2 (ζ) (hζ : ζ ∈ verticalStrip 0 1) : stripInv (stripMap ζ) = ζ :=
    stripInv_stripMap (Ioo_subset_Icc_self hζ)
  have h3 : Tendsto (fun a : ℂ × S => (stripInv a.1, a.2)) (𝓝 (stripMap ζ₀, q)) (𝓝 (ζ₀, q)) := by
    have h4 := (ContinuousAt.comp (x := (stripMap ζ₀, q)) (f := Prod.fst) h1
      continuousAt_fst).prodMk (continuousAt_snd (X := ℂ) (Y := S))
    rwa [ContinuousAt, Function.comp_apply, h2 ζ₀ hζ₀] at h4
  refine ⟨_, h3.eventually hC, C, ∅, finite_empty, by simp, fun ζ hζ φ hφ c r hc hs ha => .inl ?_⟩
  have h4 := ha φ hφ c r hc
  simp only [h2 ζ hζ] at h4
  exact h4 hs trivial

variable [CompactSpace S] {a b : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- The points of a tuple on disjoint circles are different. -/
private theorem notMem_of_mem_torus {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {s : SymmetricProductSpace S d} (hs : s ∈ torus (range ∘ c)) {q : S} {t : Multiset S}
    (hq : points s = q ::ₘ t) : q ∉ t ∧ ∃ i, q ∈ range (c i) := by
  obtain ⟨f, hf, rfl⟩ := hs
  have h1 : (points (SymmetricProductSpace.mk f)).Nodup := nodup_points_mk.2 fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) (hf i) (hij ▸ hf j)
  obtain ⟨i, rfl⟩ := mem_points_mk.1 (hq ▸ Multiset.mem_cons_self q t)
  exact ⟨(Multiset.nodup_cons.1 (hq ▸ h1)).1, i, hf i⟩

/-- **The velocities are bounded**, up to motions along the disc, also near its branch points. -/
theorem exists_norm_pointVelocity_le (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {z : S} (hza : ∀ i, z ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ (C : ℝ) (D : Set (OpenPartialHomeomorph S ℂ × ℂ × ℝ)), D.Finite ∧
      (∀ k ∈ D, k.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall k.2.1 k.2.2 ⊆ k.1.target ∧
        z ∉ k.1.symm '' closedBall k.2.1 k.2.2) ∧
      ∀ ζ ∈ verticalStrip 0 1, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d →
        let q : (ℝ × ℝ) × (Fin d → ℂ) := ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
        (∀ v, ‖pointVelocity Φ φ c r q v‖ ≤
          C * ‖v‖ * ‖deriv (fun ζ => coordinate φ c r (stripForm u (ζ.re, ζ.im))) ζ‖) ∨
        ∃ k ∈ D, stripForm u (ζ.re, ζ.im) ∈ onePoint k.1 k.2.1 k.2.2 d ∧
          φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im))) =
            k.1.symm (k.2.1 + coordinate k.1 k.2.1 k.2.2 (stripForm u (ζ.re, ζ.im))) ∧
          ∀ v, ‖pointVelocity Φ k.1 k.2.1 k.2.2 q v‖ ≤ C * ‖v‖ := by
  suffices hO : HasVelocityBound Φ ξ u z (closedBall 0 1 ×ˢ univ) by
    obtain ⟨C, D, hD, hD', h1⟩ := hO
    exact ⟨C, D, hD, hD', fun ζ hζ φ hφ c r hc hs => h1 ζ hζ φ hφ c r hc hs
      ⟨mem_closedBall_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2).le, mem_univ _⟩⟩
  refine ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, ∅, finite_empty, by simp, fun ζ hζ φ hφ c r hc hs h => h.elim⟩
  · rintro s t hst ⟨C, D, hD, hD', h1⟩
    exact ⟨C, D, hD, hD', fun ζ hζ φ hφ c r hc hs h => h1 ζ hζ φ hφ c r hc hs (hst h)⟩
  · rintro s t ⟨C, D, hD, hD', h1⟩ ⟨C₂, D₂, hD₂, hD₂', h2⟩
    refine ⟨max C C₂, D ∪ D₂, hD.union hD₂, fun k hk => hk.elim (hD' k) (hD₂' k),
      fun ζ hζ φ hφ c r hc hs h => ?_⟩
    obtain h | h := h
    · refine (h1 ζ hζ φ hφ c r hc hs h).imp (fun h v => (h v).trans ?_) fun ⟨k, hk, h3, h4, h5⟩ =>
        ⟨k, .inl hk, h3, h4, fun v => (h5 v).trans ?_⟩ <;> gcongr <;> exact le_max_left _ _
    · refine (h2 ζ hζ φ hφ c r hc hs h).imp (fun h v => (h v).trans ?_) fun ⟨k, hk, h3, h4, h5⟩ =>
        ⟨k, .inr hk, h3, h4, fun v => (h5 v).trans ?_⟩ <;> gcongr <;> exact le_max_right _ _
  rintro ⟨w, q⟩ ⟨hw, -⟩
  by_cases hq : q ∈ points (diskExtension u w)
  swap
  · exact hasVelocityBound_of_notMem hw hq
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hq
  by_cases hqt : q ∉ t ∧ q ≠ z
  · exact hasVelocityBound_of_simple h hξ hw ht hqt.1 hqt.2
  -- on the boundary of the disc the points are simple
  have hw1 : ‖w‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 hw).lt_of_ne fun hw1 => hqt ?_
    rw [StripDisc.diskExtension_apply hw] at ht
    obtain h0 | h0 := le_total 0 w.re
    · obtain ⟨h1, i, h2⟩ := notMem_of_mem_torus ha (hu.2.2.1 ⟨w, hw⟩ hw1 h0) ht
      exact ⟨h1, fun h3 => hza i (.inl (h3 ▸ h2))⟩
    · obtain ⟨h1, i, h2⟩ := notMem_of_mem_torus hb (hu.2.2.2 ⟨w, hw⟩ hw1 h0) ht
      exact ⟨h1, fun h3 => hza i (.inr (h3 ▸ h2))⟩
  have h1 : stripInv w ∈ verticalStrip 0 1 := ⟨re_stripInv_pos hw1, re_stripInv_lt_one hw1⟩
  have h2 := stripForm_re_im (u := u) (stripInv w)
  rw [stripMap_stripInv hw1] at h2
  rw [← h2] at hq ht
  obtain ⟨O, hO, h3⟩ := hasVelocityBound_of_clean h hhol hξ h1 ht
    (by rwa [not_and_or, not_not, not_not] at hqt) (hz _ h1 q hq)
  rw [stripMap_stripInv hw1] at hO
  exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, h3⟩

end FloerAnalysis.GenericCurves
