/-
The zero set of a regular complex function on a closed oriented three-manifold is a link with
tubes in which the argument of the function is that of the disc coordinate.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Tubes about the zeros of a regular complex function

At a zero where the differential of a smooth function `s : M → ℂ` is onto, the zero set is a
curve.  On a closed oriented three-manifold such zeros form a link, and the flows of dual fields
give positively oriented tubes `T` about its components with `s (T (t, w))` a positive multiple
of `w`.

* `ContactOpenBook.exists_link_tube_of_regular`: the link and its tubes.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace ContactOpenBook

/-- The squashing of the plane onto the disc of radius `r` multiplies each point by a positive
number. -/
theorem exists_univBall_eq_smul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ∃ c : ℝ, 0 < c ∧ OpenPartialHomeomorph.univBall (0 : ℂ) r w = c • w := by
  refine ⟨r * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall, mul_assoc]

/-- The squashing of the plane onto a disc has injective differentials. -/
theorem injective_fderiv_univBall {r : ℝ} (hr : 0 < r) (w : ℂ) :
    Injective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) w) := by
  set e := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hw : e w ∈ Metric.ball (0 : ℂ) r := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
    exact e.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ w)
  have hinv : DifferentiableAt ℝ e.symm (e w) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ e w :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero) w
  have hid : e.symm ∘ e = id := funext fun v =>
    e.left_inv (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ v)
  intro v v' hv
  have h := fderiv_comp w hinv he
  rw [hid, fderiv_id] at h
  have h1 : ∀ u : ℂ, fderiv ℝ e.symm (e w) (fderiv ℝ e w u) = u := fun u =>
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h).symm
  exact (h1 v).symm.trans ((congrArg _ hv).trans (h1 v'))

/-- The reversal of the line in `ℝ × ℂ`. -/
def reversal : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The reversal of the line carries the standard orientation of `ℝ × ℂ` to the opposite one. -/
theorem preserves_reversal :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      reversal := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv reversal
    Manifold3.stdOrientationRealComplex
  have hdet : LinearMap.det (reversal.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) < 0 := by
    rw [show (reversal.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) =
      (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ) from rfl]
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ),
      LinearMap.det_smul, LinearMap.det_id]
    simp
  rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 hdet,
    ← Manifold.Orientation.neg_ofModel] at h
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- A compact regular zero set of codimension two in a three-manifold is a union of curves. -/
theorem isSmoothCurves_zeroSet {f : Fin 2 → M → ℝ} (h : Manifold.IsRegularZeroSet (𝓡 3) 1 f) :
    BranchedCover.IsSmoothCurves (𝓡 3) (Manifold.zeroSet f) := by
  refine ⟨h.isClosed.isCompact, fun y hy => ?_⟩
  obtain ⟨d⟩ := h.nonempty_zeroSetChart ⟨y, hy⟩
  set u₀ : EuclideanSpace ℝ (Fin 1) := (d.toFlat y).2
  have hy0 : d.toFlat y = (0, u₀) := d.eq_zero_prod (z := ⟨y, hy⟩) d.mem_source
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) | ((0 : Fin 2 → ℝ), v) ∈ d.toFlat.target} :=
    d.toFlat.open_target.preimage (by fun_prop)
  have hu₀ : u₀ ∈ {v : EuclideanSpace ℝ (Fin 1) | ((0 : Fin 2 → ℝ), v) ∈ d.toFlat.target} := by
    show ((0 : Fin 2 → ℝ), u₀) ∈ d.toFlat.target
    rw [← hy0]
    exact d.toFlat.map_source d.mem_source
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen u₀ hu₀
  -- the arc, squashed so as to be defined on the whole line
  set σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t =>
    u₀ + EuclideanSpace.single 0 (ρ / 2 * (t / Real.sqrt (1 + t ^ 2))) with hσ
  have hlt : ∀ t : ℝ, |t / Real.sqrt (1 + t ^ 2)| < 1 := fun t => by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + t ^ 2)),
      div_lt_one (Real.sqrt_pos.2 (by positivity)), Real.lt_sqrt (abs_nonneg t), sq_abs]
    linarith
  have hσb : ∀ t, σ t ∈ Metric.ball u₀ ρ := fun t => by
    rw [mem_ball_iff_norm, hσ]
    simp only [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hρ)]
    nlinarith [hlt t, abs_nonneg (t / Real.sqrt (1 + t ^ 2))]
  have hσs : ContDiff ℝ ∞ σ := by
    refine contDiff_const.add ((contDiff_euclidean).2 fun i => ?_)
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp only [PiLp.single_apply, if_true]
    exact contDiff_const.mul (contDiff_id.div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity)
      fun t => (Real.sqrt_pos.2 (by positivity)).ne')
  set γ : ℝ → M := fun t => d.toFlat.symm ((0 : Fin 2 → ℝ), σ t)
  have hmem : ∀ t, ((0 : Fin 2 → ℝ), σ t) ∈ d.toFlat.target := fun t => hball (hσb t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun t =>
    ((d.toFlat.contMDiffOn_invFun.contMDiffAt (d.toFlat.open_target.mem_nhds (hmem t))).comp t
      (contDiff_const.prodMk hσs).contMDiff.contMDiffAt)
  have hinjσ : Injective σ := fun s t hst => by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hst
    simp only [hσ, PiLp.add_apply, PiLp.single_apply, if_true, add_right_inj] at h1
    have h2 : s / Real.sqrt (1 + s ^ 2) = t / Real.sqrt (1 + t ^ 2) :=
      mul_left_cancel₀ (half_pos hρ).ne' h1
    have hs := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + s ^ 2)
    have ht := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + t ^ 2)
    have h3 : s ^ 2 = t ^ 2 := by
      have := congrArg (fun x : ℝ => x ^ 2) h2
      simp only [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)] at this
      rw [div_eq_div_iff (by positivity) (by positivity)] at this
      linarith
    rw [h3] at h2
    exact (div_left_inj' ht.ne').1 h2
  set U : Set M := d.toFlat.source ∩ d.toFlat ⁻¹' (univ ×ˢ Metric.ball u₀ (σ 1 0 - u₀ 0))
  have hr1 : 0 < σ 1 0 - u₀ 0 := by simp [hσ]; positivity
  refine ⟨U, γ, d.toFlat.contMDiffOn.continuousOn.isOpen_inter_preimage d.toFlat.open_source
    (isOpen_univ.prod Metric.isOpen_ball), ⟨d.mem_source, mem_univ _, Metric.mem_ball_self hr1⟩,
    hγ, fun t _ h0 => ?_, fun s _ t _ hst => hinjσ ?_, ?_⟩
  · have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1))
        d.toFlat (γ t) :=
      (d.toFlat.contMDiffOn.contMDiffAt (d.toFlat.open_source.mem_nhds
        (d.toFlat.map_target (hmem t)))).mdifferentiableAt (by simp)
    have hcomp : d.toFlat ∘ γ = fun s => ((0 : Fin 2 → ℝ), σ s) :=
      funext fun s => d.toFlat.right_inv (hmem s)
    have h1 := mfderiv_comp t hF ((hγ t).mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero, hcomp, mfderiv_eq_fderiv] at h1
    have hq : HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + s ^ 2))
        ((Real.sqrt (1 + t ^ 2) ^ 3)⁻¹) t := by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hd := (hasDerivAt_id t).div (((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne')
        (Real.sqrt_pos.2 hpos).ne'
      refine hd.congr_deriv ?_
      have hs := Real.sq_sqrt hpos.le
      have hne := (Real.sqrt_pos.2 hpos).ne'
      simp only [id_eq]
      field_simp
      push_cast
      linear_combination (2 : ℝ) * hs
    have h2 : HasFDerivAt (fun s => ((0 : Fin 2 → ℝ), σ s))
        (0 : ℝ →L[ℝ] (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 1)) t := by
      have hd := ((contDiff_const (c := (0 : Fin 2 → ℝ))).prodMk hσs).differentiable (by simp) t
      exact h1 ▸ hd.hasFDerivAt
    have h3 : HasDerivAt (fun s => ρ / 2 * (s / Real.sqrt (1 + s ^ 2))) 0 t := by
      have := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)).hasFDerivAt.comp t h2
      simp only [ContinuousLinearMap.comp_zero] at this
      have h4 := this.hasDerivAt
      simp [comp_def, hσ] at h4
      simpa using h4
    exact (mul_ne_zero (half_pos hρ).ne' (by positivity))
      ((hq.const_mul (ρ / 2)).unique h3)
  · have hr : ∀ u, (d.toFlat (γ u)).2 = σ u := fun u =>
      congrArg Prod.snd (d.toFlat.right_inv (hmem u))
    have := congrArg (fun x => (d.toFlat x).2) hst
    rwa [hr, hr] at this
  · have habs : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hmono : ∀ t : ℝ, |t / Real.sqrt (1 + t ^ 2)| < 1 / Real.sqrt 2 ↔ |t| < 1 := fun t => by
      have ht := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + t ^ 2)
      rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), ← sq_lt_one_iff_abs_lt_one, sq_abs, div_pow,
        div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      constructor <;> intro h' <;> linarith
    have hσ1 : σ 1 0 - u₀ 0 = ρ / 2 * (1 / Real.sqrt 2) := by
      simp [hσ]; norm_num
    have hbd : ∀ t, σ t ∈ Metric.ball u₀ (σ 1 0 - u₀ 0) ↔ t ∈ Ioo (-1 : ℝ) 1 := fun t => by
      rw [mem_ball_iff_norm, habs, hσ1, mem_Ioo, ← abs_lt, ← hmono t]
      simp only [hσ, add_sub_cancel_left, PiLp.single_apply, if_true, abs_mul,
        abs_of_pos (half_pos hρ)]
      exact mul_lt_mul_iff_of_pos_left (half_pos hρ)
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨d.symm_zero_mem (hmem t), d.toFlat.map_target (hmem t), mem_univ _, ?_⟩
      show (d.toFlat (γ t)).2 ∈ _
      rw [show (d.toFlat (γ t)).2 = σ t from congrArg Prod.snd (d.toFlat.right_inv (hmem t))]
      exact (hbd t).2 ht
    · rintro x ⟨hx0, hxs, -, hxb⟩
      have hx := d.eq_zero_prod (z := ⟨x, hx0⟩) hxs
      set a := ((d.toFlat x).2 0 - u₀ 0) / (ρ / 2)
      have hxb' := hxb
      rw [mem_ball_iff_norm, habs, hσ1] at hxb'
      have ha : |a| < 1 / Real.sqrt 2 := by
        rw [abs_div, abs_of_pos (half_pos hρ), div_lt_iff₀ (half_pos hρ), mul_comm]
        simpa using hxb'
      have ha1 : a ^ 2 < 1 := by
        have h5 : 1 / Real.sqrt 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact Real.one_le_sqrt.2 (by norm_num)
        rw [sq_lt_one_iff_abs_lt_one]
        linarith
      have hpos : 0 < 1 - a ^ 2 := by linarith
      set t := a / Real.sqrt (1 - a ^ 2)
      have ht : t / Real.sqrt (1 + t ^ 2) = a := by
        have h1 : 1 + t ^ 2 = 1 / (1 - a ^ 2) := by
          simp only [t, div_pow, Real.sq_sqrt hpos.le]
          field_simp
          ring
        rw [h1, Real.sqrt_div' _ hpos.le, Real.sqrt_one]
        simp only [t]
        field_simp
      have hσt : σ t = (d.toFlat x).2 := by
        refine PiLp.ext fun i => ?_
        rw [Subsingleton.elim i 0]
        simp only [hσ, PiLp.add_apply, PiLp.single_apply, if_true, ht, a]
        field_simp
        ring
      refine ⟨t, (hbd t).1 (hσt ▸ hxb), ?_⟩
      show d.toFlat.symm (0, σ t) = x
      rw [hσt, ← hx]
      exact d.toFlat.left_inv hxs

/-- The zeros of a regular smooth complex function on a closed oriented three-manifold form a
link, with positively oriented tubes on which the value is a positive multiple of the disc
coordinate. -/
theorem exists_link_tube_of_regular (o : Manifold.Orientation (𝓡 3) M) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), L.carrier = {x | s x = 0} ∧
      T.PreservesOrientation o ∧ ∀ i t w, ∃ c : ℝ, 0 < c ∧ s (T i (t, w)) = c • w := by
  set f : Fin 2 → M → ℝ := ![fun x => (s x).re, fun x => (s x).im] with hf
  have hz : Manifold.zeroSet f = {x | s x = 0} := by
    ext x
    simp [Manifold.zeroSet, hf, Fin.forall_fin_two, Complex.ext_iff]
  have hreg' : Manifold.IsRegularZeroSet (𝓡 3) 1 f := by
    refine ⟨?_, fun x _ => BoundarylessManifold.isInteriorPoint, by simp, fun x hx w => ?_⟩
    · simp only [hf, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨Complex.reCLM.contMDiff.comp hs, Complex.imCLM.contMDiff.comp hs⟩
    · obtain ⟨v, hv⟩ := hreg x (by rw [hz] at hx; exact hx) (⟨w 0, w 1⟩ : ℂ)
      have hd := (hs x).mdifferentiableAt (by simp)
      refine ⟨v, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ s) x v = w 0
        rw [mfderiv_comp_apply x Complex.reCLM.mdifferentiableAt hd, hv,
          Complex.reCLM.mfderiv_eq]
        rfl
      · show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ s) x v = w 1
        rw [mfderiv_comp_apply x Complex.imCLM.mdifferentiableAt hd, hv,
          Complex.imCLM.mfderiv_eq]
        rfl
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ?_, fun i => i.elim0, fun i => i.elim0⟩
    exact Subsingleton.elim _ _
  obtain ⟨m, ρ, hρ, -, hρd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨n, L, hL⟩ := BranchedCover.exists_link_of_immersion (isSmoothCurves_zeroSet hreg') hρ hρd
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  have hcont : ∀ l, Continuous (f l) := fun l => (hreg'.contMDiff l).continuous
  obtain ⟨δ, T, hδ, -, hT, hT0, hTd, hTinj, -, hTval⟩ := hreg'.exists_tube one_pos
    (by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun l => isClosed_le (hcont l).abs continuous_const).isCompact)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
  have hmem : ∀ i t, L i t ∈ Manifold.zeroSet f := fun i t => by
    rw [← hL]; exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
  let Lz : Fin n → ℝ → Manifold.zeroSet f := fun i t => ⟨L i t, hmem i t⟩
  have hLz : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (Lz i) := fun i =>
    contMDiffOn_univ.1 (hreg'.contMDiffOn_of_comp_val (s := univ) (L.contMDiff i).contMDiffOn)
  let coord : ℂ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
  set sq := fun w : ℂ => coord (OpenPartialHomeomorph.univBall (0 : ℂ) δ w) with hsq
  have hsqs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℝ) ∞ sq :=
    (coord.contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contMDiff
  have hsmall : ∀ w l, |sq w l| < δ := fun w l => by
    have hb : OpenPartialHomeomorph.univBall (0 : ℂ) δ w ∈ Metric.ball (0 : ℂ) δ := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ]
      exact OpenPartialHomeomorph.map_source _
        (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ w)
    rw [mem_ball_zero_iff] at hb
    fin_cases l
    · exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hb
    · exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hb
  set g : Fin n → ℝ × ℂ → (Fin 2 → ℝ) × Manifold.zeroSet f := fun i p => (sq p.2, Lz i p.1)
  have hgs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) ∞ (g i) := fun i => by
    refine ContMDiff.prodMk (hsqs.comp ?_) ((hLz i).comp ?_)
    · exact contDiff_snd.contMDiff
    · exact contDiff_fst.contMDiff
  set F : Fin n → ℝ × ℂ → M := fun i p => T (g i p)
  have hFs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (F i) := fun i => hT.comp (hgs i)
  have hFval : ∀ i p, ∃ c : ℝ, 0 < c ∧ s (F i p) = c • p.2 := fun i p => by
    obtain ⟨c, hc, he⟩ := exists_univBall_eq_smul hδ p.2
    refine ⟨c, hc, Complex.ext ?_ ?_⟩
    · have h0 : f 0 (F i p) = _ := hTval _ (hsmall p.2) 0
      rw [← he]
      exact h0
    · have h1 : f 1 (F i p) = _ := hTval _ (hsmall p.2) 1
      rw [← he]
      exact h1
  have hFinj : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F i) p) := by
    intro i p
    have hdT := hTd (g i p) (hsmall p.2)
    have h1 := mfderiv_comp p (hdT.mdifferentiableAt (by simp))
      ((hgs i p).mdifferentiableAt (by simp))
    rw [show F i = T ∘ g i from rfl, h1]
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    have hv : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (g i) p v = 0 :=
      (hdT.mfderivToContinuousLinearEquiv (by simp)).injective
        (hv0.trans (map_zero (hdT.mfderivToContinuousLinearEquiv (by simp))).symm)
    have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Fin 2 → ℝ) (fun p : ℝ × ℂ => sq p.2) p :=
      ((hsqs.comp contDiff_snd.contMDiff) p).mdifferentiableAt (by simp)
    have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 1) (fun p : ℝ × ℂ => Lz i p.1) p :=
      (((hLz i).comp contDiff_fst.contMDiff) p).mdifferentiableAt (by simp)
    rw [show g i = fun p : ℝ × ℂ => (sq p.2, Lz i p.1) from rfl,
      mfderiv_prodMk hfst hsnd] at hv
    have hv1 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Fin 2 → ℝ) (fun p : ℝ × ℂ => sq p.2) p v = 0 :=
      congrArg Prod.fst hv
    have hv2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 1) (fun p : ℝ × ℂ => Lz i p.1) p v = 0 :=
      congrArg Prod.snd hv
    refine Prod.ext ?_ ?_
    · -- the curve of the component has nonzero velocity
      have hval := hreg'.contMDiff_val
      have h3 := mfderiv_comp_apply p ((hval (Lz i p.1)).mdifferentiableAt (by simp)) hsnd v
      rw [hv2, map_zero] at h3
      have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (L i ∘ Prod.fst) p v = 0 := h3
      rw [mfderiv_comp_apply p ((L.contMDiff i _).mdifferentiableAt (by simp))
        differentiableAt_fst.mdifferentiableAt, mfderiv_eq_fderiv, fderiv_fst] at h4
      by_contra hne
      refine L.mfderiv_ne_zero i p.1 (ContinuousLinearMap.ext fun a : ℝ => ?_)
      have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) p.1 v.1 = 0 := h4
      have ha : (a : ℝ) = (a / v.1) • (v.1 : ℝ) := by
        rw [smul_eq_mul, div_mul_cancel₀]; exact hne
      rw [ha]
      exact (map_smul _ _ _).trans (by rw [h5, smul_zero]; rfl)
    · -- the squashing has injective differentials
      rw [mfderiv_eq_fderiv] at hv1
      have hd : HasFDerivAt (fun p : ℝ × ℂ => sq p.2) ((coord.comp
          (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) δ) p.2)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
        (coord.hasFDerivAt.comp p.2 ((OpenPartialHomeomorph.contDiff_univBall (n := 1)
          ).differentiable one_ne_zero p.2).hasFDerivAt).comp p hasFDerivAt_snd
      rw [hd.fderiv] at hv1
      refine injective_fderiv_univBall hδ p.2 (?_ : _ = fderiv ℝ _ _ (0 : ℂ))
      rw [map_zero]
      exact Complex.ext (congrFun hv1 0) (congrFun hv1 1)
  -- orient each tube
  set oS := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hbij : ∀ i p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F i) p) := fun i p =>
    ⟨hFinj i p, by
      let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F i) p
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (D : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
        (by rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin])).1 (hFinj i p)⟩
  have hsign : ∀ i, oS.Preserves o (F i) ∨ oS.Preserves (-o) (F i) := fun i => by
    have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) 1 (F i) univ := ((hFs i).of_le (by simp)).contMDiffOn
    rcases Manifold.Orientation.preservesAt_or_neg oS o (hbij i 0) with h | h
    · exact Or.inl fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hc (fun q _ => hbij i q) (mem_univ 0) h (mem_univ p)
    · exact Or.inr fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hc (fun q _ => hbij i q) (mem_univ 0) h (mem_univ p)
  classical
  let ε : Fin n → Bool := fun i => decide (¬ oS.Preserves o (F i))
  let G : Fin n → ℝ × ℂ → M := fun i p => F i (Knot.Link.flip (ε i) p.1, p.2)
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (G i) := fun i =>
    (hFs i).comp (((contMDiff_iff_contDiff.1 (Knot.Link.contMDiff_flip (ε i))).comp
      contDiff_fst).prodMk contDiff_snd).contMDiff
  have hGo : ∀ i, oS.Preserves o (G i) := fun i p => by
    by_cases hp : oS.Preserves o (F i)
    · have he : G i = F i := by
        funext q
        simp [G, ε, hp, Knot.Link.flip]
      rw [he]
      exact hp p
    · have he : G i = F i ∘ reversal := by
        funext q
        simp [G, ε, hp, Knot.Link.flip, reversal]
      rw [he]
      have h2 : oS.PreservesAt (-o) (F i) (reversal p) := ((hsign i).resolve_left hp) _
      have h3 : (-oS).PreservesAt o (F i) (reversal p) :=
        Manifold.Orientation.preservesAt_neg_left_iff.2 h2
      exact h3.comp (preserves_reversal p) ((hFs i _).mdifferentiableAt (by simp))
        reversal.differentiableAt.mdifferentiableAt
  have hGinj : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (G i) p) := fun i p => by
    obtain ⟨A, hA, -⟩ := hGo i p
    intro v w hvw
    exact A.injective ((hA v).trans (hvw.trans (hA w).symm))
  have hcore : ∀ i t, G i (t, 0) = (L.reorient ε) i t := fun i t => by
    show T (sq 0, Lz i (Knot.Link.flip (ε i) t)) = L i (Knot.Link.flip (ε i) t)
    have h0 : sq 0 = 0 := by
      simp only [hsq, OpenPartialHomeomorph.univBall_apply_zero, map_zero]
    rw [h0, hT0]
  refine ⟨n, L.reorient ε,
    { toFun := G
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hG i
      periodic' := fun i t w => ?_
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hGinj i p
      injective' := fun i j a b w w' h => ?_
      core' := hcore }, ?_, hGo, fun i t w => hFval i _⟩
  · have hper : Lz i (Knot.Link.flip (ε i) (t + 2 * Real.pi)) = Lz i (Knot.Link.flip (ε i) t) :=
      Subtype.ext ((L.reorient ε).periodic i t)
    show T (sq w, Lz i (Knot.Link.flip (ε i) (t + 2 * Real.pi))) = _
    rw [hper]
  · have he := hTinj (show g i (Knot.Link.flip (ε i) a, w) ∈ {q | ∀ l, |q.1 l| < δ} from hsmall w)
      (show g j (Knot.Link.flip (ε j) b, w') ∈ {q | ∀ l, |q.1 l| < δ} from hsmall w') h
    have hw : w = w' := by
      have h1 : coord (OpenPartialHomeomorph.univBall (0 : ℂ) δ w) =
          coord (OpenPartialHomeomorph.univBall (0 : ℂ) δ w') := congrArg Prod.fst he
      have h2 : OpenPartialHomeomorph.univBall (0 : ℂ) δ w =
          OpenPartialHomeomorph.univBall (0 : ℂ) δ w' :=
        Complex.ext (congrFun h1 0) (congrFun h1 1)
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) δ).injOn
        (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _)
        (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _) h2
    obtain ⟨hij, k, hk⟩ := (L.reorient ε).injective (i := i) (j := j) (s := a) (t := b)
      (congrArg Subtype.val (congrArg Prod.snd he))
    exact ⟨hij, hw, k, hk⟩
  · rw [← hz, ← hL]
    simp only [Knot.Link.carrier]
    refine iUnion_congr fun i => ?_
    exact Set.ext fun x => ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩,
      fun ⟨t, ht⟩ => ⟨Knot.Link.flip (ε i) t, by
        show L i (Knot.Link.flip (ε i) (Knot.Link.flip (ε i) t)) = x
        rw [Knot.Link.flip_flip]; exact ht⟩⟩

end ContactOpenBook
