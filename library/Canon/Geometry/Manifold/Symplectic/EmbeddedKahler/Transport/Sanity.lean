import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Tests of rescaled transport and of relative vanishing cycles

The main examples are the affine quadrics `z₁² + z₂² + z₃² = r`, the fibres of the source's local
model: their Liouville flow exists for all times, they have rescaled transport at all large levels,
and the vanishing cycles of the quadric cone times a line are products with real spheres.  Smaller
families are the parallel planes `{p | p 0 = s}` of `ℂ²`, whose transport is the translation, and
the two roots `z² = 1 - s`, which vanish at the time one.
-/

noncomputable section

namespace EmbeddedKahler.TransportSanity

open Set Filter EmbeddedKahler EmbeddedKahler.Sanity
open scoped ContDiff InnerProductSpace Topology ComplexConjugate

section SmoothFamilies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → Set E} {I : Set ℝ}
  {s : ℝ} {y : E}

/-- One function is an equation of a family if its zero sets are the members. -/
theorem isEquationAt_one {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ r, Differentiable ℂ fun x => f (r, x)) (hF : ∀ r ∈ I, ∀ x, x ∈ F r ↔ f (r, x) = 0) :
    IsEquationAt F I s y fun p (_ : Fin 1) => f p :=
  .of_forall fun _ => ⟨contDiffAt_pi.2 fun _ => hf.contDiffAt,
    differentiableAt_pi.2 fun _ => hh _ _,
    fun hp => (hF _ hp _).trans ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩⟩

theorem surjective_fderiv_one_iff {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    Function.Surjective (fderiv ℂ (fun x (_ : Fin 1) => f x) x) ↔ fderiv ℂ f x ≠ 0 := by
  have h1 : ∀ v i, fderiv ℂ (fun x (_ : Fin 1) => f x) x v i = fderiv ℂ f x v := fun v i => by
    rw [fderiv_pi fun _ => hf, ContinuousLinearMap.pi_apply]
  refine ⟨fun h h0 => ?_, fun h c => ?_⟩
  · obtain ⟨v, hv⟩ := h 1
    simpa [h0, hv] using h1 v 0
  · obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ f x v ≠ 0 := by
      by_contra! h2
      exact h (ContinuousLinearMap.ext h2)
    refine ⟨(c 0 / fderiv ℂ f x v) • v, funext fun i => ?_⟩
    rw [h1, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Subsingleton.elim i 0]

/-- One equation with a nonzero derivative gives a smooth family. -/
theorem isSmoothFamilyAt_of_equation {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ r, Differentiable ℂ fun x => f (r, x)) (hy : fderiv ℂ (fun x => f (s, x)) y ≠ 0)
    (hF : ∀ r ∈ I, ∀ x, x ∈ F r ↔ f (r, x) = 0) : IsSmoothFamilyAt F I s y :=
  ⟨1, fun p _ => f p, isEquationAt_one hf hh hF, (surjective_fderiv_one_iff (hh s y)).2 hy⟩

/-- One equation whose derivative is zero at a point of the last fibre, and nonzero at the points of
the fibres before, makes this point critical. -/
theorem isCriticalAt_of_equation {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ r, Differentiable ℂ fun x => f (r, x)) (hys : y ∈ F s)
    (hy : fderiv ℂ (fun x => f (s, x)) y = 0)
    (hr : ∀ r ∈ I, r < s → ∀ x ∈ F r, fderiv ℂ (fun x => f (r, x)) x ≠ 0)
    (hF : ∀ r ∈ I, ∀ x, x ∈ F r ↔ f (r, x) = 0) : IsCriticalAt F I s y :=
  ⟨hys, 1, fun p _ => f p, isEquationAt_one hf hh hF,
    fun h => (surjective_fderiv_one_iff (hh s y)).1 h hy,
    .of_forall fun p h1 h2 h3 => (surjective_fderiv_one_iff (hh p.1 p.2)).2 (hr _ h1 h2 _ h3)⟩

/-- A constant family of open sets is smooth. -/
theorem isSmoothFamilyAt_of_isOpen {O : Set E} (hO : IsOpen O) (hy : y ∈ O) :
    IsSmoothFamilyAt (fun _ => O) I s y := by
  refine ⟨0, fun _ => 0, ?_, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
  filter_upwards [(continuous_snd.tendsto (s, y)).eventually (hO.mem_nhds hy)] with p hp
  exact ⟨contDiffAt_const, differentiableAt_const _, fun _ => iff_of_true hp rfl⟩

/-- If independent equations have the derivative zero at a point of a member, then there are none,
and the member is a neighbourhood of the point. -/
theorem mem_nhds_of_fderiv_eq_zero {k : ℕ} {g : ℝ × E → Fin k → ℂ} (hg : IsEquationAt F I s y g)
    (hs : s ∈ I) (h : Function.Surjective (fderiv ℂ (fun x => g (s, x)) y))
    (h0 : fderiv ℂ (fun x => g (s, x)) y = 0) : F s ∈ 𝓝 y := by
  have hk : IsEmpty (Fin k) := ⟨fun i => by
    obtain ⟨v, hv⟩ := h fun _ => 1
    rw [h0] at hv
    exact zero_ne_one (congrFun hv i)⟩
  filter_upwards [((Continuous.prodMk_right s).tendsto y).eventually hg] with x hx
  exact (hx.2.2 hs).2 (Subsingleton.elim _ _)

/-- In a vector space of finite dimension the sublevel sets of a closed family are compact. -/
theorem isCompact_sublevel [FiniteDimensional ℂ E]
    (h : IsClosed {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1}) (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ ‖p.2‖ ^ 2 / 4 ≤ a} := by
  have := FiniteDimensional.proper ℂ E
  have h1 : {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ ‖p.2‖ ^ 2 / 4 ≤ a} =
      {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1} ∩ {p | ‖p.2‖ ^ 2 / 4 ≤ a} :=
    Set.ext fun p => and_assoc.symm
  refine (isCompact_Icc.prod (isCompact_closedBall (0 : E) (|a| + 1))).of_isClosed_subset
    (h1 ▸ h.inter (isClosed_le (by fun_prop) continuous_const)) fun p hp => ⟨hp.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  nlinarith [hp.2.2, le_abs_self a, sq_nonneg (|a| - 1), abs_nonneg a, norm_nonneg p.2]

/-- The real derivative in both variables contains the complex derivative in the second one. -/
theorem fderiv_prod_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : ℝ × E → G}
    (hg : DifferentiableAt ℝ g (s, y)) (hy : DifferentiableAt ℂ (fun x => g (s, x)) y) (v : E) :
    fderiv ℝ g (s, y) (0, v) = fderiv ℂ (fun x => g (s, x)) y v :=
  DFunLike.congr_fun ((hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).unique
    (hy.hasFDerivAt.restrictScalars ℝ)) v

/-- The real line is no complex submanifold of the complex one. -/
theorem not_isSmoothFamilyAt_realLine :
    ¬ IsSmoothFamilyAt (fun _ => {z : ℂ | z.im = 0}) (Icc 0 1) 0 0 := by
  rintro ⟨k, g, hg, hsurj⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : ∀ᶠ x : ℂ in 𝓝 0, x.im = 0 ↔ g (0, x) = 0 :=
    (((Continuous.prodMk_right (0 : ℝ)).tendsto (0 : ℂ)).eventually hg).mono fun x hx => hx.2.2 h0
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have h2 : HasDerivAt (fun t : ℝ => g (0, (t : ℂ))) (fderiv ℂ (fun x => g (0, x)) 0 1) 0 :=
    (hg.self_of_nhds.2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      (hasDerivAt_id (0 : ℝ)).ofReal_comp Complex.ofReal_zero.symm
  have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin k → ℂ)).congr_of_eventuallyEq
    ((hc.eventually h1).mono fun t ht => ht.1 (Complex.ofReal_im t)))
  have h4 := mem_nhds_of_fderiv_eq_zero hg h0 hsurj (ContinuousLinearMap.ext_ring h3)
  have hI : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hI.eventually h4).and self_mem_nhdsWithin).exists
  exact ht0 (by simpa using ht)

/-- Two points of a family of subsets of the complex line that come together at a point make it
singular there. -/
theorem not_isSmoothFamilyAt_of_branches {F : ℝ → Set ℂ} {y : ℂ} (hs : s ∈ I) (hy : F s ∉ 𝓝 y)
    {l : Filter ℝ} [l.NeBot] {a b : ℝ → ℂ} (ha : Tendsto (fun r => (r, a r)) l (𝓝 (s, y)))
    (hb : Tendsto (fun r => (r, b r)) l (𝓝 (s, y)))
    (hab : ∀ᶠ r in l, r ∈ I ∧ a r ∈ F r ∧ b r ∈ F r ∧ a r ≠ b r) :
    ¬ IsSmoothFamilyAt F I s y := by
  rintro ⟨k, g, hg, hsurj⟩
  have hst : HasStrictFDerivAt g (fderiv ℝ g (s, y)) (s, y) :=
    hg.self_of_nhds.1.hasStrictFDerivAt (by simp)
  have hL : ∀ v : ℂ, fderiv ℝ g (s, y) (0, v) = v • fderiv ℂ (fun x => g (s, x)) y 1 := fun v => by
    rw [fderiv_prod_zero hst.hasFDerivAt.differentiableAt hg.self_of_nhds.2.1, ← map_smul,
      smul_eq_mul, mul_one]
  refine hy (mem_nhds_of_fderiv_eq_zero hg hs hsurj (ContinuousLinearMap.ext_ring ?_))
  by_contra hne
  have h1 := (hst.isLittleO.comp_tendsto (ha.prodMk_nhds hb)).def (half_pos (norm_pos_iff.2 hne))
  obtain ⟨r, h2, ⟨hrI, h3, h4, h5⟩, h6, h7⟩ :=
    (h1.and (hab.and ((ha.eventually hg).and (hb.eventually hg)))).exists
  have h8 : 0 < ‖a r - b r‖ := norm_pos_iff.2 (sub_ne_zero.2 h5)
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, (h6.2.2 hrI).1 h3, (h7.2.2 hrI).1 h4,
    zero_sub, norm_neg, hL, norm_smul, Prod.norm_mk, norm_zero, norm_nonneg,
    sup_of_le_right] at h2
  nlinarith [norm_pos_iff.2 hne]

/-- A point that turns back at the time `1 / 2` is no smooth family. -/
theorem not_isSmoothFamilyAt_kink {I : Set ℝ} (hI : 1 / 2 ∈ interior I) :
    ¬ IsSmoothFamilyAt (fun s => ({((|s - 1 / 2| : ℝ) : ℂ)} : Set ℂ)) I (1 / 2) 0 := by
  rintro ⟨k, g, hg, hsurj⟩
  have hd := (hg.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have h1 (a : ℝ) (S : Set ℝ) (hS : UniqueDiffWithinAt ℝ S (1 / 2))
      (ha : ∀ r ∈ S, |r - 1 / 2| = a * (r - 1 / 2)) :
      fderiv ℝ g (1 / 2, 0) (1, (a : ℂ)) = 0 := by
    have hc : HasDerivAt (fun r : ℝ => (r, ((a * (r - 1 / 2) : ℝ) : ℂ))) (1, (a : ℂ)) (1 / 2) :=
      ((hasDerivAt_id _).prodMk
        (((hasDerivAt_id _).sub_const _).const_mul a).ofReal_comp).congr_deriv (by simp)
    refine hS.eq_deriv S (hd.comp_hasDerivAt_of_eq _ hc (by simp)).hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ 0).congr_of_eventuallyEq ?_ ?_)
    · have h2 := hc.continuousAt.tendsto
      simp only [sub_self, mul_zero, Complex.ofReal_zero] at h2
      filter_upwards [nhdsWithin_le_nhds (h2.eventually hg), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hI)] with r h3 h4 h5
      exact (h3.2.2 h5).1 (congrArg Complex.ofReal (ha r h4).symm)
    · simpa using (hg.self_of_nhds.2.2 (interior_subset hI)).1 (by simp)
  have h2 := h1 1 (Ici (1 / 2)) (uniqueDiffOn_Ici _ _ self_mem_Ici) fun r hr => by
    rw [abs_of_nonneg (sub_nonneg.2 hr), one_mul]
  have h3 := h1 (-1) (Iic (1 / 2)) (uniqueDiffOn_Iic _ _ self_mem_Iic) fun r hr => by
    rw [abs_of_nonpos (sub_nonpos.2 hr), neg_one_mul]
  have h4 := fderiv_prod_zero hd.differentiableAt hg.self_of_nhds.2.1 2
  rw [show ((0 : ℝ), (2 : ℂ)) = (1, ((1 : ℝ) : ℂ)) - (1, ((-1 : ℝ) : ℂ)) by simp; norm_num,
    map_sub, h2, h3, sub_zero, ← mul_one (2 : ℂ), ← smul_eq_mul, map_smul] at h4
  have h5 := mem_nhds_of_fderiv_eq_zero hg (interior_subset hI) hsurj
    (ContinuousLinearMap.ext_ring (by simpa using h4.symm))
  simpa using mem_interior_iff_mem_nhds.2 h5

end SmoothFamilies

/-- The plane `p 0 = a`. -/
def plane (a : ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | p 0 = (a : ℂ)}

theorem mem_tangent_plane {a : ℝ} {p v : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ plane a) :
    v ∈ tangent (plane a) p ↔ v 0 = 0 := by
  constructor
  · intro hv
    have hk := tangent_le_ker (coord 0).hasFDerivAt (fun x (hx : x 0 = (a : ℂ)) => by
      change x 0 = p 0; rw [hx]; exact (show p 0 = (a : ℂ) from hp).symm) hv
    simpa [coord_apply] using LinearMap.mem_ker.1 hk
  · intro hv
    have hc : HasDerivAt (fun r : ℝ => p + (r : ℂ) • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const v).const_add p
    have := velocity_mem_tangent hc (Y := plane a) fun r => by
      show (p + (r : ℂ) • v) 0 = (a : ℂ)
      simp [hv, show p 0 = (a : ℂ) from hp]
    simpa using this

/-- The first unit vector. -/
def e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]

/-- The second unit vector. -/
def e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]

theorem inner_eq_of_tangent {a : ℝ} {p w x : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ plane a)
    (hw : w ∈ tangent (plane a) p) : ⟪x, w⟫_ℂ = starRingEnd ℂ (x 1) * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, (mem_tangent_plane hp).1 hw, mul_comm]

/-- The rescaled transport paths of the planes: `w` shrinks as `e^{-σ s / 2}` up to the time one
and then grows back along the Liouville flow. -/
def planePath (σ : ℝ) (y : EuclideanSpace ℂ (Fin 2)) (s : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((min s 1 : ℝ) : ℂ) • e₀ +
    ((Real.exp (if s ≤ 1 then -(σ * s) / 2 else (s - 1 - σ) / 2) : ℝ) : ℂ) • (y 1) • e₁

theorem planePath_zero (σ : ℝ) {y : EuclideanSpace ℂ (Fin 2)} (hy : y ∈ plane 0) :
    planePath σ y 0 = y := by
  ext i; fin_cases i <;> simp [planePath, e₀, e₁, show y 0 = ((0 : ℝ) : ℂ) from hy]

theorem hasDerivAt_exp_coeff (a b s : ℝ) :
    HasDerivAt (fun r : ℝ => ((Real.exp (a * r + b) : ℝ) : ℂ))
      ((a * Real.exp (a * s + b) : ℝ) : ℂ) s :=
  ((((hasDerivAt_id s).const_mul a).add_const b).exp.ofReal_comp).congr_deriv (by simp; ring)

/-- On the planes the field at the level `c` points inward once `σ (4 c - 1) > 2`. -/
theorem isInwardAtLevel_planes {c σ : ℝ} (hσ : 0 < σ) (h : 2 < σ * (4 * c - 1)) :
    IsInwardAtLevel plane c σ := by
  intro u hu s hs hc V hV ho
  have hu0 : u s 0 = (s : ℂ) := hu s hs
  have h0 : HasDerivWithinAt (fun r => u r 0) (V 0) (Icc 0 1) s :=
    ((coord 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hV
  have h1 : HasDerivWithinAt (fun r => u r 0) 1 (Icc 0 1) s := by
    have h := ((hasDerivAt_id s).ofReal_comp.hasDerivWithinAt (s := Icc (0 : ℝ) 1))
    simpa using h.congr (fun r hr => hu r hr) hu0
  have hV0 : V 0 = 1 := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h0 h1
  have h2 := ho e₁ ((mem_tangent_plane (hu s hs)).2 (by simp [e₁]))
  rw [inner_eq_of_tangent (hu s hs) ((mem_tangent_plane (hu s hs)).2 (by simp [e₁]))] at h2
  simp only [e₁, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, map_eq_zero] at h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
  have hV1 : V 1 = -(((σ / 2 : ℝ) : ℂ) * u s 1) := eq_neg_of_add_eq_zero_left h2
  have hn : ‖u s‖ ^ 2 = s ^ 2 + Complex.normSq (u s 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hu0]
    simp [Complex.normSq_eq_norm_sq]
  have hre : RCLike.re ⟪u s, V⟫_ℂ = s - σ / 2 * Complex.normSq (u s 1) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, hV0, hV1, hu0, Complex.normSq_apply]
    ring
  rw [hre]
  nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left hs.2 hs.1]

theorem isSmoothFamilyAt_planes (I : Set ℝ) (s : ℝ) (y : EuclideanSpace ℂ (Fin 2)) :
    IsSmoothFamilyAt plane I s y := by
  refine isSmoothFamilyAt_of_equation (f := fun p => p.2 0 - (p.1 : ℂ))
    (ContDiff.sub (by fun_prop) (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    (fun r => show Differentiable ℂ fun x : EuclideanSpace ℂ (Fin 2) => x 0 - (r : ℂ) by fun_prop)
    (fun h => ?_) fun r _ x => sub_eq_zero.symm
  have h1 := ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).hasFDerivAt
    (x := y)).sub_const (s : ℂ)
  simpa [e₀] using DFunLike.congr_fun (h1.fderiv.symm.trans h) e₀

/-- The critical point of the potential on a plane is the one nearest to the origin. -/
theorem norm_sq_of_critical_planes {s : ℝ} {y : EuclideanSpace ℂ (Fin 2)} (hy : y ∈ plane s)
    (h : ∀ w ∈ tangent (plane s) y, RCLike.re ⟪y, w⟫_ℂ = 0) : ‖y‖ ^ 2 = s ^ 2 := by
  have h1 := h (y 1 • e₁) ((mem_tangent_plane hy).2 (by simp [e₁]))
  rw [inner_eq_of_tangent hy ((mem_tangent_plane hy).2 (by simp [e₁]))] at h1
  have h2 : y 1 = 0 := by
    rw [show (y 1 • e₁) 1 = y 1 by simp [e₁], Complex.conj_mul'] at h1
    have h3 : ‖y 1‖ ^ 2 = 0 := by exact_mod_cast h1
    simpa using h3
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h2, show y 0 = (s : ℂ) from hy]
  simp

theorem isCompact_sublevel_planes (a : ℝ) :
    IsCompact {p : ℝ × EuclideanSpace ℂ (Fin 2) |
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ plane p.1 ∧ ‖p.2‖ ^ 2 / 4 ≤ a} :=
  isCompact_sublevel (F := plane) ((isClosed_Icc.preimage continuous_fst).inter (isClosed_eq
    (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℂ (Fin 2) => p.2 0)
    (Complex.continuous_ofReal.comp continuous_fst))) a

theorem isTransportLine_planePath (σ : ℝ) (y : EuclideanSpace ℂ (Fin 2)) :
    IsTransportLine plane σ (planePath σ y) (Icc 0 1) := fun s hs => by
  have hu : planePath σ y s ∈ plane s := by simp [plane, planePath, e₀, e₁, min_eq_left hs.2]
  refine ⟨hu, e₀ + ((-σ / 2 * Real.exp (-σ / 2 * s + 0) : ℝ) : ℂ) • (y 1) • e₁, ?_,
    fun w hw => ?_⟩
  · have h := (((hasDerivAt_id s).ofReal_comp.smul_const e₀).add
      ((hasDerivAt_exp_coeff (-σ / 2) 0 s).smul_const ((y 1) • e₁))).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    refine (h.congr_deriv (by simp)).congr_of_mem (fun r hr => ?_) hs
    simp [planePath, hr.2]
    ring_nf
  · rw [inner_eq_of_tangent hu hw]
    simp [planePath, e₀, e₁, hs.2]
    left
    ring_nf

theorem isLiouvilleLine_planePath (σ : ℝ) (y : EuclideanSpace ℂ (Fin 2)) :
    IsLiouvilleLine (plane 1) (planePath σ y) (Icc 1 (1 + σ)) := fun s hs => by
  have hone : planePath σ y s ∈ plane 1 := by
    simp [plane, planePath, e₀, e₁, min_eq_right hs.1]
  refine ⟨hone, ((1 / 2 * Real.exp (1 / 2 * s + -(1 + σ) / 2) : ℝ) : ℂ) • (y 1) • e₁,
    (mem_tangent_plane hone).2 (by simp [e₁]), ?_, fun w hw => ?_⟩
  · have h := (((hasDerivAt_exp_coeff (1 / 2) (-(1 + σ) / 2) s).smul_const
      ((y 1) • e₁)).const_add ((1 : ℂ) • e₀)).hasDerivWithinAt (s := Icc 1 (1 + σ))
    refine h.congr_of_mem (fun r hr => ?_) hs
    rcases eq_or_lt_of_le hr.1 with rfl | hr'
    · simp [planePath]; ring_nf
    · simp [planePath, min_eq_right hr.1, not_le.2 hr']; ring_nf
  · rw [inner_eq_of_tangent hone hw]
    rcases eq_or_lt_of_le hs.1 with rfl | hs'
    · simp [planePath, e₀, e₁]; left; ring_nf
    · simp [planePath, e₀, e₁, not_le.2 hs']; left; ring_nf

/-- The translation is the rescaled transport of the planes, for every large enough rescaling. -/
theorem isRescaledTransport_planes (σ : ℝ) (hσ : 1 ≤ σ) :
    IsRescaledTransport plane 2 σ (planePath σ) ∧
      ∀ y ∈ plane 0, planePath σ y (1 + σ) = e₀ + y := by
  refine ⟨{
    isSmoothFamilyAt := fun s _ y _ => isSmoothFamilyAt_planes _ s y
    isCompact_sublevel := isCompact_sublevel_planes
    level_pos := two_pos
    critical_lt := fun s hs y hy h => by
      rw [norm_sq_of_critical_planes hy h]
      nlinarith [hs.1, hs.2]
    rescaling_pos := by linarith
    isInwardAtLevel := isInwardAtLevel_planes (by linarith) (by linarith)
    start := fun y hy _ => planePath_zero σ hy
    isTransportLine := fun y _ _ => isTransportLine_planePath σ y
    isLiouvilleLine := fun y _ _ => isLiouvilleLine_planePath σ y }, fun y hy => ?_⟩
  have h0 : y 0 = 0 := by simpa [plane] using hy
  ext i; fin_cases i <;>
    simp [planePath, e₀, e₁, zero_le_one.trans hσ, not_le.2 (zero_lt_one.trans_le hσ), h0]

theorem isTransportLine_planes (y : ℂ) :
    IsTransportLine plane 0 (fun s => (s : ℂ) • e₀ + y • e₁) (Icc 0 1) := by
  intro s _
  refine ⟨by simp [plane, e₀, e₁], e₀, ?_, fun w hw => ?_⟩
  · simpa using (((hasDerivAt_id s).ofReal_comp.smul_const e₀).add_const (y • e₁)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
  · rw [inner_eq_of_tangent (by simp [plane, e₀, e₁]) hw]
    simp [e₀]

theorem not_isTransportLine_slanted :
    ¬ IsTransportLine plane 0 (fun s => (s : ℂ) • (e₀ + e₁)) (Icc 0 1) := by
  intro h
  obtain ⟨hu, V, hV, hw⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 : HasDerivWithinAt (fun s : ℝ => (s : ℂ) • (e₀ + e₁)) (e₀ + e₁) (Icc 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const (e₀ + e₁)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
  obtain rfl := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hV h1
  have h2 := hw e₁ ((mem_tangent_plane hu).2 (by simp [e₁]))
  simp [PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁] at h2

/-- The Liouville flow of a vector space multiplies by `e^{t/2}`. -/
theorem isLiouvilleLine_univ (y : ℂ) :
    IsLiouvilleLine (univ : Set ℂ) (fun t => (Real.exp (1 / 2 * t + 0) : ℝ) * y) univ := by
  intro t _
  refine ⟨mem_univ _, ((1 / 2 * Real.exp (1 / 2 * t + 0) : ℝ) : ℂ) * y, by simp [tangent_univ],
    ((hasDerivAt_exp_coeff (1 / 2) 0 t).mul_const y).hasDerivWithinAt, fun w _ => ?_⟩
  simp; right; ring_nf

theorem not_isLiouvilleLine_const :
    ¬ IsLiouvilleLine (univ : Set ℂ) (fun _ => (1 : ℂ)) univ := by
  intro h
  obtain ⟨-, V, -, hV, hw⟩ := h 0 trivial
  obtain rfl := uniqueDiffWithinAt_univ.eq_deriv _ hV (hasDerivWithinAt_const (0 : ℝ) univ (1 : ℂ))
  have := hw 1 (by simp [tangent_univ])
  norm_num at this

/-- On a single point the projection of the position vanishes. -/
theorem isLiouvilleLine_point :
    IsLiouvilleLine ({1} : Set ℂ) (fun _ => (1 : ℂ)) univ := fun t _ =>
  ⟨rfl, 0, zero_mem _, hasDerivWithinAt_const _ _ _, fun w hw => by
    rw [tangent_singleton, Submodule.mem_bot] at hw; simp [hw]⟩

section Constant

theorem isTransportLine_point (σ : ℝ) :
    IsTransportLine (fun _ => ({1} : Set ℂ)) σ (fun _ => (1 : ℂ)) univ := fun s _ =>
  ⟨rfl, 0, hasDerivWithinAt_const _ _ _, fun w hw => by
    rw [tangent_singleton, Submodule.mem_bot] at hw; simp [hw]⟩

/-- In the whole line the field is minus `σ / 2` times the position. -/
theorem isTransportLine_line :
    IsTransportLine (fun _ => (univ : Set ℂ)) 2
      (fun s => ((Real.exp (-1 * s + 0) : ℝ) : ℂ)) univ := fun s _ => by
  refine ⟨mem_univ _, _, (hasDerivAt_exp_coeff (-1) 0 s).hasDerivWithinAt, fun w _ => ?_⟩
  simp

theorem orth_univ_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V x : E) :
    (∀ w ∈ tangent univ x, ⟪V, w⟫_ℂ = 0) ↔ V = 0 := by
  simp only [tangent_univ, Submodule.mem_top, true_implies]
  exact ⟨fun h => inner_self_eq_zero.1 (h V), fun h w => by simp [h]⟩

/-- The transport path of the constant family of the complex line: the point is contracted up to
the time one and then expanded. -/
def linePath (σ : ℝ) (y : ℂ) (s : ℝ) : ℂ :=
  (Real.exp (if s ≤ 1 then -(σ * s) / 2 else (s - 1 - σ) / 2) : ℝ) * y

theorem linePath_of_le {σ s : ℝ} (hs : s ≤ 1) (y : ℂ) :
    linePath σ y s = (Real.exp (-σ / 2 * s + 0) : ℝ) * y := by
  rw [linePath, if_pos hs]
  ring_nf

theorem linePath_of_ge {σ s : ℝ} (hs : 1 ≤ s) (y : ℂ) :
    linePath σ y s = (Real.exp (1 / 2 * s + -(1 + σ) / 2) : ℝ) * y := by
  rcases hs.eq_or_lt with rfl | h
  · rw [linePath, if_pos le_rfl]
    ring_nf
  · rw [linePath, if_neg h.not_ge]
    ring_nf

theorem isInwardAtLevel_line {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    IsInwardAtLevel (fun _ => (univ : Set ℂ)) c σ := fun u _ s _ he V _ ho => by
  have hV : V = -(((σ / 2 : ℝ) : ℂ) • u s) := eq_neg_of_add_eq_zero_left ((orth_univ_iff _ _).1 ho)
  rw [hV, inner_neg_right, inner_smul_right, map_neg, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  nlinarith

theorem isCompact_sublevel_line (a : ℝ) :
    IsCompact {p : ℝ × ℂ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ (univ : Set ℂ) ∧ ‖p.2‖ ^ 2 / 4 ≤ a} :=
  isCompact_sublevel (F := fun _ => univ)
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_univ.preimage continuous_snd)) a

theorem eq_zero_of_critical_line {y : ℂ}
    (h : ∀ w ∈ tangent (univ : Set ℂ) y, RCLike.re ⟪y, w⟫_ℂ = 0) : y = 0 := by
  have h1 := h y (by simp [tangent_univ])
  rw [inner_self_eq_norm_sq] at h1
  simpa using h1

theorem isTransportLine_linePath (σ : ℝ) (y : ℂ) :
    IsTransportLine (fun _ => univ) σ (linePath σ y) (Icc 0 1) := fun s hs => by
  refine ⟨mem_univ _, _, ((hasDerivAt_exp_coeff (-σ / 2) 0 s).mul_const y).hasDerivWithinAt.congr
    (fun r hr => linePath_of_le hr.2 y) (linePath_of_le hs.2 y), (orth_univ_iff _ _).2 ?_⟩
  rw [linePath_of_le hs.2]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem isLiouvilleLine_linePath (σ : ℝ) (y : ℂ) {I : Set ℝ} (hI : ∀ s ∈ I, 1 ≤ s) :
    IsLiouvilleLine univ (linePath σ y) I := fun s hs => by
  refine ⟨mem_univ _, _, by simp [tangent_univ],
    ((hasDerivAt_exp_coeff (1 / 2) _ s).mul_const y).hasDerivWithinAt.congr
      (fun r hr => linePath_of_ge (hI r hr) y) (linePath_of_ge (hI s hs) y),
    (orth_univ_iff _ _).2 ?_⟩
  rw [linePath_of_ge (hI s hs)]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- The constant family of the complex line has rescaled transport at every level, with every
rescaling, and it is the identity. -/
theorem isRescaledTransport_line {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    IsRescaledTransport (fun _ => (univ : Set ℂ)) c σ (linePath σ) ∧
      ∀ y, linePath σ y (1 + σ) = y :=
  ⟨{isSmoothFamilyAt := fun _ _ y _ => isSmoothFamilyAt_of_isOpen isOpen_univ (mem_univ y)
    isCompact_sublevel := isCompact_sublevel_line
    level_pos := hc
    critical_lt := fun s _ y _ h => by simpa [eq_zero_of_critical_line h] using hc
    rescaling_pos := hσ
    isInwardAtLevel := isInwardAtLevel_line hc hσ
    start := fun y _ _ => by simp [linePath]
    isTransportLine := fun y _ _ => isTransportLine_linePath σ y
    isLiouvilleLine := fun y _ _ => isLiouvilleLine_linePath σ y fun _ hs => hs.1 },
    fun y => by simp [linePath, hσ.not_ge]⟩

/-- Only the points of the first fibre below the level are transported: the paths given for the
other points are arbitrary. -/
theorem isRescaledTransport_line_below {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    IsRescaledTransport (fun _ => (univ : Set ℂ)) c σ
      fun y => if ‖y‖ ^ 2 / 4 ≤ c then linePath σ y else 1 :=
  have h := (isRescaledTransport_line hc hσ).1
  { h with
    start := fun y hy hyc => by simpa [hyc] using h.start y hy hyc
    isTransportLine := fun y hy hyc => by simpa [hyc] using h.isTransportLine y hy hyc
    isLiouvilleLine := fun y hy hyc => by simpa [hyc] using h.isLiouvilleLine y hy hyc }

end Constant

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Along the Liouville field `Z` the potential `ψ = ‖·‖² / 4` grows at the rate `‖Z‖²`, which is at
most `ψ`. -/
theorem liouville_estimate {Y : Set E} {u : ℝ → E} {I : Set ℝ} (h : IsLiouvilleLine Y u I) {s : ℝ}
    (hs : s ∈ I) : ∃ Z ∈ tangent Y (u s), HasDerivWithinAt u Z I s ∧
      HasDerivWithinAt (fun t => ‖u t‖ ^ 2 / 4) (‖Z‖ ^ 2) I s ∧ ‖Z‖ ^ 2 ≤ ‖u s‖ ^ 2 / 4 := by
  obtain ⟨-, Z, hZ, hd, ho⟩ := h s hs
  have h1 : ‖Z‖ ^ 2 = RCLike.re ⟪u s, Z⟫_ℂ / 2 := by
    have h2 := congrArg RCLike.re (ho Z hZ)
    rw [inner_sub_left, inner_smul_left, map_sub, inner_self_eq_norm_sq, Complex.conj_ofReal] at h2
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.zero_re] at h2 ⊢
    linarith
  refine ⟨Z, hZ, hd, ?_, ?_⟩
  · have h2 := ((RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivWithinAt s
      (hd.inner ℂ hd)).div_const 4
    simp only [Function.comp_def, RCLike.reCLM_apply, inner_self_eq_norm_sq, map_add] at h2
    refine h2.congr_deriv ?_
    rw [inner_re_symm Z (u s), h1]
    ring
  · have h2 : RCLike.re ⟪u s, Z⟫_ℂ ≤ ‖u s‖ * ‖Z‖ := re_inner_le_norm (u s) Z
    have h3 : ‖Z‖ * ‖Z‖ ≤ ‖u s‖ / 2 * ‖Z‖ := by nlinarith
    rcases (norm_nonneg Z).eq_or_lt with h4 | h4
    · rw [← h4, zero_pow two_ne_zero]
      positivity
    · have h5 := le_of_mul_le_mul_right h3 h4
      nlinarith [norm_nonneg (u s)]

end Estimate

section Gradients

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The vector `Z` is the gradient at `y` of the restriction of `ψ = ‖·‖² / 4` to `Y`. -/
def IsFibreGradient (Y : Set E) (y Z : E) : Prop :=
  Z ∈ tangent Y y ∧
    ∀ w ∈ tangent Y y, RCLike.re ⟪Z, w⟫_ℂ = fderiv ℝ (fun x : E => ‖x‖ ^ 2 / 4) y w

theorem fderiv_potential (y w : E) :
    fderiv ℝ (fun x : E => ‖x‖ ^ 2 / 4) y w = RCLike.re ⟪((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ := by
  have h := ((RCLike.reCLM (K := ℂ)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℂ (hasFDerivAt_id y))).mul_const (1 / 4)
  have h1 : (fun x : E => ‖x‖ ^ 2 / 4) =
      fun x => (RCLike.reCLM (K := ℂ) ∘ fun t => ⟪id t, id t⟫_ℂ) x * (1 / 4) := funext fun x => by
    rw [Function.comp_apply, RCLike.reCLM_apply, id, inner_self_eq_norm_sq]
    ring
  rw [h1, h.fderiv]
  have h2 := inner_re_symm (𝕜 := ℂ) w y
  simp only [RCLike.re_to_complex] at h2
  simp [inner_smul_left, h2]
  ring

/-- On complex tangent spaces the gradient is the orthogonal projection of half the position. -/
theorem isFibreGradient_iff {Y : Set E} {y Z : E}
    (hT : ∀ w ∈ tangent Y y, Complex.I • w ∈ tangent Y y) :
    IsFibreGradient Y y Z ↔
      Z ∈ tangent Y y ∧ ∀ w ∈ tangent Y y, ⟪Z - ((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 := by
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have h1 : ∀ w ∈ tangent Y y, RCLike.re ⟪Z - ((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 := fun w hw => by
      rw [inner_sub_left, map_sub, h w hw, fderiv_potential, sub_self]
    refine Complex.ext (h1 w hw) ?_
    have h2 := h1 _ (hT w hw)
    rw [inner_smul_right] at h2
    simpa using h2
  · have h1 := congrArg RCLike.re (h w hw)
    rw [inner_sub_left, map_sub, ← fderiv_potential, map_zero] at h1
    exact sub_eq_zero.1 h1

/-- The vectors orthogonal to everything orthogonal to `ν` are the multiples of `ν`. -/
theorem eq_smul_of_orthogonal {ν V : E} (hν : ν ≠ 0)
    (h : ∀ w, ⟪ν, w⟫_ℂ = 0 → ⟪V, w⟫_ℂ = 0) : V = (⟪ν, V⟫_ℂ / ⟪ν, ν⟫_ℂ) • ν := by
  have h0 : ⟪ν, ν⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hν
  have h1 : ⟪ν, V - (⟪ν, V⟫_ℂ / ⟪ν, ν⟫_ℂ) • ν⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h0, sub_self]
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_smul_left, h _ h1, h1,
    mul_zero, sub_self]

variable [FiniteDimensional ℂ E]

/-- On the complex submanifold `f = 0` the Liouville lines are the integral curves of the gradient of
`ψ`. -/
theorem isLiouvilleLine_iff_gradient {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {f : E → W} (hf : ContDiff ℝ ∞ f) (hd : Differentiable ℂ f)
    (hs : ∀ y, f y = 0 → Function.Surjective (fderiv ℂ f y)) {u : ℝ → E} {I : Set ℝ} :
    IsLiouvilleLine {y | f y = 0} u I ↔ ∀ s ∈ I, f (u s) = 0 ∧
      ∃ Z, IsFibreGradient {y | f y = 0} (u s) Z ∧ HasDerivWithinAt u Z I s := by
  have h : SeidelSmith.IsRegularFibre f {y | f y = 0} := ⟨hf, hd, hs, fun _ => Iff.rfl⟩
  refine forall₂_congr fun s _ => and_congr_right fun hs => exists_congr fun Z => ?_
  rw [isFibreGradient_iff fun w hw => ?_]
  · tauto
  · rw [h.mem_tangent_iff hs] at hw ⊢
    rw [map_smul, hw, smul_zero]

/-- **The parallel transport field.**  Let the fibres of the holomorphic function `f` over the path
`γ` be regular.  The lines of the transport are the integral curves of
`∇ f / ‖∇ f‖² · γ'` minus `σ` times the fibrewise gradient of `ψ`. -/
theorem isTransportLine_iff_gradient {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hd : Differentiable ℂ f)
    {γ γ' : ℝ → ℂ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hγ : ∀ s ∈ I, HasDerivWithinAt γ (γ' s) I s) (h0 : ∀ s ∈ I, ∀ y, f y = γ s → ∇ f y ≠ 0) {σ : ℝ}
    {u : ℝ → E} : IsTransportLine (fun s => f ⁻¹' {γ s}) σ u I ↔
      ∀ s ∈ I, f (u s) = γ s ∧ ∃ Z, IsFibreGradient (f ⁻¹' {γ s}) (u s) Z ∧
        HasDerivWithinAt u ((γ' s / (‖∇ f (u s)‖ : ℂ) ^ 2) • ∇ f (u s) - (σ : ℂ) • Z) I s := by
  have hY : ∀ s ∈ I, SeidelSmith.IsRegularFibre (fun y => f y - γ s) (f ⁻¹' {γ s}) := fun s hs =>
    { contDiff := hf.sub contDiff_const
      differentiable := hd.sub_const _
      surjective := fun y hy c => by
        have h1 : ⟪∇ f y, ∇ f y⟫_ℂ ≠ 0 := inner_self_ne_zero.2 (h0 s hs y hy)
        refine ⟨(c / ⟪∇ f y, ∇ f y⟫_ℂ) • ∇ f y, ?_⟩
        rw [fderiv_sub_const, map_smul, ← inner_gradient_left, smul_eq_mul, div_mul_cancel₀ _ h1]
      mem_iff := fun y => sub_eq_zero.symm }
  have hT : ∀ s ∈ I, ∀ y, f y = γ s → ∀ w, w ∈ tangent (f ⁻¹' {γ s}) y ↔ ⟪∇ f y, w⟫_ℂ = 0 :=
    fun s hs y hy w => by
      rw [(hY s hs).mem_tangent_iff hy, fderiv_sub_const, inner_gradient_left]
  have hg : ∀ s ∈ I, ∀ y, f y = γ s → ∀ Z, IsFibreGradient (f ⁻¹' {γ s}) y Z ↔
      ⟪∇ f y, Z⟫_ℂ = 0 ∧ ∀ w, ⟪∇ f y, w⟫_ℂ = 0 → ⟪Z - ((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 :=
    fun s hs y hy Z => by
      rw [isFibreGradient_iff fun w hw => ?_]
      · simp only [hT s hs y hy]
      · rw [hT s hs y hy] at hw ⊢
        rw [inner_smul_right, hw, mul_zero]
  constructor
  · intro h s hs
    obtain ⟨hus, V, hV, ho⟩ := h s hs
    replace hus : f (u s) = γ s := hus
    set ν := ∇ f (u s) with hν
    have hν0 : ⟪ν, ν⟫_ℂ ≠ 0 := inner_self_ne_zero.2 (h0 s hs _ hus)
    have h1 : ⟪ν, V⟫_ℂ = γ' s := by
      have h2 : HasDerivWithinAt (f ∘ u) (fderiv ℂ f (u s) V) I s :=
        ((hd (u s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s hV
      rw [inner_gradient_left]
      exact (hI s hs).eq_deriv _ h2 ((hγ s hs).congr (fun r hr => (h r hr).1) hus)
    let Z : E := ((1 / 2 : ℝ) : ℂ) • (u s - (⟪ν, u s⟫_ℂ / ⟪ν, ν⟫_ℂ) • ν)
    have hZ : ⟪ν, Z⟫_ℂ = 0 := by
      simp only [Z, inner_smul_right, inner_sub_right, div_mul_cancel₀ _ hν0, sub_self, mul_zero]
    refine ⟨hus, Z, (hg s hs _ hus Z).2 ⟨hZ, fun w hw => ?_⟩, hV.congr_deriv ?_⟩
    · have h2 : Z - ((1 / 2 : ℝ) : ℂ) • u s =
          (-(((1 / 2 : ℝ) : ℂ) * (⟪ν, u s⟫_ℂ / ⟪ν, ν⟫_ℂ))) • ν := by
        simp only [Z]
        module
      rw [h2, inner_smul_left, hw, mul_zero]
    · have h2 := eq_smul_of_orthogonal (inner_self_ne_zero.1 hν0) fun w hw =>
        ho w ((hT s hs _ hus w).2 hw)
      rw [inner_add_right, inner_smul_right, h1, add_div, add_smul, ← eq_sub_iff_add_eq] at h2
      rw [h2, show (‖ν‖ : ℂ) ^ 2 = ⟪ν, ν⟫_ℂ from (inner_self_eq_norm_sq_to_K ν).symm]
      simp only [Z]
      push_cast
      module
  · intro h s hs
    obtain ⟨hus, Z, hZ, hV⟩ := h s hs
    refine ⟨hus, _, hV, fun w hw => ?_⟩
    rw [hT s hs _ hus] at hw
    have h1 := ((hg s hs _ hus Z).1 hZ).2 w hw
    have h2 : (γ' s / (‖∇ f (u s)‖ : ℂ) ^ 2) • ∇ f (u s) - (σ : ℂ) • Z + ((σ / 2 : ℝ) : ℂ) • u s =
        (γ' s / (‖∇ f (u s)‖ : ℂ) ^ 2) • ∇ f (u s) - (σ : ℂ) • (Z - ((1 / 2 : ℝ) : ℂ) • u s) := by
      push_cast
      module
    rw [h2, inner_sub_left, inner_smul_left, inner_smul_left, hw, h1, mul_zero, mul_zero, sub_zero]

end Gradients

section AffineQuadric

/-- The space of the local model of an isolated `(A₁)` singularity. -/
abbrev C3 := EuclideanSpace ℂ (Fin 3)

/-- The affine quadric `z₁² + z₂² + z₃² = r`, a fibre of the source's local model. -/
def quadric (r : ℝ) : Set C3 :=
  {z | ∑ i, z i ^ 2 = (r : ℂ)}

/-- The complex conjugate of a vector. -/
def bar (z : C3) : C3 :=
  WithLp.toLp 2 fun i => conj (z i)

theorem inner_bar (z w : C3) : ⟪bar z, w⟫_ℂ = ∑ i, z i * w i := by
  simp [PiLp.inner_apply, bar, mul_comm]

theorem norm_sq_eq (z : C3) : ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ i, z i * conj (z i) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_conj']; push_cast; rfl

/-- The derivative of `z₁² + z₂² + z₃²`. -/
theorem hasFDerivAt_sum_sq (z : C3) :
    HasFDerivAt (fun x : C3 => ∑ i, x i ^ 2) ((2 : ℂ) • innerSL ℂ (bar z)) z := by
  have h : HasFDerivAt (fun x : C3 => ∑ i, x i ^ 2)
      (∑ i, (2 * z i) • (EuclideanSpace.proj i : C3 →L[ℂ] ℂ)) z :=
    HasFDerivAt.fun_sum fun i _ => by
      simpa [mul_comm] using (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.pow 2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [inner_bar, Finset.mul_sum, mul_assoc]

theorem bar_ne_zero {r : ℝ} (hr : r ≠ 0) {z : C3} (hz : z ∈ quadric r) : bar z ≠ 0 := fun h => by
  have h1 : ⟪bar z, z⟫_ℂ = (r : ℂ) := by
    rw [inner_bar, ← show ∑ i, z i ^ 2 = (r : ℂ) from hz]
    exact Finset.sum_congr rfl fun i _ => (sq (z i)).symm
  rw [h, inner_zero_left] at h1
  exact hr (Complex.ofReal_eq_zero.1 h1.symm)

/-- The quadrics over nonzero values are regular fibres. -/
theorem isRegularFibre_quadric {r : ℝ} (hr : r ≠ 0) :
    SeidelSmith.IsRegularFibre (fun z : C3 => ∑ i, z i ^ 2 - r) (quadric r) where
  contDiff := by fun_prop
  differentiable := by fun_prop
  surjective z hz c := by
    have h1 : ⟪bar z, bar z⟫_ℂ ≠ 0 := inner_self_ne_zero.2 (bar_ne_zero hr hz)
    refine ⟨(c / (2 * ⟪bar z, bar z⟫_ℂ)) • bar z, ?_⟩
    rw [((hasFDerivAt_sum_sq z).sub_const (r : ℂ)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, inner_smul_right, smul_eq_mul]
    field_simp
  mem_iff z := sub_eq_zero.symm

/-- The tangent space of a quadric at `z` consists of the vectors orthogonal to the conjugate
of `z`. -/
theorem mem_tangent_quadric {r : ℝ} (hr : r ≠ 0) {z : C3} (hz : z ∈ quadric r) {w : C3} :
    w ∈ tangent (quadric r) z ↔ ⟪bar z, w⟫_ℂ = 0 := by
  rw [(isRegularFibre_quadric hr).mem_tangent_iff hz,
    ((hasFDerivAt_sum_sq z).sub_const (r : ℂ)).fderiv]
  simp

theorem le_norm_sq {r : ℝ} {z : C3} (hz : z ∈ quadric r) : |r| ≤ ‖z‖ ^ 2 := by
  have h1 : ‖∑ i, z i ^ 2‖ = |r| := by rw [show ∑ i, z i ^ 2 = (r : ℂ) from hz]; simp
  rw [← h1, EuclideanSpace.norm_sq_eq]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_pow _ _)

/-- The squared norm of the point of the quadric of squared radius `R` that corresponds to `z` when
the product of the real and the imaginary part is multiplied by `m`. -/
def height (r : ℝ) (z : C3) (R m : ℝ) : ℝ :=
  √(R ^ 2 + m ^ 2 * ((‖z‖ ^ 2) ^ 2 - r ^ 2))

/-- The factor of the real part. -/
def stretch (r : ℝ) (z : C3) (R m : ℝ) : ℝ :=
  √((height r z R m + R) / (‖z‖ ^ 2 + r))

/-- The point of the quadric of squared radius `R` with real and imaginary parts in the directions
of those of `z`, and with the product of their lengths multiplied by `m`. -/
def carry (r : ℝ) (z : C3) (R m : ℝ) : C3 :=
  ((stretch r z R m + m / stretch r z R m) / 2) • z +
    ((stretch r z R m - m / stretch r z R m) / 2) • bar z

variable {r R m : ℝ} {z : C3}

theorem sq_height (hz : z ∈ quadric r) :
    height r z R m ^ 2 = R ^ 2 + m ^ 2 * ((‖z‖ ^ 2) ^ 2 - r ^ 2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg r) (le_norm_sq hz) 2
  rw [sq_abs] at h1
  exact Real.sq_sqrt (add_nonneg (sq_nonneg R) (mul_nonneg (sq_nonneg m) (sub_nonneg.2 h1)))

theorem le_height (hR : 0 < R) (hz : z ∈ quadric r) : R ≤ height r z R m := by
  have h1 := pow_le_pow_left₀ (abs_nonneg r) (le_norm_sq hz) 2
  rw [sq_abs] at h1
  refine (pow_le_pow_iff_left₀ hR.le (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [show √_ = height r z R m from rfl, sq_height hz]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg m) (sub_nonneg.2 h1))

theorem stretch_pos (hr : 0 < r) (hR : 0 < R) (hz : z ∈ quadric r) : 0 < stretch r z R m :=
  Real.sqrt_pos.2 (div_pos (by linarith [le_height (m := m) hR hz]) (by positivity))

theorem sq_stretch (hr : 0 < r) (hR : 0 < R) (hz : z ∈ quadric r) :
    stretch r z R m ^ 2 * (‖z‖ ^ 2 + r) = height r z R m + R := by
  have h1 : 0 < ‖z‖ ^ 2 + r := by positivity
  rw [stretch, Real.sq_sqrt (div_nonneg (by linarith [le_height (m := m) hR hz]) h1.le),
    div_mul_cancel₀ _ h1.ne']

theorem sq_div_stretch (hr : 0 < r) (hR : 0 < R) (hz : z ∈ quadric r) :
    (m / stretch r z R m) ^ 2 * (‖z‖ ^ 2 - r) = height r z R m - R := by
  have h1 := stretch_pos (m := m) hr hR hz
  have h2 := sq_stretch (m := m) hr hR hz
  have h3 := sq_height (R := R) (m := m) hz
  have h4 := le_height (m := m) hR hz
  have h5 : (height r z R m + R) ≠ 0 := by linarith
  have h6 : ‖z‖ ^ 2 + r ≠ 0 := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h1.ne')]
  refine mul_right_cancel₀ h6 ?_
  rw [mul_assoc (height r z R m - R), h2]
  linear_combination -h3

/-- The carried point lies on its quadric and has the stated height. -/
theorem carry_mem (hr : 0 < r) (hR : 0 < R) (hz : z ∈ quadric r) :
    carry r z R m ∈ quadric R ∧ ‖carry r z R m‖ ^ 2 = height r z R m := by
  have h1 := sq_stretch (m := m) hr hR hz
  have h2 := sq_div_stretch (m := m) hr hR hz
  set a := stretch r z R m
  set b := m / a
  have hz0 : ∑ i, z i ^ 2 = (r : ℂ) := hz
  have hz1 : ∑ i, conj (z i) ^ 2 = (r : ℂ) := by simpa using congrArg conj hz0
  have hz2 := norm_sq_eq z
  have hc : ∀ i, carry r z R m i = ((a + b) / 2 : ℝ) * z i + ((a - b) / 2 : ℝ) * conj (z i) :=
    fun i => by simp [carry, bar, a, b]
  constructor
  · show ∑ i, carry r z R m i ^ 2 = (R : ℂ)
    have h3 : ∑ i, carry r z R m i ^ 2 = (((a + b) / 2 : ℝ) : ℂ) ^ 2 * ∑ i, z i ^ 2 +
        2 * ((a + b) / 2 : ℝ) * ((a - b) / 2 : ℝ) * ∑ i, z i * conj (z i) +
          (((a - b) / 2 : ℝ) : ℂ) ^ 2 * ∑ i, conj (z i) ^ 2 := by
      simp only [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, hz0, hz1, ← hz2]
    norm_cast
    linear_combination h1 / 2 - h2 / 2
  · have h3 : ((‖carry r z R m‖ ^ 2 : ℝ) : ℂ) = ((a + b) / 2 : ℝ) * ((a - b) / 2 : ℝ) *
        ∑ i, z i ^ 2 + ((((a + b) / 2 : ℝ) : ℂ) ^ 2 + (((a - b) / 2 : ℝ) : ℂ) ^ 2) *
          ∑ i, z i * conj (z i) + ((a + b) / 2 : ℝ) * ((a - b) / 2 : ℝ) * ∑ i, conj (z i) ^ 2 := by
      rw [norm_sq_eq]
      simp only [hc, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hz0, hz1, ← hz2] at h3
    norm_cast at h3
    rw [h3]
    linear_combination h1 / 2 + h2 / 2

theorem carry_self (hr : 0 < r) : carry r z r 1 = z := by
  have h0 : height r z r 1 = ‖z‖ ^ 2 := by
    rw [height]
    ring_nf
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)
  have h1 : stretch r z r 1 = 1 := by
    rw [stretch, h0, div_self (by positivity), Real.sqrt_one]
  simp [carry, h1]

/-- The real and the imaginary part of a point carried along grow at the rates given by the change
of the quadric and of the factor. -/
theorem hasDerivWithinAt_stretch (hr : 0 < r) (hz : z ∈ quadric r) {R m : ℝ → ℝ} {R' μ s : ℝ}
    {I : Set ℝ} (hR : HasDerivWithinAt R R' I s) (hm : HasDerivWithinAt m (μ * m s) I s)
    (hRs : 0 < R s) :
    HasDerivWithinAt (fun t => stretch r z (R t) (m t)) (stretch r z (R s) (m s) *
      ((R' - μ * R s) / (2 * height r z (R s) (m s)) + μ / 2)) I s := by
  have h1 := sq_height (R := R s) (m := m s) hz
  have h2 := le_height (m := m s) hRs hz
  have h3 := stretch_pos (m := m s) hr hRs hz
  have h4 := sq_stretch (m := m s) hr hRs hz
  have hN : 0 < height r z (R s) (m s) := hRs.trans_le h2
  have hd : 0 < ‖z‖ ^ 2 + r := by positivity
  have hH : HasDerivWithinAt (fun t => height r z (R t) (m t))
      ((R s * R' + μ * (height r z (R s) (m s) ^ 2 - R s ^ 2)) / height r z (R s) (m s)) I s := by
    have h5 := ((hR.fun_pow 2).fun_add ((hm.fun_pow 2).mul_const ((‖z‖ ^ 2) ^ 2 - r ^ 2))).sqrt
      (h1.symm ▸ pow_ne_zero 2 hN.ne')
    refine h5.congr_deriv ?_
    rw [show √_ = height r z (R s) (m s) from rfl, h1]
    field_simp
    ring
  have hS := ((hH.fun_add hR).div_const (‖z‖ ^ 2 + r)).sqrt
    (div_pos (by linarith) hd).ne'
  refine hS.congr_deriv ?_
  rw [show √_ = stretch r z (R s) (m s) from rfl]
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination -(R' + μ * (height r z (R s) (m s) - R s)) * h4

/-- The velocity of a point carried along is a multiple of the conjugate position, which is
orthogonal to the quadric, plus a multiple of the position. -/
theorem hasDerivWithinAt_carry (hr : 0 < r) (hz : z ∈ quadric r) {R m : ℝ → ℝ} {R' μ s : ℝ}
    {I : Set ℝ} (hR : HasDerivWithinAt R R' I s) (hm : HasDerivWithinAt m (μ * m s) I s)
    (hRs : 0 < R s) :
    HasDerivWithinAt (fun t => carry r z (R t) (m t))
      (((R' - μ * R s) / (2 * height r z (R s) (m s))) • bar (carry r z (R s) (m s)) +
        (μ / 2) • carry r z (R s) (m s)) I s := by
  have h1 := hasDerivWithinAt_stretch hr hz hR hm hRs
  have h2 := (stretch_pos (m := m s) hr hRs hz).ne'
  have h3 := hm.fun_div h1 h2
  refine ((((h1.fun_add h3).div_const 2).smul_const z).fun_add
    (((h1.fun_sub h3).div_const 2).smul_const (bar z))).congr_deriv ?_
  ext i
  simp only [carry, bar, PiLp.add_apply, PiLp.smul_apply, map_add, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  push_cast
  have h4 : ((stretch r z (R s) (m s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  field_simp
  ring

/-- The Liouville flow of an affine quadric: the product of the lengths of the real and of the
imaginary part grows like the exponential function. -/
theorem isLiouvilleLine_quadric (hr : 0 < r) (hz : z ∈ quadric r) :
    IsLiouvilleLine (quadric r) (fun t => carry r z r (Real.exp t)) univ := by
  intro t _
  have hu := (carry_mem (m := Real.exp t) hr hr hz).1
  have hd := hasDerivWithinAt_carry (I := univ) (s := t) hr hz (hasDerivWithinAt_const t univ r)
    (m := Real.exp) (μ := 1)
    ((one_mul (Real.exp t)).symm ▸ (Real.hasDerivAt_exp t).hasDerivWithinAt) hr
  refine ⟨hu, _, velocity_mem_tangent (c := fun t => carry r z r (Real.exp t))
    (hasDerivWithinAt_univ.1 hd) fun t => (carry_mem hr hr hz).1, hd, fun w hw => ?_⟩
  rw [add_sub_assoc, ← Complex.coe_smul, ← Complex.coe_smul, sub_self, add_zero, inner_smul_left,
    (mem_tangent_quadric hr.ne' hu).1 hw, mul_zero]

/-- The Liouville flow of an affine quadric exists for all times, from every point. -/
theorem exists_isLiouvilleLine_quadric (hr : 0 < r) (hz : z ∈ quadric r) :
    ∃ u, u 0 = z ∧ IsLiouvilleLine (quadric r) u univ :=
  ⟨_, by simp [carry_self hr], isLiouvilleLine_quadric hr hz⟩

theorem inner_self_eq (z : C3) : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_eq, PiLp.inner_apply]
  rfl

theorem norm_bar (z : C3) : ‖bar z‖ = ‖z‖ := by
  simp [EuclideanSpace.norm_eq, bar]

/-- The critical points of `‖·‖² / 4` on the quadric lie on the real sphere. -/
theorem norm_sq_of_critical (hr : 0 < r) (hz : z ∈ quadric r)
    (h : ∀ w ∈ tangent (quadric r) z, RCLike.re ⟪z, w⟫_ℂ = 0) : ‖z‖ ^ 2 = r := by
  have h1 : ∀ w, ⟪bar z, w⟫_ℂ = 0 → ⟪z, w⟫_ℂ = 0 := fun w hw => by
    have h2 := h w ((mem_tangent_quadric hr.ne' hz).2 hw)
    have h3 := h (Complex.I • w) ((mem_tangent_quadric hr.ne' hz).2 (by
      rw [inner_smul_right, hw, mul_zero]))
    rw [inner_smul_right] at h3
    exact Complex.ext (by simpa using h2) (by simpa using h3)
  have h2 := congrArg (fun v => ⟪z, v⟫_ℂ) (eq_smul_of_orthogonal (bar_ne_zero hr.ne' hz) h1)
  have h3 : ⟪bar z, z⟫_ℂ = (r : ℂ) := by
    rw [inner_bar, ← show ∑ i, z i ^ 2 = (r : ℂ) from hz]
    exact Finset.sum_congr rfl fun i _ => (sq (z i)).symm
  have h4 : ⟪z, bar z⟫_ℂ = (r : ℂ) := by
    rw [← inner_conj_symm, h3, Complex.conj_ofReal]
  have h5 : (0 : ℝ) < ‖z‖ ^ 2 := hr.trans_le ((le_abs_self r).trans (le_norm_sq hz))
  simp only [inner_smul_right] at h2
  rw [inner_self_eq, h3, h4, inner_self_eq, norm_bar] at h2
  have h6 : ‖z‖ ^ 2 = r / ‖z‖ ^ 2 * r := by exact_mod_cast h2
  rw [div_mul_eq_mul_div, eq_div_iff h5.ne', ← sq, ← sq] at h6
  exact (pow_left_inj₀ h5.le hr.le two_ne_zero).1 h6

/-- The family of the quadrics over `[1, 2]`. -/
def quadricFamily (s : ℝ) : Set C3 :=
  quadric (1 + s)

theorem isSmoothFamilyAt_quadricFamily {I : Set ℝ} {s : ℝ} (hs : 0 ≤ s) {y : C3}
    (hy : y ∈ quadricFamily s) : IsSmoothFamilyAt quadricFamily I s y := by
  refine isSmoothFamilyAt_of_equation (f := fun p => ∑ i, p.2 i ^ 2 - (1 + p.1 : ℝ))
    (ContDiff.sub (by fun_prop) (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)))
    (fun r => show Differentiable ℂ fun x : C3 => ∑ i, x i ^ 2 - ((1 + r : ℝ) : ℂ) by fun_prop)
    (fun h => ?_) fun r _ x => sub_eq_zero.symm
  rw [((hasFDerivAt_sum_sq y).sub_const ((1 + s : ℝ) : ℂ)).fderiv] at h
  have h1 := congrArg (fun L => L (bar y)) h
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, zero_apply, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, inner_self_eq_zero] at h1
  exact bar_ne_zero (by linarith) hy h1

/-- On the quadrics the field at the level `c` points inward. -/
theorem isInwardAtLevel_quadricFamily {c σ : ℝ} (hc : 1 ≤ c) (hσ : 1 ≤ σ) :
    IsInwardAtLevel quadricFamily c σ := by
  intro u hu s hs hus V hV ho
  have hR : 0 < 1 + s := by linarith [hs.1]
  have hus' := hu s hs
  have hb := bar_ne_zero hR.ne' hus'
  -- the velocity plus half the position times `σ` is a multiple of the conjugate position
  have h1 := eq_smul_of_orthogonal hb fun w hw => ho w ((mem_tangent_quadric hR.ne' hus').2 hw)
  have h2 : ⟪bar (u s), u s⟫_ℂ = ((1 + s : ℝ) : ℂ) := by
    rw [inner_bar, ← show ∑ i, u s i ^ 2 = ((1 + s : ℝ) : ℂ) from hus']
    exact Finset.sum_congr rfl fun i _ => (sq (u s i)).symm
  have h3 : 2 * ⟪bar (u s), V⟫_ℂ = 1 := by
    have h4 := ((hasFDerivAt_sum_sq (u s)).restrictScalars ℝ).comp_hasDerivWithinAt s hV
    have h5 : HasDerivWithinAt (fun r : ℝ => ((1 + r : ℝ) : ℂ)) 1 (Icc 0 1) s := by
      simpa using ((hasDerivAt_id s).const_add 1).ofReal_comp.hasDerivWithinAt
    have h6 := h5.congr (fun r hr => hu r hr) hus'
    simpa using (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h4 h6
  have h4 : ⟪u s, bar (u s)⟫_ℂ = ((1 + s : ℝ) : ℂ) := by
    rw [← inner_conj_symm, h2, Complex.conj_ofReal]
  have h5 := congrArg (fun v => RCLike.re ⟪u s, v⟫_ℂ) h1
  have h6 : ⟪bar (u s), V⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination h3 / 2
  simp only [inner_add_right, inner_smul_right, map_add, h4, h2, h6, inner_self_eq] at h5
  norm_cast at h5
  rw [RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex, Complex.ofReal_re,
    Complex.ofReal_re] at h5
  rw [norm_bar, show ‖u s‖ ^ 2 = 4 * c by linarith] at h5
  have h7 : (1 / 2 + σ / 2 * (1 + s)) / (4 * c) * (1 + s) ≤ 3 / 4 * σ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ σ),
      mul_nonneg hs.1 (by linarith : 0 ≤ σ),
      mul_nonneg (mul_nonneg hs.1 hs.1) (by linarith : 0 ≤ σ)]
  rw [RCLike.re_to_complex]
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ σ)]

/-- The transport path on the quadrics. -/
def quadricPath (σ : ℝ) (z : C3) (s : ℝ) : C3 :=
  carry 1 z (1 + min s 1) (Real.exp (max s 1 - 1 - σ * min s 1))

/-- **Rescaled transport of the affine quadrics** exists at all large levels.  At its end the point
`z` has come to the point of the last quadric with real and imaginary parts in the same directions
and with the same product of their lengths. -/
theorem isRescaledTransport_quadricFamily {c σ : ℝ} (hc : 1 ≤ c) (hσ : 1 ≤ σ) :
    IsRescaledTransport quadricFamily c σ (quadricPath σ) ∧
      ∀ z, quadricPath σ z (1 + σ) = carry 1 z 2 1 := by
  have hz : ∀ {z}, z ∈ quadricFamily 0 → z ∈ quadric 1 := fun h => by simpa [quadricFamily] using h
  refine ⟨{
    isSmoothFamilyAt := fun s hs y hy => isSmoothFamilyAt_quadricFamily hs.1 hy
    isCompact_sublevel := isCompact_sublevel ?_
    level_pos := by linarith
    critical_lt := fun s hs y hy h => by
      rw [norm_sq_of_critical (by linarith [hs.1]) hy h]
      linarith [hs.2]
    rescaling_pos := by linarith
    isInwardAtLevel := isInwardAtLevel_quadricFamily hc hσ
    start := fun z _ _ => by simp [quadricPath, carry_self]
    isTransportLine := fun z h _ s hs => ?_
    isLiouvilleLine := fun z h _ s hs => ?_ }, fun z => ?_⟩
  · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq
      (by fun_prop : Continuous fun p : ℝ × C3 => ∑ i, p.2 i ^ 2)
      (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × C3 => 1 + p.1)))
  · have hR : 0 < 1 + s := by linarith [hs.1]
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, quadricPath σ z t = carry 1 z (1 + t) (Real.exp (-σ * t)) :=
      fun t ht => by simp [quadricPath, min_eq_left ht.2, max_eq_right ht.2]
    have h2 := (carry_mem (m := Real.exp (-σ * s)) one_pos hR (hz h)).1
    rw [h1 s hs]
    refine ⟨h2, _, (hasDerivWithinAt_carry one_pos (hz h) (R := fun t => 1 + t)
      ((hasDerivAt_id s).const_add 1).hasDerivWithinAt (m := fun t => Real.exp (-σ * t)) (μ := -σ)
      ?_ hR).congr h1 (h1 s hs), fun w hw => ?_⟩
    · exact (((hasDerivAt_id s).const_mul (-σ)).exp.congr_deriv (by simp; ring)).hasDerivWithinAt
    · have h3 := (mem_tangent_quadric hR.ne' h2).1 hw
      rw [← Complex.coe_smul, ← Complex.coe_smul, add_assoc, ← add_smul, inner_add_left,
        inner_smul_left, h3]
      push_cast
      simp [neg_div]
  · have h1 : ∀ t ∈ Icc 1 (1 + σ), quadricPath σ z t = carry 1 z 2 (Real.exp (t - 1 - σ)) :=
      fun t ht => by simp [quadricPath, min_eq_right ht.1, max_eq_left ht.1, one_add_one_eq_two]
    have hd := fun t => hasDerivWithinAt_carry (I := univ) (s := t) one_pos (hz h)
      (hasDerivWithinAt_const t univ (2 : ℝ)) (m := fun t => Real.exp (t - 1 - σ)) (μ := 1)
      ((((hasDerivAt_id t).sub_const 1).sub_const σ).exp.congr_deriv
        (by simp)).hasDerivWithinAt two_pos
    have h2 := fun t => (carry_mem (m := Real.exp (t - 1 - σ)) one_pos two_pos (hz h)).1
    rw [h1 s hs, quadricFamily, one_add_one_eq_two]
    refine ⟨h2 s, _, velocity_mem_tangent (c := fun t => carry 1 z 2 (Real.exp (t - 1 - σ)))
      (hasDerivWithinAt_univ.1 (hd s)) h2, ((hd s).mono (subset_univ _)).congr h1 (h1 s hs),
      fun w hw => ?_⟩
    have h3 := (mem_tangent_quadric two_ne_zero (h2 s)).1 hw
    rw [add_sub_assoc, ← Complex.coe_smul, ← Complex.coe_smul, sub_self, add_zero, inner_smul_left,
      h3, mul_zero]
  · simp [quadricPath, (by linarith : (1 : ℝ) ≤ 1 + σ), one_add_one_eq_two]

end AffineQuadric

section Nonempty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → Set E} {I : Set ℝ}
  {s : ℝ} {y : E}

/-- A smooth family has points near each of its points. -/
theorem eventually_nonempty [FiniteDimensional ℂ E] (h : IsSmoothFamilyAt F I s y) (hs : s ∈ I)
    (hy : y ∈ F s) : ∀ᶠ r in 𝓝 s, r ∈ I → (F r).Nonempty := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨k, g, hg, hsurj⟩ := h
  have h1 : HasStrictFDerivAt g (fderiv ℝ g (s, y)) (s, y) :=
    hg.self_of_nhds.1.hasStrictFDerivAt (by simp)
  have h2 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (s, y))).prodMk h1
  have h3 := h2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun w => by
    obtain ⟨v, hv⟩ := hsurj (w.2 - fderiv ℝ g (s, y) (w.1, 0))
    refine ⟨(w.1, v), Prod.ext rfl ?_⟩
    have h4 := fderiv_prod_zero h1.hasFDerivAt.differentiableAt hg.self_of_nhds.2.1 v
    rw [hv] at h4
    have h5 : ((w.1, v) : ℝ × E) = (w.1, 0) + (0, v) := by simp
    change fderiv ℝ g (s, y) (w.1, v) = w.2
    rw [h5, map_add, h4, add_sub_cancel])
  have h4 : {q : ℝ × (Fin k → ℂ) | q.1 ∈ I → q.2 = 0 → (F q.1).Nonempty} ∈ 𝓝 (s, g (s, y)) := by
    rw [← h3, mem_map]
    filter_upwards [hg] with p hp h5 h6 using ⟨p.2, (hp.2.2 h5).2 h6⟩
  rw [(hg.self_of_nhds.2.2 hs).1 hy] at h4
  exact (((Continuous.prodMk_left (0 : Fin k → ℂ)).tendsto s).eventually h4).mono
    fun r hr h5 => hr h5 rfl

/-- The point of a fibre nearest to the origin is a critical point of the potential. -/
theorem inner_eq_zero_of_isMinOn [FiniteDimensional ℂ E] (h : IsSmoothFamilyAt F I s y) (hs : s ∈ I)
    (hy : y ∈ F s) (hm : ∀ x ∈ F s, ‖y‖ ≤ ‖x‖) {w : E} (hw : w ∈ tangent (F s) y) :
    RCLike.re ⟪y, w⟫_ℂ = 0 := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨k, g, hg, hsurj⟩ := h
  have hF : ∀ᶠ x in 𝓝 y, x ∈ F s ↔ g (s, x) = 0 :=
    (((Continuous.prodMk_right s).tendsto y).eventually hg).mono fun x hx => hx.2.2 hs
  have h0 := hF.self_of_nhds.1 hy
  have hd := hg.self_of_nhds.2.1.hasFDerivAt.restrictScalars ℝ
  have hst : HasStrictFDerivAt (fun x => g (s, x))
      ((fderiv ℂ (fun x => g (s, x)) y).restrictScalars ℝ) y :=
    (hg.self_of_nhds.1.comp y (contDiff_prodMk_right s).contDiffAt).hasStrictFDerivAt' hd (by simp)
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (φ := fun x : E => ‖x‖ ^ 2) (.inl (eventually_nhdsWithin_iff.2 (hF.mono fun x hx hx' =>
      pow_le_pow_left₀ (norm_nonneg _) (hm x (hx.2 (Eq.trans hx' h0))) 2))) hst
        (hasStrictFDerivAt_norm_sq y)
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    refine hne (Prod.ext (LinearMap.ext fun z => ?_) rfl)
    obtain ⟨v, rfl⟩ := hsurj z
    simpa using hΛ v
  have hker : tangent (F s) y ≤ LinearMap.ker
      ((fderiv ℂ (fun x => g (s, x)) y).restrictScalars ℝ).toLinearMap :=
    Submodule.span_le.2 fun v hv => hd.hasFDerivWithinAt.unique_on
      (((hasFDerivWithinAt_const (0 : Fin k → ℂ) y (F s)).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.2 (hF.mono fun x hx => hx.1)) h0)) hv
  have h1 := hΛ w
  rw [show (fderiv ℂ (fun x => g (s, x)) y).restrictScalars ℝ w = 0 from hker hw, map_zero,
    zero_add] at h1
  simpa [hΛ₀, real_inner_eq_re_inner ℂ] using h1

/-- Along a path with rescaled transport all fibres have points if one has. -/
theorem nonempty_fibre [FiniteDimensional ℂ E] {c σ : ℝ} {U : E → ℝ → E}
    (h : IsRescaledTransport F c σ U) (hs : s ∈ Icc (0 : ℝ) 1) (hF : (F s).Nonempty) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : (F r).Nonempty := by
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have h1 : {t : Icc (0 : ℝ) 1 | (F t).Nonempty} = Subtype.val ⁻¹'
      (Prod.fst '' {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ ‖p.2‖ ^ 2 / 4 ≤ c}) := by
    refine Set.ext fun t => ⟨fun ⟨y, hy⟩ => ?_, fun ⟨p, hp, hpt⟩ => ⟨p.2, hpt ▸ hp.2.1⟩⟩
    -- the point nearest to the origin is critical
    obtain ⟨⟨_, m⟩, ⟨hm, rfl⟩, hmin⟩ := ((h.isCompact_sublevel (‖y‖ ^ 2 / 4)).inter_right
      (isClosed_singleton.preimage continuous_fst)).exists_isMinOn ⟨(t, y), ⟨t.2, hy, le_rfl⟩, rfl⟩
      continuous_snd.norm.continuousOn
    refine ⟨(t, m), ⟨t.2, hm.2.1, (h.critical_lt t t.2 m hm.2.1 fun w hw =>
      inner_eq_zero_of_isMinOn (h.isSmoothFamilyAt t t.2 m hm.2.1) t.2 hm.2.1 (fun x hx => ?_)
        hw).le⟩, rfl⟩
    rcases le_total (‖x‖ ^ 2 / 4) (‖y‖ ^ 2 / 4) with h2 | h2
    · exact hmin (a := (t.val, x)) ⟨⟨t.2, hx, h2⟩, rfl⟩
    · exact le_of_sq_le_sq (by linarith [hm.2.2]) (norm_nonneg x)
  have h2 : IsClopen {t : Icc (0 : ℝ) 1 | (F t).Nonempty} := by
    refine ⟨h1 ▸ ((h.isCompact_sublevel c).image continuous_fst).isClosed.preimage
      continuous_subtype_val, isOpen_iff_mem_nhds.2 fun t ⟨y, hy⟩ => ?_⟩
    exact ((continuous_subtype_val.tendsto t).eventually
      (eventually_nonempty (h.isSmoothFamilyAt t t.2 y hy) t.2 hy)).mono fun r hr => hr r.2
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact (eq_empty_iff_forall_notMem.1 h3 ⟨s, hs⟩ hF).elim
  · exact eq_univ_iff_forall.1 h3 ⟨r, hr⟩

end Nonempty

section Rescaled

/-- A solution of `u' = a u` on an interval is exponential. -/
theorem eq_exp_smul {u : ℝ → ℂ} {a p q : ℝ}
    (h : ∀ t ∈ Icc p q, HasDerivWithinAt u (a • u t) (Icc p q) t) {t : ℝ} (ht : t ∈ Icc p q) :
    u t = Real.exp (a * (t - p)) • u p := by
  set g : ℝ → ℂ := fun r => Real.exp (-a * r + a * p) • u r with hg
  have hd : ∀ r ∈ Icc p q, HasDerivWithinAt g 0 (Icc p q) r := fun r hr => by
    have h1 := (((hasDerivAt_id r).const_mul (-a)).add_const (a * p)).exp.hasDerivWithinAt
      (s := Icc p q)
    refine (h1.smul (h r hr)).congr_deriv ?_
    simp only [id_eq, mul_one, smul_smul, ← add_smul]
    ring_nf
    exact zero_smul ℝ _
  have hc : ∀ r ∈ Ico p q, derivWithin g (Icc p q) r = 0 := fun r hr =>
    (hd r (Ico_subset_Icc_self hr)).derivWithin
      (uniqueDiffOn_Icc (hr.1.trans_lt hr.2) r (Ico_subset_Icc_self hr))
  have h2 := constant_of_derivWithin_zero (fun r hr => (hd r hr).differentiableWithinAt) hc t ht
  simp only [hg, show -a * p + a * p = 0 by ring, Real.exp_zero, one_smul] at h2
  rw [← h2, smul_smul, ← Real.exp_add, show a * (t - p) + (-a * t + a * p) = 0 by ring,
    Real.exp_zero, one_smul]

/-- Every rescaled transport of the constant family is the identity at the end, on the whole
sublevel set: it contracts by `exp (-σ / 2)` up to the time one and then expands back. -/
theorem transport_end (c σ : ℝ) (U : ℂ → ℝ → ℂ)
    (h : IsRescaledTransport (fun _ => univ) c σ U) (y : ℂ) (hy : ‖y‖ ^ 2 / 4 ≤ c) :
    U y 1 = Real.exp (-(σ / 2)) • y ∧ U y (1 + σ) = y := by
  have h0 := h.start y trivial hy
  have hσ := h.rescaling_pos
  have e1 : U y 1 = Real.exp (-(σ / 2)) • y := by
    have := eq_exp_smul (u := U y) (a := -(σ / 2)) (fun t ht => by
      obtain ⟨-, V, hV, ho⟩ := h.isTransportLine y trivial hy t ht
      rw [orth_univ_iff, Complex.coe_smul, add_eq_zero_iff_eq_neg, ← neg_smul] at ho
      exact ho ▸ hV) (right_mem_Icc.2 zero_le_one)
    simpa [h0] using this
  refine ⟨e1, ?_⟩
  have := eq_exp_smul (u := U y) (a := 1 / 2) (fun t ht => by
    obtain ⟨-, V, -, hV, ho⟩ := h.isLiouvilleLine y trivial hy t ht
    rw [orth_univ_iff, Complex.coe_smul, sub_eq_zero] at ho
    exact ho ▸ hV) (right_mem_Icc.2 (by linarith : (1 : ℝ) ≤ 1 + σ))
  rw [this, e1, smul_smul, ← Real.exp_add,
    show 1 / 2 * (1 + σ - 1) + -(σ / 2) = 0 by ring, Real.exp_zero, one_smul]

/-- The paths of a rescaled transport stay in the sublevel set up to the time one. -/
theorem le_level {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → Set E}
    {c σ : ℝ} {U : E → ℝ → E} (h : IsRescaledTransport F c σ U) {y : E} (hy : y ∈ F 0)
    (hy0 : ‖y‖ ^ 2 / 4 ≤ c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖U y s‖ ^ 2 / 4 ≤ c := by
  have h0 := h.start y hy hy0
  choose hmem V hV ho using h.isTransportLine y hy hy0
  let W : ℝ → E := fun r => if hr : r ∈ Icc (0 : ℝ) 1 then V r hr else 0
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ‖U y t‖ ^ 2 / 4)
      (RCLike.re ⟪U y r, W r⟫_ℂ / 2) (Icc 0 1) r := fun r hr => by
    have h1 := (RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivWithinAt r
      ((hV r hr).inner ℂ (hV r hr))
    have h2 := h1.div_const 4
    simp only [Function.comp_def, RCLike.reCLM_apply, inner_self_eq_norm_sq, map_add] at h2
    refine h2.congr_deriv ?_
    rw [show W r = V r hr from dif_pos hr, inner_re_symm (V r hr) (U y r)]
    ring
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => ‖U y t‖ ^ 2 / 4)
    (f' := fun r => RCLike.re ⟪U y r, W r⟫_ℂ / 2) (B := fun _ => c) (B' := fun _ => 0)
    (fun r hr => (hd r hr).continuousWithinAt) (fun r hr => ?_) (by simpa [h0] using hy0)
    continuousOn_const (fun r _ => hasDerivWithinAt_const _ _ _) (fun r hr hc => ?_) hs
  · exact (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  · have hr' := Ico_subset_Icc_self hr
    have hW : W r = V r hr' := dif_pos hr'
    have hneg := h.isInwardAtLevel (U y) hmem r hr' hc (W r) (hW ▸ hV r hr') (hW ▸ ho r hr')
    linarith

/-- For `σ = 1 / 4` the field on the planes leaves the level one, so this rescaling is refused. -/
theorem not_isRescaledTransport_small_sigma :
    ¬ IsRescaledTransport plane 1 (1 / 4) (planePath (1 / 4)) := by
  intro h
  let g : ℝ → EuclideanSpace ℂ (Fin 2) := fun r =>
    (r : ℂ) • e₀ + ((Real.sqrt 3 * (1 - 1 / 8 * (r - 1)) : ℝ) : ℂ) • e₁
  have hg : HasDerivWithinAt g (e₀ + ((-(Real.sqrt 3 / 8) : ℝ) : ℂ) • e₁) (Icc 0 1) 1 := by
    have h1 : HasDerivAt (fun r : ℝ => Real.sqrt 3 * (1 - 1 / 8 * (r - 1)))
        (-(Real.sqrt 3 / 8)) 1 := by
      refine (((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (1 / 8)).const_sub 1).const_mul
        (Real.sqrt 3)).congr_deriv ?_
      ring
    exact ((((hasDerivAt_id (1 : ℝ)).ofReal_comp.smul_const e₀).add
      (h1.ofReal_comp.smul_const e₁)).congr_deriv (by simp)).hasDerivWithinAt
  have hmem : ∀ r, g r ∈ plane r := fun r => by simp [g, plane, e₀, e₁]
  have hn : ‖g 1‖ ^ 2 / 4 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [g, e₀, e₁]
    norm_num
  have := h.isInwardAtLevel g (fun r _ => hmem r) 1 (right_mem_Icc.2 zero_le_one) hn _ hg
    fun w hw => by
      rw [inner_eq_of_tangent (hmem 1) hw]
      simp [g, e₀, e₁, map_ofNat]
      left
      ring
  simp [g, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two] at this
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- For `σ = 2 / 3` the field on the last plane is tangent to the level one, so this rescaling is
refused. -/
theorem not_isRescaledTransport_tangent :
    ¬ ∃ U, IsRescaledTransport plane 1 (2 / 3) U := by
  rintro ⟨U, h⟩
  let g : ℝ → EuclideanSpace ℂ (Fin 2) := fun r =>
    (r : ℂ) • e₀ + ((Real.sqrt 3 * (1 - 1 / 3 * (r - 1)) : ℝ) : ℂ) • e₁
  have hg : HasDerivWithinAt g (e₀ + ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) • e₁) (Icc 0 1) 1 := by
    have h1 : HasDerivAt (fun r : ℝ => Real.sqrt 3 * (1 - 1 / 3 * (r - 1)))
        (-(Real.sqrt 3 / 3)) 1 := by
      refine (((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (1 / 3)).const_sub 1).const_mul
        (Real.sqrt 3)).congr_deriv ?_
      ring
    exact ((((hasDerivAt_id (1 : ℝ)).ofReal_comp.smul_const e₀).add
      (h1.ofReal_comp.smul_const e₁)).congr_deriv (by simp)).hasDerivWithinAt
  have hmem : ∀ r, g r ∈ plane r := fun r => by simp [g, plane, e₀, e₁]
  have hn : ‖g 1‖ ^ 2 / 4 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [g, e₀, e₁]
    norm_num
  have := h.isInwardAtLevel g (fun r _ => hmem r) 1 (right_mem_Icc.2 zero_le_one) hn _ hg
    fun w hw => by
      rw [inner_eq_of_tangent (hmem 1) hw]
      simp [g, e₀, e₁, map_ofNat]
      left
      ring
  simp [g, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two] at this
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The rescaling is positive, even where the horizontal lines already stay below the level. -/
theorem not_isRescaledTransport_unscaled :
    ¬ ∃ U, IsRescaledTransport (fun _ => ({0} : Set ℂ)) 1 0 U := fun ⟨_, h⟩ =>
  lt_irrefl _ h.rescaling_pos

/-- Two points that separate at the time zero are no smooth family. -/
theorem not_isSmoothFamilyAt_crossing {I : Set ℝ} (hI : Ico 0 1 ⊆ I) :
    ¬ IsSmoothFamilyAt (fun s => ({0, (s : ℂ)} : Set ℂ)) I 0 0 := by
  have h1 (a : ℝ) : Tendsto (fun r : ℝ => (r, ((a * r : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ => (r, ((a * r : ℝ) : ℂ))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine not_isSmoothFamilyAt_of_branches (hI (left_mem_Ico.2 one_pos)) ?_ (h1 0) (h1 1) ?_
  · exact fun h => by simpa using mem_interior_iff_mem_nhds.2 h
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    exact ⟨hI ⟨hr.1.le, hr.2⟩, by simp, by simp,
      Complex.ofReal_injective.ne (by simpa using hr.1.ne)⟩

/-- The level is positive, even for a family without points. -/
theorem not_isRescaledTransport_empty :
    ¬ ∃ σ U, IsRescaledTransport (fun _ => (∅ : Set ℂ)) 0 σ U := fun ⟨_, _, h⟩ =>
  lt_irrefl _ h.level_pos

/-- A level below a critical value is refused, though no point has to be transported. -/
theorem not_isRescaledTransport_low_level :
    ¬ ∃ σ U, IsRescaledTransport (fun _ => ({3} : Set ℂ)) 1 σ U := by
  rintro ⟨σ, U, h⟩
  have h1 := h.critical_lt 0 (left_mem_Icc.2 zero_le_one) 3 rfl fun w hw => by
    rw [tangent_singleton, Submodule.mem_bot] at hw
    simp [hw]
  norm_num at h1

/-- The level is above the critical values: here the first point lies on it, and the transport
field leads below it. -/
theorem not_isRescaledTransport_critical_level :
    ¬ ∃ σ U, IsRescaledTransport (fun s => {((2 - s : ℝ) : ℂ)}) 1 σ U := by
  rintro ⟨σ, U, h⟩
  have h1 := h.critical_lt 0 (left_mem_Icc.2 zero_le_one) _ rfl fun w hw => by
    rw [tangent_singleton, Submodule.mem_bot] at hw
    simp [hw]
  norm_num at h1

/-- The punctured line is refused: the potential is not proper on it. -/
theorem not_isRescaledTransport_punctured :
    ¬ ∃ c σ U, IsRescaledTransport (fun _ => {z : ℂ | z ≠ 0}) c σ U := by
  rintro ⟨c, σ, U, h⟩
  have h1 := (h.isCompact_sublevel 1).isClosed
  have h2 : Tendsto (fun t : ℝ => ((0 : ℝ), (t : ℂ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), (t : ℂ))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h3 := h1.mem_of_tendsto h2 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine ⟨by simp, Complex.ofReal_ne_zero.2 ht.1.ne', ?_⟩
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [ht.1, ht.2])
  exact h3.2.1 rfl

/-- Two points that separate at the time zero are refused. -/
theorem not_isRescaledTransport_crossing :
    ¬ ∃ c σ U, IsRescaledTransport (fun s => ({0, (s : ℂ)} : Set ℂ)) c σ U := fun ⟨_, _, _, h⟩ =>
  not_isSmoothFamilyAt_crossing Ico_subset_Icc_self
    (h.isSmoothFamilyAt 0 (left_mem_Icc.2 zero_le_one) 0 (Or.inl rfl))

end Rescaled

section Roots

/-- The two roots of `z² = 1 - s`. -/
def roots (s : ℝ) : Set ℂ :=
  {z | z ^ 2 = ((1 - s : ℝ) : ℂ)}

theorem mem_roots {s : ℝ} (hs : s ≤ 1) {z : ℂ} :
    z ∈ roots s ↔ z = (Real.sqrt (1 - s) : ℝ) ∨ z = -((Real.sqrt (1 - s) : ℝ) : ℂ) := by
  have h : ((1 - s : ℝ) : ℂ) = ((Real.sqrt (1 - s) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  simp only [roots, mem_ofPred_eq, h]
  exact sq_eq_sq_iff_eq_or_eq_neg

theorem tangent_of_finite {S : Set ℂ} (hS : S.Finite) (z : ℂ) : tangent S z = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 fun v hv => ?_)
  have hacc : ¬ AccPt z (Filter.principal S) := fun hP => by
    obtain ⟨w, ⟨hw, hw'⟩, hne⟩ := accPt_iff_nhds.1 hP ((S \ {z})ᶜ)
      ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
    exact hw ⟨hw', hne⟩
  simpa using tangentConeAt_subset_zero hacc hv

theorem tangent_roots {s : ℝ} (hs : s ≤ 1) (z : ℂ) : tangent (roots s) z = ⊥ :=
  tangent_of_finite ((toFinite {((Real.sqrt (1 - s) : ℝ) : ℂ), -((Real.sqrt (1 - s) : ℝ) : ℂ)}
    ).subset fun _ hw => (mem_roots hs).1 hw) z

theorem isTransportLine_root {I : Set ℝ} (hI : ∀ s ∈ I, s < 1) (ε : ℂ) (hε : ε ^ 2 = 1) :
    IsTransportLine roots 0 (fun s => ε * (Real.sqrt (1 - s) : ℝ)) I := by
  intro s hs
  refine ⟨?_, ?_⟩
  · show (ε * (Real.sqrt (1 - s) : ℝ)) ^ 2 = ((1 - s : ℝ) : ℂ)
    rw [mul_pow, hε, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [hI s hs]), one_mul]
  · refine ⟨_, (((((hasDerivAt_id s).const_sub 1).sqrt (by simp; linarith [hI s hs])).ofReal_comp
      ).const_mul ε).hasDerivWithinAt, fun w hw => ?_⟩
    rw [tangent_roots (hI s hs).le, Submodule.mem_bot] at hw
    simp [hw]

theorem contDiff_rootEquation : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 ^ 2 - ((1 - p.1 : ℝ) : ℂ) :=
  ContDiff.sub (by fun_prop) (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst))

theorem differentiable_rootEquation (s : ℝ) :
    Differentiable ℂ fun x : ℂ => x ^ 2 - ((1 - s : ℝ) : ℂ) := by
  fun_prop

theorem fderiv_rootEquation (s : ℝ) (z : ℂ) :
    fderiv ℂ (fun x => x ^ 2 - ((1 - s : ℝ) : ℂ)) z = 0 ↔ z = 0 := by
  have h1 := (((hasDerivAt_id z).fun_pow 2).sub_const ((1 - s : ℝ) : ℂ)).hasFDerivAt.fderiv
  refine ⟨fun h => by simpa using DFunLike.congr_fun (h1.symm.trans h) 1, ?_⟩
  rintro rfl
  exact h1.trans (ContinuousLinearMap.ext_ring (by simp))

theorem ne_zero_of_mem_roots {s : ℝ} (hs : s ≠ 1) {z : ℂ} (hz : z ∈ roots s) : z ≠ 0 := by
  rintro rfl
  have h1 : (0 : ℂ) ^ 2 = ((1 - s : ℝ) : ℂ) := hz
  rw [zero_pow two_ne_zero] at h1
  have h2 : 1 - s = 0 := by exact_mod_cast h1.symm
  exact hs (by linarith)

theorem isSmoothFamilyAt_roots {I : Set ℝ} {s : ℝ} (hs : s ≠ 1) {z : ℂ} (hz : z ∈ roots s) :
    IsSmoothFamilyAt roots I s z :=
  isSmoothFamilyAt_of_equation contDiff_rootEquation differentiable_rootEquation
    ((fderiv_rootEquation s z).not.2 (ne_zero_of_mem_roots hs hz)) fun _ _ _ => sub_eq_zero.symm

/-- The double root is critical. -/
theorem isCriticalAt_roots {I : Set ℝ} : IsCriticalAt roots I 1 0 :=
  isCriticalAt_of_equation contDiff_rootEquation differentiable_rootEquation (by simp [roots])
    ((fderiv_rootEquation 1 0).2 rfl)
    (fun r _ h x hx => (fderiv_rootEquation r x).not.2 (ne_zero_of_mem_roots h.ne hx))
    fun _ _ _ => sub_eq_zero.symm

/-- The roots vanish at the time one: both form the vanishing cycle of the double root. -/
theorem isRelativeVanishingCycle_roots {s₀ : ℝ} (h₀ : s₀ < 1) :
    IsRelativeVanishingCycle roots {0} s₀
      {((Real.sqrt (1 - s₀) : ℝ) : ℂ), -((Real.sqrt (1 - s₀) : ℝ) : ℂ)} := by
  have hlim : ∀ ε : ℂ, Tendsto (fun s => ε * (Real.sqrt (1 - s) : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    intro ε
    have hc : Continuous fun s : ℝ => ε * ((Real.sqrt (1 - s) : ℝ) : ℂ) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ⟨h₀, fun s hs y hy => isSmoothFamilyAt_roots hs.2.ne hy, isCompact_singleton, ?_,
    Set.ext fun z => ⟨fun hz => ?_, fun ⟨u, hu, hline, _⟩ => ?_⟩⟩
  · rintro _ rfl
    exact isCriticalAt_roots
  · obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ z = ε * (Real.sqrt (1 - s₀) : ℝ) := by
      rcases hz with rfl | rfl
      · exact ⟨1, by ring, (one_mul _).symm⟩
      · exact ⟨-1, by ring, (neg_one_mul _).symm⟩
    exact ⟨_, rfl, isTransportLine_root (fun r hr => hr.2) ε hε, 0, rfl, hlim ε⟩
  · exact hu ▸ (mem_roots h₀.le).1 (hline s₀ ⟨le_rfl, h₀⟩).1

theorem not_isRelativeVanishingCycle_one_root {s₀ : ℝ} (h₀ : s₀ < 1) :
    ¬ IsRelativeVanishingCycle roots {0} s₀ {((Real.sqrt (1 - s₀) : ℝ) : ℂ)} := by
  intro h
  have heq := (isRelativeVanishingCycle_roots h₀).eq_vanishingSet.trans h.eq_vanishingSet.symm
  have hmem : -((Real.sqrt (1 - s₀) : ℝ) : ℂ) ∈ ({((Real.sqrt (1 - s₀) : ℝ) : ℂ)} : Set ℂ) :=
    heq ▸ Or.inr rfl
  have hpos : 0 < Real.sqrt (1 - s₀) := Real.sqrt_pos.2 (by linarith)
  have := congrArg Complex.re (mem_singleton_iff.1 hmem)
  simp at this
  linarith

/-- Without critical points nothing vanishes. -/
theorem isRelativeVanishingCycle_empty : IsRelativeVanishingCycle roots ∅ 0 ∅ :=
  ⟨one_pos, fun _ hs _ hy => isSmoothFamilyAt_roots hs.2.ne hy, isCompact_empty,
    fun _ => False.elim, Set.ext fun _ => ⟨False.elim, fun ⟨_, _, _, _, hk, _⟩ => hk⟩⟩

/-- The fibres before the start do not matter: the family may begin there. -/
theorem isRelativeVanishingCycle_start :
    IsRelativeVanishingCycle (fun s => if 0 ≤ s then (univ : Set ℂ) else ∅) ∅ 0 ∅ :=
  ⟨one_pos, fun _ _ _ _ => ⟨0, fun _ => 0, .of_forall fun _ => ⟨contDiffAt_const,
      differentiableAt_const _, fun h => iff_of_true (by simp [h.1]) rfl⟩,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
    isCompact_empty, fun _ => False.elim,
    Set.ext fun _ => ⟨False.elim, fun ⟨_, _, _, _, hk, _⟩ => hk⟩⟩

/-- The critical points lie on the last fibre. -/
theorem not_isRelativeVanishingCycle_off_fibre :
    ¬ ∃ L, IsRelativeVanishingCycle roots {0, 5} 0 L := fun ⟨_, h⟩ => by
  simpa [roots] using (h.isCriticalAt 5 (by simp)).1

/-- The last fibre is a complex variety too: the roots cannot vanish on the real line. -/
theorem not_isRelativeVanishingCycle_lastFibre : ¬ ∃ L, IsRelativeVanishingCycle
    (fun s => if s = 1 then {z : ℂ | z.im = 0} else roots s) {0} 0 L := by
  rintro ⟨L, h⟩
  obtain ⟨-, k, g, hg, -⟩ := h.isCriticalAt 0 rfl
  have h1 := ((Continuous.prodMk_right (1 : ℝ)).tendsto (0 : ℂ)).eventually hg
  have h2 : ∀ᶠ x : ℂ in 𝓝 0, g (1, x) = 0 := by
    have h3 (i : Fin k) : AnalyticAt ℂ (fun x => g (1, x) i) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.2
        (h1.mono fun x hx => differentiableAt_pi.1 hx.2.1 i)
    have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine (eventually_all.2 fun i => (h3 i).frequently_zero_iff_eventually_zero.1
      (hc.frequently ?_)).mono fun x hx => funext hx
    exact (((hc.mono_right nhdsWithin_le_nhds).eventually h1).mono fun t ht =>
      congrFun ((ht.2.2 (by simp)).1 (by simp)) i).frequently
  have hI : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨h4, h5⟩, ht0⟩ := ((hI.eventually (h1.and h2)).and self_mem_nhdsWithin).exists
  exact ht0 (by simpa using (h4.2.2 (by simp)).2 h5)

/-- A regular point of the last fibre has no vanishing cycle. -/
theorem not_isRelativeVanishingCycle_regular :
    ¬ ∃ L, IsRelativeVanishingCycle (fun _ => (univ : Set ℂ)) {0} 0 L := by
  rintro ⟨L, h⟩
  obtain ⟨-, k, g, hg, hns, hr⟩ := h.isCriticalAt 0 rfl
  have hl : Tendsto (fun r : ℝ => (r, (0 : ℂ))) (𝓝[<] 1) (𝓝 (1, 0)) :=
    ((Continuous.prodMk_left (0 : ℂ)).tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((hl.eventually (hg.eventually_nhds.and hr)).and
    (Ico_mem_nhdsLT one_pos)).exists
  have h4 : (fun x => g (r, x)) =ᶠ[𝓝 0] 0 :=
    (((Continuous.prodMk_right r).tendsto (0 : ℂ)).eventually h1).mono fun x hx =>
      (hx.2.2 ⟨h3.1, h3.2.le⟩).1 (mem_univ _)
  have h5 := h2 ⟨h3.1, h3.2.le⟩ h3.2 (mem_univ _)
  refine hns fun c => ⟨0, ?_⟩
  obtain ⟨v, hv⟩ := h5 c
  rw [h4.fderiv_eq] at hv
  simpa using hv

/-- The derivative of a holomorphic function at its only zero in a disc, if not zero, is bounded
below by the values on the boundary. -/
theorem le_norm_deriv {f : ℂ → ℂ} {y z : ℂ} {ε m : ℝ} (hm : 0 < m) (hz : z ∈ Metric.ball y ε)
    (hf : DifferentiableOn ℂ f (Metric.closedBall y ε)) (hfz : f z = 0) (hd : deriv f z ≠ 0)
    (h0 : ∀ x ∈ Metric.closedBall y ε, f x = 0 → x = z)
    (hS : ∀ x ∈ Metric.sphere y ε, m ≤ ‖f x‖) : m / (2 * ε) ≤ ‖deriv f z‖ := by
  have hε : 0 < ε := dist_nonneg.trans_lt (Metric.mem_ball.1 hz)
  have h1 : ∀ x, x ≠ z → dslope f z x = f x / (x - z) := fun x hx => by
    rw [dslope_of_ne _ hx, slope_def_field, hfz, sub_zero]
  have h2 : DifferentiableOn ℂ (fun x => (dslope f z x)⁻¹) (Metric.closedBall y ε) := by
    refine ((Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds_of_mem hz)).2 hf).fun_inv
      fun x hx => ?_
    rcases eq_or_ne x z with rfl | hxz
    · rwa [dslope_same]
    · exact h1 x hxz ▸ div_ne_zero (fun h => hxz (h0 x hx h)) (sub_ne_zero.2 hxz)
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 2 * ε / m) Metric.isBounded_ball
    (h2.mono Metric.closure_ball_subset_closedBall).diffContOnCl (fun x hx => ?_)
    (subset_closure hz)
  · rw [dslope_same, norm_inv] at h3
    simpa using inv_anti₀ (inv_pos.2 (norm_pos_iff.2 hd)) h3
  · have hx' := Metric.frontier_ball_subset_sphere hx
    have hxz : x ≠ z := fun h => (h ▸ Metric.mem_ball.1 hz).ne (Metric.mem_sphere.1 hx')
    rw [h1 x hxz, inv_div, norm_div]
    refine div_le_div₀ (by positivity) ?_ hm (hS x hx')
    calc ‖x - z‖ = dist x z := (dist_eq_norm x z).symm
      _ ≤ dist x y + dist z y := dist_triangle_right x z y
      _ ≤ 2 * ε := by linarith [Metric.mem_sphere.1 hx', (Metric.mem_ball.1 hz).le]

/-- One moving point has no vanishing cycle: at a critical point the points before must have come
together. -/
theorem not_isRelativeVanishingCycle_movingPoint {z : ℝ → ℂ} (hz : ContinuousAt z 1) :
    ¬ ∃ L, IsRelativeVanishingCycle (fun s => {z s}) {z 1} 0 L := by
  rintro ⟨L, h⟩
  obtain ⟨-, k, g, hg, hns, hr⟩ := h.isCriticalAt (z 1) rfl
  have hl : Tendsto (fun r : ℝ => (r, z r)) (𝓝[<] 1) (𝓝 (1, z 1)) :=
    (continuousAt_id.prodMk hz).tendsto.mono_left nhdsWithin_le_nhds
  have hsurj : ∀ᶠ r in 𝓝[<] (1 : ℝ), Function.Surjective (fderiv ℂ (fun x => g (r, x)) (z r)) := by
    filter_upwards [hl.eventually hr, Ico_mem_nhdsLT one_pos] with r h1 h2
    exact h1 ⟨h2.1, h2.2.le⟩ h2.2 rfl
  -- there is exactly one equation
  obtain rfl : k = 1 := by
    obtain ⟨r, h1⟩ := hsurj.exists
    have h2 := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℂ (fun x => g (r, x)) (z r)).toLinearMap) h1
    rcases k with _ | k
    · exact (hns fun c => ⟨0, Subsingleton.elim _ _⟩).elim
    · simpa using h2
  obtain ⟨f, rfl⟩ : ∃ f : ℝ × ℂ → ℂ, g = fun p _ => f p :=
    ⟨fun p => g p 0, funext₂ fun p i => by rw [Subsingleton.elim i 0]⟩
  have hf : ∀ᶠ p in 𝓝 (1, z 1), ContDiffAt ℝ ∞ f p ∧ DifferentiableAt ℂ (fun x => f (p.1, x)) p.2 ∧
      (p.1 ∈ Icc (0 : ℝ) 1 → (p.2 = z p.1 ↔ f p = 0)) :=
    hg.mono fun p hp => ⟨contDiffAt_pi.1 hp.1 0, differentiableAt_pi.1 hp.2.1 0,
      fun h1 => (hp.2.2 h1).trans ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩⟩
  have h0 : fderiv ℂ (fun x => f (1, x)) (z 1) = 0 := by
    by_contra h1
    exact hns ((surjective_fderiv_one_iff hf.self_of_nhds.2.1).2 h1)
  -- the derivative at the zero before the time one is bounded below
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hf
  replace hball (r : ℝ) (x : ℂ) (hr : r ∈ Metric.closedBall 1 ε)
      (hx : x ∈ Metric.closedBall (z 1) ε) :=
    @hball (r, x) (by rw [← closedBall_prod_same]; exact ⟨hr, hx⟩)
  have hS (x : ℂ) (hx : x ∈ Metric.sphere (z 1) ε) :=
    hball 1 x (Metric.mem_closedBall_self hε.le) (Metric.sphere_subset_closedBall hx)
  obtain ⟨m, hm, hm'⟩ := (isCompact_sphere (z 1) ε).exists_forall_le'
    (f := fun x => ‖f (1, x)‖) (a := 0)
    (fun x hx => (hS x hx).2.1.continuousAt.norm.continuousWithinAt) fun x hx =>
      norm_pos_iff.2 fun h1 => by
        have h2 := ((hS x hx).2.2 (by simp)).2 h1
        simp [show x = z 1 from h2, hε.ne] at hx
  have h3 : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ Metric.sphere (z 1) ε, m / 2 ≤ ‖f (r, x)‖ :=
    (isCompact_sphere (z 1) ε).eventually_forall_of_forall_eventually fun x hx =>
      ((hS x hx).1.continuousAt.norm.eventually
        (lt_mem_nhds ((half_lt_self hm).trans_le (hm' x hx)))).mono fun p hp => le_of_lt hp
  have h4 : ∀ᶠ r in 𝓝[<] (1 : ℝ), m / 2 / (2 * ε) ≤ ‖fderiv ℝ f (r, z r) (0, 1)‖ := by
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, hsurj, Ico_mem_nhdsLT one_pos,
      (hz.eventually (Metric.ball_mem_nhds _ hε)).filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 1 hε)] with r h5 h6 h7 h8 h9
    have h10 := hball r (z r) h9 (Metric.ball_subset_closedBall h8)
    have hI : r ∈ Icc (0 : ℝ) 1 := ⟨h7.1, h7.2.le⟩
    rw [fderiv_prod_zero (h10.1.differentiableAt (by simp)) h10.2.1, fderiv_apply_one_eq_deriv]
    refine le_norm_deriv (half_pos hm) h8 (fun x hx => (hball r x h9 hx).2.1.differentiableWithinAt)
      ((h10.2.2 hI).1 rfl) (fun h => (surjective_fderiv_one_iff h10.2.1).1 h6
        (ContinuousLinearMap.ext_ring h)) (fun x hx => ((hball r x h9 hx).2.2 hI).2) h5
  have h5 : Tendsto (fun r => fderiv ℝ f (r, z r)) (𝓝[<] 1) (𝓝 (fderiv ℝ f (1, z 1))) :=
    (hf.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hl
  have h6 := ge_of_tendsto (((continuous_eval_const ((0 : ℝ), (1 : ℂ))).tendsto _).comp h5).norm h4
  rw [fderiv_prod_zero (hf.self_of_nhds.1.differentiableAt (by simp)) hf.self_of_nhds.2.1, h0,
    zero_apply, norm_zero] at h6
  exact (by positivity : 0 < m / 2 / (2 * ε)).not_ge h6

/-- The singular time itself is not allowed. -/
theorem not_isRelativeVanishingCycle_singularTime :
    ¬ IsRelativeVanishingCycle roots ∅ 1 ∅ :=
  fun h => lt_irrefl _ h.lt_one

/-- Fibres that are singular before the last time are not allowed. -/
theorem not_isRelativeVanishingCycle_singularFibres :
    ¬ IsRelativeVanishingCycle (fun s => ({0, (s : ℂ)} : Set ℂ)) ∅ 0 ∅ := fun h =>
  not_isSmoothFamilyAt_crossing Subset.rfl
    (h.isSmoothFamilyAt 0 (left_mem_Ico.2 one_pos) 0 (Or.inl rfl))

/-- A fibre that turns back before the last time is not allowed: the family is smooth in the
time. -/
theorem not_isRelativeVanishingCycle_kink :
    ¬ IsRelativeVanishingCycle (fun s => ({((|s - 1 / 2| : ℝ) : ℂ)} : Set ℂ)) ∅ 0 ∅ := fun h =>
  not_isSmoothFamilyAt_kink (by norm_num [interior_Ico])
    (h.isSmoothFamilyAt (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp))

end Roots

section QuadricCone

/-- The space `ℂ × ℂ³` of the local model of the source, with the product metric. -/
abbrev C4 := EuclideanSpace ℂ (Fin 4)

/-- The fibres of `a² + b² + c²` over the path `1 - s` into the critical value, in `ℂ × ℂ³`. -/
def quadricFibre (s : ℝ) : Set C4 :=
  {p | ∑ i : Fin 3, p i.succ ^ 2 = ((1 - s : ℝ) : ℂ)}

/-- The product of a part of the critical set with the real two-sphere of squared radius `t`. -/
def sphereBundle (K : Set ℂ) (t : ℝ) : Set C4 :=
  {p | p 0 ∈ K ∧ (∀ i : Fin 3, (p i.succ).im = 0) ∧ ∑ i : Fin 3, (p i.succ).re ^ 2 = t}

/-- A coordinate of `ℂ⁴` as a real linear map. -/
def coordinate (i : Fin 4) : C4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj i : C4 →L[ℂ] ℂ).restrictScalars ℝ

theorem coordinate_apply (i : Fin 4) (p : C4) : coordinate i p = p i := rfl

theorem single_zero_mem_tangent {s : ℝ} {p : C4} (hp : p ∈ quadricFibre s) :
    EuclideanSpace.single (0 : Fin 4) (1 : ℂ) ∈ tangent (quadricFibre s) p := by
  have h : HasDerivAt (fun r : ℝ => p + r • EuclideanSpace.single (0 : Fin 4) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 4) (1 : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p
  simpa using velocity_mem_tangent h (Y := quadricFibre s) fun r => by
    simpa [quadricFibre, Fin.succ_ne_zero] using hp

theorem rotation_mem_tangent {s : ℝ} {p : C4} (hp : p ∈ quadricFibre s) {i j : Fin 3}
    (hij : i ≠ j) :
    EuclideanSpace.single j.succ (p i.succ) - EuclideanSpace.single i.succ (p j.succ) ∈
      tangent (quadricFibre s) p := by
  set A : C4 := EuclideanSpace.single i.succ (p i.succ) + EuclideanSpace.single j.succ (p j.succ)
  set B : C4 := EuclideanSpace.single j.succ (p i.succ) - EuclideanSpace.single i.succ (p j.succ)
  have h : HasDerivAt (fun r : ℝ => p + (Real.cos r - 1) • A + Real.sin r • B) B 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).sub_const 1).smul_const A
    have h2 := (Real.hasDerivAt_sin 0).smul_const B
    simpa using (h1.const_add p).fun_add h2
  have hm := velocity_mem_tangent h (Y := quadricFibre s) fun r => by
    have hcs : Complex.cos (r : ℂ) ^ 2 + Complex.sin (r : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    have hp' : ∑ k : Fin 3, p k.succ ^ 2 = ((1 - s : ℝ) : ℂ) := hp
    show ∑ k : Fin 3, _ = _
    rw [← hp']
    simp only [Fin.sum_univ_three, A, B, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.single_apply, Complex.real_smul, Fin.succ_inj]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | linear_combination (p 1 ^ 2 + p 2 ^ 2) * hcs
      | linear_combination (p 1 ^ 2 + p 3 ^ 2) * hcs
      | linear_combination (p 2 ^ 2 + p 3 ^ 2) * hcs
  simpa using hm

theorem sum_mul_eq_zero_of_mem_tangent {s : ℝ} {p w : C4} (hp : p ∈ quadricFibre s)
    (hw : w ∈ tangent (quadricFibre s) p) : ∑ i : Fin 3, p i.succ * w i.succ = 0 := by
  have h : HasFDerivAt (fun x : C4 => ∑ i : Fin 3, x i.succ ^ 2)
      (∑ i : Fin 3, (2 * p i.succ) • coordinate i.succ) p := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    simpa [mul_comm, coordinate_apply, two_mul, add_smul] using
      (coordinate i.succ).hasFDerivAt.pow (x := p) 2
  have hk := LinearMap.mem_ker.1 (tangent_le_ker h (fun x hx => hx.trans hp.symm) hw)
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply,
    smul_apply, coordinate_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hk
  simpa using hk

/-- The line through `p` shrinks the real part normal to the critical set by the square root. -/
def quadricLine (s : ℝ) (p : C4) (r : ℝ) : C4 :=
  EuclideanSpace.single 0 (p 0) +
    Real.sqrt ((1 - r) / (1 - s)) • (p - EuclideanSpace.single 0 (p 0))

theorem quadricLine_succ (s : ℝ) (p : C4) (r : ℝ) (i : Fin 3) :
    quadricLine s p r i.succ = (Real.sqrt ((1 - r) / (1 - s)) : ℂ) * p i.succ := by
  simp [quadricLine, Fin.succ_ne_zero]

theorem quadricLine_self {s : ℝ} (hs : s < 1) (p : C4) : quadricLine s p s = p := by
  simp [quadricLine, div_self (sub_pos.2 hs).ne']

theorem sum_sq_of_mem_sphereBundle {K : Set ℂ} {t : ℝ} {p : C4} (hp : p ∈ sphereBundle K t) :
    ∑ i : Fin 3, p i.succ ^ 2 = (t : ℂ) := by
  have h : ∀ i : Fin 3, p i.succ = ((p i.succ).re : ℂ) := fun i =>
    Complex.ext (by simp) (by simpa using hp.2.1 i)
  rw [Finset.sum_congr rfl fun i _ => by rw [h i], ← hp.2.2]
  push_cast
  rfl

theorem isTransportLine_quadricLine {K : Set ℂ} {s : ℝ} (hs : s < 1) {p : C4}
    (hp : p ∈ sphereBundle K (1 - s)) {I : Set ℝ} (hI : ∀ r ∈ I, r < 1) :
    IsTransportLine quadricFibre 0 (quadricLine s p) I := by
  intro r hr
  have hpos : 0 < (1 - r) / (1 - s) := div_pos (sub_pos.2 (hI r hr)) (sub_pos.2 hs)
  have hq : quadricLine s p r ∈ quadricFibre r := by
    show ∑ i : Fin 3, quadricLine s p r i.succ ^ 2 = _
    simp_rw [quadricLine_succ, mul_pow, ← Finset.mul_sum, sum_sq_of_mem_sphereBundle hp]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (sub_pos.2 hs).ne']
  refine ⟨hq, _, (((((hasDerivAt_id r).const_sub 1).div_const (1 - s)).sqrt hpos.ne').smul_const
    (p - EuclideanSpace.single 0 (p 0))).const_add _ |>.hasDerivWithinAt, fun w hw => ?_⟩
  have h := sum_mul_eq_zero_of_mem_tangent hq hw
  simp_rw [quadricLine_succ, mul_assoc, ← Finset.mul_sum] at h
  have h' := (mul_eq_zero.1 h).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne')
  have hr' : ∀ i : Fin 3, conj (p i.succ) = p i.succ := fun i =>
    Complex.conj_eq_iff_im.2 (hp.2.1 i)
  simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3), RCLike.inner_apply',
    PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, Fin.succ_ne_zero, if_false, if_true,
    zero_div, Complex.ofReal_zero, zero_smul, add_zero, sub_zero, sub_self,
    Complex.real_smul, map_mul, Complex.conj_ofReal, hr', map_zero, zero_mul,
    mul_assoc, ← Finset.mul_sum, h', mul_zero]

theorem eq_of_hasDerivWithinAt_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a : ℝ} {g : G} (ha : a < 1) (hf : ∀ r ∈ Ico a 1, HasDerivWithinAt f 0 (Ico a 1) r)
    (hg : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 g)) : f a = g := by
  refine (tendsto_nhds_unique (hg.congr' ?_) tendsto_const_nhds).symm
  filter_upwards [Ico_mem_nhdsLT ha] with t ht
  have hsub : Icc a t ⊆ Ico a 1 := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  refine constant_of_derivWithin_zero
    (fun r hr => ((hf r (hsub hr)).mono hsub).differentiableWithinAt) (fun r hr => ?_) t
    ⟨ht.1, le_rfl⟩
  exact ((hf r (hsub (Ico_subset_Icc_self hr))).mono hsub).derivWithin
    (uniqueDiffOn_Icc (hr.1.trans_lt hr.2) r (Ico_subset_Icc_self hr))

/-- The velocity of a horizontal line of the quadric. -/
theorem quadric_velocity {a r : ℝ} {u : ℝ → C4} (hu : IsTransportLine quadricFibre 0 u (Ico a 1))
    (hr : r ∈ Ico a 1) : ∃ V : C4, HasDerivWithinAt u V (Ico a 1) r ∧ V 0 = 0 ∧
      ∀ i : Fin 3, V i.succ * ∑ j : Fin 3, conj (u r j.succ) * u r j.succ =
        -(1 / 2) * conj (u r i.succ) := by
  obtain ⟨hm, V, hV, ho⟩ := hu r hr
  refine ⟨V, hV, ?_, fun i => ?_⟩
  · simpa [EuclideanSpace.inner_single_right] using ho _ (single_zero_mem_tangent hm)
  have h1 : HasDerivWithinAt (fun t => ∑ j : Fin 3, u t j.succ ^ 2)
      (∑ j : Fin 3, 2 * u r j.succ * V j.succ) (Ico a 1) r :=
    HasDerivWithinAt.fun_sum fun j _ => by
      simpa [coordinate_apply, mul_assoc] using
        ((coordinate j.succ).hasFDerivAt.comp_hasDerivWithinAt r hV).fun_pow 2
  have h2 : HasDerivWithinAt (fun t => ∑ j : Fin 3, u t j.succ ^ 2) (-1) (Ico a 1) r := by
    refine HasDerivWithinAt.congr ?_ (fun t ht => (hu t ht).1) hm
    exact (((hasDerivAt_id r).const_sub 1).ofReal_comp.congr_deriv (by simp)).hasDerivWithinAt
  have h3 := (uniqueDiffOn_Ico a 1 r hr).eq_deriv _ h1 h2
  simp only [mul_assoc, ← Finset.mul_sum] at h3
  have key : ∀ j : Fin 3, V j.succ * conj (u r i.succ) = V i.succ * conj (u r j.succ) := fun j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have h := ho _ (rotation_mem_tangent hm hij)
    simp [inner_sub_right, EuclideanSpace.inner_single_right, sub_eq_zero] at h
    simpa [mul_comm] using congrArg conj h
  calc V i.succ * ∑ j : Fin 3, conj (u r j.succ) * u r j.succ
      = conj (u r i.succ) * ∑ j : Fin 3, u r j.succ * V j.succ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination -(u r j.succ) * key j
    _ = _ := by linear_combination (conj (u r i.succ) / 2) * h3

/-- A horizontal line that converges to the critical point `k` lies over `k` on the real sphere. -/
theorem mem_sphereBundle_of_tendsto {a : ℝ} (ha : a < 1) {u : ℝ → C4} {K : Set ℂ} {k : ℂ}
    (hk : k ∈ K) (hu : IsTransportLine quadricFibre 0 u (Ico a 1))
    (hlim : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 (EuclideanSpace.single 0 k))) :
    u a ∈ sphereBundle K (1 - a) := by
  have hco : ∀ i : Fin 4, Tendsto (fun t => u t i) (𝓝[<] (1 : ℝ))
      (𝓝 (EuclideanSpace.single (0 : Fin 4) k i)) := fun i =>
    ((coordinate i).continuous.tendsto _).comp hlim
  have h0 : u a 0 = k := by
    refine eq_of_hasDerivWithinAt_zero ha (fun r hr => ?_) (by simpa using hco 0)
    obtain ⟨V, hV, hV0, -⟩ := quadric_velocity hu hr
    simpa [coordinate_apply, Function.comp_def, hV0] using
      (coordinate 0).hasFDerivAt.comp_hasDerivWithinAt r hV
  let N : ℝ → ℝ := fun t => ∑ i : Fin 3, ‖u t i.succ‖ ^ 2
  have hN : N a ^ 2 - (1 - a) ^ 2 = 0 := by
    refine eq_of_hasDerivWithinAt_zero (f := fun t => N t ^ 2 - (1 - t) ^ 2) ha (fun r hr => ?_) ?_
    · obtain ⟨V, hV, -, hVi⟩ := quadric_velocity hu hr
      have hd : HasDerivWithinAt N (∑ i : Fin 3, 2 * inner ℝ (u r i.succ) (V i.succ))
          (Ico a 1) r :=
        HasDerivWithinAt.fun_sum fun i _ =>
          ((coordinate i.succ).hasFDerivAt.comp_hasDerivWithinAt r hV).norm_sq
      have hn : (N r : ℂ) = ∑ j : Fin 3, conj (u r j.succ) * u r j.succ := by
        simp [N, Complex.conj_mul']
      have hsq : ∑ i : Fin 3, conj (u r i.succ) ^ 2 = ((1 - r : ℝ) : ℂ) := by
        have h : ∑ i : Fin 3, u r i.succ ^ 2 = ((1 - r : ℝ) : ℂ) := (hu r hr).1
        simpa using congrArg conj h
      have hkey : N r * (∑ i : Fin 3, 2 * inner ℝ (u r i.succ) (V i.succ)) = -(1 - r) := by
        have h : (N r : ℂ) * ∑ i : Fin 3, 2 * (V i.succ * conj (u r i.succ))
            = ((-(1 - r) : ℝ) : ℂ) := by
          rw [hn, Finset.mul_sum, Complex.ofReal_neg, ← hsq, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination 2 * conj (u r i.succ) * hVi i
        simpa [Complex.inner, Complex.re_sum] using congrArg Complex.re h
      refine ((hd.fun_pow 2).sub ((((hasDerivAt_id r).const_sub 1).hasDerivWithinAt).fun_pow 2)
        ).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]
      linear_combination 2 * hkey
    · have hone : Tendsto (fun t : ℝ => (1 - t) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have : Continuous fun t : ℝ => (1 - t) ^ 2 := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      have hz : Tendsto N (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [N, Fin.succ_ne_zero] using
          tendsto_finsetSum Finset.univ fun (i : Fin 3) _ => (hco i.succ).norm.pow 2
      simpa using (hz.pow 2).sub hone
  have hNa : N a = 1 - a := (pow_left_inj₀ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (sub_pos.2 ha).le two_ne_zero).1 (sub_eq_zero.1 hN)
  have hre : ∑ i : Fin 3, ((u a i.succ).re ^ 2 - (u a i.succ).im ^ 2) = 1 - a := by
    have h : ∑ i : Fin 3, u a i.succ ^ 2 = ((1 - a : ℝ) : ℂ) := (hu a ⟨le_rfl, ha⟩).1
    simpa [Complex.re_sum, sq] using congrArg Complex.re h
  have hN' : ∑ i : Fin 3, ((u a i.succ).re ^ 2 + (u a i.succ).im ^ 2) = 1 - a := by
    simpa [N, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] using hNa
  simp only [Finset.sum_sub_distrib] at hre
  simp only [Finset.sum_add_distrib] at hN'
  have him : ∀ i : Fin 3, (u a i.succ).im = 0 := fun i =>
    pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => sq_nonneg (u a (Fin.succ j)).im).1 (by linarith) i (Finset.mem_univ i)
  exact ⟨h0 ▸ hk, him, by simp_all⟩

theorem contDiff_quadricEquation :
    ContDiff ℝ ∞ fun q : ℝ × C4 => ∑ i : Fin 3, q.2 i.succ ^ 2 - ((1 - q.1 : ℝ) : ℂ) :=
  ContDiff.sub (by fun_prop) (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst))

theorem hasFDerivAt_quadricEquation (s : ℝ) (p : C4) :
    HasFDerivAt (fun x : C4 => ∑ i : Fin 3, x i.succ ^ 2 - ((1 - s : ℝ) : ℂ))
      (∑ i : Fin 3, (2 * p i.succ) • (EuclideanSpace.proj i.succ : C4 →L[ℂ] ℂ)) p :=
  (HasFDerivAt.fun_sum fun i _ => by
    simpa [mul_comm] using
      (EuclideanSpace.proj (𝕜 := ℂ) (i.succ : Fin 4)).hasFDerivAt.pow 2).sub_const _

theorem fderiv_quadricEquation_ne_zero {s : ℝ} (hs : s ≠ 1) {p : C4} (hp : p ∈ quadricFibre s) :
    fderiv ℂ (fun x : C4 => ∑ i : Fin 3, x i.succ ^ 2 - ((1 - s : ℝ) : ℂ)) p ≠ 0 := fun h => by
  -- the derivative in the direction of the point
  have h2 := DFunLike.congr_fun ((hasFDerivAt_quadricEquation s p).fderiv.symm.trans h) p
  have h3 : 2 * ∑ i : Fin 3, p i.succ ^ 2 = 0 := by
    simpa [Finset.mul_sum, sq, mul_assoc] using h2
  rw [show ∑ i : Fin 3, p i.succ ^ 2 = ((1 - s : ℝ) : ℂ) from hp] at h3
  have h4 : 1 - s = 0 := by exact_mod_cast (mul_eq_zero.1 h3).resolve_left two_ne_zero
  exact hs (by linarith)

theorem isSmoothFamilyAt_quadricFibre {I : Set ℝ} {s : ℝ} (hs : s ≠ 1) {p : C4}
    (hp : p ∈ quadricFibre s) : IsSmoothFamilyAt quadricFibre I s p :=
  isSmoothFamilyAt_of_equation contDiff_quadricEquation
    (fun r p => (hasFDerivAt_quadricEquation r p).differentiableAt)
    (fderiv_quadricEquation_ne_zero hs hp) fun _ _ _ => sub_eq_zero.symm

theorem single_zero_mem_quadricFibre (k : ℂ) : EuclideanSpace.single 0 k ∈ quadricFibre 1 := by
  simp [quadricFibre, Fin.succ_ne_zero]

/-- The points of the line `ℂ × 0` are critical. -/
theorem isCriticalAt_quadricFibre {I : Set ℝ} (k : ℂ) :
    IsCriticalAt quadricFibre I 1 (EuclideanSpace.single 0 k) :=
  isCriticalAt_of_equation contDiff_quadricEquation
    (fun r p => (hasFDerivAt_quadricEquation r p).differentiableAt) (single_zero_mem_quadricFibre k)
    ((hasFDerivAt_quadricEquation 1 _).fderiv.trans
      (ContinuousLinearMap.ext fun v => by simp [Fin.succ_ne_zero]))
    (fun _ _ h _ hx => fderiv_quadricEquation_ne_zero h.ne hx) fun _ _ _ => sub_eq_zero.symm

/-- For `a² + b² + c²` on `ℂ × ℂ³` with the product metric, the vanishing cycle of a compact part
`K` of the critical set is the product of `K` with the real sphere of radius `√(1 - s₀)`, as in the
source. -/
theorem isRelativeVanishingCycle_quadric {K : Set ℂ} (hK : IsCompact K) {s₀ : ℝ} (h₀ : s₀ < 1) :
    IsRelativeVanishingCycle quadricFibre (EuclideanSpace.single 0 '' K) s₀
      (sphereBundle K (1 - s₀)) := by
  refine ⟨h₀, fun s hs p hp => isSmoothFamilyAt_quadricFibre hs.2.ne hp,
    hK.image (Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ => ℂ) (0 : Fin 4))).continuous,
    ?_, Set.ext fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rintro _ ⟨k, -, rfl⟩
    exact isCriticalAt_quadricFibre k
  · refine ⟨quadricLine s₀ p, quadricLine_self h₀ p,
      isTransportLine_quadricLine h₀ hp fun r hr => hr.2, _, mem_image_of_mem _ hp.1, ?_⟩
    have h : Continuous (quadricLine s₀ p) := by unfold quadricLine; fun_prop
    simpa [quadricLine] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · rintro ⟨u, rfl, hu, _, ⟨k, hk, rfl⟩, hlim⟩
    exact mem_sphereBundle_of_tendsto h₀ hk hu hlim

/-- A part of the critical set that is not compact has no vanishing cycle. -/
theorem not_isRelativeVanishingCycle_line :
    ¬ ∃ L, IsRelativeVanishingCycle quadricFibre (EuclideanSpace.single 0 '' univ) 0 L :=
  fun ⟨_, h⟩ => by
    have h1 := h.isCompact.image (f := fun p : C4 => p 0) (by fun_prop)
    rw [image_image] at h1
    exact noncompact_univ ℂ (by simpa using h1)

end QuadricCone

section Slices

open Function SymplecticKhovanov SeidelSmith.Transport FurtherProofs.SeidelSmith

variable {n : ℕ} (hn : 1 ≤ n)
include hn

/-- **Parallel transport** of the fibres of the slice exists for all times.  It consists of
diffeomorphisms of the fibres that divide the symplectic form by `exp (σ s)`; without rescaling they
are symplectic. -/
theorem exists_isTransportLine_fibre {β : ℝ → Fin (2 * n) → ℂ} (hβ : ContDiff ℝ ∞ β)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s)) (σ : ℝ) :
    ∃ φ : ℝ → Slice n → Slice n, ContDiff ℝ ∞ (uncurry φ) ∧
      (∀ y ∈ fibre n (β 0), φ 0 y = y ∧
        IsTransportLine (fun s => fibre n (β s)) σ (fun s => φ s y) (Icc 0 1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, BijOn (φ s) (fibre n (β 0)) (fibre n (β s)) ∧
        ∀ y ∈ fibre n (β 0), ∀ v ∈ tangent (fibre n (β 0)) y, ∀ w ∈ tangent (fibre n (β 0)) y,
          Real.exp (σ * s) * symplecticForm (fderiv ℝ (φ s) y v) (fderiv ℝ (φ s) y w) =
            symplecticForm v w := by
  have h := isTameFamily_fibreEquation hn
  simp only [← level_fibreEquation hn]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  refine ⟨φ 0 0, hφ.contDiff.comp (f := fun p : ℝ × Slice n => (0, 0, p.1, p.2)) (by fun_prop),
    fun y hy => ⟨hφ.self _ _ _, (h.isTransportLine_iff hi).2 (hφ.isLine (mem_univ 0) h0 hy)⟩,
    fun s hs => ⟨InvOn.bijOn (f' := φ 0 s 0) ⟨fun y _ => ?_, fun y _ => ?_⟩
      (hφ.mem 0 (mem_univ _) 0 h0 s hs) (hφ.mem 0 (mem_univ _) s hs 0 h0), fun y hy v hv w hw => ?_⟩⟩
  · rw [hφ.comp, hφ.self]
  · rw [hφ.comp, hφ.self]
  · rw [h.mem_tangent_iff (hi 0 h0) hy] at hv hw
    have h2 := hφ.symplectic 0 (mem_univ _) 0 h0 s hs y hy v w hv hw
    rwa [sub_zero] at h2

/-- **The Liouville flow** of a fibre of the slice exists for all times and expands the symplectic
form exponentially. -/
theorem exists_isLiouvilleLine_fibre {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) :
    ∃ l : ℝ → Slice n → Slice n, ContDiff ℝ ∞ (uncurry l) ∧
      (∀ y ∈ fibre n μ, l 0 y = y ∧ IsLiouvilleLine (fibre n μ) (fun s => l s y) univ) ∧
      ∀ s, BijOn (l s) (fibre n μ) (fibre n μ) ∧
        ∀ y ∈ fibre n μ, ∀ v ∈ tangent (fibre n μ) y, ∀ w ∈ tangent (fibre n μ) y,
          symplecticForm (fderiv ℝ (l s) y v) (fderiv ℝ (l s) y w) =
            Real.exp s * symplecticForm v w := by
  have h := isTameFamily_fibreEquation hn
  simp only [← level_fibreEquation hn]
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := μ))
    (singleton_subset_iff.2 hμ) (b := fun _ : ℝ × ℝ => μ) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  refine ⟨l 0 0, hl.contDiff.comp (f := fun p : ℝ × Slice n => (0, 0, p.1, p.2)) (by fun_prop),
    fun y hy => ⟨hl.self _ _ _, h.isLiouvilleLine hμ hl 0 0 hy univ⟩,
    fun s => ⟨InvOn.bijOn (f' := l 0 s 0) ⟨fun y _ => ?_, fun y _ => ?_⟩
      (hl.mem 0 (mem_univ _) 0 (mem_univ _) s (mem_univ _))
      (hl.mem 0 (mem_univ _) s (mem_univ _) 0 (mem_univ _)), fun y hy v hv w hw => ?_⟩⟩
  · rw [hl.comp, hl.self]
  · rw [hl.comp, hl.self]
  · rw [h.mem_tangent_iff hμ hy] at hv hw
    have h2 := hl.symplectic 0 (mem_univ _) 0 (mem_univ _) s (mem_univ _) y hy v w hv hw
    rw [symplecticForm, symplecticForm, ← h2, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp

/-- **Rescaled transport of the fibres of the slice** exists along every path of configurations, on
arbitrarily large balls and for all large rescalings. -/
theorem exists_isRescaledTransport_fibre {β : ℝ → Fin (2 * n) → ℂ} (hβ : ContDiff ℝ ∞ β)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s)) (R : ℝ) :
    ∃ c σ₀ : ℝ, R ^ 2 / 4 ≤ c ∧ ∀ σ ≥ σ₀, ∃ U, IsRescaledTransport (fun s => fibre n (β s)) c σ U := by
  have h := isTameFamily_fibreEquation hn
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨c, σ₀, hc, hR, hσ₀, hcrit, hin⟩ := h.exists_isInwardAtLevel hβ hi R
  refine ⟨c, σ₀, hR, fun σ hσ => ?_⟩
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hi 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have h2 := h.isRescaledTransport hφ hl (mem_univ 0) hβ hi rfl hc hcrit (hσ₀.trans_le hσ)
    (hin σ hσ)
  simp only [level_fibreEquation hn] at h2
  exact ⟨_, h2⟩

/-- **Rescaled transport is unique up to Hamiltonian isotopy.**  Let the paths of the homotopy `b`
of configurations have the same ends.  Rescaled transports along the first and the last path, with
any levels and rescalings, differ by a Hamiltonian flow where both are defined. -/
theorem exists_isHamiltonianFlow_fibre {b : ℝ × ℝ → Fin (2 * n) → ℂ} (hb : ContDiff ℝ ∞ b)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (b (r, s))) {μ ν : Fin (2 * n) → ℂ}
    (hμ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = μ) (hν : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = ν)
    {c c' σ σ' : ℝ} {U U' : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun s => fibre n (b (0, s))) c σ U)
    (hU' : IsRescaledTransport (fun s => fibre n (b (1, s))) c' σ' U') :
    ∃ H Ψ, IsHamiltonianFlow (fibre n ν) H Ψ ∧ ∀ y ∈ fibre n μ,
      ‖y‖ ^ 2 / 4 ≤ c → ‖y‖ ^ 2 / 4 ≤ c' → Ψ 1 (U y (1 + σ)) = U' y (1 + σ') := by
  simp only [← level_fibreEquation hn] at hU hU' ⊢
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT := isTameFamily_fibreEquation hn
  obtain ⟨H, χ, hχ, hUχ⟩ := hT.exists_isotopy_transport hb hi hμ hν hU hU'
  obtain ⟨K, hKY, hK, hUK⟩ :=
    hT.exists_isCompact_transport (hb.comp (contDiff_prodMk_right 0)) (hi 0 h0) hU
  simp only [Function.comp_apply, hμ 0 h0, hν 0 h0] at hKY hUK
  obtain ⟨H', Φ', hΦ', hΦK⟩ :=
    (hT.isRegularFibre (hν 0 h0 ▸ hi 0 h0 1 h1)).exists_compact_flow hχ hK hKY
  exact ⟨H', Φ', hΦ', fun y hy hyc hyc' =>
    (hΦK _ (hUK y hy hyc) 1 h1).trans (hUχ y hy hyc hyc')⟩

/-- **Rescaled transport is a symplectic embedding**: it is the restriction of a diffeomorphism of
the fibres that keeps the symplectic form. -/
theorem exists_symplectic_fibre {β : ℝ → Fin (2 * n) → ℂ} (hβ : ContDiff ℝ ∞ β)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s)) {c σ : ℝ} {U : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun s => fibre n (β s)) c σ U) :
    ∃ Φ Φ' : Slice n → Slice n, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧ (∀ y, Φ' (Φ y) = y) ∧
      (∀ y, Φ (Φ' y) = y) ∧ BijOn Φ (fibre n (β 0)) (fibre n (β 1)) ∧
      (∀ y ∈ fibre n (β 0), ‖y‖ ^ 2 / 4 ≤ c → U y (1 + σ) = Φ y) ∧
      ∀ y ∈ fibre n (β 0), ∀ v ∈ tangent (fibre n (β 0)) y, ∀ w ∈ tangent (fibre n (β 0)) y,
        symplecticForm (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) = symplecticForm v w := by
  have h := isTameFamily_fibreEquation hn
  simp only [← level_fibreEquation hn] at hU ⊢
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hi 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have hc : ∀ {ψ : ℝ → ℝ → ℝ → Slice n → Slice n},
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × Slice n => ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ r s, ContDiff ℝ ∞ (ψ 0 r s) := fun hψ r s =>
    hψ.comp (f := fun y => (0, r, s, y)) (by fun_prop)
  have hm : ∀ y ∈ level (fibreEquation n) (β 0), φ 0 0 1 y ∈ level (fibreEquation n) (β 1) :=
    hφ.mem 0 (mem_univ _) 0 h0 1 h1
  have hgf : ∀ y, φ 0 1 0 (l 0 (1 + σ) 1 (l 0 1 (1 + σ) (φ 0 0 1 y))) = y := fun y => by
    rw [hl.comp, hl.self, hφ.comp, hφ.self]
  have hfg : ∀ y, l 0 1 (1 + σ) (φ 0 0 1 (φ 0 1 0 (l 0 (1 + σ) 1 y))) = y := fun y => by
    rw [hφ.comp, hφ.self, hl.comp, hl.self]
  refine ⟨fun y => l 0 1 (1 + σ) (φ 0 0 1 y), fun y => φ 0 1 0 (l 0 (1 + σ) 1 y),
    (hc hl.contDiff _ _).comp (hc hφ.contDiff _ _), (hc hφ.contDiff _ _).comp (hc hl.contDiff _ _),
    hgf, hfg, InvOn.bijOn ⟨fun y _ => hgf y, fun y _ => hfg y⟩
      (fun y hy => hl.mem 0 (mem_univ _) 1 (mem_univ _) _ (mem_univ _) _ (hm y hy))
      fun y hy => hφ.mem 0 (mem_univ _) 1 h1 0 h0 _
        (hl.mem 0 (mem_univ _) _ (mem_univ _) 1 (mem_univ _) _ hy),
    fun y hy hyc => h.eq_of_isRescaledTransport hφ hl (mem_univ 0) hi rfl hU hy hyc,
    fun y hy v hv w hw => ?_⟩
  have hd : ∀ v, fderiv ℝ (fun y => l 0 1 (1 + σ) (φ 0 0 1 y)) y v =
      fderiv ℝ (l 0 1 (1 + σ)) (φ 0 0 1 y) (fderiv ℝ (φ 0 0 1) y v) := fun v => by
    rw [fderiv_fun_comp y ((hc hl.contDiff _ _).differentiable (by simp) _)
      ((hc hφ.contDiff _ _).differentiable (by simp) y), ContinuousLinearMap.comp_apply]
  rw [h.mem_tangent_iff (hi 0 h0) hy] at hv hw
  have ht : ∀ v, slope (fibreEquation n) (β 0, y) v = 0 →
      slope (fibreEquation n) (β 1, φ 0 0 1 y) (fderiv ℝ (φ 0 0 1) y v) = 0 := fun v hv =>
    (hφ.slope_fderiv 0 (mem_univ _) 0 h0 1 h1 y hy v).trans hv
  have h2 := hφ.symplectic 0 (mem_univ _) 0 h0 1 h1 y hy v w hv hw
  have h3 := hl.symplectic 0 (mem_univ _) 1 (mem_univ _) (1 + σ) (mem_univ _) _ (hm y hy) _ _
    (ht v hv) (ht w hw)
  rw [hd, hd, symplecticForm, symplecticForm, ← h2, ← h3, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

end Slices

end EmbeddedKahler.TransportSanity

end
