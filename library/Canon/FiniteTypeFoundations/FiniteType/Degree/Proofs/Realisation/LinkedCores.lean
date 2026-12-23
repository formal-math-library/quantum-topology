/-
The class of the core of a leaf in the complement of the core of another one.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.ComplementClasses
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Independence
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.LinkingNumber.SpanningDisc
import Canon.Lemmas.Skein.ChartInverse
import Canon.Manifold.Orientation.Euclidean

/-!
# The cores of leaves in a copy of space

When the cores of two leaves lie in an oriented copy of space, they are smooth knots there, and a
small meridian of the second one bounds a disc which it meets once, negatively.  So in the
complement of the second core the class of the first one is minus their linking number times the
meridian.

## Main definitions

* `FiniteTypeFoundations.leafDisc`: the disc across the core of a leaf at its point `-1`.
* `FiniteTypeFoundations.ReadsLeaf`: a chart of space which reads the chart of a leaf.

## Main results

* `FiniteTypeFoundations.circleClass_core_eq_smul`: the class by the linking number.
-/

open Set Clasper Filter Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations

/-! ### The core and a disc across it -/

theorem leafCoreMap_injective : Function.Injective leafCoreMap := by
  intro z w h
  have h1 : (leafRadius z : ℂ) * z = leafRadius w * w := congrArg Prod.snd h
  have hz := leafRadius_mem z
  have hw := leafRadius_mem w
  have h2 := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  rw [abs_of_pos (by linarith [hz.1]), abs_of_pos (by linarith [hw.1])] at h2
  rw [h2] at h1
  exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast (by linarith [hw.1] : leafRadius w ≠ 0)) h1)

/-- The core runs round the hole of the leaf. -/
theorem exists_hasDerivAt_leafCoreMap_exp (t : ℝ) : ∃ a b : ℝ, 0 < b ∧
    HasDerivAt (fun t : ℝ => leafCoreMap (Circle.exp t))
      ((0 : ℝ), (a + b * Complex.I) * Complex.exp (t * Complex.I)) t := by
  have hr : DifferentiableAt ℝ (fun t : ℝ => Real.cos t + √(3 + Real.cos t ^ 2)) t := by
    refine Real.differentiableAt_cos.add (DifferentiableAt.sqrt (by fun_prop) ?_)
    positivity
  have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  refine ⟨deriv (fun t : ℝ => Real.cos t + √(3 + Real.cos t ^ 2)) t,
    Real.cos t + √(3 + Real.cos t ^ 2), ?_,
    (((hasDerivAt_const t (0 : ℝ)).prodMk (hr.hasDerivAt.ofReal_comp.mul he)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)).congr_deriv (Prod.ext rfl ?_)⟩
  · have h1 := Real.sqrt_nonneg (3 + Real.cos t ^ 2)
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 + Real.cos t ^ 2 by positivity)
    nlinarith
  · simp [leafCoreMap, leafRadius, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · simp only
    ring

theorem contDiff_leafCoreMap_exp : ContDiff ℝ ∞ fun t : ℝ => leafCoreMap (Circle.exp t) := by
  have h : (fun t : ℝ => leafCoreMap (Circle.exp t)) = fun t : ℝ => ((0 : ℝ),
      ((Real.cos t + √(3 + Real.cos t ^ 2) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) :=
    funext fun t => by
      simp [leafCoreMap, leafRadius, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [h]
  refine contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_cos.add ((contDiff_const.add (Real.contDiff_cos.pow 2)).sqrt fun t => ?_))).mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  positivity

/-- The disc of radius `r` across the core of a leaf at its point `-1`. -/
def leafDisc (r : ℝ) (w : ℂ) : ℝ × ℂ :=
  (r * w.im, ((-(1 + r * w.re) : ℝ) : ℂ))

theorem continuous_leafDisc : Continuous fun p : ℝ × ℂ => leafDisc p.1 p.2 := by
  unfold leafDisc
  fun_prop

theorem leafDisc_zero (r : ℝ) : leafDisc r 0 = leafCoreMap (Circle.exp π) := by
  simp [leafDisc, leafCoreMap, leafRadius, Circle.coe_exp, Complex.exp_pi_mul_I]
  norm_num [show √(4 : ℝ) = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]

section Disc

variable {r : ℝ} (hr : r ∈ Ioc 0 (1 / 50 : ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1)
include hr hw

theorem leafDisc_mem : leafDisc r w ∈ leafDomain := by
  have hre := (Complex.abs_re_le_norm w).trans hw
  have him := (Complex.abs_im_le_norm w).trans hw
  have h1 : |r * w.re| ≤ 1 / 50 := by
    rw [abs_mul, abs_of_pos hr.1]
    nlinarith [abs_nonneg w.re, hr.1, hr.2]
  rw [abs_le] at h1
  refine mem_leafDomain_of_near ?_ ?_ ?_
  · show |r * w.im| < 1
    rw [abs_mul, abs_of_pos hr.1]
    nlinarith [abs_nonneg w.im, hr.1, hr.2]
  · show 2 / 5 < ‖((-(1 + r * w.re) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · show ‖((-(1 + r * w.re) : ℝ) : ℂ) - 1‖ < 53 / 25
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- The disc meets the core in its centre alone. -/
theorem eq_zero_of_leafDisc_eq {z : Circle} (h : leafDisc r w = leafCoreMap z) :
    w = 0 ∧ z = Circle.exp π := by
  have hn := norm_leafRadius_mul_sub_one z
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  rw [← show ((-(1 + r * w.re) : ℝ) : ℂ) = leafRadius z * z from congrArg Prod.snd h,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by nlinarith [hr.1, hr.2])] at hn
  have h2 : r * w.im = 0 := congrArg Prod.fst h
  have h3 : r * w.re = 0 := by linarith
  have h0 : w = 0 := Complex.ext ((mul_eq_zero.1 h3).resolve_left hr.1.ne')
    ((mul_eq_zero.1 h2).resolve_left hr.1.ne')
  exact ⟨h0, leafCoreMap_injective (h.symm.trans (h0 ▸ leafDisc_zero r))⟩

end Disc

/-! ### The chart of a leaf in a copy of space -/

/-- An injective map, from a frame with a positive determinant. -/
theorem injective_of_det_pos {A : ℝ × ℂ →L[ℝ] Space}
    (h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![A (1, 0), A (0, 1), A (0, Complex.I)]) : Function.Injective A := by
  have hli := ((Module.Basis.is_basis_iff_det _).2 h.ne'.isUnit).1
  rw [Fintype.linearIndependent_iff] at hli
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have e : v = v.1 • ((1 : ℝ), (0 : ℂ)) + v.2.re • ((0 : ℝ), (1 : ℂ)) +
      v.2.im • ((0 : ℝ), Complex.I) := by
    refine Prod.ext (by simp) ?_
    apply Complex.ext <;> simp
  have h0 := hli ![v.1, v.2.re, v.2.im] (by
    rw [Fin.sum_univ_three, ← hv]
    conv_rhs => rw [e]
    simp only [map_add, map_smul]
    rfl)
  have h1 := h0 0
  have h2 := h0 1
  have h3 := h0 2
  simp at h1 h2 h3
  rw [e]
  simp [h1, h2, h3]

variable {g f k : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}
  {J : Fin k → ℝ × ℂ → P.space.carrier} {s s₀ : Fin k × Fin 3} {φ : Space → P.space.carrier}

variable (P J s φ) in
/-- The map `G` **reads** the chart of the leaf at the slot `s` in the copy `φ` of space over the
open set `U`: there it is smooth and positive, and `U` has all points which lie in the copy. -/
structure ReadsLeaf (G : ℝ × ℂ → Space) (U : Set (ℝ × ℂ)) : Prop where
  isOpen : IsOpen U
  mem : ∀ p ∈ leafDomain, ∀ x, leafPoint P J s p = P.map (φ x) → p ∈ U ∧ G p = x
  apply : ∀ p ∈ U, P.map (φ (G p)) = leafPoint P J s p
  contDiffAt : ∀ p ∈ U, ContDiffAt ℝ ∞ G p
  det_pos : ∀ p ∈ U, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![fderiv ℝ G p (1, 0), fderiv ℝ G p (0, 1), fderiv ℝ G p (0, Complex.I)]

/-- Every leaf is read in an oriented copy of space. -/
theorem exists_readsLeaf (hJ : IsLeafModel P J) (s : Fin k × Fin 3)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Function.Injective φ)
    (hor : haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ) :
    ∃ (G : ℝ × ℂ → Space) (U : Set (ℝ × ℂ)), ReadsLeaf P J s φ G U := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  set j : ℝ × ℂ → P.space.carrier := fun p => J s.1 (flatYChart (Sum.inl s.2) p) with hj
  set G : ℝ × ℂ → Space := Function.invFunOn φ univ ∘ j with hG
  have hPinj := P.isOrientedPiece.1.injective
  have hopen : IsOpen (range φ) := Skein.CoreTube.isOpen_range_of_preserves hsm hor
  have hflip : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (flatYChart (Sum.inl s.2)) :=
    (contDiff_slotRot s.2).contMDiff.comp contMDiff_stdFlip_false
  have hJp : ∀ p ∈ leafDomain,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (J s.1) (flatYChart (Sum.inl s.2) p) := fun p hp =>
    (hJ.contMDiffOn s.1).contMDiffAt
      (isOpen_flatYDomain.mem_nhds (flatYChart_inl_mem_flatYDomain s.2 hp))
  have hjsm : ∀ p ∈ leafDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j p := fun p hp =>
    (hJp p hp).comp p hflip.contMDiffAt
  have hleft := hinj.injOn.leftInvOn_invFunOn (s := univ)
  have hinv : ∀ {p}, j p ∈ range φ → φ (G p) = j p := fun hp => by
    obtain ⟨x, hx⟩ := hp
    rw [hG, Function.comp_apply, ← hx, hleft (mem_univ _)]
  have hU : IsOpen (leafDomain ∩ j ⁻¹' range φ) :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hjsm p hp).continuousAt.continuousWithinAt)
      isOpen_leafDomain hopen
  have hGsm : ∀ p ∈ leafDomain ∩ j ⁻¹' range φ, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G p := fun p hp =>
    ((Skein.CoreTube.contMDiffOn_invFunOn_of_preserves hsm hinj hor).contMDiffAt
      (hopen.mem_nhds hp.2)).comp p (hjsm p hp.1)
  refine ⟨G, leafDomain ∩ j ⁻¹' range φ, hU, fun p hp x hx => ?_,
    fun p hp => congrArg P.map (hinv hp.2), fun p hp => (hGsm p hp).contDiffAt, fun p hp => ?_⟩
  · have hjx : j p = φ x := hPinj hx
    exact ⟨⟨hp, x, hjx.symm⟩, by rw [hG, Function.comp_apply, hjx, hleft (mem_univ x)]⟩
  have hjor : stdOr.PreservesAt P.space.orientation j p :=
    (hJ.preservesAt s.1 _ (flatYChart_inl_mem_flatYDomain s.2 hp.1)).comp
      ((preservesAt_slotRot s.2 _).comp (preservesAt_stdFlip_false p)
        ((contDiff_slotRot s.2).contMDiff.mdifferentiableAt (by simp))
        (contMDiff_stdFlip_false.mdifferentiableAt (by simp)))
      ((hJp p hp.1).mdifferentiableAt (by simp)) (hflip.mdifferentiableAt (by simp))
  have heq : φ ∘ G =ᶠ[𝓝 p] j := mem_of_superset (hU.mem_nhds hp) fun q hq => hinv hq.2
  have hGor : stdOr.PreservesAt (Manifold.Orientation.euclidean 3) G p :=
    Manifold.Orientation.PreservesAt.of_comp_left (hor _) (hjor.congr_of_eventuallyEq heq.symm)
      (hsm.mdifferentiableAt (by simp)) ((hGsm p hp).mdifferentiableAt (by simp))
  have hb : (Manifold3.realComplexBasis.reindex
      (finCongr Manifold3.finrank_real_prod_complex.symm)).orientation = stdOr.toFun p :=
    Manifold3.stdOrientationRealComplex_eq.symm
  obtain ⟨A, hA, hAo⟩ := hGor
  let A₀ : (ℝ × ℂ) ≃ₗ[ℝ] Space := A
  let b := Manifold3.realComplexBasis.reindex
    (finCongr Manifold3.finrank_real_prod_complex.symm)
  have hn : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have he : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hn.symm)).orientation =
      (Manifold.Orientation.euclidean 3).toFun (G p) := by
    exact Module.Basis.orientation_reindex _ _
  have key : _root_.Orientation.reindex ℝ Space (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ (ℝ × ℂ))) A₀ b.orientation) =
        (Manifold.Orientation.euclidean 3).toFun (G p) :=
    (congrArg (fun o : _root_.Orientation ℝ (ℝ × ℂ) (Fin (Module.finrank ℝ (ℝ × ℂ))) =>
      _root_.Orientation.reindex ℝ Space (finCongr A₀.finrank_eq)
        (_root_.Orientation.map (Fin (Module.finrank ℝ (ℝ × ℂ))) A₀ o)) hb).trans hAo
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex] at key
  have hpos := (Module.Basis.orientation_eq_iff_det_pos _ _).1 (he.trans key.symm)
  rw [Module.Basis.det_reindex] at hpos
  have hv : ∀ v, A₀ v = fderiv ℝ G p v := fun v => by
    have h1 := hA v
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  have hi : ∀ i : Fin 3, ((b.map A₀).reindex (finCongr A₀.finrank_eq)) (finCongr hn.symm i) =
      fderiv ℝ G p (Manifold3.realComplexBasis i) := fun i => by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, hv]
    exact congrArg (fderiv ℝ G p) ((Module.Basis.reindex_apply _ _ _).trans
      (congrArg Manifold3.realComplexBasis (Fin.ext rfl)))
  refine lt_of_lt_of_eq hpos (congrArg _ (funext fun i => ?_))
  refine (hi i).trans ?_
  fin_cases i
  · refine congrArg (fderiv ℝ G p) ?_
    exact Manifold3.realComplexBasis_zero
  · refine congrArg (fderiv ℝ G p) ?_
    exact Manifold3.realComplexBasis_one
  · refine congrArg (fderiv ℝ G p) ?_
    exact Manifold3.realComplexBasis_two

namespace ReadsLeaf

variable {G : ℝ × ℂ → Space} {U : Set (ℝ × ℂ)} (h : ReadsLeaf P J s φ G U) (hJ : IsLeafModel P J)
  {c : Circle → Space} (hc : ∀ z, leafPoint P J s (leafCoreMap z) = P.map (φ (c z)))

include h hc

theorem core (z : Circle) : leafCoreMap z ∈ U ∧ G (leafCoreMap z) = c z :=
  h.mem _ (leafCoreMap_mem_leafDomain z) _ (hc z)

/-- The velocity of the core in space. -/
theorem hasDerivAt_core (t : ℝ) : ∃ a b : ℝ, 0 < b ∧ HasDerivAt (fun t : ℝ => c (Circle.exp t))
    (fderiv ℝ G (leafCoreMap (Circle.exp t))
      (0, (a + b * Complex.I) * Complex.exp (t * Complex.I))) t := by
  obtain ⟨a, b, hb, hd⟩ := exists_hasDerivAt_leafCoreMap_exp t
  refine ⟨a, b, hb, ((((h.contDiffAt _ (h.core hc (Circle.exp t)).1).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (h.core hc _).2.symm))⟩

include hJ

/-- The core of a leaf in space is a knot. -/
theorem exists_link : ∃ L : Knot.Link (𝓡 3) Space 1, L 0 = fun t : ℝ => c (Circle.exp t) := by
  have hsm : ContDiff ℝ ∞ fun t : ℝ => c (Circle.exp t) := contDiff_iff_contDiffAt.2 fun t =>
    ((h.contDiffAt _ (h.core hc _).1).comp t
      contDiff_leafCoreMap_exp.contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (h.core hc _).2.symm)
  refine ⟨{ toFun := fun _ t => c (Circle.exp t)
            contMDiff' := fun _ => hsm.contMDiff
            periodic' := fun _ t => by
              show c _ = c _
              rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
            mfderiv_ne_zero' := fun _ t h0 => ?_
            injective' := fun i j t u hu => ⟨Subsingleton.elim _ _, ?_⟩ }, rfl⟩
  · obtain ⟨a, b, hb, hd⟩ := h.hasDerivAt_core hc t
    rw [mfderiv_eq_fderiv] at h0
    have h1 := injective_of_det_pos (h.det_pos _ (h.core hc (Circle.exp t)).1)
      ((hd.deriv.symm.trans (by rw [← fderiv_apply_one_eq_deriv, h0]; rfl)).trans
        (map_zero (fderiv ℝ G (leafCoreMap (Circle.exp t)))).symm)
    have h2 := congrArg Complex.im
      ((mul_eq_zero.1 (congrArg Prod.snd h1)).resolve_right (Complex.exp_ne_zero _))
    simp at h2
    exact hb.ne' h2
  · have h1 := (hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain (Circle.exp t))
      (leafCoreMap_mem_leafDomain (Circle.exp u))).1
        ((hc _).trans ((congrArg _ (congrArg φ hu)).trans (hc _).symm))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (leafCoreMap_injective h1.2)
    exact ⟨m, by rw [hm]; ring⟩

open FurtherNotions.LinkingNumber in
/-- The boundary of a small disc across the core links the core once, negatively. -/
theorem lk_leafDisc {r : ℝ} (hr : r ∈ Ioc 0 (1 / 50 : ℝ)) (hU : ∀ w, ‖w‖ ≤ 1 → leafDisc r w ∈ U) :
    (ContDiff ℝ ∞ fun t : ℝ => G (leafDisc r (Circle.exp t))) ∧
      Knot.lk (fun t => G (leafDisc r (Circle.exp t))) (fun t => c (Circle.exp t)) = -1 := by
  obtain ⟨L, hL⟩ := h.exists_link hJ hc
  let Λ : ℂ →L[ℝ] ℝ × ℂ := (r • Complex.imCLM).prod (-(r • (Complex.ofRealCLM.comp Complex.reCLM)))
  have hΛ : leafDisc r = fun w => ((0, -1) : ℝ × ℂ) + Λ w := funext fun w => by
    simp [leafDisc, Λ]
    ring
  have hdisc : ContDiff ℝ ∞ (leafDisc r) := by
    rw [hΛ]
    exact contDiff_const.add Λ.contDiff
  have hdiff : ∀ w : ℂ, ‖w‖ ≤ 1 → fderivWithin ℝ (G ∘ leafDisc r) (closedBall 0 1) w =
      (fderiv ℝ G (leafDisc r w)).comp Λ := fun w hw => by
    have hd : HasFDerivAt (leafDisc r) Λ w := by
      rw [hΛ]
      exact Λ.hasFDerivAt.const_add _
    exact ((((h.contDiffAt _ (hU w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
      hd).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_convex (convex_closedBall 0 1)
        (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) w
        (mem_closedBall_zero_iff.2 hw))
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ t : ℝ, G (leafDisc r w) = c (Circle.exp t) →
      w = 0 ∧ Circle.exp t = Circle.exp π := fun w hw t ht =>
    eq_zero_of_leafDisc_eq hr hw ((hJ.leafPoint_eq_iff (leafDisc_mem hr hw)
      (leafCoreMap_mem_leafDomain (Circle.exp t))).1 ((h.apply _ (hU w hw)).symm.trans
        ((congrArg _ (congrArg φ ht)).trans (hc _).symm))).2
  let D : SpanningDisc fun t : ℝ => G (leafDisc r (Circle.exp t)) :=
    { toFun := G ∘ leafDisc r
      contDiffOn := fun w hw => ((h.contDiffAt _ (hU w (mem_closedBall_zero_iff.1 hw))).comp w
        hdisc.contDiffAt).contDiffWithinAt
      injective_fderivWithin := fun w hw => by
        have hw' := mem_closedBall_zero_iff.1 hw
        rw [hdiff w hw']
        refine (injective_of_det_pos (h.det_pos _ (hU w hw'))).comp
          ((injective_iff_map_eq_zero Λ).2 fun v hv => ?_)
        have h1 := congrArg Prod.fst hv
        have h2 := congrArg Prod.snd hv
        simp [Λ, hr.1.ne'] at h1 h2
        exact Complex.ext h2 h1
      angle := id
      contDiff_angle := contDiff_id
      deriv_angle_pos := fun t => by simp
      angle_add_two_pi := fun t => rfl
      apply_exp_angle := fun t => by
        show G (leafDisc r (Complex.exp (t * Complex.I))) = _
        rw [← Circle.coe_exp] }
  have hcross : D.crossings (fun t => c (Circle.exp t)) = {(0, π)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨by simp, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩,
      fun q hq => ?_⟩
    · show G (leafDisc r 0) = c (Circle.exp π)
      rw [leafDisc_zero, (h.core hc _).2]
    · obtain ⟨h0, h1⟩ := hin q.1 hq.1 q.2 hq.2.2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have h2 := hq.2.1
      rw [hm] at h2
      have h3 : (-1 : ℝ) < m := by
        by_contra h
        nlinarith [Real.pi_pos, h2.1]
      have h4 : (m : ℝ) < 1 := by
        by_contra h
        nlinarith [Real.pi_pos, h2.2]
      have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
      have h6 : m < 1 := by exact_mod_cast h4
      obtain rfl : m = 0 := by omega
      exact Prod.ext h0 (by rw [hm]; simp)
  have hdet : D.frameDet (fun t => c (Circle.exp t)) (0, π) < 0 := by
    obtain ⟨a, b, hb, hd⟩ := h.hasDerivAt_core hc π
    have h0 := h.det_pos _ (hU 0 (by simp))
    have h1 : ∀ v, D.differential 0 v = fderiv ℝ G (leafDisc r 0) (Λ v) := fun v =>
      congrArg (fun A : ℂ →L[ℝ] Space => A v) (hdiff 0 (by simp))
    have h2 : Λ 1 = -(r • ((0, 1) : ℝ × ℂ)) := by simp [Λ]
    have h3 : Λ Complex.I = r • ((1, 0) : ℝ × ℂ) := by simp [Λ]
    have h4 : ((0, (a + b * Complex.I) * Complex.exp (π * Complex.I)) : ℝ × ℂ) =
        -(a • ((0, 1) : ℝ × ℂ) + b • ((0, Complex.I) : ℝ × ℂ)) := by
      simp [Complex.exp_pi_mul_I]
    rw [SpanningDisc.frameDet, hd.deriv, h1, h1, h2, h3, h4, ← leafDisc_zero r]
    simp only [map_neg, map_add, map_smul]
    generalize fderiv ℝ G (leafDisc r 0) (1, 0) = x at h0 ⊢
    generalize fderiv ℝ G (leafDisc r 0) (0, 1) = y at h0 ⊢
    generalize fderiv ℝ G (leafDisc r 0) (0, Complex.I) = z at h0 ⊢
    rw [Module.Basis.det_apply, Matrix.det_fin_three] at h0
    rw [Knot.tripleProduct, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply] at h0 ⊢
    nlinarith [mul_pos (mul_pos (mul_pos hr.1 hr.1) hb) (sub_pos.2 h0)]
  have key := D.intersectionNumber_eq_lk (B := fun t => c (Circle.exp t)) (hL ▸ L.contDiff 0)
    (hL ▸ L.periodic 0) (fun t u h => Circle.coe_ne_zero _ (hin (Circle.exp t)
      (Circle.norm_coe _).le u h).1) ⟨by rw [hcross]; exact finite_singleton _, fun p hp => by
        rw [hcross, mem_singleton_iff] at hp
        rw [hp]
        exact hdet.ne⟩
  refine ⟨D.contDiff_boundary, ?_⟩
  rw [← key, SpanningDisc.intersectionNumber, hcross, finsum_mem_singleton, SpanningDisc.sign,
    if_neg hdet.not_gt]

end ReadsLeaf

/-! ### The class of a core -/

/-- The meridian of a leaf does not meet its core, whatever its radius. -/
theorem leafPoint_leafDisc_notMem (hJ : IsLeafModel P J) {r : ℝ} (hr : r ∈ Ioc 0 (1 / 50 : ℝ))
    (z : Circle) : leafPoint P J s (leafDisc r z) ∉ leafCore P J s := by
  rintro ⟨w, hw⟩
  have hz := (Circle.norm_coe z).le
  exact z.coe_ne_zero (eq_zero_of_leafDisc_eq hr hz
    ((hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain w) (leafDisc_mem hr hz)).1 hw).2.symm).1

/-- **The class of a core.**  When the cores of two leaves lie in an oriented copy of space, the
first one is, in the complement of the second one, minus their linking number times the meridian of
the second leaf. -/
theorem circleClass_core_eq_smul (hJ : IsLeafModel P J) (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Function.Injective φ)
    (hor : haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ) {c c₀ : Circle → Space}
    (hc : ∀ z, leafPoint P J s (leafCoreMap z) = P.map (φ (c z)))
    (hc₀ : ∀ z, leafPoint P J s₀ (leafCoreMap z) = P.map (φ (c₀ z)))
    {γ γ₀ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀})}
    (hγ : ∀ z, (γ z).1 = leafPoint P J s (leafCoreMap z))
    (hγ₀ : ∀ z, (γ₀ z).1 = leafPoint P J s₀ (leafMeridianMap z)) :
    circleClass γ =
      (-Knot.lk (fun t => c₀ (Circle.exp t)) fun t => c (Circle.exp t)) • circleClass γ₀ := by
  obtain ⟨G, U, hG⟩ := exists_readsLeaf hJ s hsm hinj hor
  obtain ⟨G₀, U₀, hG₀⟩ := exists_readsLeaf hJ s₀ hsm hinj hor
  obtain ⟨L, hL⟩ := hG.exists_link hJ hc
  obtain ⟨L₀, hL₀⟩ := hG₀.exists_link hJ hc₀
  -- a small disc across the second core
  obtain ⟨r, hr, hU⟩ : ∃ r ∈ Ioc 0 (1 / 50 : ℝ), ∀ w, ‖w‖ ≤ 1 → leafDisc r w ∈ U₀ := by
    have h0 : ∀ w, leafDisc 0 w ∈ U₀ := fun w => by
      rw [show leafDisc 0 w = leafDisc 0 0 by simp [leafDisc], leafDisc_zero]
      exact (hG₀.core hc₀ _).1
    have h := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun r w => leafDisc r w ∈ U₀) fun w _ =>
        continuous_leafDisc.continuousAt.eventually_mem (hG₀.isOpen.mem_nhds (h0 w))
    obtain ⟨r, h, hr⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 50))).exists
    exact ⟨r, hr, fun w hw => h w (mem_closedBall_zero_iff.2 hw)⟩
  obtain ⟨hsm₀, hlk⟩ := hG₀.lk_leafDisc hJ hc₀ hr hU
  have hrz : ∀ z : Circle, leafDisc r z ∈ U₀ := fun z => hU z (Circle.norm_coe z).le
  -- the circles in the complement of the second core in space
  have hoff : ∀ x : ↥(range (L₀ 0))ᶜ, P.map (φ x.1) ∉ leafCore P J s₀ := by
    rintro x ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact x.2 ⟨t, (congrFun hL₀ t).trans
      (hinj (P.isOrientedPiece.1.injective ((hc₀ _).symm.trans hw)))⟩
  have hoff' : ∀ x, P.map (φ x) ∉ leafCore P J s₀ → x ∈ (range (L₀ 0))ᶜ := by
    rintro _ h ⟨t, rfl⟩
    exact h ⟨Circle.exp t, (hc₀ _).trans (by rw [hL₀])⟩
  let Φ : C(↥(range (L₀ 0))ᶜ, {y : M.carrier // y ∉ leafCore P J s₀}) :=
    ⟨fun x => ⟨P.map (φ x), hoff x⟩, ((P.isOrientedPiece.1.continuous.comp hsm.continuous).comp
      continuous_subtype_val).subtype_mk hoff⟩
  let γ₁ : C(Circle, ↥(range (L₀ 0))ᶜ) :=
    ⟨fun z => ⟨c z, hoff' _ (((hγ z).trans (hc z)) ▸ (γ z).2)⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun z => ((hG.contDiffAt _ (hG.core hc z).1).continuousAt.comp
        leafCoreMap.continuous.continuousAt).congr
          (Eventually.of_forall fun w => (hG.core hc w).2)) _⟩
  let γ₂ : C(Circle, ↥(range (L₀ 0))ᶜ) :=
    ⟨fun z => ⟨G₀ (leafDisc r z), hoff' _ ((hG₀.apply _ (hrz z)).symm ▸
      leafPoint_leafDisc_notMem hJ hr z)⟩, Continuous.subtype_mk
        (continuous_iff_continuousAt.2 fun z : Circle =>
          ContinuousAt.comp (f := fun z : Circle => leafDisc r z)
            (hG₀.contDiffAt _ (hrz z)).continuousAt
            (continuous_leafDisc.comp (by fun_prop : Continuous fun z : Circle =>
              (r, (z : ℂ)))).continuousAt) _⟩
  have h1 : γ = Φ.comp γ₁ := ContinuousMap.ext fun z => Subtype.ext ((hγ z).trans (hc z))
  have h2 : circleClass γ₀ = circleClass (Φ.comp γ₂) := by
    have hθ : ∀ θ ∈ Icc (0 : ℝ) 1, (1 - θ) * (1 / 50) + θ * r ∈ Ioc 0 (1 / 50 : ℝ) := fun θ hθ =>
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 hθ.2), hθ.1, hr.1],
        by nlinarith [hθ.1, hθ.2, hr.2]⟩
    refine circleClass_eq_of_family (fun θ z =>
      leafPoint P J s₀ (leafDisc ((1 - θ) * (1 / 50) + θ * r) z)) ?_ ?_ ?_ ?_
    · refine (hJ.continuousOn_leafPoint s₀).comp (continuous_leafDisc.comp
        (by fun_prop : Continuous fun p : ℝ × Circle =>
          ((1 - p.1) * (1 / 50) + p.1 * r, (p.2 : ℂ)))).continuousOn ?_
      exact fun p hp => leafDisc_mem (hθ p.1 hp.1) (Circle.norm_coe p.2).le
    · exact fun θ h z => leafPoint_leafDisc_notMem hJ (hθ θ h) z
    · intro z
      rw [hγ₀]
      refine congrArg _ (Prod.ext ?_ ?_) <;> simp [leafMeridianMap, leafDisc] <;> ring
    · intro z
      refine (hG₀.apply _ (hrz z)).trans (congrArg _ ?_)
      simp
  have hs₀ : ContDiff ℝ 1 (L₀ 0) := (L₀.contDiff 0).of_le ENat.LEInfty.out
  have hs₁ : ContDiff ℝ 1 fun t : ℝ => (γ₁ (Circle.exp t)).1 :=
    (hL ▸ L.contDiff 0 : ContDiff ℝ ∞ fun t : ℝ => c (Circle.exp t)).of_le ENat.LEInfty.out
  have hs₂ : ContDiff ℝ 1 fun t : ℝ => (γ₂ (Circle.exp t)).1 := hsm₀.of_le ENat.LEInfty.out
  rw [← hL₀] at hlk ⊢
  rw [h1, h2, ← firstHomologyMap_circleClass, ← firstHomologyMap_circleClass, ← map_zsmul]
  refine congrArg _ (circleClass_eq_smul_of_lk L₀ 0 hs₁ hs₂ ?_)
  rw [FurtherNotions.LinkingNumber.lk_symm hs₀ hs₂ fun t u h => (γ₂ (Circle.exp u)).2 ⟨t, h⟩]
  refine Eq.trans ?_ (congrArg ((-Knot.lk (L₀ 0) fun t => c (Circle.exp t)) * ·) hlk).symm
  exact ((neg_mul_neg _ _).trans (mul_one _)).symm

end FiniteTypeFoundations

end
