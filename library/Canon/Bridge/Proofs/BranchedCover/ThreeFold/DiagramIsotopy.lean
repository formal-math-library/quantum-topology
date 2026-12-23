/-
A descending diagram with thin circles is isotopic to a link in symmetric position.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.BoxToSpace
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Assembly
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Isotopy to symmetric position

The two families folding a descending diagram with its circles end in an affine image of a lifted
link.  Inside the coordinate box that link shrinks towards the middle, where the disc theorem
turns the linear identification with space into the map of the box into space.

## Main results

* `BranchedCover.exists_ambientIsotopy_boxToSpace`: a link in the box, seen in space either way.
* `BranchedCover.DescendingDiagram.eventually_exists_liftedLink`.
-/

open Set Function Filter Metric Canon
open scoped ContDiff Topology

noncomputable section

namespace BranchedCover

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The linear identification is `(z, h) ↦ (re z, im z, h)`. -/
theorem boxCoordinates_eq_pairPoint (q : ℂ × ℝ) : boxCoordinates q = pairPoint q :=
  rfl

/-- A lifted link lies in the coordinate box. -/
theorem LiftedLink.curve_mem_coordBox (L : LiftedLink) (i : Fin L.numComponents) (t : ℝ) :
    L.curve i t ∈ coordBox := by
  refine ⟨?_, L.height_mem i t⟩
  have hπ := Real.pi_pos
  have hc : reflectCentre (L.side i) ∈ Icc (Real.pi / 3) (2 * Real.pi / 3) := by
    unfold reflectCentre
    split <;> constructor <;> linarith
  have key : ∀ r ∈ Icc (0 : ℝ) (1 / 2),
      (L.curve i r).1.re ∈ Icc (Real.pi / 3) (2 * Real.pi / 3) := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst h
      have := congrArg (fun q : ℂ × ℝ => q.1.re) (L.curve_neg i 0)
      simp at this
      constructor <;> linarith [hc.1, hc.2]
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · subst h'
      have := congrArg (fun q : ℂ × ℝ => q.1.re) (L.curve_neg i (1 / 2))
      rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, (L.periodic_curve i).sub_eq] at this
      simp at this ⊢
      constructor <;> linarith [hc.1, hc.2]
    exact Ioo_subset_Icc_self (L.re_mem i r ⟨h, h'⟩)
  rw [← eq_fract_of_periodic (L.periodic_curve i) t]
  rcases le_total (Int.fract t) (1 / 2) with h | h
  · have := key _ ⟨Int.fract_nonneg t, h⟩
    constructor <;> linarith [this.1, this.2]
  · have h1 := key (1 - Int.fract t) ⟨by linarith [Int.fract_lt_one t], by linarith⟩
    have h2 := congrArg (fun q : ℂ × ℝ => q.1.re) (L.curve_neg i (1 - Int.fract t))
    rw [neg_sub, (L.periodic_curve i).sub_eq] at h2
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, zero_mul, sub_zero] at h2
    rw [h2]
    rcases Bool.dichotomy (L.side i) with hs | hs
    · rcases eq_or_lt_of_le h with he | hlt
      · constructor <;> linarith [h1.1, h1.2, hc.1, hc.2, show (L.curve i (1 - Int.fract t)).1.re =
          reflectCentre (L.side i) by
            rw [show 1 - Int.fract t = Int.fract t by linarith] at h2 ⊢
            linarith]
      · have h3 := L.re_mem i (1 - Int.fract t) ⟨by linarith [Int.fract_lt_one t], by linarith⟩
        simp only [hs, reflectCentre, Bool.false_eq_true, if_false]
        constructor <;> linarith [h3.1, h3.2]
    · rcases eq_or_lt_of_le h with he | hlt
      · constructor <;> linarith [h1.1, h1.2, hc.1, hc.2, show (L.curve i (1 - Int.fract t)).1.re =
          reflectCentre (L.side i) by
            rw [show 1 - Int.fract t = Int.fract t by linarith] at h2 ⊢
            linarith]
      · have h3 := L.re_mem i (1 - Int.fract t) ⟨by linarith [Int.fract_lt_one t], by linarith⟩
        simp only [hs, reflectCentre, if_true]
        constructor <;> linarith [h3.1, h3.2]

section Transfer

variable {ι : Type*} [Fintype ι]

/-- A map which is smooth, injective and immersive on an open set carries a link in that set to a
link in space. -/
theorem exists_link_of_curves {f : ℂ × ℝ → Space} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f U) (hd : ∀ q ∈ U, Injective (fderiv ℝ f q))
    {c : ι → ℝ → ℂ × ℝ} (hc : IsLinkCurves c) (hmem : ∀ i t, c i t ∈ U) :
    ∃ (L : Link) (e : ι ≃ Fin L.numComponents), ∀ i, L.curve (e i) = fun t => f (c i t) := by
  refine ⟨{
    numComponents := Fintype.card ι
    curve := fun i t => f (c ((Fintype.equivFin ι).symm i) t)
    smooth := fun i => hf.comp_contDiff (hc.contDiff _) (hmem _)
    periodic := fun i t => by simp only [hc.periodic _ t]
    deriv_ne_zero := fun i t h => ?_
    eq_imp := fun i j s t h => ?_ }, Fintype.equivFin ι, fun i => by simp⟩
  · set j := (Fintype.equivFin ι).symm i
    have h1 := ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmem j t)))
      |>.hasFDerivAt.comp_hasDerivAt t ((hc.contDiff j).differentiable (by simp) t).hasDerivAt
    rw [(show HasDerivAt (fun t => f (c j t)) _ t from h1).deriv] at h
    exact hc.deriv_ne_zero j t (hd _ (hmem j t) (h.trans (map_zero _).symm))
  · obtain ⟨hij, hk⟩ := hc.eq_imp _ _ _ _ (hinj (hmem _ s) (hmem _ t) h)
    exact ⟨(Fintype.equivFin ι).symm.injective hij, hk⟩

/-- An ambient isotopy follows a smooth family of links. -/
theorem exists_ambientIsotopy_of_linkFamily {H : ι → ℝ → ℝ → Space}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)))
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ (L : Link) (e : ι ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H i u) :
    ∃ ψ : AmbientIsotopy, ∀ i t, ψ.toFun 1 (H i 0 t) = H i 1 t := by
  let e := Fintype.equivFin ι
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (H := fun j => H (e.symm j))
    (fun j => hH _) (a := 0) (b := 1) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      obtain ⟨L, e', he'⟩ := hfam u hu
      exact ⟨L, e.symm.trans e', fun j => he' _⟩
  exact ⟨ψ, fun i t => by simpa using hψ (e i) t⟩

/-- A family of links in coordinates gives an ambient isotopy in space. -/
theorem exists_ambientIsotopy_boxCoordinates {H : ι → ℝ → ℝ → ℂ × ℝ} (hH : IsLinkFamily H) :
    ∃ ψ : AmbientIsotopy, ∀ i t,
      ψ.toFun 1 (boxCoordinates (H i 0 t)) = boxCoordinates (H i 1 t) :=
  exists_ambientIsotopy_of_linkFamily (H := fun i u t => boxCoordinates (H i u t))
    (fun i => boxCoordinates.contDiff.comp (hH.1 i)) fun u hu =>
      exists_link_of_curves isOpen_univ boxCoordinates.contDiff.contDiffOn
        boxCoordinates.injective.injOn
        (fun q _ => by rw [boxCoordinates.fderiv]; exact boxCoordinates.injective) (hH.2 u hu)
        fun _ _ => mem_univ _

/-- **A link in the box has isotopic images** under the linear identification and under the map
into space. -/
theorem exists_ambientIsotopy_boxToSpace {c : ι → ℝ → ℂ × ℝ} (hc : IsLinkCurves c)
    (hmem : ∀ i t, c i t ∈ coordBox) :
    ∃ ψ : AmbientIsotopy, ∀ i t, ψ.toFun 1 (boxCoordinates (c i t)) = boxToSpace (c i t) := by
  set p₀ : ℂ × ℝ := (((Real.pi / 2 : ℝ) : ℂ), 0) with hp₀
  obtain ⟨B, hB⟩ := (isCompact_iUnion fun i => (Periodic.compact_of_continuous
    (f := fun t => boxCoordinates (c i t - p₀)) (fun t => by simp only [hc.periodic i t])
    one_ne_zero (boxCoordinates.continuous.comp ((hc.contDiff i).continuous.sub
      continuous_const)))).isBounded.exists_norm_le
  have hB' : ∀ i t, ‖boxCoordinates (c i t - p₀)‖ ≤ B := fun i t =>
    hB _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  set κ := (|B| + 1)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  -- the disc theorem in a small ball about the middle
  have hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall (0 : Space) 1,
      p₀ + r • boxCoordinates.symm x ∈ coordBox := by
    refine nhdsWithin_le_nhds ((isCompact_closedBall 0 1).eventually_forall_of_forall_eventually
      fun x _ => ?_)
    refine (Continuous.tendsto' (f := fun q : ℝ × Space => p₀ + q.1 • boxCoordinates.symm q.2)
      (continuous_const.add (continuous_fst.smul (boxCoordinates.symm.continuous.comp
        continuous_snd))) (0, x) p₀ (by simp)).eventually (isOpen_coordBox.mem_nhds ?_)
    exact centre_mem_coordBox
  obtain ⟨r, hr, hr0⟩ := (hball.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  set A : Space → ℂ × ℝ := fun x => p₀ + r • boxCoordinates.symm x with hA
  have hAc : ContDiff ℝ ∞ A :=
    contDiff_const.add (boxCoordinates.symm.contDiff.const_smul r)
  set W := A ⁻¹' coordBox with hW
  have hWo : IsOpen W := isOpen_coordBox.preimage hAc.continuous
  have hAd : ∀ x, HasFDerivAt A (r • (boxCoordinates.symm : Space →L[ℝ] ℂ × ℝ)) x := fun x =>
    ((boxCoordinates.symm : Space →L[ℝ] ℂ × ℝ).hasFDerivAt.const_smul r).const_add p₀
  have hAinj : Injective A := fun x y h =>
    boxCoordinates.symm.injective (smul_right_injective _ hr0.ne' (add_left_cancel h))
  have hψd : ∀ x ∈ W, fderiv ℝ (fun x => boxToSpace (A x)) x =
      r • (fderiv ℝ boxToSpace (A x)).comp boxCoordinates.symm.toContinuousLinearMap :=
    fun x hx => by
      show fderiv ℝ (boxToSpace ∘ A) x = _
      rw [((differentiableAt_boxToSpace hx).hasFDerivAt.comp x (hAd x)).fderiv,
        ContinuousLinearMap.comp_smul]
  obtain ⟨Θ, hΘ, hΘψ⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := fun x => boxToSpace (A x))
    hWo (fun x hx => hr x hx) (contDiffOn_boxToSpace.comp hAc.contDiffOn fun x hx => hx)
    (fun x hx y hy h => hAinj (injOn_boxToSpace hx hy h))
    (fun x hx => by
      rw [hψd x hx]
      exact ⟨fun a b h => boxCoordinates.symm.injective ((bijective_fderiv_boxToSpace hx).1
          (smul_right_injective _ hr0.ne' h)),
        fun y => by
          obtain ⟨a, ha⟩ := (bijective_fderiv_boxToSpace hx).2 (r⁻¹ • y)
          exact ⟨boxCoordinates a, by simp [ha, smul_smul, hr0.ne']⟩⟩)
    (by
      have h0 : (0 : Space) ∈ W := hr 0 (mem_closedBall_self zero_le_one)
      rw [hψd 0 h0, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul]
      exact mul_pos (pow_pos hr0 _) (det_fderiv_boxToSpace_pos h0))
  obtain ⟨hΘc, hΘ0, ⟨Θ', hΘ'c, hΘ'⟩, -⟩ := hΘ
  set x : ι → ℝ → ℂ × ℝ := fun i t => κ • (c i t - p₀) with hx
  have hxball : ∀ i t, boxCoordinates (x i t) ∈ closedBall (0 : Space) 1 := fun i t => by
    rw [mem_closedBall_zero_iff, map_smul, norm_smul, Real.norm_of_nonneg hκ0.le, hκ,
      ← div_eq_inv_mul, div_le_one (by positivity)]
    linarith [hB' i t, le_abs_self B]
  -- affine motion onto the small copy
  have hlink : ∀ a : ℝ, a ≠ 0 → ∀ b : ℂ,
      IsLinkCurves fun i t => (((a : ℂ) * (c i t).1 + b, a * (c i t).2) : ℂ × ℝ) := fun a ha b =>
    hc.comp_affine (Complex.ofReal_ne_zero.2 ha) ha
  set s : ℝ → ℝ := fun u => 1 + Real.smoothTransition u * (κ - 1) with hs
  have hs0 : ∀ u, 0 < s u := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total 1 κ with h | h
    · nlinarith
    · nlinarith
  have hsc : ContDiff ℝ ∞ s :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  obtain ⟨ψ₁, hψ₁⟩ := exists_ambientIsotopy_boxCoordinates
    (H := fun i u t => ((s u : ℂ) * (c i t).1 +
      (Real.smoothTransition u * -(κ * (Real.pi / 2)) : ℝ),
      s u * (c i t).2)) ⟨fun i => (((Complex.ofRealCLM.contDiff.comp (hsc.comp contDiff_fst)).mul
        (contDiff_fst.comp ((hc.contDiff i).comp contDiff_snd))).add
          (Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
            contDiff_const))).prodMk ((hsc.comp contDiff_fst).mul
              (contDiff_snd.comp ((hc.contDiff i).comp contDiff_snd))),
      fun u _ => hlink _ (hs0 u).ne' _⟩
  obtain ⟨ψ₂, hψ₂⟩ := exists_ambientIsotopy_of_linkFamily
    (H := fun i u t => Θ u (boxCoordinates (x i t)))
    (fun i => hΘc.comp (contDiff_fst.prodMk (boxCoordinates.contDiff.comp
      ((((hc.contDiff i).comp contDiff_snd).sub contDiff_const).const_smul κ))))
    fun u _ => by
      refine exists_link_of_curves (f := fun q => Θ u (boxCoordinates q)) isOpen_univ
        ((hΘc.comp (contDiff_const.prodMk contDiff_id)).comp boxCoordinates.contDiff).contDiffOn
        (fun a _ b _ h => boxCoordinates.injective (by
          have := congrArg (Θ' u) h
          rwa [(hΘ' u _).1, (hΘ' u _).1] at this))
        (fun q _ => ?_) (c := x) ?_ fun _ _ => mem_univ _
      · have h1 : ContDiff ℝ ∞ (Θ u) := hΘc.comp (contDiff_const.prodMk contDiff_id)
        have h2 : ContDiff ℝ ∞ (Θ' u) := hΘ'c.comp (contDiff_const.prodMk contDiff_id)
        have h := ((h2.differentiable (by simp) _).hasFDerivAt.comp _
          ((h1.differentiable (by simp) (boxCoordinates q)).hasFDerivAt))
        rw [show Θ' u ∘ Θ u = id from funext fun y => (hΘ' u y).1] at h
        have hcomp := h.unique (hasFDerivAt_id _)
        show Injective (fderiv ℝ (Θ u ∘ boxCoordinates) q)
        rw [((h1.differentiable (by simp) (boxCoordinates q)).hasFDerivAt.comp q
          boxCoordinates.hasFDerivAt).fderiv]
        intro a b hab
        refine boxCoordinates.injective ?_
        have := congrArg (fderiv ℝ (Θ' u) (Θ u (boxCoordinates q))) hab
        simpa using (congrArg (fun L : Space →L[ℝ] Space => L (boxCoordinates a)) hcomp).symm.trans
          (this.trans (congrArg (fun L : Space →L[ℝ] Space => L (boxCoordinates b)) hcomp))
      · convert hlink κ hκ0.ne' ((-(κ * (Real.pi / 2)) : ℝ) : ℂ) using 3 with i t
        refine Prod.ext ?_ ?_ <;> simp [hx, hp₀, sub_eq_add_neg]
  set s' : ℝ → ℝ := fun u => r * κ + Real.smoothTransition u * (1 - r * κ) with hs'
  have hrκ : r * κ ≤ 1 ∨ 1 ≤ r * κ := le_total _ _
  have hs'0 : ∀ u, 0 < s' u := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have := mul_pos hr0 hκ0
    rcases hrκ with h | h <;> nlinarith
  have hs'mem : ∀ u i t, p₀ + s' u • (c i t - p₀) ∈ coordBox := fun u i t => by
    have hend : p₀ + (r * κ) • (c i t - p₀) ∈ coordBox := by
      have := hr _ (hxball i t)
      rwa [ContinuousLinearEquiv.symm_apply_apply, hx, smul_smul] at this
    have h := convex_coordBox hend (hmem i t)
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _)
    convert h using 1
    simp only [hs', smul_sub, smul_add, smul_smul]
    module
  obtain ⟨ψ₃, hψ₃⟩ := exists_ambientIsotopy_of_linkFamily
    (H := fun i u t => boxToSpace (p₀ + s' u • (c i t - p₀)))
    (fun i => contDiffOn_boxToSpace.comp_contDiff (contDiff_const.add
      (((contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).comp
        contDiff_fst).smul (((hc.contDiff i).comp contDiff_snd).sub contDiff_const)))
      fun q => hs'mem q.1 i q.2)
    fun u _ => by
      refine exists_link_of_curves isOpen_coordBox contDiffOn_boxToSpace injOn_boxToSpace
        (fun q hq => (bijective_fderiv_boxToSpace hq).1) ?_ (hs'mem u)
      convert hlink _ (hs'0 u).ne' (((1 - s' u) * (Real.pi / 2) : ℝ) : ℂ) using 3 with i t
      refine Prod.ext ?_ ?_ <;> simp [hp₀]
      ring
  refine ⟨(ψ₁.trans ψ₂).trans ψ₃, fun i t => ?_⟩
  show ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 _)) = _
  have e0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have e1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have a1 := hψ₁ i t
  simp only [hs, e0, e1, zero_mul, add_zero, one_mul, add_sub_cancel, Complex.ofReal_one,
    Complex.ofReal_zero] at a1
  rw [a1, show (((κ : ℂ) * (c i t).1 + ((-(κ * (Real.pi / 2)) : ℝ) : ℂ), κ * (c i t).2) : ℂ × ℝ) =
    x i t by refine Prod.ext ?_ ?_ <;> simp [hx, hp₀, sub_eq_add_neg]]
  have a2 := hψ₂ i t
  simp only [hΘ0] at a2
  rw [a2, hΘψ.self_of_nhdsSet _ (hxball i t)]
  have a3 := hψ₃ i t
  simp only [hs', e0, e1, zero_mul, add_zero, one_mul, add_sub_cancel, one_smul] at a3
  rw [hA]
  simp only [ContinuousLinearEquiv.symm_apply_apply, hx, smul_smul]
  rw [a3]

end Transfer

/-- **A descending diagram with thin circles is isotopic to a link in symmetric position**, seen
in space through the map of the coordinate box. -/
theorem DescendingDiagram.eventually_exists_liftedLink (D : DescendingDiagram) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (L : LiftedLink) (Lb : Link) (eb : Fin L.numComponents ≃ Fin Lb.numComponents),
        (∀ i t, Lb.curve (eb i) t = boxToSpace (L.curve i t)) ∧
        ∀ (La : Link) (ea : Fin (D.numComponents + D.numSites) ≃ Fin La.numComponents),
          (∀ i t, La.curve (ea i) t = pairPoint (D.combinedCurve ε i t)) → La.IsIsotopic Lb := by
  filter_upwards [D.eventually_exists_fold] with ε hε
  obtain ⟨H₁, H₂, τ, L, e, a, r, b, hH₁, hH₂, h12, hτ, h10, h10', ha, hr, hL⟩ := hε
  have hc : IsLinkCurves fun i => L.curve (e i) := by
    convert (hH₂.2 1 (by simp)).comp_affine (b := b) (Complex.ofReal_ne_zero.2 ha.ne') hr.ne'
      using 3 with i t
    exact hL i t
  obtain ⟨Lb, eb, hLb⟩ := exists_link_of_curves isOpen_coordBox contDiffOn_boxToSpace
    injOn_boxToSpace (fun q hq => (bijective_fderiv_boxToSpace hq).1) hc
    fun i => L.curve_mem_coordBox (e i)
  refine ⟨L, Lb, e.symm.trans eb, fun i t => ?_, fun La ea hLa => ?_⟩
  · have := congrFun (hLb (e.symm i)) t
    simpa using this
  set s : ℝ → ℝ × ℝ × ℂ := fun u => (1 + Real.smoothTransition u * (a - 1),
    1 + Real.smoothTransition u * (r - 1), (Real.smoothTransition u : ℂ) * b)
  have hpos : ∀ q : ℝ, 0 < q → ∀ u, 0 < 1 + Real.smoothTransition u * (q - 1) := fun q hq u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total 1 q with h | h <;> nlinarith
  obtain ⟨ψ₁, hψ₁⟩ := exists_ambientIsotopy_boxCoordinates hH₁
  obtain ⟨ψ₂, hψ₂⟩ := exists_ambientIsotopy_boxCoordinates hH₂
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  obtain ⟨ψ₃, hψ₃⟩ := exists_ambientIsotopy_boxCoordinates
    (H := fun i u t => (((s u).1 : ℂ) * (H₂ i 1 t).1 + (s u).2.2, (s u).2.1 * (H₂ i 1 t).2))
    ⟨fun i => by
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => H₂ i 1 p.2 :=
        (hH₂.1 i).comp (contDiff_const.prodMk contDiff_snd)
      exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (hst.mul contDiff_const))).mul
        (contDiff_fst.comp h2)).add ((Complex.ofRealCLM.contDiff.comp hst).mul
          contDiff_const)).prodMk ((contDiff_const.add (hst.mul contDiff_const)).mul
            (contDiff_snd.comp h2)),
      fun u _ => (hH₂.2 1 (by simp)).comp_affine (Complex.ofReal_ne_zero.2 (hpos a ha u).ne')
        (hpos r hr u).ne'⟩
  obtain ⟨ψ₄, hψ₄⟩ := exists_ambientIsotopy_boxToSpace hc fun i => L.curve_mem_coordBox (e i)
  have hψ : ∀ i t, (((ψ₁.trans ψ₂).trans ψ₃).trans ψ₄).toFun 1 (boxCoordinates (H₁ i 0 t)) =
      Lb.curve (eb i) t := fun i t => by
    show ψ₄.toFun 1 (ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 _))) = _
    rw [hψ₁, h12, hψ₂]
    have a3 := hψ₃ i t
    simp only [s, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero,
      one_mul, Complex.ofReal_zero, Complex.ofReal_one, add_sub_cancel, Prod.mk.eta] at a3
    rw [a3, ← hL i t, hψ₄, hLb]
  -- the parameters of the diagram
  let ρ : Fin D.numComponents ⊕ Fin D.numSites → CircleReparam := Sum.elim
    (fun k => ⟨τ k, (hτ k).1, (hτ k).2.1, (hτ k).2.2⟩)
    (fun _ => ⟨fun t => t + 1 / 2, contDiff_id.add contDiff_const, fun t => by simp,
      fun t => by ring⟩)
  have hρ : ∀ i t, boxCoordinates (H₁ i 0 t) =
      La.curve (ea (finSumFinEquiv i)) ((ρ i).toFun t) := fun i t => by
    rw [hLa, boxCoordinates_eq_pairPoint]
    rcases i with k | j
    · rw [h10, DescendingDiagram.combinedCurve, finSumFinEquiv_apply_left, Fin.addCases_left]
      rfl
    · rw [h10', DescendingDiagram.combinedCurve, finSumFinEquiv_apply_right, Fin.addCases_right]
      rfl
  set Ψ := ((ψ₁.trans ψ₂).trans ψ₃).trans ψ₄
  refine Link.IsIsotopic.symm ⟨eb.symm.trans (finSumFinEquiv.trans ea), Ψ.symm,
    fun j => ρ (eb.symm j), fun j t => ?_⟩
  show Ψ.invFun 1 _ = La.curve (ea (finSumFinEquiv (eb.symm j))) _
  rw [← hρ, ← Ψ.left_inv 1 (boxCoordinates _), hψ, Equiv.apply_symm_apply]

end BranchedCover
