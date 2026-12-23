/-
The skein algebra of the twice-punctured disc is the polynomial algebra in the loops x₁, x₂, y.
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.Peripheral.Leading
import Canon.Lemmas.Skein.RogerYang.Independence.ThreePunctured
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Skein.TwicePuncturedDisc.Generators

/-!
# The skein algebra of the twice-punctured disc

Lê's loops `x₁`, `x₂`, `y` of the twice-punctured disc `D` go around the first hole, around the
second hole and around both.  The first thing that he says about them is that the skein algebra
of `D` is the polynomial algebra in these three elements.  This file proves it, over every
commutative ring and at every unit.

The interior of `D` is a sphere with three punctures.  There every simple closed curve bounds a
disc with at most one puncture, so its class is a multiple of the unit or the class of a small
loop around a puncture; and the products of powers of the classes of the three small loops are
different members of the basis of the skein algebra formed by the multicurves.

## Main results

* `Checks.TwicePuncturedDisc.exists_isPeripheralLoopAround`: the simple closed curves of a sphere
  with three punctures.
* `Checks.TwicePuncturedDisc.exists_mvPolynomial_algEquiv_of_three_punctures`: the skein algebra of
  a sphere with three punctures.
* `Checks.TwicePuncturedDisc.exists_mvPolynomial_algEquiv`: the skein algebra of the
  twice-punctured disc is the polynomial algebra in `x₁`, `x₂`, `y`.
* `Checks.TwicePuncturedDisc.commute`: so it is commutative.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Checks.TwicePuncturedDisc

open Skein Surface

section HalfPlane

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : F → Sbar}

/-- A smooth simple closed curve of a sphere with three punctures bounds a smooth disc or is a
small loop around one of the punctures. -/
theorem exists_isPeripheralLoopAround (o : Manifold.Orientation (𝓡∂ 2) F)
    (oS : Manifold.Orientation (𝓡 2) Sbar) (hS : IsPuncturedSurface ι 0 3) {C : Set F}
    (hC : IsSmoothSimpleClosedCurve C) (hd : ¬ BoundsSmoothDisk C) :
    ∃ v ∈ (range ι)ᶜ, IsPeripheralLoopAround (range ι)ᶜ v (ι '' C) := by
  have hM : IsSmoothMulticurve C :=
    ⟨1, fun _ => C, fun _ => ⟨hC, hd⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      (iUnion_const C).symm⟩
  obtain ⟨c, hc, hper, -, hinj, -, rfl⟩ := hC
  obtain ⟨d, hde, hdC, hsub⟩ := RogerYang.exists_disc_of_loop oS hS (k := fun t => ι (c t))
    (hS.2.1.continuous.comp hc.continuous) (fun t => congrArg ι (hper t))
    (fun s t h => hinj s t (hS.2.1.injective h)) fun s => mem_range_self _
  have hrange : range (fun t => ι (c t)) = ι '' range c := range_comp ι c
  rw [hrange] at hdC
  -- a point of the disc which is a puncture lies in the open disc
  have hopen : ∀ z : Metric.closedBall (0 : ℂ) 1, d z ∉ range ι → ‖(z : ℂ)‖ < 1 := fun z hz =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h =>
      hz (image_subset_range _ _ (hdC.le ⟨z, h, rfl⟩))
  by_cases hv : ∃ z, d z ∉ range ι
  · obtain ⟨z, hz⟩ := hv
    refine ⟨d z, hz, hz, d, hde, hdC, ⟨z, hopen z hz, rfl⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact hsub ⟨⟨w, hopen w hw, rfl⟩, hw⟩ ⟨⟨z, hopen z hz, rfl⟩, hz⟩
  · -- otherwise the curve bounds a disc of the surface
    push Not at hv
    choose f hf using hv
    have hιf : ι ∘ f = d := funext hf
    have hfe : Topology.IsEmbedding f := by
      have h1 : Continuous f := hS.2.1.continuous_iff.2 (hιf ▸ d.continuous)
      exact Topology.IsEmbedding.of_comp h1 hS.2.1.continuous (hιf ▸ hde)
    have hfC : f '' {z | ‖(z : ℂ)‖ = 1} = range c :=
      hS.2.1.injective.image_injective (by rw [← image_comp, hιf, hdC])
    exact absurd (hM.isMulticurve o) (BoundsDisk.not_isMulticurve ⟨f, hfe, hfC⟩)

/-- A linear map which carries a basis to a linearly independent family is injective. -/
theorem injective_of_linearIndependent_comp_basis {R M N κ : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (b : Module.Basis κ R M) (f : M →ₗ[R] N)
    (h : LinearIndependent R (f ∘ b)) : Injective f := by
  have e : f = Finsupp.linearCombination R (f ∘ b) ∘ₗ (b.repr : M →ₗ[R] κ →₀ R) :=
    b.ext fun i => by simp
  rw [e]
  change Injective (Finsupp.linearCombination R (f ∘ b) ∘ b.repr)
  exact Injective.comp h b.repr.injective

/-- **The skein algebra of a sphere with three punctures** is the polynomial algebra in the
classes of the small loops around the punctures: the version for surfaces over the half-plane. -/
theorem exists_mvPolynomial_algEquiv_of_three_punctures (o : Manifold.Orientation (𝓡∂ 2) F)
    (oS : Manifold.Orientation (𝓡 2) Sbar) (hS : IsPuncturedSurface ι 0 3) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) (C : ↥(range ι)ᶜ → Set F)
    (hC : ∀ v, IsSmoothSimpleClosedCurve (C v))
    (hCv : ∀ v : ↥(range ι)ᶜ, IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' C v)) :
    ∃ e : MvPolynomial ↥(range ι)ᶜ R ≃ₐ[R] SkeinAlgebra o R A,
      ∀ v, e (MvPolynomial.X v) = curveClass o R A (C v) := by
  classical
  have : Fintype ↥(range ι)ᶜ := hS.2.2.1.fintype
  have hcen : ∀ v, curveClass o R A (C v) ∈
      Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) := fun v => by
    obtain ⟨γ, hinj, hsm, himm, hint, hγ⟩ := isSmoothSimpleClosedCurve_iff_exists_circle.1 (hC v)
    have h := hCv v
    rw [← hγ] at h ⊢
    exact KCF.curveClass_mem_center_of_isPeripheralLoopAround o A ι hS v.2 γ hinj hsm himm hint h
  let P : ↥(range ι)ᶜ → Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) :=
    fun v => ⟨curveClass o R A (C v), hcen v⟩
  have hP : ∀ v : ↥(range ι)ᶜ, ∃ D : Set F, IsSmoothSimpleClosedCurve D ∧
      IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' D) ∧
      (P v : SkeinModule (thickenedOrientation o) R A) = curveClass o R A D :=
    fun v => ⟨C v, hC v, hCv v, rfl⟩
  have hgs : (range ι)ᶜ.Nonempty → ¬ (0 = 0 ∧ 3 ≤ 2) := fun _ h => absurd h.2 (by norm_num)
  let ψ : MvPolynomial ↥(range ι)ᶜ R →ₐ[R] SkeinAlgebra o R A :=
    (Subalgebra.center R (SkeinAlgebra o R A)).val.comp (MvPolynomial.aeval P)
  have hψX : ∀ v, ψ (MvPolynomial.X v) = curveClass o R A (C v) := fun v => by
    simp only [ψ, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  have hψm : ∀ a : ↥(range ι)ᶜ →₀ ℕ, ψ (MvPolynomial.monomial a 1) =
      ((∏ v, P v ^ a v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
        SkeinModule (thickenedOrientation o) R A) := fun a => by
    simp only [ψ, AlgHom.comp_apply, MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_fintype _ _ fun v => pow_zero _]
    rfl
  obtain ⟨w₀, hw₀⟩ := ThreadedDiagram.exists_n_eq_zero F
  have hone : ∀ j : Fin w₀.n → ℕ, w₀.monomialOf o R A j = 1 := fun j => by
    rw [show j = 0 from funext fun i => (Fin.cast hw₀ i).elim0, ThreadedDiagram.monomialOf_zero]
  have hcol : ∀ i, 1 ≤ w₀.colour i := fun i => (Fin.cast hw₀ i).elim0
  obtain ⟨b, hb⟩ := ThreadedDiagram.exists_basis_monomial o R A
  have hex : ∀ a : ↥(range ι)ᶜ →₀ ℕ, ∃ q, b q = ψ (MvPolynomial.monomial a 1) := fun a => by
    obtain ⟨w, hw, hm, -⟩ := ThreadedDiagram.exists_monomial_eq_monomialOf_mul_peripheral o R A hS
      hgs P hP w₀ 0 a
    exact ⟨Quot.mk _ ⟨w, hw⟩, by rw [hb, hm, hone, one_mul, hψm]⟩
  choose q hq using hex
  have hqinj : Injective q := fun a a' h => by
    obtain ⟨N, hN⟩ : ∃ N, ∀ v, a v < N ∧ a' v < N :=
      ⟨∑ v, (a v + a' v) + 1, fun v => by
        have := Finset.single_le_sum (f := fun v => a v + a' v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
        omega⟩
    have hN0 : 0 < N := by
      obtain ⟨v⟩ : Nonempty ↥(range ι)ᶜ := by
        have : (range ι)ᶜ.Nonempty := by
          rw [← ncard_pos hS.2.2.1, hS.2.2.2]
          norm_num
        exact this.to_subtype
      exact (Nat.zero_le _).trans_lt (hN v).1
    have h1 := (ThreadedDiagram.isotopicB_and_eq_of_monomialOf_mul_peripheral_eq o R A hS hgs P hP
      hN0 hcol hcol (fun v => ⟨a v, (hN v).1⟩) (fun v => ⟨a' v, (hN v).2⟩) (by
        rw [hone, one_mul, one_mul]
        simp only
        rw [← hψm, ← hψm, ← hq, ← hq, h])).2
    ext v
    exact congrArg Fin.val (congrFun h1 v)
  have hinj : Injective ψ := by
    refine injective_of_linearIndependent_comp_basis (MvPolynomial.basisMonomials _ R)
      ψ.toLinearMap ?_
    have e : ψ.toLinearMap ∘ MvPolynomial.basisMonomials ↥(range ι)ᶜ R = b ∘ q := funext fun a => by
      rw [comp_apply, comp_apply, hq, MvPolynomial.coe_basisMonomials]
      rfl
    rw [e]
    exact b.linearIndependent.comp q hqinj
  have hsurj : Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff,
      ← adjoin_curveClass_isSmoothSimpleClosedCurve_eq_top o R A]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨D, hD, rfl⟩
    by_cases hd : BoundsSmoothDisk D
    · rw [curveClass_of_boundsSmoothDisk o R A hd]
      exact neg_mem (Subalgebra.smul_mem _ (one_mem _) _)
    · obtain ⟨v, hv, hDv⟩ := exists_isPeripheralLoopAround o oS hS hD hd
      refine ⟨MvPolynomial.X ⟨v, hv⟩, (hψX _).trans ?_⟩
      exact KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o R A hS
        (hC ⟨v, hv⟩) hD (hCv ⟨v, hv⟩) hDv
  exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, hψX⟩

end HalfPlane

/-! ### The twice-punctured disc -/

section Disc

open Skein.TwicePuncturedDisc

/-- The interior of the twice-punctured disc is the open disc of radius `4` without the two closed
discs of radius `1`. -/
theorem mem_interior_twicePuncturedDisc_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Opens.interior twicePuncturedDisc ↔
      ‖p‖ < 4 ∧ 1 < dist p !₂[-2, 0] ∧ 1 < dist p !₂[2, 0] := by
  have hset : twicePuncturedDisc = Metric.closedBall 0 4 ∩
      ((Metric.ball !₂[-2, 0] 1)ᶜ ∩ (Metric.ball !₂[2, 0] 1)ᶜ) := by
    ext q
    simp [twicePuncturedDisc]
  change p ∈ interior twicePuncturedDisc ↔ _
  rw [hset, interior_inter, interior_inter, interior_closedBall _ (by norm_num), interior_compl,
    interior_compl, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  simp

/-- The interior of the twice-punctured disc is a sphere with three punctures. -/
theorem isOfType_interior_twicePuncturedDisc :
    IsOfType (Opens.interior twicePuncturedDisc) 0 0 3 := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hdist : ∀ z w : ℂ, dist (e z) (e w) = 2 * dist z w := fun z w => by
    change dist (Complex.orthonormalBasisOneI.repr (2 * z))
      (Complex.orthonormalBasisOneI.repr (2 * w)) = _
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
      Complex.norm_ofNat]
  have h0 : e 0 = 0 := by simp [e]
  have hre : ∀ a : ℝ, e a = !₂[2 * a, 0] := fun a => by
    ext i
    fin_cases i <;> simp [e]
  have himg : e '' PantsModel.pants.inner =
      (Opens.interior twicePuncturedDisc : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    obtain ⟨z, rfl⟩ := e.surjective p
    have h1 := hdist z 0
    have h2 := hdist z ((-1 : ℝ) : ℂ)
    have h3 := hdist z ((1 : ℝ) : ℂ)
    rw [h0, dist_zero_right, dist_zero_right] at h1
    rw [hre] at h2 h3
    norm_num at h2 h3
    rw [e.injective.mem_set_image, SetLike.mem_coe, mem_interior_twicePuncturedDisc_iff, h1, h2, h3,
      PantsModel.inner_eq]
    simp [Planar.openHoledDisc, Planar.pantsHoles]
    grind
  have hval : Subtype.val '' (PantsModel.lift '' PantsModel.pants.inner) =
      PantsModel.pants.inner := by
    rw [PantsModel.lift_image PantsModel.pants.inner_subset_carrier, Subtype.image_preimage_coe]
    exact inter_eq_right.2 PantsModel.pants.inner_subset_carrier
  exact PantsModel.isOfType_pantsInterior.of_homeomorph
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hval).trans
      ((e.image _).trans (Homeomorph.setCongr himg))))

/-- A surface of type `(0, 0, p)` is the unit sphere with `p` points removed. -/
theorem exists_isPuncturedSurface_sphere {S : Type*} [TopologicalSpace S] {p : ℕ}
    (h : IsOfType S 0 0 p) :
    ∃ ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsPuncturedSurface ι 0 p := by
  obtain ⟨ι, h1, h2, h3, h4⟩ := h.exists_isPuncturedSurface
  let e : standard 0 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr standard_zero_eq_sphere
  have hr : (range (e ∘ ι))ᶜ = e '' (range ι)ᶜ := by
    rw [range_comp, image_compl_eq e.bijective]
  exact ⟨e ∘ ι, h1.of_homeomorph e, e.isOpenEmbedding.comp h2, hr ▸ h3.image _,
    by rw [hr, ncard_image_of_injective _ e.injective, h4]⟩

end Disc

/-! ### The loops `x₁`, `x₂`, `y` -/

section Loops

open Skein.TwicePuncturedDisc

/-- The circle of the plane under the loop `x₁`, `x₂` or `y`. -/
def planeCircle (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[![-2, 2, 0] i + ![5 / 4, 5 / 4, 15 / 4] i * Real.cos (2 * Real.pi * t),
    ![5 / 4, 5 / 4, 15 / 4] i * Real.sin (2 * Real.pi * t)]

/-- The circle of the twice-punctured disc under the loop `x₁`, `x₂` or `y`. -/
def loopCircle (i : Fin 3) (t : ℝ) : Opens.interior twicePuncturedDisc := toDisc (planeCircle i t)

/-- The circles lie in the interior of the twice-punctured disc. -/
theorem planeCircle_mem (i : Fin 3) (t : ℝ) :
    planeCircle i t ∈ Opens.interior twicePuncturedDisc := by
  fin_cases i
  · exact circle_neg_two_mem_interior_twicePuncturedDisc _
  · exact circle_two_mem_interior_twicePuncturedDisc _
  · have h := circle_zero_mem_interior_twicePuncturedDisc (2 * Real.pi * t)
    simpa [planeCircle] using h

/-- Each of the three loops is the vertical band over its circle. -/
theorem loop_eq_verticalBand (i : Fin 3) :
    ![firstLoop, secondLoop, outerLoop] i = verticalBand (loopCircle i) (fun _ => 0) (1 / 4) := by
  fin_cases i
  · rfl
  · rfl
  · have h : (fun t => toDisc !₂[15 / 4 * Real.cos (angle t), 15 / 4 * Real.sin (angle t)]) =
        loopCircle 2 := funext fun t => by simp [loopCircle, planeCircle, angle]
    exact congrArg (fun c => verticalBand c (fun _ => 0) (1 / 4)) h

/-- The circle of the disc, read in the plane. -/
theorem coe_loopCircle (i : Fin 3) :
    (fun t => (loopCircle i t : EuclideanSpace ℝ (Fin 2))) = planeCircle i :=
  funext fun t => coe_toDisc (planeCircle_mem i t)

/-- The circles are smooth. -/
theorem contMDiff_loopCircle (i : Fin 3) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (loopCircle i) :=
  contMDiff_of_contDiff_coe (by
    rw [coe_loopCircle]
    exact contDiff_euclidean_two (by fun_prop) (by fun_prop))

/-- The circles are closed curves of period `1`. -/
theorem periodic_loopCircle (i : Fin 3) : Periodic (loopCircle i) 1 := fun t => by
  simp only [loopCircle, planeCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The radii are not zero. -/
theorem radius_ne_zero (i : Fin 3) : (![5 / 4, 5 / 4, 15 / 4] i : ℝ) ≠ 0 := by
  fin_cases i <;> norm_num

/-- The circles are regular curves. -/
theorem mfderiv_loopCircle_ne_zero (i : Fin 3) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopCircle i) t ≠ 0 := by
  have hr := radius_ne_zero i
  refine mfderiv_ne_zero_of_hasDerivAt_coe
    ((contMDiff_loopCircle i).mdifferentiableAt (by simp)) (by
      rw [coe_loopCircle]
      exact hasDerivAt_euclidean_two
        (((hasDerivAt_two_pi_mul t).cos.const_mul (![5 / 4, 5 / 4, 15 / 4] i)).const_add _)
        ((hasDerivAt_two_pi_mul t).sin.const_mul _)) fun h0 => ?_
  have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left hr)).resolve_right hpi
    linarith
  have hc : Real.cos (2 * Real.pi * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left hr)).resolve_right hpi
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- The circles are simple. -/
theorem loopCircle_eq_imp (i : Fin 3) (t t' : ℝ) (h : loopCircle i t = loopCircle i t') :
    ∃ k : ℤ, t' = t + k := by
  have h1 := toDisc_injOn (planeCircle_mem i t) (planeCircle_mem i t') h
  rw [planeCircle, planeCircle, euclidean_two_eq_iff] at h1
  exact exists_int_eq_add_of_cos_eq_of_sin_eq
    (mul_left_cancel₀ (radius_ne_zero i) (by linarith [h1.1]))
    (mul_left_cancel₀ (radius_ne_zero i) h1.2)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The generators are the classes of the three circles. -/
theorem generator_eq_curveClass (i : Fin 3) :
    generator R A i = curveClass orientation R A (range (loopCircle i)) := by
  have hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      ![firstLoop, secondLoop, outerLoop] i :=
    IsBandFamily.fin_three isBandFamily_firstLoop isBandFamily_secondLoop isBandFamily_outerLoop i
  rw [show generator R A i = _ from (thread_X (thickenedOrientation orientation) A hb _ rfl).symm,
    loop_eq_verticalBand]
  exact (thread_verticalBand_const orientation A (contMDiff_loopCircle i) (periodic_loopCircle i)
    (mfderiv_loopCircle_ne_zero i) (loopCircle_eq_imp i)
    (fun _ => BoundarylessManifold.isInteriorPoint) 0 (by norm_num) Polynomial.X).trans
      (Polynomial.aeval_X _)

variable {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace (EuclideanHalfSpace 2) F₀]
  [IsManifold (𝓡∂ 2) ∞ F₀] [T2Space F₀] {o₀ : Manifold.Orientation (𝓡∂ 2) F₀}
  (Φ : Opens.interior twicePuncturedDisc ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ F₀) (hΦ : orientation.Preserves o₀ Φ)

/-- A diffeomorphism of the disc with a surface carries the generators to the classes of the
images of the circles. -/
theorem mapAlgEquiv_generator (i : Fin 3) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ (generator R A i) =
      curveClass o₀ R A (Φ '' range (loopCircle i)) := by
  obtain ⟨-, hK⟩ := isBandFamily_verticalBand_standard (contMDiff_loopCircle i)
    (periodic_loopCircle i) (mfderiv_loopCircle_ne_zero i) (loopCircle_eq_imp i)
    fun _ => BoundarylessManifold.isInteriorPoint
  rw [generator_eq_curveClass]
  refine SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ
    (L := FramedLink.ofSet ((𝓡 2).prod 𝓘(ℝ, ℝ)) (range (loopCircle i) ×ˢ Icc (-1 : ℝ) 1)) ?_
  rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => loopCircle i) 0 one_pos,
    iUnion_const, zero_sub, zero_add]

/-- The images of the circles are smooth simple closed curves. -/
theorem isSmoothSimpleClosedCurve_image_loopCircle [BoundarylessManifold (𝓡∂ 2) F₀] (i : Fin 3) :
    IsSmoothSimpleClosedCurve (Φ '' range (loopCircle i)) := by
  refine ⟨Φ ∘ loopCircle i, Φ.contMDiff.comp (contMDiff_loopCircle i),
    fun t => congrArg Φ (periodic_loopCircle i t), fun t => ?_,
    fun t t' h => loopCircle_eq_imp i t t' (Φ.injective h),
    fun _ => BoundarylessManifold.isInteriorPoint, range_comp _ _⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [mfderiv_comp t ((Φ.contMDiff _).mdifferentiableAt hn)
    ((contMDiff_loopCircle i t).mdifferentiableAt hn)]
  rw [ContinuousLinearMap.coe_comp]
  refine Injective.comp ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).injective ?_
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopCircle i) t
  refine (injective_iff_map_eq_zero D).2 fun x hx => by_contra fun hx0 =>
    mfderiv_loopCircle_ne_zero i t ?_
  refine ContinuousLinearMap.ext_ring (R₁ := ℝ) (f := D) (g := 0) ?_
  have h1 : D (x⁻¹ • x) = 0 := by rw [map_smul, hx, smul_zero]
  rwa [smul_eq_mul, inv_mul_cancel₀ hx0] at h1

include hΦ in
/-- The images of the three circles in a surface presented as a sphere without three points are
small loops around the three punctures. -/
theorem exists_puncture_equiv [BoundarylessManifold (𝓡∂ 2) F₀] {Sbar : Type*}
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {ι : F₀ → Sbar}
    (oS : Manifold.Orientation (𝓡 2) Sbar) (hS : IsPuncturedSurface ι 0 3) :
    ∃ κ : Fin 3 ≃ ↥(range ι)ᶜ, ∀ i,
      IsPeripheralLoopAround (range ι)ᶜ (κ i : Sbar) (ι '' (Φ '' range (loopCircle i))) := by
  -- the skein algebra over `ℤ / 3` at `-1`, with the two winding characters
  have hA : (((-1 : (ZMod 3)ˣ) : ZMod 3)) + (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
    decide
  have hv1 : ∀ i, windingChar (ZMod 3) (-1) (a := -2) (Or.inr rfl) hA (generator (ZMod 3) (-1) i) =
      ![-1, 1, -1] i := fun i => by
    fin_cases i
    exacts [(windingChar_firstLoop _ _ hA rfl).1, (windingChar_secondLoop _ _ hA rfl).1,
      (windingChar_outerLoop _ _ hA rfl).1]
  have hv2 : ∀ i, windingChar (ZMod 3) (-1) (a := 2) (Or.inl rfl) hA (generator (ZMod 3) (-1) i) =
      ![1, -1, -1] i := fun i => by
    fin_cases i
    exacts [(windingChar_firstLoop _ _ hA rfl).2, (windingChar_secondLoop _ _ hA rfl).2,
      (windingChar_outerLoop _ _ hA rfl).2]
  have hC := isSmoothSimpleClosedCurve_image_loopCircle Φ
  have hcl := mapAlgEquiv_generator (ZMod 3) (-1) Φ hΦ
  -- none of the circles bounds a disc
  have hd : ∀ i, ¬ BoundsSmoothDisk (Φ '' range (loopCircle i)) := fun i h => by
    have h1 := curveClass_of_boundsSmoothDisk o₀ (ZMod 3) (-1) h
    rw [← hcl, show (1 : SkeinModule (thickenedOrientation o₀) (ZMod 3) (-1)) =
      SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ 1 from (map_one _).symm, ← map_smul,
      ← map_neg] at h1
    have h2 := (SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective h1
    have e1 := hv1 i
    have e2 := hv2 i
    rw [h2, map_neg, map_smul, map_one] at e1 e2
    clear h h1 h2
    revert i
    decide
  choose v hv hCv using fun i =>
    exists_isPeripheralLoopAround o₀ oS hS (hC i) (hd i)
  have hinj : Injective fun i => (⟨v i, hv i⟩ : ↥(range ι)ᶜ) := fun i j hij => by
    have hij' : v i = v j := congrArg Subtype.val hij
    have h1 := KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o₀ (ZMod 3)
      (-1) hS (hC i) (hC j) (hCv i) (hij' ▸ hCv j)
    rw [← hcl, ← hcl] at h1
    have h2 := (SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective h1
    have e1 := (hv1 i).symm.trans ((congrArg _ h2).trans (hv1 j))
    have e2 := (hv2 i).symm.trans ((congrArg _ h2).trans (hv2 j))
    clear hij hij' h1 h2
    revert i j
    decide
  have : Fintype ↥(range ι)ᶜ := hS.2.2.1.fintype
  have hcard : Fintype.card (Fin 3) = Fintype.card ↥(range ι)ᶜ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hS.2.2.2]
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩), hCv⟩

end Loops

open Skein.TwicePuncturedDisc in
/-- **The skein algebra of the twice-punctured disc** is the polynomial algebra in the loops `x₁`,
`x₂` and `y`, over every commutative ring and at every unit. -/
theorem exists_mvPolynomial_algEquiv (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A,
      ∀ i, e (MvPolynomial.X i) = generator R A i := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h1 : Subsingleton (MvPolynomial (Fin 3) R) := Module.subsingleton R _
    have h2 : Subsingleton (SkeinAlgebra orientation R A) := Module.subsingleton R _
    exact ⟨{ toFun := 0, invFun := 0, left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => (mul_zero _).symm,
             map_add' := fun _ _ => (add_zero _).symm,
             commutes' := fun _ => Subsingleton.elim _ _ },
      fun _ => Subsingleton.elim _ _⟩
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ :=
    exists_halfSpace_model orientation isOfType_interior_twicePuncturedDisc
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨ι, hι⟩ := exists_isPuncturedSurface_sphere hF₀
  obtain ⟨κ, hκ⟩ := exists_puncture_equiv Φ hΦ (Manifold.sphereOrientation 2) hι
  obtain ⟨e, he⟩ := exists_mvPolynomial_algEquiv_of_three_punctures o₀
    (Manifold.sphereOrientation 2) hι R A (fun v => Φ '' range (loopCircle (κ.symm v)))
    (fun v => isSmoothSimpleClosedCurve_image_loopCircle Φ _) fun v => by
      have h := hκ (κ.symm v)
      rwa [κ.apply_symm_apply] at h
  refine ⟨((MvPolynomial.renameEquiv R κ).trans e).trans
    (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).symm, fun i => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, he, κ.symm_apply_apply, ← mapAlgEquiv_generator R A Φ hΦ,
    AlgEquiv.symm_apply_apply]

/-- The skein algebra of the twice-punctured disc is commutative. -/
theorem commute (R : Type*) [CommRing R] (A : Rˣ)
    (x y : SkeinAlgebra Skein.TwicePuncturedDisc.orientation R A) : Commute x y := by
  obtain ⟨e, -⟩ := exists_mvPolynomial_algEquiv R A
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  exact (Commute.all p q).map e

end Checks.TwicePuncturedDisc
