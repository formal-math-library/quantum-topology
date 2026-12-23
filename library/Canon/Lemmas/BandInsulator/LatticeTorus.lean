import Canon.AltlandZirnbauer.BandInsulator
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The Brillouin torus of a lattice as a torus of angles

The characters of the translations of a lattice symmetry are a compact Hausdorff space
homeomorphic to the unit torus, their evaluations have dense span among the continuous functions,
and the Fourier coefficients of a continuous function are the coordinates in an orthonormal basis
of `L²` of the torus.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.torusEquiv`: the homeomorphism with the unit torus.
* `AltlandZirnbauer.LatticeSymmetry.charFun`: the evaluation at a translation.
* `AltlandZirnbauer.LatticeSymmetry.dense_span_charFun`: evaluations have dense span.
* `AltlandZirnbauer.LatticeSymmetry.coefficients`: the sequence of Fourier coefficients.
* `AltlandZirnbauer.LatticeSymmetry.fourierCoefficient_apply`: the link with vector-valued
  coefficients.
* `AltlandZirnbauer.LatticeSymmetry.coefficients_twistFun`: how the symmetries act on coefficients.
-/

noncomputable section

open MeasureTheory KTheory
open scoped InnerProductSpace

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- The coordinates of a translation in the given basis. -/
def coord : σ.translations ≃ (Fin d → ℤ) :=
  σ.basis.symm.toEquiv.trans Multiplicative.toAdd

/-- The translations of the basis. -/
def basisVector (j : Fin d) : σ.translations :=
  σ.basis (Multiplicative.ofAdd (Pi.single j 1))

theorem coord_one : σ.coord 1 = 0 := by
  simp [coord]

theorem coord_mul (m n : σ.translations) : σ.coord (m * n) = σ.coord m + σ.coord n := by
  simp [coord]

theorem coord_basisVector (j : Fin d) : σ.coord (σ.basisVector j) = Pi.single j 1 := by
  simp [coord, basisVector]

/-- Every translation is a product of powers of the basis. -/
theorem prod_basisVector_zpow (n : σ.translations) :
    σ.basis (∏ j, Multiplicative.ofAdd (Pi.single j 1) ^ σ.coord n j) = n := by
  have h : ∏ j, Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin d → ℤ) ^ σ.coord n j =
      σ.basis.symm n := by
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_prod]
    simp only [toAdd_zpow, toAdd_ofAdd]
    funext i
    simp [Finset.sum_apply, Pi.single_apply, coord]
  rw [h, MulEquiv.apply_symm_apply]

/-- A product of powers of points of the circle, read in `ℂ`. -/
theorem coe_prod_zpow {ι : Type*} [Fintype ι] (f : ι → Circle) (k : ι → ℤ) :
    ((∏ j, f j ^ k j : Circle) : ℂ) = ∏ j, (f j : ℂ) ^ k j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- The character with given angles. -/
def ofPoint (x : UnitAddTorus (Fin d)) : σ.Torus :=
  ({ toFun := fun n => ∏ j, AddCircle.toCircle (x j) ^ σ.coord n j
     map_one' := by simp [coord_one]
     map_mul' := fun m n => by
       simp [coord_mul, zpow_add, Finset.prod_mul_distrib] } : σ.translations →* Circle)

theorem ofPoint_apply (x : UnitAddTorus (Fin d)) (n : σ.translations) :
    σ.ofPoint x n = ∏ j, AddCircle.toCircle (x j) ^ σ.coord n j := rfl

theorem continuous_ofPoint : Continuous σ.ofPoint :=
  continuous_induced_rng.2 <| continuous_pi fun n =>
    show Continuous fun x : UnitAddTorus (Fin d) => ∏ j, AddCircle.toCircle (x j) ^ σ.coord n j from
      continuous_finsetProd _ fun j _ =>
        (AddCircle.continuous_toCircle.comp (continuous_apply j)).zpow _

theorem ofPoint_basisVector (x : UnitAddTorus (Fin d)) (j : Fin d) :
    σ.ofPoint x (σ.basisVector j) = AddCircle.toCircle (x j) := by
  rw [ofPoint_apply, coord_basisVector,
    Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp

theorem ofPoint_bijective : Function.Bijective σ.ofPoint := by
  refine ⟨fun x y h => funext fun j => AddCircle.injective_toCircle one_ne_zero ?_, fun χ => ?_⟩
  · rw [← σ.ofPoint_basisVector, ← σ.ofPoint_basisVector, h]
  · refine ⟨fun j => (AddCircle.homeomorphCircle one_ne_zero).symm (χ (σ.basisVector j)),
      DFunLike.ext _ _ fun n => ?_⟩
    have h : ∀ j, AddCircle.toCircle ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
        (χ (σ.basisVector j))) = χ (σ.basisVector j) := fun j => by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    let f : Multiplicative (Fin d → ℤ) →* Circle :=
      MonoidHom.comp (χ : σ.translations →* Circle) σ.basis.toMonoidHom
    simp only [ofPoint_apply, h]
    calc ∏ j, χ (σ.basisVector j) ^ σ.coord n j
        = ∏ j, f (Multiplicative.ofAdd (Pi.single j 1)) ^ σ.coord n j := rfl
      _ = f (∏ j, Multiplicative.ofAdd (Pi.single j 1) ^ σ.coord n j) := by
          simp only [map_prod, map_zpow]
      _ = χ n := congrArg χ (σ.prod_basisVector_zpow n)

/-- Characters are separated by their values. -/
instance : T2Space σ.Torus :=
  T2Space.of_injective_continuous (f := fun χ : σ.Torus => (χ : σ.translations → Circle))
    DFunLike.coe_injective continuous_induced_dom

/-- The Brillouin torus of a lattice is compact. -/
instance : CompactSpace σ.Torus :=
  ⟨by simpa [σ.ofPoint_bijective.2.range_eq] using isCompact_range σ.continuous_ofPoint⟩

/-- The Brillouin torus is the unit torus, through the angles at the basis. -/
def torusEquiv : UnitAddTorus (Fin d) ≃ₜ σ.Torus :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σ.ofPoint σ.ofPoint_bijective)
    σ.continuous_ofPoint

theorem torusEquiv_apply (x : UnitAddTorus (Fin d)) : σ.torusEquiv x = σ.ofPoint x := rfl

/-- The angles of a character given by angles. -/
theorem ofAngles_eq_torusEquiv (k : Fin d → ℝ) :
    BrillouinTorus.ofAngles σ.basis k = σ.torusEquiv fun j => (k j : UnitAddCircle) := by
  refine DFunLike.ext _ _ fun n => Circle.ext ?_
  rw [torusEquiv_apply, ofPoint_apply, coe_prod_zpow]
  show (Circle.exp (2 * Real.pi * ∑ j, k j * (σ.coord n j : ℝ)) : ℂ) = _
  simp only [AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  ring

/-- The evaluation of characters at a translation. -/
def charFun (n : σ.translations) : C(σ.Torus, ℂ) :=
  ⟨fun χ => (χ n : ℂ), continuous_subtype_val.comp (BrillouinTorus.eval n).continuous⟩

theorem charFun_apply (n : σ.translations) (χ : σ.Torus) : σ.charFun n χ = (χ n : ℂ) := rfl

theorem charFun_mul (m n : σ.translations) : σ.charFun (m * n) = σ.charFun m * σ.charFun n :=
  ContinuousMap.ext fun χ => by
    have h : χ (m * n) = χ m * χ n := MonoidHom.map_mul (χ : σ.translations →* Circle) m n
    simp [charFun_apply, h]

/-- Functions on the Brillouin torus as functions of the angles. -/
def pull : C(σ.Torus, ℂ) →⋆ₐ[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨σ.torusEquiv, σ.torusEquiv.continuous⟩

theorem pull_apply (w : C(σ.Torus, ℂ)) (x : UnitAddTorus (Fin d)) :
    σ.pull w x = w (σ.torusEquiv x) := rfl

theorem pull_injective : Function.Injective σ.pull := fun w w' h =>
  ContinuousMap.ext fun χ => by
    simpa [pull_apply] using DFunLike.congr_fun h (σ.torusEquiv.symm χ)

theorem continuous_pull : Continuous σ.pull :=
  ContinuousMap.continuous_precomp _

/-- `pull` as a continuous linear map. -/
def pullL : C(σ.Torus, ℂ) →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  ⟨σ.pull.toAlgHom.toLinearMap, σ.continuous_pull⟩

theorem pull_charFun (n : σ.translations) :
    σ.pull (σ.charFun n) = UnitAddTorus.mFourier (σ.coord n) := by
  ext x
  rw [pull_apply, charFun_apply, torusEquiv_apply, ofPoint_apply, coe_prod_zpow]
  simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_zsmul]

/-- Evaluations at translations have dense span among the continuous functions. -/
theorem dense_span_charFun :
    Dense (Submodule.span ℂ (Set.range σ.charFun) : Set C(σ.Torus, ℂ)) := by
  have hd : Dense (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) :
      Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact UnitAddTorus.span_mFourier_closure_eq_top
  let P : C(UnitAddTorus (Fin d), ℂ) →⋆ₐ[ℂ] C(σ.Torus, ℂ) :=
    ContinuousMap.compStarAlgHom' ℂ ℂ ⟨σ.torusEquiv.symm, σ.torusEquiv.symm.continuous⟩
  have hP : ∀ w, P (σ.pull w) = w := fun w => ContinuousMap.ext fun χ =>
    congrArg w (σ.torusEquiv.apply_symm_apply χ)
  have hs : Function.Surjective P := fun w => ⟨_, hP w⟩
  refine (hs.denseRange.dense_image (ContinuousMap.continuous_precomp _) hd).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction (p := fun f _ => P f ∈ Submodule.span ℂ (Set.range σ.charFun))
    ?_ (by simp) (fun f g _ _ hf hg => by simpa using add_mem hf hg)
    (fun c f _ hf => by simpa using Submodule.smul_mem _ c hf) hf
  rintro _ ⟨k, rfl⟩
  refine Submodule.subset_span ⟨σ.coord.symm k, ?_⟩
  rw [← hP (σ.charFun _), pull_charFun, Equiv.apply_symm_apply]

/-- The monomials as an orthonormal basis of `L²` of the torus indexed by the translations. -/
def torusBasis :
    HilbertBasis σ.translations ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  HilbertBasis.mk (v := UnitAddTorus.mFourierLp 2 ∘ σ.coord)
    (UnitAddTorus.orthonormal_mFourier.comp _ σ.coord.injective)
    (by rw [σ.coord.surjective.range_comp]
        exact (UnitAddTorus.span_mFourierLp_closure_eq_top (by simp)).ge)

/-- The Fourier coefficients of a continuous function on the Brillouin torus. -/
def coefficients : C(σ.Torus, ℂ) →L[ℂ] lp (fun _ : σ.translations => ℂ) 2 :=
  σ.torusBasis.repr.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousMap.toLp 2 volume ℂ).comp σ.pullL)

theorem coefficients_apply (w : C(σ.Torus, ℂ)) :
    σ.coefficients w = σ.torusBasis.repr (ContinuousMap.toLp 2 volume ℂ (σ.pull w)) := by
  unfold coefficients
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem coefficients_injective : Function.Injective σ.coefficients := by
  intro v w h
  rw [coefficients_apply, coefficients_apply] at h
  exact σ.pull_injective (ContinuousMap.toLp_injective volume (σ.torusBasis.repr.injective h))

open Classical in
theorem coefficients_charFun (n : σ.translations) :
    σ.coefficients (σ.charFun n) = lp.single 2 n (1 : ℂ) := by
  rw [coefficients_apply, pull_charFun, ← σ.torusBasis.repr_self n, torusBasis,
    HilbertBasis.coe_mk]
  rfl

theorem coefficients_apply_apply (w : C(σ.Torus, ℂ)) (n : σ.translations) :
    (σ.coefficients w : σ.translations → ℂ) n =
      ∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-σ.coord n) x * w (σ.torusEquiv x) := by
  rw [coefficients_apply, HilbertBasis.repr_apply_apply, torusBasis, HilbertBasis.coe_mk,
    Function.comp_apply, UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull_apply, ← UnitAddTorus.mFourier_neg]
  ring

/-- A component of the Fourier coefficient of a continuous vector-valued function is the
coefficient of the component. -/
theorem fourierCoefficient_apply {m : ℕ} (F : C(σ.Torus, EuclideanSpace ℂ (Fin m)))
    (w : C(σ.Torus, ℂ)) (i : Fin m) (hw : ∀ χ, w χ = F χ i) (n : σ.translations) :
    σ.fourierCoefficient F n i = (σ.coefficients w : σ.translations → ℂ) n := by
  have hs : (Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) 1) =
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} := by
    ext x; simp
  have hF : Continuous fun k : Fin d → ℝ => σ.torusEquiv fun j => (k j : UnitAddCircle) :=
    σ.torusEquiv.continuous.comp
      (continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j))
  simp only [fourierCoefficient, ofAngles_eq_torusEquiv]
  show EuclideanSpace.proj (𝕜 := ℂ) i (∫ k in Set.Icc (0 : Fin d → ℝ) 1, _) = _
  rw [← ContinuousLinearMap.integral_comp_comm]
  · rw [coefficients_apply_apply,
      UnitAddTorus.integral_preimage
        (fun x => UnitAddTorus.mFourier (-σ.coord n) x * w (σ.torusEquiv x)) 0, ← hs]
    refine Eq.trans ?_ (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm
    refine setIntegral_congr_fun measurableSet_Icc fun k _ => ?_
    have h : ((σ.torusEquiv (fun j => (k j : UnitAddCircle)) n : Circle) : ℂ) =
        UnitAddTorus.mFourier (σ.coord n) (fun j => (k j : UnitAddCircle)) := by
      rw [← pull_charFun, pull_apply, charFun_apply]
    simp [Circle.coe_inv_eq_conj, -Circle.coe_inv, h, hw, UnitAddTorus.mFourier_neg]
  · refine Continuous.integrableOn_Icc ?_
    exact ((continuous_subtype_val.comp ((BrillouinTorus.eval n).continuous.comp hF).inv)).smul
      (F.continuous.comp hF)

/-- A continuous function moved by an element: conjugated by its sign and composed with the
inverse of its action. -/
def twistFun (g : σ.sym) (w : C(σ.Torus, ℂ)) : C(σ.Torus, ℂ) where
  toFun χ := signConj (σ.antiunitary g) (w (σ.momentumAct g⁻¹ χ))
  continuous_toFun := by
    have h : Continuous (signConj (σ.antiunitary g)) := by
      unfold signConj
      split
      · exact continuous_id
      · exact Complex.continuous_conj
    exact h.comp (w.continuous.comp (σ.momentumAct g⁻¹).continuous)

theorem twistFun_apply (g : σ.sym) (w : C(σ.Torus, ℂ)) (χ : σ.Torus) :
    σ.twistFun g w χ = signConj (σ.antiunitary g) (w (σ.momentumAct g⁻¹ χ)) := rfl

theorem conjTranslation_conjTranslation (g h : σ.sym) (n : σ.translations) :
    σ.conjTranslation g (σ.conjTranslation h n) = σ.conjTranslation (g * h) n :=
  Subtype.ext (by simp [conjTranslation, mul_assoc])

theorem conjTranslation_one (n : σ.translations) : σ.conjTranslation 1 n = n :=
  Subtype.ext (by simp [conjTranslation])

/-- Twisting the evaluation at a translation gives the evaluation at its conjugate. -/
theorem twistFun_charFun (g : σ.sym) (n : σ.translations) :
    σ.twistFun g (σ.charFun n) = σ.charFun (σ.conjTranslation g n) := by
  ext χ
  simp only [twistFun_apply, charFun_apply, momentumAct_apply, map_inv, Int.units_inv_eq_self,
    inv_inv]
  rcases Int.units_eq_one_or (σ.antiunitary g) with h | h <;>
    simp [h, signConj, signAct, Circle.coe_inv_eq_conj, -Circle.coe_inv]

/-- The coefficients of a twisted function are the conjugated coefficients at the conjugated
translations. -/
theorem coefficients_twistFun (g : σ.sym) (w : C(σ.Torus, ℂ)) (l : σ.translations) :
    (σ.coefficients (σ.twistFun g w) : σ.translations → ℂ) l =
      signConj (σ.antiunitary g)
        ((σ.coefficients w : σ.translations → ℂ) (σ.conjTranslation g⁻¹ l)) := by
  classical
  have hc : Continuous (signConj (σ.antiunitary g)) := by
    unfold signConj
    split
    · exact continuous_id
    · exact Complex.continuous_conj
  have he : ∀ l, Continuous fun v : lp (fun _ : σ.translations => ℂ) 2 =>
      (v : σ.translations → ℂ) l :=
    fun l => (lp.evalCLM ℂ (fun _ : σ.translations => ℂ) 2 l).continuous
  have htw : Continuous (σ.twistFun g) := by
    have h : σ.twistFun g = fun w : C(σ.Torus, ℂ) =>
        (⟨signConj (σ.antiunitary g), hc⟩ : C(ℂ, ℂ)).comp (w.comp (σ.momentumAct g⁻¹)) := rfl
    rw [h]
    exact (ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_precomp _)
  have hcl : IsClosed {w : C(σ.Torus, ℂ) |
      (σ.coefficients (σ.twistFun g w) : σ.translations → ℂ) l =
      signConj (σ.antiunitary g)
        ((σ.coefficients w : σ.translations → ℂ) (σ.conjTranslation g⁻¹ l))} :=
    isClosed_eq ((he l).comp (σ.coefficients.continuous.comp htw))
      (hc.comp ((he _).comp σ.coefficients.continuous))
  refine hcl.closure_subset_iff.2 (fun w hw => ?_) (σ.dense_span_charFun w)
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, rfl⟩ := hw
    simp only [Set.mem_ofPred_eq, twistFun_charFun, coefficients_charFun, lp.single_apply]
    by_cases h : σ.conjTranslation g⁻¹ l = n
    · subst h
      simp [conjTranslation_conjTranslation, conjTranslation_one]
    · have h' : l ≠ σ.conjTranslation g n := fun h' => h (by
        rw [h', conjTranslation_conjTranslation, inv_mul_cancel, conjTranslation_one])
      simp [h, h']
  | zero =>
    have h : σ.twistFun g 0 = 0 := ContinuousMap.ext fun χ => map_zero (signConj (σ.antiunitary g))
    simp [h]
  | add v w _ _ hv hw =>
    have h : σ.twistFun g (v + w) = σ.twistFun g v + σ.twistFun g w :=
      ContinuousMap.ext fun χ => map_add (signConj (σ.antiunitary g)) (v (σ.momentumAct g⁻¹ χ))
        (w (σ.momentumAct g⁻¹ χ))
    simp only [Set.mem_ofPred_eq, h, map_add, lp.coeFn_add, Pi.add_apply] at hv hw ⊢
    rw [hv, hw]
  | smul c w _ hw =>
    have h : σ.twistFun g (c • w) = signConj (σ.antiunitary g) c • σ.twistFun g w :=
      ContinuousMap.ext fun χ => map_mul (signConj (σ.antiunitary g)) c (w (σ.momentumAct g⁻¹ χ))
    simp only [Set.mem_ofPred_eq, h, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      map_mul] at hw ⊢
    rw [hw]

end AltlandZirnbauer.LatticeSymmetry

end
