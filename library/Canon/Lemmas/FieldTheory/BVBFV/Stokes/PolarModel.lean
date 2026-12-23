/-
Linear coordinates with a scale, and changes of variables by them.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Coordinates with a scale

A scale, an outer configuration and relative positions scaled by it are coordinates of
configurations through a linear map.  When this map sends the standard frame to one of determinant
`± 1` it preserves Lebesgue measure, and the change of variables has the power of the scale by
the dimension of the relative positions.

## Main definitions

* `BVBFV.PolarModel`: scale, outer configuration, relative positions.
* `BVBFV.polarFrame`: the standard frame with given vectors of relative positions, carried over.
* `BVBFV.polarScale`: scaling the relative positions.

## Main results

* `BVBFV.addHaar_configurationBasis`: Lebesgue measure gives the standard cell mass one.
* `BVBFV.measurePreserving_polar`: the linear map preserves the measure.
* `BVBFV.setIntegral_image_polar`: the change of variables.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

noncomputable section

namespace BVBFV

/-- An endomorphism differing from the identity by one of square zero has determinant one. -/
theorem det_one_add_of_comp_self_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : Module.End ℝ V) (h : N * N = 0) :
    LinearMap.det (1 + N) = 1 := by
  have hnil : IsNilpotent (-N) := (show IsNilpotent N from ⟨2, by rw [pow_two, h]⟩).neg
  have e := LinearMap.eval_charpoly (-N) 1
  rw [IsNilpotent.charpoly_eq_X_pow_finrank hnil, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    map_one, sub_neg_eq_add] at e
  exact e.symm

/-- The cell of a basis in coordinates. -/
theorem mem_parallelepiped_basis {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (b : Basis ι ℝ E) (x : E) :
    x ∈ _root_.parallelepiped ⇑b ↔ ∀ i, b.repr x i ∈ Icc (0 : ℝ) 1 := by
  rw [mem_parallelepiped_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    rw [b.repr_sum_self]
    exact ⟨ht.1 i, ht.2 i⟩
  · exact fun h => ⟨fun i => b.repr x i, ⟨fun i => (h i).1, fun i => (h i).2⟩, (b.sum_repr x).symm⟩

/-- The product of Lebesgue measures gives mass one to the cell of the product of orthonormal
bases. -/
theorem addHaar_piBasis (d r : ℕ) :
    (Pi.basis fun _ : Fin r => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).addHaar =
      (volume : Measure (Fin r → EuclideanSpace ℝ (Fin d))) := by
  rw [Basis.addHaar_eq_iff, Basis.coe_parallelepiped]
  have h : _root_.parallelepiped
      ⇑(Pi.basis fun _ : Fin r => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) =
      univ.pi fun _ => _root_.parallelepiped ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext x
    simp only [mem_parallelepiped_basis, mem_univ_pi, Sigma.forall, Pi.basis_repr]
  rw [h, volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]

variable {n k m kB mB kU mU : ℕ}

/-- **Lebesgue measure on configurations** gives mass one to the standard cell. -/
theorem addHaar_configurationBasis :
    (configurationBasis n k m).addHaar = (volume : Measure (ConfigurationVector n k m)) := by
  rw [configurationBasis, Basis.addHaar_reindex, Basis.prod_addHaar, Basis.addHaar_reindex,
    Basis.addHaar_reindex, addHaar_piBasis, addHaar_piBasis]
  rfl

/-- A scale, an outer configuration and relative positions. -/
abbrev PolarModel (n kB mB kU mU : ℕ) : Type :=
  ℝ × (ConfigurationVector n kB mB × ConfigurationVector n kU mU)

/-- The places of the scale, the outer coordinates and the relative ones in one row. -/
def polarIndex (p q : ℕ) : Unit ⊕ (Fin p ⊕ Fin q) ≃ Fin (p + 1 + q) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr (((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm).trans
      (finSuccEquiv _).symm) (Equiv.refl _)).trans finSumFinEquiv)

variable (n kB mB kU mU) in
/-- The standard basis: the scale, the outer coordinates, the relative ones. -/
def polarBasis : Basis (Fin (kB * (n + 1) + mB * n + 1 + (kU * (n + 1) + mU * n))) ℝ
    (PolarModel n kB mB kU mU) :=
  ((Basis.singleton Unit ℝ).prod
    ((configurationBasis n kB mB).prod (configurationBasis n kU mU))).reindex (polarIndex _ _)

/-- The standard basis in one row. -/
theorem coe_polarBasis :
    ⇑(polarBasis n kB mB kU mU) = Fin.append
      (Fin.cons (1, 0) fun i => (0, (configurationBasis n kB mB i, 0)))
      (fun i => (0, (0, configurationBasis n kU mU i))) := by
  funext x
  obtain ⟨c, rfl⟩ := (polarIndex _ _).surjective x
  rw [polarBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases c with _ | i | i <;> simp [polarIndex, Basis.prod_apply, finSuccEquiv]

/-- Lebesgue measure gives the standard cell mass one. -/
theorem addHaar_polarBasis :
    (polarBasis n kB mB kU mU).addHaar =
      (volume : Measure (PolarModel n kB mB kU mU)) := by
  have h1 : (Basis.singleton Unit ℝ).addHaar = (volume : Measure ℝ) := by
    rw [Basis.addHaar_eq_iff, Basis.coe_parallelepiped]
    have : _root_.parallelepiped ⇑(Basis.singleton Unit ℝ) = Icc (0 : ℝ) 1 := by
      ext x
      rw [mem_parallelepiped_basis]
      simp
    rw [this, Real.volume_Icc]
    simp
  rw [polarBasis, Basis.addHaar_reindex, Basis.prod_addHaar, Basis.prod_addHaar, h1,
    addHaar_configurationBasis, addHaar_configurationBasis]
  rfl

/-- The frame of a scale, the outer coordinates and given vectors of relative positions, carried
over to configurations. -/
def polarFrame (L : PolarModel n kB mB kU mU →L[ℝ] ConfigurationVector n k m)
    (h : k * (n + 1) + m * n = kB * (n + 1) + mB * n + 1 + (kU * (n + 1) + mU * n))
    (w : Fin (kU * (n + 1) + mU * n) → ConfigurationVector n kU mU) :
    Fin (k * (n + 1) + m * n) → ConfigurationVector n k m :=
  fun i => L (Fin.append (Fin.cons (1, 0) fun i => (0, (configurationBasis n kB mB i, 0)))
    (fun i => (0, (0, w i))) (Fin.cast h i))

variable {L : PolarModel n kB mB kU mU →L[ℝ] ConfigurationVector n k m}
  {h : k * (n + 1) + m * n = kB * (n + 1) + mB * n + 1 + (kU * (n + 1) + mU * n)}
  {s : ℝ}

/-- A map with a frame of non-zero determinant is bijective. -/
theorem bijective_of_det_polarFrame (hs : s ≠ 0)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s) :
    Function.Bijective L := by
  have hspan : Submodule.span ℝ
      (range (polarFrame L h ⇑(configurationBasis n kU mU))) = ⊤ :=
    ((configurationBasis n k m).is_basis_iff_det.2 (hdet ▸ isUnit_iff_ne_zero.2 hs)).2
  have hsurj : Function.Surjective L.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_range_self _ _
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [finrank_eq_card_basis (polarBasis n kB mB kU mU),
    finrank_eq_card_basis (configurationBasis n k m), Fintype.card_fin, Fintype.card_fin, h]

/-- **The linear map preserves Lebesgue measure.** -/
theorem measurePreserving_polar (hs : |s| = 1)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s) :
    MeasurePreserving L volume volume := by
  have hb := bijective_of_det_polarFrame (s := s) (fun h0 => by simp [h0] at hs) hdet
  let e : PolarModel n kB mB kU mU ≃L[ℝ] ConfigurationVector n k m :=
    (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  refine ⟨L.continuous.measurable, ?_⟩
  rw [show ⇑L = ⇑e from rfl, ← addHaar_polarBasis, Basis.map_addHaar, Basis.addHaar_eq_iff,
    Basis.coe_parallelepiped, ← addHaar_configurationBasis,
    show _root_.parallelepiped ⇑((polarBasis n kB mB kU mU).map e.toLinearEquiv) =
      _root_.parallelepiped (polarFrame L h ⇑(configurationBasis n kU mU)) from ?_,
    Measure.addHaar_parallelepiped, hdet, hs, ENNReal.ofReal_one]
  rw [← parallelepiped_comp_equiv _ (finCongr h)]
  congr 1
  funext i
  simp only [Function.comp_apply, Basis.map_apply, coe_polarBasis, polarFrame, finCongr_apply]
  rfl

/-- The relative positions multiplied by the scale. -/
def polarScale (z : PolarModel n kB mB kU mU) : PolarModel n kB mB kU mU :=
  (z.1, (z.2.1, z.1 • z.2.2))

/-- The differential of the scaling. -/
def polarScaleDeriv (z : PolarModel n kB mB kU mU) :
    PolarModel n kB mB kU mU →L[ℝ] PolarModel n kB mB kU mU :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ ℝ
          (ConfigurationVector n kB mB × ConfigurationVector n kU mU)).smulRight z.2.2 +
        z.1 • (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The scaling is differentiable. -/
theorem hasFDerivAt_polarScale (z : PolarModel n kB mB kU mU) :
    HasFDerivAt polarScale (polarScaleDeriv z) z := by
  have h1 : HasFDerivAt (fun z : PolarModel n kB mB kU mU => z.1)
      (ContinuousLinearMap.fst ℝ _ _) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : PolarModel n kB mB kU mU => z.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    ((ContinuousLinearMap.fst ℝ (ConfigurationVector n kB mB)
      (ConfigurationVector n kU mU)).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have h3 : HasFDerivAt (fun z : PolarModel n kB mB kU mU => z.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    ((ContinuousLinearMap.snd ℝ (ConfigurationVector n kB mB)
      (ConfigurationVector n kU mU)).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  exact h1.prodMk (h2.prodMk ((h1.fun_smul h3).congr_fderiv (add_comm _ _)))

/-- The Jacobian of the scaling. -/
theorem det_polarScaleDeriv (z : PolarModel n kB mB kU mU) :
    (polarScaleDeriv z).det = z.1 ^ (kU * (n + 1) + mU * n) := by
  let N : Module.End ℝ (PolarModel n kB mB kU mU) :=
    (0 : PolarModel n kB mB kU mU →ₗ[ℝ] ℝ).prod
      ((0 : PolarModel n kB mB kU mU →ₗ[ℝ] ConfigurationVector n kB mB).prod
        ((LinearMap.fst ℝ ℝ _).smulRight z.2.2))
  let A : Module.End ℝ (PolarModel n kB mB kU mU) :=
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      ((LinearMap.id : ConfigurationVector n kB mB →ₗ[ℝ] _).prodMap
        (z.1 • LinearMap.id : ConfigurationVector n kU mU →ₗ[ℝ] _))
  have hN : N * N = 0 := LinearMap.ext fun x => by simp [N, Prod.ext_iff]
  have hD : (polarScaleDeriv z).toLinearMap = (1 + N) * A :=
    LinearMap.ext fun x => Prod.ext (by simp [polarScaleDeriv, N, A]) (Prod.ext
      (by simp [polarScaleDeriv, N, A]) ((add_comm _ _).trans (by simp [N, A])))
  rw [ContinuousLinearMap.det, hD, map_mul, det_one_add_of_comp_self_eq_zero N hN, one_mul]
  simp [A, LinearMap.det_prodMap, finrank_eq_card_basis (configurationBasis n kU mU)]

/-- **The change of variables** to a scale and relative positions at scale one. -/
theorem setIntegral_image_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : |s| = 1)
    (hdet : (configurationBasis n k m).det (polarFrame L h ⇑(configurationBasis n kU mU)) = s)
    {S : Set (PolarModel n kB mB kU mU)} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z.1 ≠ 0)
    (f : ConfigurationVector n k m → E) :
    ∫ x in (fun z => L (polarScale z)) '' S, f x =
      ∫ z in S, |z.1| ^ (kU * (n + 1) + mU * n) • f (L (polarScale z)) := by
  have hb := bijective_of_det_polarFrame (s := s) (fun h0 => by simp [h0] at hs) hdet
  let e : PolarModel n kB mB kU mU ≃L[ℝ] ConfigurationVector n k m :=
    (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hinj : InjOn polarScale S := fun z hz z' _ hzz => by
    have h1 : z.1 = z'.1 := (congrArg Prod.fst hzz :)
    have h2 : z.2.1 = z'.2.1 := (congrArg (fun z : PolarModel n kB mB kU mU => z.2.1) hzz :)
    have h3 : z.1 • z.2.2 = z'.1 • z'.2.2 :=
      (congrArg (fun z : PolarModel n kB mB kU mU => z.2.2) hzz :)
    rw [← h1] at h3
    exact Prod.ext h1 (Prod.ext h2 (smul_right_injective _ (hS0 z hz) h3))
  have hmeas : Measure.IsAddHaarMeasure (volume : Measure (PolarModel n kB mB kU mU)) := by
    rw [← addHaar_polarBasis]
    infer_instance
  rw [show (fun z => L (polarScale z)) '' S = L '' (polarScale '' S) from (image_image _ _ _).symm,
    (measurePreserving_polar hs hdet).setIntegral_image_emb
      e.toHomeomorph.measurableEmbedding f,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (fun z _ => (hasFDerivAt_polarScale z).hasFDerivWithinAt) hinj]
  simp only [det_polarScaleDeriv, abs_pow]

end BVBFV
