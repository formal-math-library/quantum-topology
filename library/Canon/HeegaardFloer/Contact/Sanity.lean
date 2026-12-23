/-
Tests for the diagram and the distinguished generator of a contact structure.
-/
import Canon.HeegaardFloer.Contact
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.Holomorphic.Flavour.Sanity
import Canon.Lemmas.FloerTheory.BoundaryGenerators.HatComplex
import Canon.Lemmas.FloerTheory.BoundaryGenerators.Witnesses.Values
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.TiltedForm
import Canon.Manifold3.Contact.Sanity
import Canon.Models.FurtherNotions.AnnulusBook.Basepoint
import Canon.Models.FurtherNotions.AnnulusBook.Diagram
import Mathlib.Tactic

/-!
# Tests for the contact class

* In the bigon model the target of the bigon is a cycle whose class is zero and its source is not,
  when the basepoint is off the bigon; with the basepoint inside no generator is null-homologous.
* On one basepointed diagram with finitely many generators null-homologous means a cycle in the
  image of the differential of `ĤF`.  In the symmetric product of a closed torus the target of a
  bigon that misses the basepoint is null-homologous and its source is not; on an admissible
  diagram of `S² × S¹`, where two bigons cancel, every generator is a cycle and none bounds.
* The three-sphere has the open book of the Hopf band with annular pages and the standard diagram
  of genus one, with its one generator, is the diagram of that open book and one arc; only contact
  forms have such diagrams, and the generator pairs each arc with its push.
* The generator of that diagram is a cycle and no boundary: the contact class of the standard
  tight structure is not zero.
* A component of a link runs with it and not against it, which fixes the direction of the pushes:
  the great circle read backwards does not run with itself, and the strip of the Hopf band read
  with its arc pushed the other way is no basis.
* The arcs of a basis are disjoint closed intervals, and no arcs are a basis of an open disc only.
* On the page of the arcs the distinguished generator is the one generator.
* The monodromy of the Hopf band is not the identity, the pages cannot be turned by a rotation
  that moves the binding, and a contact diagram has the form with a monodromy on one page.
* The basepoint is not free: an open book of `S² × S¹` with annular pages has a contact diagram with
  two bigons, and with the basepoint in a bigon it is no contact diagram.
-/

namespace HeegaardFloer

namespace ContactSanity

open scoped Manifold ContDiff

section Bigon

open FlavourSanity PlaneModel Complex

/-- The counts of the bigon model at a basepoint, on the generators themselves. -/
noncomputable def count (z : ℂ) (u v : ↥(realAxisTorus ∩ puncturedCircleTorus)) (n : ℤ) : ZMod 2 :=
  levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
    (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (u : Fin 1 → ℂ) (v : Fin 1 → ℂ) n

/-- With the basepoint off the bigon the target of the bigon is a boundary and its source is not a
cycle; with the basepoint inside neither is a boundary. -/
theorem isBoundaryGenerator_bigon {z : ℂ} :
    ((‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) →
      IsBoundaryGenerator.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
          (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure genPlus ∧
        ¬ IsBoundaryGenerator.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
          (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure genMinus) ∧
    (‖z‖ < 1 → 0 < z.im → ∀ u : ↥(realAxisTorus ∩ puncturedCircleTorus),
      ¬ IsBoundaryGenerator.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
          (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure u) := by
  have harrow : ∀ {m : ℤ}, (IsArrow (bigonCount z) ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m ∧
      bigonCount z ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m = 1) →
      IsArrow (count z) genMinus genPlus m ∧ count z genMinus genPlus m = 1 := fun h =>
    ⟨fun u v k hne => by
      obtain ⟨h1, h2, h3⟩ := h.1 ⟨u, trivial⟩ ⟨v, trivial⟩ k hne
      exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2, h3⟩, h.2⟩
  let i₀ : Flavour.hat.levels := ⟨0, rfl⟩
  refine ⟨fun hz => ?_, fun hn him u hu => ?_⟩
  · obtain ⟨h, hc⟩ := harrow (isArrow_bigonCount z le_rfl
      fun k => hasClassMultiplicity_bigonClass_iff_of_off hz (n := k))
    have hs := h.apply (L := Flavour.hat.levels) hc i₀ i₀ (by simp)
    refine ⟨⟨h.apply_of_ne genMinus_ne_genPlus.symm i₀ 1, _, hs⟩, fun ⟨h0, _⟩ => ?_⟩
    exact Finsupp.single_ne_zero.2 one_ne_zero (hs.symm.trans h0)
  · obtain ⟨h, -⟩ := harrow (isArrow_bigonCount z zero_le_one
      fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k))
    obtain ⟨-, w, hw⟩ := hu
    have hδ : levelDifferential (count z) Flavour.hat.levels = 0 := hat_arrow_one h
    exact Finsupp.single_ne_zero.2 one_ne_zero (hw.symm.trans (DFunLike.congr_fun hδ w))

end Bigon

section ClosedSurface

open FloerTheory.BoundaryGenerators FloerAnalysis

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The notion is read in the complex of `hatFloerHomology` at the one basepoint: the generator is
a cycle of its differential and lies in the image. -/
theorem isBoundaryGenerator_iff_hat {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus a ∩ torus b)] (x : ↥(torus a ∩ torus b)) :
    IsBoundaryGenerator a b z J x ↔
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
          (Finsupp.single x 1) = 0 ∧
        Finsupp.single x (1 : ZMod 2) ∈ LinearMap.range
          (hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J) :=
  isBoundaryGenerator_iff_hatFloerDifferential a b z J x

/-- On a meridian and a wave on the closed torus, with the basepoint in the lower bigon, the
target of the upper bigon is null-homologous and its source is not. -/
theorem isBoundaryGenerator_torus :
    IsBoundaryGenerator (Set.range ∘ TorusSlopes.flat) (Set.range ∘ SineBigon.wave 1)
        SineBigon.lowerPoint (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        SineBigon.finishGenerator ∧
      ¬ IsBoundaryGenerator (Set.range ∘ TorusSlopes.flat) (Set.range ∘ SineBigon.wave 1)
        SineBigon.lowerPoint (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        SineBigon.startGenerator :=
  ⟨isBoundaryGenerator_finishGenerator, not_isBoundaryGenerator_startGenerator⟩

/-- The case of the source: an admissible diagram of `S² × S¹` with a nearly symmetric path, where
every generator is a cycle and none is null-homologous; there are at least two, and the two discs
from one to the other cancel modulo two. -/
theorem exists_admissible_cycle_not_isBoundaryGenerator :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation, D.IsAdmissible ∧ Nontrivial D.Generator ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
        (complexStructurePath D.SymProduct) ∧
      ∀ x : D.Generator,
        levelDifferential (fun u v : D.Generator => levelCount SymmetricProductSpace.mk
            (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
            (complexStructurePath D.SymProduct) u.1 v.1) Flavour.hat.levels
            (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 ∧
          ¬ IsBoundaryGenerator (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
            (complexStructurePath D.SymProduct) x :=
  FloerTheory.BoundaryGenerators.exists_admissible_cycle_not_isBoundaryGenerator

end ClosedSurface

section HopfBand

open scoped Real
open Set Module Manifold3.ContactSanity Manifold3.TiltedForm
open Manifold hiding coordForm

/-- The two real quadratic forms `-2 (y₀ y₂ + y₁ y₃)` and `y₀² + y₁² - y₂² - y₃²`. -/
noncomputable def bookFun (y : E4) : ℂ :=
  ((-2 * (y 0 * y 2 + y 1 * y 3) : ℝ) : ℂ) +
    ((y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 : ℝ) : ℂ) * Complex.I

/-- The fibration of the open book with annular pages. -/
noncomputable def bookAngle (x : S3) : ℂ := (‖bookFun x‖⁻¹ : ℝ) • bookFun x

/-- The real and imaginary parts of `bookFun`. -/
theorem bookFun_re_im (y : E4) : (bookFun y).re = -2 * (y 0 * y 2 + y 1 * y 3) ∧
    (bookFun y).im = y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := by
  constructor
  · simp only [bookFun, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · simp only [bookFun, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- The value of the tilted form. -/
theorem tiltedForm_apply (x : S3) (v : TangentSpace (𝓡 3) x) (w : Fin 1 → TangentSpace (𝓡 3) x)
    (hw : w 0 = v) :
    tiltedForm x w = (x : E4) 0 * img x v 2 - (x : E4) 2 * img x v 0 +
      (x : E4) 1 * img x v 3 - (x : E4) 3 * img x v 1 := by
  subst hw
  rfl

/-- The ambient tilted form is smooth. -/
theorem isSmoothForm_ambientTilted : IsSmoothForm 𝓘(ℝ, E4) (M := E4) ambientTilted := by
  refine (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  unfold ambientTilted
  fun_prop

/-- The exterior derivative of the tilted form. -/
theorem extDeriv_tiltedForm (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) tiltedForm x ![u, v] =
      2 * (img x u 0 * img x v 2 - img x u 2 * img x v 0 + img x u 1 * img x v 3 -
        img x u 3 * img x v 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ∀ a b : E4, _root_.extDeriv ambientTilted (x : E4) ![a, b] =
      2 * (a 0 * b 2 - a 2 * b 0 + a 1 * b 3 - a 3 * b 1) := by
    intro a b
    have hd : HasFDerivAt ambientTilted
        ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 2) -
          (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 0) +
          (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 3) -
          (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 1)) (x : E4) :=
      (((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 2)).hasFDerivAt.sub
        ((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 0)).hasFDerivAt).add
        ((EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 3)).hasFDerivAt |>.sub
        ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (coordForm 1)).hasFDerivAt
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, hd.fderiv]
    simp [coordForm]
    ring
  rw [tiltedForm, extDeriv_pullback isSmoothForm_ambientTilted contMDiff_coe_sphere,
    Manifold.pullback_apply, extDeriv_self (E := E4) (V := ℝ) (k := 1) ambientTilted]
  refine Eq.trans (congrArg (_root_.extDeriv ambientTilted (x : E4)) ?_) (h (img x u) (img x v))
  funext i
  fin_cases i <;> rfl

/-- A basis that is positive for the opposite orientation has a negative determinant with the
outward normal first. -/
theorem frameDet_neg {x : S3}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = (-Manifold.sphereOrientation 3).toFun x) :
    frameDet x (img x (b (finCongr finrank_euclideanSpace_fin.symm 0)))
      (img x (b (finCongr finrank_euclideanSpace_fin.symm 1)))
      (img x (b (finCongr finrank_euclideanSpace_fin.symm 2))) < 0 := by
  let i₂ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := finCongr finrank_euclideanSpace_fin.symm 2
  let c := b.unitsSMul fun i => if i = i₂ then -1 else 1
  have hc : c.orientation = (Manifold.sphereOrientation 3).toFun x := by
    have hne : b.orientation ≠ c.orientation := fun e => by
      have hd := (Basis.orientation_eq_iff_det_pos b c).1 e
      rw [Basis.det_unitsSMul_self] at hd
      simp [Finset.prod_ite_eq', apply_ite] at hd
      norm_num at hd
    have h2 := (Basis.orientation_ne_iff_eq_neg b c.orientation).1 hne.symm
    rw [h2, hb]
    exact neg_neg ((Manifold.sphereOrientation 3).toFun x)
  have h := frameDet_pos hc
  have h0 : c (finCongr finrank_euclideanSpace_fin.symm 0) =
      b (finCongr finrank_euclideanSpace_fin.symm 0) := by simp [c, i₂, Basis.unitsSMul_apply]
  have h1 : c (finCongr finrank_euclideanSpace_fin.symm 1) =
      b (finCongr finrank_euclideanSpace_fin.symm 1) := by simp [c, i₂, Basis.unitsSMul_apply]
  have h2 : c (finCongr finrank_euclideanSpace_fin.symm 2) =
      -b (finCongr finrank_euclideanSpace_fin.symm 2) := by
    simp [c, i₂, Basis.unitsSMul_apply]
  rw [h0, h1, h2, show img x (-b (finCongr finrank_euclideanSpace_fin.symm 2)) =
    -img x (b (finCongr finrank_euclideanSpace_fin.symm 2)) from map_neg _ _] at h
  have hneg : ∀ y p q r : E4, frameDet y p q (-r) = -frameDet y p q r := fun y p q r => by
    rw [frameDet, frameDet, Manifold3.det_basisFun_fin_four, Manifold3.det_basisFun_fin_four]
    simp
    ring
  rw [hneg] at h
  linarith

/-- Example: the tilted form is a positive contact form for the opposite orientation. -/
theorem isContactForm_tiltedForm :
    Manifold3.IsContactForm (-Manifold.sphereOrientation 3) tiltedForm := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨isSmoothForm_ambientTilted.pullback contMDiff_coe_sphere, fun x b hb => ?_⟩
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_tiltedForm, extDeriv_tiltedForm, extDeriv_tiltedForm,
    tiltedForm_apply x _ _ rfl, tiltedForm_apply x _ _ rfl, tiltedForm_apply x _ _ rfl]
  refine lt_of_lt_of_eq (mul_pos two_pos (neg_pos.2 (frameDet_neg hb))) ?_
  rw [frameDet, Manifold3.det_basisFun_fin_four]
  simp only [Matrix.cons_val]
  ring

/-- The isometry `(z, w) ↦` the point with `(z₀+w₁, -z₁-w₀, z₁-w₀, z₀-w₁) / √2`. -/
noncomputable def tiltLinear : E4 →ₗ[ℝ] E4 where
  toFun y := (√2)⁻¹ • !₂[y 0 + y 3, -y 1 - y 2, y 1 - y 2, y 0 - y 3]
  map_add' y z := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r y := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The linear isometry of negative determinant that straightens the tilted form. -/
noncomputable def tilt : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨tiltLinear, fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [tiltLinear, Fin.sum_univ_four, sq_abs, mul_pow]
    field_simp
    ring⟩ rfl

/-- The values of `tilt`. -/
theorem tilt_apply (y : E4) :
    tilt y = (√2)⁻¹ • !₂[y 0 + y 3, -y 1 - y 2, y 1 - y 2, y 0 - y 3] := rfl

/-- The isometry `tilt` reverses orientation. -/
theorem det_tilt : LinearMap.det (tilt.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1 := by
  have e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp
    (tilt.toLinearEquiv : E4 →ₗ[ℝ] E4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [Basis.det_self, mul_one] at e
  rw [← e]
  rw [show ((tilt.toLinearEquiv : E4 →ₗ[ℝ] E4) ∘ ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) =
    ![tilt (EuclideanSpace.single 0 1), tilt (EuclideanSpace.single 1 1),
      tilt (EuclideanSpace.single 2 1), tilt (EuclideanSpace.single 3 1)] from by
    funext i; fin_cases i <;> simp, Manifold3.det_basisFun_fin_four]
  simp [tilt_apply]
  field_simp
  rw [show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- In the straightened coordinates `bookFun` is twice the product of the two coordinates. -/
theorem bookFun_tilt (y : E4) :
    bookFun (tilt y) = 2 * Knot.SphereTube.zCoord y * Knot.SphereTube.wCoord y := by
  apply Complex.ext <;>
    simp [bookFun_re_im, tilt_apply, Knot.SphereTube.zCoord, Knot.SphereTube.wCoord] <;>
    field_simp <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

/-- The angle turns along a tangent vector by the derivative of the argument of `bookFun`. -/
theorem bookAngle_spec {x : S3} (hx : bookFun x ≠ 0) :
    (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ bookAngle x ∧ ‖bookAngle x‖ = 1) ∧
      ∀ v : TangentSpace (𝓡 3) x,
        (starRingEnd ℂ (bookAngle x) *
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) bookAngle x v)).im =
          ((bookFun x).re * (2 * ((x : E4) 0 * img x v 0 + (x : E4) 1 * img x v 1 -
              (x : E4) 2 * img x v 2 - (x : E4) 3 * img x v 3)) -
            (bookFun x).im * (-2 * ((x : E4) 0 * img x v 2 + (x : E4) 2 * img x v 0 +
              (x : E4) 1 * img x v 3 + (x : E4) 3 * img x v 1))) / ‖bookFun x‖ ^ 2 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hn : ‖bookFun x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ContDiff ℝ ∞ fun y : E4 => -2 * (y 0 * y 2 + y 1 * y 3) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun y : E4 => y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := by fun_prop
  have hB : ContDiff ℝ ∞ bookFun :=
    (Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)
  have hN : ContDiffAt ℝ ∞ (fun y : E4 => ‖bookFun y‖⁻¹) (x : E4) :=
    ((contDiffAt_norm ℝ hx).comp _ hB.contDiffAt).inv hn
  set P0 : E4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4) with hP0
  set P1 : E4 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4) with hP1
  set P2 : E4 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 4) with hP2
  set P3 : E4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4) with hP3
  have hre := (((P0.hasFDerivAt (x := (x : E4))).mul P2.hasFDerivAt).add
    ((P1.hasFDerivAt (x := (x : E4))).mul P3.hasFDerivAt)).const_mul (-2 : ℝ)
  have him := ((((P0.hasFDerivAt (x := (x : E4))).pow 2).add (P1.hasFDerivAt.pow 2)).sub
    (P2.hasFDerivAt.pow 2)).sub (P3.hasFDerivAt.pow 2)
  have hbd : HasFDerivAt bookFun _ (x : E4) :=
    (Complex.ofRealCLM.hasFDerivAt.comp (x : E4) hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (x : E4) him).mul_const Complex.I)
  have hg : HasFDerivAt (fun y : E4 => ‖bookFun y‖⁻¹ • bookFun y) _ (x : E4) :=
    (hN.differentiableAt (by simp)).hasFDerivAt.smul hbd
  have he : bookAngle = (fun y => ‖bookFun y‖⁻¹ • bookFun y) ∘ Subtype.val := rfl
  refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
  · rw [he]
    exact (hN.smul hB.contDiffAt).contMDiffAt.comp x (contMDiff_coe_sphere x)
  · simp [bookAngle, hn]
  · have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) bookAngle x v =
        fderiv ℝ (fun y : E4 => ‖bookFun y‖⁻¹ • bookFun y) (x : E4) (img x v) := by
      rw [he, mfderiv_comp x hg.differentiableAt.mdifferentiableAt
        ((contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
      rfl
    rw [hd, hg.fderiv]
    have hx0 : bookAngle x = ‖bookFun x‖⁻¹ • bookFun x := rfl
    rw [hx0]
    simp [bookFun_re_im, P0, P1, P2, P3]
    field_simp
    ring

/-- The algebra of a negative frame whose first two vectors are tangent to a page. -/
theorem tilted_area_pos {g h k : Fin 3 → ℝ} {θ0 θ2 r : ℝ} (hr : 0 < r)
    (hg : θ0 * g 0 + r * g 1 + θ2 * g 2 = 0) (hh : θ0 * h 0 + r * h 1 + θ2 * h 2 = 0)
    (hk : 0 < θ0 * k 0 + r * k 1 + θ2 * k 2)
    (hdet : g 0 * (h 1 * k 2 - h 2 * k 1) - g 1 * (h 0 * k 2 - h 2 * k 0) +
      g 2 * (h 0 * k 1 - h 1 * k 0) < 0) :
    0 < g 0 * h 2 - g 2 * h 0 := by
  have e : r * (g 0 * (h 1 * k 2 - h 2 * k 1) - g 1 * (h 0 * k 2 - h 2 * k 0) +
      g 2 * (h 0 * k 1 - h 1 * k 0)) =
      -((θ0 * k 0 + r * k 1 + θ2 * k 2) * (g 0 * h 2 - g 2 * h 0)) := by
    linear_combination (g 0 * k 2 - g 2 * k 0) * hh - (h 0 * k 2 - h 2 * k 0) * hg
  nlinarith [mul_neg_of_pos_of_neg hr hdet]

/-- The links' components are the images of the great circle under `tilt` and its composite with
the exchange of the coordinate pairs. -/
noncomputable def side (i : Fin 2) : E4 ≃ₗᵢ[ℝ] E4 :=
  if i = 0 then tilt else Manifold.swapPairs.trans tilt

/-- The first side. -/
theorem side_zero (y : E4) : side 0 y = tilt y := rfl

/-- The second side. -/
theorem side_one (y : E4) : side 1 y = tilt (Manifold.swapPairs y) := rfl

/-- The radial contraction of the disc coordinate. -/
noncomputable def squeeze (p : ℝ × ℂ) : ℝ × ℂ := (p.1, OpenPartialHomeomorph.univUnitBall p.2)

/-- The contraction is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd)

/-- The contraction preserves orientation. -/
theorem det_fderiv_squeeze_pos (p : ℝ × ℂ) : 0 < (fderiv ℝ squeeze p).det := by
  have hinj : ∀ q, (fderiv ℝ squeeze q).det ≠ 0 := by
    intro q
    let u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
    have hmem : u q.2 ∈ u.target := u.map_source (mem_univ _)
    have hu : DifferentiableAt ℝ u.symm (u q.2) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
        (u.open_target.mem_nhds hmem)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (fun r : ℝ × ℂ => (r.1, u.symm r.2)) (squeeze q) :=
      differentiableAt_fst.prodMk (DifferentiableAt.comp (f := Prod.snd) (g := u.symm) _
        (show DifferentiableAt ℝ u.symm (squeeze q).2 from hu) differentiableAt_snd)
    have h3 : (fun r : ℝ × ℂ => (r.1, u.symm r.2)) ∘ squeeze = id :=
      funext fun r => Prod.ext rfl (u.left_inv (mem_univ _))
    have h1 := fderiv_comp q h2 ((contDiff_squeeze.differentiable (by simp)) q)
    rw [h3, fderiv_id] at h1
    intro h0
    have := congrArg ContinuousLinearMap.det h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det] at this
    simp [ContinuousLinearMap.det, LinearMap.det_comp] at this h0
    rw [h0, mul_zero] at this
    exact one_ne_zero this
  have hc : Continuous fun q => (fderiv ℝ squeeze q).det :=
    ContinuousLinearMap.continuous_det.comp (contDiff_squeeze.continuous_fderiv (by simp))
  have h0 : (fderiv ℝ squeeze 0).det = 1 := by
    have hN : DifferentiableAt ℝ (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) (0 : ℂ) := by
      have : DifferentiableAt ℝ (fun w : ℂ => 1 + ‖w‖ ^ 2) (0 : ℂ) :=
        (differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)
      exact (this.sqrt (by simp)).inv (by simp)
    have hu : HasFDerivAt (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹ • w)
        (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have := hN.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
      exact this.congr_fderiv (by ext; simp)
    have hs : HasFDerivAt squeeze (ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 := by
      have he : squeeze = fun p : ℝ × ℂ => (p.1, (√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2) :=
        funext fun p => by simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply]
      rw [he]
      exact hasFDerivAt_fst.prodMk
        ((by simpa using hu : HasFDerivAt (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹ • w)
          (ContinuousLinearMap.id ℝ ℂ) ((0 : ℝ × ℂ).2)).comp 0 hasFDerivAt_snd)
    rw [hs.fderiv]
    simp [ContinuousLinearMap.det]
  by_contra hp
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt hp, by rw [h0]; norm_num⟩)
  exact hinj q hq

/-- Both sides reverse orientation. -/
theorem det_side (i : Fin 2) : LinearMap.det ((side i).toLinearEquiv : E4 →ₗ[ℝ] E4) < 0 := by
  have hs : LinearMap.det (Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1 := by
    have e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp
      (Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [Basis.det_self, mul_one] at e
    rw [← e, show ((Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4) ∘
      ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) =
      ![Manifold.swapPairs (EuclideanSpace.single 0 1),
        Manifold.swapPairs (EuclideanSpace.single 1 1),
        Manifold.swapPairs (EuclideanSpace.single 2 1),
        Manifold.swapPairs (EuclideanSpace.single 3 1)] from by
      funext j; fin_cases j <;> simp, Manifold3.det_basisFun_fin_four]
    simp [Manifold.swapPairs_apply]
  fin_cases i
  · show LinearMap.det (tilt.toLinearEquiv : E4 →ₗ[ℝ] E4) < 0
    rw [det_tilt]; norm_num
  · show LinearMap.det ((tilt.toLinearEquiv : E4 →ₗ[ℝ] E4) ∘ₗ
      (Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4)) < 0
    rw [LinearMap.det_comp, det_tilt, hs]; norm_num

/-- The diffeomorphisms of the sphere given by `side`. -/
noncomputable def sideMap (i : Fin 2) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  { toEquiv := sphereEquiv (side i)
    contMDiff_toFun := (contMDiff_sphereEquiv (side i)).of_le (by simp)
    contMDiff_invFun := (contMDiff_sphereEquiv (side i).symm).of_le (by simp) }

/-- The values of `sideMap`. -/
theorem coe_sideMap (i : Fin 2) (x : S3) : (sideMap i x : E4) = side i x := rfl

/-- A solid torus about a component of the binding. -/
noncomputable def pageTube (i : Fin 2) (p : ℝ × ℂ) : S3 :=
  sideMap i (Knot.SphereTube.tubeMap (-1) (squeeze p))

/-- The values of the solid tori. -/
theorem coe_pageTube (i : Fin 2) (p : ℝ × ℂ) :
    (pageTube i p : E4) = side i (Knot.SphereTube.tubeFun (-1) (squeeze p)) := rfl

/-- The solid tori are positive for the opposite orientation. -/
theorem preserves_pageTube (i : Fin 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-Manifold.sphereOrientation 3) (pageTube i) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro p
  have h1 : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) (sideMap i) :=
    (Manifold.reverses_sphereEquiv_iff 3 (side i)).2 (det_side i)
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1) 0) :=
    Manifold3.OrientedSurgerySanity.tube_preservesOrientation_sphere (-1) 0
  have h3 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
    Manifold3.stdOrientationRealComplex (det_fderiv_squeeze_pos p)
  exact Manifold.Orientation.PreservesAt.comp (g := sideMap i) (h1 _)
    (Manifold.Orientation.PreservesAt.comp (g := Knot.SphereTube.tube (-1) 0) (h2 _) h3
      ((((Knot.SphereTube.tube (-1)).contMDiff_self 0) _).mdifferentiableAt (by simp))
      (contDiff_squeeze.contMDiff.mdifferentiableAt (by simp)))
    ((sideMap i).mdifferentiable (by simp) _)
    (((((Knot.SphereTube.tube (-1)).contMDiff_self 0).comp contDiff_squeeze.contMDiff) _
      ).mdifferentiableAt (by simp))

/-- The contraction maps into the open unit disc. -/
theorem norm_squeeze_lt (p : ℝ × ℂ) : ‖(squeeze p).2‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.2))

/-- The two solid tori are embedded and disjoint. -/
theorem pageTube_injective (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : pageTube i (s, w) = pageTube j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have hs : ∀ q, ‖Knot.SphereTube.wCoord (Knot.SphereTube.tubeFun (-1) (squeeze q))‖ <
      ‖Knot.SphereTube.zCoord (Knot.SphereTube.tubeFun (-1) (squeeze q))‖ := fun q => by
    rw [Kirby.norm_wCoord_tubeFun, Knot.SphereTube.norm_zCoord_tubeFun]
    exact mul_lt_of_lt_one_right (inv_pos.2 (Knot.SphereTube.rho_pos _)) (norm_squeeze_lt q)
  have hne : ∀ q q', pageTube 0 q ≠ pageTube 1 q' := fun q q' e => by
    have e' := congrArg Subtype.val e
    rw [coe_pageTube, coe_pageTube, side_zero, side_one] at e'
    have e'' := tilt.injective e'
    have a := hs q
    rw [e'', Kirby.wCoord_swapPairs, Kirby.zCoord_swapPairs] at a
    exact lt_asymm a (hs q')
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨h1, h2⟩ := Knot.SphereTube.tubeMap_injective (-1) ((sideMap 0).injective h)
    exact ⟨rfl, OpenPartialHomeomorph.univUnitBall.injOn (mem_univ w) (mem_univ w') h1, h2⟩
  · exact fun h => absurd h (hne _ _)
  · exact fun h => absurd h.symm (hne _ _)
  · intro h
    obtain ⟨h1, h2⟩ := Knot.SphereTube.tubeMap_injective (-1) ((sideMap 1).injective h)
    exact ⟨rfl, OpenPartialHomeomorph.univUnitBall.injOn (mem_univ w) (mem_univ w') h1, h2⟩

/-- The solid tori are smooth. -/
theorem contMDiff_pageTube (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (pageTube i) :=
  (sideMap i).contMDiff.comp (Knot.SphereTube.contMDiff_codRestrict
    ((Knot.SphereTube.contDiff_tubeFun (-1)).comp contDiff_squeeze)
    fun p => Knot.SphereTube.tubeFun_mem_sphere (-1) (squeeze p))

/-- The solid tori are periodic in the circle variable. -/
theorem pageTube_periodic (i : Fin 2) (t : ℝ) (w : ℂ) :
    pageTube i (t + 2 * Real.pi, w) = pageTube i (t, w) :=
  congrArg (sideMap i) (Knot.SphereTube.tubeMap_add_two_pi (-1) t _)

/-- The solid tori are immersed. -/
theorem mfderiv_pageTube_injective (i : Fin 2) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (pageTube i) p) := by
  obtain ⟨A, hA, -⟩ := preserves_pageTube i p
  have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (pageTube i) p) := fun u v h =>
    A.injective ((hA u).trans (h.trans (hA v).symm))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  exact h1

/-- The binding of the open book with annular pages, a Hopf link. -/
noncomputable def hopfBinding : Knot.Link (𝓡 3) S3 2 where
  toFun i t := pageTube i (t, 0)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (contMDiff_pageTube i) contDiff_id contDiff_const
  periodic' i t := pageTube_periodic i t 0
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (contMDiff_pageTube i) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_pageTube_injective i _)
  injective' i j s t h :=
    ⟨(pageTube_injective i j s t 0 0 h).1, (pageTube_injective i j s t 0 0 h).2.2⟩

/-- The solid tori about the binding. -/
noncomputable def hopfBindingTube : Knot.Tube hopfBinding where
  toFun := pageTube
  contMDiff' := contMDiff_pageTube
  periodic' := pageTube_periodic
  mfderiv_injective' := mfderiv_pageTube_injective
  injective' := pageTube_injective
  core' _ _ := rfl

/-- The points of the binding. -/
theorem coe_hopfBinding (i : Fin 2) (t : ℝ) :
    (hopfBinding i t : E4) = side i !₂[Real.cos t, Real.sin t, 0, 0] := by
  show side i (Knot.SphereTube.tubeFun (-1) (squeeze (t, 0))) = _
  rw [show squeeze (t, (0 : ℂ)) = (t, 0) from
    Prod.ext rfl OpenPartialHomeomorph.univUnitBall_apply_zero, Knot.SphereTube.tubeFun_zero]

/-- The binding is the zero set of `bookFun`. -/
theorem mem_hopfBinding_iff (x : S3) :
    x ∈ ⋃ i, range (hopfBinding i) ↔ bookFun x = 0 := by
  constructor
  · rintro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    rw [coe_hopfBinding]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro _
      rw [side_zero, bookFun_tilt]
      simp [Knot.SphereTube.wCoord, Complex.ext_iff]
    · intro _
      rw [side_one, bookFun_tilt, Kirby.zCoord_swapPairs]
      simp [Knot.SphereTube.wCoord, Complex.ext_iff]
  · intro h
    set y : E4 := tilt.symm x with hy
    have hx : tilt y = (x : E4) := tilt.apply_symm_apply _
    rw [← hx, bookFun_tilt] at h
    have hn : (y 0 ^ 2 + y 1 ^ 2) + (y 2 ^ 2 + y 3 ^ 2) = 1 := by
      have e : ‖y‖ = 1 := by rw [hy, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
      have e' := EuclideanSpace.norm_sq_eq y
      rw [e] at e'
      simp [Fin.sum_univ_four] at e'
      linarith
    have hc : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
      intro a b hab
      obtain ⟨t, ht⟩ := (Circle.surjOn_exp_neg_pi_pi (mem_univ
        (⟨⟨a, b⟩, by simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← pow_two,
          hab]⟩ : Circle)))
      refine ⟨t, ?_, ?_⟩
      · have e := congrArg (fun u : Circle => (u : ℂ).re) ht.2
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using e
      · have e := congrArg (fun u : Circle => (u : ℂ).im) ht.2
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using e
    rcases mul_eq_zero.1 h with h' | h'
    · have h'' := (mul_eq_zero.1 h').resolve_left two_ne_zero
      have h0 : y 0 = 0 := congrArg Complex.re h''
      have h1 : y 1 = 0 := congrArg Complex.im h''
      obtain ⟨t, ht0, ht1⟩ := hc (y 2) (y 3) (by rw [h0, h1] at hn; linarith)
      refine mem_iUnion_of_mem 1 ⟨t, Subtype.ext ?_⟩
      rw [coe_hopfBinding, side_one, ← hx, Manifold.swapPairs_apply]
      congr 1
      ext j; fin_cases j <;> simp [h0, h1, ht0, ht1]
    · have h0 : y 2 = 0 := congrArg Complex.re h'
      have h1 : y 3 = 0 := congrArg Complex.im h'
      obtain ⟨t, ht0, ht1⟩ := hc (y 0) (y 1) (by rw [h0, h1] at hn; linarith)
      refine mem_iUnion_of_mem 0 ⟨t, Subtype.ext ?_⟩
      rw [coe_hopfBinding, side_zero, ← hx]
      congr 1
      ext j; fin_cases j <;> simp [h0, h1, ht0, ht1]

/-- In the solid tori the fibration is the angle of the disc coordinate. -/
theorem bookAngle_pageTube (i : Fin 2) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    bookAngle (pageTube i (t, w)) = w / (‖w‖ : ℂ) := by
  have key : bookFun (side i (Knot.SphereTube.tubeFun (-1) (squeeze (t, w)))) =
      ((2 * (Knot.SphereTube.rho (squeeze (t, w)))⁻¹ ^ 2 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
    have e : Knot.SphereTube.zCoord (Knot.SphereTube.tubeFun (-1) (squeeze (t, w))) *
        Knot.SphereTube.wCoord (Knot.SphereTube.tubeFun (-1) (squeeze (t, w))) =
        (((Knot.SphereTube.rho (squeeze (t, w)))⁻¹ ^ 2 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
      rw [Knot.SphereTube.zCoord_tubeFun, Knot.SphereTube.wCoord_tubeFun, Knot.SphereTube.twist]
      simp only [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
      push_cast
      rw [show ((-1 : ℂ) * (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) by ring, Complex.exp_neg]
      field_simp
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [side_zero, bookFun_tilt, mul_assoc, e]; push_cast; ring
    · rw [side_one, bookFun_tilt, Kirby.zCoord_swapPairs, Kirby.wCoord_swapPairs, mul_assoc,
        mul_comm (Knot.SphereTube.wCoord _), e]
      push_cast; ring
  unfold bookAngle
  rw [coe_pageTube, key]
  have hc : 0 < 2 * (Knot.SphereTube.rho (squeeze (t, w)))⁻¹ ^ 2 * (√(1 + ‖w‖ ^ 2))⁻¹ := by
    have := Knot.SphereTube.rho_pos (squeeze (t, w))
    positivity
  generalize 2 * (Knot.SphereTube.rho (squeeze (t, w)))⁻¹ ^ 2 * (√(1 + ‖w‖ ^ 2))⁻¹ = c at hc ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.real_smul]
  have : (‖w‖ : ℂ) ≠ 0 := by simp [hw]
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

/-- The turning of the angle along `x a`, times the square of the norm of `bookFun x`. -/
noncomputable def turn (y : E4) (a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (bookFun y).re * (2 * (y 0 * quatMul y a 0 + y 1 * quatMul y a 1 -
      y 2 * quatMul y a 2 - y 3 * quatMul y a 3)) -
    (bookFun y).im * (-2 * (y 0 * quatMul y a 2 + y 2 * quatMul y a 0 +
      y 1 * quatMul y a 3 + y 3 * quatMul y a 1))

/-- The turning is linear in the coordinates in the quaternion frame, and along `x j` it is
positive. -/
theorem turn_eq (y : E4) (a : EuclideanSpace ℝ (Fin 3)) :
    turn y a = turn y (EuclideanSpace.single 0 1) * a 0 + 2 * ‖bookFun y‖ ^ 2 * a 1 +
      turn y (EuclideanSpace.single 2 1) * a 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [turn, quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three,
    bookFun_re_im]
  simp
  ring

/-- The angle is a fibre bundle of the complement of the Hopf link over the circle: rotating the
first coordinate of the tilted pair by `s` turns it by `s`. -/
theorem exists_isFiberBundle_bookAngle :
    ∃ p : ↥((⋃ i, range (hopfBinding i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = bookAngle x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hne : ∀ x : ↥((⋃ i, range (hopfBinding i))ᶜ), bookFun (x : S3) ≠ 0 :=
    fun x h => x.2 ((mem_hopfBinding_iff x.1).2 h)
  let p : ↥((⋃ i, range (hopfBinding i))ᶜ) → Circle := fun x =>
    ⟨bookAngle x, mem_sphere_zero_iff_norm.2 (bookAngle_spec (hne x)).1.2⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (bookAngle_spec (hne x)).1.1.continuousAt.comp continuous_subtype_val.continuousAt
  let R : ℝ → S3 → S3 := fun s x =>
    ⟨tilt (Manifold3.rotatePlanes s 0 (tilt.symm x)), by
      rw [mem_sphere_zero_iff_norm, tilt.norm_map, Manifold3.norm_rotatePlanes,
        tilt.symm.norm_map, mem_sphere_zero_iff_norm.1 x.2]⟩
  have hR : ∀ s (x : S3), bookFun (R s x) = (Circle.exp s : ℂ) * bookFun x := fun s x => by
    show bookFun (tilt _) = _
    conv_rhs => rw [← tilt.apply_symm_apply (x : E4)]
    rw [bookFun_tilt, bookFun_tilt, (Manifold3.coords_rotatePlanes _ _ _).1,
      (Manifold3.coords_rotatePlanes _ _ _).2, Circle.exp_zero, Circle.coe_one]
    ring
  have hT : ∀ s (x : ↥((⋃ i, range (hopfBinding i))ᶜ)),
      R s x ∈ (⋃ i, range (hopfBinding i))ᶜ := fun s x h =>
    mul_ne_zero (Circle.coe_ne_zero _) (hne x)
      ((hR s x).symm.trans ((mem_hopfBinding_iff _).1 h))
  refine ⟨p, fun x => rfl, Manifold3.isFiberBundle_of_flow p hp (fun s x => ⟨R s x, hT s x⟩) ?_
    (fun x => ?_) (fun s t x => ?_) fun s x => ?_⟩
  · exact Continuous.subtype_mk (Continuous.subtype_mk (tilt.continuous.comp
      (Manifold3.continuous_rotatePlanes.comp ((continuous_fst.prodMk continuous_const).prodMk
        (tilt.symm.continuous.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd)))))) _) _
  · refine Subtype.ext (Subtype.ext ?_)
    show tilt (Manifold3.rotatePlanes 0 0 (tilt.symm x.1)) = x.1
    rw [Manifold3.rotatePlanes_zero, tilt.apply_symm_apply]
  · refine Subtype.ext (Subtype.ext ?_)
    show tilt (Manifold3.rotatePlanes s 0 (tilt.symm (tilt _))) = tilt _
    rw [tilt.symm_apply_apply, Manifold3.rotatePlanes_add, add_zero]
  · refine Subtype.ext ?_
    show bookAngle (R s x.1) = (Circle.exp s : ℂ) * bookAngle x.1
    unfold bookAngle
    rw [hR, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]

/-- Example: the open book of the Hopf band supports the tilted contact structure. -/
theorem isSupportingOpenBook_tilted :
    Manifold3.IsSupportingOpenBook (-Manifold.sphereOrientation 3) tiltedForm hopfBinding
      bookAngle := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hθ : ∀ x : S3, bookFun x ≠ 0 → ∀ a,
      (starRingEnd ℂ (bookAngle x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) bookAngle x
        (quatFrame x a))).im = turn x a / ‖bookFun x‖ ^ 2 := by
    intro x hx a
    rw [(bookAngle_spec hx).2,
      show img x (quatFrame x a) = quatMul x a from mvfderiv_coe_quatFrame x a, turn]
  refine ⟨Nat.two_pos, ⟨fun x hx => ?_, exists_isFiberBundle_bookAngle, hopfBindingTube,
    preserves_pageTube, fun i t w hw => bookAngle_pageTube i t hw⟩, tiltedForm,
    Manifold3.ContactSanity.isContactIsotopic_self isContactForm_tiltedForm, fun i t => ?_,
    fun x hx b hb h01 h2 => ?_⟩
  · have hne : bookFun x ≠ 0 := fun h => hx ((mem_hopfBinding_iff x).2 h)
    refine ⟨(bookAngle_spec hne).1.1, (bookAngle_spec hne).1.2, fun h0 => ?_⟩
    have h := hθ x hne (EuclideanSpace.single 1 1)
    rw [turn_eq, show (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) bookAngle x
      (quatFrame x (EuclideanSpace.single 1 1))) = (0 : ℂ) by rw [h0]; rfl] at h
    simp [hne] at h
  · let u : E4 := side i !₂[Real.cos t, Real.sin t, 0, 0]
    have hd : img (hopfBinding i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (hopfBinding i) t (1 : ℝ)) =
        side i !₂[-Real.sin t, Real.cos t, 0, 0] := by
      have hc : HasDerivAt (fun t => side i (!₂[Real.cos t, Real.sin t, 0, 0] : E4))
          (side i !₂[-Real.sin t, Real.cos t, 0, 0]) t := by
        refine ((side i).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
          t ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap
          |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun j => ?_))
        fin_cases j
        · simpa using Real.hasDerivAt_cos t
        · simpa using Real.hasDerivAt_sin t
        · simpa using hasDerivAt_const t (0 : ℝ)
        · simpa using hasDerivAt_const t (0 : ℝ)
      have he : (Subtype.val : S3 → E4) ∘ hopfBinding i =
          fun t => side i (!₂[Real.cos t, Real.sin t, 0, 0] : E4) :=
        funext fun t => coe_hopfBinding i t
      have hcomp := mfderiv_comp t ((contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero)
        ((hopfBinding.contMDiff' i t).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hcomp
      exact ((DFunLike.congr_fun hcomp (1 : ℝ)).symm).trans ((he ▸ hc).deriv)
    rw [tiltedForm_apply _ _ _ rfl, hd, coe_hopfBinding]
    have hsq := Real.sin_sq_add_cos_sq t
    clear hd
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [side_zero, tilt_apply]
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · simp [side_one, tilt_apply, Manifold.swapPairs_apply]
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · have hne : bookFun x ≠ 0 := fun h => hx ((mem_hopfBinding_iff x).2 h)
    have hr : 0 < 2 * ‖bookFun x‖ ^ 2 := by positivity
    obtain ⟨g, hg⟩ := (quatFrame x).surjective (b (finCongr finrank_euclideanSpace_fin.symm 0))
    obtain ⟨h, hh⟩ := (quatFrame x).surjective (b (finCongr finrank_euclideanSpace_fin.symm 1))
    obtain ⟨k, hk⟩ := (quatFrame x).surjective (b (finCongr finrank_euclideanSpace_fin.symm 2))
    have hdet := frameDet_neg hb
    have e0 := h01 0 (by decide)
    have e1 := h01 1 (by decide)
    have himg : ∀ a, img x (quatFrame x a) = quatMul x a := fun a => mvfderiv_coe_quatFrame x a
    rw [← hg, ← hh, ← hk] at hdet
    rw [← hg] at e0
    rw [← hh] at e1
    rw [← hk] at h2
    rw [← hg, ← hh]
    rw [hθ x hne, div_eq_zero_iff, or_iff_left (by positivity), turn_eq] at e0 e1
    rw [hθ x hne, turn_eq, div_pos_iff_of_pos_right (by positivity)] at h2
    rw [himg, himg, himg, frameDet, Manifold3.det_basisFun_fin_four] at hdet
    rw [extDeriv_tiltedForm, himg, himg]
    have hn := sum_sq_of_mem_sphere_fin_four x
    have harea := tilted_area_pos hr e0 e1 h2 (by
      refine lt_of_eq_of_lt ?_ hdet
      simp only [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
      linear_combination (-((g 0 * (h 1 * k 2 - h 2 * k 1) - g 1 * (h 0 * k 2 - h 2 * k 0) +
        g 2 * (h 0 * k 1 - h 1 * k 0))) * ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 +
        (x : E4) 3 ^ 2 + 1)) * hn)
    refine mul_pos two_pos (lt_of_lt_of_eq harea ?_)
    simp only [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
    linear_combination -(g 0 * h 2 - g 2 * h 0) * hn


/-- The point of the Clifford torus of angles `a` and `b`. -/
noncomputable def torusPoint (a b : ℝ) : S3 :=
  ⟨(√2)⁻¹ • !₂[Real.cos a, Real.sin a, Real.cos b, Real.sin b], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, mul_pow]
    linear_combination (2⁻¹ : ℝ) * Real.sin_sq_add_cos_sq a + (2⁻¹ : ℝ) * Real.sin_sq_add_cos_sq b⟩

/-- The coordinates of a point of the Clifford torus. -/
theorem coe_torusPoint (a b : ℝ) :
    (torusPoint a b : E4) = (√2)⁻¹ • !₂[Real.cos a, Real.sin a, Real.cos b, Real.sin b] := rfl

/-- The values of `bookFun` on the Clifford torus. -/
theorem bookFun_torusPoint (a b : ℝ) :
    (bookFun (torusPoint a b)).re = -Real.cos (b - a) ∧ (bookFun (torusPoint a b)).im = 0 := by
  rw [(bookFun_re_im _).1, (bookFun_re_im _).2, Real.cos_sub, coe_torusPoint]
  constructor
  · simp
    field_simp
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  · simp [mul_pow]
    linear_combination (2⁻¹ : ℝ) * Real.sin_sq_add_cos_sq a -
      (2⁻¹ : ℝ) * Real.sin_sq_add_cos_sq b

/-- The closed page of angle `π`. -/
def closedPage : Set S3 := {q | bookAngle q = -1} ∪ ⋃ j, range (hopfBinding j)

/-- The page of angle `π`. -/
theorem bookAngle_eq_neg_one_iff (x : S3) :
    bookAngle x = -1 ↔ (bookFun x).im = 0 ∧ (bookFun x).re < 0 := by
  constructor
  · intro h
    have hne : bookFun x ≠ 0 := fun h0 => by simp [bookAngle, h0] at h
    have e : bookFun x = ((-‖bookFun x‖ : ℝ) : ℂ) := by
      have h' := congrArg (fun c : ℂ => (‖bookFun x‖ : ℂ) * c) h
      simp [bookAngle, hne] at h'
      rw [Complex.ofReal_neg]; exact h'
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    rw [Complex.ofReal_re] at er
    rw [Complex.ofReal_im] at ei
    exact ⟨ei, er ▸ neg_neg_iff_pos.2 (norm_pos_iff.2 hne)⟩
  · rintro ⟨h1, h2⟩
    have hne : bookFun x ≠ 0 := fun h0 => by simp [h0] at h2
    have e : bookFun x = ((bookFun x).re : ℂ) := Complex.ext rfl (by simp [h1])
    have hn : ‖bookFun x‖ = -(bookFun x).re := by
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h2, Complex.ofReal_re]
    unfold bookAngle
    rw [hn, Complex.real_smul]
    conv_lhs => rw [e]
    have : ((bookFun x).re : ℂ) ≠ 0 := by exact_mod_cast h2.ne
    push_cast
    field_simp
    simp [h2.ne]

/-- The closed page in terms of `bookFun`. -/
theorem mem_closedPage_iff (x : S3) :
    x ∈ closedPage ↔ (bookFun x).im = 0 ∧ (bookFun x).re ≤ 0 := by
  rw [closedPage, mem_union, mem_ofPred_eq, bookAngle_eq_neg_one_iff, mem_hopfBinding_iff,
    le_iff_lt_or_eq, Complex.ext_iff]
  simp
  tauto

/-- The open page in terms of `bookFun`. -/
theorem mem_page_iff (x : S3) :
    x ∈ {q | bookAngle q = -1} \ ⋃ j, range (hopfBinding j) ↔
      (bookFun x).im = 0 ∧ (bookFun x).re < 0 := by
  rw [mem_sdiff, mem_ofPred_eq, bookAngle_eq_neg_one_iff, mem_hopfBinding_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun h0 => by simp [h0] at h⟩⟩

/-- The strip about the arc. -/
noncomputable def strip (p : ℝ × ℝ) : S3 :=
  torusPoint (π - π / 2 * p.2) (π / 2 + π * p.1 - π / 2 * p.2)

/-- The point of the torus depends continuously on its angles. -/
theorem continuous_torusPoint {T : Type*} [TopologicalSpace T] {f g : T → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun p => torusPoint (f p) (g p) := by
  refine Continuous.subtype_mk (Continuous.const_smul (M := ℝ) (α := E4) ?_ _) _
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)

/-- A point of the torus determines its angles modulo `2π`. -/
theorem torusPoint_inj {a b a' b' : ℝ} (h : torusPoint a b = torusPoint a' b') :
    Circle.exp a = Circle.exp a' ∧ Circle.exp b = Circle.exp b' := by
  have e : ∀ j : Fin 4, (torusPoint a b : E4) j = (torusPoint a' b' : E4) j := fun j => by rw [h]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [coe_torusPoint] at e0 e1 e2 e3
  constructor <;> apply Subtype.ext <;> apply Complex.ext <;>
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, *]

/-- Angles of one point that differ by less than `2π` are equal. -/
theorem eq_of_exp_eq {a a' : ℝ} (h : Circle.exp a = Circle.exp a') (hd : |a - a'| < 2 * π) :
    a = a' := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have : (|(m : ℝ)|) < 1 := by
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hd
    nlinarith [Real.two_pi_pos]
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simpa [this] using hm

/-- The strip is embedded. -/
theorem strip_injOn : InjOn strip (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht0, ht1⟩ ⟨s', t'⟩ ⟨⟨hs0', hs1'⟩, ht0', ht1'⟩ h
  obtain ⟨h1, h2⟩ := torusPoint_inj h
  simp only at *
  have hπ := Real.pi_pos
  have e1 := eq_of_exp_eq h1 (by rw [abs_lt]; constructor <;> nlinarith)
  obtain rfl : t = t' := by nlinarith
  have e2 := eq_of_exp_eq h2 (by rw [abs_lt]; constructor <;> nlinarith)
  obtain rfl : s = s' := by nlinarith
  rfl

/-- The inside of the strip lies in the open page. -/
theorem strip_interior_subset :
    strip '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ {q | bookAngle q = -1} \ ⋃ j, range (hopfBinding j) := by
  rintro _ ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, -⟩, rfl⟩
  rw [mem_page_iff, strip, (bookFun_torusPoint _ _).1, (bookFun_torusPoint _ _).2]
  refine ⟨rfl, neg_neg_iff_pos.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)⟩ <;>
    nlinarith [Real.pi_pos, show (0:ℝ) < s from hs0, show s < (1:ℝ) from hs1]

/-- The ends of the strip lie on the two components of the binding. -/
theorem strip_end (u : ℝ) :
    strip (1, u) = hopfBinding 0 (-π + π / 2 * u) ∧
      strip (0, u) = hopfBinding 1 (3 * π / 2 - π / 2 * u) := by
  constructor <;> apply Subtype.ext
  · rw [coe_hopfBinding, side_zero, tilt_apply, strip, coe_torusPoint,
      show π / 2 + π * 1 - π / 2 * u = π - π / 2 * u + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, show -π + π / 2 * u = -(π - π / 2 * u) by ring, Real.cos_neg,
      Real.sin_neg]
    simp
  · rw [coe_hopfBinding, side_one, tilt_apply, strip, coe_torusPoint, Manifold.swapPairs_apply,
      show π / 2 + π * 0 - π / 2 * u = π - π / 2 * u - π / 2 by ring, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, show 3 * π / 2 - π / 2 * u = π - π / 2 * u + π / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp

/-- A point of the zero set of the imaginary part is a point of the Clifford torus. -/
theorem exists_torusPoint {x : S3} (h : (bookFun x).im = 0) :
    ∃ a ∈ Ioc (-π) π, ∃ b, x = torusPoint a b := by
  rw [(bookFun_re_im _).2] at h
  have hn := sum_sq_of_mem_sphere_fin_four x
  have hc : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 2⁻¹ → ∃ r ∈ Ioc (-π) π,
      (√2)⁻¹ * Real.cos r = p ∧ (√2)⁻¹ * Real.sin r = q := by
    intro p q hpq
    let z : ℂ := ⟨p, q⟩
    have hz : ‖z‖ = (√2)⁻¹ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply,
        inv_pow, Real.sq_sqrt (by norm_num)]
      linarith [hpq]
    refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_, ?_⟩
    · rw [← hz]; exact Complex.norm_mul_cos_arg z
    · rw [← hz]; exact Complex.norm_mul_sin_arg z
  obtain ⟨a, ha, ha0, ha1⟩ := hc ((x : E4) 0) ((x : E4) 1) (by linarith)
  obtain ⟨b, -, hb0, hb1⟩ := hc ((x : E4) 2) ((x : E4) 3) (by linarith)
  refine ⟨a, ha, b, Subtype.ext ?_⟩
  ext j
  fin_cases j <;> simp [coe_torusPoint, ha0, ha1, hb0, hb1]

/-- The middle line of the strip. -/
theorem strip_middle :
    (fun s => strip (s, 0)) '' Icc 0 1 = {x | x ∈ closedPage ∧ ∃ b, x = torusPoint π b} := by
  ext x
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨?_, π / 2 + π * s, by simp [strip]⟩
    show strip (s, 0) ∈ closedPage
    rw [mem_closedPage_iff, strip, (bookFun_torusPoint _ _).1, (bookFun_torusPoint _ _).2]
    refine ⟨rfl, neg_nonpos.2 (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)⟩ <;> nlinarith [Real.pi_pos]
  · rintro ⟨hx, b, rfl⟩
    rw [mem_closedPage_iff, (bookFun_torusPoint _ _).1] at hx
    have hc : 0 ≤ Real.cos (b - π) := neg_nonpos.1 hx.2
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, -(π / 2) ≤ b - π - m * (2 * π) ∧
        b - π - m * (2 * π) ≤ π / 2 := by
      set r := toIocMod Real.two_pi_pos (-π) (b - π)
      have hr := toIocMod_mem_Ioc Real.two_pi_pos (-π) (b - π)
      refine ⟨toIocDiv Real.two_pi_pos (-π) (b - π), ?_⟩
      have he : b - π - (toIocDiv Real.two_pi_pos (-π) (b - π) : ℝ) * (2 * π) = r := by
        rw [← zsmul_eq_mul]; exact self_sub_toIocDiv_zsmul Real.two_pi_pos (-π) (b - π)
      rw [he]
      have hcr : 0 ≤ Real.cos r := by rwa [← he, Real.cos_sub_int_mul_two_pi]
      by_contra hne
      rcases not_and_or.1 hne with h' | h' <;> push Not at h'
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -r) (by linarith)
          (by linarith [hr.1, Real.pi_pos])
        rw [Real.cos_neg] at this; linarith
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := r) h'
          (by linarith [hr.2, Real.pi_pos])
        linarith
    refine ⟨(b - π - m * (2 * π)) / π + 1 / 2, ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · have : -(1 / 2) ≤ (b - π - m * (2 * π)) / π := by
        rw [le_div_iff₀ Real.pi_pos]; linarith
      linarith
    · have : (b - π - m * (2 * π)) / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      linarith
    · have e : π / 2 + π * ((b - π - m * (2 * π)) / π + 1 / 2) = b - m * (2 * π) := by
        field_simp; ring
      simp only [strip, coe_torusPoint, mul_zero, sub_zero, e, Real.cos_sub_int_mul_two_pi,
        Real.sin_sub_int_mul_two_pi]

/-- The part of the page cut along the arc is an open disc. -/
theorem nonempty_cut_page_homeomorph :
    Nonempty (↥(({q | bookAngle q = -1} \ ⋃ j, range (hopfBinding j)) \
      ⋃ _i : Fin 1, (fun s => strip (s, 0)) '' Icc 0 1) ≃ₜ Metric.ball (0 : ℂ) 1) := by
  set P := ({q | bookAngle q = -1} \ ⋃ j, range (hopfBinding j)) \
      ⋃ _i : Fin 1, (fun s => strip (s, 0)) '' Icc 0 1
  have key : ∀ x ∈ P, ∃ a ∈ Ioo (-π) π, ∃ b, x = torusPoint a b ∧ 0 < Real.cos (b - a) := by
    rintro x ⟨hp, hm⟩
    obtain ⟨hi, hre⟩ := (mem_page_iff x).1 hp
    obtain ⟨a, ha, b, rfl⟩ := exists_torusPoint hi
    rw [(bookFun_torusPoint a b).1, neg_neg_iff_pos] at hre
    refine ⟨a, ⟨ha.1, lt_of_le_of_ne ha.2 ?_⟩, b, rfl, hre⟩
    rintro rfl
    refine hm (mem_iUnion_of_mem 0 ?_)
    rw [strip_middle]
    exact ⟨(mem_closedPage_iff _).2 ⟨hi, by
      rw [(bookFun_torusPoint π b).1]; linarith⟩, b, rfl⟩
  let G : ℂ → S3 := fun z =>
    torusPoint (2 * Real.arctan z.re) (2 * Real.arctan z.re + Real.arctan z.im)
  let H : S3 → ℂ := fun x =>
    ((√2 * (x : E4) 1 / (1 + √2 * (x : E4) 0) : ℝ) : ℂ) +
      (((x : E4) 3 * (x : E4) 0 - (x : E4) 2 * (x : E4) 1) /
        ((x : E4) 0 * (x : E4) 2 + (x : E4) 1 * (x : E4) 3) : ℝ) * Complex.I
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have hH : ∀ a b : ℝ, a ∈ Ioo (-π) π →
      H (torusPoint a b) = (Real.tan (a / 2) : ℂ) + (Real.tan (b - a) : ℂ) * Complex.I := by
    intro a b ha
    have hca : 0 < Real.cos (a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have e1 : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have e2 : 1 + Real.cos a = 2 * Real.cos (a / 2) ^ 2 := by
      rw [Real.cos_sq]; ring_nf
    obtain ⟨v0, v1, v2, v3⟩ : (torusPoint a b : E4) 0 = (√2)⁻¹ * Real.cos a ∧
        (torusPoint a b : E4) 1 = (√2)⁻¹ * Real.sin a ∧
        (torusPoint a b : E4) 2 = (√2)⁻¹ * Real.cos b ∧
        (torusPoint a b : E4) 3 = (√2)⁻¹ * Real.sin b := by simp [coe_torusPoint]
    have r1 : √2 * ((√2)⁻¹ * Real.sin a) / (1 + √2 * ((√2)⁻¹ * Real.cos a)) =
        Real.tan (a / 2) := by
      rw [mul_inv_cancel_left₀ hs2, mul_inv_cancel_left₀ hs2, e1, e2, Real.tan_eq_sin_div_cos]
      field_simp
    have r2 : ((√2)⁻¹ * Real.sin b * ((√2)⁻¹ * Real.cos a) -
        (√2)⁻¹ * Real.cos b * ((√2)⁻¹ * Real.sin a)) /
          ((√2)⁻¹ * Real.cos a * ((√2)⁻¹ * Real.cos b) +
            (√2)⁻¹ * Real.sin a * ((√2)⁻¹ * Real.sin b)) = Real.tan (b - a) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
      conv_rhs => rw [← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hs2))]
      ring
    simp only [H, v0, v1, v2, v3, r1, r2]
  have hmem : ∀ z, G z ∈ P := by
    intro z
    have h1 := Real.arctan_mem_Ioo z.re
    have h2 := Real.arctan_mem_Ioo z.im
    refine ⟨(mem_page_iff _).2 ⟨(bookFun_torusPoint _ _).2, ?_⟩, ?_⟩
    · rw [(bookFun_torusPoint _ _).1, add_sub_cancel_left, neg_neg_iff_pos]
      exact Real.cos_arctan_pos _
    · simp only [mem_iUnion, not_exists]
      intro _ h
      rw [strip_middle] at h
      obtain ⟨-, b, hb⟩ := h
      have := eq_of_exp_eq (torusPoint_inj hb).1 (by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, Real.pi_pos])
      linarith [h1.2]
  have hHG : ∀ z, H (G z) = z := by
    intro z
    have h1 := Real.arctan_mem_Ioo z.re
    rw [hH _ _ ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      show 2 * Real.arctan z.re / 2 = Real.arctan z.re by ring, add_sub_cancel_left,
      Real.tan_arctan, Real.tan_arctan, Complex.re_add_im]
  have hGH : ∀ x ∈ P, G (H x) = x := by
    intro x hx
    obtain ⟨a, ha, b, rfl, hc⟩ := key x hx
    rw [hH a b ha]
    simp only [G, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero, zero_add]
    rw [Real.arctan_tan (by linarith [ha.1]) (by linarith [ha.2]),
      show 2 * (a / 2) = a by ring]
    apply Subtype.ext
    set c := Real.arctan (Real.tan (b - a))
    have hsc : Real.sin c = Real.sin (b - a) ∧ Real.cos c = Real.cos (b - a) := by
      have hcos : Real.cos c = Real.cos (b - a) := by
        simp only [c, Real.cos_arctan]
        rw [one_div, Real.inv_sqrt_one_add_tan_sq hc]
      refine ⟨?_, hcos⟩
      have := Real.tan_arctan (Real.tan (b - a))
      rw [Real.tan_eq_sin_div_cos c, Real.tan_eq_sin_div_cos (b - a), hcos,
        div_left_inj' hc.ne'] at this
      exact this
    have eb : Real.cos (a + c) = Real.cos b ∧ Real.sin (a + c) = Real.sin b := by
      rw [Real.cos_add, Real.sin_add, hsc.1, hsc.2, ← Real.cos_add, ← Real.sin_add]
      simp
    simp [coe_torusPoint, eb]
  have hHc : ContinuousOn H P := by
    intro x hx
    obtain ⟨a, ha, b, rfl, hc⟩ := key x hx
    refine ContinuousAt.continuousWithinAt ?_
    have d1 : 1 + √2 * (torusPoint a b : E4) 0 ≠ 0 := by
      simp [coe_torusPoint]
      field_simp
      have : -1 < Real.cos a := by
        rcases (Real.neg_one_le_cos a).lt_or_eq with h | h
        · exact h
        · obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 h.symm
          have := eq_of_exp_eq (a := a) (a' := π) (by
            rw [← hk]; exact Circle.exp_eq_exp.2 ⟨k, rfl⟩)
            (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, Real.pi_pos])
          linarith [ha.2]
      linarith
    have d2 : (torusPoint a b : E4) 0 * (torusPoint a b : E4) 2 +
        (torusPoint a b : E4) 1 * (torusPoint a b : E4) 3 ≠ 0 := by
      rw [Real.cos_sub] at hc
      simp [coe_torusPoint]
      field_simp
      linarith
    have hp : ∀ j : Fin 4, Continuous fun x : S3 => (x : E4) j := fun j =>
      (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    fun_prop (disch := assumption)
  have hGc : Continuous G :=
    continuous_torusPoint (by fun_prop) (by fun_prop)
  let e : ↥P ≃ₜ ℂ :=
    { toFun := fun x => H x
      invFun := fun z => ⟨G z, hmem z⟩
      left_inv := fun x => Subtype.ext (hGH x x.2)
      right_inv := hHG
      continuous_toFun := hHc.domRestrict
      continuous_invFun := hGc.subtype_mk _ }
  exact ⟨e.trans Homeomorph.unitBall⟩

open AnalyticDiagramSanity TorusSphereMaps in
/-- The standard diagram of genus one of the three-sphere, for the doubly negated orientation,
with the basepoint `(1, 1)`. -/
noncomputable def hopfDiagram {ι : AngleTorus → S3} (hι : IsCliffordEmbedding ι) :
    AnalyticDiagram (-(-Manifold.sphereOrientation 3)) where
  genus := 1
  lowerBody := solidTorusLe
  upperBody := solidTorusGe
  Surface := AngleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  inclusion := ι
  lower := lowerCircle
  upper := upperCircle
  basepoint := AngleTorus.mk 1 1
  isDiagram := by
    rw [Manifold.Orientation.neg_neg]
    have h := (cliffordDiagram hι).isDiagram
    refine { isPointed := FloerAnalysis.isPointedHeegaardDiagram_basepoint h.isPointed ?_
             complexStructure := h.complexStructure
             lower_isSmoothEmbedding := h.lower_isSmoothEmbedding
             upper_isSmoothEmbedding := h.upper_isSmoothEmbedding
             exists_crossing := h.exists_crossing }
    refine ⟨h.complexStructure.range_eq ▸ mem_range_self _, ?_⟩
    rintro (h' | h') <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h'
    · exact absurd (congrArg Prod.snd (h.complexStructure.isEmbedding.injective hu))
        (Circle.exp_pi_ne_one)
    · exact absurd (congrArg Prod.fst (h.complexStructure.isEmbedding.injective hu))
        (Circle.exp_pi_ne_one)
  sphere_eq_const u v hu hv huv _ := sphere_eq_const hu hv huv
  marked := {AngleTorus.mk 1 1}
  nearDiagonal := NearlySymmetricTripleSanity.torusNeighbourhood
  metric := AngleTorus.flatMetric
  exists_isNearlySymmetric := by
    rw [range_lowerCircle, range_upperCircle]
    exact ⟨_, NearlySymmetricTripleSanity.isNearlySymmetric_torus⟩
  meetsEveryRegion := by
    rw [range_lowerCircle, range_upperCircle]
    exact NearlySymmetricTripleSanity.meetsEveryRegion_torus
  basepoint_mem_marked := rfl
  disjoint_closure := by
    obtain ⟨-, -, h⟩ := FloerAnalysis.TorusData.data_of_subset (z := AngleTorus.mk 1 1)
      (Q := {p | 0 < ((p 0).1 : ℂ).re ∧ 0 < ((p 0).2 : ℂ).re})
      (P := {p | 0 ≤ ((p 0).1 : ℂ).re ∧ 0 ≤ ((p 0).2 : ℂ).re})
      ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AngleTorus.continuous_fst.comp (continuous_apply 0))))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
          (AngleTorus.continuous_snd.comp (continuous_apply 0))))))
      ((isClosed_le continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AngleTorus.continuous_fst.comp (continuous_apply 0))))).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_subtype_val.comp
          (AngleTorus.continuous_snd.comp (continuous_apply 0))))))
      (fun p hp => ⟨hp.1.le, hp.2.le⟩)
      ⟨zero_lt_one.trans_eq Complex.one_re.symm, zero_lt_one.trans_eq Complex.one_re.symm⟩
      (fun p hp h => by
        have := hp.1
        rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
        norm_num at this)
      (fun p hp h => by
        have := hp.2
        rw [h, FloerAnalysis.TorusData.coe_exp_pi] at this
        norm_num at this)
    exact h

/-- The part of a half turn that the first coordinate of the straightened pair makes: none on one
component of the binding and all on the other. -/
noncomputable def turnWeight (y : E4) : ℝ :=
  1 / 2 + Real.arcsin (y 2 ^ 2 + y 3 ^ 2 - (y 0 ^ 2 + y 1 ^ 2)) / π

/-- The rotations of the planes keep the weight. -/
theorem turnWeight_rotatePlanes (a b : ℝ) (y : E4) :
    turnWeight (Manifold3.rotatePlanes a b y) = turnWeight y := by
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  simp only [turnWeight, Manifold3.rotatePlanes]
  congr 3
  simp
  linear_combination (y 2 ^ 2 + y 3 ^ 2) * hb - (y 0 ^ 2 + y 1 ^ 2) * ha

/-- The turning of the pages of the annular open book by `s`. -/
noncomputable def turnPages (s : ℝ) (x : S3) : S3 :=
  ⟨tilt (Manifold3.rotatePlanes (s * turnWeight (tilt.symm (x : E4)))
      (s * (1 - turnWeight (tilt.symm (x : E4)))) (tilt.symm (x : E4))), by
    rw [mem_sphere_zero_iff_norm, tilt.norm_map, Manifold3.norm_rotatePlanes,
      tilt.symm.norm_map, norm_eq_of_mem_sphere]⟩

/-- The turnings add. -/
theorem turnPages_add (s t : ℝ) (x : S3) : turnPages s (turnPages t x) = turnPages (s + t) x := by
  refine Subtype.ext ?_
  show tilt _ = tilt _
  simp only [turnPages, LinearIsometryEquiv.symm_apply_apply, turnWeight_rotatePlanes,
    Manifold3.rotatePlanes_add, add_mul]

/-- The turning by `0` is the identity. -/
theorem turnPages_zero (x : S3) : turnPages 0 x = x := by
  refine Subtype.ext ?_
  show tilt _ = (x : E4)
  rw [zero_mul, zero_mul, Manifold3.rotatePlanes_zero, tilt.apply_symm_apply]

/-- The turnings are continuous in the time and the point. -/
theorem continuous_turnPages : Continuous fun p : ℝ × S3 => turnPages p.1 p.2 := by
  let g : ℝ × E4 → (ℝ × ℝ) × E4 := fun p =>
    ((p.1 * turnWeight p.2, p.1 * (1 - turnWeight p.2)), p.2)
  have hw : Continuous turnWeight := by
    unfold turnWeight
    exact continuous_const.add ((Real.continuous_arcsin.comp (by fun_prop)).div_const π)
  have hg : Continuous g := by fun_prop
  have hy : Continuous fun p : ℝ × S3 => ((p.1, tilt.symm (p.2 : E4)) : ℝ × E4) :=
    continuous_fst.prodMk
      (tilt.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  exact Continuous.subtype_mk
    (tilt.continuous.comp ((Manifold3.continuous_rotatePlanes.comp hg).comp hy)) _

/-- The turnings as homeomorphisms of the sphere. -/
noncomputable def turnHomeomorph (s : ℝ) : S3 ≃ₜ S3 where
  toFun := turnPages s
  invFun := turnPages (-s)
  left_inv x := by rw [turnPages_add, neg_add_cancel, turnPages_zero]
  right_inv x := by rw [turnPages_add, add_neg_cancel, turnPages_zero]
  continuous_toFun :=
    continuous_turnPages.comp (f := fun x : S3 => (s, x)) (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    continuous_turnPages.comp (f := fun x : S3 => (-s, x)) (continuous_const.prodMk continuous_id)

/-- Example: the annular open book has a turning of its pages that fixes the binding. -/
theorem isPageTurn_turnHomeomorph :
    IsContactDiagram.IsPageTurn hopfBinding bookAngle turnHomeomorph := by
  refine ⟨continuous_turnPages, turnPages_zero, fun s x hx => Subtype.ext ?_, fun s x _ => ?_⟩
  · rw [mem_hopfBinding_iff, ← tilt.apply_symm_apply (x : E4), bookFun_tilt] at hx
    have hn : ‖tilt.symm (x : E4)‖ ^ 2 = 1 := by
      rw [tilt.symm.norm_map, norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp [Fin.sum_univ_four] at hn
    show tilt _ = (x : E4)
    conv_rhs => rw [← tilt.apply_symm_apply (x : E4)]
    congr 1
    rcases mul_eq_zero.1 hx with h | h
    · have h' := (mul_eq_zero.1 h).resolve_left two_ne_zero
      have h0 : (tilt.symm (x : E4)) 0 = 0 := congrArg Complex.re h'
      have h1 : (tilt.symm (x : E4)) 1 = 0 := congrArg Complex.im h'
      rw [h0, h1] at hn
      have hw : turnWeight (tilt.symm (x : E4)) = 1 := by
        rw [turnWeight, h0, h1, show (tilt.symm (x : E4)) 2 ^ 2 + (tilt.symm (x : E4)) 3 ^ 2 -
          ((0 : ℝ) ^ 2 + 0 ^ 2) = 1 by linarith, Real.arcsin_one]
        field_simp; ring
      ext i
      fin_cases i <;> simp [Manifold3.rotatePlanes, h0, h1, hw]
    · have h0 : (tilt.symm (x : E4)) 2 = 0 := congrArg Complex.re h
      have h1 : (tilt.symm (x : E4)) 3 = 0 := congrArg Complex.im h
      rw [h0, h1] at hn
      have hw : turnWeight (tilt.symm (x : E4)) = 0 := by
        rw [turnWeight, h0, h1, show (0 : ℝ) ^ 2 + 0 ^ 2 -
          ((tilt.symm (x : E4)) 0 ^ 2 + (tilt.symm (x : E4)) 1 ^ 2) = -1 by linarith,
          Real.arcsin_neg, Real.arcsin_one]
        field_simp; ring
      ext i
      fin_cases i <;> simp [Manifold3.rotatePlanes, h0, h1, hw]
  · have hb : bookFun (turnPages s x) = (Circle.exp s : ℂ) * bookFun x := by
      show bookFun (tilt _) = _
      conv_rhs => rw [← tilt.apply_symm_apply (x : E4)]
      rw [bookFun_tilt, bookFun_tilt, (Manifold3.coords_rotatePlanes _ _ _).1,
        (Manifold3.coords_rotatePlanes _ _ _).2]
      conv_rhs => rw [show s = s * turnWeight (tilt.symm (x : E4)) +
        s * (1 - turnWeight (tilt.symm (x : E4))) by ring, Circle.exp_add, Circle.coe_mul]
      ring
    show bookAngle (turnPages s x) = _
    unfold bookAngle
    rw [hb, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]

/-- Non-example: the monodromy of the annulus, the turning by `2π`, moves the point of equal
weights to its antipode, so the turning started there is no turning of the pages: it must start at
the identity. -/
theorem not_isPageTurn_shifted :
    ¬ IsContactDiagram.IsPageTurn hopfBinding bookAngle fun s => turnHomeomorph (s + 2 * π) := by
  intro h
  let y : E4 := (√2)⁻¹ • !₂[(1 : ℝ), 0, 1, 0]
  have hw : turnWeight y = 1 / 2 := by simp [turnWeight, y]
  have hy : ‖tilt y‖ = 1 := by
    rw [tilt.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [y, Fin.sum_univ_four]
    norm_num
  have e := congrArg (fun q : S3 => tilt.symm (q : E4))
    (h.2.1 ⟨tilt y, by rwa [mem_sphere_zero_iff_norm]⟩)
  simp only [turnHomeomorph, zero_add, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    turnPages, LinearIsometryEquiv.symm_apply_apply, hw] at e
  have e0 := congrArg (fun v : E4 => v 0) e
  rw [show 2 * π * (1 / 2) = π by ring] at e0
  simp [Manifold3.rotatePlanes, y, neg_eq_iff_add_eq_zero] at e0

/-- Non-example: turning only the first straightened plane carries each page forward but moves the
binding along itself, so it is no turning of the pages rel binding. -/
theorem not_isPageTurn_rigid (H : ℝ → S3 ≃ₜ S3)
    (hH : ∀ s x, (H s x : E4) = tilt (Manifold3.rotatePlanes s 0 (tilt.symm (x : E4)))) :
    ¬ IsContactDiagram.IsPageTurn hopfBinding bookAngle H := by
  intro h
  have e := congrArg (fun q : S3 => (tilt.symm (q : E4)) 0)
    (h.2.2.1 π _ (mem_iUnion_of_mem 0 ⟨0, rfl⟩))
  simp only [hH, tilt.symm_apply_apply, coe_hopfBinding, side_zero] at e
  simp [Manifold3.rotatePlanes, neg_eq_iff_add_eq_zero] at e

/-- Convention: the binding runs with itself, and not against: the forward push is the one taken. -/
theorem runsWith_self {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} (L : Knot.Link (𝓡 3) M n) (j : Fin n) : IsContactDiagram.RunsWith L (L j) :=
  ⟨j, id, strictMonoOn_id, fun _ _ => rfl⟩

/-- A path that follows a component against its direction does not run with the link. -/
theorem not_runsWith_anti {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Knot.Link (𝓡 3) M n) (i : Fin n)
    {ψ : ℝ → ℝ} (hψ : StrictAntiOn ψ (Icc (-1) 1)) :
    ¬ IsContactDiagram.RunsWith L fun u => L i (ψ u) := by
  rintro ⟨j, φ, hφ, hc⟩
  choose! k hk using fun u (hu : u ∈ Icc (-1 : ℝ) 1) =>
    (L.injective' i j (ψ u) (φ u) (hc u hu)).2
  have hanti : StrictAntiOn k (Icc (-1 : ℝ) 1) := fun u hu v hv huv => by
    have h2 : (k v : ℝ) * (2 * π) < (k u : ℝ) * (2 * π) := by
      rw [← hk u hu, ← hk v hv]
      linarith [hφ hu hv huv, hψ hu hv huv]
    exact_mod_cast lt_of_mul_lt_mul_right h2 (by positivity)
  have hfin : (k '' Icc (-1 : ℝ) 1).Finite :=
    (finite_Icc (k 1) (k (-1))).subset (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hanti.antitoneOn hu (right_mem_Icc.2 (by norm_num)) hu.2,
        hanti.antitoneOn (left_mem_Icc.2 (by norm_num)) hu hu.1⟩)
  exact (Icc_infinite (show (-1 : ℝ) < 1 by norm_num)) (hfin.of_finite_image hanti.injOn)

/-- Value and non-example: the great circle runs with itself in its direction and not when read
backwards. -/
theorem runsWith_greatCircle :
    IsContactDiagram.RunsWith Knot.SphereTube.greatCircle (Knot.SphereTube.greatCircle 0) ∧
      ¬ IsContactDiagram.RunsWith Knot.SphereTube.greatCircle
        fun u => Knot.SphereTube.greatCircle 0 (-u) :=
  ⟨runsWith_self _ 0, not_runsWith_anti _ 0 fun _ _ _ _ h => neg_lt_neg h⟩

/-- Non-example: the strip of the Hopf band with the second coordinate reversed, whose diagonal
is the push against the binding, is no basis of arcs. -/
theorem not_isArcBasis_reversed_strip :
    ¬ IsContactDiagram.IsArcBasis hopfBinding ({q | bookAngle q = -1} \ ⋃ i, range (hopfBinding i))
      fun _ : Fin 1 => fun q => strip (q.1, -q.2) := fun h => by
  obtain ⟨-, -, -, ha, -⟩ := h.1 0
  refine not_runsWith_anti hopfBinding 0 (ψ := fun u => -π + π / 2 * -u)
    (fun u _ v _ huv => ?_) ?_
  · have := mul_lt_mul_of_pos_left huv Real.pi_div_two_pos
    simp only
    linarith
  · obtain ⟨j, φ, hφ, hc⟩ := ha
    exact ⟨j, φ, hφ, fun u hu => ((strip_end (-u)).1).symm.trans (hc u hu)⟩

/-- Property: the arcs of a basis are disjoint and each of them is a closed interval. -/
theorem arcs_of_isArcBasis {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {P : Set M}
    {F : Fin d → ℝ × ℝ → M} (h : IsContactDiagram.IsArcBasis L P F) :
    (∀ i, Nonempty (IsContactDiagram.arc (F i) ≃ₜ Icc (0 : ℝ) 1)) ∧
      Pairwise fun i j => Disjoint (IsContactDiagram.arc (F i)) (IsContactDiagram.arc (F j)) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨hs, by norm_num⟩
  refine ⟨fun i => ?_, fun i j hij => (h.2.1 hij).mono ?_ ?_⟩
  · obtain ⟨hc, hi, -⟩ := h.1 i
    let g : Icc (0 : ℝ) 1 → M := fun s => F i (s, 0)
    have hg : Topology.IsClosedEmbedding g :=
      (hc.comp_continuous (f := fun s : Icc (0 : ℝ) 1 => ((s : ℝ), (0 : ℝ))) (by fun_prop)
        fun s => hm s s.2).isClosedEmbedding fun s t e =>
          Subtype.ext (congrArg Prod.fst (hi (hm s s.2) (hm t t.2) e))
    exact ⟨(Homeomorph.setCongr (image_eq_range _ _)).trans hg.toIsEmbedding.toHomeomorph.symm⟩
  all_goals exact image_subset_iff.2 fun s hs => mem_image_of_mem _ (hm s hs)

/-- Degenerate case: no arcs at all are a basis of a page exactly if the page is an open disc; that
it is connected is not enough. -/
theorem isArcBasis_of_no_arcs_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Knot.Link (𝓡 3) M n) (P : Set M)
    (F : Fin 0 → ℝ × ℝ → M) :
    IsContactDiagram.IsArcBasis L P F ↔ Nonempty (P ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have h : P \ ⋃ i, IsContactDiagram.arc (F i) = P := by simp
  rw [IsContactDiagram.IsArcBasis, h]
  exact ⟨fun h => h.2.2, fun h => ⟨fun i => i.elim0, fun i => i.elim0, h⟩⟩

/-- Non-example: following a turning of the pages by a homeomorphism other than the identity gives
no turning, so no other mapping class passes for the monodromy. -/
theorem not_isPageTurn_trans {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
    {H : ℝ → M ≃ₜ M} (hH : IsContactDiagram.IsPageTurn L θ H) {g : M ≃ₜ M} {q : M} (hg : g q ≠ q) :
    ¬ IsContactDiagram.IsPageTurn L θ fun t => (H t).trans g := fun h =>
  hg ((congrArg g (hH.2.1 q)).symm.trans (h.2.1 q))

/-- Non-example: a turning of the pages that is followed, after the time `s`, by a homeomorphism
other than the identity jumps there and is no turning.  So the monodromy of a turning cannot be
exchanged for another mapping class on the way. -/
theorem not_isPageTurn_jump {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
    {H : ℝ → M ≃ₜ M} (hH : IsContactDiagram.IsPageTurn L θ H) {g : M ≃ₜ M} {q : M} (hg : g q ≠ q)
    (s : ℝ) :
    ¬ IsContactDiagram.IsPageTurn L θ fun t => if t ≤ s then H t else (H t).trans g := fun h => by
  have hc : Continuous fun t : ℝ => H t ((H s).symm q) :=
    hH.1.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous fun t : ℝ =>
      (if t ≤ s then H t else (H t).trans g) ((H s).symm q) :=
    h.1.comp (f := fun t : ℝ => (t, (H s).symm q)) (continuous_id.prodMk continuous_const)
  have h1 := ((g.continuous.comp hc).tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s))
  have h2 := (hc'.tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s))
  have h3 := tendsto_nhds_unique_of_eventuallyEq h1 h2
    (eventually_nhdsWithin_of_forall fun t ht => by simp [not_le.2 (mem_Ioi.1 ht)])
  simp only [Function.comp_apply, le_refl, if_true, Homeomorph.apply_symm_apply] at h3
  exact hg h3

/-- The straightened coordinates of a point of the torus. -/
theorem tilt_symm_torusPoint (a b : ℝ) :
    tilt.symm (torusPoint a b : E4) = !₂[(Real.cos a + Real.sin b) / 2,
      (Real.cos b - Real.sin a) / 2, -(Real.sin a + Real.cos b) / 2,
      (Real.cos a - Real.sin b) / 2] := by
  apply tilt.injective
  rw [tilt.apply_symm_apply, tilt_apply, coe_torusPoint]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

/-- The weight on the two arcs, at the parameter `u / π`. -/
theorem turnWeight_eq {y : E4} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π)
    (hy : y 2 ^ 2 + y 3 ^ 2 - (y 0 ^ 2 + y 1 ^ 2) = Real.cos u) : turnWeight y = 1 - u / π := by
  rw [turnWeight, hy, ← Real.sin_pi_div_two_sub,
    Real.arcsin_sin (by linarith) (by linarith)]
  field_simp
  ring

/-- The half turn carries the far half of the upper circle to the middle line of the strip and the
pushed arc to the far half of the lower circle. -/
theorem turnPages_arcs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    turnPages π (torusPoint π (π / 2 - π * s)) = strip (s, 0) ∧
      turnPages π (strip (s, 2 * s - 1)) = torusPoint (π * s - π / 2) π := by
  have hu0 : 0 ≤ π * s := mul_nonneg Real.pi_pos.le hs.1
  have hu1 : π * s ≤ π := by nlinarith [Real.pi_pos, hs.2]
  have hsq := Real.sin_sq_add_cos_sq (π * s)
  have hl : strip (s, 2 * s - 1) = torusPoint (π / 2 + π - π * s) π := by
    simp only [strip]; congr 1 <;> ring
  have hmid : strip (s, 0) = torusPoint π (π * s + π / 2) := by
    simp only [strip]; congr 1 <;> ring
  constructor <;> apply Subtype.ext <;> apply tilt.symm.injective
  · rw [hmid]
    show tilt.symm (tilt _) = _
    rw [tilt.symm_apply_apply, turnWeight_eq hu0 hu1, tilt_symm_torusPoint, tilt_symm_torusPoint,
      show π * (1 - π * s / π) = π - π * s by field_simp,
      show π * (1 - (1 - π * s / π)) = π * s by (field_simp; ring)]
    · simp only [Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      ext i
      fin_cases i <;> simp [Manifold3.rotatePlanes, Real.cos_pi_sub, Real.sin_pi_sub] <;>
        nlinarith [hsq]
    · rw [tilt_symm_torusPoint]
      simp [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      ring
  · rw [hl]
    show tilt.symm (tilt _) = _
    rw [tilt.symm_apply_apply, turnWeight_eq hu0 hu1, tilt_symm_torusPoint, tilt_symm_torusPoint,
      show π * (1 - π * s / π) = π - π * s by field_simp,
      show π * (1 - (1 - π * s / π)) = π * s by (field_simp; ring)]
    · rw [show π / 2 + π - π * s = (π / 2 - π * s) + π by ring]
      simp only [Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi, Real.sin_pi,
        Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_sub_pi_div_two,
        Real.cos_sub_pi_div_two]
      ext i
      fin_cases i <;> simp [Manifold3.rotatePlanes, Real.cos_pi_sub, Real.sin_pi_sub] <;>
        nlinarith [hsq]
    · rw [tilt_symm_torusPoint, show π / 2 + π - π * s = (π / 2 - π * s) + π by ring]
      simp [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      ring

/-- Every angle has a representative in one of two half periods. -/
theorem exists_exp_eq (c : ℝ) : ∃ r ∈ Icc (-(π / 2)) (3 * π / 2),
    Circle.exp r = Circle.exp c := by
  refine ⟨toIcoMod Real.two_pi_pos (-(π / 2)) c, ?_, Circle.exp_eq_exp.2 ?_⟩
  · have h := toIcoMod_mem_Ico Real.two_pi_pos (-(π / 2)) c
    exact ⟨h.1, by linarith [h.2]⟩
  · refine ⟨-toIcoDiv Real.two_pi_pos (-(π / 2)) c, ?_⟩
    have h := self_sub_toIcoDiv_zsmul Real.two_pi_pos (-(π / 2)) c
    rw [zsmul_eq_mul] at h
    rw [← h]
    push_cast
    ring

open AnalyticDiagramSanity TorusSphereMaps in
/-- The standard diagram on a given Clifford embedding, with a generator, is a contact diagram of
the open book of the Hopf band. -/
theorem isContactDiagram_hopfDiagram {ι : AngleTorus → S3} (hι' : IsCliffordEmbedding ι) :
    ∃ x : (hopfDiagram hι').Generator,
      IsContactDiagram (-Manifold.sphereOrientation 3) tiltedForm (hopfDiagram hι') x := by
  have hι : IsCliffordEmbedding ι := hι'
  have hpt : ∀ a b : ℝ, ι (AngleTorus.mk (Circle.exp a) (Circle.exp b)) = torusPoint a b := by
    intro a b
    apply Subtype.ext
    rw [hι, coe_torusPoint]
    ext j
    fin_cases j <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, div_eq_inv_mul]
  let p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk (Circle.exp π) (Circle.exp π)
  refine ⟨⟨SymmetricProductSpace.mk p, ⟨p, fun i => ⟨Circle.exp π, rfl⟩, rfl⟩,
    ⟨p, fun i => ⟨Circle.exp π, rfl⟩, rfl⟩⟩, 2, hopfBinding, bookAngle,
    isSupportingOpenBook_tilted, ?_, ?_, turnHomeomorph, fun _ => strip, p,
    isPageTurn_turnHomeomorph, ⟨fun _ => ⟨?_, strip_injOn,
      strip_interior_subset, ⟨0, fun u => -π + π / 2 * u, ?_, fun u _ => (strip_end u).1⟩,
      ⟨1, fun u => 3 * π / 2 + π / 2 * u, ?_, fun u _ => ((strip_end (-u)).2).trans
        (congrArg (hopfBinding 1) (by ring))⟩⟩, ?_,
      nonempty_cut_page_homeomorph⟩, ?_, ?_, ?_, fun i => ?_, rfl⟩
  · ext q
    show _ ↔ q ∈ ⋃ i, range (hopfBinding i) ∨ 0 ≤ (bookAngle q).im
    by_cases hq : bookFun q = 0
    · refine iff_of_true ?_ (Or.inl ((mem_hopfBinding_iff q).2 hq))
      have := (bookFun_re_im q).2
      rw [hq, Complex.zero_im] at this
      show (q : E4) 2 ^ 2 + (q : E4) 3 ^ 2 ≤ (q : E4) 0 ^ 2 + (q : E4) 1 ^ 2
      linarith
    · rw [or_iff_right (fun h => hq ((mem_hopfBinding_iff q).1 h))]
      show (q : E4) 2 ^ 2 + (q : E4) 3 ^ 2 ≤ (q : E4) 0 ^ 2 + (q : E4) 1 ^ 2 ↔ _
      rw [bookAngle, Complex.smul_im, smul_eq_mul, (bookFun_re_im _).2,
        mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hq))]
      constructor <;> intro h <;> linarith
  · ext q
    show _ ↔ q ∈ ⋃ i, range (hopfBinding i) ∨ (bookAngle q).im ≤ 0
    by_cases hq : bookFun q = 0
    · refine iff_of_true ?_ (Or.inl ((mem_hopfBinding_iff q).2 hq))
      have := (bookFun_re_im q).2
      rw [hq, Complex.zero_im] at this
      show (q : E4) 0 ^ 2 + (q : E4) 1 ^ 2 ≤ (q : E4) 2 ^ 2 + (q : E4) 3 ^ 2
      linarith
    · rw [or_iff_right (fun h => hq ((mem_hopfBinding_iff q).1 h))]
      show (q : E4) 0 ^ 2 + (q : E4) 1 ^ 2 ≤ (q : E4) 2 ^ 2 + (q : E4) 3 ^ 2 ↔ _
      rw [bookAngle, Complex.smul_im, smul_eq_mul, (bookFun_re_im _).2]
      have := inv_pos.2 (norm_pos_iff.2 hq)
      constructor <;> intro h <;> nlinarith
  · exact (continuous_torusPoint (by fun_prop) (by fun_prop)).continuousOn
  · intro u _ v _ huv; have := Real.pi_pos; simp only; nlinarith
  · intro u _ v _ huv; have := Real.pi_pos; simp only; nlinarith
  · intro i j hij
    exact absurd (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) i j) hij
  · intro i
    show range (ι ∘ upperCircle i) = (fun s => strip (s, 0)) '' Icc 0 1 ∪
      turnPages π ⁻¹' ((fun s => strip (s, 0)) '' Icc 0 1)
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_exp_eq (u : ℂ).arg
      have e : (ι ∘ upperCircle i) u = torusPoint π r := by
        rw [← hpt, hr, Circle.exp_arg]; rfl
      rw [e]
      rcases le_total (π / 2) r with h | h
      · refine Or.inl ⟨(r - π / 2) / π, ⟨by bound, by rw [div_le_one Real.pi_pos]; linarith⟩, ?_⟩
        simp only [strip]
        congr 1 <;> field_simp <;> ring
      · refine Or.inr ⟨(π / 2 - r) / π, ⟨by bound, by rw [div_le_one Real.pi_pos]; linarith⟩, ?_⟩
        refine Eq.trans (turnPages_arcs ⟨by bound, by rw [div_le_one Real.pi_pos]; linarith⟩).1.symm
          ?_
        congr 2
        field_simp
        ring
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, h⟩)
      · exact ⟨Circle.exp (π / 2 + π * s), (hpt π _).trans (by simp [strip])⟩
      · refine ⟨Circle.exp (π / 2 - π * s), (hpt π _).trans ?_⟩
        exact (turnHomeomorph π).injective ((turnPages_arcs hs).1.trans h)
  · intro i
    show range (ι ∘ lowerCircle i) = (fun s => strip (s, 2 * s - 1)) '' Icc 0 1 ∪
      turnPages π '' ((fun s => strip (s, 2 * s - 1)) '' Icc 0 1)
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_exp_eq (u : ℂ).arg
      have e : (ι ∘ lowerCircle i) u = torusPoint r π := by
        rw [← hpt, hr, Circle.exp_arg]; rfl
      rw [e]
      rcases le_total (π / 2) r with h | h
      · refine Or.inl ⟨(3 * π / 2 - r) / π, ⟨by bound, by rw [div_le_one Real.pi_pos]; linarith⟩,
          ?_⟩
        simp only [strip]
        congr 1 <;> field_simp <;> ring
      · have hr : (r + π / 2) / π ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) Real.pi_pos.le, by
          rw [div_le_one Real.pi_pos]
          linarith⟩
        refine Or.inr ⟨_, ⟨_, hr, rfl⟩, ?_⟩
        rw [(turnPages_arcs hr).2]
        congr 1
        field_simp
        ring
    · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
      · refine ⟨Circle.exp (3 * π / 2 - π * s), (hpt _ π).trans ?_⟩
        simp only [strip]
        congr 1 <;> ring
      · exact ⟨Circle.exp (π * s - π / 2), (hpt _ π).trans (turnPages_arcs hs).2.symm⟩
  · show ι (AngleTorus.mk 1 1) ∈ _
    rw [← Circle.exp_zero, hpt]
    refine ⟨(mem_page_iff _).2 ⟨(bookFun_torusPoint _ _).2, by
      rw [(bookFun_torusPoint _ _).1]; norm_num⟩, ?_⟩
    simp only [mem_iUnion, not_exists]
    rintro _ ⟨⟨s, t⟩, ⟨-, ht0, ht1⟩, h⟩
    have := eq_of_exp_eq (torusPoint_inj h).1 (by
      rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos])
    nlinarith [Real.pi_pos]
  · show ι (p i) = strip (1 / 2, 0)
    rw [show strip (1 / 2, 0) = torusPoint π π from by simp [strip]; congr 1; ring, ← hpt]

open AnalyticDiagramSanity TorusSphereMaps in
/-- Example: the standard diagram of genus one of the three-sphere and its generator come from the
open book of the Hopf band, which supports the standard contact structure of the opposite
orientation, and an arc across the band. -/
theorem exists_isContactDiagram :
    ∃ (D : AnalyticDiagram (-(-Manifold.sphereOrientation 3))) (x : D.Generator),
      D.genus = 1 ∧ (∀ y : D.Generator, y = x) ∧
        IsContactDiagram (-Manifold.sphereOrientation 3) tiltedForm D x :=
  let ⟨_, _, _, _, hι, _, _, _⟩ := exists_clifford_data
  let ⟨x, h⟩ := isContactDiagram_hopfDiagram hι
  ⟨hopfDiagram hι, x, rfl, fun y => (Classical.choice (nonempty_unique_generator hι)).eq_default y
    |>.trans ((Classical.choice (nonempty_unique_generator hι)).eq_default x).symm, h⟩

open AnalyticDiagramSanity TorusSphereMaps in
/-- Value: the contact class of the standard tight structure of the three-sphere is not zero: on
this contact diagram, for every path of almost complex structures, the generator is no boundary. -/
theorem exists_isContactDiagram_not_isBoundaryGenerator :
    ∃ (D : AnalyticDiagram (-(-Manifold.sphereOrientation 3))) (x : D.Generator),
      IsContactDiagram (-Manifold.sphereOrientation 3) tiltedForm D x ∧
      ∀ J, levelDifferential (fun u v : D.Generator => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J u.1 v.1) Flavour.hat.levels
            (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2)) = 0 ∧
        ¬ IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x := by
  obtain ⟨ι, -, -, -, hι', -, -, -⟩ := exists_clifford_data
  have hι : IsCliffordEmbedding ι := hι'
  obtain ⟨x, h⟩ := isContactDiagram_hopfDiagram hι
  refine ⟨hopfDiagram hι, x, h, fun J => ?_⟩
  have hc : (fun u v : (hopfDiagram hι).Generator => levelCount SymmetricProductSpace.mk
      (range ∘ (hopfDiagram hι).lower) (range ∘ (hopfDiagram hι).upper)
      (hopfDiagram hι).basepoint J u.1 v.1) = fun _ _ _ => (0 : ZMod 2) := by
    funext u v n
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J (not_hasClassMaslovIndex_one hι u v) _
  refine ⟨?_, fun hb => ?_⟩
  · rw [hc, FlavourSanity.levelDifferential_zero]
    rfl
  obtain ⟨-, w, hw⟩ := hb
  replace hw : levelDifferential (fun u v : (hopfDiagram hι).Generator =>
      levelCount SymmetricProductSpace.mk (range ∘ (hopfDiagram hι).lower)
        (range ∘ (hopfDiagram hι).upper) (hopfDiagram hι).basepoint J u.1 v.1)
      Flavour.hat.levels w =
      Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2) := hw
  rw [hc, FlavourSanity.levelDifferential_zero] at hw
  exact Finsupp.single_ne_zero.2 one_ne_zero hw.symm

/-- A turning of the pages by a half takes no point of the page of angle `π` to a strip on it or
back from one. -/
theorem turn_ne_strip {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
    {H : ℝ → M ≃ₜ M} {F : Fin d → ℝ × ℝ → M} (hH : IsContactDiagram.IsPageTurn L θ H)
    (hb : IsContactDiagram.IsArcBasis L ({q | θ q = -1} \ ⋃ i, range (L i)) F) (i : Fin d)
    {y : ℝ × ℝ} (hy : y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) {q : M}
    (hq : q ∈ {q | θ q = -1} \ ⋃ i, range (L i)) : H π q ≠ F i y ∧ H π (F i y) ≠ q := by
  obtain ⟨-, -, hfix, hturn⟩ := hH
  have hπ : ∀ r ∉ ⋃ i, range (L i), θ (H π r) = -θ r := fun r hr => by
    rw [hturn π r hr, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have hpage : F i y ∈ ⋃ j, range (L j) ∨ θ (F i y) = -1 := by
    obtain ⟨s, u⟩ := y
    obtain ⟨⟨hs0, hs1⟩, hu⟩ := hy
    obtain ⟨-, -, hin, ⟨j, φ, -, hφ⟩, ⟨j', φ', -, hφ'⟩⟩ := hb.1 i
    rcases hs0.eq_or_lt with h0 | h0
    · exact Or.inl (mem_iUnion_of_mem j' ⟨φ' (-u), by
        rw [show s = 0 from h0.symm]
        simpa using (hφ' (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).symm⟩)
    rcases hs1.eq_or_lt with h1 | h1
    · exact Or.inl (mem_iUnion_of_mem j ⟨φ u, by rw [show s = 1 from h1]; exact (hφ u hu).symm⟩)
    exact Or.inr (hin ⟨(s, u), ⟨⟨h0, h1⟩, hu⟩, rfl⟩).1
  have hq1 : θ q = -1 := hq.1
  constructor
  · intro he
    rcases hpage with h | h
    · exact hq.2 ((H π).injective (he.trans (hfix π _ h).symm) ▸ h)
    · have h1 := hπ q hq.2
      rw [he, h, hq1] at h1
      norm_num at h1
  · intro he
    by_cases h : F i y ∈ ⋃ j, range (L j)
    · exact hq.2 (he ▸ (hfix π _ h).symm ▸ h)
    · have h1 := hπ _ h
      rw [he, hq1, hpage.resolve_left h] at h1
      norm_num at h1

/-- Property: in the form of Honda, Kazez and Matić, some homeomorphism `e` carries the page of
angle `π` to that of angle `0` and some `h` is a monodromy of the latter, both fixing the binding,
such that the upper circle is an arc with its copy and the lower circle the pushed arc with the
image of its copy under `h`; the circles meet the page of angle `π` in the arcs alone. -/
theorem exists_monodromy_of_isContactDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (hc : IsContactDiagram o α D x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (θ : M → ℂ) (e h : M ≃ₜ M)
      (a b : Fin (D.genus + 1 - 1) → Set M),
      (∀ q ∈ ⋃ i, range (L i), e q = q ∧ h q = q) ∧
      (∀ q ∉ ⋃ i, range (L i), θ (e q) = -θ q ∧ θ (h q) = θ q) ∧
      ∀ i, range (D.inclusion ∘ D.upper i) = a i ∪ e '' a i ∧
        range (D.inclusion ∘ D.lower i) = b i ∪ h '' (e '' b i) ∧
        range (D.inclusion ∘ D.upper i) ∩ ({q | θ q = -1} \ ⋃ j, range (L j)) ⊆ a i ∧
        range (D.inclusion ∘ D.lower i) ∩ ({q | θ q = -1} \ ⋃ j, range (L j)) ⊆ b i := by
  obtain ⟨n, L, θ, -, -, -, H, F, p, hH, hb, hu, hl, -, -, -⟩ := hc
  obtain ⟨-, -, hfix, hturn⟩ := id hH
  have hπ : ∀ q ∉ ⋃ i, range (L i), θ (H π q) = -θ q := fun q hq => by
    rw [hturn π q hq, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have hoff : ∀ q ∉ ⋃ i, range (L i), H π q ∉ ⋃ i, range (L i) := fun q hq hm =>
    hq ((H π).injective (hfix π _ hm) ▸ hm)
  have hsymm : ∀ q ∈ ⋃ i, range (L i), (H π).symm q = q := fun q hq =>
    (H π).symm_apply_eq.2 (hfix π q hq).symm
  have hsymm' : ∀ q ∉ ⋃ i, range (L i),
      θ ((H π).symm q) = -θ q ∧ (H π).symm q ∉ ⋃ i, range (L i) := fun q hq => by
    have h' : (H π).symm q ∉ ⋃ i, range (L i) := fun hm =>
      hq ((((H π).apply_symm_apply q).symm.trans (hfix π _ hm)) ▸ hm)
    refine ⟨?_, h'⟩
    have := hπ _ h'
    rw [(H π).apply_symm_apply] at this
    rw [this, neg_neg]
  refine ⟨n, L, θ, (H π).symm, (H π).trans (H π), fun i => IsContactDiagram.arc (F i),
    fun i => IsContactDiagram.push (F i),
    fun q hq => ⟨hsymm q hq, ?_⟩, fun q hq => ⟨(hsymm' q hq).1, ?_⟩, fun i => ?_⟩
  · show H π (H π q) = q
    rw [hfix π q hq, hfix π q hq]
  · show θ (H π (H π q)) = θ q
    rw [hπ _ (hoff q hq), hπ q hq, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = IsContactDiagram.arc (F i) ∪ (H π).symm '' IsContactDiagram.arc (F i)
    rw [hu i, Homeomorph.image_symm]
  · show _ = IsContactDiagram.push (F i) ∪
      (H π).trans (H π) '' ((H π).symm '' IsContactDiagram.push (F i))
    rw [hl i, image_image]
    exact congrArg _ (image_congr fun q _ => congrArg (H π) ((H π).apply_symm_apply q).symm)
  · rintro q ⟨hq, hqP⟩
    rw [hu i] at hq
    exact hq.resolve_right fun ⟨s, hs, he⟩ =>
      (turn_ne_strip hH hb i (y := (s, 0)) ⟨hs, by norm_num, by norm_num⟩ hqP).1 he.symm
  · rintro q ⟨hq, hqP⟩
    rw [hl i] at hq
    refine hq.resolve_right ?_
    rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
    exact (turn_ne_strip hH hb i (y := (s, 2 * s - 1))
      ⟨hs, by linarith [hs.1], by linarith [hs.2]⟩ hqP).2 he

/-- Non-example: only contact forms have contact diagrams. -/
theorem isContactForm_of_isContactDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (h : IsContactDiagram o α D x) : Manifold3.IsContactForm o α :=
  let ⟨_, _, _, hs, _⟩ := h
  isContactForm_of_isSupportingOpenBook hs

/-- Non-example: with the orientation reversed the tilted form of the three-sphere has no contact
diagram, since it is then negative. -/
theorem not_isContactDiagram_sphereOrientation
    (D : AnalyticDiagram (-Manifold.sphereOrientation 3)) (x : D.Generator) :
    ¬ IsContactDiagram (Manifold.sphereOrientation 3) tiltedForm D x := fun h => by
  have h1 := isContactForm_of_isContactDiagram h
  let q : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let n := finrank ℝ (EuclideanSpace ℝ (Fin 3))
  let e : Fin 3 ≃ Fin n := finCongr finrank_euclideanSpace_fin.symm
  let b₀ : Basis (Fin n) ℝ (TangentSpace (𝓡 3) q) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have : Nonempty (Fin n) := ⟨e 0⟩
  let b := b₀.adjustToOrientation ((Manifold.sphereOrientation 3).toFun q)
  have hb : b.orientation = (Manifold.sphereOrientation 3).toFun q :=
    Basis.orientation_adjustToOrientation _ _
  let b' := b.unitsSMul fun i => if i = e 2 then -1 else 1
  have hb' : b'.orientation = (-Manifold.sphereOrientation 3).toFun q := by
    show b'.orientation = -(Manifold.sphereOrientation 3).toFun q
    rw [← hb]
    refine (Basis.orientation_ne_iff_eq_neg b b'.orientation).1 fun he => ?_
    have hd := (Basis.orientation_eq_iff_det_pos b b').1 he.symm
    rw [Basis.det_unitsSMul_self] at hd
    simp [Finset.prod_ite_eq', apply_ite] at hd
    norm_num at hd
  have hv : (fun i => b' (e i)) = Function.update (fun i => b (e i)) 2 ((-1 : ℝ) • b (e 2)) := by
    funext i
    by_cases hi : i = 2
    · subst hi; simp [b', Basis.unitsSMul_apply, Function.update_self, Units.smul_def]
    · simp [b', Basis.unitsSMul_apply, e.injective.eq_iff, hi]
  have h2 := h1.2 q b hb
  have h3 := isContactForm_tiltedForm.2 q b' hb'
  change 0 < _ at h2
  rw [show (fun i => b' (finCongr finrank_euclideanSpace_fin.symm i)) = _ from hv,
    ContinuousAlternatingMap.map_update_smul, Function.update_eq_self] at h3
  simp only [neg_smul, one_smul, Left.neg_pos_iff] at h3
  exact lt_asymm h2 h3

/-- Property: the distinguished generator pairs every upper circle with its own push. -/
theorem exists_mem_range_of_isContactDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (h : IsContactDiagram o α D x) :
    ∃ p : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk p = x.1 ∧
      ∀ i, p i ∈ range (D.upper i) ∩ range (D.lower i) := by
  obtain ⟨_, _, _, -, -, -, H, F, p, -, -, hu, hl, -, hp, hx⟩ := h
  refine ⟨p, hx, fun i => ⟨?_, ?_⟩⟩
  · have hm := (Set.ext_iff.1 (hu i) _).2 (Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
    change F i (1 / 2, 0) ∈ _ at hm
    rw [← show D.inclusion (p i) = F i (1 / 2, 0) from hp i] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, D.isDiagram.complexStructure.isEmbedding.injective hc⟩
  · have hm := (Set.ext_iff.1 (hl i) _).2 (Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
    norm_num at hm
    rw [← show D.inclusion (p i) = F i (1 / 2, 0) from hp i] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, D.isDiagram.complexStructure.isEmbedding.injective hc⟩

/-- Property: on the page of the arcs the distinguished generator is the only one: any generator
with all its points on that page is it. -/
theorem exists_unique_generator_on_page {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (hc : IsContactDiagram o α D x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (θ : M → ℂ), Manifold3.IsSupportingOpenBook o α L θ ∧
      (∃ p, SymmetricProductSpace.mk p = x.1 ∧
        ∀ i, D.inclusion (p i) ∈ {q | θ q = -1} \ ⋃ j, range (L j)) ∧
      ∀ (y : D.Generator) (p : Fin (D.genus + 1 - 1) → D.Surface),
        SymmetricProductSpace.mk p = y.1 →
          (∀ i, D.inclusion (p i) ∈ {q | θ q = -1} \ ⋃ j, range (L j)) → y = x := by
  obtain ⟨n, L, θ, hs, -, -, H, F, p₀, hH, hb, hu, hl, -, hp₀, hx⟩ := hc
  refine ⟨n, L, θ, hs, ⟨p₀, hx, fun i => ?_⟩, fun y p hy hP => ?_⟩
  · rw [show D.inclusion (p₀ i) = F i (1 / 2, 0) from hp₀ i]
    exact (hb.1 i).2.2.1 ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨a, ha, hay⟩ := y.2.2
  obtain ⟨b, hb', hby⟩ := y.2.1
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a b).1 (hay.trans hby.symm)
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p a).1 (hy.trans hay.symm)
  have key : ∀ j, σ j = j ∧ b j = p₀ j := by
    intro j
    have hbj : D.inclusion (b j) ∈ {q | θ q = -1} \ ⋃ j, range (L j) := by
      rw [hσ]; exact hP _
    have hup : D.inclusion (b j) ∈ IsContactDiagram.arc (F (σ j)) := by
      obtain ⟨c, hc⟩ := ha (σ j)
      have hm : D.inclusion (b j) ∈ range (D.inclusion ∘ D.upper (σ j)) :=
        ⟨c, by rw [hσ]; exact congrArg D.inclusion hc⟩
      rw [hu (σ j)] at hm
      exact hm.resolve_right fun ⟨s, hs, he⟩ =>
        (turn_ne_strip hH hb _ (y := (s, 0)) ⟨hs, by norm_num, by norm_num⟩ hbj).1 he.symm
    have hlo : D.inclusion (b j) ∈ IsContactDiagram.push (F j) := by
      obtain ⟨c, hc⟩ := hb' j
      have hm : D.inclusion (b j) ∈ range (D.inclusion ∘ D.lower j) :=
        ⟨c, congrArg D.inclusion hc⟩
      rw [hl j] at hm
      refine hm.resolve_right ?_
      rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
      exact (turn_ne_strip hH hb _ (y := (s, 2 * s - 1))
        ⟨hs, by linarith [hs.1], by linarith [hs.2]⟩ hbj).2 he
    obtain ⟨s, hs, he⟩ := hup
    obtain ⟨t, ht, he'⟩ := hlo
    have m1 : (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, by norm_num, by norm_num⟩
    have m2 : (t, 2 * t - 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨ht, by linarith [ht.1], by linarith [ht.2]⟩
    have hij : σ j = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hb.2.1 hne) ⟨_, m1, he⟩ ⟨_, m2, he'⟩
    rw [hij] at he
    have e := (hb.1 j).2.1 m1 m2 (he.trans he'.symm)
    rw [Prod.mk.injEq] at e
    refine ⟨hij, D.isDiagram.complexStructure.isEmbedding.injective ?_⟩
    rw [← he, show D.inclusion (p₀ j) = F j (1 / 2, 0) from hp₀ j, show s = 1 / 2 by linarith]
  refine Subtype.ext ?_
  rw [← hby, ← hx, show b = p₀ from funext fun j => (key j).2]

end HopfBand

section AnnulusBook

open scoped Real
open Set
open FloerAnalysis SphereCircleFinger AnnulusBook
open Manifold3.SphereCircle (equator lower upper)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Analytic data of the diagram with two crossings with both basepoints among the marked points. -/
theorem exists_twoPointData :
    ∃ (B : Set AngleTorus) (V : Set (SymmetricProductSpace AngleTorus 1))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      {torusBasepoint, bigonBasepoint} ⊆ B ∧
        MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) B ∧
        Disjoint (closure V) (torus (range ∘ lowerCurve) ∪ torus (range ∘ upperCurve)) ∧
        ∃ J, IsNearlySymmetric (range ∘ lowerCurve) (range ∘ upperCurve) B V g J := by
  refine Diag.exists_analyticData isCurveFamily_lowerCurve isCurveFamily_upperCurve crosses
    (toFinite _) (disjoint_left.2 fun z hz h => ?_)
  have hz' : SphereCircleFinger.inclusion z ∉
      Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle := by
    rcases hz with rfl | rfl
    exacts [inclusion_torusBasepoint_mem.2, inclusion_bigonBasepoint_mem.2]
  obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := mem_iUnion.1 h
  · exact hz' (Or.inl (mem_iUnion_of_mem k ⟨u, (congrFun (inclusion_comp_lowerCurve k) u).symm.trans
      (congrArg SphereCircleFinger.inclusion hu)⟩))
  · exact hz' (Or.inr (mem_iUnion_of_mem k ⟨u, (congrFun (inclusion_comp_upperCurve k) u).symm.trans
      (congrArg SphereCircleFinger.inclusion hu)⟩))

/-- The diagram of the annulus book with both basepoints among the marked points. -/
noncomputable def twoPointDiagram : AnalyticDiagram (-(-SphereCircleModel.orientation)) :=
  { AnnulusBook.diagram with
    marked := exists_twoPointData.choose
    nearDiagonal := exists_twoPointData.choose_spec.choose
    metric := exists_twoPointData.choose_spec.choose_spec.choose
    exists_isNearlySymmetric := exists_twoPointData.choose_spec.choose_spec.choose_spec.2.2.2
    meetsEveryRegion := exists_twoPointData.choose_spec.choose_spec.choose_spec.2.1
    basepoint_mem_marked := exists_twoPointData.choose_spec.choose_spec.choose_spec.1 (Or.inl rfl)
    disjoint_closure := exists_twoPointData.choose_spec.choose_spec.choose_spec.2.2.1 }

/-- With the basepoint in a bigon the circles still form a diagram. -/
theorem isDiagram_bigonBasepoint : IsComplexHeegaardDiagram (-(-SphereCircleModel.orientation)) 1 1
    lower upper (fun i => SphereCircleFinger.inclusion ∘ lowerCurve i)
    (fun i => SphereCircleFinger.inclusion ∘ upperCurve i)
    (fun _ => SphereCircleFinger.inclusion bigonBasepoint) SphereCircleFinger.inclusion := by
  rw [Manifold.Orientation.neg_neg]
  exact isComplexHeegaardDiagram inclusion_bigonBasepoint_mem

/-- The same diagram with the basepoint in a bigon. -/
noncomputable def bigonDiagram : AnalyticDiagram (-(-SphereCircleModel.orientation)) :=
  { twoPointDiagram with
    basepoint := bigonBasepoint
    isDiagram := isDiagram_bigonBasepoint
    basepoint_mem_marked := exists_twoPointData.choose_spec.choose_spec.choose_spec.1 (Or.inr rfl) }

/-- With the basepoint in a bigon the diagram is no contact diagram, whatever the form and the
generator. -/
theorem not_isContactDiagram_bigonDiagram
    (α : (x : SphereCircleModel.Space) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (x : bigonDiagram.Generator) :
    ¬ IsContactDiagram (-SphereCircleModel.orientation) α bigonDiagram x := by
  rintro ⟨n, L, θ, -, hup, hlow, H, F, -, hturn, hbasis, hU, hL, hz, -, -⟩
  let k : Fin (1 + 1 - 1) := ⟨0, Nat.one_pos⟩
  let ι : AngleTorus → SphereCircleModel.Space := SphereCircleFinger.inclusion
  have hι : Topology.IsEmbedding ι := SphereCircleFinger.isSurfaceComplexStructure.isEmbedding
  have hk : ∀ i : Fin (1 + 1 - 1), i = k := fun i => Subsingleton.elim (α := Fin 1) i k
  replace hup : upper = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im} := hup
  replace hlow : lower = {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0} := hlow
  replace hU : range (upperCircle 0) =
      IsContactDiagram.arc (F k) ∪ H Real.pi ⁻¹' IsContactDiagram.arc (F k) :=
    (congrArg range (inclusion_comp_upperCurve 0)).symm.trans (hU k)
  replace hL : range (lowerCircle 0) =
      IsContactDiagram.push (F k) ∪ H Real.pi '' IsContactDiagram.push (F k) :=
    (congrArg range (inclusion_comp_lowerCurve 0)).symm.trans (hL k)
  have htorus : ∀ q, q ∈ ⋃ i, range (L i) ∨ θ q = -1 → q ∈ range ι := fun q hq =>
    subset_range_inclusion (by
      rw [hup, hlow]
      rcases hq with h | h
      · exact ⟨Or.inl h, Or.inl h⟩
      · constructor <;> right <;> simp [h])
  have hends : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 ∉ Ioo 0 1 →
      F k q ∈ ⋃ i, range (L i) := by
    rintro ⟨s, u⟩ ⟨⟨hs0, hs1⟩, hu⟩ hs
    obtain ⟨-, -, -, ⟨j, φ, -, hφ⟩, ⟨j', φ', -, hφ'⟩⟩ := hbasis.1 k
    rcases hs0.eq_or_lt with h0 | h0
    · exact mem_iUnion_of_mem j' ⟨φ' (-u), by
        rw [show s = 0 from h0.symm]
        simpa using (hφ' (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).symm⟩
    · obtain rfl : s = 1 := hs1.eq_of_not_lt fun h1 => hs ⟨h0, h1⟩
      exact mem_iUnion_of_mem j ⟨φ u, (hφ u hu).symm⟩
  have hin : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 ∈ Ioo 0 1 →
      F k q ∈ {q | θ q = -1} \ ⋃ i, range (L i) := fun q hq h =>
    (hbasis.1 k).2.2.1 ⟨q, ⟨h, hq.2⟩, rfl⟩
  have hinj : InjOn (F k) (Icc 0 1 ×ˢ Icc (-1) 1) := (hbasis.1 k).2.1
  have : Nonempty AngleTorus := ⟨bigonBasepoint⟩
  choose! f hf using fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) => htorus (F k q) (by
    by_cases h : q.1 ∈ Ioo 0 1
    exacts [Or.inr (hin q hq h).1, Or.inl (hends q hq h)])
  have hc : ContinuousOn f (Icc 0 1 ×ˢ Icc (-1) 1) :=
    hι.isInducing.continuousOn_iff.2 ((hbasis.1 k).1.congr hf)
  have hi : InjOn f (Icc 0 1 ×ˢ Icc (-1) 1) := fun q hq q' hq' h => hinj hq hq' (by
    rw [← hf q hq, ← hf q' hq', h])
  have harcs : (⋃ i, IsContactDiagram.arc (F i)) = IsContactDiagram.arc (F k) :=
    (iUnion_subset fun i => hk i ▸ Subset.rfl).antisymm (subset_iUnion_of_subset k Subset.rfl)
  have hsub : ({q | θ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, IsContactDiagram.arc (F i) ⊆ range ι :=
    fun q hq => htorus q (Or.inr hq.1.1)
  have hconn : IsPreconnected (ι ⁻¹' (({q | θ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, IsContactDiagram.arc (F i))) := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    obtain ⟨e⟩ := hbasis.2.2
    have : PreconnectedSpace (Metric.ball (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_ball 0 1).isPreconnected
    have h := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp, e.symm.range_coe, image_univ, Subtype.range_coe] at h
  have hfU : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      f q ∈ ι ⁻¹' (({q | θ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, IsContactDiagram.arc (F i)) ↔
        q.1 ∈ Ioo 0 1 ∧ q.2 ≠ 0 := by
    intro q hq
    rw [mem_preimage, hf q hq, harcs]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : q.1 ∈ Ioo 0 1 := by
        by_contra h
        exact h1.2 (hends q hq h)
      exact ⟨h3, fun h => h2 ⟨q.1, hq.1, congrArg (F k) (Prod.ext rfl h.symm)⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hin q hq h1, ?_⟩
      rintro ⟨s, hs, h⟩
      exact h2 (congrArg Prod.snd (hinj (x₁ := (s, 0)) ⟨hs, by norm_num⟩ hq h)).symm
  have hBU : ∀ q ∈ ι ⁻¹' (({q | θ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, IsContactDiagram.arc (F i)),
      q ∈ closure bigon → (∀ s ∈ Icc (0 : ℝ) 1, f (s, 2 * s - 1) ≠ q) → q ∈ bigon := by
    intro q hq hcl hpush
    obtain ⟨a, ⟨ha, ha0, ha1⟩, rfl⟩ := closure_bigon hcl
    have hpage : ι (AnnulusBook.torusPoint a) ∈ {q | θ q = -1} \ ⋃ i, range (L i) := hq.1
    have harc : ι (AnnulusBook.torusPoint a) ∉ IsContactDiagram.arc (F k) := harcs ▸ hq.2
    have h1 : ι (AnnulusBook.torusPoint a) ∉ range (upperCircle 0) := by
      rw [hU]
      rintro (h | ⟨s, hs, h⟩)
      · exact harc h
      · exact (turn_ne_strip hturn hbasis k (y := (s, 0)) ⟨hs, by norm_num⟩ hpage).1 h.symm
    have h2 : ι (AnnulusBook.torusPoint a) ∉ range (lowerCircle 0) := by
      rw [hL]
      have hs' : ∀ s ∈ Icc (0 : ℝ) 1, (s, 2 * s - 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        fun s hs => ⟨hs, by constructor <;> linarith [hs.1, hs.2]⟩
      rintro (⟨s, hs, h⟩ | ⟨_, ⟨s, hs, rfl⟩, h⟩)
      · exact hpush s hs (hι.injective ((hf _ (hs' s hs)).trans h))
      · exact (turn_ne_strip hturn hbasis k (hs' s hs) hpage).2 h
    rw [show ι (AnnulusBook.torusPoint a) = _ from inclusion_torusPoint a] at h1 h2
    have h3 : a.2 ≠ Real.sin a.1 := fun h => h1 ⟨Circle.exp a.1, by
      simp [upperCircle, h, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]⟩
    have h4 : a.2 ≠ 0 := fun h => h2 ⟨Circle.exp a.1, by simp [lowerCircle, h]⟩
    have h5 := lt_of_le_of_ne ha0 h4.symm
    have h6 := lt_of_le_of_ne ha1 h3
    refine ⟨a, ⟨⟨ha.1.lt_of_ne fun h => ?_, ha.2.lt_of_ne fun h => ?_⟩, h5, h6⟩, rfl⟩
    · rw [← h, Real.sin_zero] at h6
      exact h5.not_gt h6
    · rw [h, Real.sin_pi] at h6
      exact h5.not_gt h6
  have hz' : ι bigonBasepoint ∈ ({q | θ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := hz
  have hzU : bigonBasepoint ∈ ι ⁻¹' (({q | θ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, IsContactDiagram.arc (F i)) := ⟨hz'.1, fun h => hz'.2 (iUnion_mono (fun i => by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, 0), ⟨hs, by norm_num⟩, rfl⟩) h)⟩
  have hzB : bigonBasepoint ∈ bigon := ⟨(π / 2, 1 / 2), ⟨⟨by positivity, by
    linarith [Real.pi_pos]⟩, by norm_num, by norm_num⟩, hι.injective
      ((inclusion_torusPoint _).trans inclusion_bigonBasepoint.symm)⟩
  have hsub' : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hexp : ∀ t : Circle, Circle.exp (Complex.arg t) = t ∧
      Real.sin (Complex.arg t) = (t : ℂ).im := fun t => ⟨Circle.exp_arg t, by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]⟩
  have harc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ φ, f (s, 0) = AnnulusBook.torusPoint (φ, Real.sin φ) := by
    intro s hs
    obtain ⟨t, ht⟩ : F k (s, 0) ∈ range (upperCircle 0) := hU ▸ Or.inl ⟨s, hs, rfl⟩
    refine ⟨Complex.arg t, hι.injective ((hf (s, 0) ⟨hs, by norm_num⟩).trans (ht.symm.trans ?_))⟩
    rw [show ι (AnnulusBook.torusPoint _) = _ from inclusion_torusPoint _, (hexp t).1, (hexp t).2]
  obtain ⟨t, ht⟩ : F k (1 / 2, 0) ∈ range (upperCircle 0) := hU ▸ Or.inl ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨s, hs⟩ : F k (1 / 2, 0) ∈ range (lowerCircle 0) :=
    hL ▸ Or.inl ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨-, him, -⟩ := parameters_of_eq (hs.trans ht.symm)
  refine false_of_strip_mem_bigon hc hi (φ₀ := Complex.arg t) ((hexp t).2.trans him)
    (hι.injective ((hf (1 / 2, 0) (by norm_num)).trans (ht.symm.trans ?_))) harc fun v hv hv0 =>
      strip_mem_region hc hi (isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (hc.mono hsub')
        (hi.mono hsub')) hconn hfU isOpen_bigon hBU hzU hzB
          (fun ⟨q, hq, h⟩ => hz'.2 (mem_iUnion_of_mem k
            ⟨q, hq, (hf q hq).symm.trans (congrArg ι h)⟩)) hv hv0
  rw [show ι (AnnulusBook.torusPoint _) = _ from inclusion_torusPoint _, (hexp t).1]
  simp only [upperCircle, him]

/-- Counterexample: the basepoint is not free.  On `S² × S¹` the diagram of an open book with
annular pages, with two crossings, is a contact diagram; with its basepoint moved into one of the
two bigons it comes from no open book, no arc and no turning of the pages. -/
theorem exists_isContactDiagram_not_moved_basepoint :
    ∃ (o : Manifold.Orientation (𝓡 3) SphereCircleModel.Space)
      (α : (x : SphereCircleModel.Space) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (D : AnalyticDiagram (-o)) (x : D.Generator) (z : D.Surface)
      (hz : IsComplexHeegaardDiagram (-o) D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion z) D.inclusion) (hm : z ∈ D.marked),
      IsContactDiagram o α D x ∧ ¬ IsContactDiagram o α
        { D with basepoint := z, isDiagram := hz, basepoint_mem_marked := hm } x := by
  have hmem : SineBigon.finishGenerator.1 ∈
      torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve) := by
    rw [show range ∘ lowerCurve = range ∘ TorusSlopes.flat from funext fun k =>
        (Equiv.mulRight half).surjective.range_comp (TorusSlopes.flat k),
      show range ∘ upperCurve = range ∘ SineBigon.wave 1 from funext fun k =>
        (Equiv.mulRight half).surjective.range_comp (SineBigon.wave 1 k)]
    exact SineBigon.finishGenerator.2
  exact ⟨-SphereCircleModel.orientation, AnnulusBook.form, twoPointDiagram, ⟨_, hmem⟩,
    bigonBasepoint, isDiagram_bigonBasepoint,
    exists_twoPointData.choose_spec.choose_spec.choose_spec.1 (Or.inr rfl),
    AnnulusBook.isContactDiagram (x := ⟨_, hmem⟩) rfl, not_isContactDiagram_bigonDiagram _ _⟩

end AnnulusBook

end ContactSanity

end HeegaardFloer
