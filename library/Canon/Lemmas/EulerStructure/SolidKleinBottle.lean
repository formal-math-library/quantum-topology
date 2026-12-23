/-
The open solid Klein bottle and the twist of a vector field along its core.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.WindingHomCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The open solid Klein bottle

The quotient of `ℝ × ℂ` by the powers of `(θ, r) ↦ (θ + 2π, r̄)` is a three-manifold that is not
orientable: the core `r = 0` turns the orientation over.

## Main definitions

* `SolidKleinBottle.Space`, `SolidKleinBottle.proj`: the manifold and its coordinates.
* `SolidKleinBottle.fieldOf F`: the vector field with the coordinates `F`.
-/

open scoped Manifold ContDiff Topology
open Set AlgebraicTopology

noncomputable section

namespace SolidKleinBottle

/-- Turning `k` times along the core. -/
def turn (k : ℤ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + k * (2 * Real.pi), (Complex.conjLIE ^ k) p.2)

/-- The turns form an action of the integers. -/
abbrev action : MulAction (Multiplicative ℤ) (ℝ × ℂ) where
  smul k := turn k.toAdd
  one_smul p := Prod.ext (by simp [HSMul.hSMul, turn]) (by simp [HSMul.hSMul, turn])
  mul_smul k l p := by
    refine Prod.ext ?_ ?_
    · simp [HSMul.hSMul, turn]
      ring
    · simp [HSMul.hSMul, turn, zpow_add]

attribute [local instance] action

theorem smul_eq (k : Multiplicative ℤ) (p : ℝ × ℂ) : k • p = turn k.toAdd p := rfl

/-- A turn is smooth. -/
theorem contDiff_turn (k : ℤ) : ContDiff ℝ ∞ (turn k) :=
  (contDiff_fst.add contDiff_const).prodMk
    ((Complex.conjLIE ^ k : ℂ ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv.contDiff.comp contDiff_snd)

instance : ContinuousConstSMul (Multiplicative ℤ) (ℝ × ℂ) :=
  ⟨fun k => (contDiff_turn k.toAdd).continuous⟩

instance : IsCancelSMul (Multiplicative ℤ) (ℝ × ℂ) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun k p h => by
    have h1 := congrArg Prod.fst h
    simpa [smul_eq, turn, Real.pi_ne_zero] using h1

instance : ProperlyDiscontinuousSMul (Multiplicative ℤ) (ℝ × ℂ) where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨B, hB⟩ := (hK.union hL).exists_bound_of_continuousOn (f := Prod.fst)
      continuous_fst.continuousOn
    refine Set.Finite.subset ((Set.finite_Icc (-⌈B⌉) ⌈B⌉).preimage
      Multiplicative.toAdd.injective.injOn) fun k hk => ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hk
    have h1 := abs_le.1 (hB p (.inl hp))
    have h2 := abs_le.1 (hB (k • p) (.inr hq))
    simp only [smul_eq, turn] at h2
    have h3 := Real.two_le_pi
    have h4 := Int.le_ceil B
    refine ⟨?_, ?_⟩
    · by_contra! h
      have h5 : (k.toAdd : ℝ) < -⌈B⌉ := by exact_mod_cast h
      nlinarith
    · by_contra! h
      have h5 : (⌈B⌉ : ℝ) < k.toAdd := by exact_mod_cast h
      nlinarith

/-- The open solid Klein bottle. -/
def Space : Type := MulAction.orbitRel.Quotient (Multiplicative ℤ) (ℝ × ℂ)

instance : TopologicalSpace Space :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient (Multiplicative ℤ) (ℝ × ℂ)))

instance : T2Space Space :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (Multiplicative ℤ) (ℝ × ℂ)))

instance : ChartedSpace (ℝ × ℂ) Space :=
  inferInstanceAs (ChartedSpace (ℝ × ℂ)
    (MulAction.orbitRel.Quotient (Multiplicative ℤ) (ℝ × ℂ)))

instance : IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ Space :=
  MulAction.isManifold_orbitRelQuotient fun k => (contDiff_turn k.toAdd).contMDiff

/-- The coordinates of the solid Klein bottle. -/
def proj : ℝ × ℂ → Space := Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (ℝ × ℂ))

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ proj :=
  MulAction.isLocalDiffeomorph_quotientMk fun k => (contDiff_turn k.toAdd).contMDiff

/-- The coordinates are a covering. -/
theorem isCoveringMap_proj : IsCoveringMap proj :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Multiplicative ℤ)
    (E := ℝ × ℂ)).isCoveringMap

/-- The points with the same image. -/
theorem proj_eq_iff (p q : ℝ × ℂ) : proj p = proj q ↔
    ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), (Complex.conjLIE ^ k) p.2) := by
  refine eq_comm.trans (Quotient.eq''.trans ⟨fun ⟨k, hk⟩ => ⟨k.toAdd, hk.symm⟩,
    fun ⟨k, hk⟩ => ⟨.ofAdd k, hk.symm⟩⟩)

/-! ### Vector fields -/

/-- The vector field with the coordinates `F`. -/
def fieldOf (F : ℝ × ℂ → ℝ × ℂ) (x : Space) : TangentSpace 𝓘(ℝ, ℝ × ℂ) x :=
  show ℝ × ℂ from mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj (Quotient.out x) (F (Quotient.out x))

variable {F : ℝ × ℂ → ℝ × ℂ}

/-- The field at a point with given coordinates. -/
theorem fieldOf_proj (hF : ∀ (k : ℤ) p, F (turn k p) = ((F p).1, (Complex.conjLIE ^ k) (F p).2))
    (p : ℝ × ℂ) : fieldOf F (proj p) = mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj p (F p) := by
  obtain ⟨k, hk⟩ := (proj_eq_iff p _).1 (Quotient.out_eq (proj p)).symm
  have hd : HasFDerivAt (turn k) ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((Complex.conjLIE ^ k : ℂ ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)) p :=
    (hasFDerivAt_fst.add_const _).prodMk
      ((Complex.conjLIE ^ k : ℂ ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv.hasFDerivAt.comp p
        hasFDerivAt_snd)
  have h := ((isLocalDiffeomorph_proj.contMDiff (turn k p)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt
  rw [show proj ∘ turn k = proj from funext fun q => ((proj_eq_iff q _).2 ⟨k, rfl⟩).symm] at h
  rw [h.mfderiv]
  show (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj (Quotient.out (proj p))
    (F (Quotient.out (proj p))) : ℝ × ℂ) = _
  rw [show Quotient.out (proj p) = turn k p from hk, hF]
  rfl

/-- A field with continuous coordinates and without zeros. -/
theorem isRelativeVectorField_fieldOf (hc : Continuous F) (h0 : ∀ p, F p ≠ 0)
    (hF : ∀ (k : ℤ) p, F (turn k p) = ((F p).1, (Complex.conjLIE ^ k) (F p).2)) :
    SmoothEulerStructure.IsRelativeVectorField 𝓘(ℝ, ℝ × ℂ) (fieldOf F) := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(isCoveringMap_proj.isQuotientMap Quotient.mk_surjective).continuous_iff]
    refine ((isLocalDiffeomorph_proj.contMDiff.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (f := fun q : ℝ × ℂ => (q, F q)) (continuous_id.prodMk hc))).congr fun p => ?_
    exact congrArg (Bundle.TotalSpace.mk (proj p)) (fieldOf_proj hF p).symm
  · obtain ⟨p, rfl⟩ : ∃ p, proj p = x := Quotient.mk_surjective x
    have h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj p) := by
      rw [← (isLocalDiffeomorph_proj p).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ContinuousLinearEquiv.injective _
    exact h0 p (h ((fieldOf_proj hF p).symm.trans (hx.trans (map_zero _).symm)))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-! ### The twist along the core -/

/-- The coordinates of the twisted field. -/
def twisted (p : ℝ × ℂ) : ℝ × ℂ :=
  (Real.cos (Real.pi * min ‖p.2‖ 1), (Real.pi * Real.sinc (Real.pi * min ‖p.2‖ 1)) • p.2)

/-- The field that runs against the core. -/
theorem isRelativeVectorField_straight :
    SmoothEulerStructure.IsRelativeVectorField 𝓘(ℝ, ℝ × ℂ) (fieldOf fun _ => (-1, 0)) :=
  isRelativeVectorField_fieldOf continuous_const (fun _ h => by simpa using congrArg Prod.fst h)
    fun k _ => by simp

theorem twisted_turn (k : ℤ) (p : ℝ × ℂ) :
    twisted (turn k p) = ((twisted p).1, (Complex.conjLIE ^ k) (twisted p).2) := by
  simp only [twisted, turn, LinearIsometryEquiv.norm_map, map_smul]

/-- The twisted field. -/
theorem isRelativeVectorField_twisted :
    SmoothEulerStructure.IsRelativeVectorField 𝓘(ℝ, ℝ × ℂ) (fieldOf twisted) := by
  refine isRelativeVectorField_fieldOf ?_ (fun p h => ?_) twisted_turn
  · have := Real.continuous_sinc
    unfold twisted
    fun_prop
  · have h1 : Real.cos (Real.pi * min ‖p.2‖ 1) = 0 := congrArg Prod.fst h
    have h2 : (Real.pi * Real.sinc (Real.pi * min ‖p.2‖ 1)) • p.2 = 0 := congrArg Prod.snd h
    have hm : Real.pi * min ‖p.2‖ 1 ≠ 0 := fun h0 => by simp [h0] at h1
    have hp : p.2 ≠ 0 := fun h0 => hm (by simp [h0])
    have h3 := (mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hp)).resolve_left Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hm, div_eq_zero_iff] at h3
    simpa [h1, h3.resolve_right hm] using Real.sin_sq_add_cos_sq (Real.pi * min ‖p.2‖ 1)

/-- **The twist.**  The twisted field is the straight field turned over about the core. -/
theorem fieldOf_twisted :
    (∀ (θ : ℝ) (r : ℂ), ‖r‖ ≤ 1 →
      fieldOf (fun _ => (-1, 0)) (proj (θ, r)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj (θ, r) (-1, 0) ∧
        fieldOf twisted (proj (θ, r)) = mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj (θ, r)
          (Real.cos (Real.pi * ‖r‖), ((Real.sin (Real.pi * ‖r‖) / ‖r‖ : ℝ) : ℂ) * r)) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → proj p ≠ x) → fieldOf twisted x = fieldOf (fun _ => (-1, 0)) x := by
  have hs : ∀ p, fieldOf (fun _ => (-1, 0)) (proj p) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) proj p (-1, 0) := fieldOf_proj fun k _ => by simp
  refine ⟨fun θ r hr => ⟨hs _, (fieldOf_proj twisted_turn _).trans (congrArg _ ?_)⟩, fun x hx => ?_⟩
  · rw [twisted, min_eq_left hr, ← Complex.real_smul]
    rcases eq_or_ne r 0 with rfl | h0
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 h0))]
      congr 2
      field_simp [Real.pi_ne_zero, norm_ne_zero_iff.2 h0]
  · obtain ⟨p, rfl⟩ : ∃ p, proj p = x := Quotient.mk_surjective x
    have hp : 1 ≤ ‖p.2‖ := (not_le.1 fun h => hx p h rfl).le
    rw [fieldOf_proj twisted_turn, hs, twisted, min_eq_right hp]
    simp [Real.sinc_of_ne_zero Real.pi_ne_zero]

/-! ### Turns along the core -/

/-- The angle along the core. -/
def angle : C(Space, Circle) where
  toFun := Quotient.lift (fun p : ℝ × ℂ => Circle.exp p.1) fun p q h => by
    obtain ⟨k, hk⟩ := (proj_eq_iff p q).1 (Quotient.sound h)
    rw [hk, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    fun_prop

/-- The angle has a winding homomorphism. -/
theorem exists_winding :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ,
      IsWindingHom (fun x => (angle x : ℂ)) α := by
  obtain ⟨β, hβ⟩ := exists_addEquiv_isWindingHom_circle
  exact ⟨_, hβ.comp_continuousMap angle⟩

/-- The core as a singular simplex. -/
def core : C(stdSimplex ℝ (Fin 2), Space) :=
  ⟨fun x => proj (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0), isCoveringMap_proj.continuous.comp
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).prodMk
      continuous_const)⟩

variable {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}

/-- The core winds once. -/
theorem winding_core (hα : IsWindingHom (fun x => (angle x : ℂ)) α) :
    α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
      (singularChainComplexB.ofSimplex ℤ 1 core)) = 1 := by
  have h := hα.2.2 core ⟨fun x => (x : Fin 2 → ℝ) 1,
    (continuous_apply 1).comp continuous_subtype_val⟩ ?_ fun s => ?_
  · simp at h
    exact_mod_cast h
  · exact (proj_eq_iff _ _).2 ⟨1, by simp⟩
  · show ((Circle.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    push_cast
    rfl

/-- **A solid torus does not wind once**: its knot would turn the orientation over. -/
theorem winding_ne_one (hα : IsWindingHom (fun x => (angle x : ℂ)) α) {V : ℝ × ℂ → Space}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ V)
    (hper : ∀ t w, V (t + 2 * Real.pi, w) = V (t, w)) {σ : C(stdSimplex ℝ (Fin 2), Space)}
    (hσ : ∀ x, σ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) :
    α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ)) ≠ 1 := by
  intro h1
  have hVc : Continuous V := hd.contMDiff.continuous
  obtain ⟨p₀, hp₀⟩ : ∃ p, proj p = V 0 := Quotient.mk_surjective _
  obtain ⟨P, ⟨-, hP⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts ⟨V, hVc⟩ 0 p₀ hp₀
  have hPV : ∀ p, proj (P p) = V p := fun p => congrFun hP p
  -- one turn along the knot
  have hturn : P (2 * Real.pi, 0) = turn 1 (P 0) := by
    obtain ⟨k, hk⟩ := (proj_eq_iff (P 0) (P (2 * Real.pi, 0))).1 (by
      rw [hPV, hPV]
      exact (zero_add (2 * Real.pi) ▸ hper 0 0).symm)
    have h := hα.2.2 σ ⟨fun x => (P (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)).1 / (2 * Real.pi),
      (continuous_fst.comp (P.continuous.comp ((continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)).prodMk continuous_const))).div_const _⟩
      ?_ fun x => ?_
    · rw [h1] at h
      have hk1 := congrArg Prod.fst hk
      simp only [ContinuousMap.coe_mk] at h
      have hk2 : k = 1 := by
        simp at h
        rw [← sub_div, hk1, Prod.mk_zero_zero, add_sub_cancel_left,
          mul_div_cancel_right₀ _ (by positivity)] at h
        exact_mod_cast h.symm
      rw [hk, hk2]
      rfl
    · rw [hσ, hσ]
      simpa using (hper 0 0).symm
    · rw [hσ, ← hPV]
      show ((Circle.exp (P (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)).1 : Circle) : ℂ) = _
      rw [Circle.coe_exp]
      congr 1
      simp only [ContinuousMap.coe_mk]
      push_cast
      field_simp [Real.pi_ne_zero]
  have hall : (fun p : ℝ × ℂ => P (p.1 + 2 * Real.pi, p.2)) = fun p => turn 1 (P p) := by
    refine isCoveringMap_proj.eq_of_comp_eq (P.continuous.comp (by fun_prop))
      ((contDiff_turn 1).continuous.comp P.continuous) (funext fun p => ?_) 0 (by simpa using hturn)
    show proj (P _) = proj (turn 1 (P p))
    rw [hPV, hper, ← (proj_eq_iff (P p) (turn 1 (P p))).2 ⟨1, rfl⟩, hPV]
  -- the determinant of the lift changes sign
  have hPl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ P := fun p =>
    .of_comp_left P.continuous.continuousAt (isLocalDiffeomorph_proj _) (hP ▸ hd p)
  have hPd : ContDiff ℝ ∞ P := hPl.contMDiff.contDiff
  have hdet : Continuous fun p => (fderiv ℝ P p).det :=
    ContinuousLinearMap.continuous_det.comp (hPd.continuous_fderiv (by simp))
  have hne : ∀ p, (fderiv ℝ P p).det ≠ 0 := fun p => by
    have h := (hPl p).mfderivToContinuousLinearEquiv_coe (by simp)
    rw [mfderiv_eq_fderiv] at h
    rw [← h]
    exact ((((hPl p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.isUnit_det').ne_zero)
  have hT : (fderiv ℝ P (2 * Real.pi, 0)).det = -(fderiv ℝ P 0).det := by
    have e1 : HasFDerivAt (fun p : ℝ × ℂ => P (p.1 + 2 * Real.pi, p.2))
        (fderiv ℝ P (0 + 2 * Real.pi, 0)) 0 :=
      (((hPd.differentiable (by simp) _).hasFDerivAt.comp (0 : ℝ × ℂ)
        ((hasFDerivAt_fst.add_const _).prodMk hasFDerivAt_snd)).congr_fderiv
          (ContinuousLinearMap.ext fun v => rfl))
    have e2 : HasFDerivAt (fun p : ℝ × ℂ => turn 1 (P p))
        (((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
          (fderiv ℝ P 0)) 0 :=
      HasFDerivAt.comp (0 : ℝ × ℂ) (g := turn 1) ((hasFDerivAt_fst.add_const _).prodMk
        (Complex.conjCLE.hasFDerivAt.comp (P 0) hasFDerivAt_snd))
        (hPd.differentiable (by simp) _).hasFDerivAt
    rw [hall] at e1
    rw [← zero_add (2 * Real.pi), e1.unique e2]
    refine (LinearMap.det_comp _ _).trans ?_
    rw [show LinearMap.det (((ContinuousLinearMap.id ℝ ℝ).prodMap
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = -1 from
      (LinearMap.det_prodMap (LinearMap.id (R := ℝ) (M := ℝ)) Complex.conjAe.toLinearMap).trans
        (by rw [LinearMap.det_id, one_mul, Complex.det_conjAe])]
    exact neg_one_mul _
  have h0 : (0 : ℝ) ∈ range fun p => (fderiv ℝ P p).det := by
    rcases le_total 0 (fderiv ℝ P 0).det with h | h
    · exact mem_range_of_exists_le_of_exists_ge hdet ⟨_, hT.le.trans (neg_nonpos.2 h)⟩ ⟨0, h⟩
    · exact mem_range_of_exists_le_of_exists_ge hdet ⟨0, h⟩ ⟨_, (neg_nonneg.2 h).trans hT.ge⟩
  obtain ⟨p, hp⟩ := h0
  exact hne p hp

end SolidKleinBottle
