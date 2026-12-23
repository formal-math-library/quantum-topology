/-
A brane with two components, and a disc that is linked with both.
-/
import Canon.Lemmas.Supplements.SkeinCount.PiercedCylinder
import Canon.Lemmas.Manifold.IntersectionStability
import Canon.Lemmas.SkeinCount.Axial.Torus

/-!
# A brane with two components

The threefold `{|z₁| = 1, x₂ (y₂ + 1) = 1, y₃ = 0}` in `ℂ³` is Lagrangian and has two components, as
the hyperbola has two branches.  The unit disc of the first coordinate, at the point `(1, 0)`, has
its boundary on one of them.  The four-space `{z₁ = 0}` meets this disc once and may be added to the
chain of either component any number of times, so the linking numbers with the two components are
arbitrary.

## Main definitions

* `SkeinsOnBranes.TwoSheets.brane k l`: the threefold, with `k` and `l` times the four-space.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc

namespace SkeinsOnBranes.TwoSheets

open Flat (form form_apply)
open Cylinder (planar planar_apply)

/-- The parametrisation. -/
def toFun (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![(‖planar x‖⁻¹ : ℝ) • planar x, ⟨x 2, (x 2)⁻¹ - 1⟩, ((Real.log ‖planar x‖ : ℝ) : ℂ)]

/-- The first complex number of the point with the given image. -/
def firstInv (z : Fin 3 → ℂ) : ℂ :=
  Real.exp (z 2).re • z 0

/-- The inverse of the parametrisation. -/
def invFun (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(firstInv z).re, (firstInv z).im, (z 1).re]

/-- The domain of the parametrisation. -/
def space : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | planar x ≠ 0 ∧ x 2 ≠ 0}, (isOpen_ne_fun planar.continuous continuous_const).inter
    (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)⟩

/-- The product of a circle, a hyperbola and the plane. -/
def chain : Set (Fin 3 → ℂ) :=
  {z | ‖z 0‖ = 1 ∧ (z 1).re * ((z 1).im + 1) = 1}

theorem contDiffAt_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) :
    ContDiffAt ℝ ∞ toFun x := by
  obtain ⟨h1, h2⟩ := hx
  have hp : ContDiffAt ℝ ∞ planar x := planar.contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact ((hp.norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).smul hp
  · exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
      (h3.prodMk ((h3.inv h2).sub contDiffAt_const))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hp.norm ℝ h1).log (norm_ne_zero_iff.2 h1))

theorem contDiff_invFun : ContDiff ℝ ∞ invFun := by
  have h : ContDiff ℝ ∞ firstInv :=
    (Real.contDiff_exp.comp (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (2 : Fin 3)))).smul
      (contDiff_apply ℝ ℂ (0 : Fin 3))
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · exact Complex.reCLM.contDiff.comp h
  · exact Complex.imCLM.contDiff.comp h
  · exact Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (1 : Fin 3))

theorem norm_planar_invFun {z : Fin 3 → ℂ} (hz : z ∈ chain) :
    ‖planar (invFun z)‖ = Real.exp (z 2).re := by
  rw [planar_apply]
  show ‖firstInv z‖ = _
  rw [firstInv, norm_smul, hz.1, mul_one, Real.norm_eq_abs, Real.abs_exp]

theorem re_ne_zero {z : Fin 3 → ℂ} (hz : z ∈ chain) : (z 1).re ≠ 0 := fun h => by
  have := hz.2
  simp [h] at this

theorem norm_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) : ‖toFun x 0‖ = 1 := by
  show ‖(‖planar x‖⁻¹ : ℝ) • planar x‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx.1)]

/-- The circle times the hyperbola and the line is an axial Lagrangian. -/
theorem isAxial : Axial.IsAxial space chain toFun invFun where
  isClosed := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)
  add_mem z hz c := by simpa [chain] using hz
  contDiffAt _ hx := contDiffAt_toFun hx
  contDiff_inverse := contDiff_invFun
  inverse_add z t := by simp [invFun, firstInv]
  apply_mem x hx := ⟨norm_toFun hx, by
    show x 2 * ((x 2)⁻¹ - 1 + 1) = 1
    rw [sub_add_cancel, mul_inv_cancel₀ hx.2]⟩
  im_apply x _ := Complex.ofReal_im _
  inverse_mem z hz := ⟨norm_ne_zero_iff.1 ((norm_planar_invFun hz).trans_ne (Real.exp_pos _).ne'),
    re_ne_zero hz⟩
  inverse_apply x hx := by
    have h : firstInv (toFun x) = planar x := by
      show Real.exp (((Real.log ‖planar x‖ : ℝ) : ℂ)).re • (‖planar x‖⁻¹ : ℝ) • planar x = planar x
      rw [Complex.ofReal_re, Real.exp_log (norm_pos_iff.2 hx.1), smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hx.1), one_smul]
    rw [planar_apply] at h
    ext k
    fin_cases k
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · rfl
  apply_inverse z hz h2 := by
    funext k
    fin_cases k
    · show (‖planar (invFun z)‖⁻¹ : ℝ) • planar (invFun z) = z 0
      rw [norm_planar_invFun hz, planar_apply]
      show (Real.exp (z 2).re)⁻¹ • firstInv z = z 0
      rw [firstInv, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    · refine Complex.ext rfl ?_
      show (z 1).re⁻¹ - 1 = (z 1).im
      rw [inv_eq_of_mul_eq_one_right hz.2, add_sub_cancel_right]
    · show ((Real.log ‖planar (invFun z)‖ : ℝ) : ℂ) = z 2
      rw [norm_planar_invFun hz, Real.log_exp]
      exact Complex.ext rfl h2.symm
  form_eq_zero x hx v w := by
    have hd := (contDiffAt_toFun hx).differentiableAt (by simp)
    have hk (k : Fin 3) (v) : fderiv ℝ toFun x v k = fderiv ℝ (fun y => toFun y k) x v := by
      rw [fderiv_apply hd]
      rfl
    have h0 (v) := Torus.inner_fderiv_eq_zero (differentiableAt_pi.1 hd 0)
      (Filter.mem_of_superset (space.2.mem_nhds hx) fun y hy => norm_toFun hy) v
    have h2 (v) : (fderiv ℝ toFun x v 2).im = 0 := by
      rw [hk]
      have h3 := Complex.imCLM.hasFDerivAt.comp x (differentiableAt_pi.1 hd 2).hasFDerivAt
      have h4 : Complex.imCLM ∘ (fun y => toFun y 2) = fun _ => (0 : ℝ) :=
        funext fun y => Complex.ofReal_im (Real.log ‖planar y‖)
      rw [h4] at h3
      exact DFunLike.congr_fun (h3.unique (hasFDerivAt_const _ _)) v
    have h1 (v) : fderiv ℝ toFun x v 1 = v 2 • (1 - ((x 2 ^ 2)⁻¹ : ℝ) * Complex.I) := by
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) + ((t⁻¹ - 1 : ℝ) : ℂ) * Complex.I)
          (1 + ((-(x 2 ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) (x 2) :=
        Complex.ofRealCLM.hasDerivAt.add
          (((hasDerivAt_inv hx.2).sub_const 1).ofReal_comp.mul_const _)
      have h4 := HasFDerivAt.comp (f := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x h3.hasFDerivAt
        (ContinuousLinearMap.hasFDerivAt _)
      have h5 : (fun y => toFun y 1) = fun y : EuclideanSpace ℝ (Fin 3) =>
          ((y 2 : ℝ) : ℂ) + (((y 2)⁻¹ - 1 : ℝ) : ℂ) * Complex.I :=
        funext fun y => Complex.mk_eq_add_mul_I _ _
      rw [hk, h5]
      refine (DFunLike.congr_fun h4.fderiv v).trans ?_
      simp [sub_eq_add_neg]
    rw [form_apply, Fin.sum_univ_three, hk 0, hk 0,
      Torus.area_eq_zero (norm_toFun hx) (h0 v) (h0 w), h2, h2, h1, h1]
    simp
    ring

/-- A point on each component. -/
def sheet (b : Bool) : space :=
  ⟨WithLp.toLp 2 ![1, 0, bif b then 1 else -1], by
    refine ⟨?_, ?_⟩
    · rw [planar_apply]
      simp [Complex.ext_iff]
    · cases b <;> simp⟩

/-- The two points lie on different components. -/
theorem sheet_ne : (sheet true : ConnectedComponents space) ≠ sheet false := fun h => by
  have hc : Continuous fun x : space => x.1 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  obtain ⟨x, -, hx⟩ := (isPreconnected_connectedComponent.image _ hc.continuousOn).ordConnected.out
    (mem_image_of_mem _ (mem_connectedComponent (x := sheet false)))
    (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h))
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact x.2.2 hx

theorem axis_notMem (s : ℝ) (v : SkeinCount.Flat.Part) :
    Supplements.PiercedCylinder.axis v ∉ range (isAxial.brane.map s) := by
  rintro ⟨x, hx⟩
  have h := (isAxial.apply_mem x.1 x.2).1
  rw [show toFun x.1 = _ from hx] at h
  simp [Supplements.PiercedCylinder.axis, Supplements.PiercedCylinder.axisFun] at h

open Supplements.PiercedCylinder (withPart axis axisPoint contMDiff_axis isProperMap_axis
  axis_axisPoint axisPoint_axis)
open SkeinCount.Flat (Part boundary_part partOrientation)
open Cylinder (discAt discAt_apply offset norm_lt)

/-- **The brane with two components**, with the four-space `{z₁ = 0}` in its chain `k` times for the
one and `l` times for the other. -/
def brane (k l : ℤ) : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) space :=
  withPart (withPart isAxial.brane boundary_part partOrientation k (sheet true) contMDiff_axis
    isProperMap_axis axis_notMem) boundary_part partOrientation l (sheet false) contMDiff_axis
      isProperMap_axis axis_notMem

/-- The disc `z ↦ (z, 1, 0)`. -/
abbrev disc : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  discAt (1, 0)

theorem disc_mem_chain {p : Surface} : disc.toFun p ∈ chain ↔ ‖val p‖ = 1 := by
  rw [discAt_apply]
  simp [chain]

theorem disc_mem_brane {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    disc.toFun p ∈ range fun x : space => toFun x := by
  rw [isAxial.range_eq]
  refine ⟨disc_mem_chain.2 ((mem_boundary_iff p).1 hp), ?_⟩
  rw [discAt_apply]
  simp

theorem disc_notMem_chain {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    disc.toFun p ∉ chain := fun h =>
  (norm_lt hp).ne (disc_mem_chain.1 h)

/-- The two points of the chain on the disc. -/
def crossing (b : Bool) : (Axial.Chain space ⊕ Part) ⊕ Part :=
  bif b then Sum.inl (Sum.inr (axisPoint (offset (1, 0)))) else Sum.inr (axisPoint (offset (1, 0)))

variable {k l : ℤ} {s : ℝ}

theorem eq_middle {p : Surface} {w : (Axial.Chain space ⊕ Part) ⊕ Part}
    (hp : p ∈ (𝓡∂ 2).interior Surface) (h : disc.toFun p = (brane k l).chainMap s w) :
    p = Disc.middle ∧ (w = crossing true ∨ w = crossing false) := by
  have key (v : Part) (h : disc.toFun p = axis v) :
      p = Disc.middle ∧ v = axisPoint (offset (1, 0)) := by
    rw [discAt_apply] at h
    have h0 : val p = 0 := congrFun h 0
    rw [h0] at h
    exact ⟨val_injective h0, (axisPoint_axis v).symm.trans (congrArg axisPoint h.symm)⟩
  rcases w with (w | v) | v
  · exact absurd (h ▸ isAxial.chainMap_mem w) (disc_notMem_chain hp)
  · exact (key v h).imp_right fun h => Or.inl (congrArg (fun v => Sum.inl (Sum.inr v)) h)
  · exact (key v h).imp_right fun h => Or.inr (congrArg Sum.inr h)

theorem apply_middle (b : Bool) : disc.toFun Disc.middle = (brane k l).chainMap s (crossing b) := by
  refine (discAt_apply (1, 0) Disc.middle).trans
    ((axis_axisPoint (z := offset (1, 0)) rfl).symm.trans ?_)
  cases b <;> rfl

/-- The chain at the two points is the four-space. -/
theorem mfderiv_crossing (b : Bool) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ((brane k l).chainMap s) (crossing b) ν =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) axis (axisPoint (offset (1, 0))) ν := by
  cases b
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
      ((brane k l).chainMap s) (axisPoint (offset (1, 0)))) ν).symm
  · exact ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
      ((brane k l).chainMap s ∘ Sum.inl) (axisPoint (offset (1, 0)))) ν).trans
        (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
          ((brane k l).chainMap s) (Sum.inr (axisPoint (offset (1, 0))))) ν)).symm

/-- So the disc crosses it there as it does in the chain of the cylinder. -/
theorem sumDeriv_crossing (b : Bool) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) disc.toFun ((brane k l).chainMap s) Disc.middle
        (crossing b) w =
      Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) disc.toFun
        ((Supplements.PiercedCylinder.pierced 1).chainMap 0) Disc.middle
          (Sum.inr (axisPoint (offset (1, 0))) : Cylinder.Chain ⊕ Part) w :=
  congrArg₂ (fun a b : Fin 3 → ℂ => a + b) rfl ((mfderiv_crossing b w.2).trans
    (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
      ((Supplements.PiercedCylinder.pierced 1).chainMap 0) (axisPoint (offset (1, 0)))) w.2))

theorem sign_crossing (b : Bool) : Manifold.intersectionSign Disc.orientation
    (brane k l).chainOrientation Flat.ambient disc.toFun ((brane k l).chainMap s) Disc.middle
      (crossing b) = 1 := by
  have hb := Supplements.PiercedCylinder.sumDeriv_bijective 1 (1, 0) 0
  have h1 := (Manifold.intersectionSign_eq_of_frames (oA := Disc.orientation)
    (oB := (brane k l).chainOrientation) (oN := Flat.ambient) (apply_middle (s := s) b) hb
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (sumDeriv_crossing b)).2
  have h2 := (Manifold.intersectionSign_eq_of_frames (oA := Disc.orientation)
    (oB := (Supplements.PiercedCylinder.pierced 1).chainOrientation) (oN := Flat.ambient)
    (Supplements.PiercedCylinder.apply_middle 1 (1, 0) 0) hb (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) fun _ => rfl).2
  refine h1.trans (Eq.trans ?_ (h2.symm.trans (Supplements.PiercedCylinder.sign_middle 1 _ 0)))
  cases b <;> rfl

theorem isTransverse_disc : disc.IsTransverse (brane k l).toBraneFamily s := by
  have h := Cylinder.isTransverse_discAt (1, 0) 0
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => disc_mem_brane hp,
    fun p hp => ⟨(h.2.1 p hp).1.1, fun m hm => ?_⟩, fun p hp =>
    ⟨fun h => disc_notMem_chain hp.1 ?_, fun w hw => ?_⟩⟩
  · obtain ⟨m', hm'⟩ := h.1 hp.1
    have e := (h.2.1 p hp).2 m' hm'
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Cylinder.standing.map 0) m'
        (Cylinder.standing.vectorField 0 m') = Flat.real Flat.field :=
      (Cylinder.mfderiv_cylinderMap 1 m' Flat.field).trans (Cylinder.fderiv_cylinderFun_axis 1 m'.2)
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ((brane k l).map s) m
        ((brane k l).vectorField s m) = Pi.single 2 1 :=
      (isAxial.mfderiv_apply m _).trans (isAxial.fderiv_field m.2)
    have h3 : Flat.real Flat.field = Pi.single 2 1 := by
      funext k
      fin_cases k <;> simp [Flat.field, Flat.real_apply]
    exact (congrArg (fun v : Fin 3 → ℂ => LinearIndependent ℝ ![disc.partialDeriv p 1, v])
      (h1.trans (h3.trans h2.symm))).mp e
  · obtain ⟨x, hx⟩ := h
    exact hx ▸ isAxial.apply_mem x.1 x.2
  · obtain ⟨rfl, rfl | rfl⟩ := eq_middle hp.1 hw
    all_goals
      refine fun z => ((Supplements.PiercedCylinder.sumDeriv_bijective 1 (1, 0) 0).2 z).imp
        fun w hw => (sumDeriv_crossing _ w).trans hw

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain_disc : disc.LeavesChain (brane k l).toBraneFamily s :=
  isTransverse_disc.leavesChain_of_dual Flat.isTamed isAxial.symplectic_dual fun p hp =>
    (Cylinder.partialDeriv_discAt _ p 0).trans ((Cylinder.isHolomorphicAlongBoundary p hp).trans
      (congrArg Flat.mulI (Cylinder.partialDeriv_discAt _ p 1).symm))

/-- **The disc is linked `k` times with the one component and `l` times with the other.** -/
theorem linkingNumber_disc : disc.linkingNumber (brane k l) s =
    Finsupp.single (sheet true : ConnectedComponents space) k +
      Finsupp.single (sheet false : ConnectedComponents space) l := by
  classical
  let c (b : Bool) : disc.carrier × (brane k l).Chain := (Disc.middle, crossing b)
  have hc : c true ≠ c false := fun h => Sum.inl_ne_inr (congrArg Prod.snd h)
  rw [leavesChain_disc.linkingNumber_eq, NodalMap.chainCount,
    finsum_eq_sum_of_support_subset (s := {c true, c false}) _ fun q hq => ?_, Finset.sum_pair hc]
  · have hm : (Disc.middle : disc.carrier) ∈ (𝓡∂ 2).interior disc.carrier :=
      Disc.middle_mem_interior
    refine congrArg₂ (fun a b : ConnectedComponents space →₀ ℤ => a + b)
      ((if_pos hm).trans (congrArg (Finsupp.single _) ?_))
      ((if_pos hm).trans (congrArg (Finsupp.single _) ?_))
    · exact (congrArg (k * ·) (sign_crossing true)).trans (mul_one k)
    · exact (congrArg (l * ·) (sign_crossing false)).trans (mul_one l)
  · by_contra h
    refine hq ?_
    by_cases hp : q.1 ∈ (𝓡∂ 2).interior disc.carrier
    · refine (if_pos hp).trans ?_
      rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      intro h'
      obtain ⟨h1, h2⟩ := eq_middle hp h'
      refine h ?_
      rw [Finset.coe_pair]
      exact h2.imp (Prod.ext h1) (Prod.ext h1)
    · exact if_neg hp

theorem exists_isCurveAt (k l : ℤ) : ∃ A, disc.IsCurveAt (brane k l).toBraneFamily A 0 := by
  obtain ⟨z, -, hz, -⟩ := Cylinder.hasClass_discAt (1, 0) 0
  have ha := Cylinder.pairing_discAt_pos (1, 0)
  exact ⟨_, ⟨{ disc with
    mapsTo_boundary := fun _ hp => disc_mem_brane hp
    mapsTo_elliptic := fun _ h => absurd h (Finset.notMem_empty _)
    isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := disc) (fun q _ => (ha q).le)
      ⟨p, mem_connectedComponent, ha p⟩).ne' }, rfl⟩, z, fun _ hp => disc_mem_brane hp, hz, rfl⟩

/-- The family with this disc alone. -/
abbrev family (k l : ℤ) : CurveFamily (brane k l) (exists_isCurveAt k l).choose where
  Label := Unit
  curve _ := disc
  eq_of_isomorphic _ _ _ := rfl
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt _ := ⟨0, (exists_isCurveAt k l).choose_spec⟩
  isCurveAt_time _ _ _ := (exists_isCurveAt k l).choose_spec

end SkeinsOnBranes.TwoSheets
