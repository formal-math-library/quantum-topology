/-
Tests for embedded contact homology over the field with two elements.
-/
import Canon.EmbeddedContact.Homology
import Canon.EmbeddedContact.Current.Sanity
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Cylinder
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Generator
import Canon.Lemmas.EmbeddedContact.TorusForm
import Canon.Manifold3.ReebOrbit.Sanity
import Canon.MonopoleFloer.FloerComplex.Sanity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Geometry.Manifold.Complex
import Canon.Lemmas.EmbeddedContact.EllipticOrbits.Homology
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Models.FurtherNotions.EllipsoidSphere
import Canon.Lemmas.EmbeddedContact.Hyperboloid.MultiplePlane
import Canon.Lemmas.Manifold3.ContactOrientation

/-!
# Tests for embedded contact homology

* A hyperbolic orbit is a generator of its class once and not twice, and of no other class: the
  class opposite to its own has no generator.  On the flat tube the empty orbit set alone has class
  zero.
* On the flat tube a curve without punctures would be constant, so the only current from the
  empty orbit set to itself is empty; its index is zero, so it is not counted, and the complex of
  class zero is the field with zero differential.
* The empty manifold has the field as embedded contact homology of class zero, and no other
  group; a class without orbit sets has none; a manifold that is not compact, or a form that is
  not contact, has no such homology, and neither has a contact form on the three-torus whose closed
  orbits come in families.
* The differential sends a generator at plus infinity to its counts, and an admissible orbit set is
  a generator of exactly one class.
* On the boundary of an irrational ellipsoid the differential is zero for generic structures, so
  the embedded contact homology of the three-sphere has a basis of orbit sets, the pairs of
  multiplicities of two circles, and no finite dimension.
* For the hyperboloid form on space the generators of class zero are the empty orbit set and the
  circle once.  With the adapted structure one current of index one, up to translation, goes from
  the circle to the empty set and no other joins generators: the differential takes the circle to
  the empty set, is not zero and squares to zero, and the homology of this complex is zero.
* The topology on the compatible structures is the `C^∞` one, and the relation determines the group.
-/

noncomputable section

namespace EmbeddedContact.HomologySanity

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact.StandardTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- First homology with integer coefficients. -/
abbrev H1 (M : Type) [TopologicalSpace M] : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)

/-! ### Generators -/

/-- The empty orbit set is a generator of class zero. -/
theorem exists_generator_zero : ∃ g : Generator α (0 : H1 M), g.1 = 0 :=
  ⟨⟨0, ⟨fun C hC => absurd hC (by simp), fun C _ => by simp⟩,
    0, fun C hC => absurd hC (by simp), by simp⟩, rfl⟩

/-- A generator of the saddle tube is the axis, at most once. -/
theorem eq_single_of_generator {s : ℝ} (hs : s ≠ 0) {Γ : H1 SolidTube}
    (g : Generator (SaddleTube.saddleForm s) Γ) :
    ∃ k ≤ 1, g.1 = Finsupp.single (range SaddleTube.axis) k := by
  refine ⟨g.1 (range SaddleTube.axis), g.2.1.2 _ (ReebOrbitSanity.isHyperbolicOrbit_axis hs), ?_⟩
  ext C
  classical
  rw [Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · by_contra hC
    have := g.2.1.1 C (Finsupp.mem_support_iff.2 hC)
    rw [ReebOrbitSanity.reebOrbits_saddle hs] at this
    exact h (mem_singleton_iff.1 this).symm

/-- Non-example: the class of a hyperbolic orbit taken twice has no generator. -/
theorem isEmpty_generator_axis_two {s : ℝ} (hs : s ≠ 0) {Γ : H1 SolidTube}
    (hΓ : HasOrbitSetClass (SaddleTube.saddleForm s) (Finsupp.single (range SaddleTube.axis) 2) Γ) :
    IsEmpty (Generator (SaddleTube.saddleForm s) Γ) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨k, hk, hg⟩ := eq_single_of_generator hs g
  obtain ⟨w, hw⟩ := ReebOrbitSanity.hasOrbitSetClass_axis hs
  have h : (k : ℤ) = 2 := ((hw k Γ (hg ▸ g.2.2)).symm.trans (hw 2 Γ hΓ))
  omega

/-- The hyperbolic orbit is a generator of its class. -/
theorem exists_generator_axis {s : ℝ} (hs : s ≠ 0) :
    ∃ (Γ : H1 SolidTube) (g : Generator (SaddleTube.saddleForm s) Γ),
      g.1 = Finsupp.single (range SaddleTube.axis) 1 := by
  obtain ⟨Γ, hΓ⟩ := ReebOrbitSanity.exists_hasOrbitSetClass_axis s 1
  exact ⟨Γ, ⟨_, (ReebOrbitSanity.isAdmissibleOrbitSet_axis_iff hs 1).2 le_rfl, hΓ⟩, rfl⟩

/-- In class zero the saddle tube has one generator, the empty orbit set, as the axis winds. -/
theorem subsingleton_generator_saddle_zero {s : ℝ} (hs : s ≠ 0) :
    Subsingleton (Generator (SaddleTube.saddleForm s) (0 : H1 SolidTube)) := by
  obtain ⟨w, hw⟩ := ReebOrbitSanity.hasOrbitSetClass_axis hs
  have key : ∀ g : Generator (SaddleTube.saddleForm s) (0 : H1 SolidTube),
      g.1 = Finsupp.single (range SaddleTube.axis) 0 := fun g => by
    obtain ⟨k, -, hg⟩ := eq_single_of_generator hs g
    have h := hw k 0 (hg ▸ g.2.2)
    rw [map_zero] at h
    rwa [show k = 0 by exact_mod_cast h.symm] at hg
  exact ⟨fun g g' => Subtype.ext ((key g).trans (key g').symm)⟩

/-- Every orbit of the flat tube is a translate of the axis, of period one. -/
theorem eq_of_isReebOrbit_flat {γ : ℝ → SolidTube} {T : ℝ}
    (h : IsReebOrbit (SaddleTube.saddleForm 0) γ T) :
    T = 1 ∧ ∀ t, γ t = ((γ 0).1, (γ 0).2 + (t : UnitAddCircle)) := by
  obtain ⟨hT, hγ, hper, hinj⟩ := h
  have hflow : γ = fun t => SaddleTube.flow 0 t (γ 0) :=
    Reeb.trajectory_eq (SaddleTube.isContactForm_saddleForm 0)
      (ReebOrbitSanity.isReebFlow_flow 0) hγ ((ReebOrbitSanity.isReebFlow_flow 0).2.2 (γ 0))
      (t₀ := 0) ((ReebOrbitSanity.isReebFlow_flow 0).2.1 (γ 0)).symm
  have e : ∀ t, γ t = ((γ 0).1, (γ 0).2 + (t : UnitAddCircle)) := fun t => by
    rw [congrFun hflow t]
    simp [SaddleTube.flow]
    rfl
  refine ⟨?_, e⟩
  have hz : (T : UnitAddCircle) = 0 := by
    have h0 : γ T = γ 0 := by simpa using hper 0
    have h1 := congrArg Prod.snd ((e T).symm.trans h0)
    simpa using h1
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 hz
  rw [zsmul_eq_mul, mul_one] at hn
  subst hn
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hT
  rcases h1.eq_or_lt with h2 | h2
  · simp [← h2]
  · exfalso
    refine zero_ne_one (hinj (show (0 : ℝ) ∈ Ico (0 : ℝ) n from ⟨le_rfl, hT⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) n from ⟨zero_le_one, by exact_mod_cast h2⟩) ?_)
    rw [e 1, AddCircle.coe_period, add_zero]
    rfl

/-- On the flat tube the empty orbit set is the only generator of class zero. -/
theorem generator_flat_eq_zero (g : Generator (SaddleTube.saddleForm 0) (0 : H1 SolidTube)) :
    g.1 = 0 := by
  obtain ⟨f, hf, hsum⟩ := g.2.2
  obtain ⟨e, he⟩ := AlgebraicTopology.exists_addEquiv_isWindingHom_circle
  have hw := he.comp_continuousMap ReebOrbitSanity.height
  let w : H1 SolidTube →+ ℤ :=
    e.toAddMonoidHom.comp (HomologicalComplex.homologyMap
      (AlgebraicTopology.singularChainMap ℤ ReebOrbitSanity.height) 1).hom.toAddMonoidHom
  have h1 : ∀ C ∈ g.1.support, w (f C) = 1 := fun C hC => by
    obtain ⟨γ, T, σ, hγ, -, hσ, hh⟩ := hf C hC
    obtain ⟨rfl, hline⟩ := eq_of_isReebOrbit_flat hγ
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (γ 0).2
    let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
      ⟨fun x => c + (x : Fin 2 → ℝ) 1, continuous_const.add
        ((continuous_apply 1).comp continuous_subtype_val)⟩
    have hloop : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
      rw [hσ, hσ, hline, hline (1 * _)]
      simp [AddCircle.coe_period]
      rfl
    have h := hw.2.2 σ θ hloop fun x => by
      show ((AddCircle.toCircle (σ x).2 : Circle) : ℂ) = _
      rw [hσ, hline]
      show ((AddCircle.toCircle ((γ 0).2 + ((1 * (x : Fin 2 → ℝ) 1 : ℝ) : UnitAddCircle)) :
        Circle) : ℂ) = _
      rw [← hc, ← QuotientAddGroup.mk_add, AddCircle.toCircle_apply_mk, Circle.coe_exp]
      simp [θ]
    rw [hh] at h
    have : ((w (f C) : ℤ) : ℝ) = 1 := h.trans (by simp [θ])
    exact_mod_cast this
  have hz : ∑ C ∈ g.1.support, (g.1 C : ℤ) = 0 := by
    have h := congrArg w hsum
    rw [Finsupp.sum, map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun C hC => by rw [map_nsmul, h1 C hC]; simp
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hC0 := (Finset.sum_eq_zero_iff_of_nonneg fun D _ => Int.natCast_nonneg (g.1 D)).1 hz C hC
  exact Finsupp.mem_support_iff.1 hC (by exact_mod_cast hC0)

/-! ### Closed curves on the flat tube -/

section ClosedCurves

variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- Differentials of functions with values in a normed space, read in the chart of the source. -/
theorem hasMFDerivAt_iff_hasFDerivAt {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → E} {z : N} {L : H →L[ℝ] E} :
    HasMFDerivAt 𝓘(ℝ, H) 𝓘(ℝ, E) g z L ↔
      ContinuousAt g z ∧ HasFDerivAt (g ∘ (chartAt H z).symm) L (chartAt H z z) := by
  have e : (writtenInExtChartAt 𝓘(ℝ, H) 𝓘(ℝ, E) z g) = g ∘ (chartAt H z).symm := by
    funext w; simp [writtenInExtChartAt]; rfl
  unfold HasMFDerivAt
  rw [e]
  simp
  exact fun _ => ⟨fun h => h.hasFDerivAt univ_mem, fun h => h.hasFDerivWithinAt⟩

/-- A function with a complex linear differential at a point is complex differentiable there. -/
theorem mdifferentiableAt_complex {g : D → ℂ} {z : D} {L : ℂ →L[ℝ] ℂ}
    (h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z L) (hL : L Complex.I = Complex.I * L 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := by
  obtain ⟨hg, hd⟩ := hasMFDerivAt_iff_hasFDerivAt.1 h
  have hc : DifferentiableAt ℂ (g ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
    differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, by rw [hd.fderiv, hL]; simp⟩
  rw [mdifferentiableAt_iff]
  refine ⟨hg, ?_⟩
  have e : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z g = g ∘ (chartAt ℂ z).symm := by
    funext w; simp [writtenInExtChartAt]; rfl
  rw [e]
  simpa using hc.differentiableWithinAt

/-- The coordinates `x + i y` of a point of the tube. -/
def planeCoord (q : SolidTube) : ℂ := (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I

/-- The height of a point of the tube, as a complex number of norm one. -/
def circleCoord (q : SolidTube) : ℂ := (AddCircle.toCircle q.2 : Circle)

/-- The differential of the coordinates of the plane. -/
def planeLinear : RadialForm.Space3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ).smulRight Complex.I

/-- The differential of the height. -/
def circleLinear (q : SolidTube) : RadialForm.Space3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (2 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ).smulRight
    (circleCoord q * (2 * Real.pi * Complex.I))

/-- The coordinates of the plane have their differential. -/
theorem hasMFDerivAt_planeCoord (q : SolidTube) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) planeCoord q planeLinear := by
  refine hasMFDerivAt_iff_hasFDerivAt.2 ⟨by unfold planeCoord; fun_prop, ?_⟩
  have e : ∀ p, (planeCoord ∘ (chartAt RadialForm.Space3 q).symm) p = planeLinear p := fun p => by
    show planeCoord ((extChartAt (𝓡 3) q).symm p) = _
    rw [SolidTube.extChartAt_symm_apply]
    simp [planeCoord, planeLinear, SolidTube.proj, Complex.real_smul]
  exact planeLinear.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall e)

/-- The height has its differential. -/
theorem hasMFDerivAt_circleCoord (q : SolidTube) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) circleCoord q (circleLinear q) := by
  refine hasMFDerivAt_iff_hasFDerivAt.2 ⟨by unfold circleCoord; fun_prop, ?_⟩
  have e : ∀ p, circleCoord ((extChartAt (𝓡 3) q).symm p) =
      Complex.exp (((p 2 : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) := fun p => by
    rw [SolidTube.extChartAt_symm_apply]
    show ((AddCircle.toCircle ((p 2 : ℝ) : UnitAddCircle) : Circle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hp : HasFDerivAt (fun p : RadialForm.Space3 => ((p 2 : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
      ((EuclideanSpace.proj (2 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ).smulRight
        (2 * Real.pi * Complex.I : ℂ)) (extChartAt (𝓡 3) q q) := by
    refine ((EuclideanSpace.proj (2 : Fin 3) : RadialForm.Space3 →L[ℝ] ℝ).smulRight
        (2 * Real.pi * Complex.I : ℂ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    simp [Complex.real_smul]
  have h0 : circleCoord q =
      Complex.exp (((extChartAt (𝓡 3) q q 2 : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [← e, extChartAt_to_inv]
  have hx := (hp.cexp.congr_of_eventuallyEq (Eventually.of_forall e))
  refine (hx.congr_fderiv ?_ : HasFDerivAt _ (circleLinear q) _)
  ext v
  simp [circleLinear, h0, Complex.real_smul]
  ring

variable {u : Parametrisation SolidTube}

/-- A compact connected curve without punctures on the flat tube would be constant, so there is
none. -/
theorem punctures_nonempty (hu : u.IsCurve (SaddleTube.saddleForm 0) structureMap) :
    u.punctures.Nonempty := by
  by_contra hne
  obtain ⟨hc, -, hconn, hmfd, hsm, hhol, -, z₀, -, -, himm⟩ := hu
  have : CompactSpace u.Domain := hc
  have : ConnectedSpace u.Domain := hconn
  have : IsManifold 𝓘(ℂ) ω u.Domain := hmfd
  have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
  have hint : u.interior = univ := by
    simp [Parametrisation.interior, Finset.not_nonempty_iff_eq_empty.1 hne]
  rw [hint] at hsm hhol
  have hd : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map :=
    (contMDiffOn_univ.1 hsm).mdifferentiable (by simp)
  have hf : ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (u.map z').2) z (u.projDeriv z) :=
    fun z => (mdifferentiable_snd.comp hd z).hasMFDerivAt
  have ha : ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (u.map z').1) z (u.heightDeriv z) :=
    fun z => (mdifferentiable_fst.comp hd z).hasMFDerivAt
  -- the projection to the plane is holomorphic, hence constant
  have hJ : ∀ z h, (u.projDeriv z (Complex.I * h)) 0 = -((u.projDeriv z h) 1) ∧
      (u.projDeriv z (Complex.I * h)) 1 = (u.projDeriv z h) 0 := fun z h => by
    have key : ∀ w : RadialForm.Space3, _ := fun w => (hhol z (mem_univ z) h).2 w
    have e := fun w : RadialForm.Space3 => (SaddleTube.extDeriv_saddleForm 0 (u.map z).2
      (u.projDeriv z (Complex.I * h) - (show RadialForm.Space3 from
        structureMap (u.map z).2 (u.projDeriv z h))) w).symm.trans (key w)
    have e0 := e !₂[1, 0, 0]
    have e1 := e !₂[0, 1, 0]
    have hS : (show RadialForm.Space3 from structureMap (u.map z).2 (u.projDeriv z h)) =
        !₂[-((u.projDeriv z h) 1), (u.projDeriv z h) 0,
          -((u.map z).2.1.2 * (u.projDeriv z h) 1 + (u.map z).2.1.1 * (u.projDeriv z h) 0) / 2] :=
      structureMap_apply _ _
    rw [hS] at e0 e1
    simp at e0 e1
    constructor <;> linarith
  have hW : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z => planeCoord (u.map z).2 := fun z => by
    refine mdifferentiableAt_complex ((hasMFDerivAt_planeCoord _).comp z (hf z)) ?_
    obtain ⟨h0, h1⟩ := hJ z 1
    rw [mul_one] at h0 h1
    show planeLinear (u.projDeriv z Complex.I) = Complex.I * planeLinear (u.projDeriv z 1)
    simp [planeLinear, h0, h1, Complex.ext_iff]
  obtain ⟨w₀, hw₀⟩ := hW.exists_eq_const_of_compactSpace
  have hzero : ∀ z h, (u.projDeriv z h) 0 = 0 ∧ (u.projDeriv z h) 1 = 0 := fun z h => by
    have h' : (planeLinear.comp (u.projDeriv z)) = 0 :=
      hasMFDerivAt_unique ((hasMFDerivAt_planeCoord _).comp z (hf z))
        (by rw [show (planeCoord ∘ fun z' => (u.map z').2) = fun _ => w₀ from hw₀]
            exact hasMFDerivAt_const w₀ z)
    have h'' : planeLinear (u.projDeriv z h) = 0 := congrArg (fun L : ℂ →L[ℝ] ℂ => L h) h'
    simpa [planeLinear, Complex.ext_iff] using h''
  -- then the height and the angle form a holomorphic function, which is constant
  have hα : ∀ z h, u.heightDeriv z (Complex.I * h) = -((u.projDeriv z h) 2) := fun z h => by
    rw [(hhol z (mem_univ z) h).1]
    refine congrArg Neg.neg ((SaddleTube.saddleForm_apply 0 _ _).trans ?_)
    simp [(hzero z h).1, (hzero z h).2]
  let G : u.Domain → ℂ := fun z =>
    Complex.exp ((2 * Real.pi * (u.map z).1 : ℝ)) * circleCoord (u.map z).2
  have hG : ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z ((G z * (2 * Real.pi)) •
      ((u.heightDeriv z).smulRight (1 : ℂ) + ((EuclideanSpace.proj (2 : Fin 3) :
        RadialForm.Space3 →L[ℝ] ℝ).comp (u.projDeriv z)).smulRight Complex.I)) := fun z => by
    refine hasMFDerivAt_iff_hasFDerivAt.2 ⟨?_, ?_⟩
    · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul hd.continuous.fst))).continuousAt).mul
          (((hasMFDerivAt_circleCoord _).comp z (hf z)).1)
    · have h1 : HasFDerivAt (fun w => (u.map ((chartAt ℂ z).symm w)).1) (u.heightDeriv z)
          (chartAt ℂ z z) := by
        exact (hasMFDerivAt_iff_hasFDerivAt.1 (ha z)).2
      have h2 : HasFDerivAt (fun w => circleCoord (u.map ((chartAt ℂ z).symm w)).2)
          ((circleLinear (u.map z).2).comp (u.projDeriv z)) (chartAt ℂ z z) := by
        exact (hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_circleCoord _).comp z (hf z))).2
      have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp _ (h1.const_mul (2 * Real.pi))).cexp).mul h2
      have hp : (chartAt ℂ z).symm (chartAt ℂ z z) = z :=
        (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
      refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      · ext h
        simp [G, circleLinear, hp, Complex.real_smul]
        ring
      · simp [G]
  have hG' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := fun z => by
    refine mdifferentiableAt_complex (hG z) ?_
    have h1 := hα z 1
    have h2 := hα z Complex.I
    rw [mul_one] at h1
    have h3 : u.heightDeriv z (Complex.I * Complex.I) = -u.heightDeriv z 1 := by
      rw [Complex.I_mul_I, map_neg]
    rw [h3] at h2
    simp [h1, ← neg_inj.1 h2, Complex.real_smul]
    ring_nf
    simp
  obtain ⟨g₀, hg₀⟩ := hG'.exists_eq_const_of_compactSpace
  have hne0 : G z₀ * (2 * Real.pi) ≠ 0 := by simp [G, circleCoord, Real.pi_ne_zero]
  have hzeroG := hasMFDerivAt_unique (hG z₀)
    (by rw [hg₀]; exact hasMFDerivAt_const g₀ z₀)
  have hfinal : ∀ h, u.heightDeriv z₀ h = 0 ∧ (u.projDeriv z₀ h) 2 = 0 := fun h => by
    have h' : (G z₀ * (2 * Real.pi)) * ((u.heightDeriv z₀ h : ℂ) +
        ((u.projDeriv z₀ h) 2 : ℝ) * Complex.I) = 0 := by
      have h0 := congrArg (fun L : ℂ →L[ℝ] ℂ => L h) hzeroG
      simp [Complex.real_smul] at h0
      have h1 : G z₀ * (2 * Real.pi) * (u.heightDeriv z₀ h : ℂ) +
          G z₀ * (2 * Real.pi) * (((u.projDeriv z₀ h) 2 : ℝ) * Complex.I) = 0 := h0
      linear_combination h1
    have h'' := (mul_eq_zero.1 h').resolve_left hne0
    simpa [Complex.ext_iff] using h''
  refine one_ne_zero (himm 1 (hfinal 1).1 ?_)
  ext i
  fin_cases i
  · simpa using (hzero z₀ 1).1
  · simpa using (hzero z₀ 1).2
  · simpa using (hfinal 1).2

end ClosedCurves

/-! ### The empty current and the differential of class zero -/

/-- The index of the empty current is zero and nothing else. -/
theorem hasECHIndex_empty_iff (hJ : IsCompatibleStructure α J) (I : ℤ) :
    HasECHIndex α J 0 0 0 I ↔ I = 0 := by
  have : IsEmpty ↥(0 : Set (ℝ × M) →₀ ℕ).support :=
    ⟨fun ⟨_, hi⟩ => Finsupp.mem_support_iff.1 hi rfl⟩
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hI⟩ => ?_, fun h => ⟨hJ, fun _ => 0,
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)), fun x => ?_, fun i => isEmptyElim i,
    ⟨isEmptyElim, isEmptyElim, fun _ => 0, fun _ => 0, isEmptyElim, by simp, by simp⟩,
    isEmptyElim, fun i => isEmptyElim i, fun _ _ => 0, isEmptyElim, fun i => isEmptyElim i,
    by simp, by simp [h, indexValue, coverSum]⟩⟩
  · simpa [indexValue, coverSum] using hI
  · exact (α x).map_coord_zero (0 : Fin 1) rfl

/-- The empty current is not counted: its index is zero. -/
theorem empty_current_not_counted :
    range (fun c : ℝ => translate c (0 : Set (ℝ × SolidTube) →₀ ℕ)) ∉
      unparametrisedModuli (SaddleTube.saddleForm 0) structureMap 0 0 := by
  rintro ⟨𝒞, ⟨-, hI⟩, h⟩
  have h' : range (fun c : ℝ => translate c 𝒞) = range fun c : ℝ => translate c 0 := h
  have hmem : 𝒞 ∈ range fun c : ℝ => translate c 𝒞 := ⟨0, by
    simp [translate]; exact Finsupp.mapDomain_id⟩
  rw [h'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  simp only [show translate c (0 : Set (ℝ × SolidTube) →₀ ℕ) = 0 from Finsupp.mapDomain_zero] at hI
  exact zero_ne_one ((hI 0).1
    ((hasECHIndex_empty_iff CurrentSanity.isCompatibleStructure_standard 0).2 rfl))

/-- On the flat tube no current of index one joins the empty orbit set to itself. -/
theorem unparametrisedModuli_flat_empty :
    unparametrisedModuli (SaddleTube.saddleForm 0) structureMap 0 0 = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨𝒞, ⟨⟨u, hu, -, P, N, hPN, hp, hm⟩, -⟩, rfl⟩ := id hS
  suffices h : 𝒞 = 0 by
    subst h
    exact empty_current_not_counted hS
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro S₀ hS₀
  let k : ↥𝒞.support := ⟨S₀, hS₀⟩
  have hk : 𝒞 S₀ ≠ 0 := Finsupp.mem_support_iff.1 hS₀
  have hzero : ∀ (R : ↥𝒞.support → (Set SolidTube →₀ ℕ)),
      0 = ∑ j : ↥𝒞.support, 𝒞 (j : Set (ℝ × SolidTube)) • R j → R k = 0 := fun R hR => by
    ext C
    have h := congrArg (fun f : Set SolidTube →₀ ℕ => f C) hR
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h
    have h1 := (Finset.sum_eq_zero_iff.1 h.symm) k (Finset.mem_univ _)
    exact (Nat.mul_eq_zero.1 h1).resolve_left hk
  obtain ⟨σ, C, n, hend, hP, hN⟩ := hPN k
  obtain ⟨z, hz⟩ := punctures_nonempty (hu k)
  have hn : n z ≠ 0 := (hend z hz).1.ne'
  rcases Int.units_eq_one_or (σ z) with hσ | hσ
  · have h := congrArg (fun f : Set SolidTube →₀ ℕ => f (C z)) (hP.symm.trans (hzero P hp))
    simp [Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at h
    exact hn (by simpa using h z hz hσ)
  · have h := congrArg (fun f : Set SolidTube →₀ ℕ => f (C z)) (hN.symm.trans (hzero N hm))
    simp [Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at h
    exact hn (by simpa using h z hz hσ)

/-- The flat tube in class zero: finite counts, zero differential, homology the field. -/
theorem flat_class_zero :
    HasFiniteCounts (SaddleTube.saddleForm 0) structureMap (0 : H1 SolidTube) ∧
      differential (SaddleTube.saddleForm 0) structureMap (0 : H1 SolidTube) = 0 ∧
      Nonempty (homology (SaddleTube.saddleForm 0) structureMap (0 : H1 SolidTube)
        ≃ₗ[ZMod 2] ZMod 2) := by
  have : Unique (Generator (SaddleTube.saddleForm 0) (0 : H1 SolidTube)) :=
    { default := exists_generator_zero.choose
      uniq := fun g => Subtype.ext ((generator_flat_eq_zero g).trans
        exists_generator_zero.choose_spec.symm) }
  have hcount : countModTwo (SaddleTube.saddleForm 0) structureMap (0 : H1 SolidTube) = 0 := by
    funext p m
    simp [countModTwo, generator_flat_eq_zero, unparametrisedModuli_flat_empty]
  refine ⟨fun p => ⟨toFinite _, fun m => by
    simp [generator_flat_eq_zero, unparametrisedModuli_flat_empty]⟩, ?_, ?_⟩
  · rw [differential, hcount]
    exact MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero
  · rw [homology, hcount]
    exact MonopoleFloer.FloerComplexSanity.nonempty_matrixHomology_zero.map fun e =>
      e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)

/-- Where the counts are finite the coefficient of `m` in the image of the generator `p` at plus
infinity is the number modulo two of the currents of index one from `p` to `m`. -/
theorem differential_single_apply {Γ : H1 M} (h : HasFiniteCounts α J Γ) (p m : Generator α Γ) :
    differential α J Γ (Finsupp.single p 1) m =
      ((unparametrisedModuli α J p.1 m.1).ncard : ZMod 2) := by
  classical
  show MonopoleFloer.matrixEndomorphism (countModTwo α J Γ) (Finsupp.single p 1) m = _
  rw [MonopoleFloer.matrixEndomorphism, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_support_subset (s := (h p).1.toFinset) _ fun y hy => ?_]
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp [countModTwo]
    · intro y _ hy
      exact Finsupp.single_eq_of_ne (Ne.symm hy)
    · intro hm
      have he : unparametrisedModuli α J p.1 m.1 = ∅ := by
        simpa [Set.not_nonempty_iff_eq_empty] using hm
      simp [countModTwo, he]
  · simp only [Set.Finite.coe_toFinset, mem_ofPred_eq]
    by_contra he
    exact hy (by simp [countModTwo, Set.not_nonempty_iff_eq_empty.1 he])

/-- **The class is determined by the orbit set**: on a closed contact manifold every admissible
orbit set `p` is a generator of the complex of exactly one class, as its orbits are run through
once, and the differential of that complex takes it to its counts. -/
theorem existsUnique_class_differential [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
    (h : ∀ Γ : H1 M, HasFiniteCounts α J Γ) {p : Set M →₀ ℕ} (hp : IsAdmissibleOrbitSet α p) :
    ∃! Γ : H1 M, ∃ g : Generator α Γ, g.1 = p ∧ ∀ m : Generator α Γ,
      differential α J Γ (Finsupp.single g 1) m =
        ((unparametrisedModuli α J p m.1).ncard : ZMod 2) := by
  obtain ⟨φ, hφ⟩ := ReebOrbitSanity.exists_isReebFlow hα
  obtain ⟨Γ, hΓ⟩ := ReebOrbitSanity.exists_hasOrbitSetClass hp.1
  refine ⟨Γ, ⟨⟨p, hp, hΓ⟩, rfl, fun m => differential_single_apply (h Γ) _ m⟩, ?_⟩
  rintro Γ' ⟨g, rfl, -⟩
  exact ReebOrbitSanity.hasOrbitSetClass_unique hα hφ g.2.2 hΓ

/-- **A zero differential**: on the boundary of an irrational ellipsoid no orbit is hyperbolic, so
for generic structures no current has index one. -/
theorem exists_isGδ_differential_ellipsoid_eq_zero {c : ℝ} (hc : 0 < c) (hi : Irrational c)
    (Γ : H1 ContactSanity.S3) :
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) ContactSanity.S3 //
        IsCompatibleStructure (Supplements.EllipsoidSphere.form c) J},
      IsGδ G ∧ Dense G ∧
        ∀ J ∈ G, differential (Supplements.EllipsoidSphere.form c) J.1 Γ = 0 := by
  obtain ⟨G, hG, hd, h⟩ := exists_isGδ_unparametrisedModuli_eq_empty
    (Supplements.EllipsoidSphere.isContactForm_form hc)
    (Supplements.EllipsoidSphere.isNondegenerateReeb_form hc hi)
    (Supplements.EllipsoidSphere.not_isHyperbolicOrbit hc) Manifold.isLocalFrameOn_quatFrame
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  have h0 : countModTwo (Supplements.EllipsoidSphere.form c) J.1 Γ = 0 := by
    funext p m
    simp [countModTwo, h J hJ]
  exact (congrArg MonopoleFloer.matrixEndomorphism h0).trans
    MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero

/-! ### A nonzero differential -/

section Hyperboloid

open EmbeddedContact.Hyperboloid

/-- The hyperboloid form has two generators of class zero: the circle once and the empty set. -/
theorem exists_generators_hyperboloid :
    ∃ p m : Generator form (0 : H1 RadialForm.Space3),
      p.1 = Finsupp.single (range circle) 1 ∧ m.1 = 0 ∧ p ≠ m ∧ ∀ g, g = p ∨ g = m := by
  refine ⟨⟨_, isAdmissibleOrbitSet_iff.2 ⟨1, le_rfl, rfl⟩, hasOrbitSetClass_circle 1⟩,
    ⟨_, isAdmissibleOrbitSet_iff.2 ⟨0, zero_le_one, rfl⟩, hasOrbitSetClass_circle 0⟩, rfl,
    Finsupp.single_zero _, fun e => one_ne_zero (Finsupp.single_injective (range circle)
      (congrArg Subtype.val e)), fun g => ?_⟩
  obtain ⟨k, hk, hg⟩ := isAdmissibleOrbitSet_iff.1 g.2.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact Or.inr (Subtype.ext hg)
  · exact Or.inl (Subtype.ext hg)

/-- One current of index one goes, up to translation, from the circle to the empty set. -/
theorem ncard_unparametrisedModuli_circle_zero :
    (unparametrisedModuli form adaptedStructure (Finsupp.single (range circle) 1) 0).ncard = 1 := by
  rw [unparametrisedModuli, image_range_translate_indexOne]
  exact ncard_singleton _

/-- None goes from the empty set to the circle. -/
theorem unparametrisedModuli_zero_circle :
    unparametrisedModuli form adaptedStructure 0 (Finsupp.single (range circle) 1) = ∅ := by
  rw [unparametrisedModuli, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro 𝒞 ⟨h, -⟩
  exact not_isCurrent_zero_circle (by simp) 𝒞 h

/-- None goes from the empty set to itself: such a current is empty, of index zero. -/
theorem unparametrisedModuli_zero_zero :
    unparametrisedModuli form adaptedStructure (0 : Set RadialForm.Space3 →₀ ℕ) 0 = ∅ := by
  rw [unparametrisedModuli, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro 𝒞 ⟨h, hI⟩
  have h0 := sum_apply_circle h
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.le_zero, Finset.sum_eq_zero_iff] at h0
  obtain rfl : 𝒞 = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
    fun S hS => Finsupp.mem_support_iff.1 hS (h0 S hS))
  exact zero_ne_one ((hI 0).1
    ((hasECHIndex_empty_iff isCompatibleStructure_adaptedStructure 0).2 rfl))

/-- None goes from the circle to itself: such a current has index zero. -/
theorem unparametrisedModuli_circle_circle :
    unparametrisedModuli form adaptedStructure (Finsupp.single (range circle) 1)
      (Finsupp.single (range circle) 1) = ∅ := by
  rw [unparametrisedModuli, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro 𝒞 ⟨h, hI⟩
  exact zero_ne_one ((hI 0).1 (hasECHIndex_zero_circle_circle h))

/-- **The differential is not zero**: it takes the circle to the empty set with coefficient one,
and the empty set to nothing. -/
theorem differential_hyperboloid {p m : Generator form (0 : H1 RadialForm.Space3)}
    (hp : p.1 = Finsupp.single (range circle) 1) (hm : m.1 = 0) :
    differential form adaptedStructure 0 (Finsupp.single p 1) m = 1 ∧
      differential form adaptedStructure 0 (Finsupp.single m 1) = 0 ∧
      differential form adaptedStructure (0 : H1 RadialForm.Space3) ≠ 0 := by
  classical
  obtain ⟨p', m', hp', hm', -, hall⟩ := exists_generators_hyperboloid
  obtain rfl : p' = p := Subtype.ext (hp'.trans hp.symm)
  obtain rfl : m' = m := Subtype.ext (hm'.trans hm.symm)
  have : Finite (Generator form (0 : H1 RadialForm.Space3)) :=
    Finite.of_surjective (fun b : Bool => if b then p' else m') fun g => (hall g).elim
      (fun e => ⟨true, e.symm⟩) fun e => ⟨false, e.symm⟩
  have := Fintype.ofFinite (Generator form (0 : H1 RadialForm.Space3))
  have hd : ∀ x y, differential form adaptedStructure (0 : H1 RadialForm.Space3)
      (Finsupp.single x 1) y = countModTwo form adaptedStructure 0 x y :=
    MonopoleFloer.FloerComplexSanity.matrixEndomorphism_single _
  have h1 : differential form adaptedStructure 0 (Finsupp.single p' 1) m' = 1 := by
    rw [hd, countModTwo, hp, hm, ncard_unparametrisedModuli_circle_zero, Nat.cast_one]
  refine ⟨h1, Finsupp.ext fun g => ?_, fun h => ?_⟩
  · rw [hd, countModTwo, hm]
    rcases hall g with rfl | rfl
    · simp [hp, unparametrisedModuli_zero_circle]
    · simp [hm, unparametrisedModuli_zero_zero]
  · rw [h] at h1
    exact zero_ne_one h1

/-- **The complex is acyclic**: its counts are finite, the differential takes the circle to the
empty set and squares to zero, and the homology, unlike the cycles, is zero. -/
theorem homology_hyperboloid {p m : Generator form (0 : H1 RadialForm.Space3)}
    (hp : p.1 = Finsupp.single (range circle) 1) (hm : m.1 = 0) :
    HasFiniteCounts form adaptedStructure (0 : H1 RadialForm.Space3) ∧
      differential form adaptedStructure 0 (Finsupp.single p 1) = Finsupp.single m 1 ∧
      differential form adaptedStructure (0 : H1 RadialForm.Space3) ∘ₗ
        differential form adaptedStructure 0 = 0 ∧
      Subsingleton (homology form adaptedStructure (0 : H1 RadialForm.Space3)) := by
  classical
  obtain ⟨p', m', hp', hm', hne, hall⟩ := exists_generators_hyperboloid
  obtain rfl : p' = p := Subtype.ext (hp'.trans hp.symm)
  obtain rfl : m' = m := Subtype.ext (hm'.trans hm.symm)
  have : Finite (Generator form (0 : H1 RadialForm.Space3)) :=
    Finite.of_surjective (fun b : Bool => if b then p' else m') fun g => (hall g).elim
      (fun e => ⟨true, e.symm⟩) fun e => ⟨false, e.symm⟩
  have := Fintype.ofFinite (Generator form (0 : H1 RadialForm.Space3))
  set d := differential form adaptedStructure (0 : H1 RadialForm.Space3)
  obtain ⟨h1, h0, -⟩ := differential_hyperboloid hp hm
  have hd : ∀ x y, d (Finsupp.single x 1) y = countModTwo form adaptedStructure 0 x y :=
    MonopoleFloer.FloerComplexSanity.matrixEndomorphism_single _
  have hdp : d (Finsupp.single p' 1) = Finsupp.single m' 1 := Finsupp.ext fun g => by
    rcases hall g with rfl | rfl
    · rw [hd, countModTwo, hp, unparametrisedModuli_circle_circle,
        Finsupp.single_eq_of_ne hne]
      simp
    · rw [h1, Finsupp.single_eq_same]
  have hdecomp : ∀ f : Generator form (0 : H1 RadialForm.Space3) →₀ ZMod 2,
      f = f p' • Finsupp.single p' 1 + f m' • Finsupp.single m' 1 := fun f =>
    Finsupp.ext fun g => by
      rcases hall g with rfl | rfl <;> simp [hne, hne.symm]
  have hval : ∀ f, d f = f p' • Finsupp.single m' (1 : ZMod 2) := fun f => by
    conv_lhs => rw [hdecomp f]
    rw [map_add, map_smul, map_smul, hdp, h0, smul_zero, add_zero]
  refine ⟨fun x => ⟨toFinite _, fun y => ?_⟩, hdp, LinearMap.ext fun f => ?_, ?_⟩
  · rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · simp [hp, unparametrisedModuli_circle_circle]
    · rw [hp, hm]
      exact Set.finite_of_ncard_pos (by rw [ncard_unparametrisedModuli_circle_zero]; exact one_pos)
    · simp [hp, hm, unparametrisedModuli_zero_circle]
    · simp [hm, unparametrisedModuli_zero_zero]
  · rw [LinearMap.comp_apply, hval f, map_smul, h0, smul_zero]
    rfl
  · show Subsingleton (MonopoleFloer.matrixHomology (countModTwo form adaptedStructure 0))
    suffices h : ∀ z : MonopoleFloer.matrixHomology
        (countModTwo form adaptedStructure (0 : H1 RadialForm.Space3)), z = 0 from
      ⟨fun a b => (h a).trans (h b).symm⟩
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨z.1 m' • Finsupp.single p' 1, ?_⟩
      have hz : z.1 p' = 0 := by
        have e : (d z.1) m' = (0 : Generator form (0 : H1 RadialForm.Space3) →₀ ZMod 2) m' :=
          congrArg (fun f : Generator form (0 : H1 RadialForm.Space3) →₀ ZMod 2 => f m') z.2
        simpa [hval] using e
      show d (z.1 m' • Finsupp.single p' 1) = z.1
      conv_rhs => rw [hdecomp z.1, hz, zero_smul, zero_add]
      rw [map_smul, hdp]

end Hyperboloid

/-! ### The topology on the compatible structures -/

/-- The coefficients of a field of endomorphisms in the chart at `x₀`. -/
def chartCoefficients (J : HeegaardFloer.EndomorphismField (𝓡 3) M) (x₀ : M)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let x := (extChartAt (𝓡 3) x₀).symm z
  (tangentCoordChange (𝓡 3) x x₀ x).comp
    ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x).comp
      (tangentCoordChange (𝓡 3) x₀ x x))

/-- Multilinear maps have the same distance as maps of a product that forget the first factor. -/
theorem dist_comp_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (A B : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :
    dist (A.compContinuousLinearMap fun _ => ContinuousLinearMap.snd ℝ ℝ E)
      (B.compContinuousLinearMap fun _ => ContinuousLinearMap.snd ℝ ℝ E) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm]
  refine le_antisymm ?_ ?_
  · exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (A - B) _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ E))
  · exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      ((A - B).compContinuousLinearMap fun _ => ContinuousLinearMap.snd ℝ ℝ E)
      fun _ => ContinuousLinearMap.inr ℝ ℝ E).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
          ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))

/-- The derivatives of the coefficients, as those of the constant path. -/
theorem coeffDeriv_const {J : HeegaardFloer.EndomorphismField (𝓡 3) M}
    (hJ : IsCompatibleStructure α J) (x₀ : M) (k : ℕ) {p : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ FloerAnalysis.PathSpace.chartDomain (EuclideanSpace ℝ (Fin 3)) x₀) :
    FloerAnalysis.PathSpace.coeffDeriv (fun _ => J) x₀ k p =
      (iteratedFDeriv ℝ k (chartCoefficients J x₀) p.2).compContinuousLinearMap
        fun _ => ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have ho := isOpen_extChartAt_target (I := 𝓡 3) x₀
  have h1 : UniqueDiffOn ℝ (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (extChartAt (𝓡 3) x₀).target) := (ho.preimage continuous_snd).uniqueDiffOn
  rw [← iteratedFDerivWithin_of_isOpen k ho hp.2]
  refine Eq.trans ?_ ((ContinuousLinearMap.snd ℝ ℝ _).iteratedFDerivWithin_comp_right
    (f := chartCoefficients J x₀) (hJ.1 x₀) ho.uniqueDiffOn h1 hp.2 (by exact_mod_cast le_top))
  refine (iteratedFDerivWithin_congr (fun q hq =>
    GaugeAnalysis.CompatibleStructure.coefficients_const J x₀ hq.2) hp k).trans ?_
  exact iteratedFDerivWithin_subset (fun q hq => hq.2)
    ((uniqueDiffOn_Icc zero_lt_one).prod ho.uniqueDiffOn) h1
    (((hJ.1 x₀).comp contDiffOn_snd fun _ hq => hq).of_le (by exact_mod_cast le_top)) hp

/-- **The topology of the relation is the `C^∞` one**: compatible structures converge when, in every
chart, their coefficients converge with all derivatives, uniformly on compact sets. -/
theorem tendsto_structure_iff {ι : Type*} {l : Filter ι}
    {F : ι → {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    {J : {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} :
    Tendsto F l (𝓝 J) ↔ ∀ (x₀ : M) (k : ℕ), ∀ K ⊆ (extChartAt (𝓡 3) x₀).target, IsCompact K →
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (chartCoefficients (F i).1 x₀))
        (iteratedFDeriv ℝ k (chartCoefficients J.1 x₀)) l K := by
  have hd : ∀ (x₀ : M) (k : ℕ) (i : ι) (p : ℝ × EuclideanSpace ℝ (Fin 3)),
      p ∈ FloerAnalysis.PathSpace.chartDomain (EuclideanSpace ℝ (Fin 3)) x₀ →
      dist (FloerAnalysis.PathSpace.coeffDeriv (fun _ => J.1) x₀ k p)
        (FloerAnalysis.PathSpace.coeffDeriv (fun _ => (F i).1) x₀ k p) =
      dist (iteratedFDeriv ℝ k (chartCoefficients J.1 x₀) p.2)
        (iteratedFDeriv ℝ k (chartCoefficients (F i).1 x₀) p.2) := fun x₀ k i p hp =>
    (congrArg₂ dist (coeffDeriv_const J.2 x₀ k hp)
      (coeffDeriv_const (F i).2 x₀ k hp)).trans (dist_comp_snd _ _)
  refine GaugeAnalysis.CompatibleStructure.isInducing_constPath.tendsto_nhds_iff.trans
    (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.trans
      (FloerAnalysis.PathSpace.tendsto_nhds_iff.trans (forall₂_congr fun x₀ k => ⟨?_, ?_⟩)))
  · intro h K hK hKc
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [FloerAnalysis.PathSpace.tendstoUniformlyOn_deriv_iff.1 (h ({0} ×ˢ K)
      (isCompact_singleton.prod hKc) (prod_mono (singleton_subset_iff.2
        (left_mem_Icc.2 zero_le_one)) hK)) ε hε] with i hi z hz
    exact (hd x₀ k i (0, z) ⟨left_mem_Icc.2 zero_le_one, hK hz⟩).symm.trans_lt (hi (0, z) ⟨rfl, hz⟩)
  · intro h K hK hKs
    refine FloerAnalysis.PathSpace.tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h (Prod.snd '' K)
      (image_subset_iff.2 fun p hp => (hKs hp).2) (hK.image continuous_snd)) ε hε] with i hi p hp
    exact (hd x₀ k i p (hKs hp)).trans_lt (hi p.2 (mem_image_of_mem _ hp))

/-! ### The homology relation -/

/-- A class without admissible orbit sets has no embedded contact homology but zero. -/
theorem subsingleton_of_isEmpty_generator {Γ : H1 M} [IsEmpty (Generator α Γ)]
    {o : Manifold.Orientation (𝓡 3) M} {V : ModuleCat.{0} (ZMod 2)}
    (h : IsEmbeddedContactHomologyModTwo α Γ o V) :
    Subsingleton V := by
  obtain ⟨-, -, -, -, hJ, G, -, hG, hall⟩ := h
  obtain ⟨J', hJ'⟩ := hG.nonempty
  obtain ⟨e⟩ := (hall J' hJ').2.2
  have : Subsingleton (homology α J'.1 Γ) := by
    show Subsingleton (MonopoleFloer.matrixHomology (countModTwo α J'.1 Γ))
    unfold MonopoleFloer.matrixHomology
    infer_instance
  exact e.toLinearEquiv.symm.injective.subsingleton

/-- **The choice of the generic structures does not matter**: two groups that satisfy the relation
are isomorphic.  The manifold is compact, so the compatible structures form a Baire space, and two
dense countable intersections of open sets have a structure in common. -/
theorem nonempty_iso_of_isEmbeddedContactHomologyModTwo {Γ : H1 M}
    {o : Manifold.Orientation (𝓡 3) M} {V W : ModuleCat.{0} (ZMod 2)}
    (hV : IsEmbeddedContactHomologyModTwo α Γ o V)
    (hW : IsEmbeddedContactHomologyModTwo α Γ o W) : Nonempty (V ≅ W) :=
  (GaugeAnalysis.EchUnique.nonempty_iso_modTwo hV hW).map LinearEquiv.toModuleIso

/-- The manifold without points, a three-manifold. -/
local instance emptyChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Empty :=
  ChartedSpace.empty _ Empty

/-- Its orientation. -/
def emptyOrientation : Manifold.Orientation (𝓡 3) Empty where
  toFun x := x.elim
  locally_const x := x.elim

/-- The form on it. -/
def emptyForm : (x : Empty) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x => x.elim

/-- A current in the manifold without points is empty. -/
theorem eq_zero_of_isCurrent_empty [IsManifold (𝓡 3) ∞ Empty]
    {J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {p m : Set Empty →₀ ℕ} {𝒞 : Set (ℝ × Empty) →₀ ℕ} (h : IsCurrent emptyForm J p m 𝒞) :
    𝒞 = 0 := by
  obtain ⟨u, hu, -⟩ := h
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨-, -, -, -, -, -, -, z, -⟩ := hu ⟨S, hS⟩
  exact ((u ⟨S, hS⟩).map z).2.elim

/-- The manifold without points in class zero: the field with two elements, and only that. -/
theorem isEmbeddedContactHomologyModTwo_empty [IsManifold (𝓡 3) ∞ Empty]
    (V : ModuleCat.{0} (ZMod 2)) :
    IsEmbeddedContactHomologyModTwo emptyForm (0 : H1 Empty) emptyOrientation V ↔
      Nonempty (V ≃ₗ[ZMod 2] ZMod 2) := by
  have hzero : ∀ g : Generator emptyForm (0 : H1 Empty), g.1 = 0 := fun g => by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨γ, -⟩ := g.2.1.1 C hC
    exact (γ 0).elim
  have : Unique (Generator emptyForm (0 : H1 Empty)) :=
    { default := exists_generator_zero.choose
      uniq := fun g => Subtype.ext ((hzero g).trans exists_generator_zero.choose_spec.symm) }
  have hmod : ∀ (J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x),
      IsCompatibleStructure emptyForm J → unparametrisedModuli emptyForm J 0 0 = ∅ := by
    intro J hJ
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨𝒞, ⟨hC, hI⟩, -⟩
    rw [eq_zero_of_isCurrent_empty hC] at hI
    exact zero_ne_one ((hI 0).1 ((hasECHIndex_empty_iff hJ 0).2 rfl))
  have hcount : ∀ J : {J : HeegaardFloer.EndomorphismField (𝓡 3) Empty //
      IsCompatibleStructure emptyForm J}, countModTwo emptyForm J.1 (0 : H1 Empty) = 0 :=
    fun J => by
      funext p m
      simp [countModTwo, hzero, hmod _ J.2]
  have hiso : ∀ J : {J : HeegaardFloer.EndomorphismField (𝓡 3) Empty //
      IsCompatibleStructure emptyForm J},
      Nonempty (homology emptyForm J.1 (0 : H1 Empty) ≃ₗ[ZMod 2] ZMod 2) := fun J => by
    show Nonempty (MonopoleFloer.matrixHomology (countModTwo emptyForm J.1 (0 : H1 Empty))
      ≃ₗ[ZMod 2] ZMod 2)
    rw [hcount J]
    exact MonopoleFloer.FloerComplexSanity.nonempty_matrixHomology_zero.map fun e =>
      e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)
  have hne : Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) Empty //
      IsCompatibleStructure emptyForm J} :=
    ⟨⟨fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩⟩
  constructor
  · rintro ⟨-, -, -, -, -, G, -, hG, hall⟩
    obtain ⟨J, hJ⟩ := hG.nonempty
    obtain ⟨e⟩ := (hall J hJ).2.2
    exact (hiso J).map fun e' => e.toLinearEquiv.symm.trans e'
  · rintro ⟨eV⟩
    refine ⟨inferInstance, inferInstance, ⟨fun x => x.elim, fun x => x.elim⟩,
      ⟨fun _ x => x, ⟨contMDiff_snd, fun _ => rfl, fun x => x.elim⟩, fun x => x.elim⟩, hne,
      univ, IsGδ.univ, dense_univ, fun J _ => ⟨fun p => ⟨toFinite _, fun m => ?_⟩, ?_, ?_⟩⟩
    · simp [hzero, hmod _ J.2]
    · show MonopoleFloer.matrixEndomorphism (countModTwo emptyForm J.1 (0 : H1 Empty)) ∘ₗ
        MonopoleFloer.matrixEndomorphism (countModTwo emptyForm J.1 (0 : H1 Empty)) = 0
      rw [hcount J, MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero]
      simp
    · exact (hiso J).map fun e => (e.trans eV.symm).toModuleIso

/-- Non-example: the zero group is not the homology of the manifold without points. -/
theorem not_isEmbeddedContactHomologyModTwo_empty_zero [IsManifold (𝓡 3) ∞ Empty] :
    ¬ IsEmbeddedContactHomologyModTwo emptyForm (0 : H1 Empty) emptyOrientation
      (ModuleCat.of (ZMod 2) (Fin 0 → ZMod 2)) := by
  rw [isEmbeddedContactHomologyModTwo_empty]
  rintro ⟨e⟩
  exact one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm 0)))

/-- Non-example: the tube is not compact, so it has no embedded contact homology. -/
theorem not_isEmbeddedContactHomologyModTwo_tube (s : ℝ) (Γ : H1 SolidTube)
    (o : Manifold.Orientation (𝓡 3) SolidTube) (V : ModuleCat.{0} (ZMod 2)) :
    ¬ IsEmbeddedContactHomologyModTwo (SaddleTube.saddleForm s) Γ o V := by
  rintro ⟨hc, -⟩
  have hb : Continuous fun q : SolidTube => q.1.1 :=
    (continuous_fst.comp continuous_fst : Continuous fun q : (ℝ × ℝ) × UnitAddCircle => q.1.1)
  obtain ⟨B, hB⟩ := (isCompact_range hb).bddAbove
  have : B + 1 ≤ B := hB ⟨((B + 1, 0), 0), rfl⟩
  linarith

/-- Non-example: the zero form is no contact form, so it has no embedded contact homology. -/
theorem not_isEmbeddedContactHomologyModTwo_zero [Nonempty M] (Γ : H1 M)
    (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat.{0} (ZMod 2)) :
    ¬ IsEmbeddedContactHomologyModTwo (fun _ => 0) Γ o V := by
  rintro ⟨-, -, -, ⟨φ, hφ, -⟩, -⟩
  exact zero_ne_one (((hφ.2.2 (Classical.arbitrary M)).2 0).1)

/-- **Non-example: degenerate Reeb dynamics.**  On the three-torus `cos (2 π z) dx - sin (2 π z) dy`
is a contact form, but its closed orbits come in families. -/
theorem not_isEmbeddedContactHomologyModTwo_torus (Γ : H1 TorusForm.T3)
    (o : Manifold.Orientation (𝓡 3) TorusForm.T3) (V : ModuleCat.{0} (ZMod 2)) :
    ¬ IsEmbeddedContactHomologyModTwo TorusForm.torusForm Γ o V := fun h =>
  TorusForm.not_isNondegenerateReeb h.2.2.2.1

end EmbeddedContact.HomologySanity

end
