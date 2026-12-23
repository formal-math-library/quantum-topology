/-
The linearised Reeb flow in a frame of the contact planes.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.ZeroCount.Continuity
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.Manifold3.ConleyZehnder.Frames
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# The linearised Reeb flow in a frame

Along a closed Reeb orbit the linearised flow in a frame of the contact planes starts at the
identity, is continuous in the starting point and the time, keeps the orientation, and composes.
Another frame with the same complex structure changes it by the coordinates of the frame.

## Main definitions

* `EmbeddedContact.planeVector p q z`, `EmbeddedContact.planeCoord η p q v`: the vector with
  coordinate `z` in the frame `(p, q)`, and the coordinate of the vector `v`.
* `EmbeddedContact.frameVector`, `EmbeddedContact.frameCoord`: the same for the frame `(ψ, J ψ)`.
* `EmbeddedContact.IsPositiveFrame α J ψ x`: `(ψ, J ψ)` is a positive frame of the contact plane.

## Main results

* `EmbeddedContact.framedFlow_zero`, `EmbeddedContact.framedFlow_add`,
  `EmbeddedContact.det_framedFlow`, `EmbeddedContact.continuous_framedFlow`: the linearised flow.
* `EmbeddedContact.frameCoord_mul_framedFlow`: the linearised flow in another frame.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E →L[ℝ] ℝ}
  {η : E →L[ℝ] E →L[ℝ] ℝ} {p q v : E}

/-- The vector with the coordinate `z` in the frame `(p, q)`. -/
def planeVector (p q : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight p + Complex.imCLM.smulRight q

theorem planeVector_apply (p q : E) (z : ℂ) : planeVector p q z = z.re • p + z.im • q :=
  rfl

theorem planeVector_one (p q : E) : planeVector p q 1 = p := by
  simp [planeVector_apply]

theorem planeVector_I (p q : E) : planeVector p q Complex.I = q := by
  simp [planeVector_apply]

theorem planeVector_eq_norm_smul (p q : E) (z : ℂ) : planeVector p q z =
    ‖z‖ • ((Circle.exp z.arg : ℂ).re • p + (Circle.exp z.arg : ℂ).im • q) := by
  rw [planeVector_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

theorem apply_planeVector (hp : a p = 0) (hq : a q = 0) (z : ℂ) : a (planeVector p q z) = 0 := by
  simp [planeVector_apply, hp, hq]

/-- The coordinate of the vector `v` in the frame `(p, q)`, read with the pairing `η`. -/
def planeCoord (η : E →L[ℝ] E →L[ℝ] ℝ) (p q v : E) : ℂ :=
  ⟨-((η p q)⁻¹ * η q v), (η p q)⁻¹ * η p v⟩

/-- The frame of a vector of the plane with a complex structure `j`. -/
theorem planeVector_planeVector {j : E →L[ℝ] E} (hj : j (j p) = -p) (c z : ℂ) :
    planeVector (planeVector p (j p) c) (j (planeVector p (j p) c)) z =
      planeVector p (j p) (c * z) := by
  simp only [planeVector_apply, map_add, map_smul, hj, Complex.mul_re, Complex.mul_im]
  module

/-- The pairing of two vectors, by their coordinates. -/
theorem pairing_planeVector (h : GaugeAnalysis.Plane.IsContactPair a η) (z w : ℂ) :
    η (planeVector p q z) (planeVector p q w) = Manifold3.cross z w * η p q := by
  have hs := h.skew q p
  simp only [planeVector_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.self, hs,
    Manifold3.cross_eq]
  ring

/-- The coordinate of the vector with a given coordinate. -/
theorem planeCoord_planeVector (h : GaugeAnalysis.Plane.IsContactPair a η) (h0 : η p q ≠ 0) (z : ℂ) :
    planeCoord η p q (planeVector p q z) = z := by
  have hs := h.skew q p
  apply Complex.ext <;> simp only [planeCoord, planeVector_apply, map_add, map_smul, smul_eq_mul,
    h.self, hs] <;> field_simp <;> ring

/-- A vector of the plane is determined by its coordinate. -/
theorem planeVector_planeCoord (h : GaugeAnalysis.Plane.IsContactPair a η) (hE : finrank ℝ E = 3)
    (h0 : η p q ≠ 0) (hp : a p = 0) (hq : a q = 0) (hv : a v = 0) :
    planeVector p q (planeCoord η p q v) = v := by
  have hs := h.skew q p
  obtain ⟨e, -, -, hdec⟩ := h.exists_dual hE hp fun hp0 => h0 (by rw [hp0, map_zero, zero_apply])
  set u := v - planeVector p q (planeCoord η p q v) with hu
  have hpu : η p u = 0 := by
    simp only [hu, planeVector_apply, planeCoord, map_sub, map_add, map_smul, smul_eq_mul, h.self]
    field_simp
    ring
  have hqu : η q u = 0 := by
    simp only [hu, planeVector_apply, planeCoord, map_sub, map_add, map_smul, smul_eq_mul, h.self,
      hs]
    field_simp
    ring
  have hue := hdec u (by simp [hu, planeVector_apply, hp, hq, hv])
  rw [hpu, zero_smul, add_zero] at hue
  rw [hue, map_smul, hs, smul_eq_mul, mul_neg, neg_eq_zero] at hqu
  rw [(mul_eq_zero.1 hqu).resolve_right h0, zero_smul] at hue
  exact (sub_eq_zero.1 hue).symm

end

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x)

/-- The vector with the coordinate `z` in the frame `(ψ, J ψ)` at `x`. -/
abbrev frameVector (x : M) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  planeVector (E := EuclideanSpace ℝ (Fin 3)) (ψ x) (J x (ψ x))

/-- The coordinate of a vector in the frame `(ψ, J ψ)` at `x`. -/
abbrev frameCoord (x : M) (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  planeCoord (GaugeAnalysis.curvatureAt α x) (ψ x) (J x (ψ x)) v

/-- The linearised flow in a frame, by coordinates. -/
theorem framedFlow_eq (φ : ℝ → M → M) (x : M) (t : ℝ) (z : ℂ) :
    framedFlow α J ψ φ x t z =
      frameCoord α J ψ (φ t x) (Manifold3.flowDifferential φ t x (frameVector J ψ x z)) := by
  have h : GaugeAnalysis.curvatureAt α (φ t x) (ψ (φ t x)) (J (φ t x) (ψ (φ t x))) =
      Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] :=
    GaugeAnalysis.bilinear_apply _ _ _
  set W := Manifold3.flowDifferential φ t x (frameVector J ψ x z) with hW
  have hf : framedFlow α J ψ φ x t z =
      (-(GaugeAnalysis.curvatureAt α (φ t x) (ψ (φ t x)) (J (φ t x) (ψ (φ t x))))⁻¹ *
        GaugeAnalysis.curvatureAt α (φ t x) (J (φ t x) (ψ (φ t x))) W) • (1 : ℂ) +
      ((GaugeAnalysis.curvatureAt α (φ t x) (ψ (φ t x)) (J (φ t x) (ψ (φ t x))))⁻¹ *
        GaugeAnalysis.curvatureAt α (φ t x) (ψ (φ t x)) W) • Complex.I := by
    rw [h]
    rfl
  rw [hf]
  apply Complex.ext <;> simp <;> rfl

variable {α J ψ} {φ : ℝ → M → M}

/-- The Reeb flow preserves the contact form. -/
theorem formAt_flowDifferential (hα : Manifold3.IsContactForm o α) (hφ : Manifold3.IsReebFlow α φ)
    (t : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    GaugeAnalysis.formAt α (φ t x) (Manifold3.flowDifferential φ t x v) = GaugeAnalysis.formAt α x v :=
  (GaugeAnalysis.covector_apply _ _).trans ((congrArg (fun β => β x fun _ => v)
    (Manifold3.Reeb.pullback_flow hα.1 hφ t)).trans (GaugeAnalysis.covector_apply _ _).symm)

/-- The Reeb flow preserves the differential of the contact form. -/
theorem curvatureAt_flowDifferential (hα : Manifold3.IsContactForm o α)
    (hφ : Manifold3.IsReebFlow α φ) (t : ℝ) (x : M) (v w : EuclideanSpace ℝ (Fin 3)) :
    GaugeAnalysis.curvatureAt α (φ t x) (Manifold3.flowDifferential φ t x v)
      (Manifold3.flowDifferential φ t x w) = GaugeAnalysis.curvatureAt α x v w := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ t) := hφ.1.comp (contMDiff_const.prodMk contMDiff_id)
  have h := Manifold.extDeriv_pullback hα.1 hs
  rw [Manifold3.Reeb.pullback_flow hα.1 hφ t] at h
  refine (GaugeAnalysis.bilinear_apply _ _ _).trans (Eq.trans ?_ (GaugeAnalysis.bilinear_apply _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun β => β x ![v, w]) h).symm
  refine congrArg (Manifold.extDeriv (𝓡 3) α (φ t x)) (funext fun i => ?_)
  fin_cases i <;> rfl

variable (α J ψ) in
/-- The pair `(ψ, J ψ)` is a positive frame of the contact plane at `x`. -/
structure IsPositiveFrame (x : M) : Prop where
  left : GaugeAnalysis.formAt α x (ψ x) = 0
  right : GaugeAnalysis.formAt α x (J x (ψ x)) = 0
  pos : 0 < GaugeAnalysis.curvatureAt α x (ψ x) (J x (ψ x))

variable {x : M} {t : ℝ}

theorem formAt_frameVector (h : IsPositiveFrame α J ψ x) (z : ℂ) :
    GaugeAnalysis.formAt α x (frameVector J ψ x z) = 0 :=
  apply_planeVector h.left h.right z

/-- Coordinates determine the vectors of a contact plane. -/
theorem injective_frameVector (hα : Manifold3.IsContactForm o α) (h : IsPositiveFrame α J ψ x) :
    Function.Injective (frameVector J ψ x) :=
  Function.LeftInverse.injective (g := frameCoord α J ψ x) fun z =>
    planeCoord_planeVector (GaugeAnalysis.isContactPair hα x) h.pos.ne' z

/-- The linearised flow on the contact planes, by coordinates. -/
theorem flowDifferential_frameVector (hα : Manifold3.IsContactForm o α)
    (hφ : Manifold3.IsReebFlow α φ) (h : IsPositiveFrame α J ψ x)
    (h' : IsPositiveFrame α J ψ (φ t x)) (z : ℂ) :
    Manifold3.flowDifferential φ t x (frameVector J ψ x z) =
      frameVector J ψ (φ t x) (framedFlow α J ψ φ x t z) := by
  rw [framedFlow_eq]
  exact (planeVector_planeCoord (GaugeAnalysis.isContactPair hα _) finrank_euclideanSpace_fin h'.pos.ne'
    h'.left h'.right ((formAt_flowDifferential hα hφ t x _).trans (formAt_frameVector h z))).symm

/-- The linearised flow starts at the identity. -/
theorem framedFlow_zero (hα : Manifold3.IsContactForm o α) (hφ : Manifold3.IsReebFlow α φ)
    (h : IsPositiveFrame α J ψ x) : framedFlow α J ψ φ x 0 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => ?_
  have h0 : ∀ v, Manifold3.flowDifferential φ 0 x v = v := fun v => by
    unfold Manifold3.flowDifferential
    rw [show φ 0 = id from funext hφ.2.1]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      mfderiv_id
  rw [framedFlow_eq, h0, hφ.2.1]
  exact planeCoord_planeVector (GaugeAnalysis.isContactPair hα x) h.pos.ne' z

/-- The determinant of the linearised flow compares the areas of the frames. -/
theorem det_framedFlow (hα : Manifold3.IsContactForm o α) (hφ : Manifold3.IsReebFlow α φ)
    (h : IsPositiveFrame α J ψ x) (h' : IsPositiveFrame α J ψ (φ t x)) :
    (framedFlow α J ψ φ x t).det *
      GaugeAnalysis.curvatureAt α (φ t x) (ψ (φ t x)) (J (φ t x) (ψ (φ t x))) =
        GaugeAnalysis.curvatureAt α x (ψ x) (J x (ψ x)) := by
  have h1 := curvatureAt_flowDifferential hα hφ t x (frameVector J ψ x 1)
    (frameVector J ψ x Complex.I)
  rw [flowDifferential_frameVector hα hφ h h', flowDifferential_frameVector hα hφ h h'] at h1
  have h2 := (pairing_planeVector (GaugeAnalysis.isContactPair hα _) _ _).symm.trans
    (h1.trans (pairing_planeVector (GaugeAnalysis.isContactPair hα x) _ _))
  have h3 := Manifold3.cross_map (framedFlow α J ψ φ x t : ℂ →ₗ[ℝ] ℂ) 1 Complex.I
  have h4 : Manifold3.cross 1 Complex.I = 1 := by simp [Manifold3.cross_eq]
  rw [h4, mul_one] at h3
  rw [h4, one_mul] at h2
  exact (congrArg (· * _) h3.symm).trans h2

/-- The linearised flow composes. -/
theorem framedFlow_add [T2Space M] (hα : Manifold3.IsContactForm o α)
    (hφ : Manifold3.IsReebFlow α φ) (h : IsPositiveFrame α J ψ x)
    (h' : IsPositiveFrame α J ψ (φ t x)) (s : ℝ) (z : ℂ) :
    framedFlow α J ψ φ x (s + t) z = framedFlow α J ψ φ (φ t x) s (framedFlow α J ψ φ x t z) := by
  rw [framedFlow_eq, framedFlow_eq α J ψ φ (φ t x), ← flowDifferential_frameVector hα hφ h h',
    Manifold3.Reeb.flowDifferential_add hα hφ,
    ← Manifold3.Reeb.flow_trajectory hα hφ (hφ.2.2 x) s t]

variable {ψ' : (x : M) → TangentSpace (𝓡 3) x}

/-- The frame of another field, for a complex structure on the contact plane. -/
theorem frameVector_eq (hα : Manifold3.IsContactForm o α) (h : IsPositiveFrame α J ψ x)
    (hJ : J x (J x (ψ x)) = -ψ x) (h' : GaugeAnalysis.formAt α x (ψ' x) = 0) (z : ℂ) :
    frameVector J ψ' x z = frameVector J ψ x (frameCoord α J ψ x (ψ' x) * z) := by
  have e := planeVector_planeCoord (GaugeAnalysis.isContactPair hα x) finrank_euclideanSpace_fin
    h.pos.ne' h.left h.right h'
  refine Eq.trans ?_ (planeVector_planeVector (E := EuclideanSpace ℝ (Fin 3)) (j := J x) hJ _ z)
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => planeVector v (J x v) z) e.symm

/-- **The linearised flow in another frame.** -/
theorem frameCoord_mul_framedFlow (hα : Manifold3.IsContactForm o α)
    (hφ : Manifold3.IsReebFlow α φ) (h : ∀ y ∈ ({x, φ t x} : Set M), IsPositiveFrame α J ψ y)
    (hJ : ∀ y ∈ ({x, φ t x} : Set M), J y (J y (ψ y)) = -ψ y)
    (h' : ∀ y ∈ ({x, φ t x} : Set M), IsPositiveFrame α J ψ' y) (z : ℂ) :
    frameCoord α J ψ (φ t x) (ψ' (φ t x)) * framedFlow α J ψ' φ x t z =
      framedFlow α J ψ φ x t (frameCoord α J ψ x (ψ' x) * z) := by
  have hx : x ∈ ({x, φ t x} : Set M) := by simp
  have hy : φ t x ∈ ({x, φ t x} : Set M) := by simp
  refine injective_frameVector hα (h _ hy) ?_
  rw [← frameVector_eq hα (h _ hy) (hJ _ hy) (h' _ hy).left,
    ← flowDifferential_frameVector hα hφ (h' _ hx) (h' _ hy),
    frameVector_eq hα (h _ hx) (hJ _ hx) (h' _ hx).left,
    flowDifferential_frameVector hα hφ (h _ hx) (h _ hy)]

/-- The flow moves continuous fields of vectors to such fields. -/
theorem continuous_flowDifferential (hφ : Manifold3.IsReebFlow α φ) {X : Type*}
    [TopologicalSpace X] {g : X → M} {τ : X → ℝ} {v : X → EuclideanSpace ℝ (Fin 3)}
    (hτ : Continuous τ) (hv : Continuous fun y => (⟨g y, v y⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun y => (⟨φ (τ y) (g y), Manifold3.flowDifferential φ (τ y) (g y) (v y)⟩ :
      TangentBundle (𝓡 3) M) := by
  have h1 := hφ.1.continuous_tangentMap (by simp)
  have h2 := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3) (M' := M)
    (n := 0)).continuous
  have h3 : Continuous fun y => (⟨τ y, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (Bundle.contMDiff_zeroSection (n := 0) (IB := 𝓘(ℝ, ℝ)) ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).continuous.comp hτ
  refine (h1.comp (h2.comp (h3.prodMk hv))).congr fun y => ?_
  refine congrArg (Bundle.TotalSpace.mk (φ (τ y) (g y))) ?_
  have hm := mfderiv_prod_eq_add_apply ((hφ.1 (τ y, g y)).mdifferentiableAt (by simp))
    (v := ((0 : ℝ), v y))
  exact hm.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))

/-- The coordinate of a continuous field of vectors in a continuous frame. -/
theorem continuous_frameCoord (hα : Manifold.IsSmoothForm (𝓡 3) α) {X : Type*} [TopologicalSpace X]
    {f : X → M} {v : X → EuclideanSpace ℝ (Fin 3)}
    (h₁ : Continuous fun y => (⟨f y, ψ (f y)⟩ : TangentBundle (𝓡 3) M))
    (h₂ : Continuous fun y => (⟨f y, J (f y) (ψ (f y))⟩ : TangentBundle (𝓡 3) M))
    (hv : Continuous fun y => (⟨f y, v y⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ y, IsPositiveFrame α J ψ (f y)) : Continuous fun y => frameCoord α J ψ (f y) (v y) := by
  have hc : ∀ {v w : X → EuclideanSpace ℝ (Fin 3)},
      Continuous (fun y => (⟨f y, v y⟩ : TangentBundle (𝓡 3) M)) →
      Continuous (fun y => (⟨f y, w y⟩ : TangentBundle (𝓡 3) M)) →
      Continuous fun y => GaugeAnalysis.curvatureAt α (f y) (v y) (w y) := fun hv hw =>
    continuous_iff_continuousAt.2 fun y =>
      continuousAt_curvatureAt hα hv.continuousAt hw.continuousAt
  have hinv := (hc h₁ h₂).inv₀ fun y => (h y).pos.ne'
  exact ((Complex.continuous_ofReal.comp (hinv.mul (hc h₂ hv)).neg).add
    ((Complex.continuous_ofReal.comp (hinv.mul (hc h₁ hv))).mul
      (continuous_const (y := Complex.I)))).congr fun y => (Complex.mk_eq_add_mul_I _ _).symm

/-- The linearised flow depends continuously on the starting point and the time, where the frame
is continuous. -/
theorem continuous_framedFlow (hα : Manifold.IsSmoothForm (𝓡 3) α) (hφ : Manifold3.IsReebFlow α φ)
    {X : Type*} [TopologicalSpace X] {g : X → M} {τ : X → ℝ} (hτ : Continuous τ)
    (h₁ : Continuous fun y => (⟨g y, ψ (g y)⟩ : TangentBundle (𝓡 3) M))
    (h₂ : Continuous fun y => (⟨g y, J (g y) (ψ (g y))⟩ : TangentBundle (𝓡 3) M))
    (h₃ : Continuous fun y => (⟨φ (τ y) (g y), ψ (φ (τ y) (g y))⟩ : TangentBundle (𝓡 3) M))
    (h₄ : Continuous fun y => (⟨φ (τ y) (g y), J (φ (τ y) (g y)) (ψ (φ (τ y) (g y)))⟩ :
      TangentBundle (𝓡 3) M))
    (h : ∀ y, IsPositiveFrame α J ψ (φ (τ y) (g y))) :
    Continuous fun y => framedFlow α J ψ φ (g y) (τ y) := by
  have key : ∀ z, Continuous (fun y => (⟨g y, frameVector J ψ (g y) z⟩ : TangentBundle (𝓡 3) M)) →
      Continuous fun y => framedFlow α J ψ φ (g y) (τ y) z := fun z hz =>
    (continuous_frameCoord hα h₃ h₄ (continuous_flowDifferential hφ hτ hz) h).congr fun y =>
      (framedFlow_eq α J ψ φ (g y) (τ y) z).symm
  refine continuous_clm_apply.2 fun z => ?_
  have h1 := key 1 (h₁.congr fun y =>
    congrArg (Bundle.TotalSpace.mk (g y))
      (planeVector_one (E := EuclideanSpace ℝ (Fin 3)) _ _).symm)
  have h2 := key Complex.I (h₂.congr fun y =>
    congrArg (Bundle.TotalSpace.mk (g y))
      (planeVector_I (E := EuclideanSpace ℝ (Fin 3)) _ _).symm)
  refine ((h1.const_smul z.re).add (h2.const_smul z.im)).congr fun y => ?_
  change z.re • framedFlow α J ψ φ (g y) (τ y) 1 +
    z.im • framedFlow α J ψ φ (g y) (τ y) Complex.I = _
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

end EmbeddedContact

end
