/-
Embeddings of planes in a plane given by maps of the complex numbers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.FullTurns
import Canon.FactorizationHomology.DiskCells
import Mathlib.Analysis.Complex.Isometry

/-!
# Embeddings of planes in complex coordinates

An embedding of planes in one plane is a tuple of smooth injective maps of `ℂ` with positive
Jacobian determinant and disjoint images.

## Main definitions

* `FactorizationHomology.Bridge.IsPlaneEmbedding`
* `FactorizationHomology.Bridge.complexMap`, `FactorizationHomology.Bridge.ofComplex`
* `FactorizationHomology.Bridge.squeeze`: the radial squeeze into a disc.
* `FactorizationHomology.Bridge.realLinear`: the map `w ↦ a w + b conj w`.
* `FactorizationHomology.Bridge.Kills`: a functor sends a loop to an identity.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff Manifold ComplexConjugate

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- A smooth injective map of `ℂ` with positive Jacobian determinant. -/
structure IsPlaneEmbedding (g : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  injective : Function.Injective g
  det_pos : ∀ z, 0 < LinearMap.det (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ)

namespace IsPlaneEmbedding

variable {g h : ℂ → ℂ}

theorem differentiable (hg : IsPlaneEmbedding g) : Differentiable ℝ g :=
  hg.contDiff.differentiable (by simp)

theorem comp (hg : IsPlaneEmbedding g) (hh : IsPlaneEmbedding h) : IsPlaneEmbedding (g ∘ h) where
  contDiff := hg.contDiff.comp hh.contDiff
  injective := hg.injective.comp hh.injective
  det_pos z := by
    rw [fderiv_comp z (hg.differentiable _) (hh.differentiable _)]
    show 0 < LinearMap.det
      ((fderiv ℝ g (h z) : ℂ →ₗ[ℝ] ℂ).comp (fderiv ℝ h z : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    exact mul_pos (hg.det_pos _) (hh.det_pos _)

theorem of_linear (L : ℂ →L[ℝ] ℂ) (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) :
    IsPlaneEmbedding L where
  contDiff := L.contDiff
  injective := (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) hL.ne').injective
  det_pos z := by rwa [L.fderiv]

theorem const_add (hg : IsPlaneEmbedding g) (c : ℂ) : IsPlaneEmbedding fun z => c + g z where
  contDiff := contDiff_const.add hg.contDiff
  injective := (add_right_injective c).comp hg.injective
  det_pos z := by
    rw [fderiv_const_add]
    exact hg.det_pos z

theorem sub_const (hg : IsPlaneEmbedding g) (c : ℂ) : IsPlaneEmbedding fun z => g z - c := by
  simpa [sub_eq_neg_add] using hg.const_add (-c)

end IsPlaneEmbedding

/-- The map `w ↦ a w + b conj w`. -/
def realLinear (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
theorem realLinear_apply (a b w : ℂ) : realLinear a b w = a * w + b * conj w := by
  simp [realLinear]

theorem det_realLinear (a b : ℂ) :
    LinearMap.det (realLinear a b : ℂ →ₗ[ℝ] ℂ) = Complex.normSq a - Complex.normSq b := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
  ring

theorem realLinear_eq (L : ℂ →L[ℝ] ℂ) :
    realLinear ((L 1 - Complex.I * L Complex.I) / 2) ((L 1 + Complex.I * L Complex.I) / 2) = L := by
  refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => ?_)
  fin_cases i <;> simp [Complex.basisOneI] <;> ring_nf
  simp [Complex.I_sq]

theorem isPlaneEmbedding_mul {a : ℂ} (ha : a ≠ 0) : IsPlaneEmbedding fun z => a * z := by
  have h := IsPlaneEmbedding.of_linear (realLinear a 0) (by simp [det_realLinear, ha])
  have e : (fun z => a * z) = realLinear a 0 := funext fun z => by simp
  rwa [e]

theorem isPlaneEmbedding_real_smul {r : ℝ} (hr : r ≠ 0) :
    IsPlaneEmbedding fun z : ℂ => r • z := by
  simpa [Complex.real_smul] using isPlaneEmbedding_mul (Complex.ofReal_ne_zero.2 hr)

theorem isPlaneEmbedding_id : IsPlaneEmbedding (id : ℂ → ℂ) := by
  simpa [id] using! isPlaneEmbedding_mul one_ne_zero

/-- The radial squeeze of the plane into the disc of radius `1 / k`. -/
def squeeze (k : ℝ) (z : ℂ) : ℂ :=
  (√(1 + ‖k • z‖ ^ 2))⁻¹ • z

theorem continuous_squeeze {T : Type*} [TopologicalSpace T] {k : T → ℝ} {z : T → ℂ}
    (hk : Continuous k) (hz : Continuous z) : Continuous fun q => squeeze (k q) (z q) := by
  simp only [squeeze]
  refine (Continuous.inv₀ (Continuous.sqrt ?_) fun q => ?_).smul hz
  · fun_prop
  · positivity

@[simp]
theorem squeeze_zero_left (z : ℂ) : squeeze 0 z = z := by simp [squeeze]

@[simp]
theorem squeeze_apply_zero (k : ℝ) : squeeze k 0 = 0 := by simp [squeeze]

theorem smul_squeeze (k : ℝ) (z : ℂ) : k • squeeze k z = squeeze 1 (k • z) := by
  rw [squeeze, squeeze, one_smul, smul_comm k]

theorem squeeze_one_eq : squeeze 1 = OpenPartialHomeomorph.univUnitBall (E := ℂ) :=
  funext fun z => by rw [squeeze, one_smul]; rfl

theorem norm_squeeze_one_lt (z : ℂ) : ‖squeeze 1 z‖ < 1 := by
  rw [squeeze_one_eq, ← mem_ball_zero_iff]
  exact OpenPartialHomeomorph.univUnitBall.map_source (x := z) trivial

theorem squeeze_one_mul {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    squeeze 1 (w * z) = w * squeeze 1 z := by
  simp [squeeze, hw]
  ring

theorem isPlaneEmbedding_squeeze_one : IsPlaneEmbedding (squeeze 1) := by
  rw [squeeze_one_eq]
  set e := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hs : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univUnitBall
  have hd : Differentiable ℝ e := hs.differentiable (by simp)
  refine ⟨hs, fun x y h => e.injOn (x₁ := x) (x₂ := y) trivial trivial h, fun z => ?_⟩
  set d : ℂ → ℝ := fun z => LinearMap.det (fderiv ℝ e z : ℂ →ₗ[ℝ] ℂ)
  have hc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
  have hne : ∀ z, d z ≠ 0 := fun z hz => by
    have hmem : e z ∈ Metric.ball (0 : ℂ) 1 := e.map_source (x := z) trivial
    have hi : DifferentiableAt ℝ e.symm (e z) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
        one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have e1 : e.symm ∘ e = id := funext fun x => e.left_inv (x := x) trivial
    have e2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))
      ((fderiv_comp z hi (hd z)).symm.trans (by rw [e1, fderiv_id]))
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show ((ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from rfl,
      LinearMap.det_id] at e2
    rw [show LinearMap.det (fderiv ℝ e z : ℂ →ₗ[ℝ] ℂ) = 0 from hz, mul_zero] at e2
    exact zero_ne_one e2
  have h0 : d 0 = 1 := by
    have h : HasFDerivAt e (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have h1 : HasFDerivAt (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) (0 : ℂ →L[ℝ] ℝ) 0 := by
        have h2 : HasFDerivAt (fun x : ℂ => 1 + ‖x‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
          simpa using ((hasFDerivAt_id (0 : ℂ)).norm_sq.const_add 1)
        simpa [Function.comp_def] using
          (hasDerivAt_inv (by simp : (√(1 + ‖(0 : ℂ)‖ ^ 2) : ℝ) ≠ 0)).comp_hasFDerivAt
            (0 : ℂ) (h2.sqrt (by simp))
      have h3 := h1.smul (hasFDerivAt_id (0 : ℂ))
      rw [show (e : ℂ → ℂ) = (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) • id from rfl]
      refine h3.congr_fderiv ?_
      ext
      simp
    simp [d, h.fderiv]
  by_contra hz
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨z, not_lt.1 hz⟩
    ⟨0, h0 ▸ zero_le_one⟩
  exact hne x hx

theorem isPlaneEmbedding_squeeze (k : ℝ) : IsPlaneEmbedding (squeeze k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact (funext squeeze_zero_left : squeeze 0 = id) ▸ isPlaneEmbedding_id
  have e : squeeze k = (fun z : ℂ => k⁻¹ • z) ∘ squeeze 1 ∘ fun z : ℂ => k • z :=
    funext fun z => by simp only [Function.comp_apply, ← smul_squeeze, inv_smul_smul₀ hk]
  exact e ▸ (isPlaneEmbedding_real_smul (inv_ne_zero hk)).comp
    (isPlaneEmbedding_squeeze_one.comp (isPlaneEmbedding_real_smul hk))

/-- The coordinates of the plane. -/
def planeCoords : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

theorem det_fderiv_conj {g : ℂ → ℂ} (p : EuclideanSpace ℝ (Fin 2))
    (hg : Differentiable ℝ g) :
    LinearMap.det (fderiv ℝ (planeCoords ∘ g ∘ planeCoords.symm) p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.det (fderiv ℝ g (planeCoords.symm p) : ℂ →ₗ[ℝ] ℂ) := by
  have h := (planeCoords.toContinuousLinearEquiv.hasFDerivAt).comp p
    (((hg (planeCoords.symm p)).hasFDerivAt).comp p
      planeCoords.symm.toContinuousLinearEquiv.hasFDerivAt)
  rw [show fderiv ℝ (planeCoords ∘ g ∘ planeCoords.symm) p = _ from h.fderiv]
  exact LinearMap.det_conj (fderiv ℝ g (planeCoords.symm p) : ℂ →ₗ[ℝ] ℂ)
    planeCoords.toLinearEquiv

variable {m n : ℕ}

/-- An embedding of planes in complex coordinates. -/
def complexMap (f : PlanesEmbedding m n) (i : Fin m) : ℂ → ℂ :=
  planeCoords.symm ∘ f.map i ∘ planeCoords

theorem isPlaneEmbedding_complexMap (f : PlanesEmbedding m n) (i : Fin m) :
    IsPlaneEmbedding (complexMap f i) where
  contDiff := planeCoords.symm.contDiff.comp ((f.smooth i).comp planeCoords.contDiff)
  injective := planeCoords.symm.injective.comp ((f.injective i).comp planeCoords.injective)
  det_pos z := by
    have hd : Differentiable ℝ (complexMap f i) :=
      (planeCoords.symm.contDiff.comp ((f.smooth i).comp planeCoords.contDiff)).differentiable
        (n := ∞) (by simp)
    have e : planeCoords ∘ complexMap f i ∘ planeCoords.symm = f.map i :=
      funext fun p => by simp [complexMap]
    have h := det_fderiv_conj (planeCoords z) hd
    rw [e, planeCoords.symm_apply_apply] at h
    exact h ▸ f.det_pos i _

theorem complexMap_ne (f : PlanesEmbedding m 1) (i i' : Fin m) (h : i < i') (z w : ℂ) :
    complexMap f i z ≠ complexMap f i' w :=
  fun e => f.apart i i' h (Subsingleton.elim _ _) _ _ (planeCoords.symm.injective e)

/-- The embedding of planes in a plane given by maps of `ℂ`. -/
def ofComplex (g : Fin m → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i))
    (hapart : ∀ i i', i < i' → ∀ z w, g i z ≠ g i' w) : PlanesEmbedding m 1 where
  index _ := 0
  map i := planeCoords ∘ g i ∘ planeCoords.symm
  smooth i := planeCoords.contDiff.comp ((hg i).contDiff.comp planeCoords.symm.contDiff)
  injective i := planeCoords.injective.comp ((hg i).injective.comp planeCoords.symm.injective)
  positive i p := by
    rw [det_fderiv_conj p (hg i).differentiable]
    exact (hg i).det_pos _
  apart i i' h _ _ _ e := hapart i i' h _ _ (planeCoords.injective e)

theorem ofComplex_complexMap (f : PlanesEmbedding m 1) :
    ofComplex (complexMap f) (isPlaneEmbedding_complexMap f) (complexMap_ne f) = f :=
  PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _)
    (funext fun i => funext fun p => by simp [ofComplex, complexMap])

theorem continuous_ofComplex_toHom {T : Type*} [TopologicalSpace T] (G : T → Fin m → ℂ → ℂ)
    (hG : ∀ t i, IsPlaneEmbedding (G t i))
    (hapart : ∀ t i i', i < i' → ∀ z w, G t i z ≠ G t i' w)
    (hcont : ∀ i, Continuous fun q : T × ℂ => G q.1 i q.2) :
    Continuous fun t =>
      (ofComplex (G t) (hG t) (hapart t)).toHom.{u} :=
  PlanesEmbedding.continuous_toHom _ _ (fun _ => rfl) fun i =>
    planeCoords.continuous.comp ((hcont i).comp
      (continuous_fst.prodMk (planeCoords.symm.continuous.comp continuous_snd)))

variable {C : Type*} [Category C] {X : Type*} [TopologicalSpace X]

/-- The functor sends the loop `γ` to an identity. -/
def Kills (Φ : FundamentalGroupoid X ⥤ C) (γ : I → X) : Prop :=
  ∀ (a : X) (p : Path a a), (∀ t, p t = γ t) → Φ.map (pathClass p) = 𝟙 (Φ.obj ⟨a⟩)

theorem Kills.congr {Φ : FundamentalGroupoid X ⥤ C} {γ γ' : I → X} (h : Kills Φ γ)
    (e : ∀ t, γ t = γ' t) : Kills Φ γ' :=
  fun a p hp => h a p fun t => (hp t).trans (e t).symm

theorem kills_of_pathClass {Φ : FundamentalGroupoid X ⥤ C} {a : X} {p : Path a a}
    (h : Φ.map (pathClass p) = 𝟙 _) : Kills Φ p := by
  intro b q hq
  obtain rfl : b = a := by simpa using hq 0
  obtain rfl : q = p := Path.ext (funext hq)
  exact h

theorem kills_comp_iff {Y : Type*} [TopologicalSpace Y] (Φ : FundamentalGroupoid Y ⥤ C)
    (f : C(X, Y)) {γ : I → X} (hγ : Continuous γ) (hloop : γ 0 = γ 1) :
    Kills (FundamentalGroupoid.map f ⋙ Φ) γ ↔ Kills Φ fun t => f (γ t) := by
  let p : Path (γ 0) (γ 0) := ⟨⟨γ, hγ⟩, rfl, hloop.symm⟩
  refine ⟨fun h => ?_, fun h => kills_of_pathClass (p := p) (h _ (p.map f.continuous) fun _ => rfl)⟩
  exact kills_of_pathClass (p := p.map f.continuous) (h _ p fun _ => rfl)

/-- Loops joined by a homotopy of loops are killed together. -/
theorem kills_iff_of_homotopy (Φ : FundamentalGroupoid X ⥤ C) (G : I × I → X)
    (hG : Continuous G) (hloop : ∀ s, G (0, s) = G (1, s)) :
    Kills Φ (fun t => G (t, 0)) ↔ Kills Φ fun t => G (t, 1) := by
  let side : Path (G (0, 0)) (G (0, 1)) := ⟨⟨fun s => G (0, s), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (G (0, 0)) (G (0, 0)) := ⟨⟨fun t => G (t, 0), by fun_prop⟩, rfl, (hloop 0).symm⟩
  let top : Path (G (0, 1)) (G (0, 1)) := ⟨⟨fun t => G (t, 1), by fun_prop⟩, rfl, (hloop 1).symm⟩
  have h := (Φ.map_comp (pathClass bot) (pathClass side)).symm.trans ((congrArg Φ.map (pathClass_eq
    (Canon.trans_homotopic_trans_of_square ⟨G, hG⟩ bot top side side (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hloop))).trans (Φ.map_comp (pathClass side) (pathClass top)))
  change Φ.map (pathClass bot) ≫ Φ.map (pathClass side) =
    Φ.map (pathClass side) ≫ Φ.map (pathClass top) at h
  constructor
  · intro h0
    rw [h0 _ bot fun _ => rfl, Category.id_comp] at h
    refine kills_of_pathClass (p := top) ((cancel_epi (Φ.map (pathClass side))).1 ?_)
    rw [← h, Category.comp_id]
  · intro h1
    rw [h1 _ top fun _ => rfl, Category.comp_id] at h
    exact kills_of_pathClass (p := bot) ((cancel_mono (Φ.map (pathClass side))).1
      (by rw [h, Category.id_comp]))

end FactorizationHomology.Bridge

end
