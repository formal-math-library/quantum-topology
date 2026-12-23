/-
The disc bundle less a tube is the disc bundle placed in the pair of pants times the circle.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.GluckCriterion.Pieces
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut

/-!
# The disc bundle less a tube

Seen through the exchange of meridians, the image of the small tube under the fibre ball is a ball
of `ℝ³ ∖ 0` times the circle.  So `S² × D²` less that tube is cut along the boundary of a thin
disc bundle and the boundary of a larger tube into `S² × D²` beside a collar, followed by a ball
less two balls times the circle.

## Main definitions

* `BordismB.tubeRadial R K`: the map `φ` with `fibreBall K (smallTube R (a, θ)) = exchange (φ a, θ)`.

## Main results

* `BordismB.IsDiscBundleTube.exists_comp_eq`: the decomposition, given a diffeomorphism of space
  carrying the two standard holes to the two balls.
-/

open Set Filter Topology Function Metric Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A positive homothety of Euclidean space followed by a translation is an injective local
diffeomorphism which preserves orientation. -/
theorem homothety_translate_spec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun v => c + s • v) ∧ Injective (fun v => c + s • v) ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) fun v => c + s • v := by
  have hf : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun v => c + s • v) v = s • ContinuousLinearMap.id ℝ _ := fun v =>
    (((hasFDerivAt_id v).const_smul s).const_add c).fderiv
  refine ⟨fun v => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
      ((contDiff_const.add (contDiff_id.const_smul s)).contMDiff).contMDiffAt) ?_,
    (add_right_injective c).comp (smul_right_injective _ hs.ne'),
    fun v => Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
  · rw [mfderiv_eq_fderiv, hf]
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) s hs.ne').bijective
  · rw [hf]
    show 0 < LinearMap.det (s • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity

end Manifold

namespace BordismB

open SphereDiscModel

/-- The norm of the second coordinate of the exchange. -/
theorem norm_exchange_snd (p : EuclideanSpace ℝ (Fin 3) × Circle) : ‖(exchange p).2‖ = ‖p.1‖ := by
  simp [exchange, norm_smul, norm_circleVector]

variable (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  (K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The map `φ` of space by which the image of the small tube under the fibre ball is a product
with the circle. -/
def tubeRadial (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (exchangeInv (fibreBall K (smallTube R (a, 1)))).1

/-- The radius of the image of the small tube. -/
theorem norm_tubeRadial (a : EuclideanSpace ℝ (Fin 3)) :
    ‖tubeRadial R K a‖ = (64 * denom (R a) (circleVector 1))⁻¹ := by
  rw [tubeRadial, norm_exchangeInv_fst]
  have hD := denom_circle_pos (R a) 1
  have hl : lastPlane (smallTube R (a, 1)) =
      ((1 / 8) * (denom (R a) (circleVector 1))⁻¹) • circleVector 1 := by
    ext i
    fin_cases i <;> simp [lastPlane, smallTube, torusChart, project] <;> ring
  simp only [fibreBall, hl, norm_smul, norm_circleVector]
  rw [Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by positivity), mul_inv]
  ring

/-- The image of the small tube avoids the core. -/
theorem tubeRadial_ne_zero (a : EuclideanSpace ℝ (Fin 3)) : tubeRadial R K a ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_tubeRadial]
  exact (inv_pos.2 (mul_pos (by norm_num) (denom_circle_pos _ _))).ne'

/-- The radius over the ball of radius `6`. -/
theorem norm_tubeRadial_bounds {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ ≤ 6) :
    1 / 832 ≤ ‖tubeRadial R K a‖ ∧ ‖tubeRadial R K a‖ ≤ 13 / 64 := by
  have hD := denom_circle_pos (R a) 1
  obtain ⟨h1, h2⟩ := denom_circle_bounds (R a) 1
  rw [R.norm_map] at h1 h2
  rw [norm_tubeRadial]
  refine ⟨?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  · rw [show (13 : ℝ) / 64 = (64 / 13)⁻¹ by norm_num]
    refine inv_anti₀ (by norm_num) ?_
    nlinarith

/-- The image of the small tube under the fibre ball is a product with the circle. -/
theorem fibreBall_smallTube_eq (a : EuclideanSpace ℝ (Fin 3)) (θ : Circle) :
    fibreBall K (smallTube R (a, θ)) = exchange (tubeRadial R K a, θ) := by
  have hD := denom_circle_pos (R a) 1
  have hd : denom (R a) (circleVector θ) = denom (R a) (circleVector 1) := by
    simp only [denom, norm_circleVector]
  have hl : lastPlane (smallTube R (a, θ)) =
      ((1 / 8) * (denom (R a) (circleVector 1))⁻¹) • circleVector θ := by
    ext i
    fin_cases i <;> simp [lastPlane, smallTube, torusChart, project, hd] <;> ring
  have hf : firstPlane (smallTube R (a, θ)) = firstPlane (smallTube R (a, 1)) := by
    ext i
    fin_cases i <;> simp [firstPlane, smallTube, torusChart, project, hd]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((fibreBall K (smallTube R (a, θ))).1 : EuclideanSpace ℝ (Fin 3)) =
      Schoenflies.sphereRetraction 2 (tubeRadial R K a)
    rw [Schoenflies.coe_sphereRetraction (tubeRadial_ne_zero R K a)]
    have hn : ‖(fibreBall K (smallTube R (a, 1))).2‖ ≠ 0 := by
      rw [← norm_exchangeInv_fst]
      exact norm_ne_zero_iff.2 (tubeRadial_ne_zero R K a)
    unfold tubeRadial
    rw [norm_exchangeInv_fst]
    show _ = ‖(fibreBall K (smallTube R (a, 1))).2‖⁻¹ • ‖(fibreBall K (smallTube R (a, 1))).2‖ •
      ((fibreBall K (smallTube R (a, 1))).1 : EuclideanSpace ℝ (Fin 3))
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    simp only [fibreBall, hf]
  · show (fibreBall K (smallTube R (a, θ))).2 = ‖tubeRadial R K a‖ • circleVector θ
    simp only [fibreBall, hl, norm_tubeRadial, smul_smul, mul_inv]
    congr 1
    ring

/-- The product with the circle is the tube read through the inverse of the exchange. -/
theorem prodMap_tubeRadial :
    Prod.map (tubeRadial R K) (id : Circle → Circle) =
      exchangeInv ∘ fibreBall K ∘ smallTube R := by
  funext p
  have hne : (exchange (tubeRadial R K p.1, p.2)).2 ≠ 0 := by
    show ‖tubeRadial R K p.1‖ • circleVector p.2 ≠ 0
    exact smul_ne_zero (norm_ne_zero_iff.2 (tubeRadial_ne_zero R K p.1))
      (norm_ne_zero_iff.1 (by rw [norm_circleVector]; exact one_ne_zero))
  refine injOn_exchange (x₁ := (tubeRadial R K p.1, p.2))
    (x₂ := exchangeInv (fibreBall K (smallTube R p))) (tubeRadial_ne_zero R K p.1)
    (exchangeInv_fst_ne ?_) ?_
  · show (fibreBall K (smallTube R p)).2 ≠ 0
    rwa [fibreBall_smallTube_eq]
  · show exchange (tubeRadial R K p.1, p.2) = exchange (exchangeInv (fibreBall K (smallTube R p)))
    rw [fibreBall_smallTube_eq, exchange_exchangeInv hne]

variable {R K}

/-- A map of space whose product with the identity of the circle is a positive embedding is a
positive embedding. -/
private theorem spec_of_prodMap {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (Prod.map φ (id : Circle → Circle)))
    (hi : Injective (Prod.map φ (id : Circle → Circle)))
    (ho : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (Prod.map φ (id : Circle → Circle))) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) φ := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ :=
    contMDiff_fst.comp (hd.contMDiff.comp (contMDiff_id.prodMk contMDiff_const) :
      ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 1)) ∞ fun a => (φ a, (1 : Circle)))
  have hb : ∀ a, Bijective (mfderiv (𝓡 3) (𝓡 3) φ a) := fun a => by
    have h : Bijective (mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
        (Prod.map φ (id : Circle → Circle)) (a, 1)) :=
      ((hd (a, 1)).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [mfderiv_prodMap (hs.mdifferentiableAt (by simp)) mdifferentiableAt_id] at h
    refine ⟨fun v w e => ?_, fun v => ?_⟩
    · exact congrArg Prod.fst (h.1 (a₁ := (v, 0)) (a₂ := (w, 0)) (Prod.ext e rfl))
    · obtain ⟨u, hu⟩ := h.2 (v, 0)
      exact ⟨u.1, congrArg Prod.fst hu⟩
  refine ⟨fun a => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hs.contMDiffAt) (hb a),
    fun a b e => congrArg Prod.fst (hi (a₁ := (a, 1)) (a₂ := (b, 1)) (Prod.ext e rfl)),
    fun a => ?_⟩
  exact Manifold.Orientation.PreservesAt.fst_of_prodMap (p := (a, (1 : Circle)))
    (g := (id : Circle → Circle)) (ho _) (Surface.circleOrientation.preservesAt_id _) (hb a)
    (hs.mdifferentiableAt (by simp)) mdifferentiableAt_id

/-- The map `φ` is a positive embedding of space. -/
theorem tubeRadial_spec
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (tubeRadial R K) ∧ Injective (tubeRadial R K) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (tubeRadial R K) := by
  have hne : ∀ p, (fibreBall K (smallTube R p)).2 ≠ 0 := fun p => by
    rw [fibreBall_smallTube_eq, ← norm_ne_zero_iff, norm_exchange_snd]
    exact norm_ne_zero_iff.2 (tubeRadial_ne_zero R K p.1)
  have hS := isLocalDiffeomorph_smallTube R
  have hB := isLocalDiffeomorph_fibreBall K
  have hfst := fun p => IsLocalDiffeomorphAt.comp _ _ (hS p) (hB (smallTube R p))
  refine spec_of_prodMap ?_ ?_ ?_ <;> rw [prodMap_tubeRadial]
  · exact fun p => IsLocalDiffeomorphAt.comp _ _ (hfst p) (exchangeInv_spec (hne p)).1
  · intro p q e
    refine injective_smallTube R (injective_fibreBall K ?_)
    rw [← exchange_exchangeInv (hne p), ← exchange_exchangeInv (hne q)]
    exact congrArg exchange e
  · exact fun p => Manifold.Orientation.PreservesAt.comp (exchangeInv_spec (hne p)).2
      (Manifold.Orientation.PreservesAt.comp (hK _) (hR p)
        ((hB _).contMDiffAt.mdifferentiableAt (by simp))
        ((hS p).contMDiffAt.mdifferentiableAt (by simp)))
      ((exchangeInv_spec (hne p)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((hfst p).contMDiffAt.mdifferentiableAt (by simp))

/-- The two sides of the sum of two levels with separated supports. -/
private theorem setOf_add_sub_one_le {X : Type*} {g g' : X → ℝ} (h : ∀ x, g x = 1 ∨ g' x = 1) :
    {x | g x + g' x - 1 ≤ 0} = {x | g x ≤ 0} ∪ {x | g' x ≤ 0} ∧
      {x | 0 ≤ g x + g' x - 1} = {x | 0 ≤ g x} ∩ {x | 0 ≤ g' x} := by
  refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
  · show g x + g' x - 1 ≤ 0 ↔ g x ≤ 0 ∨ g' x ≤ 0
    rcases h x with e | e <;> rw [e]
    · exact ⟨fun hx => Or.inr (by linarith), by rintro (hx | hx) <;> linarith⟩
    · exact ⟨fun hx => Or.inl (by linarith), by rintro (hx | hx) <;> linarith⟩
  · show 0 ≤ g x + g' x - 1 ↔ 0 ≤ g x ∧ 0 ≤ g' x
    rcases h x with e | e <;> rw [e]
    · exact ⟨fun hx => ⟨zero_le_one, by linarith⟩, fun hx => by linarith [hx.2]⟩
    · exact ⟨fun hx => ⟨by linarith, zero_le_one⟩, fun hx => by linarith [hx.1]⟩

/-- The inverse of the unit diffeomorphism `∅ ⊔ Y ≃ Y` preserves orientation. -/
theorem preserves_emptySum_symm (Y : ClosedOrientedManifold 3) :
    Y.orientation.Preserves ((ClosedOrientedManifold.empty 3).sum Y).orientation
      (ClosedOrientedManifold.emptySum Y).symm :=
  (ClosedOrientedManifold.preserves_emptySum Y).diffeomorph_symm

/-- The thin disc bundle about the core of `S² × D²`. -/
def coreTube (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (q.1, 0 + (1 / 2000 : ℝ) • q.2)

/-- The thin disc bundle is a positive embedding. -/
theorem coreTube_spec :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ coreTube ∧ Injective coreTube ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) coreTube := by
  obtain ⟨hd, hi, ho⟩ := Manifold.homothety_translate_spec (0 : EuclideanSpace ℝ (Fin 2))
    (s := 1 / 2000) (by norm_num)
  exact ⟨fun q => IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1) (hd q.2), injective_id.prodMap hi,
    fun q => Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (ho q.2) mdifferentiableAt_id ((hd q.2).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The size of the thin disc bundle. -/
theorem norm_coreTube (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    EuclideanSpace ℝ (Fin 2)) : ‖(coreTube q).2‖ = 1 / 2000 * ‖q.2‖ := by
  rw [coreTube, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2000)]

variable (R K) in
/-- The small tube of radius `3` in the disc bundle, scaled to radius `1`. -/
def wideTube (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  fibreBall K (smallTube R (0 + (3 : ℝ) • p.1, p.2))

/-- The wide tube is a positive embedding. -/
theorem wideTube_spec
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K)) :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ (wideTube R K) ∧
      Injective (wideTube R K) ∧
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        (wideTube R K) := by
  obtain ⟨hd, hi, ho⟩ :=
    Manifold.homothety_translate_spec (0 : EuclideanSpace ℝ (Fin 3)) (s := 3) (by norm_num)
  have hsc : ∀ p : EuclideanSpace ℝ (Fin 3) × Circle,
      IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
        (Prod.map (fun a : EuclideanSpace ℝ (Fin 3) => 0 + (3 : ℝ) • a) (id : Circle → Circle))
          p := fun p => IsLocalDiffeomorphAt.prodMap (hd p.1)
            ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
  have hS := isLocalDiffeomorph_smallTube R
  have hB := isLocalDiffeomorph_fibreBall K
  refine ⟨fun p => IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (hsc p) (hS _)) (hB _),
    (injective_fibreBall K).comp ((injective_smallTube R).comp (hi.prodMap injective_id)),
    fun p => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := fibreBall K)
    (f := smallTube R ∘ Prod.map (fun a : EuclideanSpace ℝ (Fin 3) => 0 + (3 : ℝ) • a) id) (hK _)
    (Manifold.Orientation.PreservesAt.comp (g := smallTube R)
      (f := Prod.map (fun a : EuclideanSpace ℝ (Fin 3) => 0 + (3 : ℝ) • a) id) (hR _)
      (Manifold.Orientation.PreservesAt.prodMap (ho p.1)
        (Surface.circleOrientation.preservesAt_id _)
        ((hd p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((hS _).contMDiffAt.mdifferentiableAt (by simp))
      ((hsc p).contMDiffAt.mdifferentiableAt (by simp)))
    ((hB _).contMDiffAt.mdifferentiableAt (by simp))
    (((hS _).contMDiffAt.mdifferentiableAt (by simp)).comp p
      ((hsc p).contMDiffAt.mdifferentiableAt (by simp)))

/-- The wide tube is a product with the circle in the exchanged coordinates. -/
theorem wideTube_eq (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    wideTube R K p = exchange (tubeRadial R K ((3 : ℝ) • p.1), p.2) := by
  rw [wideTube, zero_add, fibreBall_smallTube_eq]

/-- The small tube as part of the wide tube. -/
theorem fibreBall_smallTube_eq_wideTube (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    fibreBall K (smallTube R p) = wideTube R K ((1 / 3 : ℝ) • p.1, p.2) := by
  simp [wideTube, smul_smul]

/-- The size of the wide tube. -/
theorem norm_wideTube_bounds {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : ‖p.1‖ ≤ 2) :
    1 / 832 ≤ ‖(wideTube R K p).2‖ ∧ ‖(wideTube R K p).2‖ ≤ 13 / 64 := by
  rw [wideTube_eq, norm_exchange_snd]
  refine norm_tubeRadial_bounds R K ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

variable {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold}
  {i₀ : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {C : BordismB SphereCircle.manifold SphereCircle.manifold}
  {ι : C.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}

/-- The centre of the first hole of the standard pair of pants. -/
private abbrev leftHole : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-(1 / 2))

/-- The centre of the second hole of the standard pair of pants. -/
private abbrev rightHole : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2)

/-- A diffeomorphism which is the identity off a compact part of the unit ball carries the closed
unit ball less the two holes onto the closed unit ball less their images. -/
private theorem image_holes {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hbij : Bijective h) (hK : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, h x = x)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hl : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      h (leftHole + (1 / 4 : ℝ) • v) = b₁ v)
    (hr : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      h (rightHole + (1 / 4 : ℝ) • v) = b₂ v) :
    h '' (closedBall 0 1 \ (ball leftHole (1 / 4) ∪ ball rightHole (1 / 4))) =
      closedBall 0 1 \ (b₁ '' ball 0 1 ∪ b₂ '' ball 0 1) := by
  have hB : ∀ c : EuclideanSpace ℝ (Fin 3),
      ball c (1 / 4) = (fun v => c + (1 / 4 : ℝ) • v) '' ball 0 1 := fun c => by
    ext x
    constructor
    · intro hx
      refine ⟨(4 : ℝ) • (x - c), ?_, by simp [smul_smul]⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff] at hv
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith
  have hcB : h '' closedBall 0 1 = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hc
      have h1 := hK (h x) fun h' => hc (ball_subset_closedBall h')
      rw [hbij.1 h1] at hc
      exact hc hx
    · obtain ⟨x, rfl⟩ := hbij.2 y
      refine ⟨x, ?_, rfl⟩
      by_contra hc
      rw [hK x fun h' => hc (ball_subset_closedBall h')] at hy
      exact hc hy
  rw [image_sdiff hbij.1, image_union, hcB, hB, hB, image_image, image_image,
    image_congr (fun v hv => hl v (ball_subset_closedBall hv)),
    image_congr (fun v hv => hr v (ball_subset_closedBall hv))]

/-- The points of the disc bundle less the tube. -/
private theorem mem_range_iff
    (hCr : range ι = (univ ×ˢ closedBall 0 1) \ (fibreBall K ∘ smallTube R) '' {p | ‖p.1‖ < 1})
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    x ∈ range ι ↔ ‖x.2‖ ≤ 1 ∧ ∀ a, ‖a.1‖ < 1 / 3 → wideTube R K a ≠ x := by
  rw [hCr]
  simp only [Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff,
    Set.mem_image, mem_ofPred_eq, comp_apply, not_exists, not_and]
  refine and_congr_right fun _ => ⟨fun hx a ha e => hx ((3 : ℝ) • a.1, a.2) ?_ ?_,
    fun hx a ha e => hx ((1 / 3 : ℝ) • a.1, a.2) ?_ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  · rw [← e, wideTube, zero_add]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    linarith
  · rw [← e, fibreBall_smallTube_eq_wideTube]

/-- The cut along the boundaries of the thin disc bundle and of the wide tube. -/
private theorem exists_cut_two_tubes
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    (hC : IsDiscBundleTube R K C ι) :
    ∃ (W₁ : BordismB SphereCircle.manifold (SphereCircle.manifold.sum SphereCircle.manifold))
      (W₂ : BordismB (SphereCircle.manifold.sum SphereCircle.manifold) SphereCircle.manifold)
      (ι₁ : W₁.carrier →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (ι₂ : W₂.carrier →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk C ∧
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W₁ ι₁ ∧
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W₂ ι₂ ∧
      range ι₁ = coreTube '' {q | ‖q.2‖ ≤ 1} ∪
        wideTube R K '' {a | 1 / 3 ≤ ‖a.1‖ ∧ ‖a.1‖ ≤ 1} ∧
      range ι₂ = exchange '' ((closedBall 0 1 \
        ((fun v => (1 / 2000 : ℝ) • v) '' ball 0 1 ∪
          (fun v => tubeRadial R K ((3 : ℝ) • v)) '' ball 0 1)) ×ˢ univ) ∧
      (∀ y, ι₁ (W₁.inEnd y) = fibreBall K (smallTube R (torusCollar (0, y)))) ∧
      (∀ y, ι₁ (W₁.outEnd (Sum.inl y)) = coreTube (collar (0, y))) ∧
      (∀ y, ι₁ (W₁.outEnd (Sum.inr y)) = wideTube R K (torusCollar (0, y))) ∧
      (∀ y, ι₂ (W₂.inEnd (Sum.inl y)) = coreTube (collar (0, y))) ∧
      (∀ y, ι₂ (W₂.inEnd (Sum.inr y)) = wideTube R K (torusCollar (0, y))) ∧
      ∀ y, ι₂ (W₂.outEnd y) = collar (0, y) := by
  obtain ⟨hCdom, hCr, hCin, hCout⟩ := hC
  obtain ⟨hF₁d, hF₁i, hF₁o⟩ := wideTube_spec hR hK
  obtain ⟨hF₀d, hF₀i, hF₀o⟩ := coreTube_spec
  have hmem := mem_range_iff hCr
  let g₀ := tubeLevel coreTube fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    EuclideanSpace ℝ (Fin 2) => ‖q.2‖
  let g₁ := tubeLevel (wideTube R K) fun p : EuclideanSpace ℝ (Fin 3) × Circle => ‖p.1‖
  have hg₀ : ∀ x, 1 / 1000 < ‖x.2‖ → g₀ x = 1 := fun x hx => tubeLevel_eq_one hF₀i (by
    rintro ⟨q, hq, rfl⟩
    rw [norm_coreTube] at hx
    linarith [show ‖q.2‖ ≤ 2 from hq])
  have hg₁ : ∀ x, (∀ a, ‖a.1‖ ≤ 2 → wideTube R K a ≠ x) → g₁ x = 1 := fun x hx =>
    tubeLevel_eq_one hF₁i (by rintro ⟨a, ha, e⟩; exact hx a ha e)
  have hsep : ∀ x, g₀ x = 1 ∨ g₁ x = 1 := fun x => by
    by_cases hx : 1 / 1000 < ‖x.2‖
    · exact Or.inl (hg₀ x hx)
    · refine Or.inr (hg₁ x fun a ha e => hx ?_)
      rw [← e]
      linarith [(norm_wideTube_bounds (R := R) (K := K) ha).1]
  have hlev := (isTubeLevel_tubeLevel isRadialCollar_discCollar hF₀d hF₀i hF₀o).add
    (isTubeLevel_tubeLevel isRadialCollar_torusCollar hF₁d hF₁i hF₁o) hsep
  have hband₁ : ∀ a : EuclideanSpace ℝ (Fin 3) × Circle, 1 / 2 < ‖a.1‖ → ‖a.1‖ < 3 / 2 →
      range ι ∈ 𝓝 (wideTube R K a) := fun a h1 h2 => by
    have ho : IsOpen {b : EuclideanSpace ℝ (Fin 3) × Circle | 1 / 2 < ‖b.1‖ ∧ ‖b.1‖ < 3 / 2} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
    refine mem_of_superset ((hF₁d.isOpenMap _ ho).mem_nhds ⟨a, ⟨h1, h2⟩, rfl⟩) ?_
    rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    refine (hmem _).2 ⟨?_, fun c hc e => ?_⟩
    · linarith [(norm_wideTube_bounds (R := R) (K := K) (p := b) (by linarith)).2]
    · rw [hF₁i e] at hc
      linarith
  have hband₀ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      ‖x.2‖ < 1 / 1000 → range ι ∈ 𝓝 x := fun x hx => by
    refine mem_of_superset ((isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds hx) fun y (hy : ‖y.2‖ < 1 / 1000) => (hmem _).2 ⟨?_, ?_⟩
    · linarith
    · intro c hc e
      rw [← e] at hy
      linarith [(norm_wideTube_bounds (R := R) (K := K) (p := c) (by linarith)).1]
  have hin : ∀ y, g₀ (ι (C.inEnd y)) + g₁ (ι (C.inEnd y)) - 1 < -(1 / 2) := fun y => by
    have e : g₁ (ι (C.inEnd y)) = -(2 / 3) := by
      rw [hCin, fibreBall_smallTube_eq_wideTube]
      show tubeLevel _ _ _ = _
      rw [tubeLevel_apply hF₁i]
      dsimp only
      rw [norm_smul, torusCollar_zero, norm_eq_of_mem_sphere]
      norm_num
    rcases hsep (ι (C.inEnd y)) with e0 | e0
    · rw [e0, e]
      norm_num
    · rw [e] at e0
      norm_num at e0
  have hout : ∀ y, 1 / 2 < g₀ (ι (C.outEnd y)) + g₁ (ι (C.outEnd y)) - 1 := fun y => by
    have e : ‖(ι (C.outEnd y)).2‖ = 1 := by
      rw [hCout, collar_eq (by norm_num)]
      simp [norm_circleVector]
    rw [hg₀ _ (by rw [e]; norm_num), hg₁ _ fun a ha ea => by
      have := (norm_wideTube_bounds (R := R) (K := K) ha).2
      rw [ea, e] at this
      norm_num at this]
    norm_num
  obtain ⟨W₁, W₂, ι₁, ι₂, hWc, hd₁, hd₂, hr₁, hr₂, he₁, he₂, hi₁, ho₂⟩ :=
    hCdom.exists_cut_tubeLevel hlev
      (by
        rintro ⟨t, y | y⟩ hp
        · have hp' : |t| < 1 / 2 := hp
          refine hband₀ _ ?_
          show ‖(coreTube (collar (t, y))).2‖ < _
          rw [norm_coreTube, isRadialCollar_discCollar.eq (t, y) hp']
          linarith [(abs_lt.1 hp').2]
        · have hp' : |t| < 1 / 2 := hp
          have e : ‖(torusCollar (t, y)).1‖ = 1 + t :=
            isRadialCollar_torusCollar.eq (t, y) hp'
          exact hband₁ _ (by linarith [(abs_lt.1 hp').1]) (by linarith [(abs_lt.1 hp').2]))
      hin hout
  obtain ⟨hle, hge⟩ := setOf_add_sub_one_le hsep
  rw [hle, setOf_tubeLevel_le hF₀i, setOf_tubeLevel_le hF₁i] at hr₁
  rw [hge, setOf_le_tubeLevel hF₀i, setOf_le_tubeLevel hF₁i] at hr₂
  refine ⟨W₁, W₂, ι₁, ι₂, hWc, hd₁, hd₂, ?_, ?_, fun y => (hi₁ y).trans (hCin y),
    fun y => he₁ _, fun y => he₁ _, fun y => he₂ _, fun y => he₂ _,
    fun y => (ho₂ y).trans (hCout y)⟩
  · rw [hr₁]
    ext x
    simp only [mem_inter_iff, mem_union, hmem]
    constructor
    · rintro ⟨⟨-, hx⟩, hx0 | ⟨a, ha, rfl⟩⟩
      · exact Or.inl hx0
      · exact Or.inr ⟨a, ⟨le_of_not_gt fun hc => hx a hc rfl, ha⟩, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩)
      · have hq' : ‖q.2‖ ≤ 1 := hq
        refine ⟨⟨?_, fun a ha e => ?_⟩, Or.inl ⟨q, hq, rfl⟩⟩
        · rw [norm_coreTube]
          linarith
        · have h1 := (norm_wideTube_bounds (R := R) (K := K) (p := a) (by linarith)).1
          rw [e, norm_coreTube] at h1
          linarith
      · refine ⟨⟨?_, fun b hb e => ?_⟩, Or.inr ⟨a, ha2, rfl⟩⟩
        · linarith [(norm_wideTube_bounds (R := R) (K := K) (p := a) (by linarith)).2]
        · rw [hF₁i e] at hb
          linarith
  · rw [hr₂]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, hmem]
    constructor
    · rintro ⟨⟨hx1, -⟩, hx0, hx3⟩
      have hge0 : 1 / 2000 ≤ ‖x.2‖ := by
        by_contra hc
        refine hx0 ⟨(x.1, (2000 : ℝ) • x.2), ?_, ?_⟩
        · show ‖(2000 : ℝ) • x.2‖ < 1
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2000)]
          linarith
        · simp [coreTube, smul_smul]
      have hne : x.2 ≠ 0 := fun e => by
        rw [e, norm_zero] at hge0
        linarith
      refine ⟨exchangeInv x, ⟨⟨?_, ?_⟩, mem_univ _⟩, exchange_exchangeInv hne⟩
      · rw [mem_closedBall_zero_iff, norm_exchangeInv_fst]
        exact hx1
      · rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩) <;> dsimp only at e
        · have h3 := congrArg norm e
          rw [norm_exchangeInv_fst, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2000)] at h3
          linarith [mem_ball_zero_iff.1 hv]
        · refine hx3 ⟨(v, (exchangeInv x).2), mem_ball_zero_iff.1 hv, ?_⟩
          rw [wideTube_eq, e]
          exact exchange_exchangeInv hne
    · rintro ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩
      have hnot : ∀ a, ‖a.1‖ < 1 → wideTube R K a ≠ exchange p := fun a ha e => by
        rw [wideTube_eq] at e
        have hpne : p.1 ≠ 0 := fun e' => by
          have h3 := congrArg (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            EuclideanSpace ℝ (Fin 2) => ‖q.2‖) e
          simp only [norm_exchange_snd, e', norm_zero, norm_eq_zero] at h3
          exact tubeRadial_ne_zero R K _ h3
        refine hp2 (Or.inr ⟨a.1, mem_ball_zero_iff.2 ha, ?_⟩)
        have h4 := injOn_exchange (x₁ := (tubeRadial R K ((3 : ℝ) • a.1), a.2)) (x₂ := p)
          (tubeRadial_ne_zero R K _) hpne e
        have h5 := congrArg Prod.fst h4
        exact h5
      refine ⟨⟨?_, fun a ha => hnot a (by linarith)⟩, ?_, ?_⟩
      · rw [norm_exchange_snd]
        exact mem_closedBall_zero_iff.1 hp1
      · rintro ⟨q, hq, e⟩
        have h3 := congrArg (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          EuclideanSpace ℝ (Fin 2) => ‖q.2‖) e
        simp only [norm_exchange_snd, norm_coreTube] at h3
        refine hp2 (Or.inl ⟨(2000 : ℝ) • p.1, ?_, by simp [smul_smul]⟩)
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2000)]
        linarith [show ‖q.2‖ < 1 from hq]
      · rintro ⟨a, ha, e⟩
        exact hnot a ha e

/-- The affine map carrying `[0, 1]` to `[-2/3, 0]`. -/
private theorem affineShift_spec (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => (2 * t - 2) / 3) t ∧
      Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
        (fun t : ℝ => (2 * t - 2) / 3) t := by
  have h' : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (2 * t - 2) / 3) (2 / 3) s := fun s => by
    simpa using (((hasDerivAt_id s).const_mul 2).sub_const 2).div_const 3
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3).contMDiff.contMDiffAt)
    ?_, Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (h' t) (by norm_num) _⟩
  rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt (h' t)]
  exact (LinearEquiv.smulOfNeZero ℝ ℝ (2 / 3) (by norm_num)).bijective

/-- The wide tube between radii `1 / 3` and `1` is a domain of the cylinder. -/
private theorem exists_isDomain_shell
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K)) :
    ∃ ιc : (cylinder SphereCircle.manifold).carrier →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        (cylinder SphereCircle.manifold) ιc ∧
      range ιc = wideTube R K '' {a | 1 / 3 ≤ ‖a.1‖ ∧ ‖a.1‖ ≤ 1} ∧
      (∀ y, ιc ((cylinder SphereCircle.manifold).inEnd y) =
        fibreBall K (smallTube R (torusCollar (0, y)))) ∧
      ∀ y, ιc ((cylinder SphereCircle.manifold).outEnd y) = wideTube R K (torusCollar (0, y)) := by
  obtain ⟨hF₁d, hF₁i, hF₁o⟩ := wideTube_spec hR hK
  let β : ℝ × SphereCircle.manifold.carrier →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    wideTube R K ∘ torusCollar ∘ Prod.map (fun t : ℝ => (2 * t - 2) / 3) id
  have hlt : ∀ p : ℝ × SphereCircle.manifold.carrier, p.1 ∈ Ioo (-(1 / 4) : ℝ) 2 →
      -1 < (2 * p.1 - 2) / 3 := fun p hp => by linarith [hp.1]
  have hTp : ∀ p : ℝ × SphereCircle.manifold.carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (Prod.map (fun t : ℝ => (2 * t - 2) / 3) id) p := fun p =>
    IsLocalDiffeomorphAt.prodMap (affineShift_spec p.1).1
      ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph p.2)
  obtain ⟨ιc, hdc, hrc, hic, hoc⟩ := exists_isDomain_cylinder (L := SphereCircle.manifold)
    (o := (Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (β := β)
    (a := -(1 / 4)) (b := 2) (by norm_num) (by norm_num)
    (fun p hp => IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (hTp p) (isLocalDiffeomorphAt_torusCollar (hlt p hp)))
      (hF₁d _))
    (fun p hp q hq e => by
      have h3 := injOn_torusCollar (hlt p hp) (hlt q hq) (hF₁i e)
      simp only [Prod.map, id, Prod.mk.injEq] at h3
      exact Prod.ext (by linarith [h3.1]) h3.2)
    (fun p hp => Manifold.Orientation.PreservesAt.comp (hF₁o _)
      (Manifold.Orientation.PreservesAt.comp (preservesAt_torusCollar (hlt p hp))
        (Manifold.Orientation.PreservesAt.prodMap (affineShift_spec p.1).2
          (Manifold.Orientation.preservesAt_id _ _)
          ((affineShift_spec p.1).1.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
        ((isLocalDiffeomorphAt_torusCollar (hlt p hp)).contMDiffAt.mdifferentiableAt (by simp))
        ((hTp p).contMDiffAt.mdifferentiableAt (by simp)))
      ((hF₁d _).contMDiffAt.mdifferentiableAt (by simp))
      (((isLocalDiffeomorphAt_torusCollar (hlt p hp)).contMDiffAt.mdifferentiableAt (by simp)).comp
        p ((hTp p).contMDiffAt.mdifferentiableAt (by simp))))
  refine ⟨ιc, hdc, ?_, fun y => ?_, fun y => ?_⟩
  · rw [hrc]
    ext x
    simp only [Set.mem_image, mem_prod, mem_univ, and_true, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show 1 / 3 ≤ ‖(torusCollar ((2 * t - 2) / 3, y)).1‖ ∧
        ‖(torusCollar ((2 * t - 2) / 3, y)).1‖ ≤ 1
      rw [show ‖(torusCollar ((2 * t - 2) / 3, y)).1‖ = 1 + (2 * t - 2) / 3 from
        Manifold.norm_radial (show -1 < (2 * t - 2) / 3 by linarith)]
      constructor <;> linarith
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      obtain ⟨y, hy⟩ := exists_torusCollar_eq (p := a) (fun e => by
        rw [e, norm_zero] at ha1
        linarith)
      refine ⟨((3 * ‖a.1‖ - 1) / 2, y), ⟨by linarith, by linarith⟩, ?_⟩
      show wideTube R K (torusCollar ((2 * ((3 * ‖a.1‖ - 1) / 2) - 2) / 3, y)) = wideTube R K a
      rw [show (2 * ((3 * ‖a.1‖ - 1) / 2) - 2) / 3 = ‖a.1‖ - 1 by ring, hy]
  · rw [hic, fibreBall_smallTube_eq_wideTube]
    refine congrArg (wideTube R K) ?_
    refine Prod.ext ?_ rfl
    show Manifold.radial _ = (1 / 3 : ℝ) • (torusCollar (0, y)).1
    simp only [torusCollar, Manifold.radial, smul_smul, Prod.map, id]
    norm_num
  · rw [hoc]
    show wideTube R K (torusCollar ((2 * 1 - 2) / 3, y)) = _
    norm_num

/-- **The disc bundle less the tube is the disc bundle beside a collar, followed by the pair of
pants times the circle.** -/
theorem IsDiscBundleTube.exists_comp_eq
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    (hW : IsDiscBundle W i₀) (hC : IsDiscBundleTube R K C ι)
    {h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hh : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) h)
    (hhK : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, h x = x)
    (hl : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      h (EuclideanSpace.single 0 (-(1 / 2)) + (1 / 4 : ℝ) • v) = (1 / 2000 : ℝ) • v)
    (hr : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      h (EuclideanSpace.single 0 (1 / 2) + (1 / 4 : ℝ) • v) = tubeRadial R K ((3 : ℝ) • v)) :
    ∃ (P : BordismB (SphereCircle.manifold.sum SphereCircle.manifold) SphereCircle.manifold)
      (iP : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      IsPantsTimesCircle P SphereCircle.prod iP ∧
        Hom.mk C = (Hom.mk ((W.sum (cylinder SphereCircle.manifold)).relabelIn
          (ClosedOrientedManifold.emptySum SphereCircle.manifold).symm
          (preserves_emptySum_symm _))).comp (Hom.mk P) := by
  obtain ⟨W₁, W₂, ι₁, ι₂, hWc, hd₁, hd₂, hr₁, hr₂, hi₁, hl₁, hl₁', hl₂, hl₂', ho₂⟩ :=
    exists_cut_two_tubes hR hK hC
  obtain ⟨hWdom, hWr, hWout⟩ := hW
  obtain ⟨hF₀d, hF₀i, hF₀o⟩ := coreTube_spec
  obtain ⟨ιc, hdc, hrc, hic, hoc⟩ := exists_isDomain_shell hR hK
  -- the lower piece
  have hr0 : range (coreTube ∘ i₀) = coreTube '' {q | ‖q.2‖ ≤ 1} := by
    rw [range_comp, hWr]
    congr 1
    ext q
    simp
  have hdisj : Disjoint (range (coreTube ∘ i₀)) (range ιc) := by
    rw [hr0, hrc, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨a, ⟨-, ha⟩, e⟩
    have h1 := (norm_wideTube_bounds (R := R) (K := K) (p := a) (by linarith)).1
    rw [e, norm_coreTube] at h1
    linarith [show ‖q.2‖ ≤ 1 from hq]
  have hlow : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      ((W.sum (cylinder SphereCircle.manifold)).relabelIn
        (ClosedOrientedManifold.emptySum SphereCircle.manifold).symm
        (preserves_emptySum_symm _)) (Sum.elim (coreTube ∘ i₀) ιc) :=
    (hWdom.comp_left_on isOpen_univ (subset_univ _) hF₀i.injOn
      fun q _ => ⟨hF₀d q, hF₀o q⟩).sum hdc hdisj
  have hE₁ := hd₁.equiv hlow
    (hr₁.trans ((congrArg₂ (· ∪ ·) hr0 hrc).symm.trans (Set.Sum.elim_range _ _).symm))
    (fun y => (hi₁ y).trans ((hic y).symm.trans (congrArg (Sum.elim (coreTube ∘ i₀) ιc)
      (inEnd_sum W (cylinder SphereCircle.manifold) (Sum.inr y))).symm))
    (fun y => by
      refine Eq.trans ?_
        (congrArg (Sum.elim (coreTube ∘ i₀) ιc) (outEnd_sum W (cylinder _) y)).symm
      rcases y with y | y
      · exact (hl₁ y).trans (congrArg coreTube (hWout y).symm)
      · exact (hl₁' y).trans (hoc y).symm)
  -- the upper piece
  obtain ⟨P, iP, hPi, hPs, hPu, hPo, hPr, hPl, hPrt, hPout⟩ := exists_pantsTimesCircle
  have hP : IsDomain ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) P iP :=
    ⟨hPi, hPs, hPu, hPo⟩
  refine ⟨P, iP, ⟨hP, hPr, hPl, hPrt, hPout⟩, ?_⟩
  let G : EuclideanSpace ℝ (Fin 3) × Circle →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    exchange ∘ Prod.map h id
  have hPU : range iP ⊆ {p | h p.1 ≠ 0} := by
    rw [hPr]
    rintro p ⟨⟨-, hp⟩, -⟩ (e : h p.1 = 0)
    have e0 := hl 0 (mem_closedBall_self zero_le_one)
    rw [smul_zero, smul_zero, add_zero] at e0
    refine hp (Or.inl ?_)
    rw [h.injective (e.trans e0.symm)]
    exact mem_ball_self (by norm_num)
  have hGd : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × Circle | h p.1 ≠ 0},
      IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ G p ∧
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) G p :=
    fun p hp => by
    have hp' : (Prod.map h (id : Circle → Circle) p).1 ≠ 0 := hp
    have hm : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
        (Prod.map h (id : Circle → Circle)) p := IsLocalDiffeomorphAt.prodMap
      (h.isLocalDiffeomorph p.1) ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
    have hx : exchange = fun p : EuclideanSpace ℝ (Fin 3) × Circle =>
        (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2) := by
      unfold exchange
      rfl
    refine ⟨IsLocalDiffeomorphAt.comp _ _ hm (isLocalDiffeomorphAt_exchange hp'), ?_⟩
    refine Manifold.Orientation.PreservesAt.comp ?_
      (Manifold.Orientation.PreservesAt.prodMap (hh p.1)
        (Surface.circleOrientation.preservesAt_id _)
        (h.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((contMDiffAt_exchange hp').mdifferentiableAt (by simp))
      (hm.contMDiffAt.mdifferentiableAt (by simp))
    rw [hx]
    exact Manifold.preservesAt_meridianSwap hp'
  have hup : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      P (G ∘ iP) := hP.comp_left_on
    (isOpen_ne_fun (h.continuous.comp continuous_fst) continuous_const) hPU
    (fun p hp q hq e => by
      have h3 := injOn_exchange hp hq e
      simp only [Prod.map, id, Prod.mk.injEq] at h3
      exact Prod.ext (h.injective h3.1) h3.2) hGd
  have hGr : range (G ∘ iP) = exchange '' ((closedBall 0 1 \
      ((fun v => (1 / 2000 : ℝ) • v) '' ball 0 1 ∪
        (fun v => tubeRadial R K ((3 : ℝ) • v)) '' ball 0 1)) ×ˢ univ) := by
    rw [range_comp, hPr, ← image_holes h.bijective hhK hl hr, image_comp]
    congr 1
    rw [Set.prodMap_image_prod, image_id]
    rfl
  have hE₂ := hd₂.equiv hup (hr₂.trans hGr.symm)
    (fun y => by
      rcases y with y | y
      · rw [hl₂]
        show _ = exchange (h (iP (P.inEnd (Sum.inl y))).1, (iP (P.inEnd (Sum.inl y))).2)
        rw [hPl]
        dsimp only
        rw [hl _ (sphere_subset_closedBall (SphereCircle.prod y).1.2), collar_eq (by norm_num)]
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [coreTube, exchange]
          rw [Schoenflies.coe_sphereRetraction (smul_ne_zero (by norm_num)
            (ne_zero_of_mem_unit_sphere _)), norm_smul, norm_eq_of_mem_sphere, smul_smul]
          norm_num
        · simp only [coreTube, exchange, norm_smul, norm_eq_of_mem_sphere]
          norm_num
      · rw [hl₂', torusCollar_zero, wideTube_eq]
        show _ = exchange (h (iP (P.inEnd (Sum.inr y))).1, (iP (P.inEnd (Sum.inr y))).2)
        rw [hPrt]
        dsimp only
        rw [hr _ (sphere_subset_closedBall (SphereCircle.prod y).1.2)])
    (fun y => by
      rw [ho₂]
      show exchange (torusCollar (0, y)) = exchange (h (iP (P.outEnd y)).1, (iP (P.outEnd y)).2)
      rw [hPout, torusCollar_zero]
      dsimp only
      rw [hhK _ fun hc => by
        rw [mem_ball_zero_iff, norm_eq_of_mem_sphere] at hc
        exact lt_irrefl _ hc])
  exact hWc.symm.trans (congrArg₂ Hom.comp (Quotient.sound hE₁) (Quotient.sound hE₂))

end BordismB
