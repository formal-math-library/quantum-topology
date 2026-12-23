/-
Tests for the Gluck twist.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.GluckTwist
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.GluckTwistDiffeomorph
import Canon.Lemmas.Bordism.GluckTwistNontrivial

/-!
# Tests for the Gluck twist

* Over `1` it is the identity, it fixes the poles of every sphere, over `i` it carries the first
  axis to the second, and it is a bijection, the rotations composing as the points of the circle
  multiply.
* It is not the identity; along the equator it makes one full turn as the circle is run through.
* It is smooth, and it is an orientation-preserving diffeomorphism of `S² × S¹`, so the condition
  of acting trivially speaks about a map of the space `Z(S² × S¹)` of every theory.
* It acts trivially in every Euler characteristic theory.
* One model decides: if the twist induces the identity under one identification with `S² × S¹`,
  it does under all.
* It acts trivially in the colouring theory, where the exchange of two copies of `S² × S¹` does
  not: the condition speaks about the twist and not about all diffeomorphisms.
* It does not act trivially in every theory.
-/

namespace BordismB

namespace GluckTwistSanity

open CategoryTheory
open scoped Manifold ContDiff

/-- A point of the sphere from three coordinates with squares adding up to one. -/
def point (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[a, b, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [h]⟩

/-- Over the point `1` of the circle the twist is the identity. -/
theorem gluckTwist_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    gluckTwist (x, 1) = (x, 1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  ext i
  fin_cases i <;> simp [gluckTwist, axialRotation]

/-- The twist keeps the third coordinate and the point of the circle. -/
theorem gluckTwist_axis (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    (gluckTwist p).1.1 2 = p.1.1 2 ∧ (gluckTwist p).2 = p.2 := by
  refine ⟨?_, rfl⟩
  simp [gluckTwist, axialRotation]

/-- The point `i` of the circle. -/
def imaginaryUnit : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- Over `i` the first axis goes to the second. -/
theorem gluckTwist_I :
    gluckTwist (point 1 0 0 (by norm_num), imaginaryUnit) =
      (point 0 1 0 (by norm_num), imaginaryUnit) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  ext i
  fin_cases i <;> simp [gluckTwist, axialRotation, point, imaginaryUnit]

/-- The rotations compose as the points of the circle multiply. -/
theorem axialRotation_mul (z w : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    axialRotation z (axialRotation w x) = axialRotation (z * w) x := by
  ext i
  fin_cases i <;> simp [axialRotation] <;> ring

/-- The twist is a bijection. -/
theorem bijective_gluckTwist : Function.Bijective gluckTwist := by
  have h : ∀ (z : Circle) (x : EuclideanSpace ℝ (Fin 3)),
      axialRotation z⁻¹ (axialRotation z x) = x := by
    intro z x
    rw [axialRotation_mul, inv_mul_cancel]
    ext i
    fin_cases i <;> simp [axialRotation]
  constructor
  · rintro ⟨x, z⟩ ⟨y, w⟩ hxy
    obtain rfl : z = w := congrArg Prod.snd hxy
    have := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      axialRotation z⁻¹ p.1.1) hxy
    simp only [gluckTwist, h] at this
    rw [Subtype.ext this]
  · rintro ⟨y, z⟩
    refine ⟨((gluckTwist (y, z⁻¹)).1, z), Prod.ext (Subtype.ext ?_) rfl⟩
    show axialRotation z (axialRotation z⁻¹ y) = y
    simpa using h z⁻¹ y

/-- **It is not the identity.** -/
theorem gluckTwist_ne_id : gluckTwist ≠ id := fun h => by
  have := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => p.1.1 0)
    ((congrFun h _).symm.trans gluckTwist_I)
  simp [point] at this

/-- **One full turn.**  Over `z` the first axis goes to `(Re z, Im z, 0)`: along the equator the
twist winds once as the circle is run through. -/
theorem gluckTwist_equator (z : Circle) :
    ((gluckTwist (point 1 0 0 (by norm_num), z)).1.1 0 = (z : ℂ).re ∧
      (gluckTwist (point 1 0 0 (by norm_num), z)).1.1 1 = (z : ℂ).im) ∧
      (gluckTwist (point 1 0 0 (by norm_num), z)).1.1 2 = 0 := by
  simp [gluckTwist, axialRotation, point]

/-- **The twist is smooth.** -/
theorem contMDiff_gluckTwist :
    ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞ gluckTwist := by
  obtain ⟨Y, e, τ, -, -, h⟩ := exists_gluckTwist_datum
  have hg : gluckTwist = e ∘ τ ∘ e.symm :=
    funext fun p => by simp [h (e.symm p), e.apply_symm_apply]
  rw [hg]
  exact e.contMDiff.comp (τ.contMDiff.comp e.symm.contMDiff)

/-- **It is an orientation-preserving diffeomorphism.**  On a closed oriented manifold identified
with the oriented product `S² × S¹` it is one, and it is not the identity. -/
theorem exists_gluckTwist_orientationPreserving :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier),
      Y.orientation.Preserves Y.orientation τ ∧
        Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        (∀ y, e (τ y) = gluckTwist (e y)) ∧ ∃ y, τ y ≠ y := by
  obtain ⟨Y, e, τ, hτ, he, h⟩ := exists_gluckTwist_datum
  refine ⟨Y, e, τ, hτ, he, h, ?_⟩
  by_contra! hid
  exact gluckTwist_ne_id (funext fun p => by simpa [hid] using (h (e.symm p)).symm)

/-- **The condition is not vacuous.**  There is a diffeomorphism, other than the identity, whose
induced map is the identity in every theory in which the twist acts trivially. -/
theorem exists_inducedMap_eq_id :
    ∃ (Y : ClosedOrientedManifold 3) (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
      (hτ : Y.orientation.Preserves Y.orientation τ), (∃ y, τ y ≠ y) ∧
      ∀ Z : TQFT 3 (ModuleCat.{0} ℂ), Z.GluckTwistActsTrivially →
        Z.inducedMap τ hτ = LinearMap.id :=
  let ⟨Y, e, τ, hτ, he, h, hne⟩ := exists_gluckTwist_orientationPreserving
  ⟨Y, τ, hτ, hne, fun _ hZ => hZ Y e τ hτ he h⟩

/-- **Real example.**  The Gluck twist acts trivially in the Euler characteristic theories. -/
theorem gluckTwistActsTrivially_eulerTQFT (κ ℓ : ℂ) :
    (eulerTQFT 3 κ ℓ).GluckTwistActsTrivially := by
  intro Y e τ hτ _ _
  exact congrArg ModuleCat.Hom.hom (eulerMap_ofDiffeo (κ := κ) (ℓ := ℓ) τ hτ)

/-- In the colouring theory a diffeomorphism transports functions of colourings. -/
theorem inducedMap_colouring {M M' : ClosedOrientedManifold 3}
    (h : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) (f : LocallyConstant M.carrier Bool → ℚ)
    (ψ : LocallyConstant M'.carrier Bool) :
    ((colouringTQFT ℚ Bool 3).inducedMap h hh : (LocallyConstant M.carrier Bool → ℚ) →
      LocallyConstant M'.carrier Bool → ℚ) f ψ = f (ψ.comap ⟨h, h.continuous⟩) := by
  rw [show (colouringTQFT ℚ Bool 3).inducedMap h hh =
    Colouring.pushforward ℚ Bool ⟨h, h.continuous⟩ from Colouring.colourMap_ofDiffeo h hh]
  rfl

/-- **The choices are harmless.**  If the twist induces the identity under one identification of
one manifold with `S² × S¹`, it acts trivially. -/
theorem gluckTwistActsTrivially_of_one {k : Type} [Field k] (Z : TQFT 3 (ModuleCat.{0} k))
    (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hτ : Y.orientation.Preserves Y.orientation τ)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (h : ∀ y, e (τ y) = gluckTwist (e y)) (hid : Z.inducedMap τ hτ = LinearMap.id) :
    Z.GluckTwistActsTrivially := by
  intro Y' e' τ' hτ' he' h'
  let φ : Y'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier := e'.trans e.symm
  have hφ : Y'.orientation.Preserves Y.orientation φ :=
    Manifold.Orientation.Preserves.diffeomorph_trans he' he.diffeomorph_symm
  have hc : ∀ y, (τ'.trans φ) y = (φ.trans τ) y := fun y => by
    show e.symm (e' (τ' y)) = τ (e.symm (e' y))
    rw [h', ← e.apply_symm_apply (e' y), ← h, e.symm_apply_apply, e.symm_apply_apply]
  have hm : ((Hom.ofDiffeo τ' hτ' : Y' ⟶ Y') ≫ (Hom.ofDiffeo φ hφ : Y' ⟶ Y) : Y' ⟶ Y) =
      ((Hom.ofDiffeo φ hφ : Y' ⟶ Y) ≫ (Hom.ofDiffeo τ hτ : Y ⟶ Y) : Y' ⟶ Y) :=
    (Hom.ofDiffeo_comp_ofDiffeo τ' hτ' φ hφ).trans
      ((Hom.ofDiffeo_congr _ _ hc).trans (Hom.ofDiffeo_comp_ofDiffeo φ hφ τ hτ).symm)
  have hk : Z.inducedMap φ hφ ∘ₗ Z.inducedMap τ' hτ' = Z.inducedMap τ hτ ∘ₗ Z.inducedMap φ hφ := by
    have := congrArg (fun ψ => (Z.map ψ).hom) hm
    simp only [Z.map_comp] at this
    exact this
  rw [hid, LinearMap.id_comp] at hk
  let i : Z.obj Y' ≅ Z.obj Y := Z.toFunctor.mapIso (ClosedOrientedManifold.isoOfDiffeo φ hφ)
  exact LinearMap.ext fun x =>
    (ConcreteCategory.bijective_of_isIso i.hom).1 (LinearMap.congr_fun hk x)

/-- **One manifold decides.**  Under any identification of a manifold with `S² × S¹` the twist acts
trivially exactly when its own induced map is the identity. -/
theorem gluckTwistActsTrivially_iff {k : Type} [Field k] (Z : TQFT 3 (ModuleCat.{0} k))
    (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hτ : Y.orientation.Preserves Y.orientation τ)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (h : ∀ y, e (τ y) = gluckTwist (e y)) :
    Z.GluckTwistActsTrivially ↔ Z.inducedMap τ hτ = LinearMap.id :=
  ⟨fun hZ => hZ Y e τ hτ he h, gluckTwistActsTrivially_of_one Z Y e τ hτ he h⟩

/-- **Real example where diffeomorphisms act.**  In the theory of colourings with two colours the
twist acts trivially, while the exchange of two copies of `S² × S¹` does not. -/
theorem gluckTwistActsTrivially_colouringTQFT :
    (colouringTQFT ℚ Bool 3).GluckTwistActsTrivially ∧
      ∀ (Y : ClosedOrientedManifold 3), Nonempty Y.carrier →
        (colouringTQFT ℚ Bool 3).inducedMap (ClosedOrientedManifold.sumComm Y Y)
          (ClosedOrientedManifold.preserves_sumComm Y Y) ≠ LinearMap.id := by
  refine ⟨fun Y e τ hτ _ _ => ?_, fun Y hY H => ?_⟩
  · have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Manifold.connectedSpace_sphere 2
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace Y.carrier := e.symm.surjective.connectedSpace e.symm.continuous
    refine LinearMap.ext fun f => funext fun ψ => ?_
    refine (inducedMap_colouring τ hτ f ψ).trans
      (congrArg f (LocallyConstant.ext fun y => ?_))
    exact ψ.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  · obtain ⟨y⟩ := hY
    let ψ : LocallyConstant (Y.sum Y).carrier Bool :=
      (LocallyConstant.sumEquiv Y.carrier Y.carrier Bool).symm
        (LocallyConstant.const _ true, LocallyConstant.const _ false)
    let f : LocallyConstant (Y.sum Y).carrier Bool → ℚ :=
      fun c => if c (Sum.inl y) = true then 1 else 0
    have h1 := inducedMap_colouring
      (ClosedOrientedManifold.sumComm Y Y) (ClosedOrientedManifold.preserves_sumComm Y Y) f ψ
    rw [H] at h1
    have h2 : f ψ = 1 := if_pos rfl
    have h3 : f (ψ.comap ⟨ClosedOrientedManifold.sumComm Y Y,
        (ClosedOrientedManifold.sumComm Y Y).continuous⟩) = 0 := if_neg (fun h => Bool.false_ne_true h)
    rw [h3] at h1
    exact one_ne_zero (h2.symm.trans h1)

/-- **The condition can fail.**  There is a theory, over the complex numbers, in which the twist
does not act trivially. -/
theorem exists_not_gluckTwistActsTrivially :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ¬ Z.GluckTwistActsTrivially :=
  exists_tqft_not_gluckTwistActsTrivially

end GluckTwistSanity

end BordismB
