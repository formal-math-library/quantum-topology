/-
A bounding manifold whose boundary is identified through another diffeomorphism, and the
rotations of the 3-torus.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Changing the identification of the boundary of a bounding manifold

A bounding manifold `W` of an oriented manifold `P` comes with a collar, which identifies the
boundary of `W` with `P`.  Preceding the collar by an orientation-preserving diffeomorphism `e`
of `P` gives another bounding manifold of `P`: the same manifold `W`, whose boundary is
identified with `P` in another way.  It is a different bounding manifold as soon as `e` moves a
point, and what is cobordant to `W` along a map `φ` is cobordant to it along `e⁻¹ ∘ φ`.

## Main definitions

* `BordismB.Bounding.precomp W e he`: the bounding manifold `W` with its collar preceded by the
  orientation-preserving diffeomorphism `e`.
* `BordismB.SolidTorus.threeTorusRotation c`: the rotation of the first circle of the 3-torus
  `S¹ × T²` by the element `c` of the circle.

## Main results

* `BordismB.Bounding.precomp_ne`: if `e` moves a point, `W.precomp e he` is not `W`.
* `BordismB.Bounding.IsCobordant.precomp`: a bounding manifold cobordant to `W` along `φ` is
  cobordant to `W.precomp e he` along `e⁻¹ ∘ φ`.
* `BordismB.SolidTorus.preserves_threeTorusRotation`: the rotations of the 3-torus preserve its
  orientation.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P₁ : Type} [TopologicalSpace P₁] [ChartedSpace H P₁] [IsManifold I ∞ P₁]
  {o₁ : Manifold.Orientation I P₁}

/-- The bounding manifold `W` of `P` with its boundary identified with `P₁` through the
orientation-preserving diffeomorphism `e` from `P₁` to `P`: the same manifold, with the collar
`(t, p) ↦ W.collar (t, e p)`. -/
def precomp (W : Bounding I P o) (e : P₁ ≃ₘ^∞⟮I, I⟯ P) (he : o₁.Preserves o e) :
    Bounding I P₁ o₁ where
  carrier := W.carrier
  orientation := W.orientation
  collar := W.collar ∘ Prod.map id e
  isLocalDiffeomorph_collar :=
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
      e).isLocalDiffeomorph_comp_diffeomorph_iff.2 W.isLocalDiffeomorph_collar
  injective_collar := W.injective_collar.comp (injective_id.prodMap e.injective)
  reverses_collar := fun x =>
    Manifold.Orientation.PreservesAt.comp (W.reverses_collar (Prod.map id e x))
      (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t) he
        mdifferentiable_id (e.mdifferentiable (by simp)) x)
      ((W.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp)) _)
      ((mdifferentiable_id.prodMap (e.mdifferentiable (by simp))) x)
  boundary_eq := by
    rw [W.boundary_eq, image_comp]
    congr 1
    ext p
    constructor
    · intro hp
      exact ⟨(p.1, e.symm p.2), hp, Prod.ext rfl (e.apply_symm_apply p.2)⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq

/-- If the diffeomorphism `e` moves a point, the bounding manifold `W` with its boundary
identified through `e` is not the bounding manifold `W`: the collars differ. -/
theorem precomp_ne (W : Bounding I P o) {e : P ≃ₘ^∞⟮I, I⟯ P} (he : o.Preserves o e) {p : P}
    (hp : e p ≠ p) : W.precomp e he ≠ W := by
  intro h
  have h1 : HEq (W.precomp e he).collar W.collar := by rw [h]
  have h2 : W.collar ∘ Prod.map id e = W.collar := eq_of_heq h1
  exact hp (congrArg Prod.snd (W.injective_collar (congrFun h2 (Manifold.halfLineMk 0, p))))

/-- A bounding manifold which is cobordant to `W` along the map `φ` is cobordant along
`e⁻¹ ∘ φ` to `W` with its boundary identified through `e`: the closed manifold made of the two
is the same. -/
theorem IsCobordant.precomp {W₁ : Bounding I P₁ o₁} {W : Bounding I P o} {φ : P₁ → P}
    (h : W₁.IsCobordant W φ) (e : P ≃ₘ^∞⟮I, I⟯ P) (he : o.Preserves o e) :
    W₁.IsCobordant (W.precomp e he) (e.symm ∘ φ) := by
  obtain ⟨V, iT, iC, iM, oV, k, k', hs, Z, hZ⟩ := h
  refine ⟨V, iT, iC, iM, oV, k, k', ?_, Z, hZ⟩
  have hc : (W.precomp e he).collar ∘ Prod.map id (e.symm ∘ φ) = W.collar ∘ Prod.map id φ :=
    funext fun q => congrArg W.collar (Prod.ext rfl (e.apply_symm_apply (φ q.2)))
  rw [hc]
  exact hs

end Bounding

namespace SolidTorus

/-- The rotation of the circle by the element `c`: the diffeomorphism `z ↦ c * z`. -/
def circleRotation (c : Circle) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.mulLeft c
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- The rotations of the circle preserve its counterclockwise orientation. -/
theorem preserves_circleRotation (c : Circle) :
    Surface.circleOrientation.Preserves Surface.circleOrientation (circleRotation c) := by
  intro z
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine Manifold.Orientation.preservesAt_circle_of_lift_pos (g := fun t => a + t)
    (fun _ => rfl) Surface.preserves_circleExp Surface.preserves_circleExp
    (fun t => (Circle.exp_add a t).symm) ?_
    ((circleRotation (Circle.exp a)).mdifferentiable (by simp) _)
  rw [deriv_const_add, deriv_id'']
  exact one_pos

/-- The rotation by the element `c` of the circle charted over the half-line. -/
def coreRotation (c : Circle) : Core ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Core :=
  ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.trans (circleRotation c)).trans
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)

/-- The rotations of the circle charted over the half-line preserve its orientation. -/
theorem preserves_coreRotation (c : Circle) :
    coreOrientation.Preserves coreOrientation (coreRotation c) := by
  have h1 : Surface.circleOrientation.Preserves coreOrientation
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans h1.diffeomorph_symm
      (preserves_circleRotation c)) h1

/-- The rotation of the first circle of the 3-torus `S¹ × T²` by the element `c` of the
circle. -/
def threeTorusRotation (c : Circle) :
    ThreeTorus ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ ThreeTorus :=
  (coreRotation c).prodCongr (Diffeomorph.refl (𝓡∂ (1 + 1)) Manifold.TorusOverHalfSpace ∞)

/-- The rotations of the 3-torus preserve its orientation. -/
theorem preserves_threeTorusRotation (c : Circle) :
    threeTorusOrientation.Preserves threeTorusOrientation (threeTorusRotation c) :=
  Manifold.Orientation.Preserves.prodMap (preserves_coreRotation c)
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    ((coreRotation c).mdifferentiable (by simp))
    ((Diffeomorph.refl (𝓡∂ (1 + 1)) Manifold.TorusOverHalfSpace ∞).mdifferentiable (by simp))

/-- The rotation of the 3-torus by an element `c ≠ 1` of the circle moves every point. -/
theorem threeTorusRotation_ne {c : Circle} (hc : c ≠ 1) (p : ThreeTorus) :
    threeTorusRotation c p ≠ p := by
  intro h
  have h1 : c * (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm p.1 =
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm p.1 :=
    congrArg (fun q : ThreeTorus => (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm q.1) h
  exact hc (mul_eq_right.1 h1)

end SolidTorus

end BordismB
