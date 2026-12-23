/-
Frames of the threefold along the boundary of a curve, and rotations adapted to them.
-/
import Canon.Lemmas.BareCurves.Linear.Rotation
import Canon.Lemmas.BareCurves.Linear.Sign

/-!
# Adapted rotations

The sign of a holomorphic curve with boundary is the sign for a rotation of the normal planes that
is adapted to frames of the threefold along the boundary.

## Main definitions

* `BareCurves.IsFrameFor i closes u f`: the frames along the boundary that close up.
* `BareCurves.IsPlaneAutomorphism J i u π k k'`: complex automorphisms of the planes `π` that keep
  the boundary condition, with their inverse.

## Main results

* `BareCurves.hasSignFor_iff`: the sign of a curve is the sign for an adapted rotation.
* `BareCurves.IsFrameFor.isBoundaryRotation`: adapted rotations keep the boundary condition.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The frames `f` along the boundary begin with its direction and close up. -/
def IsFrameFor (i : M → X) (closes : C(Circle, OrientedFrameBundle o) → Prop) (u : S → X)
    (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) : Prop :=
  (∀ p, i (f p).1.1 = u p ∧
    ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
    ∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ)

/-- The fields `k` and `k'` of complex maps of the planes `π` are inverse to each other and keep the
boundary condition. -/
structure IsPlaneAutomorphism (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (u : S → X) (π k k' : S → E →L[ℝ] E) : Prop where
  isSmoothAlong : ∀ w, IsSmoothAlong u w →
    IsSmoothAlong u (fun p => k p (w p)) ∧ IsSmoothAlong u fun p => k' p (w p)
  map_structure : ∀ p e, k p (structureAt J (u p) e) = structureAt J (u p) (k p e)
  comp_eq : ∀ p, (k p).comp (k' p) = π p ∧ (k' p).comp (k p) = π p ∧ (π p).comp (k p) = k p ∧
    (k p).comp (π p) = k p ∧ (π p).comp (k' p) = k' p ∧ (k' p).comp (π p) = k' p
  boundary : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v,
    (∃ v', k p (threefoldDeriv i m v) = π p (threefoldDeriv i m v')) ∧
      ∃ v', k' p (threefoldDeriv i m v) = π p (threefoldDeriv i m v')

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The sign of a curve is the sign for a rotation adapted to frames that close up. -/
theorem hasSignFor_iff [BorderedRiemannSurface S] {σ : ℤˣ} : HasSignFor J i closes u σ ↔
    (∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v)) ∧
      ∃ I f, IsNormalRotation J u I ∧ IsFrameFor (E := E) i closes u f ∧ IsAdapted J u i I f ∧
        HasRotationSign J i u I σ := by
  refine and_congr_right fun _ => exists_congr fun I => exists_congr fun f => ?_
  rw [IsFrameFor, HasRotationSign]
  constructor
  · rintro ⟨c, h1, h2, h3, h4, h5⟩
    exact ⟨h1, ⟨h2, h3⟩, h4, c, h5⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, c, h5⟩
    exact ⟨c, h1, h2, h3, h4, h5⟩

/-- At a boundary point a rotation adapted to frames carries the tangent space of the threefold to
itself, up to tangent vectors of the curve. -/
theorem IsFrameFor.exists_apply_threefoldDeriv {I : S → E →L[ℝ] E}
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hf : IsFrameFor (E := E) i closes u f)
    (hi : Function.Injective i) (hI : IsNormalRotation J u I) {p : (𝓡∂ 2).boundary S}
    (hA : I p (frameVector i (f p) 1) = -I p (I p (frameVector i (f p) 2))) {m : M} (hm : i m = u p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ v', I p (threefoldDeriv i m v) = -I p (I p (threefoldDeriv i m v')) := by
  have key (A : E →L[ℝ] E) (hA : ∀ e, A (A (A e)) = -A e) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)
      (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (h0 : A (L (b 0)) = 0)
      (h1 : A (L (b 1)) = -A (A (L (b 2)))) (v : EuclideanSpace ℝ (Fin 3)) :
      ∃ v', A (L v) = -A (A (L v')) := by
    refine ⟨b.repr v 1 • b 2 - b.repr v 2 • b 1, ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_smul, Fin.sum_univ_three, map_add, map_sub, map_neg, h0, h1, hA]
    module
  obtain ⟨h1, r, -, h2⟩ := hf.1 p
  obtain ⟨b, -, h3⟩ := (f p).2
  obtain rfl : m = (f p).1.1 := hi (hm.trans h1.symm)
  have h4 (k : Fin 3) : threefoldDeriv (E := E) i (f p).1.1
      ((b.reindex (finCongr finrank_euclideanSpace_fin)) k) = frameVector i (f p) k := by
    refine congrArg (threefoldDeriv (E := E) i (f p).1.1) ?_
    change _ = ((f p).1.2 _).2
    rw [h3, Module.Basis.reindex_apply]
    rfl
  exact key (I p) (fun e => (hI.2 p e).2.1) (threefoldDeriv i (f p).1.1)
    (b.reindex (finCongr finrank_euclideanSpace_fin))
    ((congrArg (I p) ((h4 0).trans h2)).trans ((hI.2 p _).1.2 ⟨_, rfl⟩))
    ((congrArg (I p) (h4 1)).trans (hA.trans (congrArg (fun e => -I p (I p e)) (h4 2).symm))) v

/-- Adapted rotations keep the boundary condition. -/
theorem IsFrameFor.isBoundaryRotation {I : S → E →L[ℝ] E}
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hf : IsFrameFor (E := E) i closes u f)
    (hi : Function.Injective i) (hI : IsNormalRotation J u I) (hA : IsAdapted J u i I f) :
    IsBoundaryRotation J i u I := by
  refine ⟨hI, fun w hw => ⟨hI.1 w hw.1, fun p => (hI.2 p _).2.1, fun p hp => ?_⟩⟩
  obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
  obtain ⟨v', hv'⟩ := hf.exists_apply_threefoldDeriv hi hI (hA.2.1 ⟨p, hp⟩) hm v
  refine ⟨_, hm, v', ?_⟩
  simp only [hv, map_neg, (hI.2 p _).2.1, neg_neg]
  exact hv'

end BareCurves

end
