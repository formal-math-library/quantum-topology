/-
Subsets that embed in the three-sphere turning orientations one way.
-/
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Sides that embed in the three-sphere

A subset of an oriented three-manifold embeds in the three-sphere if near it some map is injective
and a local diffeomorphism preserving the orientation and some orientation of the sphere.  In a
connected manifold this passes back along diffeomorphisms, and it only has to be checked on a
compact set, pointwise.

## Main results

* `FarFloer.Sutured.TautFlow.EmbedsInSphereThree.comap`
* `FarFloer.Sutured.TautFlow.embedsInSphereThree_of_forall`
-/

noncomputable section

open Set Filter Function Topology
open Canon
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {S T : Set N}

/-- Near the set some map into the three-sphere is injective and a local diffeomorphism that
preserves the orientation and an orientation of the sphere. -/
def EmbedsInSphereThree (o : ManifoldOrientation (𝓡 3) N) (S : Set N) : Prop :=
  ∃ (o' : ManifoldOrientation (𝓡 3) SphereThree) (F : N → SphereThree) (U : Set N),
    IsOpen U ∧ S ⊆ U ∧ InjOn F U ∧
      ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x ∧ PreservesOrientationAt o o' F x

/-- Reversing the orientation keeps sets embedded. -/
theorem EmbedsInSphereThree.neg (h : EmbedsInSphereThree o S) : EmbedsInSphereThree (-o) S :=
  let ⟨o', F, U, hU, hS, hF, hd⟩ := h
  ⟨-o', F, U, hU, hS, hF, fun x hx =>
    ⟨(hd x hx).1, preservesOrientationAt_neg_neg_iff.2 (hd x hx).2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near a point where a map is a local diffeomorphism it is one. -/
theorem eventually_isLocalDiffeomorphAt {F : N → SphereThree} {x : N}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := by
  obtain ⟨Φ, hx, he⟩ := h
  exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩

/-- A compact set embeds if a map is injective on it and at each of its points is a local
diffeomorphism preserving the orientations. -/
theorem embedsInSphereThree_of_forall (hS : IsCompact S)
    {o' : ManifoldOrientation (𝓡 3) SphereThree} {F : N → SphereThree} (hinj : InjOn F S)
    (hd : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x)
    (ho : ∀ x ∈ S, PreservesOrientationAt o o' F x) : EmbedsInSphereThree o S := by
  set O := interior {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y}
  have hO : ∀ y ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy =>
    (interior_subset hy : y ∈ {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y})
  obtain ⟨W, hW, hSW, hWO, hWi, hWo⟩ := exists_isOpen_injOn_preservesOrientationAt
    (o := o) (o' := o') hS isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.2 (eventually_isLocalDiffeomorphAt (hd x hx)))
    (fun y hy => ((hO y hy).contMDiffAt.of_le (by simp)).contMDiffWithinAt) hinj ho
  exact ⟨o', F, W, hW, hSW, hWi, fun x hx => ⟨hO x (hWO hx), hWo x hx⟩⟩

/-- A diffeomorphism of a connected oriented manifold preserves the orientation everywhere or
reverses it everywhere. -/
theorem forall_preservesOrientationAt_or_neg [PreconnectedSpace N]
    (o : ManifoldOrientation (𝓡 3) N) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    (∀ x, PreservesOrientationAt o o Φ x) ∨ ∀ x, PreservesOrientationAt o (-o) Φ x := by
  rcases isEmpty_or_nonempty N with h | ⟨⟨x⟩⟩
  · exact .inl isEmptyElim
  have hb : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) Φ y) := fun y =>
    bijective_differential (Φ.isLocalDiffeomorph y) (by simp)
  refine (preservesOrientationAt_or_neg (o := o) (o' := o) (hb x)).imp (fun h y => ?_) fun h y => ?_
  all_goals
    exact PreservesOrientationAt.of_isPreconnected (f := ⇑Φ) isPreconnected_univ
      (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ x) h
      (mem_univ y)

/-- What a diffeomorphism carries into an embedded set embeds. -/
theorem EmbedsInSphereThree.comap [PreconnectedSpace N] (h : EmbedsInSphereThree o T)
    (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : MapsTo Φ S T) : EmbedsInSphereThree o S := by
  obtain ⟨o', F, U, hU, hT, hF, hd⟩ := h
  have key : ∀ o₁ o₂, (∀ x, PreservesOrientationAt o o₁ Φ x) →
      (∀ y ∈ U, PreservesOrientationAt o₁ o₂ F y) → EmbedsInSphereThree o S := fun o₁ o₂ h1 h2 =>
    ⟨o₂, F ∘ Φ, Φ ⁻¹' U, hU.preimage Φ.continuous, fun x hx => hT (hΦ hx),
      fun x hx y hy he => Φ.injective (hF hx hy he), fun x hx =>
      ⟨(Φ.isLocalDiffeomorph x).comp (g := F) (hg := (hd _ hx).1),
        (h2 _ hx).comp (h1 x) ((hd _ hx).1.contMDiffAt.mdifferentiableAt (by simp))
          (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))⟩⟩
  rcases forall_preservesOrientationAt_or_neg o Φ with hp | hp
  · exact key o o' hp fun y hy => (hd y hy).2
  · exact key (-o) (-o') hp fun y hy => preservesOrientationAt_neg_neg_iff.2 (hd y hy).2

end FarFloer.Sutured.TautFlow

end
