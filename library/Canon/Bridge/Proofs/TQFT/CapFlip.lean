/-
The reflection of the copies of the product of the circle and the sphere.
-/
import Canon.Bridge.Proofs.TQFT.CapCopies
import Canon.Bridge.Proofs.TQFT.ClosedFunctional

/-!
# The reflection of the sphere factor in the copies

Reflecting the discs of the near and of the far solid tori gives an orientation preserving
diffeomorphism from the reversed copies of the product of the circle and the sphere to the copies.

## Main results

* `Canon.TubeExterior.exists_capFlip`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.TubeExterior

open TubeSplice (capNear capFar)
open CircleSurgery (circleTimesSphereManifold farTube_eq_nearTube_inv farTube_eq_nearTube_iff)

variable {k : ℕ}

/-- Every point of the copies lies on a near or a far tube. -/
theorem exists_nearTubes_or_farTubes (x : (capUnion k).carrier) :
    (∃ i q, nearTubes k i q = x) ∨ ∃ i q, farTubes k i q = x := by
  obtain ⟨i, y, rfl⟩ := circleTimesSphereManifold.exists_copiesIncl_eq x
  rcases CircleSurgery.range_nearTube_union_range_farTube.ge (mem_univ y) with
    ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact .inl ⟨i, q, rfl⟩
  · exact .inr ⟨i, q, rfl⟩

open Classical in
/-- The reflection of the discs of the near and far tubes. -/
def capFlip (k : ℕ) (x : (capUnion k).carrier) : (capUnion k).carrier :=
  if h : ∃ i q, nearTubes k i q = x then nearTubes k h.choose (discConj h.choose_spec.choose)
  else if h' : ∃ i q, farTubes k i q = x then farTubes k h'.choose (discConj h'.choose_spec.choose)
  else x

theorem capFlip_nearTubes (i : Fin k) (q : Circle × ℂ) :
    capFlip k (nearTubes k i q) = nearTubes k i (discConj q) := by
  have h : ∃ j u, nearTubes k j u = nearTubes k i q := ⟨i, q, rfl⟩
  obtain ⟨hij, hqq⟩ := (circleTimesSphereManifold.copiesIncl_inj).1 h.choose_spec.choose_spec
  rw [capFlip, dif_pos h]
  have e := CircleSurgery.nearTube_injective hqq
  exact congrArg₂ (fun j u => nearTubes k j (discConj u)) hij e

theorem capFlip_farTubes (i : Fin k) (q : Circle × ℂ) :
    capFlip k (farTubes k i q) = farTubes k i (discConj q) := by
  rcases eq_or_ne q.2 0 with hq | hq
  · have h : ¬∃ j u, nearTubes k j u = farTubes k i q := fun ⟨j, u, e⟩ =>
      (farTube_eq_nearTube_iff.1 ((circleTimesSphereManifold.copiesIncl_inj).1 e).2.symm).1 hq
    have h' : ∃ j u, farTubes k j u = farTubes k i q := ⟨i, q, rfl⟩
    obtain ⟨hij, hqq⟩ := (circleTimesSphereManifold.copiesIncl_inj).1 h'.choose_spec.choose_spec
    rw [capFlip, dif_neg h, dif_pos h']
    exact congrArg₂ (fun j u => farTubes k j (discConj u)) hij
      (CircleSurgery.farTube_injective hqq)
  · have e : ∀ u : Circle × ℂ, u.2 ≠ 0 → farTubes k i u = nearTubes k i (u.1, u.2⁻¹) :=
      fun u hu => congrArg (circleTimesSphereManifold.copiesIncl i)
        (farTube_eq_nearTube_inv u.1 hu)
    rw [e q hq, capFlip_nearTubes, e _ (by simpa [discConj_eq] using hq)]
    simp [discConj_eq, map_inv₀]

theorem involutive_capFlip : Involutive (capFlip k) := fun x => by
  rcases exists_nearTubes_or_farTubes x with ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩
  · rw [capFlip_nearTubes, capFlip_nearTubes]
    simp [discConj_eq]
  · rw [capFlip_farTubes, capFlip_farTubes]
    simp [discConj_eq]

/-- Around a point of the image of a tube the reflection is a local diffeomorphism that takes the
reversed orientation to the orientation. -/
theorem capFlip_spec {s : Fin k → Circle × ℂ → (capUnion k).carrier}
    (hs : IsFramedLinkTubes (capUnion k).orientation s)
    (e : ∀ i q, capFlip k (s i q) = s i (discConj q)) (i : Fin k) (q : Circle × ℂ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capFlip k) (s i q) ∧
      PreservesOrientationAt (capUnion k).reverse.orientation (capUnion k).orientation
        (capFlip k) (s i q) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (s i ∘ discConj) := fun u =>
    (discConj.isLocalDiffeomorph u).comp _ _ ((hs.tube i).isLocalDiffeomorph _)
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capFlip k) (s i q) :=
    ((hs.tube i).isLocalDiffeomorph q).of_comp_right
      ((hl q).congr_of_eventuallyEq (Eventually.of_forall fun u => e i u))
  have hq : discConj (discConj q) = q := by simp [discConj_eq]
  refine ⟨hd, ?_⟩
  have h := PreservesOrientationAt.of_comp_right (f := s i ∘ discConj) (x := discConj q)
    (g := capFlip k) (SolidTorus.isOrientationPreserving_of_isOrientedTube
      (hs.reverse_tubes.tube i) (discConj q))
    (PreservesOrientationAt.congr (SolidTorus.isOrientationPreserving_of_isOrientedTube
      (hs.tube i) (discConj q)) (Eventually.of_forall fun u => (e i (discConj u)).trans
        (congrArg (s i) (by simp [discConj_eq]))))
    (by
      show MDifferentiableAt (𝓡 3) (𝓡 3) (capFlip k) (s i (discConj (discConj q)))
      rw [hq]
      exact hd.mdifferentiableAt (by simp))
    ((hl (discConj q)).mdifferentiableAt (by simp))
  rw [show (s i ∘ discConj) (discConj q) = s i q from congrArg (s i) hq] at h
  exact h

theorem isLocalDiffeomorph_capFlip (x : (capUnion k).carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capFlip k) x ∧
      PreservesOrientationAt (capUnion k).reverse.orientation (capUnion k).orientation
        (capFlip k) x := by
  rcases exists_nearTubes_or_farTubes x with ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩
  · exact capFlip_spec (isFramedLinkTubes_nearTubes k) capFlip_nearTubes i q
  · exact capFlip_spec (isFramedLinkTubes_farTubes k) capFlip_farTubes i q

/-- The reflection as an orientation preserving diffeomorphism from the reversed copies. -/
theorem exists_capFlip (k : ℕ) :
    ∃ ψ : (capUnion k).reverse.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (capUnion k).carrier,
      IsOrientationPreserving (capUnion k).reverse.orientation (capUnion k).orientation ψ ∧
        (∀ i q, ψ (nearTubes k i q) = nearTubes k i (discConj q)) ∧
        ∀ i q, ψ (farTubes k i q) = farTubes k i (discConj q) :=
  ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun x => (isLocalDiffeomorph_capFlip x).1)
    involutive_capFlip.bijective, fun x => (isLocalDiffeomorph_capFlip x).2,
    capFlip_nearTubes, capFlip_farTubes⟩

/-- A functional of a manifold read through an orientation preserving diffeomorphism is one of
the manifold it comes from. -/
theorem _root_.Canon.IsClosedFunctional.comp_map {p : ℕ} {a : ℂˣ}
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    {M N : ClosedOrientedManifold 3} {Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ) (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (hψ : IsOrientationPreserving M.orientation N.orientation ψ) :
    IsClosedFunctional θ p (Φ ∘ₗ SkeinModule.map ℂ a ψ.contMDiff ψ.injective hψ) :=
  fun W Ψ hΨ L hL => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk]
    refine hΦ W (Ψ.trans ψ) (hψ.comp hΨ (ψ.mdifferentiable (by simp))
      (Ψ.mdifferentiable (by simp))) _ ?_
    rw [FramedLink.support_map, ← hL, image_image]
    exact image_congr fun v _ => tangentMap_comp_at v (ψ.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)

end Canon.TubeExterior

end
