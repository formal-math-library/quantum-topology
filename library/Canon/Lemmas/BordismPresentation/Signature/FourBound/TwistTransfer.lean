/-
The class of a twist with support in a ball does not depend on the 3-manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Extension
import Canon.Lemmas.BordismPresentation.Signature.FourBound.PunctureTwist
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Transfer of a twist

The difference of a filling and the same filling with its end renamed does not depend on the
filling, by the tripod.  So it may be computed on the ball extended by the cobordism at a
puncture: for a renaming with support in a ball it is a twisted sphere.

## Main results

* `BordismPresentation.Signature.Filling.delta_map_eq_ball`: the difference is a twisted sphere.
* `BordismPresentation.Signature.Filling.exists_preserves_endChart`: a ball may be read positively.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB Strip

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier]

/-- The difference of a filling and its renaming is the same for all fillings. -/
theorem delta_map_congr (A C : Filling Y) (f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hf : Y.orientation.Preserves Y.orientation f) :
    A.delta (A.map f hf) = C.delta (C.map f hf) := by
  rw [← A.delta_add C (A.map f hf), ← C.delta_add (C.map f hf) (A.map f hf), delta_map,
    C.delta_symm A]
  abel

/-- **Twists in balls are twisted spheres**: a diffeomorphism `f` of `Y` which is `h` in a
positive ball and fixed off it changes every filling by the twisted sphere of the diffeomorphism
`D` which is `h` in the gnomonic chart. -/
theorem delta_map_eq_ball (A : Filling Y) {e₀ : EuclideanSpace ℝ (Fin 3) → Y.carrier}
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀) (hei : Injective e₀)
    (hκ : (Manifold.Orientation.euclidean 4).Preserves A.orientation (A.endChart e₀))
    (h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : ∀ w, R < ‖w‖ → h w = w) (f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hf : Y.orientation.Preserves Y.orientation f) (hfe : ∀ w, f (e₀ w) = e₀ (h w))
    (hfo : ∀ y ∉ range e₀, f y = y)
    (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hD : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation D)
    (hDe : ∀ w, D (gnomonic w) = gnomonic (h w))
    (hDo : ∀ u : (ClosedOrientedManifold.sphere 3).carrier, u.1.ofLp 0 ≤ 0 → D u = u) :
    A.delta (A.map f hf) = ball.delta (ball.map D hD) := by
  have : Nonempty (ClosedOrientedManifold.sphere 3).carrier := ⟨gnomonic 0⟩
  obtain ⟨H, ⟨F⟩⟩ := A.exists_iso_extend_ball he hei hκ h hR f hf hfe hfo D hD hDe hDo
  rw [A.delta_map_congr (ball.extend H) f hf, ← delta_congr_right _ F, delta_extend]

omit [Nonempty Y.carrier] in
/-- A ball in `Y` becomes, possibly after a linear change, a positive chart of the end. -/
theorem exists_preserves_endChart (A : Filling Y) {e₀ : EuclideanSpace ℝ (Fin 3) → Y.carrier}
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀) :
    ∃ r : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 4).Preserves A.orientation (A.endChart (e₀ ∘ r)) := by
  set o := Manifold.Orientation.euclidean 4
  set κ := A.endChart e₀
  have hκ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ κ := A.isLocalDiffeomorph_endChart he
  have hopen : ∀ o' : Manifold.Orientation (𝓡 4) A.carrier,
      IsOpen {z | o.PreservesAt o' κ z} := fun o' =>
    isOpen_iff_mem_nhds.2 fun z hz => hz.eventually ((hκ z).contMDiffAt.of_le (by simp))
  have hcases : o.Preserves A.orientation κ ∨ o.Preserves (-A.orientation) κ := by
    have hsplit : ∀ z, o.PreservesAt A.orientation κ z ∨ o.PreservesAt (-A.orientation) κ z :=
      fun z => o.preservesAt_or_neg A.orientation
        ((hκ z).mfderivToContinuousLinearEquiv (by simp)).bijective
    rcases isPreconnected_univ.subset_or_subset (hopen A.orientation) (hopen (-A.orientation))
      (disjoint_left.2 fun z hz hz' => hz.not_neg hz') (fun z _ => hsplit z) with h | h
    · exact .inl fun z => h (mem_univ z)
    · exact .inr fun z => h (mem_univ z)
  rcases hcases with h | h
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, h⟩
  refine ⟨ContinuousLinearEquiv.neg ℝ, fun z => ?_⟩
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    split.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (-ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).comp
          split.symm.toContinuousLinearMap)
  have hL : A.endChart (e₀ ∘ ContinuousLinearEquiv.neg ℝ) = κ ∘ L := funext fun v => by
    simp [κ, endChart, L]
  have hv : ∀ (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (L v).ofLp i = (if i = 0 then 1 else -1) * v.ofLp i := fun v i => by
    conv_rhs => rw [← split.apply_symm_apply v]
    simp only [L, ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe]
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [split, splitLinear, Fin.succ_ne_zero, Fin.tail]
  have hLo : o.PreservesAt (-o) L z := by
    have hn : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn hn
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      ?_ ?_ ?_
    · exact (Basis.orientation_reindex _ _).symm
    · exact (Basis.orientation_reindex _ _).symm
    rw [mfderiv_eq_fderiv, L.fderiv]
    have hd : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix fun i =>
        L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) =
        Matrix.diagonal fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1 := by
      ext i j
      simp [Basis.toMatrix_apply, hv, Matrix.diagonal]
    show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) < 0
    rw [Basis.det_apply, hd, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  rw [hL]
  have h' := ((Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (L z))).comp hLo
    ((hκ _).mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt)
  rwa [Manifold.Orientation.neg_neg] at h'

end BordismPresentation.Signature.Filling

end
