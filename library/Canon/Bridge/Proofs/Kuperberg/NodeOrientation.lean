/-
Orientation of a homeomorphism from a node read in a chart at one point of the surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# Orientation of a homeomorphism from a node

A homeomorphism from the manifold of a node to a split manifold that matches the surfaces and sides
preserves orientation if at one point a positive chart of the surface extends to a positive
parametrisation of space with the sides below and above.  With the first coordinates of chart and
space turned round, it reverses orientation if the chart is negative.

## Main results

* `Canon.flipAt`: one coordinate turned round, which reverses orientation;
* `Canon.SplittingNode.isTopologicallyOrientationPreserving_of_chart`.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

/-- Euclidean space with the coordinate `i` turned round. -/
def flipAt {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin n =>
    if j = i then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv

theorem flipAt_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    flipAt i v j = if j = i then -v j else v j := by
  by_cases h : j = i <;> simp [flipAt, h]

/-- Turning one coordinate round carries the opposite of the standard orientation to it. -/
theorem preservesOrientation_flipAt {n : ℕ} (i₀ : Fin n) :
    PreservesOrientation (flipAt i₀).toLinearEquiv.toLinearMap (-euclideanOrientation n)
      (euclideanOrientation n) := by
  have hdet : LinearMap.det (flipAt i₀).toLinearEquiv.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    have hd : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (flipAt i₀).toLinearEquiv.toLinearMap =
        Matrix.diagonal fun i => if i = i₀ then (-1 : ℝ) else 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> by_cases h0 : i = i₀ <;>
        simp_all [flipAt_apply, EuclideanSpace.basisFun_apply]
    rw [hd, Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  have hneg : PreservesOrientation (flipAt i₀).toLinearEquiv.toLinearMap (euclideanOrientation n)
      (-euclideanOrientation n) :=
    (preservesOrientation_or_neg (flipAt i₀).toLinearEquiv.bijective _ _).resolve_left fun h => by
      have := (preservesOrientation_self_iff_det_pos _ _).1 h
      rw [hdet] at this
      linarith
  have := preservesOrientation_neg_iff.2 hneg
  rwa [show - -euclideanOrientation n = euclideanOrientation n from
    neg_neg (euclideanOrientation n)] at this

namespace SplittingNode

variable {F : ClosedOrientedManifold 2} {M' M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {N : SplittingNode M'}
  {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier} {Ψ : M'.carrier ≃ₜ M.carrier}
  {ι : F.carrier → M.carrier} {U V : Set M.carrier}
  {c : OpenPartialHomeomorph F.carrier (EuclideanSpace ℝ (Fin 2))} {p : F.carrier}

/-- The homeomorphism itself preserves orientation when a positive parametrisation of the target
near a point of the surface has a positive chart of the surface as horizontal plane and the two
sides below and above. -/
theorem isTopologicallyOrientationPreserving_of_chart
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = ι q) (hU : Ψ '' closure N.middle.lowSide = U)
    (hV : Ψ '' N.middle.lowSideᶜ = V) (hp : p ∈ c.source) (hcp : c p = 0)
    (hcs : MDifferentiableAt (𝓡 2) (𝓡 2) c p) (hcs' : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0)
    (hco : PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap
      (F.orientation.orient p) (euclideanOrientation 2))
    (K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M.carrier) (h0 : 0 ∈ K.source)
    (hfix : ∀ v ∈ K.source, v 2 = 0 → K v = ι (c.symm (planeLineSplit v).1))
    (hKU : ∀ v ∈ K.source, K v ∈ U → v 2 ≤ 0) (hKV : ∀ v ∈ K.source, K v ∈ V → 0 ≤ v 2)
    (hK : IsTopologicallyOrientationPreservingAt (standardOrientation 3) M.orientation K 0) :
    IsTopologicallyOrientationPreserving M'.orientation M.orientation Ψ := by
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hcp ▸ c.map_source hp
  have hcp' : c.symm 0 = p := by rw [← hcp, c.left_inv hp]
  have hgo : PreservesOrientation (differential (𝓡 2) (𝓡 2) (φ ∘ c.symm) 0).toLinearMap
      (euclideanOrientation 2) (N.middle.surface.orientation.orient ((φ ∘ c.symm) 0)) := by
    rw [differential, mfderiv_comp 0 (φ.mdifferentiable (by simp) _) hcs']
    rw [show (φ ∘ c.symm) (0 : EuclideanSpace ℝ (Fin 2)) = φ (c.symm 0) from rfl]
    exact (preservesOrientation_differential_symm hp hcp hcs hcs' hco).comp
      (hcp' ▸ hφ (c.symm 0))
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) (φ ∘ c.symm) 0 :=
    (φ.mdifferentiable (by simp) _).comp 0 hcs'
  have hgi : InjOn (φ ∘ c.symm) c.target :=
    φ.injective.comp_injOn c.symm.injOn
  have hgc : ContinuousOn (φ ∘ c.symm) c.target :=
    φ.continuous.comp_continuousOn c.continuousOn_symm
  have hK' := isTopologicallyOrientationPreservingAt_collarRead (g := φ ∘ c.symm)
    (fun q => N.middle.isLocalDiffeomorph.mdifferentiable (by simp) q) N.middle.injective
    c.open_target h0t hgc hgi hgd hgo (N.middle.preservesOrientation _)
  set K' := fun v => N.middle.collar ((φ ∘ c.symm) (planeLineSplit v).1, (planeLineSplit v).2)
  have hW : IsOpen ((fun v => (planeLineSplit v).1) ⁻¹' c.target) :=
    c.open_target.preimage (by fun_prop)
  refine (IsTopologicallyOrientationPreservingAt.of_sameSides (i := (2 : Fin 3)) hW
    (by simpa using h0t) ?_ ?_ h0 isOpen_univ (mem_univ _) Ψ.continuous.continuousOn
    Ψ.injective.injOn ?_ ?_ ?_ hK' hK).isTopologicallyOrientationPreserving Ψ.continuous
    Ψ.injective
  · exact N.middle.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
      ((hgc.comp (by fun_prop : Continuous fun v => (planeLineSplit v).1).continuousOn
        fun v hv => hv).prodMk (by fun_prop))
  · intro v hv w hw e
    have he := Prod.ext_iff.1 (N.middle.injective e)
    exact planeLineSplit.injective (Prod.ext (hgi hv hw he.1) he.2)
  · intro v hv hvK hv2
    show Ψ (N.middle.collar (φ (c.symm (planeLineSplit v).1), (planeLineSplit v).2)) = K v
    rw [planeLineSplit_snd, hv2, hι, hfix v hvK hv2]
  all_goals intro v hv hv2 w hw e
  all_goals
    have hz : w 2 ≠ 0 := by
      intro h
      rw [hfix w hw h, ← hι] at e
      have := congrArg Prod.snd (N.middle.injective (Ψ.injective e))
      simp only [planeLineSplit_snd] at this
      linarith
  · refine (hKU w hw (e.symm ▸ hU ▸ mem_image_of_mem Ψ ?_)).lt_of_ne hz
    exact subset_closure (Or.inr ⟨_, ⟨mem_univ _, by simpa using hv2⟩, rfl⟩)
  · refine (hKV w hw (e.symm ▸ hV ▸ mem_image_of_mem Ψ ?_)).lt_of_ne' hz
    rw [N.middle.compl_lowSide]
    exact Or.inr (Or.inr ⟨_, ⟨mem_univ _, by simpa using hv2⟩, rfl⟩)

end SplittingNode

end Canon

end
