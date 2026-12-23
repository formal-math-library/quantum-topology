/-
The SO(3) invariant of manifolds with several components in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.ClopenParts
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.WRT.SO3Value
import Canon.WRT.SO3Components
import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents
import Canon.Other.Proofs.QuantumInvariant.WRT.DisjointUnion

/-!
# The SO(3) invariant of manifolds with several components

A product of values `WRT.IsSO3Value` over the connected components of a closed oriented manifold
is a multiplicative value `⟨·⟩'_r` of the other part of the library at `exp(π i / r)`.

## Main results

* `WRT.IsSO3ValueOfComponents.isMultiplicativeSO3RTInvariant`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

open Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A value over the components is a multiplicative value `⟨·⟩'_r` of the other part of the library of every
orientation-preservingly homeomorphic manifold there. -/
theorem IsSO3ValueOfComponents.isMultiplicativeSO3RTInvariant {r : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (h : IsSO3ValueOfComponents r M o z)
    {X : Canon.ClosedOrientedManifold 3}
    (hX : AreOrientedHomeomorphic o.toOther X.orientation) :
    X.IsMultiplicativeSO3RTInvariant r (IsSO3Value.root r) z := by
  obtain ⟨hodd, hr, k, U, w, -, hcover, hval, rfl⟩ := h
  obtain ⟨g, hg⟩ := hX
  let V : Fin k → TopologicalSpace.Opens X.carrier := fun i =>
    ⟨g.symm ⁻¹' (U i : Set M), (U i).isOpen.preimage g.symm.continuous⟩
  have hdisj : Pairwise fun i j => Disjoint (V i : Set X.carrier) (V j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => hij ((hcover (g.symm x)).unique hi hj)
  have hclosed : ∀ i, IsClosed (V i : Set X.carrier) := fun i => by
    refine isOpen_compl_iff.1 ?_
    have : (V i : Set X.carrier)ᶜ = ⋃ j ∈ {j | j ≠ i}, (V j : Set X.carrier) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hx
        obtain ⟨j, hj, -⟩ := hcover (g.symm x)
        exact ⟨j, fun e => hx (e ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact hji ((hcover (g.symm x)).unique hj hi)
    rw [this]
    exact isOpen_biUnion fun j _ => (V j).isOpen
  refine ⟨⟨hr, hodd, IsSO3Value.isPrimitiveRoot_root hr⟩, k, fun i => X.part (V i) (hclosed i), w,
    X.areOrientedHomeomorphic_foldr_part V hclosed hdisj
      (fun x => (hcover (g.symm x)).exists), fun i => ?_, rfl⟩
  refine (hval i).isSO3RTInvariant ?_
  rw [Manifold.Orientation.toOther_restrictOpens]
  have hmem : ∀ x : U i, g x ∈ V i := fun x => by
    show g.symm (g x) ∈ U i
    rw [g.symm_apply_apply]
    exact x.2
  let gi : U i ≃ₜ V i :=
    { toFun := fun x => ⟨g x, hmem x⟩
      invFun := fun y => ⟨g.symm y, y.2⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2 }
  exact ⟨gi, hg.restrict (U i) (V i) gi fun _ => rfl⟩

end WRT

end
