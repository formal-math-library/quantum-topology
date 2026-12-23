/-
The covering of the kernel of a homomorphism from the fundamental group.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.InfiniteCyclic

/-!
# The covering of the kernel of a homomorphism

Over a path connected, locally path connected and semilocally simply connected space `X`, every
homomorphism `φ` from the fundamental group of `X` to a group is the holonomy of a covering map
`p : E → X` from a path connected space: the image of the fundamental group of `E` is the kernel
of `φ`, and the fibres are infinite when the image of `φ` is
(`exists_isCoveringMap_range_mapOfEq_eq_ker`).  For a non-trivial homomorphism to the integers
this is the infinite cyclic covering of the class.
-/

universe u

/-- **The covering of the kernel of a homomorphism.**  Over a path connected, locally path
connected and semilocally simply connected space `X`, every homomorphism `φ` from the
fundamental group of `X` to a group is the holonomy of a covering map `p : E → X` from a path
connected space: the image of the fundamental group of `E` is the kernel of `φ`.  The fibres of
`p` are in bijection with the image of `φ`; in particular they are infinite when the image
is. -/
theorem exists_isCoveringMap_range_mapOfEq_eq_ker {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x₀ : X} {M : Type u} [Group M] (φ : FundamentalGroup X x₀ →* M) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (hp : IsCoveringMap p) (y : E)
      (hy : p y = x₀), PathConnectedSpace E ∧
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hy).range = φ.ker ∧
        (Infinite φ.range → (p ⁻¹' {x₀}).Infinite) := by
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := φ.range)
      ((MulEquiv.inv' φ.range).toMonoidHom.comp φ.rangeRestrict) hX
  refine ⟨E, inferInstance, p, hp.isCoveringMap, e.1, e.2, ?_, ?_, ?_⟩
  · refine hp.pathConnectedSpace_of_surjective e ?_
    rw [he]
    exact (MulEquiv.inv' φ.range).surjective.comp φ.rangeRestrict_surjective
  · rw [← hp.ker_monodromyPerm e, ← hp.ker_fundamentalGroupToMulOpposite e, he]
    ext γ
    simp [MonoidHom.mem_ker]
  · intro hinf
    refine Set.infinite_of_injective_forall_mem (f := fun g : φ.range => g • e.1) ?_ ?_
    · intro g g' h
      exact hp.isCancelSMul.right_cancel _ _ _ h
    · intro g
      exact (hp.map_smul g).trans e.2
