/-
The skein algebra of a surface surjects onto the endomorphisms of its state space: proof.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.Export.TQFT.SplittingOperators
import Canon.Export.TQFT.SkeinAlgebraSurjective.Statements
import Canon.Lemmas.WRT.SkeinOperatorFamily

/-!
# The skein algebra surjects onto the endomorphisms of the state space: proof

* `Export.exists_surjective_algHom_isTQFTOperator_proved`: the theorem.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Export

open WRT

-- The further imports offer second instances for the smooth line; keep those of the statement.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- The skein algebra of a closed oriented surface surjects onto the endomorphisms of its state
space, over any field with a primitive `2p`-th root of unity, `p ≥ 3`.

Route: Blanchet, Habegger, Masbaum and Vogel's argument.  On the standard handlebody the empty
link is cyclic, a polynomial in the meridians of the holes projects onto its line and the
longitudes separate vectors, so the maps of rank one, and with them all endomorphisms, are
operators (`Export.exists_surjective_algHom_collar`); the criterion is proved over any field, as
a departure from the older algebraically closed route (`Export.surjective_of_cyclic_rankOne`).
By Waldhausen's theorem the space of every Heegaard splitting is an image of that of the standard
handlebody compatibly with the operators (`Export.exists_stateSpace_surjection`,
`Export.exists_stateSpace_intertwiner`, `Export.surjective_skeinOperator`).  With several
components the tensor products of operators of links of one component span all endomorphisms
(`WRT.HeegaardSplitting.exists_algHom_skeinOperator_family`,
`WRT.HeegaardSplitting.surjective_of_surjective_parts`); splittings along the components exist
(`WRT.HeegaardSplitting.exists_components_nonempty`). -/
theorem exists_surjective_algHom_isTQFTOperator_proved
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) {k : Type*} [Field k] (p : ℕ) (hp : 3 ≤ p) (A : kˣ)
    (hA : IsPrimitiveRoot (A : k) (2 * p)) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      Module.Finite k (surfaceStateSpace s k A) ∧
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) k A →ₐ[k]
          Module.End k (surfaceStateSpace s k A),
        (∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          IsCylinderOperator oF s L
            (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) k A L))) ∧
        Function.Surjective ρ := by
  refine ⟨HeegaardSplitting.exists_components_nonempty oF, fun {m} U oU g hU hoU s => ?_⟩
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : ∀ i, CompactSpace (U i) := fun i => isCompact_iff_compactSpace.1
    (Skein.isClopen_of_partition hU i).isClosed.isCompact
  have : ∀ i, Module.Finite k (BHMVSpace (s i) k A) := fun i => finite_bhmvSpace (s i)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega))
  obtain ⟨ρ, hρ⟩ := HeegaardSplitting.exists_algHom_skeinOperator_family hU hoU s k A
  exact ⟨inferInstance, ρ, fun L => ⟨hU, hoU, fun i => L.clopenPart hU i, fun _ => rfl, hρ L⟩,
    HeegaardSplitting.surjective_of_surjective_parts hU hoU s hρ
      fun i => surjective_skeinOperator (s i) hp hA⟩

end Export

end
