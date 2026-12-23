/-
The vacuum generates the space of the torus: proof.
-/
import Canon.Export.TQFT.EqTopOfInvariant.Statements
import Canon.Lemmas.Export.TQFT.CliffordTorus

/-!
# The vacuum is cyclic in the space of the torus: proof
-/

noncomputable section

namespace Export

open WRT

-- Keep the instance path of the statement.
attribute [local instance 0] Module.Finite.prod
attribute [local instance 10000] IsSimpleModule.instIsNoetherian instIsSimpleModule

/-- **The vacuum generates the space of the torus.**

Route: the splitting along the Clifford torus has the solid tori and collar of
`WRT.Clifford`; every skein of the first solid torus comes from the collar
(`WRT.Clifford.exists_collarAction_empty_eq`), and for `A⁴ ≠ 1` the meridian and the longitude
generate the skein algebra of the torus by the product-to-sum formula
(`Export.CliffordTorus.adjoin_meridian_longitude_eq_top`).  The second form is the first for the
image of the generated algebra at the vacuum. -/
theorem eq_top_of_invariant_proved {K : Type*} [Field K] (A : Kˣ)
    (hA : (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0)
    (s : HeegaardSplitting Surface.torusOrientation 1) (hs : IsCliffordSplitting s) :
    (∀ W : Submodule K (BHMVSpace s K A), BHMVSpace.ofLink s K A ∅ ∈ W →
      (∀ w ∈ W, skeinOperator s K A (Skein.torusY K A) w ∈ W) →
      (∀ w ∈ W, skeinOperator s K A (Skein.torusX K A) w ∈ W) → W = ⊤) ∧
    ∀ v : BHMVSpace s K A, ∃ T ∈ Algebra.adjoin K
        ({skeinOperator s K A (Skein.torusY K A), skeinOperator s K A (Skein.torusX K A)} :
          Set (Module.End K (BHMVSpace s K A))),
      T (BHMVSpace.ofLink s K A ∅) = v := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  have hA4 : (A : K) ^ 4 ≠ 1 := fun h => hA <| by
    have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
    linear_combination (((A⁻¹ : Kˣ) : K) ^ 2) * h -
      ((A : K) ^ 2 * ((A : K) * ((A⁻¹ : Kˣ) : K) + 1)) * hab
  have key : ∀ W : Submodule K (BHMVSpace s K A), BHMVSpace.ofLink s K A ∅ ∈ W →
      (∀ w ∈ W, skeinOperator s K A (Skein.torusY K A) w ∈ W) →
      (∀ w ∈ W, skeinOperator s K A (Skein.torusX K A) w ∈ W) → W = ⊤ :=
    fun W hv hY hX => CliffordTorus.eq_top_of_invariant s hl hb hA4 hv hX hY
  refine ⟨key, fun v => ?_⟩
  set S := Algebra.adjoin K
    ({skeinOperator s K A (Skein.torusY K A), skeinOperator s K A (Skein.torusX K A)} :
      Set (Module.End K (BHMVSpace s K A)))
  have hmem : ∀ U ∈ S, ∀ w ∈ (Subalgebra.toSubmodule S).map
      (LinearMap.applyₗ (BHMVSpace.ofLink s K A ∅)),
      U w ∈ (Subalgebra.toSubmodule S).map (LinearMap.applyₗ (BHMVSpace.ofLink s K A ∅)) := by
    rintro U hU _ ⟨T, hT, rfl⟩
    exact ⟨U * T, S.mul_mem hU hT, rfl⟩
  have h : (Subalgebra.toSubmodule S).map (LinearMap.applyₗ (BHMVSpace.ofLink s K A ∅)) = ⊤ :=
    key _ ⟨1, S.one_mem, rfl⟩ (hmem _ (Algebra.subset_adjoin (Set.mem_insert _ _)))
      (hmem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨T, hT, hTv⟩ := h.ge (Submodule.mem_top (x := v))
  exact ⟨T, hT, hTv⟩

end Export

end
