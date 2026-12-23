/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageImmersion
import Canon.Lemmas.ClassicalLanglands.DModule.TransferImmersion
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftLocalizing

/-!
# Charts for the transfer bimodule of an immersion

For an immersion `j : Z → X` of smooth schemes and an affine open `U` of `X` off the boundary with
coordinates adapted to `Z`, `D_{X←Z}` is over the preimage of `U` free from the right on the normal
monomials of its generator and localizing for the left action of functions. So the direct image of
a quasi-coherent D-module along `j` is generated on `U` by a copy of the module.

## Main results

* `ClassicalLanglands.exists_isFreeBelow_transferBimoduleLeft`
* `ClassicalLanglands.isGeneratedAlong_pushforwardModules`
* `ClassicalLanglands.hasTransferCharts`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] (j : Z ⟶ X) [IsImmersion j.left] {U : X.left.Opens}
  (hU : IsAffineOpen U) (hb : U ≤ j.left.coborderRange) {r d : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
  (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal)

include hU hb c hker in
/-- **The transfer bimodule in adapted coordinates.** It is free from the right on the operators
of `U` applied to one section, on which functions and tangent coordinate fields move to the right,
and localizing for the left action of functions. -/
theorem exists_isFreeBelow_transferBimoduleLeft :
    (transferBimoduleLeft j).IsLeftLocalizingOn j.left (immersionScalars j) U ∧
      ∃ (ι : Type u) (e : ι → (transferBimoduleLeft j).carrier.obj (op (j.left ⁻¹ᵁ U))) (a₀ : ι),
        (transferBimoduleLeft j).IsFreeBelow e ∧
        (∀ a, ∃ P : differentialOperatorsOn X U,
          e a = operatorScalar j (operatorsToPushforward j) P • e a₀) ∧
        (∀ b : Γ(X.left, U), operatorScalar j (operatorsToPushforward j) (mulOn X U b) • e a₀ =
          rightAction j (transferBimoduleLeft j)
            (mulOn Z (j.left ⁻¹ᵁ U) (preimageSections j U b)) (e a₀)) ∧
        ∀ (i : Fin r) (Q : differentialOperatorsOn Z (j.left ⁻¹ᵁ U)),
          (∀ b, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange j hU hb).isCompact
              Q).1 (preimageSections j U b) = preimageSections j U (c.deriv (.inl i) b)) →
          operatorScalar j (operatorsToPushforward j)
              ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op (Fin.castAdd d i)) •
              e a₀ =
            rightAction j (transferBimoduleLeft j) Q (e a₀) := by
  have hV := isAffineOpen_preimage_of_le_coborderRange j hU hb
  have hπ := surjective_preimageSections j hU hb
  obtain ⟨c', hc'⟩ := exists_coordinateSystem_deriv j c hπ hker
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := Z) hV
  have hnX := le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv)
  have hnZ := le_dimensionLocus_of_coordinateSystem hV c'
  have hloc := isLeftLocalizingOn_transferBimoduleLeft j hU (c.reindex finSumFinEquiv) hnX hV c'
    hnZ
  let e₀ := transferImmersionGenerator j c hU hV c' hnZ hnX
  have hfun := smul_transferImmersionGenerator j c hU hV c' hnZ hnX
  have hfield := op_smul_transferImmersionGenerator j c hπ hU hV c' hnZ hnX hc'
  have he := isFreeBelow_normalMonomial j (operatorsToPushforward j) (transferBimoduleLeft j)
    hU hb c hker e₀ hfun hfield
    (exists_smul_transferImmersionGenerator_eq j c hπ hU hV c' hnZ hnX)
    (eq_zero_of_rightAction_transferImmersionGenerator j c hπ hU hV c' hnZ hnX)
    (formRelativeAction j).isSheaf (fun g t => ?_) fun g t ht => ?_
  · have h₀ : operatorScalar j (operatorsToPushforward j) (normalMonomial hU c 0) • e₀ = e₀ := by
      rw [show normalMonomial hU c 0 = 1 by
        rw [normalMonomial, Finsupp.mapDomain_zero]
        exact DifferentialFrame.opMonomial_zero _]
      exact operatorScalar_one_smul j (operatorsToPushforward j) (transferBimoduleLeft j) e₀
    refine ⟨hloc, _, _, ULift.up 0, he, fun a => ⟨normalMonomial hU c a.down, ?_⟩, ?_, ?_⟩
    all_goals dsimp only; rw [h₀]
    · exact hfun
    · exact hfield
  · obtain ⟨n, t', ht'⟩ := hloc.exists_lift g t
    refine ⟨n, t', ht'.trans (congrArg (· • t) ?_)⟩
    exact (map_pow (leftScalar j.left (immersionScalars j)) _ n).symm
  · obtain ⟨n, hn⟩ := hloc.exists_torsion g t ht
    refine ⟨n, (congrArg (· • t) ?_).trans hn⟩
    exact map_pow (leftScalar j.left (immersionScalars j)) g n

/-- **The direct image is generated along the subscheme by a copy of the module.** -/
theorem isGeneratedAlong_pushforwardModules (L : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hU : IsAffineOpen U) (hV : IsAffineOpen (j.left ⁻¹ᵁ U)) (hb : U ≤ j.left.coborderRange)
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal) :
    IsGeneratedAlong j
      ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)) L
      hU hV c := by
  obtain ⟨-, ι, e, a₀, he, hcyc, hfun, hfield⟩ :=
    exists_isFreeBelow_transferBimoduleLeft j hU hb c hker
  exact isGeneratedAlong_pushforward_sheafTensor j (operatorsToPushforward j)
    (transferBimoduleLeft j) L hU hV c he a₀ hcyc hfun hfield

/-- **An immersion of smooth schemes has transfer charts.** -/
theorem hasTransferCharts : HasTransferCharts j := by
  intro z
  have hz : j.left z ∈ j.left.coborderRange := subset_coborder ⟨z, rfl⟩
  obtain ⟨U, hU, hxU, hle, h⟩ := exists_adapted_affineOpen j le_rfl hz
  rcases h with hbot | ⟨-, -, r, d, c, hker⟩
  · have hz' : z ∈ j.left ⁻¹ᵁ U := hxU
    rw [hbot] at hz'
    exact hz'.elim
  · obtain ⟨hloc, ι, e, -, he, -⟩ := exists_isFreeBelow_transferBimoduleLeft j hU hle c hker
    exact ⟨U, hU, hle, hxU, ι, e, he, hloc⟩

end ClassicalLanglands
