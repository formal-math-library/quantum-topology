/-
Bordisms without middle classes relative to an end.
-/
import Canon.Lemmas.Bordism.NovikovAdditivity

/-!
# Bordisms without middle classes relative to an end

Let a four-dimensional bordism have no class of degree two relative to its incoming end.  Then a
class which vanishes on this end is zero, and the signature is zero.

## Main results

* `BordismB.eq_zero_of_map_inEnd_eq_zero`, `BordismB.isSignature_zero`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology
open BordismPresentation.SignatureLayer

noncomputable section

namespace AlgebraicTopology.relativeCohomology

/-- A class which vanishes on an embedded piece comes from a class relative to it. -/
theorem exists_map_id_eq_of_isEmbedding (R : Type) [CommRing R] {X U : Type}
    [TopologicalSpace X] [TopologicalSpace U] (n : ℕ) (f : C(U, X)) (hf : Topology.IsEmbedding f)
    (c : relativeCohomology R X R (∅ : Set X) n)
    (hc : map R R n f (mapsTo_empty (f : U → X) ∅) c = 0) :
    ∃ d : relativeCohomology R X R (range f) n,
      map R R n (ContinuousMap.id X) (mapsTo_empty _ _) d = c := by
  have hι : MapsTo ((ContinuousMap.id X).restrict (range f)) (Subtype.val ⁻¹' (∅ : Set X)) ∅ :=
    fun _ hy => hy
  let g : C(↥(range f), U) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have hg : (ContinuousMap.id X).restrict (range f) = f.comp g :=
    ContinuousMap.ext fun y => (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)).symm
  have hg' : MapsTo g (Subtype.val ⁻¹' (∅ : Set X)) ∅ := fun _ hy => hy
  refine exists_map_id_eq_of_map_restrict_eq_zero R R n (mapsTo_empty _ _) hι c ?_
  rw [map_congr R R n hι ((mapsTo_empty _ _).comp hg') hg,
    map_comp R R n f g (mapsTo_empty _ _) hg', LinearMap.comp_apply, hc, map_zero]

end AlgebraicTopology.relativeCohomology

namespace BordismB

variable {A C : ClosedOrientedManifold 3} (W : BordismB A C)

/-- A class which vanishes on the incoming end is zero if no class is relative to it. -/
theorem eq_zero_of_map_inEnd_eq_zero (R : Type) [CommRing R] {n : ℕ}
    [Subsingleton (relativeCohomology R W.carrier R (range W.inEnd) n)]
    {x : relativeCohomology R W.carrier R (∅ : Set W.carrier) n}
    (hx : relativeCohomology.map R R n W.inEnd (mapsTo_empty _ _) x =
      (0 : relativeCohomology R A.carrier R ∅ n)) : x = 0 := by
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_isEmbedding R n W.inEnd
    W.isClosedEmbedding_inCollar_zero.isEmbedding x hx
  rw [Subsingleton.elim d 0, map_zero]

/-- **The signature is zero** if there is no real class of degree two relative to the incoming
end. -/
theorem isSignature_zero [Subsingleton (relativeCohomology ℝ W.carrier ℝ (range W.inEnd) 2)] :
    Manifold.IsSignature 1 W.orientation 0 := by
  have := W.finiteDimensional_relativeCohomology_boundary 1
  obtain ⟨z, hz⟩ : ∃ z : singularChain W.carrier (1 + 1 + (1 + 1)),
      Manifold.IsFundamentalCycle W.orientation z := W.exists_isFundamentalCycle
  have h0 : (cupForm hz.2.1).toQuadraticMap = 0 := by
    refine QuadraticMap.ext fun x => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hin : range W.inEnd ⊆ (𝓡∂ 4).boundary W.carrier :=
      W.image_inCollar_zero.ge.trans (subset_union_left.trans W.boundary_eq.ge)
    obtain ⟨η, -, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_subsingleton (R := ℝ) (A := ℝ) (S := range W.inEnd) (n := 2)
        ⟨relativeCochains_le_of_subset hin 2 φ.2.1, φ.2.2⟩)
    have h := singularCoboundary_cochainCupAux (R := ℝ) (LinearMap.mul ℝ ℝ) 1 2 η φ.1
    rw [hηφ, mem_singularCocycles_iff.1 φ.2.2, map_zero, smul_zero, add_zero] at h
    refine (congrArg (fun θ => Finsupp.linearCombination ℤ θ z) h.symm).trans ?_
    rw [← Manifold.IntersectionForm.linearCombination_singularChainBoundary_real]
    have hφ : IsVanishingOn φ.1 ((𝓡∂ 4).boundary W.carrier) :=
      mem_relativeCochains_iff_forall.1 φ.2.1
    exact (hφ.cochainCupAux_right (LinearMap.mul ℝ ℝ) 1 _ η).linearCombination_eq_zero hz.2.1
  exact isSignature_of_cupForm (m := 1 + 1) rfl hz
    (by rw [h0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero, sub_self])

end BordismB
