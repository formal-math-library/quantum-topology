import Canon.Lemmas.BordismPresentation.StringNet.Closed.Absorb
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Onto
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local

/-!
# Local functions extend over punctures

A local function of the graphs off some punctures that takes one value on replacements at the
punctures is the restriction of one local function of all graphs, which is local at the punctures
as well: every graph is, up to null combinations, one off the punctures, and the null combinations
off the punctures die.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_extension`: the extension.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {P Q : Set S} {M : Type w} [AddCommGroup M] [Module k M] {f : ColouredGraph C σ Pᶜ → M}

/-- **A local function extends over punctures** at which it takes one value on replacements. -/
theorem IsLocalIn.exists_extension (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hQ : Q.Finite)
    (hPQ : P ⊆ Q) (habs : ∀ p ∈ P, IsOneValuedAt Q p f) :
    ∃ f' : ColouredGraph C σ univ → M, IsLocalIn k (Q \ P)ᶜ f' ∧
      ∀ G : ColouredGraph C σ Pᶜ, f' (G.ofSubset (subset_univ _)) = f G := by
  have := σ.t2Space
  set N := discNull k (C := C) σ (Q \ P)ᶜ univ with hN
  -- the universal local function
  have hu : IsLocalIn k (Q \ P)ᶜ fun G : ColouredGraph C σ univ => N.mkQ (Finsupp.single G 1) := by
    refine isLocalIn_of_killsNullGraphs hQ.sdiff fun h hd n x G L y ha hy h0 => ?_
    have key : N.mkQ (∑ i, Finsupp.single (G i) (x i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩)
    rw [← key, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, Finsupp.smul_single_one]
  let ι := Finsupp.lmapDomain k k (ColouredGraph.ofSubset (C := C) (σ := σ) (subset_univ Pᶜ))
  have hsurj : Function.Surjective (N.mkQ ∘ₗ ι) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro x -
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single G a =>
      obtain ⟨G', hG', he, -⟩ := hu.exists_eq_of_finite hQ hPQ G
      obtain ⟨H, hH⟩ := exists_graph_compl G' (hQ.subset hPQ) hG'
      have e : H.ofSubset (subset_univ Pᶜ) = G' := colouredGraph_ext hH
      rw [← Finsupp.smul_single_one, map_smul, he]
      refine Submodule.smul_mem _ _ ⟨Finsupp.single H 1, ?_⟩
      rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, e]
  have hker : LinearMap.ker (N.mkQ ∘ₗ ι) ≤ LinearMap.ker (Finsupp.linearCombination k f) :=
    fun c hc => hf.linearCombination_eq_zero hC hQ hPQ habs
      ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hc))
  refine ⟨_, hu.comp ((LinearMap.ker (N.mkQ ∘ₗ ι)).liftQ _ hker ∘ₗ
    ((N.mkQ ∘ₗ ι).quotKerEquivOfSurjective hsurj).symm.toLinearMap), fun G => ?_⟩
  have e : (N.mkQ ∘ₗ ι) (Finsupp.single G 1) =
      N.mkQ (Finsupp.single (G.ofSubset (subset_univ _)) 1) := by
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have e' : ((N.mkQ ∘ₗ ι).quotKerEquivOfSurjective hsurj).symm
      (N.mkQ (Finsupp.single (G.ofSubset (subset_univ _)) 1)) =
        Submodule.Quotient.mk (Finsupp.single G 1) := by
    rw [LinearEquiv.symm_apply_eq, ← e]
    rfl
  rw [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e', Submodule.liftQ_apply,
    Finsupp.linearCombination_single, one_smul]

end BordismPresentation.StringNets
