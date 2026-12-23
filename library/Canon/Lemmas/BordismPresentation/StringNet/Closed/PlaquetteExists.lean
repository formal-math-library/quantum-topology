import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopFunction

/-!
# The operator of a puncture exists

A local function of graphs is a linear function of their classes, and the class of a graph with a
small loop round a puncture added is a local function of the graph.  The weighted sum of these
functions is the operator of the puncture.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_linearMap`: local functions on classes.
* `BordismPresentation.StringNets.exists_isPlaquette`: the operator `B_p` exists.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **A local function is a linear function of the classes.** -/
theorem IsLocalIn.exists_linearMap {U : Set S} {M : Type*} [AddCommGroup M] [Module k M]
    {f : ColouredGraph C σ U → M} (hf : IsLocalIn k U f) :
    ∃ φ : NetSpace k C σ U →ₗ[k] M, ∀ G, φ (netClass k σ (Finsupp.single G 1)) = f G := by
  refine ⟨(nullSubspace k C σ U).liftQ (Finsupp.linearCombination k f) (Submodule.span_le.2 ?_),
    fun G => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩
  rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, hs, rfl⟩
  simpa using hf.kills hd x G L y ha hy hs

/-- **The operator of a puncture exists.** -/
theorem exists_isPlaquette [T2Space S] [Finite (SimpleClass C)] (hC : IsUnitCentral C) {P : Set S}
    (hP : P.Finite) {p : S} (hp : p ∈ P) :
    ∃ B : Module.End k (NetSpace k C σ Pᶜ), IsPlaquette k P p B := by
  have := Fintype.ofFinite (SimpleClass C)
  have hU := hP.isClosed.isOpen_compl
  have hf : IsLocalIn k Pᶜ fun G : ColouredGraph C σ Pᶜ => netClass k σ (Finsupp.single G 1) :=
    isLocalIn_netClass
  choose B hB using fun i : SimpleClass C =>
    (isLocalIn_roundValue hf hC hU hP Subset.rfl hp i.out).exists_linearMap
  refine ⟨(∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ i, PivotalCategoryB.scalarDim k i.out • B i,
    fun G => ⟨fun i => exists_isLoopAround hP hp i.out G, fun G' hG' => ?_⟩⟩
  rw [finsum_eq_sum_of_fintype (fun i : SimpleClass C => PivotalCategoryB.scalarDim k i.out •
    netClass k σ (Finsupp.single (G' i) 1)), LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.smul_apply, hB, hf.eq_roundValue hC hP Subset.rfl (by simp) (hG' i)]

end BordismPresentation.StringNets
