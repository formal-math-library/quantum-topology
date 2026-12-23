import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Slide
import Canon.Lemmas.FurtherNotions.StringNets.FilledPuncture
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The weighted loop absorbs what is in a small disc

With a weighted small loop round a puncture added, a local function does not see on which side of
the puncture a strand passes, so it takes one value on graphs that agree outside a disc round the
puncture and have one value in it.  This holds for the operator of the puncture, and for every
local function for which a small loop counts as its dimension.

## Main results

* `BordismPresentation.StringNets.plaquette_netClass_eq_of_hasValue`: the operator of a puncture.
* `BordismPresentation.StringNets.IsLocalIn.isOneValuedAt`: functions that absorb small loops.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S}
  {P Q : Set S} {p : S}

/-- **The weighted loop absorbs what is in a small disc**: two graphs that agree outside a disc
round the puncture, are in general position with its two halves and have one value in it have one
class under the plaquette operator. -/
theorem plaquette_netClass_eq_of_hasValue (hC : IsUnitCentral C) (hP : P.Finite)
    {B : Module.End k (NetSpace k C σ Pᶜ)} (hB : IsPlaquette k P p B) {g : ℂ → S}
    (hd : IsEmbeddedDisc σ univ g) (hc : g squareCentre = p) (hgP : g '' unitSquare ∩ P = {p})
    {G G' : ColouredGraph C σ Pᶜ} (hag : G.AgreeOutside G'.toGraphData (g '' unitSquare))
    (hgen : ∀ H ∈ ({G, G'} : Set (ColouredGraph C σ Pᶜ)),
      IsTransverse H.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
      IsTransverse H.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
      g ⟨0, 1 / 2⟩ ∉ H.support ∧ g ⟨1, 1 / 2⟩ ∉ H.support)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData g unitSquare L c)
    (hv' : HasValue G'.toGraphData g unitSquare L c) :
    B (netClass k σ (Finsupp.single G 1)) = B (netClass k σ (Finsupp.single G' 1)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hf := isLocalIn_netClass (k := k) (C := C) (σ := σ) (U := Pᶜ)
  have hU := hP.isClosed.isOpen_compl
  refine FurtherNotions.FilledPuncture.eq_of_hasValue hC (hf.comp B) hP Subset.rfl
    (hgP.symm.subset rfl).2 (fun H H' h => ?_) hd hc hgP hag hgen hv hv'
  obtain ⟨g, a, hg, hgc, hgP, hag, hs, hs'⟩ := h
  choose K hK using (hB H).1
  choose K' hK' using (hB H').1
  refine ((hB H).2 K hK).trans (Eq.trans (congrArg _ ?_) ((hB H').2 K' hK').symm)
  simp only [finsum_eq_sum_of_fintype, hf.eq_roundValue hC hP Subset.rfl (by simp) (hK _),
    hf.eq_roundValue hC hP Subset.rfl (by simp) (hK' _)]
  exact hf.sum_roundValue_eq_of_slide hC hU hP Subset.rfl hg hgc hgP hag hs hs'

/-- **A local function for which small loops round a puncture are their dimensions** takes one
value on replacements at the puncture. -/
theorem IsLocalIn.isOneValuedAt [CharZero k] {M : Type z} [AddCommGroup M] [Module k M]
    {f : ColouredGraph C σ Pᶜ → M} (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hQ : Q.Finite)
    (hPQ : P ⊆ Q) (hp : p ∈ P) (hloop : ∀ (i : SimpleClass C) G,
      roundValue f Q p i.out G = PivotalCategoryB.scalarDim k i.out • f G) :
    IsOneValuedAt Q p f := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  refine fun g hg hgc hgQ G G' hag hgen L c hv hv' =>
    FurtherNotions.FilledPuncture.eq_of_hasValue hC hf hQ hPQ hp (fun H H' h => ?_) hg hgc hgQ hag hgen
      hv hv'
  obtain ⟨g, a, hg, hgc, hgQ, hag, hs, hs'⟩ := h
  have key := hf.sum_roundValue_eq_of_slide hC (hQ.subset hPQ).isClosed.isOpen_compl hQ
    (compl_subset_compl.2 hPQ) hg hgc hgQ hag hs hs'
  simp only [hloop, smul_smul, ← sq, ← Finset.sum_smul] at key
  refine smul_right_injective M ?_ key
  have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this

end BordismPresentation.StringNets
