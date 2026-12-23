import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopValue
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# A loop alone in a disc of the closed surface

On the surface with the puncture filled in, a small loop round it may be removed at the price of
the dimension of its colour, so the operator of the puncture dies.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.roundValue_eq_smul`: a small loop is its dimension.
* `BordismPresentation.StringNets.netClass_loop_univ`: so it is in the string nets.
* `BordismPresentation.StringNets.inclusion_comp_plaquette`: the inclusion kills the operator.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Filter Topology
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [IsSpherical C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {p : S}

/-- **A small loop is its dimension** for a function that is local at its centre. -/
theorem IsLocalIn.roundValue_eq_smul {U Q : Set S} {M : Type*} [AddCommGroup M] [Module k M]
    {f : ColouredGraph C σ U → M} (hf : IsLocalIn k (Q \ {p})ᶜ f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hQ : Q.Finite) (hQU : Qᶜ ⊆ U) (hp : p ∈ Q) (X : C) {G : ColouredGraph C σ U}
    (hG : p ∉ G.support) :
    roundValue f Q p X G = PivotalCategoryB.scalarDim k X • f G := by
  obtain ⟨g, hg, hgc, hgQ, hgO⟩ := exists_puncture_disc (σ := σ) hQ hp
    ((isClosed_support G).isOpen_compl.mem_nhds hG)
  have hdis : Disjoint G.support (g '' unitSquare) :=
    disjoint_right.2 fun x ⟨z, hz, e⟩ => e ▸ hgO hz
  have hsub : (g ∘ diamond) '' unitSquare ⊆ g '' unitSquare := by
    rw [image_comp]
    exact image_mono mapsTo_diamond.image_subset
  have hc : (g ∘ diamond) squareCentre = p := (congrArg g diamond_squareCentre).trans hgc
  have hdisc : IsPunctureDisc σ Q p G.toGraphData (g ∘ diamond) :=
    ⟨isEmbeddedDisc_comp_affine hg diamond det_diamond_pos mapsTo_diamond, hc,
      subset_antisymm (fun x hx => (hgQ.subset ⟨hsub hx.1, hx.2⟩).trans hgc) (singleton_subset_iff.2
        ⟨⟨_, interior_subset squareCentre_mem_interior, hc⟩, hp⟩), hdis.mono_right hsub⟩
  obtain ⟨L, hL⟩ := exists_loopGraph hU G (hdisc.isFreeLoop_rim.mono hQU) X
  rw [(hf.mono (compl_subset_compl.2 sdiff_subset)).roundValue_eq hC hU hQ hQU hp X hdisc,
    ← eq_loopValue f hL]
  obtain ⟨hag, -, hv, -⟩ := hasValue_loop (k := k) ‹IsFusion k C› hg X hdis hL
  have hg' : IsEmbeddedDisc σ (Q \ {p})ᶜ g := ⟨hg.isPLMap, hg.injOn, fun z hz hzQ =>
    hzQ.2 ((hgQ.subset ⟨mem_image_of_mem g hz, hzQ.1⟩).trans hgc), hg.positive⟩
  have key := hf.sum_smul_eq_zero hg' (L := []) ![1, -PivotalCategoryB.scalarDim k X] ![L, G]
    ![PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C), 𝟙 (𝟙_ C)]
    (fun i => by fin_cases i; exacts [hv, .empty hdis])
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self _ _, ⟨hag.2, hag.1⟩, hag, agreeOutside_self _ _])
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using key

/-- **On the surface a loop round a puncture is its dimension.** -/
theorem netClass_loop_univ (hC : IsUnitCentral C) (hP : P.Finite) (hp : p ∈ P) {X : C}
    {G G' : ColouredGraph C σ Pᶜ} (hG' : IsLoopAround p X G G') :
    netClass k σ (Finsupp.single (G'.ofSubset (subset_univ _)) 1) =
      PivotalCategoryB.scalarDim k X • netClass k σ
          (Finsupp.single (G.ofSubset (subset_univ _)) 1) := by
  have hf : IsLocalIn k (P \ {p})ᶜ fun H : ColouredGraph C σ Pᶜ =>
      netClass k σ (Finsupp.single (H.ofSubset (subset_univ _)) 1) :=
    (isLocalIn_netClass.comp_ofSubset (subset_univ _)).mono (subset_univ _)
  refine ((hf.mono (compl_subset_compl.2 sdiff_subset)).eq_roundValue hC hP Subset.rfl (by simp)
    hG').trans (hf.roundValue_eq_smul hC hP.isClosed.isOpen_compl hP Subset.rfl hp X ?_)
  exact notMem_support (U := Pᶜ) (not_not.2 hp) G

/-- **On the surface the operator of a puncture is the identity.** -/
theorem inclusion_comp_plaquette [IsAlgClosed k] [CharZero k] (hC : IsUnitCentral C)
    (hP : P.Finite) (hp : p ∈ P) {B : Module.End k (NetSpace k C σ Pᶜ)}
    (hB : IsPlaquette k P p B) :
    inclusion k σ (subset_univ Pᶜ) ∘ₗ B = inclusion k σ (subset_univ Pᶜ) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  refine congrArg (a • ·) ?_
  show inclusion k σ _ (B (netClass k σ (Finsupp.single G 1))) = inclusion k σ _
      (netClass k σ (Finsupp.single G 1))
  obtain ⟨hex, hval⟩ := hB G
  choose G' hG' using hex
  rw [hval G' hG', finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_smul, map_sum]
  simp only [map_smul, inclusion_netClass, netClass_loop_univ hC hP hp (hG' _), smul_smul, ← sq]
  rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]

end BordismPresentation.StringNets
