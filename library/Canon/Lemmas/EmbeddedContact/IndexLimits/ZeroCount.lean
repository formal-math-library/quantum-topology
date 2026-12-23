/-
The relative Chern number of a surface as a sum over parts of it.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic

/-!
# The relative Chern number as a sum

If the zeros of a section of the contact planes along a surface lie in disjoint open parts of it,
then the relative Chern number is the sum of the numbers of zeros in these parts.

## Main results

* `EmbeddedContact.HasRelativeChernNumber.eq_sum_of_hasZeroCount`
-/

open Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The sign of a zero depends on the section near it only. -/
theorem zeroSign_congr {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f : D → M}
    {s s' : D → EuclideanSpace ℝ (Fin 3)} {z : D} (h : s =ᶠ[𝓝 z] s') :
    zeroSign α f s z = zeroSign α f s' z := by
  have h1 : sectionDeriv f s z = sectionDeriv f s' z :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun z' hz' =>
      congrArg (tangentCoordChange (𝓡 3) (f z') (f z) (f z')) hz')
  rw [zeroSign, h1]
  rfl

/-- **The relative Chern number is a sum over parts** of the surface. -/
theorem HasRelativeChernNumber.eq_sum_of_hasZeroCount (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {u : Parametrisation M} {c : ℤ}
    (hc : HasRelativeChernNumber α ψ u c) {ι : Type*} [Fintype ι] {O : ι → Set u.Domain}
    (hO : ∀ i, IsOpen (O i) ∧ O i ⊆ u.interior) (hd : Pairwise (Function.onFun Disjoint O))
    (h : ∀ z ∈ u.interior, ψ (u.map z).2 = 0 → ∃ i, z ∈ O i) {n : ι → ℤ}
    (hn : ∀ i, HasZeroCount α ψ u (O i) (n i)) : c = ∑ i, n i := by
  classical
  obtain ⟨⟨hm, hC, hT, hsm, hends⟩, -⟩ := id hc
  choose s K hK hKO hs hker hsψ Z hZ hsign hsum using hn
  let f (z : u.Domain) : M := (u.map z).2
  let S (z : u.Domain) : EuclideanSpace ℝ (Fin 3) :=
    if h : ∃ i, z ∈ O i then s h.choose z else ψ (f z)
  have hI : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have hSO {i} {z} (hz : z ∈ O i) : S z = s i z := by
    have h1 : ∃ i, z ∈ O i := ⟨i, hz⟩
    have h2 : h1.choose = i := by_contra fun h3 =>
      disjoint_left.1 (hd h3) h1.choose_spec hz
    rw [show S z = s h1.choose z from dif_pos h1, h2]
  have hKc : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite fun i => (hK i).isClosed
  have hSK {z} (hz : z ∈ u.interior) (hzK : z ∉ ⋃ i, K i) : S z = ψ (f z) := by
    by_cases h1 : ∃ i, z ∈ O i
    · obtain ⟨i, hi⟩ := h1
      rw [hSO hi]
      exact hsψ i z ⟨hz, fun h2 => hzK (mem_iUnion.2 ⟨i, h2⟩)⟩
    · exact dif_neg h1
  have hSs {i} {z} (hz : z ∈ O i) : S =ᶠ[𝓝 z] s i :=
    ((hO i).1.eventually_mem hz).mono fun _ => hSO
  have hSc (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, S z⟩ : TangentBundle (𝓡 3) M)) z := by
    by_cases h1 : z ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      refine ((hs i).contMDiffAt (hI.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [hSs (hKO i hi)] with z' hz'
      rw [hz']
    · refine ((hψ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hsm)).contMDiffAt
        (hI.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [hI.mem_nhds hz, hKc.isOpen_compl.mem_nhds h1] with z' hz' hz''
      exact congrArg (fun v => (⟨f z', v⟩ : TangentBundle (𝓡 3) M)) (hSK hz' hz'')
  have hSker (z) (hz : z ∈ u.interior) : α (f z) (fun _ => S z) = 0 := by
    by_cases h1 : ∃ i, z ∈ O i
    · obtain ⟨i, hi⟩ := h1
      rw [hSO hi]
      exact hker i z hz
    · rw [show S z = ψ (f z) from dif_neg h1]
      exact hψα _
  have hS0 (z) (hz : z ∈ u.interior) (h0 : S z = 0) : ∃ i, z ∈ Z i := by
    obtain ⟨i, hi⟩ : ∃ i, z ∈ O i := by
      by_contra h1
      exact h1 (h z hz ((dif_neg h1).symm.trans h0))
    refine ⟨i, ?_⟩
    rw [← Finset.mem_coe, hZ i]
    exact ⟨hi, (hSO hi).symm.trans h0⟩
  have hZO {i} {z} (hz : z ∈ Z i) : z ∈ O i ∧ s i z = 0 := by
    rwa [← Finset.mem_coe, hZ i] at hz
  have hZi {z} (hz : z ∈ Finset.univ.biUnion Z) : z ∈ u.interior ∧ S z = 0 := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact ⟨(hO i).2 (hZO hi).1, (hSO (hZO hi).1).trans (hZO hi).2⟩
  have hne (z) (hz : z ∈ u.interior) (hzZ : z ∉ Finset.univ.biUnion Z) : S z ≠ 0 := fun h0 =>
    hzZ (Finset.mem_biUnion.2 ((hS0 z hz h0).imp fun i hi => ⟨Finset.mem_univ i, hi⟩))
  have hsign' {i} {z} (hz : z ∈ Z i) : zeroSign α f S z = zeroSign α f (s i) z :=
    zeroSign_congr (hSs (hZO hz).1)
  have hp (p) (hp : p ∈ u.punctures) : HasOrder (fun ζ => frameCoord α J ψ
      (f ((chartAt ℂ p).symm ζ)) (S ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p) 0 := by
    refine (hasOrder_const one_ne_zero _).congr ((tendsto_chartAt_symm p).eventually
      (p := fun z => frameCoord α J ψ (f z) (S z) = 1) ?_)
    have hcof (A : Finset u.Domain) : ∀ᶠ z in 𝓝[≠] p, z ∉ A :=
      nhdsNE_le_cofinite p A.finite_toSet.compl_mem_cofinite
    filter_upwards [hcof u.punctures, hcof (Finset.univ.biUnion Z), nhdsWithin_le_nhds
      (hKc.isOpen_compl.mem_nhds fun h1 => (mem_iUnion.1 h1).elim fun i hi =>
        (hO i).2 (hKO i hi) hp)] with z h1 h2 h3
    have h4 := hSK h1 h3
    rw [frameCoord_eq, h4]
    exact sectionRatio_self (f := f) (w := fun z => ψ (f z)) hα hJ (hψα _) (h4 ▸ hne z h1 h2)
  have h1 := hc.eq_sum hα hJ (s := S) (Z := Finset.univ.biUnion Z)
    (n := fun z => if z ∈ u.punctures then 0 else zeroSign α f S z) (fun z hz => (hZi hz).1)
    (fun z hz => (hSc z hz.1).continuousAt.continuousWithinAt) hSker
    (fun z hz => hne z hz.1 hz.2) (fun z hz => by
      rw [if_neg (fun h => (hZi hz).1 h : z ∉ u.punctures)]
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
      exact hasSectionOrder_zeroSign hα hJ ((hI.eventually_mem (hZi hz).1).mono hSc) (hZi hz).2
        (hsign' hi ▸ hsign i z hi)) fun p hp' => by
      rw [if_pos hp']
      exact hp p hp'
  rw [h1, Finset.sum_eq_zero (s := u.punctures) fun p hp => if_pos hp, add_zero,
    Finset.sum_biUnion fun i _ j _ hij => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsum i]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [if_neg (fun h => (hO i).2 (hZO hz).1 h : z ∉ u.punctures), hsign' hz]
  · exact Finset.disjoint_left.2 fun z hi hj => disjoint_left.1 (hd hij) (hZO hi).1 (hZO hj).1

end EmbeddedContact
