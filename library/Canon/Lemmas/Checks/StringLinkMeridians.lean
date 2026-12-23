import Canon.Lemmas.GroupTheory.MagnusLowerCentral
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists

/-!
# The group of a string link modulo its lower central series

The meridians in the top face of a string link give an isomorphism of the free group on the strings
with the group of the string link, modulo each term of the lower central series.  They are onto, as
they generate the group together with its commutators.  They are injective since the holonomy of
the Morse string links nearby is an expansion of the free group of Magnus type.

## Main results

* `Checks.StringLinkMeridians.bijective_map_meridianHom`: the isomorphisms.
-/

open Set Filter GradedCompletion FreeAlgebra TangleB
open scoped Topology

namespace Checks.StringLinkMeridians

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The image of a word under the meridians lies in a term of the lower central series of the group
of the string link only if the word lies in that of the free group. -/
theorem mem_lowerCentralSeries_of_meridianHom (hL : L.IsStringLink p) {k : ℕ}
    {w : FreeGroup (Fin n)} (hw : hL.meridianHom w ∈
      (⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k) :
    w ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k := by
  obtain ⟨top, htop, hhol⟩ := Kontsevich.Milnor.exists_holonomyHom_of_isMorse p
  obtain ⟨T, hT, hTL⟩ := hL.exists_seq_isMorse
  choose φ h0 h1 _ using fun i => hhol (T i) (hT i).1 (hT i).2.2
  have hlim : Tendsto (fun i => (T i).arcCurves) atTop (𝓝 L.arcCurves) := by
    rw [tendsto_pi_nhds]
    refine fun i => Metric.tendsto_nhds.2 fun e he => (hTL e he).mono fun m hm => ?_
    exact (ContinuousMap.dist_lt_iff he).2 fun t => (hm i t t.2).1
  have hY (C : Set (ℝ × ℝ × ℝ)) (hC : IsCompact C) (hCL : C ⊆ L.complement) :
      ∀ᶠ i in atTop, C ⊆ (T i).complement :=
    ((tendsto_comap_iff.2 hlim).eventually (hL.eventually_subset_complement hC hCL)).mono
      fun i h => h (hT i).1 (hT i).2.1
  have ho (i : ℕ) : ((T i).basePoint : ℝ × ℝ × ℝ) = L.basePoint := by
    simp [basePoint, (hT i).2.1, hL.1, (hT i).1.1]
  obtain ⟨f, hf, hm, he⟩ := VanKampen.exists_eventual_values (o := L.basePoint) ho hY φ
  have hf0 (g) (i : ℕ) : component (gradedPart ℂ (Fin n)) 0
      (f g i : GradedCompletion (gradedPart ℂ (Fin n))) = 1 := by
    obtain ⟨x, hx⟩ := hf g i
    exact hx ▸ h0 i x
  have hgen : ∀ᶠ i in atTop, ∀ j, f (hL.meridianHom (FreeGroup.of j)) i = top j := by
    refine Filter.eventually_all.2 fun j => (he (hL.meridianLoop j)).mono fun i hi => ?_
    rw [hL.meridianHom_of, hi ((hT i).1.meridianLoop j)
      fun t => hL.meridianLoop_coe_eq (hT i).1 (hT i).2.1 j t, ← (hT i).1.meridianHom_of, h1]
  obtain ⟨i, hi, hi', hi''⟩ := (hgen.and ((FreeGroup.eventually_lift_eq hm hL.meridianHom w).and
    (GradedCompletion.eventually_sub_one_mem_degreeGE hf0 hm hw))).exists
  rw [hi', funext hi] at hi''
  refine mem_lowerCentralSeries_of_magnus ?_
  have h := (FreeGroup.agree_iff_magnus_agree (φ := FreeGroup.lift top) (g := w) (g' := 1)
    (fun j => by rw [FreeGroup.lift_apply_of]; exact (htop j).1)
    (fun j => by rw [FreeGroup.lift_apply_of]; exact (htop j).2)).1
    (by rwa [map_one, Units.val_one])
  rwa [map_one, Units.val_one] at h

/-- **The group of a string link modulo its lower central series.**  For every string link and every
`k`, the meridians of the strings in the top face induce an isomorphism of the quotients by the
terms of index `k` of the lower central series, from the free group on the strings to the group of
the string link. -/
theorem bijective_map_meridianHom (hL : L.IsStringLink p) (k : ℕ) :
    Function.Bijective (QuotientGroup.map ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k)
      ((⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k)
      hL.meridianHom fun _ => hL.meridianHom_mem_lowerCentralSeries) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff w).2
      (mem_lowerCentralSeries_of_meridianHom hL ((QuotientGroup.eq_one_iff _).1 hx))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨-, ⟨w, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      ((Subgroup.sup_lowerCentralSeries_eq_top _ hL.range_sup_commutator_eq_top k).symm ▸
        Subgroup.mem_top g)
    exact ⟨w, (QuotientGroup.mk_mul_of_mem _ hz).symm⟩

end Checks.StringLinkMeridians
