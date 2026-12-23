/-
Lemmas only: the groups of graded parts do not depend on paths and data.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FilteredMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths

/-!
# One marked diagram, any paths and data

On an admissible diagram with marks off its circles the continuation map of a regular family of
paths keeps the Maslov grading of a graded part, does not raise the Alexander grading, and is
triangular with units on the diagonal.  So a graded part has the same groups at any two regular
paths of one choice of data, and for generic paths of any two choices.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.haveSameGroups_of_isHatRegular`: two regular paths.
* `ComparisonTheorems.HatHomology.isPathIndependent`: any data.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Based
open FarFloer.Signs (HatOrbit HatMember RegularJoining orbitCount memberSign restrictPaths)
open FarFloer.Sutured (hatSigned_single signedCount_isHatClass_eq_orbitCount)
open Finsupp (single)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : BasedDiagram} {z : Finset D.Surface} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The signed hat differential of an admissible diagram squares to zero at every regular path. -/
theorem hatSigned_comp_self_of_isHatRegular (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (o : Systems A) (hJ : A.IsPath J) (hr : D.IsHatRegular p J) :
    hatSigned o J ∘ₗ hatSigned o J = 0 := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  exact hatSigned_comp_self_eq_zero A T hp hp' hJ hr hD o fun x v χ =>
    FarFloer.Signs.hasEndDirections D A p J hp hp' hJ hr N e T _ (fun _ hK => hK) o x v χ

/-- **A graded part has one homology at all regular paths** of one choice of data. -/
theorem GradedPart.haveSameGroups_of_isHatRegular (N : GradedPart D z)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) (hD : D.IsAdmissible)
    (hp : 2 < p) (hp' : p ≠ ⊤) (o : Systems A) (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁)
    (hr₀ : D.IsHatRegular p J₀) (hr₁ : D.IsHatRegular p J₁) : N.HaveSameGroups o J₀ N o J₁ := by
  classical
  obtain ⟨K, h, hK, hreg⟩ := FarFloer.Based.Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  have H : RegularJoining A p J₀ J₁ K :=
    ⟨hD, hp, hp', h, hK, hr₀, hr₁, fun x y φ _ u hu => hreg x y φ u hu⟩
  have h𝒥 : ∀ J, A.IsPath J → J ∈ {J | A.IsPath J} := fun _ h => h
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  have := H.finite_hatOrbit_left
  have := H.finite_hatOrbit_right
  have := H.finite_hatMember
  let k : D.Generator → D.Generator → ℤ := fun x y => ∑ᶠ t : HatMember K x y,
    memberSign (a := x) (b := y) o K t.1.1 t.2.1
  let F : (↥(univ : Set D.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set D.Generator) →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x => ∑ᶠ y : ↥(univ : Set D.Generator), single y (k x.1 y.1)
  have hF : ∀ x y, F (single x 1) y = k x.1 y.1 := fun x y => by
    simp [F, FarFloer.finsum_single_apply]
  have hd₀ : ∀ x y, hatSigned o J₀ (single x 1) y = orbitCount o (fun _ _ _ => 1) J₀ x.1 y.1 :=
    fun x y => (hatSigned_single o J₀ x y).trans
      (signedCount_isHatClass_eq_orbitCount o o (fun _ _ _ _ => rfl) (fun _ _ => inferInstance) _ _)
  have hd₁ : ∀ x y, hatSigned o J₁ (single x 1) y = orbitCount o (fun _ _ _ => 1) J₁ x.1 y.1 :=
    fun x y => (hatSigned_single o J₁ x y).trans
      (signedCount_isHatClass_eq_orbitCount o o (fun _ _ _ _ => rfl) (fun _ _ => inferInstance) _ _)
  have hbal : ∀ x v, ∑ y, orbitCount o (fun _ _ _ => 1) J₀ x y * k y v =
      ∑ y, k x y * orbitCount o (fun _ _ _ => 1) J₁ y v := fun x v => by
    simp only [orbitCount, Units.val_one, one_mul, k]
    exact FarFloer.Signs.sum_finsum_mul_finsum_eq _ _ _ _
      (fun y (s : HatOrbit J₀ x y) (t : HatMember K y v) => juxtapose s.1.1 t.1.1)
      (fun y (s : HatMember K x y) (t : HatOrbit J₁ y v) => juxtapose s.1.1 t.1.1)
      fun χ => H.finsum_pairs_eq h𝒥 o x v χ
  have hcomm : F ∘ₗ hatSigned o J₀ = hatSigned o J₁ ∘ₗ F := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [FarFloer.Sutured.map_apply_eq_sum F, FarFloer.Sutured.map_apply_eq_sum (hatSigned o J₁),
      Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
    simp only [hF, hd₀, hd₁]
    exact (Fintype.sum_equiv (Equiv.Set.univ D.Generator) _ _ fun _ => rfl).trans
      ((hbal x.1 v.1).trans (Fintype.sum_equiv (Equiv.Set.univ D.Generator) _ _ fun _ => rfl).symm)
  obtain ⟨w, hw⟩ := H.exists_weight_lt
  have hne : ∀ x y, F (single x 1) y ≠ 0 → Nonempty (HatMember K x.1 y.1) := fun x y hxy => by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hxy (by rw [hF]; exact finsum_of_isEmpty _)
  have hoff : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun q hq =>
    FloerTheory.mem_offCurves_of_notMem (fun k h => hz q hq (.inl (mem_iUnion.2 ⟨k, h⟩)))
      fun k h => hz q hq (.inr (mem_iUnion.2 ⟨k, h⟩))
  have hfil : IsFilteredMap 0 F {x | x.1 ∈ N.gens} (fun x => N.maslov x.1)
      (fun x => N.alexander x.1) {x | x.1 ∈ N.gens} (fun x => N.maslov x.1)
      fun x => N.alexander x.1 := fun x y hxy => by
    obtain ⟨⟨φ, hφ⟩, u, hu⟩ := hne x y hxy
    obtain ⟨f, hf, hf0⟩ := FarFloer.Based.exists_nonneg_isDomain_continuation
      A.toNearlySymmetricData H.isPath hu
    have hfw : ∀ i, f (D.w i) = 0 := fun i => (hφ.1 i _).1
      ((hf _ (FloerTheory.mem_offCurves_of_notMem
        (fun k h => D.w_notMem i (.inl (mem_iUnion.2 ⟨k, h⟩)))
        fun k h => D.w_notMem i (.inr (mem_iUnion.2 ⟨k, h⟩))) _).2 rfl)
    refine ⟨⟨N.mem_of_class φ, fun hy => ?_⟩, fun hx => ?_⟩
    · obtain ⟨ψ, -, -⟩ := FarFloer.Signs.exists_inverse x.1.2 y.1.2 φ
      exact N.mem_of_class ψ hy
    · obtain ⟨h₁, h₂⟩ := N.sub_eq hx hφ.2 hf
      have h0 : 0 ≤ ∑ q ∈ z, f q := Finset.sum_nonneg fun q hq => hf0 q (hoff q hq)
      simp only [hfw, Finset.sum_const_zero] at h₁ h₂
      constructor <;> linarith
  intro U hU m
  refine nonempty_levels_equiv_of_triangular
    (hatSigned_comp_self_of_isHatRegular hD hp hp' o hJ₀ hr₀)
    (hatSigned_comp_self_of_isHatRegular hD hp hp' o hJ₁ hr₁) hcomm (Equiv.refl _) (fun x => ?_)
    (fun x hx => ?_) (N.isFilteredMap_hatSigned hz o hJ₀) (N.isFilteredMap_hatSigned hz o hJ₁) hfil
    (fun _ _ => le_rfl) hU m
  · obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 (H.natCard_hatMember_self x.1)
    have : Unique (HatMember K x.1 x.1) := ⟨⟨t⟩, fun a => Subsingleton.elim a t⟩
    rw [Equiv.refl_apply, hF]
    simp only [k]
    rw [finsum_unique]
    exact Int.isUnit_iff.2 (H.memberSign_eq_one_or h𝒥 o _)
  · have hlt : ∀ a b : ↥(univ : Set D.Generator), a ≠ b ∧ F (single a 1) (Equiv.refl _ b) ≠ 0 →
        w b.1 < w a.1 := fun a b h => hw _ _ (hne a b h.2) fun hab => h.1 (Subtype.ext hab)
    have key : ∀ a b, Relation.TransGen (fun a b : ↥(univ : Set D.Generator) =>
        a ≠ b ∧ F (single a 1) (Equiv.refl _ b) ≠ 0) a b → w b.1 < w a.1 := fun a b hab => by
      induction hab with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact (hlt _ _ h).trans ih
    exact lt_irrefl _ (key x x hx)

/-- **The groups of an admissible diagram with marks off its circles do not depend on paths and
data.** -/
theorem isPathIndependent {P : MarkedDiagram} (hD : P.1.IsAdmissible)
    (hz : ∀ p ∈ P.2, p ∉ (⋃ i, range (P.1.lower i)) ∪ ⋃ j, range (P.1.upper j)) :
    IsPathIndependent P := by
  intro A A' o'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨õ, hõ⟩ := exists_tamed_extension o'
  set o : Systems A := restrictPaths õ (paths_subset_tamed A)
  refine ⟨o, fun N => ?_⟩
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J' ⟨hr', hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J ⟨hr, hJ⟩ => ?_
  obtain ⟨L, hL', hL, hLr⟩ := A'.exists_common_path A _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := 3) hp hp'
  have hsame : hatSigned o' L = hatSigned o L := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    exact (hatSigned_single o' L x y).trans (((signedCount_isHatClass_eq_orbitCount õ o' (hõ L hL')
      (FarFloer.Signs.finite_hatOrbit A' hp hp' hD hL' hLr) _ _).trans
      (signedCount_isHatClass_eq_orbitCount õ o (fun x y φ O =>
        FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) hL (paths_subset_tamed A hL)
          (fun _ _ _ _ => rfl) O)
        (FarFloer.Signs.finite_hatOrbit A hp hp' hD hL hLr) _ _).symm).trans
      (hatSigned_single o L x y).symm)
  intro U hU m
  have h := N.haveSameGroups_of_isHatRegular hz hD hp hp' o' hJ' hL' hr' hLr U hU m
  unfold GradedPart.group at h
  rw [hsame] at h
  exact ⟨h.some.trans (N.haveSameGroups_of_isHatRegular hz hD hp hp' o hL hJ hLr hr U hU m).some⟩

end ComparisonTheorems.HatHomology

end
