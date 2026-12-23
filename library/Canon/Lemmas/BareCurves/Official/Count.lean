/-
The sum of the terms of the curves without closed components is the skein-valued count.
-/
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.Official.Immersed
import Canon.Lemmas.BareCurves.Official.Weights
import Canon.Lemmas.BareCurves.Value.OpenCount
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.FurtherProofs.OoguriVafa

/-!
# The skein-valued count of open curves

The sum of the terms of the curves without closed components is the same for all small regular
perturbations.  If there are such perturbations, with support in a compact set, it is the
skein-valued count.

## Main results

* `BareCurves.frequently_isRegular`: there are regular perturbations as small as wished.
* `BareCurves.IsOpenCount.isCount`: it is the count in the sense of `SkeinCount.IsCount`.
-/

open AlgebraicTopology Filter Function Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {F : Set ℂ} {i : thickening F → X} {Λ : Perturbation σ J (range i)}

/-- The solutions in a class are the solutions for one parameter. -/
theorem solutions_ofClass {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    {n : ℤ} : SkeinCount.solutions Λ (ofClass A) n =
      (StaticFamily.ofPerturbation Λ).solutions {A} n () := by
  ext u
  exact ⟨fun ⟨hu, ⟨_, hk, _⟩, hn⟩ => ⟨hk, hn, A, rfl, hu⟩,
    fun ⟨hk, hn, _, rfl, hu⟩ => ⟨hu, ⟨A, hk, hu⟩, hn⟩⟩

variable [FiniteDimensional ℝ E] [ConnectedSpace (thickening F)]
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀} {B : Brane J i 𝔰}
  {hJ : IsAlmostComplexStructure J} {u : BareMap (range i)}

/-- The curves with a term are good. -/
theorem isGood_of_hasTerm (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {y : CountSkein F}
    (h : HasTerm B Λ u hJ y) :
    IsGood (spinTest 𝔰) B.chain (StaticFamily.ofPerturbation Λ) () u := by
  obtain ⟨-, hinj, ht, w, -, hw, -⟩ := h
  obtain ⟨⟨k, hk⟩, J', _, hs, -⟩ := id hw
  obtain ⟨hJ', -, -, hs⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 (hs k hk).2
  have hu := hs.isHolomorphic
  obtain ⟨-, I, -, -, hI, -⟩ := hs
  refine ⟨⟨ht.contMDiff, hinj, fun p => ?_, ht.notMem_range⟩, ht, w,
    (hasWeight_ofPerturbation_iff hi).2 hw⟩
  by_cases hp : p ∈ (𝓡∂ 2).interior u.carrier
  · exact injective_curveDeriv_of_isNormalRotation hJ' hu hI hp
  · obtain ⟨m, -, hm⟩ := ht.exists_linearIndependent p
      ((ModelWithCorners.compl_interior (I := 𝓡∂ 2)).subset hp)
    exact injective_curveDeriv_of_isHolomorphic hu (hJ'.comp_self _) fun h => hm.ne_zero 0
      (DFunLike.congr_fun h _)

/-- Good curves have a term. -/
theorem exists_hasTerm (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (h : IsGood (spinTest 𝔰) B.chain (StaticFamily.ofPerturbation Λ) () u) :
    ∃ y, HasTerm B Λ u hJ y := by
  obtain ⟨hc, ht, w, hw⟩ := h
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp)
    hi.1.contMDiff hi.1.injective_mfderiv, hi.1.isEmbedding⟩ ht hc.2.1.injOn
  have hw' := (hasWeight_ofPerturbation_iff hi).1 hw
  exact ⟨_, (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).exists.imp fun A hA =>
    ⟨hw'.1, hA⟩, hc.2.1, ht, w, D, hw', hD, rfl⟩

/-- **There are regular perturbations** as small as wished, if there are some with support in a
compact set and finitely many solutions. -/
theorem frequently_isRegular (hM : IsMaslovZero σ J i)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {n : ℤ} {K : Set X}
    (hK : IsCompact K)
    (hgood : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧ ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J x) ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    (hfin : ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
      (∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListFor (Λ.solutions {A} n ()) u) :
    ∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n := by
  obtain ⟨hσ, hi, -⟩ := id hM
  obtain ⟨ε, hε, hfin⟩ := hfin
  refine hasBasis_smallPerturbations.frequently_iff.2 fun ε' hε' => ?_
  obtain ⟨r, hr, hrK⟩ := exists_forall_pos_of_isWithin hJ hσ hK
  have h0 : 0 < min (min ε' ε) r := lt_min (lt_min hε' hε) hr
  obtain ⟨Λ, hΛ, ⟨C, hCK, hC, hCi, hΛC⟩, hg⟩ := hgood _ h0
  let Λ' : Perturbation σ J (range i) := Λ.toPerturbation hσ (fun u k p x v hv => by
    by_cases hx : x ∈ C
    · exact hrK x (hCK hx) _ (isWithin_mono hσ h0.le (min_le_right _ _) (hΛ () u k p x)) v hv
    · rw [hΛC u k p x hx]
      exact hσ x v hv) ⟨C, hK.of_isClosed_subset hC hCK, hCi, hΛC⟩
  have hΛ' {δ} (h : min (min ε' ε) r ≤ δ) : Λ'.IsSmall δ := fun u k p x =>
    isWithin_mono hσ h0.le h (StaticFamily.isSmall_restrict hσ hΛ () u k p x)
  have hg' : ∀ u ∈ (StaticFamily.ofPerturbation Λ').solutions {A} n (),
      IsGood (spinTest 𝔰) B.chain (StaticFamily.ofPerturbation Λ') () u := by
    rintro u ⟨⟨k, hk⟩, hn, hA⟩
    have hua : IsApproached σ J u := StaticFamily.isApproached_of_isHolomorphic hσ hk
    obtain ⟨hc, ht, w, hw⟩ := hg u ⟨⟨k, by rwa [← Λ.branch_restrict hua hJ]⟩, hn, hA⟩
    exact ⟨hc, ht, w, StaticFamily.hasWeight_restrict hw hua hJ⟩
  refine ⟨Λ', hΛ' ((min_le_left _ _).trans (min_le_left _ _)), ?_, fun u hu =>
    exists_hasTerm hi (hg' u (solutions_ofClass.subset hu))⟩
  rw [solutions_ofClass]
  exact hfin _ (fun _ => hΛ' ((min_le_left _ _).trans (min_le_right _ _))) hg'

/-- **The sum of the terms is the skein-valued count**, if there are regular perturbations as small
as wished with support in a compact set. -/
theorem IsOpenCount.isCount (hM : IsMaslovZero σ J i)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {x : CompletedSkein F}
    (hx : IsOpenCount B σ hJ A x) {K : Set X} (hK : IsCompact K)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧ ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J x) ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) :
    IsCount B σ hJ (IsOpenCurveCount.curves A) x := by
  obtain ⟨-, hi, -⟩ := id hM
  choose ε hε hx using hx
  refine isCount_coe_iff.2 ⟨hM, A, fun v hv => hv.2, fun n => ⟨frequently_isRegular hM hK (hgood n)
    ⟨ε n, hε n, fun Λ hΛ hg => (hx n Λ hΛ hg).1⟩, ?_⟩⟩
  refine hasBasis_smallPerturbations.eventually_iff.2 ⟨ε n, hε n, fun Λ hΛ hgen => ?_⟩
  obtain ⟨-, ⟨m, u, hu⟩, h1⟩ := hx n (StaticFamily.ofPerturbation Λ) (fun _ => hΛ) fun u hu =>
    let ⟨y, hy⟩ := hgen.2 u (solutions_ofClass.superset hu)
    isGood_of_hasTerm hi hy
  choose y hy using fun k => hgen.2 (u k) (solutions_ofClass.superset (hu.1 k).2)
  refine ⟨m, u, y, ?_, hy, ?_⟩
  · have h2 : SkeinCount.solutions Λ (IsOpenCurveCount.curves A) n =
        BareMap.reduced (range i) ∩ (StaticFamily.ofPerturbation Λ).solutions {A} n () := by
      rw [← solutions_ofClass]
      ext v
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    exact h2 ▸ hu
  · choose _ _ _ w D hw hD hyD using hy
    rw [h1 m u w D hu fun k => ⟨(hasWeight_ofPerturbation_iff hi).2 (hw k), hD k⟩]
    simp only [hyD]

end BareCurves

end
