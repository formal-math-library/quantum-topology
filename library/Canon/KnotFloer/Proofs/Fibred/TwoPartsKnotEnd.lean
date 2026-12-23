/-
Two odd parts off the middle fibres of a knot end against rank one from the genus on.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.Levels
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SaddleExists
import Canon.KnotFloer.Proofs.Fibred.OddSets
import Canon.KnotFloer.Proofs.Fibred.SheetLevels
import Canon.KnotFloer.Proofs.Fibred.StateInjective
import Canon.KnotFloer.Proofs.Fibred.TwoParts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.StepValidity

/-!
# Two odd parts at a knot end

The flow of a knot end is read as a diagram of the knot whose generators are its states.  An odd
part of states off the middle fibres is a set of an odd number of generators at the top level,
closed under the classes that the differential of the associated graded complex counts.  So two
disjoint such parts give hat homology modulo two of rank at least two at a level that is at least
the genus.

## Main results

* `FarFloer.FibredDetection.false_of_twoParts_knotEnd`
-/

noncomputable section

open Set Function Topology
open Canon Canon.Sutured HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff DirectSum

namespace FarFloer.FibredDetection

open SideFlow (mid)

variable {K : Canon.Knot} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (C : KnotEnd K E φ τ)

/-- **Two odd parts off the middle fibres contradict rank one from the genus on**: the knot of a
knot end of a least Seifert surface of positive genus has hat homology modulo two of rank at least
two at a level that is at least the genus. -/
theorem false_of_twoParts_knotEnd {F : SeifertSurface K.1} (hX : IsSurfaceExterior F τ E φ)
    {g : ℕ} (hpos : 0 < g) (hF : F.HasGenus g)
    {C₁ C₂ : Set (Set SphereThree)} (h₁ : IsOddPart C.exteriorFlow C₁)
    (h₂ : IsOddPart C.exteriorFlow C₂) (hd : Disjoint C₁ C₂)
    (hav : ∀ x ∈ C₁ ∪ C₂, ∀ k,
      Disjoint x (C.exteriorFlow.connection (C.lo (mid k)) (C.hi (mid k))))
    {H : GridConcordance.FilteredComplex} (hH : GridConcordance.IsHatKnotComplex C.link H)
    (hrank : ∀ a : ℤ, (g : ℤ) ≤ a → FloerAnalysis.Grid.levelRank H a ≤ 1) :
    False := by
  classical
  have hφ := hX.isSheet
  have hh := C.isExteriorSide.contMDiff_height.continuous
  obtain ⟨_, hsurf⟩ := hφ.exists_isSheetSurface
  have := hsurf.isManifold
  obtain ⟨o₂⟩ := (hX.sheet_isOfType hF).isOrientable
  have hsaddles := C.sheetFlow.size_pos_of_genus_pos hφ hsurf C.contMDiff_endSign o₂
    (hX.sheet_isOfType hF) hpos
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨G₀, D, z, hk, hK, ⟨R⟩, ⟨A⟩⟩ := exists_filledFlow_reading C.isExteriorSide C.exteriorFlow
    (C.lo (mid ⟨0, hsaddles⟩)).pos
  rw [ofOther_sphere] at hK
  choose σ σ' ρ hσ hρ using FurtherProofs.GenusLevel.exists_parameters (D := D)
  have : Finite D.Generator := Set.finite_coe_iff.2
    (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  have := Fintype.ofFinite D.Generator
  obtain ⟨Φ, b, hb, hb₂, hnear, hl, hr, hP, -⟩ := C.exists_circleMap hX
  let P : Fin C.exteriorFlow.size → Fin C.exteriorFlow.size → Prop :=
    fun i j => ∃ k, i = C.lo (mid k) ∧ j = C.hi (mid k)
  have hlev := R.isLevel_neg_fibreCount P hh C.preservesOrientation one_half_pos Φ hb hb₂ hnear
    (fun i x hx _ => hl i x hx) (fun j x hx _ => hr j x hx) (fun i j x hx _ => hP i j x hx) hσ hρ
  have hset : {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
      p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)} =
      range fun k => R.back (C.motion 1 (C.sheetFlow.saddle k)) := by
    ext p
    constructor
    · rintro ⟨a, b, ⟨k, ha, hb⟩, hpa, hpb⟩
      have hp : p ∈ ({R.back (C.motion 1 (C.sheetFlow.saddle k))} : Set D.Surface) := by
        rw [← C.lower_inter_upper R hφ k, ← ha, ← hb, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact ⟨hpa, hpb⟩
      exact ⟨k, (mem_singleton_iff.1 hp).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, _, ⟨k, R.lowIndex.apply_symm_apply _, R.highIndex.apply_symm_apply _⟩,
        (C.back_saddle_mem R hφ k).2.1, (C.back_saddle_mem R hφ k).2.2⟩
  -- an odd part off the middle fibres as generators
  set gens : Set (Set SphereThree) → Finset D.Generator := fun S =>
    Finset.univ.filter fun t => R.stateOf t ∈ S with hgens
  have hodd : ∀ S, IsOddPart C.exteriorFlow S → Odd (gens S).card := fun S hS => by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (stateOf_injective R)]
    convert hS.odd using 2
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [hgens] using ht
    · intro hy
      obtain ⟨t, rfl⟩ := R.exists_stateOf_eq hh (hS.state y hy)
      exact mem_image_of_mem _ (by simpa [hgens] using hy)
  have hclosed : ∀ S, IsOddPart C.exteriorFlow S → IsClosedSet D z (gens S) := by
    intro S hS x y φ f hμ hf hpos hw hz
    obtain ⟨q, hq, hne⟩ : ∃ q ∈ C.exteriorFlow.regular, f (R.back q) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact R.not_eq_zero_of_isMaslovIndex_one C.isExteriorSide hμ hf hw hz hc
    have hdom := R.isDomain_back C.isExteriorSide hf hw hz
    have hnn : ∀ q ∈ C.exteriorFlow.regular, 0 ≤ f (R.back q) := fun q hq =>
      hpos _ ((R.mem_regular_iff hh).1 hq).2.2
    simp only [hgens, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hS.closed _ hx _ (R.isState_stateOf hh y) ⟨_, .inl hdom, hnn, q, hq, hne⟩,
      fun hy => hS.closed _ hy _ (R.isState_stateOf hh x) ⟨_, .inr hdom, hnn, q, hq, hne⟩⟩
  have hzero : ∀ S ⊆ C₁ ∪ C₂, ∀ t ∈ gens S, ((Finset.univ.filter fun j => D.lower j (σ t j) ∈
      {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
        p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)}).card : ℤ) = 0 := fun S hS t ht => by
    have hX' : ∀ i j, P i j → Disjoint (R.stateOf t) (C.exteriorFlow.connection i j) := by
      rintro _ _ ⟨k, rfl, rfl⟩
      exact hav _ (hS (by simpa [hgens] using ht)) k
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => R.notMem_fibres_of_disjoint P hh hX' hσ
      (fun p hp => by simpa [FilledFlow.Reading.stateOf, R.back_collar] using hp) j
  have hdisj : Disjoint (gens C₁) (gens C₂) := Finset.disjoint_left.2 fun t ht₁ ht₂ => by
    simp only [hgens, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact Set.disjoint_left.1 hd ht₁ ht₂
  obtain ⟨c, hne, hsymm, hc⟩ := exists_level_of_oddSets D hk z hK A hσ hρ _ hlev
    (X := gens C₁) (Y := gens C₂) (fun t ht => by convert hzero C₁ subset_union_left t ht)
    (fun t ht => by convert hzero C₂ subset_union_right t ht) (hclosed C₁ h₁) (hclosed C₂ h₂)
    (hodd C₁ h₁) (hodd C₂ h₂) hdisj
  simp only [hset] at hsymm
  exact (hc H hH).not_ge (hrank c (C.genus_le_levelCentre R hX hF
    (FloerAnalysis.Link.LinkPointed.isSpanned_of_isDiagramOf
      (FloerAnalysis.BP.isDiagramOf_of_isKnotDiagramOf hK)) hσ hρ hne hsymm))

end FarFloer.FibredDetection

end
