/-
Upper cores of a middle surface transverse to given curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseCores

/-!
# Upper cores transverse to given curves

An isotopy of a middle surface, put into its collar above it, makes the upper cores transverse to
finitely many given curves of the surface.  The two sides and the middle level stay.

## Main results

* `FloerAnalysis.Link.exists_transverseUpperCores`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

open Canon Canon.Floer.Heegaard Canon.HeegaardFlow.MiddleSurface

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- **Upper cores transverse to given curves**: curves with connected complement, as many as the
genus, which bound a system of discs above and are transverse to the given curves, with a collar
of the middle level along the two sides. -/
theorem exists_transverseUpperCores (m : H.MiddleSurface) {κ : Type*} [Finite κ]
    (c : κ → SimpleClosedCurve (𝓡 2) m.surface.carrier) :
    ∃ (C : m.surface.carrier × ℝ → M.carrier)
      (y : Fin (H.zeros 1).card → SimpleClosedCurve (𝓡 2) m.surface.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (∀ p, C (p, 0) = m.collar (p, 0)) ∧
      (∀ p s, C (p, s) ∈ m.sideBelow 0 ↔ s ≤ 0) ∧
      (∀ p s, C (p, s) ∈ m.reverse.sideBelow 0 ↔ 0 ≤ s) ∧
      (Pairwise fun i j => Disjoint (y i).range (y j).range) ∧
      IsConnected (⋃ i, (y i).range)ᶜ ∧ (∀ l i, (c l).IsTransverse (y i)) ∧
      BoundsDiscSystem (m.reverse.sideBelow 0) (m.sideBelow 0 ∩ m.reverse.sideBelow 0)
        fun i => (fun p => m.collar (p, 0)) '' (y i).range := by
  obtain ⟨B⟩ := m.reverse.nonempty_saddleBands
  let e : Fin (H.zeros 1).card ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  let y₀ : Fin (H.zeros 1).card → SimpleClosedCurve (𝓡 2) m.surface.carrier :=
    fun k => B.core (e k)
  have hcut : IsCutSystem y₀ := B.isCutSystem_core e e.injective
  obtain ⟨φ, hf, ht⟩ := exists_isIsotopicToIdIn_isTransverse m.surface.orientation c y₀ hcut.1
    isOpen_univ fun _ => subset_univ _
  obtain ⟨Φ, hΦ, hΦ', h0, hΦ1, -, -, -, -⟩ := hf
  set m' := m.isotopySurface hΦ hΦ' h0
  refine ⟨m'.collar, fun k => (y₀ k).mapDiffeomorph φ, m'.isLocalDiffeomorph, m'.injective,
    fun p => congrArg m.collar (collarTwistMap_of_nonpos h0 (z := (p, (0 : ℝ))) le_rfl),
    fun p s => ?_, fun p s => ?_, fun i j hij => ?_, ?_, ht, ?_⟩
  · show m.collar (collarTwistMap Φ hΦ hΦ' (p, s)) ∈ _ ↔ _
    rw [m.collar_mem_sideBelow_iff, collarTwistMap_apply]
  · show m.collar (collarTwistMap Φ hΦ hΦ' (p, s)) ∈ _ ↔ _
    rw [collarTwistMap_apply]
    exact (show m.collar (((Φ _).symm p), s) = m.reverse.collar ((Φ _).symm p, -s) by
      rw [m.reverse_collar, neg_neg]) ▸ m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  · show Disjoint ((y₀ i).mapDiffeomorph φ).range ((y₀ j).mapDiffeomorph φ).range
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
    exact disjoint_image_of_injective φ.injective (hcut.1 hij)
  · rw [show (⋃ i, ((y₀ i).mapDiffeomorph φ).range)ᶜ = φ '' (⋃ i, (y₀ i).range)ᶜ by
      rw [image_compl_eq (f := ⇑φ) φ.bijective, image_iUnion]
      simp only [SimpleClosedCurve.range_mapDiffeomorph]]
    exact hcut.2.image _ φ.continuous.continuousOn
  · have hz : (m.isotopyFlow hΦ hΦ' h0).reverse.zeros 1 = H.reverse.zeros 1 := by
      show (if 1 ≤ 3 then (m.isotopyFlow hΦ hΦ' h0).zeros (3 - 1) else ∅) =
        if 1 ≤ 3 then H.zeros (3 - 1) else ∅
      rw [m.isotopyFlow_zeros]
    let e' : Fin (H.zeros 1).card ≃ (m.isotopyFlow hΦ hΦ' h0).reverse.zeros 1 :=
      e.trans (Equiv.subtypeEquivRight fun x => by rw [hz])
    have he' : ∀ i, (e' i).1 = (e i).1 := fun i => rfl
    have h := m'.boundsDiscSystem_sideBelow_reverse e'
    have hlow : m'.sideBelow 0 = m.sideBelow 0 := by
      refine congrArg₂ (· ∪ ·) (m.isotopyFlow_lowGraph hΦ hΦ' h0) ?_
      ext x
      constructor
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩
        exact ⟨z, ⟨trivial, hz⟩, congrArg m.collar
          (collarTwistMap_of_nonpos h0 (z := z) hz).symm⟩
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩
        exact ⟨z, ⟨trivial, hz⟩, congrArg m.collar (collarTwistMap_of_nonpos h0 (z := z) hz)⟩
    have hhigh : m'.reverse.sideBelow 0 = m.reverse.sideBelow 0 := by
      have h1 := m'.reverse_sideBelow 0
      have h2 := m.reverse_sideBelow 0
      rw [neg_zero] at h1 h2
      rw [h1, h2, m.isotopyFlow_highGraph]
      congr 1
      refine (image_comp m.collar (collarTwistMap Φ hΦ hΦ') _).trans ?_
      congr 1
      ext z
      constructor
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        exact ⟨trivial, by rw [collarTwistMap_apply]; exact hw⟩
      · intro hz
        refine ⟨(collarTwistMap Φ hΦ hΦ').symm z, ⟨trivial, ?_⟩,
          (collarTwistMap Φ hΦ hΦ').apply_symm_apply z⟩
        have := collarTwistMap_apply (hΦ := hΦ) (hΦ' := hΦ') ((collarTwistMap Φ hΦ hΦ').symm z)
        rw [Diffeomorph.apply_symm_apply] at this
        exact (congrArg Prod.snd this) ▸ hz.2
    have hc : ∀ i, m'.reverse.comingFrom (e' i).1 = φ '' (y₀ i).range := fun i => by
      rw [he' i, m.comingFrom_reverse_isotopySurface hΦ hΦ' h0, hΦ1]
      exact congrArg (image φ) (B.range_core (e i)).symm
    rw [hlow, hhigh] at h
    refine (congrArg (BoundsDiscSystem _ _) (funext fun i => ?_)).mp h
    rw [hc, SimpleClosedCurve.range_mapDiffeomorph]
    exact image_congr' fun p =>
      congrArg m.collar (collarTwistMap_of_nonpos h0 (z := (p, (0 : ℝ))) le_rfl)

end FloerAnalysis.Link

end
