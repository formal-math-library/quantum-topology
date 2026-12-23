import Canon.AlgebraicGeometry.Spectral.AffineLine
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage

/-!
# Recognising fibre homotopy equivalences of left fibrations

A map over `Q` between two left fibrations has an inverse up to homotopies over `Q` as soon as it
is a weak equivalence on the fibres, or takes an initial object to an initial object.

## Main results

* `ComplementaryLemmas.isFiberHomotopyEquiv_of_fibres`
* `ComplementaryLemmas.isFiberHomotopyEquiv_of_isStronglyInitial`
* `ComplementaryLemmas.exists_isFiberHomotopyEquiv_symm`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

namespace ComplementaryLemmas

variable {Q T T' Z : SSet.{u}} {π : T ⟶ Q} {π' : T' ⟶ Q}

/-- Homotopies over the base of a left fibration can be reversed. -/
theorem exists_homotopy_symm (hπ : leftFibrations π) {f g : Z ⟶ T} (H : Z ⊗ Δ[1] ⟶ T)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (hH : H ≫ π = fst _ _ ≫ f ≫ π) :
    ∃ K : Z ⊗ Δ[1] ⟶ T, ι₀ ≫ K = g ∧ ι₁ ≫ K = f ∧ K ≫ π = fst _ _ ≫ f ≫ π := by
  have : Mono (ι₀ : Z ⟶ Z ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨K, k₀, k₁, hK, -⟩ := hπ.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ Z) H
    (fst _ _ ≫ f) (by rw [h₀, ι₀_fst_assoc]) (by rw [hH, Category.assoc])
  refine ⟨ι₁ ▷ Δ[1] ≫ K, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, k₀, h₁]
  · rw [ι₁_comp_assoc, k₁, ι₁_fst_assoc]
  · rw [Category.assoc, hK, whiskerRight_fst_assoc, hH, ι₁_fst_assoc]

/-- A map of left fibrations that is a weak equivalence on the fibres is a fibre homotopy
equivalence. -/
theorem isFiberHomotopyEquiv_of_fibres (hπ : leftFibrations π) (hπ' : leftFibrations π')
    (f : T ⟶ T') (w : f ≫ π' = π)
    (h : ∀ b : Q _⦋0⦌, HigherCat.IsWeakEquivalence (pullbackFibreMap f w (const (X := Δ[0]) b))) :
    IsFiberHomotopyEquiv π π' f := by
  obtain ⟨g, hg, ⟨H, h₀, h₁, hH⟩, K, k₀, k₁, hK⟩ := hπ.exists_inverse_over hπ' f w h
  obtain ⟨L, l₀, l₁, hL⟩ := exists_homotopy_symm hπ' K k₀ k₁ (by rw [hK, Category.id_comp])
  exact ⟨w, g, hg, ⟨homotopyOfCylinder H h₀ h₁, hH⟩, homotopyOfCylinder L l₀ l₁,
    hL.trans (by rw [Category.id_comp])⟩

/-- A map of left fibrations that takes an initial object to an initial object is a fibre homotopy
equivalence. -/
theorem isFiberHomotopyEquiv_of_isStronglyInitial (hπ : leftFibrations π)
    (hπ' : leftFibrations π') (f : T ⟶ T') (w : f ≫ π' = π) {t : T _⦋0⦌}
    (ht : IsStronglyInitial t) (ht' : IsStronglyInitial (f.app _ t)) :
    IsFiberHomotopyEquiv π π' f := by
  obtain ⟨g, hg, hgt⟩ := hπ.exists_map_of_isStronglyInitial π' ht' t
    (congrArg (fun φ => φ.app _ t) w).symm
  obtain ⟨H, h₀, h₁, hH⟩ := hπ.exists_homotopy_of_isStronglyInitial ht (f ≫ g) (𝟙 T)
    (by rw [Category.assoc, hg, w, Category.id_comp]) hgt
  obtain ⟨K, k₀, k₁, hK⟩ := hπ'.exists_homotopy_of_isStronglyInitial ht' (g ≫ f)
    (𝟙 T') (by rw [Category.assoc, w, hg, Category.id_comp]) (congrArg (f.app _) hgt)
  exact ⟨w, g, hg, ⟨homotopyOfCylinder H h₀ h₁, hH.trans (by rw [Category.assoc, hg, w])⟩,
    homotopyOfCylinder K k₀ k₁, hK.trans (by rw [Category.assoc, w, hg])⟩

/-- The inverse of a fibre homotopy equivalence is one. -/
theorem exists_isFiberHomotopyEquiv_symm {f : T ⟶ T'} (h : IsFiberHomotopyEquiv π π' f) :
    ∃ g : T' ⟶ T, IsFiberHomotopyEquiv π' π g := by
  obtain ⟨hf, g, hg, h₁, h₂⟩ := h
  exact ⟨g, hg, f, hf, h₂, h₁⟩

end ComplementaryLemmas
