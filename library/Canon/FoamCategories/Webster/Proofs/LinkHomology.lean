import Canon.FoamCategories.Webster.Proofs

/-!
# Webster's link homology

For a simple Lie algebra every diagram of a link has a functor, whose cohomology is the homology of
the link, and isotopic links have the same homology.

## Main results

* `FoamCat.Webster.exists_linkHomology_iso`: the functor.
* `FoamCat.Webster.nonempty_linkHomology_iso_of_isotopic`: the homology of isotopic links.
-/

universe u v

open CategoryTheory MonoidalCategory

noncomputable section

namespace FoamCat.Webster

open KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hS : C.IsSimple)
  (hN : C.IsNormalized) {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I} (hw : C.IsLongestWord w) {D : ℕ} [NeZero D]
  (hD : (D : ℤ) = C.index) {r s : Fin 0 → (I → ℕ) × Bool}
include hS hN hw hD

/-- **The homology of a link is the cohomology of a functor** of its diagram `L`: there is such a
functor `Φ`, and the homology in the bidegree `(i, j)` is the part of internal degree `j` of the
cohomology of the complex `Φ(k)` in degree `i`. -/
theorem exists_linkHomology_iso (L : Diagram r s) : ∃ Φ, IsDiagramFunctor C D Q w L Φ ∧
    ∀ i j, Nonempty ((linkHomology C w Q D L).obj ⟨i, j⟩ ≅ cohomologyOfUnit C Q D Φ i j) :=
  have ⟨Φ, hΦ⟩ := ((webster_categorification_proved C hS hN k Q w hw D hD).1.1 L).1
  ⟨Φ, hΦ, nonempty_linkHomology_iso C w Q D L hΦ⟩

/-- **Isotopic links have the same homology**, whatever their diagrams. -/
theorem nonempty_linkHomology_iso_of_isotopic {V : Type u} [Category.{u} V] [MonoidalCategory V]
    [RightRigidCategory V] {obj : (I → ℕ) → V} (hobj : Function.Bijective obj) {L L' : Diagram r s}
    (h : L.Isotopic obj L') (i j : ℤ) :
    Nonempty ((linkHomology C w Q D L).obj ⟨i, j⟩ ≅ (linkHomology C w Q D L').obj ⟨i, j⟩) := by
  obtain ⟨Φ, hΦ, e⟩ := exists_linkHomology_iso hS hN (k := k) (Q := Q) hw hD L
  obtain ⟨Φ', hΦ', e'⟩ := exists_linkHomology_iso hS hN (k := k) (Q := Q) hw hD L'
  obtain ⟨η⟩ := ((webster_categorification_proved C hS hN k Q w hw D hD).1.2 V obj hobj).2.1
    L L' Φ Φ' hΦ hΦ' h
  exact ⟨(e i j).some ≪≫ (cohomology C Q D _ _ _ _).mapIso ((Pi.eval _ 0).mapIso (η.app _)) ≪≫
    (e' i j).some.symm⟩

end FoamCat.Webster

end
