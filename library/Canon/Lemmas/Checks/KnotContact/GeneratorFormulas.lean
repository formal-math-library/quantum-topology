/-
The action of a braid on the cords and meridians is the homomorphism with the printed values on the
generators.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.KnotContact.HomologyAction

/-!
# The action of braids by its values on the generators

Ekholm, Etnyre, Ng and Sullivan define the action of the braid group on the algebra of cords and
meridians as the homomorphism with eleven given values on each generator. There is exactly one, and
the library's recursion along a word is its value at the braid of the word. With all meridians equal
to one central unit it descends to the cords, where it is the library's action on the cords alone.

* `Checks.CordAction.IsGenerator`: the printed values.
* `Checks.CordAction.existsUnique_hom`, `Checks.CordAction.homologyBraidAction_eq`.
* `Checks.CordAction.eq_braidAction_iff`.
-/

noncomputable section

namespace Checks.CordAction

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The printed values of the action of the generator that crosses the neighbours `k`, `l`. -/
structure IsGenerator (k l : Fin n)
    (φ : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n) : Prop where
  /-- A cord between other strands is fixed. -/
  cord_far : ∀ i j, i ≠ k → i ≠ l → j ≠ k → j ≠ l → φ (homologyCord R i j) = homologyCord R i j
  /-- The cord from the first strand to the second. -/
  cord_fst_snd : φ (homologyCord R k l) = -homologyCord R l k
  /-- The cord from the second strand to the first. -/
  cord_snd_fst : φ (homologyCord R l k) = -(meridian R k * homologyCord R k l * ↑(meridian R l)⁻¹)
  /-- A cord from another strand to the second. -/
  cord_to_snd : ∀ i, i ≠ k → i ≠ l → φ (homologyCord R i l) = homologyCord R i k
  /-- A cord from the second strand to another. -/
  cord_from_snd : ∀ i, i ≠ k → i ≠ l → φ (homologyCord R l i) = homologyCord R k i
  /-- A cord from an earlier strand to the first. -/
  cord_to_fst_of_lt : ∀ i, i < k → φ (homologyCord R i k) =
    homologyCord R i l - homologyCord R i k * homologyCord R k l
  /-- A cord from a later strand to the first. -/
  cord_to_fst_of_gt : ∀ i, l < i → φ (homologyCord R i k) = homologyCord R i l -
    homologyCord R i k * meridian R k * homologyCord R k l * ↑(meridian R l)⁻¹
  /-- A cord from the first strand to another. -/
  cord_from_fst : ∀ i, i ≠ k → i ≠ l → φ (homologyCord R k i) =
    homologyCord R l i - homologyCord R l k * homologyCord R k i
  /-- The meridian of the first strand. -/
  meridian_fst : φ (meridian R k) = meridian R l
  /-- The meridian of the second strand. -/
  meridian_snd : φ (meridian R l) = meridian R k
  /-- Another meridian is fixed. -/
  meridian_far : ∀ i, i ≠ k → i ≠ l → φ (meridian R i) = meridian R i

/-- The printed values determine the map, which is that of the library. -/
theorem isGenerator_iff {k l : Fin n} (hl : (l : ℕ) = k + 1)
    {φ : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n} :
    IsGenerator k l φ ↔ φ = crossHom R k l := by
  have hkl : k ≠ l ∧ l ≠ k := by simp only [ne_eq, Fin.ext_iff]; omega
  constructor
  · intro h
    refine homologyHom_ext (fun i j hij => ?_) (fun i => ?_)
    · rw [crossHom_cord i j hij]
      rcases strand_cases hl i with rfl | rfl | ⟨i₁, i₂, i₃, i₄, hi⟩ <;>
        rcases strand_cases hl j with rfl | rfl | ⟨j₁, j₂, j₃, j₄, hj⟩
      · exact absurd rfl hij
      · simp [homologyCrossingImage, h.cord_fst_snd]
      · simp [homologyCrossingImage, h.cord_from_fst j j₁ j₂, *]
      · simp [homologyCrossingImage, h.cord_snd_fst, *]
      · exact absurd rfl hij
      · simp [homologyCrossingImage, h.cord_from_snd j j₁ j₂, *]
      · rcases hi with ⟨a, -, b, -⟩ | ⟨b, a, c, -⟩
        · simp [homologyCrossingImage, h.cord_to_fst_of_lt i a, *]
        · simp [homologyCrossingImage, h.cord_to_fst_of_gt i a, mul_assoc, *]
      · simp [homologyCrossingImage, h.cord_to_snd i i₁ i₂, *]
      · simp [homologyCrossingImage, h.cord_far i j i₁ i₂ j₁ j₂, *]
    · rw [crossHom_meridian]
      rcases strand_cases hl i with rfl | rfl | ⟨i₁, i₂, -⟩
      · simp [h.meridian_fst]
      · simp [h.meridian_snd]
      · simp [h.meridian_far i i₁ i₂, Equiv.swap_apply_of_ne_of_ne i₁ i₂]
  · rintro rfl
    have lt (i : Fin n) (h : i < k) : i ≠ k ∧ i ≠ l := by
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at h ⊢; omega
    have gt (i : Fin n) (h : l < i) : i ≠ k ∧ i ≠ l ∧ ¬ i < k := by
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at h ⊢; omega
    constructor
    · intro i j i₁ i₂ j₁ j₂
      by_cases hij : i = j
      · simp [hij]
      · simp [crossHom_cord i j hij, homologyCrossingImage, *]
    · simp [crossHom_cord k l hkl.1, homologyCrossingImage]
    · simp [crossHom_cord l k hkl.2, homologyCrossingImage, hkl]
    · intro i i₁ i₂
      simp [crossHom_cord i l i₂, homologyCrossingImage, *]
    · intro i i₁ i₂
      simp [crossHom_cord l i i₂.symm, homologyCrossingImage, *]
    · intro i hi
      simp [crossHom_cord i k (lt i hi).1, homologyCrossingImage, lt i hi, *]
    · intro i hi
      simp [crossHom_cord i k (gt i hi).1, homologyCrossingImage, gt i hi, mul_assoc, *]
    · intro i i₁ i₂
      simp [crossHom_cord k i i₁.symm, homologyCrossingImage, *]
    · simp
    · simp
    · intro i i₁ i₂
      simp [Equiv.swap_apply_of_ne_of_ne i₁ i₂]

/-- **The action of the braid group.** Exactly one homomorphism to the automorphisms of the algebra
has the printed values on the generators. -/
theorem existsUnique_hom (R : Type*) [CommRing R] (n : ℕ) :
    ∃! Φ : Braid.BraidGroup n →* (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n)ˣ,
      ∀ k, IsGenerator (letterFst k) (letterSnd k) (Φ (Braid.BraidGroup.σ k)).1 := by
  refine ⟨homologyBraidHom R n, fun k => (isGenerator_iff rfl).2 ?_, fun Φ h =>
    Braid.BraidGroup.hom_ext fun k => Units.ext (((isGenerator_iff rfl).1 (h k)).trans ?_)⟩
  · simp [homologyBraidHom, crossUnit]
  · simp [homologyBraidHom, crossUnit]

/-- The library's action of a word is the value of that homomorphism at its braid. -/
theorem homologyBraidAction_eq
    {Φ : Braid.BraidGroup n →* (HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n)ˣ}
    (h : ∀ k, IsGenerator (letterFst k) (letterSnd k) (Φ (Braid.BraidGroup.σ k)).1)
    (w : List (Fin (n - 1) × Bool)) :
    homologyBraidAction R n w = (Φ (Braid.BraidGroup.mk n (FreeGroup.mk w))).1 := by
  rw [← homologyBraidHom_mk, (existsUnique_hom R n).unique h (y₂ := homologyBraidHom R n) fun k =>
    (isGenerator_iff rfl).2 (by simp [homologyBraidHom, crossUnit])]

/-- With all meridians equal to one central unit the action of a braid becomes that on the cords. -/
theorem toCords_homologyBraidAction (μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    (x : HomologyCordAlgebra R n) :
    toCords n μ (homologyBraidAction R n w x) = braidAction R n w (toCords n μ x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    exact (DFunLike.congr_fun (toCords_comp_letter μ g) _).trans
      (congrArg (letterAction R n g) (ih x))

/-- The action on the cords alone is the map to which the action on cords and meridians descends
when all meridians are one central unit. -/
theorem eq_braidAction_iff (μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    (ψ : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n)) :
    ψ = braidAction R n w ↔
      ∀ x, ψ (toCords n μ x) = toCords n μ (homologyBraidAction R n w x) := by
  refine ⟨?_, fun h => FreeAlgebra.hom_ext (funext fun p => ?_)⟩
  · rintro rfl x
    exact (toCords_homologyBraidAction μ w x).symm
  · have e : FreeAlgebra.ι R p = toCords n μ (homologyCord R p.1.1 p.1.2) := by
      simp [toCords_cord, cord, p.2]
    change ψ (FreeAlgebra.ι R p) = braidAction R n w (FreeAlgebra.ι R p)
    rw [e, h, toCords_homologyBraidAction]

end Checks.CordAction
