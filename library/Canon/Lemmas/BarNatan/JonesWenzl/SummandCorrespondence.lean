/-
Complexes of formal direct sums with the same nonzero summands are isomorphic.
-/
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Isomorphisms from correspondences of nonzero summands

Two complexes of formal direct sums whose summands are listed, without repetition, among the same
objects, the objects missed by either list being zero, are isomorphic when their differentials
have the same entries on these objects.  This serves where a formula omits zero chain objects.

## Main definitions

* `HomologicalComplex.isoOfSummandCorrespondence`: this isomorphism.
-/

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Mat_

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The summands of a zero formal direct sum are zero objects. -/
theorem isZero_summand {M : Mat_ A} (h : IsZero M) (i : M.ι) : IsZero (M.X i) :=
  (IsZero.iff_id_eq_zero _).2 ((Mat_.id_apply_self M i).symm.trans
    (congrFun (congrFun (h.eq_of_src (𝟙 M) 0) i) i))

end CategoryTheory.Mat_

namespace HomologicalComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] {κ : Type*} {c : ComplexShape κ}
variable {K L : HomologicalComplex (Mat_ A) c} {T : κ → Type*} {O : ∀ r, T r → A}

section Matrix

variable (ρ : ∀ r, (K.X r).ι → T r) (σ : ∀ r, (L.X r).ι → T r)
  (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a)) (v : ∀ r b, (L.X r).X b ≅ O r (σ r b))

open Classical in
/-- The matrix between two lists of summands that joins equal objects. -/
noncomputable def correspondenceMat (r : κ) : K.X r ⟶ L.X r := fun a b =>
  if h : ρ r a = σ r b then (u r a).hom ≫ eqToHom (congrArg (O r) h) ≫ (v r b).inv else 0

/-- At two summands listed as one object the matrix is the identification. -/
theorem correspondenceMat_apply {r : κ} {a : (K.X r).ι} {b : (L.X r).ι} (h : ρ r a = σ r b) :
    correspondenceMat ρ σ u v r a b =
      (u r a).hom ≫ eqToHom (congrArg (O r) h) ≫ (v r b).inv := by
  rw [correspondenceMat, dif_pos h]

/-- Elsewhere the matrix is zero. -/
theorem correspondenceMat_apply_of_ne {r : κ} {a : (K.X r).ι} {b : (L.X r).ι}
    (h : ρ r a ≠ σ r b) : correspondenceMat ρ σ u v r a b = 0 := by
  rw [correspondenceMat, dif_neg h]

/-- The two matrices compose to the identity. -/
theorem correspondenceMat_comp (hρ : ∀ r, Function.Injective (ρ r))
    (hσ : ∀ r, Function.Injective (σ r))
    (hL : ∀ r t, (∀ b, σ r b ≠ t) → IsZero (O r t)) (r : κ) :
    correspondenceMat ρ σ u v r ≫ correspondenceMat σ ρ v u r = 𝟙 (K.X r) := by
  classical
  ext a a'
  rw [Mat_.comp_apply]
  by_cases hb : ∃ b, σ r b = ρ r a
  · obtain ⟨b, hb⟩ := hb
    rw [Finset.sum_eq_single b]
    · rw [correspondenceMat_apply ρ σ u v hb.symm]
      by_cases ha : a = a'
      · subst ha
        rw [correspondenceMat_apply σ ρ v u hb, Mat_.id_apply_self]
        simp
      · rw [correspondenceMat_apply_of_ne σ ρ v u fun h => ha (hρ r (hb.symm.trans h)),
          comp_zero, Mat_.id_apply_of_ne _ _ _ ha]
    · intro b' _ hne
      rw [correspondenceMat_apply_of_ne ρ σ u v fun h => hne (hσ r (h.symm.trans hb.symm)),
        zero_comp]
    · simp
  · push Not at hb
    exact ((hL r _ hb).of_iso (u r a)).eq_of_src _ _

end Matrix

/-- **Two complexes with the same nonzero summands are isomorphic**: the summands of both are
listed in `O` injectively, the objects missed by either list are zero, and both differentials
have the entries `D`. -/
noncomputable def isoOfSummandCorrespondence (ρ : ∀ r, (K.X r).ι → T r)
    (σ : ∀ r, (L.X r).ι → T r) (hρ : ∀ r, Function.Injective (ρ r))
    (hσ : ∀ r, Function.Injective (σ r)) (u : ∀ r a, (K.X r).X a ≅ O r (ρ r a))
    (v : ∀ r b, (L.X r).X b ≅ O r (σ r b))
    (hK : ∀ r t, (∀ a, ρ r a ≠ t) → IsZero (O r t))
    (hL : ∀ r t, (∀ b, σ r b ≠ t) → IsZero (O r t))
    (D : ∀ r s t t', O r t ⟶ O s t')
    (hKd : ∀ r s, c.Rel r s → ∀ a a',
      K.d r s a a' ≫ (u s a').hom = (u r a).hom ≫ D r s (ρ r a) (ρ s a'))
    (hLd : ∀ r s, c.Rel r s → ∀ b b',
      L.d r s b b' ≫ (v s b').hom = (v r b).hom ≫ D r s (σ r b) (σ s b')) : K ≅ L :=
  Hom.isoOfComponents
    (fun r => ⟨correspondenceMat ρ σ u v r, correspondenceMat σ ρ v u r,
      correspondenceMat_comp ρ σ u v hρ hσ hL r, correspondenceMat_comp σ ρ v u hσ hρ hK r⟩)
    fun r s hrs => by
      classical
      ext a b'
      change (correspondenceMat ρ σ u v r ≫ L.d r s) a b' =
        (K.d r s ≫ correspondenceMat ρ σ u v s) a b'
      rw [Mat_.comp_apply, Mat_.comp_apply]
      by_cases hb : ∃ b, σ r b = ρ r a
      · obtain ⟨b, hb⟩ := hb
        by_cases ha : ∃ a', ρ s a' = σ s b'
        · obtain ⟨a', ha⟩ := ha
          rw [Finset.sum_eq_single b, Finset.sum_eq_single a']
          · rw [correspondenceMat_apply ρ σ u v hb.symm, correspondenceMat_apply ρ σ u v ha]
            have h1 : L.d r s b b' = (v r b).hom ≫ D r s (σ r b) (σ s b') ≫ (v s b').inv := by
              rw [← Category.assoc, ← hLd r s hrs, Category.assoc, Iso.hom_inv_id,
                Category.comp_id]
            have h2 : ∀ (t₀ : T r) (h₀ : ρ r a = t₀) (t : T s) (h : ρ s a' = t),
                eqToHom (congrArg (O r) h₀) ≫ D r s t₀ t =
                  D r s (ρ r a) (ρ s a') ≫ eqToHom (congrArg (O s) h) := by
              rintro _ rfl _ rfl
              simp
            rw [← Category.assoc (K.d r s a a'), hKd r s hrs, h1]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            exact congrArg ((u r a).hom ≫ ·)
              (by rw [← Category.assoc, h2 _ hb.symm _ ha, Category.assoc])
          · intro a'' _ hne
            rw [correspondenceMat_apply_of_ne ρ σ u v fun h => hne (hρ s (h.trans ha.symm)),
              comp_zero]
          · simp
          · intro b'' _ hne
            rw [correspondenceMat_apply_of_ne ρ σ u v fun h => hne (hσ r (h.symm.trans hb.symm)),
              zero_comp]
          · simp
        · push Not at ha
          exact ((hK s _ ha).of_iso (v s b')).eq_of_tgt _ _
      · push Not at hb
        exact ((hL r _ hb).of_iso (u r a)).eq_of_src _ _

end HomologicalComplex
