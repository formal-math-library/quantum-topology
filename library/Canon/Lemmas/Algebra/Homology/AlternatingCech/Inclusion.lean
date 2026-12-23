import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic

/-!
# Inclusions of the parts of an alternating Čech complex

The part of degree `p` at a subset is a direct summand of the total complex in degree `n`, and
the total complex in that degree is the sum of these summands.

## Main results

* `CategoryTheory.AlternatingCech.incl`: the inclusion.
* `CategoryTheory.AlternatingCech.sum_proj_incl`: the projections followed by the inclusions sum
  to the identity.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] (G : Finset ι ⥤ CochainComplex A ℤ) (U : Finset (Finset ι))

/-- The inclusion of the part of degree `p` at `s`; it has zero components if `s` is not in `U`
or `p + #s ≠ n + 1`. -/
def incl (n : ℤ) (s : Finset ι) (p : ℤ) : (G.obj s).X p ⟶ obj G U n :=
  liftHom n fun t q ↦ if h : s = t ∧ p = q then eqToHom (by rw [h.1, h.2]) else 0

variable {G U}

lemma incl_proj {n : ℤ} {s : Finset ι} {p : ℤ} (hs : s ∈ U) (hp : p + (s.card : ℤ) = n + 1) :
    incl G U n s p ≫ proj G U n s p = 𝟙 _ := by
  rw [incl, liftHom_proj _ hs hp, dif_pos ⟨rfl, rfl⟩]
  rfl

lemma incl_proj_of_ne (n : ℤ) {s t : Finset ι} {p q : ℤ} (h : ¬(s = t ∧ p = q)) :
    incl G U n s p ≫ proj G U n t q = 0 := by
  by_cases h' : t ∈ U ∧ q + (t.card : ℤ) = n + 1
  · rw [incl, liftHom_proj _ h'.1 h'.2, dif_neg h]
  · rw [proj_eq_zero h', comp_zero]

variable (G U) in
lemma sum_proj_incl (n : ℤ) :
    ∑ s ∈ U, proj G U n s (n + 1 - (s.card : ℤ)) ≫ incl G U n s (n + 1 - (s.card : ℤ)) =
      𝟙 (obj G U n) := by
  refine hom_ext fun t ht q hq ↦ ?_
  obtain rfl : q = n + 1 - (t.card : ℤ) := by omega
  rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single t]
  · rw [Category.assoc, incl_proj ht hq, Category.comp_id]
  · intro s _ hst
    rw [Category.assoc, incl_proj_of_ne n (fun h ↦ hst h.1), comp_zero]
  · exact fun h ↦ absurd ht h

end CategoryTheory.AlternatingCech
