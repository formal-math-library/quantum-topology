/-
The alternating Čech complex on one index.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Mathlib.Data.Finset.Card

/-!
# The alternating Čech complex on one index

On a single index the only non-empty subset is the whole set, so the alternating Čech complex of
the diagram of a complex is the value there, applied termwise: the pushforward from one affine
chart needs no resolution.

## Main results

* `CategoryTheory.AlternatingCech.totalOnUniqueIso`
-/

universe w v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] [Fintype ι] [Unique ι]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]

omit [LinearOrder ι] [Fintype ι] in
theorem eq_univ_of_nonempty {s : Finset ι} (h : s.Nonempty) : s = {default} := by
  obtain ⟨x, hx⟩ := h
  ext y
  simp [Subsingleton.elim y default, Subsingleton.elim default x, hx]

omit [LinearOrder ι] in
theorem mem_nonemptyFamily_default : ({default} : Finset ι) ∈ nonemptyFamily ι := by simp

variable (G : Finset ι ⥤ CochainComplex A ℤ)

/-- The component at the only non-empty subset. -/
def uniqueProjIso (n : ℤ) : obj G (nonemptyFamily ι) n ≅ (G.obj {default}).X n where
  hom := proj G (nonemptyFamily ι) n {default} n
  inv := liftHom n fun s p =>
    if h : s = {default} ∧ p = n then
      ((eqToHom (congrArg G.obj h.1.symm)).f n) ≫ ((G.obj s).XIsoOfEq h.2.symm).hom
    else 0
  hom_inv_id := hom_ext fun s hs p hp => by
    obtain rfl : s = {default} := eq_univ_of_nonempty (by simpa using hs)
    obtain rfl : p = n := by simpa using hp
    rw [Category.assoc, liftHom_proj _ hs hp, dif_pos ⟨rfl, rfl⟩, Category.id_comp]
    simp
  inv_hom_id := by
    rw [liftHom_proj _ mem_nonemptyFamily_default (by simp), dif_pos ⟨rfl, rfl⟩]
    simp

/-- The Čech complex of a system on one index is its value at it. -/
def totalUniqueIso : (cech ι A).obj G ≅ G.obj {default} :=
  HomologicalComplex.Hom.isoOfComponents (uniqueProjIso G) fun n m h => by
    obtain rfl : n + 1 = m := h
    show proj G (nonemptyFamily ι) n {default} n ≫ (G.obj {default}).d n (n + 1) =
      d G (nonemptyFamily ι) n (n + 1) ≫ proj G (nonemptyFamily ι) (n + 1) {default} (n + 1)
    rw [d_proj (isUpperFamily_nonemptyFamily ι), dComp, Finset.sum_singleton,
      proj_eq_zero_of_notMem (s := ({default} : Finset ι).erase default) n (n + 1) (by simp),
      zero_comp, smul_zero, zero_add, show levelSign ({default} : Finset ι) = 1 by simp [levelSign],
      one_smul, add_sub_cancel_right]

variable {E : Type u'} [Category.{v'} E] [Preadditive E] (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive]

/-- **On one index the Čech complex of a complex of diagrams is the value, applied termwise.** -/
def totalOnUniqueIso :
    totalOn Φ (isUpperFamily_nonemptyFamily ι) ≅
      (Φ ⋙ (evaluation _ A).obj {default}).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun K => totalUniqueIso ((system Φ).obj K)) fun {K L} f =>
    HomologicalComplex.hom_ext _ _ fun n => mapObj_proj ((system Φ).map f) n {default} n

end CategoryTheory.AlternatingCech

end
