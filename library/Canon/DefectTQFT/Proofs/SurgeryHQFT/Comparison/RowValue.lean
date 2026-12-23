/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowExcursion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowRimTrace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTrace

/-!
# The traces of the word of an open book summed over the rim

When every component of a closed braid has labels of degree one and of the inverse of its own
degree on the halves of its slits, the traces of postcomposition by the morphism of the word of the
open book, summed over the labels of the rim, are the fifth power of the dimension of the neutral
component times the invariant of the braid coloured by the inductions of the products of the two
labels.

## Main results

* `DefectTQFT.SurgeryHQFT.wordLetters_dualRow_slotRow`: the slits of a row that the word keeps.
* `DefectTQFT.SurgeryHQFT.sum_trace_rightComp_bookWord`: the sum over the rim.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CategoryTheory.PivotalCategoryB (scalarDim)
open StateSum.Graded (IsLabelFamily Covers)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord)
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- The slits of a row that a word of crossings keeps are kept by the word of the open book. -/
theorem wordLetters_dualRow_slotRow {G : Type w'} [Group G] {J : Type*} {deg : J → G} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {t : Fin m → G} {d : Component w → G} {hi lo : Component w → J}
    (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹)
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    wordLetters deg (bookWord w) (dualRow hi lo (slotRow w t)) = dualRow hi lo (slotRow w t) := by
  have h := wordLetters_dualRow hi lo hd w (slotRow w t)
  rw [ht] at h
  rw [wordLetters_bookWord, h]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {J : Type*} {deg : J → G} {S : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) ((S j)ᘁ : C)) (hγ : γ.IsGFusion k) (hS : IsLabelFamily k γ deg S)

include hγ in
/-- **The word of an open book summed over the rim.**  With the labels `σ` on the halves of the
slits, `i` of degree one on the lower and `j` of the degree inverse to that of the component on
the upper ones, the traces of postcomposition by the morphism of the word of the book, weighted
by the dimensions of the labels of the rim, add up to `D ^ 5` times the trace of the braid
coloured by the inductions of the products of the two labels. -/
theorem sum_trace_rightComp_bookWord {m : ℕ} {w : List (Fin (m - 1) × Bool)} {t : Fin m → G}
    {d : Component w → G} (ht : wordRow d w (slotRow w t) = slotRow w t)
    (i : Component w → Fin (n 1)) (j : ∀ c, Fin (n (d c)⁻¹)) (σ : Component w × Bool → J)
    (hdeg : ∀ c, deg (σ (c, false)) = 1) (hdeg' : ∀ c, deg (σ (c, true)) = (d c)⁻¹)
    (hσ : ∀ c, S (σ (c, false)) = R 1 (i c)) (hσ' : ∀ c, S (σ (c, true)) = R (d c)⁻¹ (j c))
    (hV : ∀ c, (Crossing.structure' an cr).grading.component (d c)
      (induced (hR 1) (R 1 (i c) ⊗ ((R (d c)⁻¹ (j c))ᘁ : C))))
    {ts : List (G × J × J)} (hts : ts = List.ofFn fun l =>
      ((t l)⁻¹, σ (Component.mk w l, true), σ (Component.mk w l, false)))
    (hw : wordLetters deg (bookWord w) ts = ts)
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * (ts.map (slotDegree deg)).reverse.prod * ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p a, a ∈ col p ↔ deg a = e p) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
        LinearMap.trace k _ (Linear.rightComp k (S (r 0))
          ((wordMap deg hR D hS.mem (bookWord w) ts ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
            eqToHom (congrArg (fun q => slotsObj S (fun a => ((S a)ᘁ : C)) R q
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hw)) ▷
            (((S (r 2))ᘁ : C) ⊗ ((S (r 1))ᘁ : C)))) =
      (∑ a, scalarDim k (R 1 a) ^ 2) ^ 5 *
        colouredBraidTrace (Crossing.structure' an cr) w t d
          (fun c => induced (hR 1) (R 1 (i c) ⊗ ((R (d c)⁻¹ (j c))ᘁ : C))) hV ht := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  let hi : Component w → J := fun c => σ (c, true)
  let lo : Component w → J := fun c => σ (c, false)
  have hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹ := fun c => by
    simp [hi, lo, hdeg, hdeg']
  obtain rfl : ts = dualRow hi lo (slotRow w t) := by
    rw [hts, dualRow, slotRow, List.map_ofFn]
    rfl
  have hVV : (fun c => induced (hR 1) (R 1 (i c) ⊗ ((R (d c)⁻¹ (j c))ᘁ : C))) =
      slitColour hR S (fun a => ((S a)ᘁ : C)) hi lo :=
    funext fun c => congrArg (fun p : C × C => induced (hR 1) (p.1 ⊗ ((p.2)ᘁ : C)))
      (Prod.ext (hσ c).symm (hσ' c).symm : (R 1 (i c), R (d c)⁻¹ (j c)) = (S (lo c), S (hi c)))
  have key : ∀ (V : Component w → γ.GCentre)
      (hV' : ∀ c, (Crossing.structure' an cr).grading.component (d c) (V c)),
      slitColour hR S (fun a => ((S a)ᘁ : C)) hi lo = V →
      PivotalCategoryB.scalarTrace k
          (wordMap deg hR D hS.mem (bookWord w) (dualRow hi lo (slotRow w t)) (𝟙_ C) ≫
            eqToHom (congrArg (fun q => slotsObj S (fun a => ((S a)ᘁ : C)) R q (𝟙_ C)) hw)) =
        colouredBraidTrace (Crossing.structure' an cr) w t d V hV' ht := by
    rintro _ hV' rfl
    have hfix := (wordLetters_bookWord deg w _).symm.trans hw
    rw [wordMap_bookWord deg hR D hS.mem w (dualRow hi lo (slotRow w t)) (𝟙_ C) hw]
    exact scalarTrace_wordMap_eq_colouredBraidTrace hR an cr D hS.mem hγ w t hi lo hd hV' ht hfix
  rw [sum_trace_rightComp_wordMap D hR hγ hS (hR 1) (bookWord w) _ hw e hcov he col hcol]
  exact congrArg (_ * ·) (key _ hV hVV.symm)

end DefectTQFT.SurgeryHQFT

end
