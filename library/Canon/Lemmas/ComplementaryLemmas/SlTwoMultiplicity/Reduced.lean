import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Word
import Canon.RingTheory.NilHecke.Faithful

/-!
# Products of crossings along reduced words

In the nil affine Hecke algebra the product of the crossings along a reduced word depends only on
the permutation, and the product along a word that is not reduced is zero.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {n : ℕ}

/-- The square of a crossing is zero. -/
theorem T_mul_self (j : Fin n) :
    NilAffineHecke.T k (n + 1) j * NilAffineHecke.T k (n + 1) j = 0 := by
  have := NilAffineHecke.hull_rel k (n + 1) (Rel.quad (n := n + 1) j fun _ => ())
  simp only [NilAffineHecke.T, dif_pos (show (j : ℕ) < n + 1 - 1 from j.2)]
  simpa [Hull.gen, evalMul] using this

/-- Crossings far from each other commute. -/
theorem T_mul_T_comm (i j : Fin n) (h : (i : ℕ) + 1 < j) :
    NilAffineHecke.T k (n + 1) i * NilAffineHecke.T k (n + 1) j =
      NilAffineHecke.T k (n + 1) j * NilAffineHecke.T k (n + 1) i := by
  have := NilAffineHecke.hull_rel k (n + 1) (Rel.far (n := n + 1) i j (fun _ => ()) (Or.inl h))
  simp only [NilAffineHecke.T, dif_pos (show (i : ℕ) < n + 1 - 1 from i.2),
    dif_pos (show (j : ℕ) < n + 1 - 1 from j.2)]
  simpa [Hull.gen] using this

/-- The braid relation of neighbouring crossings. -/
theorem T_braid (i j : Fin n) (h : (j : ℕ) = i + 1) :
    NilAffineHecke.T k (n + 1) i * NilAffineHecke.T k (n + 1) j * NilAffineHecke.T k (n + 1) i =
      NilAffineHecke.T k (n + 1) j * NilAffineHecke.T k (n + 1) i *
        NilAffineHecke.T k (n + 1) j := by
  have := NilAffineHecke.hull_rel k (n + 1) (Rel.braid (n := n + 1) i j (fun _ => ()) h)
  simp only [NilAffineHecke.T, dif_pos (show (i : ℕ) < n + 1 - 1 from i.2),
    dif_pos (show (j : ℕ) < n + 1 - 1 from j.2)]
  refine (sub_eq_zero.1 ?_).symm
  simpa [Hull.gen, braidRHS] using this

/-- The product of the crossings along a reduced word is the element of its permutation. -/
theorem prod_eq_permT (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length) :
    (l.map fun j : Fin n => NilAffineHecke.T k (n + 1) j).prod =
      permT k (n + 1) (l.map (Perm.coxeterGen n)).prod := by
  obtain ⟨l', h₁, h₂, h₃⟩ := reducedWord_spec n (l.map (Perm.coxeterGen n)).prod
  rw [permT, h₁, List.map_map]
  exact NilHeckeAlgebra.wordProd_eq_of_reduced (fun j : Fin n => NilAffineHecke.T k (n + 1) j)
    (T_mul_T_comm k) (T_braid k) l.length l l' rfl (h₃.trans hl) hl h₂.symm

/-- The product of the crossings along a word that is not reduced is zero. -/
theorem prod_eq_zero (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod ≠ l.length) :
    (l.map fun j : Fin n => NilAffineHecke.T k (n + 1) j).prod = 0 :=
  NilHeckeAlgebra.wordProd_eq_zero (fun j : Fin n => NilAffineHecke.T k (n + 1) j) (T_mul_self k)
    (T_mul_T_comm k) (T_braid k) l hl

/-- The element of a permutation is the product of the crossings along the reduced word that the
library has chosen for it. -/
theorem permT_eq_prod (w : Perm (Fin (n + 1))) : permT k (n + 1) w =
    ((Perm.reducedWord n w).map fun j : Fin n => NilAffineHecke.T k (n + 1) j).prod := by
  have h := Schubert.hWordSpec n w
  rw [prod_eq_permT k _ (by rw [h.2, Schubert.length_reducedWord]), h.2]

/-- The product of the elements of two permutations is the element of their product if the lengths
add up, and zero otherwise. -/
theorem permT_mul (v w : Perm (Fin (n + 1))) : permT k (n + 1) v * permT k (n + 1) w =
    if Perm.coxeterLength n (v * w) = Perm.coxeterLength n v + Perm.coxeterLength n w then
      permT k (n + 1) (v * w) else 0 := by
  have hv := Schubert.hWordSpec n v
  have hw := Schubert.hWordSpec n w
  have h : ((Perm.reducedWord n v ++ Perm.reducedWord n w).map (Perm.coxeterGen n)).prod =
      v * w := by rw [List.map_append, List.prod_append, hv.2, hw.2]
  rw [permT_eq_prod, permT_eq_prod k w, ← List.prod_append, ← List.map_append,
    ← Schubert.length_reducedWord n v, ← Schubert.length_reducedWord n w, ← List.length_append]
  split_ifs with hl
  · rw [prod_eq_permT k _ (by rw [h, hl]), h]
  · exact prod_eq_zero k _ (by rwa [h])

end ComplementaryLemmas.SlTwoMultiplicity
