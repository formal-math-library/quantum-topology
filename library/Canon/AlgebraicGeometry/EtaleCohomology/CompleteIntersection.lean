import Canon.AlgebraicGeometry.Projective.Lefschetz
import Canon.AlgebraicGeometry.EtaleCohomology.Zeta
import Canon.AlgebraicGeometry.EtaleCohomology.Specialization

open Finset
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [LinearOrder ι]

/-- The multilinear form `f_P : V^ι → R` attached to a bilinear form `Φ` and a perfect matching
`P` of `ι` (given as the fixed-point-free involution exchanging the two elements of each block):
`f_P(v) = ∏_{i < P i} Φ(v_i, v_{P i})`, the product over the blocks `{a, b}`, `a < b`, of
`Φ(v_a, v_b)`. For `Φ` nondegenerate alternating it is an `Sp(Φ)`-invariant element of
`Hom(V^{⊗2k}, R)`. For `ι` empty it is the constant `1`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 181.
See more: Lehrer, Zhang, The Brauer category and invariant theory, arXiv:1207.5889, Theorem 4.1,
equation (4.1), and Corollary 4.2.
Catalogue: nt-con-sp-invariant-multilinear-form-f-p-attached-to-a-perfect-matc. -/
def matchingForm (Φ : BilinForm R M) (P : ι → ι) (hP : Function.Involutive P)
    (hfix : ∀ i, P i ≠ i) : MultilinearMap R (fun _ : ι => M) R where
  toFun v := ∏ i ∈ univ.filter (fun i => i < P i), Φ (v i) (v (P i))
  map_update_add' v j x y := by
    have hmem : min j (P j) ∈ univ.filter (fun i => i < P i) := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases le_total j (P j) with h | h
      · rw [min_eq_left h]; exact lt_of_le_of_ne h (hfix j).symm
      · rw [min_eq_right h, hP j]; exact lt_of_le_of_ne h (hfix j)
    have h₀ : min j (P j) = j ∨ P (min j (P j)) = j := by
      rcases le_total j (P j) with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (by rw [min_eq_right h, hP j])
    have hrest : ∀ z, ∀ i ∈ (univ.filter fun i => i < P i).erase (min j (P j)),
        Φ (Function.update v j z i) (Function.update v j z (P i)) = Φ (v i) (v (P i)) := by
      intro z i hi
      obtain ⟨hne, hi⟩ := mem_erase.1 hi
      have hi' : i < P i := (mem_filter.1 hi).2
      have hij : i ≠ j := by
        rintro rfl; exact hne (min_eq_left hi'.le).symm
      have hPij : P i ≠ j := by
        rintro rfl; apply hne; rw [hP i, min_eq_right hi'.le]
      rw [Function.update_of_ne hij, Function.update_of_ne hPij]
    rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem,
      prod_congr rfl (hrest (x + y)), prod_congr rfl (hrest x), prod_congr rfl (hrest y),
      ← add_mul]
    congr 1
    simp only [Function.update_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h2.trans h1.symm) (hfix _)
    · simp only [map_add, LinearMap.add_apply]
    · simp only [map_add]
    · exact (h₀.elim h1 h2).elim
  map_update_smul' v j c x := by
    have hmem : min j (P j) ∈ univ.filter (fun i => i < P i) := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases le_total j (P j) with h | h
      · rw [min_eq_left h]; exact lt_of_le_of_ne h (hfix j).symm
      · rw [min_eq_right h, hP j]; exact lt_of_le_of_ne h (hfix j)
    have h₀ : min j (P j) = j ∨ P (min j (P j)) = j := by
      rcases le_total j (P j) with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (by rw [min_eq_right h, hP j])
    have hrest : ∀ z, ∀ i ∈ (univ.filter fun i => i < P i).erase (min j (P j)),
        Φ (Function.update v j z i) (Function.update v j z (P i)) = Φ (v i) (v (P i)) := by
      intro z i hi
      obtain ⟨hne, hi⟩ := mem_erase.1 hi
      have hi' : i < P i := (mem_filter.1 hi).2
      have hij : i ≠ j := by
        rintro rfl; exact hne (min_eq_left hi'.le).symm
      have hPij : P i ≠ j := by
        rintro rfl; apply hne; rw [hP i, min_eq_right hi'.le]
      rw [Function.update_of_ne hij, Function.update_of_ne hPij]
    rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem,
      prod_congr rfl (hrest (c • x)), prod_congr rfl (hrest x), smul_eq_mul, ← mul_assoc]
    congr 1
    simp only [Function.update_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h2.trans h1.symm) (hfix _)
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · simp only [map_smul, smul_eq_mul]
    · exact (h₀.elim h1 h2).elim

end LinearMap.BilinForm
