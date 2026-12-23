/-
Tests for the gradings of the Kac–Moody 2-categories.
-/
import Canon.KacMoody.Grading
import Canon.KacMoody.TwoCategory.Sanity
import Canon.Bicategory.Graded.Sanity
import Canon.Lemmas.Bicategory.ShiftedTranslated

/-!
# Tests for the gradings of the Kac–Moody 2-categories

The degrees of the generating 2-morphisms of `KacMoody.A` and `KacMoody.U`, with their exact
values for `sl₂`; the degrees of the entries of the maps `ρ_{i,λ}` and `σ_ij` of `KacMoody.A` and
of the entries of their inverses; the grading of `KacMoody.A` for the matrix `Q` of Rouquier
over his ring `k•`; the shifted 1-morphisms of `KacMoody.U` formed with the grading, whose
2-morphisms `x{t} ⟶ y{t'}` are those of degree `t - t'` and make up all 2-morphisms `x ⟶ y`
as `t` varies, with the braid relation from `E_iii{t}` to `E_iii{t + 3 i·i}` as an example.
-/

namespace KacMoody.Sanity

universe u v w

open CategoryTheory PresentedBicategory Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `A`, a dot on `E_i` has degree `2 d_i`. -/
theorem A_dot_mem_deg (i : I) (lam : X) :
    A.dot k α h Q i lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ (2 * (C.d i : ℤ)) := by
  rw [A.dot_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [] i [])

/-- In `A`, a crossing of `E_i` and `E_j` has degree `-d_i a_ij`. -/
theorem A_cross_mem_deg (i j : I) (lam : X) :
    A.cross k α h Q i j lam ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ (-((C.d i : ℤ) * C.cartan i j)) := by
  rw [A.cross_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h (invDeg C h) lam [] i j [])

/-- In `A`, the unit `η_{i,λ}` has degree `d_i (1 + ⟨h_i, λ⟩)`. -/
theorem A_unit_mem_deg (i : I) (lam : X) :
    A.unit k α h Q i lam ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) := by
  rw [A.unit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h (invDeg C h) lam [] i [])

/-- In `A`, the counit `ε_{i,λ}` has degree `d_i (1 - ⟨h_i, λ⟩)`. -/
theorem A_counit_mem_deg (i : I) (lam : X) :
    A.counit k α h Q i lam ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) := by
  rw [A.counit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h (invDeg C h) lam [] i [])

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, a dot on `E_i` has degree `i · i = 2 d_i`. -/
theorem U_dot_mem_deg (i : I) (lam : X) :
    U.dot k α h Q c i lam ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (2 * (C.d i : ℤ)) := by
  rw [U.dot_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [])

/-- In `U`, a crossing of `E_i` and `E_j` has degree `-(i · j) = -d_i a_ij`. -/
theorem U_cross_mem_deg (i j : I) (lam : X) :
    U.cross k α h Q c i j lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (-((C.d i : ℤ) * C.cartan i j)) := by
  rw [U.cross_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h (leftDeg C h) lam [] i j [])

/-- In `U`, the cup `η_{i,λ}` has degree `d_i (1 + ⟨h_i, λ⟩)`. -/
theorem U_unit_mem_deg (i : I) (lam : X) :
    U.unit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) := by
  rw [U.unit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])

/-- In `U`, the cap `ε_{i,λ}` has degree `d_i (1 - ⟨h_i, λ⟩)`. -/
theorem U_counit_mem_deg (i : I) (lam : X) :
    U.counit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) := by
  rw [U.counit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])

/-- In `U`, the cup `η'_{i,λ}` has degree `d_i (1 - ⟨h_i, λ⟩)`. -/
theorem U_lunit_mem_deg (i : I) (lam : X) :
    U.lunit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 - h i lam)) := by
  rw [U.lunit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_lunit_mem_homogeneousPart lam [] i [])

/-- In `U`, the cap `ε'_{i,λ}` has degree `d_i (1 + ⟨h_i, λ⟩)`. -/
theorem U_lcounit_mem_deg (i : I) (lam : X) :
    U.lcounit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) := by
  rw [U.lcounit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_lcounit_mem_homogeneousPart lam [] i [])

/-! ### Powers of the dot, crossings of equal and of distant colours, bubbles -/

/-- In `A`, the `n`-th power of the dot on `E_i` has degree `2 n d_i`. -/
theorem A_dot_pow_mem_deg (i : I) (lam : X) (n : ℕ) :
    End.asHom (End.of (A.dot k α h Q i lam) ^ n) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ (n * (2 * (C.d i : ℤ))) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (A.grading k α h Q C hα hQ0 hQ).id_mem _
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    exact (A.grading k α h Q C hα hQ0 hQ).comp_mem ih (A_dot_mem_deg k α h Q C hα hQ0 hQ i lam)

/-- In `A`, a crossing of two strands of the same colour `i` has degree `-2 d_i`. -/
theorem A_cross_self_mem_deg (i : I) (lam : X) :
    A.cross k α h Q i i lam ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ (-(2 * (C.d i : ℤ))) := by
  have h1 := A_cross_mem_deg k α h Q C hα hQ0 hQ i i lam
  rwa [C.cartan_diag, mul_comm] at h1

/-- In `A`, a crossing of strands of distant colours, `a_ij = 0`, has degree `0`. -/
theorem A_cross_mem_deg_zero (i j : I) (lam : X) (hij : C.cartan i j = 0) :
    A.cross k α h Q i j lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ 0 := by
  have h1 := A_cross_mem_deg k α h Q C hα hQ0 hQ i j lam
  rwa [hij, mul_zero, neg_zero] at h1

/-- In `A`, the unit `η_{i,λ}` has degree `0` when `⟨h_i, λ⟩ = -1`, and the counit `ε_{i,λ}` has
degree `0` when `⟨h_i, λ⟩ = 1`. -/
theorem A_unit_counit_mem_deg_zero (i : I) (lam : X) :
    (h i lam = -1 → A.unit k α h Q i lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ 0) ∧
      (h i lam = 1 → A.counit k α h Q i lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ 0) := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have h1 := A_unit_mem_deg k α h Q C hα hQ0 hQ i lam
    rwa [hl, add_neg_cancel, mul_zero] at h1
  · have h1 := A_counit_mem_deg k α h Q C hα hQ0 hQ i lam
    rwa [hl, sub_self, mul_zero] at h1

/-- In `U`, the bubble without dots made of the cup `η'_{i,λ}` followed by the cap `ε_{i,λ}`, an
endomorphism of the identity `1_λ`, has degree `2 d_i (1 - ⟨h_i, λ⟩)`. -/
theorem U_lunit_comp_counit_mem_deg (i : I) (lam : X) :
    U.lunit k α h Q c i lam ≫ U.counit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (2 * ((C.d i : ℤ) * (1 - h i lam))) := by
  rw [two_mul]
  exact (U.grading k α h Q c C hα hQ0 hQ).comp_mem
    (U_lunit_mem_deg k α h Q c C hα hQ0 hQ i lam) (U_counit_mem_deg k α h Q c C hα hQ0 hQ i lam)

/-- In `U`, the bubble without dots made of the cup `η_{i,λ}` followed by the cap `ε'_{i,λ}`, an
endomorphism of the identity `1_λ`, has degree `2 d_i (1 + ⟨h_i, λ⟩)`. -/
theorem U_unit_comp_lcounit_mem_deg (i : I) (lam : X) :
    U.unit k α h Q c i lam ≫ U.lcounit k α h Q c i lam ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (2 * ((C.d i : ℤ) * (1 + h i lam))) := by
  rw [two_mul]
  exact (U.grading k α h Q c C hα hQ0 hQ).comp_mem
    (U_unit_mem_deg k α h Q c C hα hQ0 hQ i lam) (U_lcounit_mem_deg k α h Q c C hα hQ0 hQ i lam)

/-! ### The degree of the dot is determined: `sl₂` -/

/-- The Cartan datum of `sl₂`: one index, Cartan matrix `(2)`, symmetrizer `1`. -/
def sl2Datum : QuantumGroup.CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j hij => absurd (Subsingleton.elim i j) hij
  d_pos := fun _ => Nat.one_pos
  symm := fun _ _ => rfl

/-- A nonzero 2-morphism is homogeneous of at most one degree. -/
theorem eq_of_mem_deg_of_mem_deg {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    (G : Grading B) {a b : B} {f g : a ⟶ b} {η : f ⟶ g} (hη : η ≠ 0) {m n : ℤ}
    (hm : η ∈ G.deg f g m) (hn : η ∈ G.deg f g n) : m = n := by
  by_contra hne
  exact hη (AddSubgroup.disjoint_def.1
    ((G.isInternal f g).addSubgroup_iSupIndep.pairwiseDisjoint hne) hm hn)

/-- In `A` for `sl₂` over the rational numbers, with weights `ℤ`, simple root `2` and simple
coroot the identity, the dot on `E 1_{-1}` is homogeneous of degree `n` exactly for `n = 2`: it
has degree `2` and no other degree. -/
theorem A_dot_mem_deg_iff (n : ℤ) :
    A.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1) ∈
      (A.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 2 := by
  have h2 := A_dot_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1)
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => A_dot_ne_smul_id 0 ?_) hn h2, ?_⟩
  · rw [h0, zero_smul]
  · rintro rfl
    exact h2

/-- In `U` for `sl₂` over the rational numbers, with bubble parameters `1`, the dot on
`E 1_{-1}` is homogeneous of degree `n` exactly for `n = 2`. -/
theorem U_dot_mem_deg_iff (n : ℤ) :
    U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () (-1) ∈
      (U.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 2 := by
  have h2 := U_dot_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1)
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => U_dot_ne_smul_id 0 ?_) hn h2, ?_⟩
  · rw [h0, zero_smul]
  · rintro rfl
    exact h2

/-! ### The shifts of the maps `ρ_{i,λ}` and `σ_ij` -/

/-- In `A`, the sideways crossing `σ_ij` has degree `0`, for all colours and all weights. -/
theorem A_sideways_mem_deg (i j : I) (lam : X) :
    A_sideways k α h Q i j lam ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _ 0 := by
  have h1 : A_sideways k α h Q i j lam = sideways i j lam := rfl
  rw [h1, sideways_eq_cell]
  exact mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (invDeg C h) hα (lam + α j) i j)

/-- In `A`, the entry `x^m ; ε` of the map `ρ_{i,μ}`, the counit `ε_{i,μ}` preceded by `m` dots
on the strand `E_i`, has degree `d_i (1 - ⟨h_i, μ⟩ + 2 m)`. -/
theorem A_dot_pow_comp_counit_mem_deg (i : I) (lam : X) (m : ℕ) :
    A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ◁
        (End.of (A.dot k α h Q i lam) ^ m) ≫ A.counit k α h Q i (lam + α i) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i) + 2 * m)) := by
  have h1 := (A.grading k α h Q C hα hQ0 hQ).comp_mem
    ((A.grading k α h Q C hα hQ0 hQ).whiskerLeft_mem
      (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
      (A_dot_pow_mem_deg k α h Q C hα hQ0 hQ i lam m))
    (A_counit_mem_deg k α h Q C hα hQ0 hQ i (lam + α i))
  have h2 : (m : ℤ) * (2 * (C.d i : ℤ)) + (C.d i : ℤ) * (1 - h i (lam + α i)) =
      (C.d i : ℤ) * (1 - h i (lam + α i) + 2 * m) := by ring
  rw [h2] at h1
  exact h1

section InverseEntries

variable {k} {α} {h}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the class of
the generator `φ_n` is dual to the entries `x^m ; ε` of `ρ_{i,μ}`, `μ = λ + α_i`. -/
theorem phi_comp_dot_pow_comp_counit (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) (m n : Fin (h i (lam + α i)).toNat) :
    (cell _ _ (phi k h (lam + α i) i n) (id (phi_mem_cells h (lam + α i) i n)) :
        𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
          (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶
          Presented.F i lam ≫ Presented.E i lam) ≫
        Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (m : ℕ)) ≫
          Presented.counit i lam = if m = n then 𝟙 _ else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    have hmem : phi k h (lam + α i) i m *
        gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
        gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, rfl, rfl, rfl⟩)))))))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
      id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
  · rw [if_neg hmn]
    have hmem : phi k h (lam + α i) i n *
        gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
        gen k α (lam + α i) [] (Gen.counit i) [] ∈ invRel k α h (lam + α i) [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the class of
the generator `χ_n` is dual to the entries `η ; x^m` of `ρ_{i,λ}`. -/
theorem unit_comp_dot_pow_comp_chi (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) (m n : Fin (-h i lam).toNat) :
    Presented.unit i lam ≫ (End.of (Presented.dot i lam) ^ (m : ℕ)) ▷ Presented.F i lam ≫
        (cell _ _ (chi k h lam i n) (id (chi_mem_cells h lam i n)) :
          (Presented.E i lam ≫ Presented.F i lam : (PresentedBicategory.mk lam :
            PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
              (Gen.cod (invCod h)) R) ⟶ PresentedBicategory.mk lam) ⟶ 𝟙 _) =
      if m = n then 𝟙 _ else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    have hmem : gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h lam i m - 1 ∈
        invRel k α h lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, m, rfl, rfl, rfl⟩))))))))))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
  · rw [if_neg hmn]
    have hmem : gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h lam i n ∈
        invRel k α h lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

end InverseEntries

/-- In `A`, at a weight `μ = λ + α_i` the entries `φ_n` (`n < ⟨h_i, μ⟩`) of the inverse of
`ρ_{i,μ}` have the opposite degrees `-d_i (1 - ⟨h_i, μ⟩ + 2 n)` of the entries `x^n ; ε` of
`ρ_{i,μ}`, to which they are dual: `φ_n ; x^m ; ε` is the identity of `1_μ` when `m = n` and
zero when `m ≠ n`. So in the graded 2-category `E_i F_i 1_μ` contains the copies of `1_μ`
shifted by `d_i (1 - ⟨h_i, μ⟩ + 2 n)`, `n < ⟨h_i, μ⟩`: the summands of the target of
`ρ_{i,μ}`. -/
theorem A_exists_mem_deg_comp_dot_pow_comp_counit_eq_ite (i : I) (lam : X) :
    ∃ φ : Fin (h i (lam + α i)).toNat →
        (𝟙 (A.obj k α h Q (lam + α i)) ⟶
          A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ≫
            A.E k α h Q i lam (lam + α i) rfl),
      (∀ n : Fin (h i (lam + α i)).toNat, φ n ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _
        (-((C.d i : ℤ) * (1 - h i (lam + α i) + 2 * (n : ℕ))))) ∧
      ∀ m n : Fin (h i (lam + α i)).toNat,
        φ n ≫ A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ◁
            (End.of (A.dot k α h Q i lam) ^ (m : ℕ)) ≫ A.counit k α h Q i (lam + α i) =
          if m = n then 𝟙 _ else 0 := by
  refine ⟨fun n => cell _ _ (phi k h (lam + α i) i n)
    (id (phi_mem_cells h (lam + α i) i n)), fun n => ?_, fun m n => ?_⟩
  · have h1 : -((C.d i : ℤ) * (1 - h i (lam + α i) + 2 * (n : ℕ))) =
        (C.d i : ℤ) * (h i (lam + α i) - 1 - 2 * (n : ℕ)) := by ring
    rw [h1]
    exact mk_mem_grading_deg _ _ _ (phi_mem_homogeneousPart (lam + α i) i n)
  · exact phi_comp_dot_pow_comp_counit (fun _ _ _ => Set.subset_union_right) i lam m n

/-- In `A`, the entry `η ; x^m` of the map `ρ_{i,λ}`, the unit `η_{i,λ}` followed by `m` dots
on the strand `E_i`, has degree `d_i (1 + ⟨h_i, λ⟩ + 2 m)`. -/
theorem A_unit_comp_dot_pow_mem_deg (i : I) (lam : X) (m : ℕ) :
    A.unit k α h Q i lam ≫ (End.of (A.dot k α h Q i lam) ^ m) ▷
        A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam + 2 * m)) := by
  have h1 := (A.grading k α h Q C hα hQ0 hQ).comp_mem
    (A_unit_mem_deg k α h Q C hα hQ0 hQ i lam)
    ((A.grading k α h Q C hα hQ0 hQ).whiskerRight_mem
      (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
      (A_dot_pow_mem_deg k α h Q C hα hQ0 hQ i lam m))
  have h2 : (C.d i : ℤ) * (1 + h i lam) + (m : ℤ) * (2 * (C.d i : ℤ)) =
      (C.d i : ℤ) * (1 + h i lam + 2 * m) := by ring
  rw [h2] at h1
  exact h1

/-- In `A`, at a weight `λ` the entries `χ_n` (`n < -⟨h_i, λ⟩`) of the inverse of `ρ_{i,λ}`
have the opposite degrees `-d_i (1 + ⟨h_i, λ⟩ + 2 n)` of the entries `η ; x^n` of `ρ_{i,λ}`, to
which they are dual: `η ; x^m ; χ_n` is the identity of `1_λ` when `m = n` and zero when
`m ≠ n`. So in the graded 2-category `F_i E_i 1_λ` contains the copies of `1_λ` shifted by
`-d_i (1 + ⟨h_i, λ⟩ + 2 n)`, `n < -⟨h_i, λ⟩`: the summands of the source of `ρ_{i,λ}`. -/
theorem A_exists_mem_deg_unit_comp_dot_pow_comp_eq_ite (i : I) (lam : X) :
    ∃ χ : Fin (-h i lam).toNat →
        (A.E k α h Q i lam (lam + α i) rfl ≫
          A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ⟶
            𝟙 (A.obj k α h Q lam)),
      (∀ n : Fin (-h i lam).toNat, χ n ∈ (A.grading k α h Q C hα hQ0 hQ).deg _ _
        (-((C.d i : ℤ) * (1 + h i lam + 2 * (n : ℕ))))) ∧
      ∀ m n : Fin (-h i lam).toNat,
        A.unit k α h Q i lam ≫ (End.of (A.dot k α h Q i lam) ^ (m : ℕ)) ▷
            A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) ≫ χ n =
          if m = n then 𝟙 _ else 0 := by
  refine ⟨fun n => cell _ _ (chi k h lam i n) (id (chi_mem_cells h lam i n)), fun n => ?_,
    fun m n => ?_⟩
  · exact mk_mem_grading_deg _ _ _ (chi_mem_homogeneousPart lam i n)
  · exact unit_comp_dot_pow_comp_chi (fun _ _ _ => Set.subset_union_right) i lam m n

/-- In `A` for `sl₂` over the rational numbers, the counit `ε` at the weight `1`, where
`⟨h, 1⟩ = 1`, is homogeneous of degree `n` exactly for `n = 0`: the copy of `1_1` in `E F 1_1`
that `ρ` splits off is not shifted. -/
theorem A_counit_mem_deg_iff (n : ℤ) :
    A.counit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () 1 ∈
      (A.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 0 := by
  have h2 := A_counit_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () 1
  have h3 : ((sl2Datum.d () : ℕ) : ℤ) * (1 - (AddMonoidHom.id ℤ) 1) = 0 := by simp
  rw [h3] at h2
  obtain ⟨ev, -, -, -, -, hcounit⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) 0
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => ?_) hn h2, ?_⟩
  · have h1 := congrArg ev h0
    rw [hcounit, map_zero] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact h2

/-- In `A` for `sl₂` over the rational numbers, the unit `η` at the weight `-1`, where
`⟨h, -1⟩ = -1`, is homogeneous of degree `n` exactly for `n = 0`. -/
theorem A_unit_mem_deg_iff (n : ℤ) :
    A.unit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1) ∈
      (A.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 0 := by
  have h2 := A_unit_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1)
  have h3 : ((sl2Datum.d () : ℕ) : ℤ) * (1 + (AddMonoidHom.id ℤ) (-1)) = 0 := by simp
  rw [h3] at h2
  obtain ⟨ev, -, -, -, hunit, -⟩ := A_exists_multiplicative ℚ (fun _ _ => 0) 0
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => ?_) hn h2, ?_⟩
  · have h1 := congrArg ev h0
    rw [hunit, map_zero] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact h2

/-- In `U` for `sl₂` over the rational numbers, with bubble parameters `1`, the unit `η` at the
weight `-1`, where `1 + ⟨h, -1⟩ = 0`, is homogeneous of degree `n` exactly for `n = 0`. -/
theorem U_unit_mem_deg_iff (n : ℤ) :
    U.unit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () (-1) ∈
      (U.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 0 := by
  have h2 := U_unit_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-1)
  have h3 : ((sl2Datum.d () : ℕ) : ℤ) * (1 + (AddMonoidHom.id ℤ) (-1)) = 0 := by simp
  rw [h3] at h2
  obtain ⟨ev, -, -, -, hunit, -⟩ := U_exists_multiplicative ℚ (fun _ _ => 0) 1 0
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => ?_) hn h2, ?_⟩
  · have h1 := congrArg ev h0
    rw [hunit, map_zero] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact h2

/-- In `U` for `sl₂` over the rational numbers, with bubble parameters `1`, the unit `η'` of
the second duality at the weight `1`, where `1 - ⟨h, 1⟩ = 0`, is homogeneous of degree `n`
exactly for `n = 0`. -/
theorem U_lunit_mem_deg_iff (n : ℤ) :
    U.lunit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () 1 ∈
      (U.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)).deg _ _ n ↔ n = 0 := by
  have h2 := U_lunit_mem_deg ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) () 1
  have h3 : ((sl2Datum.d () : ℕ) : ℤ) * (1 - (AddMonoidHom.id ℤ) 1) = 0 := by simp
  rw [h3] at h2
  obtain ⟨ev, -, -, -, -, -, hlunit, -⟩ := U_exists_multiplicative ℚ (fun _ _ => 0) 1 0
  refine ⟨fun hn => eq_of_mem_deg_of_mem_deg _ (fun h0 => ?_) hn h2, ?_⟩
  · have h1 := congrArg ev h0
    rw [hlunit, map_zero] at h1
    simp at h1
  · rintro rfl
    exact h2

/-! ### The source's ring `k•` -/

/-- Rouquier's polynomial `Q_ij(u, v)` of 3.2.3 for `i ≠ j`:
`t_ij u^{-a_ij} + ∑ t_{i,j,r,s} u^r v^s + t_ji v^{-a_ji}`, the sum over `r < -a_ij` and
`s < -a_ji`, and the constant `t_ij` when `a_ij = 0`. -/
noncomputable def rouquierQ {I : Type u} (C : QuantumGroup.CartanDatum I) {k : Type w}
    [CommRing k] (t : I → I → k) (T : I → I → ℕ → ℕ → k) (i j : I) : MvPolynomial (Fin 2) k :=
  if C.cartan i j = 0 then MvPolynomial.C (t i j) else
    MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (-C.cartan i j).toNat +
      ∑ r ∈ Finset.range (-C.cartan i j).toNat, ∑ s ∈ Finset.range (-C.cartan j i).toNat,
        MvPolynomial.C (T i j r s) * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ s +
      MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (-C.cartan j i).toNat

/-- Rouquier's matrix `Q` of 3.2.3 over a ring in which the coefficients `t_{i,j,r,s}` with
`d_i r + d_j s ≠ -d_i a_ij` are zero, as in his ring `k•`: for `i ≠ j` the polynomial
`t_ij u^{-a_ij} + ∑ t_{i,j,r,s} u^r v^s + t_ji v^{-a_ji}` (and `t_ij` when `a_ij = 0`) is
homogeneous of degree `-2 d_i a_ij` when `u` has degree `2 d_i` and `v` has degree `2 d_j`. -/
theorem isWeightedHomogeneous_rouquier {I : Type u} (C : QuantumGroup.CartanDatum I)
    {k : Type w} [CommRing k] (t : I → I → k) (T : I → I → ℕ → ℕ → k)
    (hT : ∀ (i j : I) (r s : ℕ), r < (-C.cartan i j).toNat → s < (-C.cartan j i).toNat →
      (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j) → T i j r s = 0)
    (i j : I) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (rouquierQ C t T i j) (-(2 * C.pairing i j)) := by
  unfold rouquierQ
  have hmon : ∀ (a : k) (r s : ℕ), MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j]
      (MvPolynomial.C a * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ s : MvPolynomial (Fin 2) k)
      ((r : ℤ) * (2 * (C.d i : ℤ)) + (s : ℤ) * (2 * (C.d j : ℤ))) := by
    intro a r s
    have h1 := (((MvPolynomial.isWeightedHomogeneous_X (R := k)
      ![C.pairing i i, C.pairing j j] 0).pow r).C_mul a).mul
      ((MvPolynomial.isWeightedHomogeneous_X (R := k) ![C.pairing i i, C.pairing j j] 1).pow s)
    have h2 : r • (![C.pairing i i, C.pairing j j] 0) + s • (![C.pairing i i, C.pairing j j] 1) =
        (r : ℤ) * (2 * (C.d i : ℤ)) + (s : ℤ) * (2 * (C.d j : ℤ)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, QuantumGroup.CartanDatum.pairing,
        C.cartan_diag, nsmul_eq_mul]
      ring
    rw [h2] at h1
    exact h1
  have hji := C.cartan_nonpos j i (Ne.symm hij)
  have hij' := C.cartan_nonpos i j hij
  have hsymm := C.symm i j
  split_ifs with h0
  · have h1 : -(2 * C.pairing i j) = 0 := by
      simp [QuantumGroup.CartanDatum.pairing, h0]
    rw [h1]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · refine ((?_ : MvPolynomial.IsWeightedHomogeneous _ _ _).add
      (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun r hr =>
        MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_)).add ?_
    · have h1 := hmon (t i j) (-C.cartan i j).toNat 0
      have h2 : (((-C.cartan i j).toNat : ℕ) : ℤ) * (2 * (C.d i : ℤ)) +
          ((0 : ℕ) : ℤ) * (2 * (C.d j : ℤ)) = -(2 * C.pairing i j) := by
        rw [Int.toNat_of_nonneg (by omega)]
        simp only [QuantumGroup.CartanDatum.pairing]
        push_cast
        ring
      rw [h2] at h1
      simpa using h1
    · by_cases hd : (C.d i : ℤ) * r + (C.d j : ℤ) * s = -((C.d i : ℤ) * C.cartan i j)
      · have h1 := hmon (T i j r s) r s
        have h2 : (r : ℤ) * (2 * (C.d i : ℤ)) + (s : ℤ) * (2 * (C.d j : ℤ)) =
            -(2 * C.pairing i j) := by
          simp only [QuantumGroup.CartanDatum.pairing]
          linarith
        rw [h2] at h1
        exact h1
      · rw [hT i j r s (Finset.mem_range.1 hr) (Finset.mem_range.1 hs) hd]
        simpa using MvPolynomial.isWeightedHomogeneous_zero k _ _
    · have h1 := hmon (t j i) 0 (-C.cartan j i).toNat
      have h2 : ((0 : ℕ) : ℤ) * (2 * (C.d i : ℤ)) +
          (((-C.cartan j i).toNat : ℕ) : ℤ) * (2 * (C.d j : ℤ)) = -(2 * C.pairing i j) := by
        rw [Int.toNat_of_nonneg (by omega)]
        simp only [QuantumGroup.CartanDatum.pairing]
        push_cast
        linarith
      rw [h2] at h1
      simpa using h1

/-- The coefficient of `u^r v^s` in `∑ t_{r',s'} u^{r'} v^{s'}`, the sum over `r' < a` and
`s' < b`, is `t_{r,s}` for `r < a` and `s < b`. -/
theorem coeff_sum_range_range {k : Type w} [CommRing k] (T : ℕ → ℕ → k) (a b r s : ℕ)
    (hr : r < a) (hs : s < b) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)
      (∑ r' ∈ Finset.range a, ∑ s' ∈ Finset.range b,
        MvPolynomial.C (T r' s') * MvPolynomial.X 0 ^ r' * MvPolynomial.X 1 ^ s' :
          MvPolynomial (Fin 2) k) = T r s := by
  have hmon : ∀ (c : k) (r' s' : ℕ),
      (MvPolynomial.C c * MvPolynomial.X 0 ^ r' * MvPolynomial.X 1 ^ s' : MvPolynomial (Fin 2) k) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r' + Finsupp.single 1 s') c := by
    intro c r' s'
    rw [MvPolynomial.monomial_eq]
    simp [Finsupp.prod_add_index', pow_add, mul_assoc, Finsupp.prod_single_index]
  have hinj : ∀ r' s' : ℕ, Finsupp.single (0 : Fin 2) r' + Finsupp.single 1 s' =
      Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s ↔ r' = r ∧ s' = s := by
    intro r' s'
    constructor
    · intro he
      have h0 := DFunLike.congr_fun he 0
      have h1 := DFunLike.congr_fun he 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hinj]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp [hs']
    · intro hs'
      exact absurd (Finset.mem_range.2 hs) hs'
  · intro r' _ hr'
    simp [hr']
  · intro hr'
    exact absurd (Finset.mem_range.2 hr) hr'

/-- If Rouquier's polynomial `Q_ij` of 3.2.3, with `a_ij ≠ 0`, is homogeneous of degree
`-2 d_i a_ij` when `u` has degree `2 d_i` and `v` has degree `2 d_j`, then its coefficients
`t_{i,j,r,s}` with `d_i r + d_j s ≠ -d_i a_ij` are zero: the coefficients that are zero in his
ring `k•`. -/
theorem rouquier_coeff_eq_zero {I : Type u} (C : QuantumGroup.CartanDatum I)
    {k : Type w} [CommRing k] (t : I → I → k) (T : I → I → ℕ → ℕ → k) (i j : I)
    (h0 : C.cartan i j ≠ 0)
    (hhom : MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (rouquierQ C t T i j) (-(2 * C.pairing i j)))
    (r s : ℕ) (hr : r < (-C.cartan i j).toNat) (hs : s < (-C.cartan j i).toNat)
    (hd : (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j)) :
    T i j r s = 0 := by
  rw [rouquierQ, if_neg h0] at hhom
  by_contra hne
  have hc : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)
      (MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (-C.cartan i j).toNat +
          ∑ r ∈ Finset.range (-C.cartan i j).toNat, ∑ s ∈ Finset.range (-C.cartan j i).toNat,
            MvPolynomial.C (T i j r s) * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ s +
          MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (-C.cartan j i).toNat :
        MvPolynomial (Fin 2) k) = T i j r s := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_sum_range_range (T i j) _ _ r s hr hs]
    have h1 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)
        (MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (-C.cartan i j).toNat :
          MvPolynomial (Fin 2) k) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial, if_neg]
      intro he
      have h0 := DFunLike.congr_fun he 0
      simp at h0
      omega
    have h2 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)
        (MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (-C.cartan j i).toNat :
          MvPolynomial (Fin 2) k) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial, if_neg]
      intro he
      have h0 := DFunLike.congr_fun he 1
      simp at h0
      omega
    rw [h1, h2, zero_add, add_zero]
  have hw := hhom (d := Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s) (by rw [hc]; exact hne)
  have h2 : Finsupp.weight ![C.pairing i i, C.pairing j j]
      (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s) =
      (r : ℤ) * C.pairing i i + (s : ℤ) * C.pairing j j := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro l
      exact zero_smul _ _
  rw [h2] at hw
  simp only [QuantumGroup.CartanDatum.pairing, C.cartan_diag] at hw
  apply hd
  linarith

/-- The source's case of the grading of `A`. Let `Q` be Rouquier's matrix of 3.2.3, with
`Q_ij = t_ij u^{-a_ij} + ∑ t_{i,j,r,s} u^r v^s + t_ji v^{-a_ji}` for `i ≠ j`, the sum over
`r < -a_ij` and `s < -a_ji` (and `Q_ij = t_ij` when `a_ij = 0`), over a ring in which the
coefficients `t_{i,j,r,s}` with `d_i r + d_j s ≠ -d_i a_ij` are zero: his ring `k•`, the
universal such ring, or any algebra over it. Then the hypothesis of `KacMoody.A.grading` holds,
and the grading has the degrees of the source: `d_i (1 + ⟨h_i, λ⟩)` for `η_{i,λ}` and
`d_i (1 - ⟨h_i, λ⟩)` for `ε_{i,λ}`. -/
theorem A_grading_rouquier (t : I → I → k) (T : I → I → ℕ → ℕ → k)
    (hT : ∀ (i j : I) (r s : ℕ), r < (-C.cartan i j).toNat → s < (-C.cartan j i).toNat →
      (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j) → T i j r s = 0)
    (hQf : ∀ i j, i ≠ j → Q i j = rouquierQ C t T i j) (i : I) (lam : X) :
    ∃ hQ' : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
        ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j)),
      A.unit k α h Q i lam ∈
        (A.grading k α h Q C hα hQ0 hQ').deg _ _ ((C.d i : ℤ) * (1 + h i lam)) ∧
      A.counit k α h Q i lam ∈
        (A.grading k α h Q C hα hQ0 hQ').deg _ _ ((C.d i : ℤ) * (1 - h i lam)) :=
  ⟨fun i j hij => by
      rw [hQf i j hij]
      exact isWeightedHomogeneous_rouquier C t T hT i j hij,
    A_unit_mem_deg k α h Q C hα hQ0 _ i lam, A_counit_mem_deg k α h Q C hα hQ0 _ i lam⟩

/-- For Rouquier's matrix `Q` of 3.2.3 over any commutative ring, the grading of `A` is defined,
that is the hypothesis of `KacMoody.A.grading` on `Q` holds, exactly when the coefficients
`t_{i,j,r,s}` with `d_i r + d_j s ≠ -d_i a_ij` are zero: the coefficients by which the source
divides its ring `k` to get `k•`. So for his `Q` the hypothesis of `KacMoody.A.grading` is the
source's passage from `k` to `k•`. -/
theorem A_grading_rouquier_iff (t : I → I → k) (T : I → I → ℕ → ℕ → k)
    (hQf : ∀ i j, i ≠ j → Q i j = rouquierQ C t T i j) :
    (∃ hQ' : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
        ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j)),
      ∀ (i : I) (lam : X),
        A.dot k α h Q i lam ∈ (A.grading k α h Q C hα hQ0 hQ').deg _ _ (2 * (C.d i : ℤ))) ↔
      ∀ i j : I, i ≠ j → C.cartan i j ≠ 0 → ∀ r s : ℕ, r < (-C.cartan i j).toNat →
        s < (-C.cartan j i).toNat →
        (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j) → T i j r s = 0 := by
  constructor
  · rintro ⟨hQ', -⟩ i j hij h0 r s hr hs hd
    have h1 := hQ' i j hij
    rw [hQf i j hij] at h1
    exact rouquier_coeff_eq_zero C t T i j h0 h1 r s hr hs hd
  · intro hT
    have hT' : ∀ (i j : I) (r s : ℕ), r < (-C.cartan i j).toNat → s < (-C.cartan j i).toNat →
        (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j) → T i j r s = 0 := by
      intro i j r s hr hs hd
      by_cases hij : i = j
      · subst hij
        rw [C.cartan_diag] at hr
        exact absurd hr (by simp)
      · by_cases h0 : C.cartan i j = 0
        · rw [h0] at hr
          exact absurd hr (by simp)
        · exact hT i j hij h0 r s hr hs hd
    exact ⟨fun i j hij => by
      rw [hQf i j hij]
      exact isWeightedHomogeneous_rouquier C t T hT' i j hij,
      fun i lam => A_dot_mem_deg k α h Q C hα hQ0 _ i lam⟩

/-! ### Bubbles with dots, and negative degrees -/

/-- In `U`, the `n`-th power of the dot on `E_i` has degree `2 n d_i`. -/
theorem U_dot_pow_mem_deg (i : I) (lam : X) (n : ℕ) :
    End.asHom (End.of (U.dot k α h Q c i lam) ^ n) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg _ _ (n * (2 * (C.d i : ℤ))) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (U.grading k α h Q c C hα hQ0 hQ).id_mem _
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    exact (U.grading k α h Q c C hα hQ0 hQ).comp_mem ih
      (U_dot_mem_deg k α h Q c C hα hQ0 hQ i lam)

/-- In `U`, the clockwise bubble of colour `i` with `m` dots in the region `μ = λ + α_i` has
degree `2 d_i (1 - ⟨h_i, μ⟩ + m)`; when this is negative the bubble is zero, and when it is zero
the bubble is the parameter `c μ i`. -/
theorem U_lunit_comp_dot_pow_comp_counit_mem_deg (i : I) (lam : X) (m : ℕ) :
    let b := U_lunitTo k α h Q c i lam ≫
      U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)) ◁
        (End.of (U.dot k α h Q c i lam) ^ m) ≫ U_counitTo k α h Q c i lam
    let n := 2 * (C.d i : ℤ) * (1 - h i (lam + α i) + m)
    b ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ n ∧ (n < 0 → b = 0) ∧
      (n = 0 → b = (c (lam + α i) i : k) • 𝟙 _) := by
  intro b n
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  refine ⟨?_, fun hn => U_lunit_comp_dot_pow_comp_counit_eq_zero k α h Q c i lam m ?_,
    fun hn => U_lunit_comp_dot_pow_comp_counit k α h Q c i lam m ?_⟩
  · have hl : U_lunitTo k α h Q c i lam ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i))) :=
      U_lunit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)
    have he : U_counitTo k α h Q c i lam ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i))) :=
      U_counit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)
    have hx := (U.grading k α h Q c C hα hQ0 hQ).whiskerLeft_mem
      (U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))
      (U_dot_pow_mem_deg k α h Q c C hα hQ0 hQ i lam m)
    have h1 := (U.grading k α h Q c C hα hQ0 hQ).comp_mem hl
      ((U.grading k α h Q c C hα hQ0 hQ).comp_mem hx he)
    have h2 : (C.d i : ℤ) * (1 - h i (lam + α i)) +
        ((m : ℤ) * (2 * (C.d i : ℤ)) + (C.d i : ℤ) * (1 - h i (lam + α i))) = n := by
      simp only [n]
      ring
    rw [h2] at h1
    exact h1
  · simp only [n] at hn
    nlinarith
  · simp only [n] at hn
    have h3 : (1 - h i (lam + α i) + m : ℤ) = 0 := (mul_eq_zero.1 hn).resolve_left (by omega)
    omega

/-- In `U`, the counterclockwise bubble of colour `i` with `m` dots in the region `λ` has degree
`2 d_i (1 + ⟨h_i, λ⟩ + m)`; when this is negative the bubble is zero, and when it is zero the
bubble is the inverse of the parameter `c λ i`. -/
theorem U_unit_comp_dot_pow_comp_lcounit_mem_deg (i : I) (lam : X) (m : ℕ) :
    let b := U.unit k α h Q c i lam ≫ (End.of (U.dot k α h Q c i lam) ^ m) ▷
      U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)) ≫
        U.lcounit k α h Q c i lam
    let n := 2 * (C.d i : ℤ) * (1 + h i lam + m)
    b ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ n ∧ (n < 0 → b = 0) ∧
      (n = 0 → b = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _) := by
  intro b n
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  refine ⟨?_, fun hn => U_unit_comp_dot_pow_comp_lcounit_eq_zero k α h Q c i lam m ?_,
    fun hn => U_unit_comp_dot_pow_comp_lcounit k α h Q c i lam m ?_⟩
  · have h1 := (U.grading k α h Q c C hα hQ0 hQ).comp_mem
      (U_unit_mem_deg k α h Q c C hα hQ0 hQ i lam)
      ((U.grading k α h Q c C hα hQ0 hQ).comp_mem
        ((U.grading k α h Q c C hα hQ0 hQ).whiskerRight_mem
          (U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))
          (U_dot_pow_mem_deg k α h Q c C hα hQ0 hQ i lam m))
        (U_lcounit_mem_deg k α h Q c C hα hQ0 hQ i lam))
    have h2 : (C.d i : ℤ) * (1 + h i lam) +
        ((m : ℤ) * (2 * (C.d i : ℤ)) + (C.d i : ℤ) * (1 + h i lam)) = n := by
      simp only [n]
      ring
    rw [h2] at h1
    exact h1
  · simp only [n] at hn
    nlinarith
  · simp only [n] at hn
    have h3 : (1 + h i lam + m : ℤ) = 0 := (mul_eq_zero.1 hn).resolve_left (by omega)
    omega

end KacMoody.Sanity

namespace KacMoody.Sanity

universe u v w

open CategoryTheory PresentedBicategory Bicategory

/-! ### Two or more colours: the polynomials of the sources -/

section SeveralColours

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα in
/-- The case of Khovanov and Lauda. For every Cartan datum their polynomials
`KacMoody.standardDatum`, with the bubble parameters `1`, satisfy both hypotheses of
`KacMoody.U.grading`, compatibility and homogeneity; the crossing of `E_i` and `E_j` then has
the degree `-(i · j)`. -/
theorem U_grading_standardDatum (i j : I) (lam : X) :
    ∃ (_ : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1))
      (hQ0 : ∀ i, standardDatum k C i i = 0),
      U.cross k α h (standardDatum k C) (fun _ _ => 1) i j lam ∈
        (U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα hQ0
          (standardDatum_isWeightedHomogeneous k C)).deg _ _ (-C.pairing i j) := by
  have hf : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
    ⟨isBubbleCompatible_standardDatum C k hα⟩
  exact ⟨hf, fun i => if_pos rfl,
    U_cross_mem_deg k α h _ _ C hα _ (standardDatum_isWeightedHomogeneous k C) i j lam⟩

/-- For Rouquier's polynomial `Q_ij` of 3.2.3 the coefficient of `u^{-a_ij}` is `t_ij`. -/
theorem coeff_single_rouquierQ (t : I → I → k) (T : I → I → ℕ → ℕ → k) (i j : I) (hij : i ≠ j) :
    (rouquierQ C t T i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat) = t i j := by
  by_cases h0 : C.cartan i j = 0
  · simp [rouquierQ, h0]
  · have hpos : 0 < (-C.cartan i j).toNat := by
      have := C.cartan_nonpos i j hij
      omega
    rw [rouquierQ, if_neg h0, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have h2 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat)
        (MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (-C.cartan j i).toNat :
          MvPolynomial (Fin 2) k) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial, if_neg]
      intro he
      have h1 := DFunLike.congr_fun he 0
      simp at h1
      omega
    have h3 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat)
        (∑ r ∈ Finset.range (-C.cartan i j).toNat, ∑ s ∈ Finset.range (-C.cartan j i).toNat,
          MvPolynomial.C (T i j r s) * MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ s :
            MvPolynomial (Fin 2) k) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
        if_neg]
      intro he
      have h1 := DFunLike.congr_fun he 0
      have hr' := Finset.mem_range.1 hr
      simp at h1
      omega
    rw [h2, h3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.coeff_monomial, if_pos rfl, mul_one, add_zero, add_zero]

include hα in
/-- Rouquier's polynomials with unit coefficients `t_ij` and `t_ii = 1`, over a ring in which
`t_{i,j,r,s} = 0` for `d_i r + d_j s ≠ -d_i a_ij`, and bubble parameters with
`c (μ + α_j) i = t_ij c μ i`: the two hypotheses of `KacMoody.U.grading` hold together and the
grading is defined. -/
theorem U_grading_rouquier (t : I → I → kˣ) (ht₁ : ∀ i, t i i = 1) (T : I → I → ℕ → ℕ → k)
    (hT : ∀ (i j : I) (r s : ℕ), r < (-C.cartan i j).toNat → s < (-C.cartan j i).toNat →
      (C.d i : ℤ) * r + (C.d j : ℤ) * s ≠ -((C.d i : ℤ) * C.cartan i j) → T i j r s = 0)
    (Q : I → I → MvPolynomial (Fin 2) k) (hQ0 : ∀ i, Q i i = 0)
    (hQf : ∀ i j, i ≠ j → Q i j = rouquierQ C (fun a b => (t a b : k)) T i j)
    (c : X → I → kˣ) (hc : ∀ mu i j, c (mu + α j) i = t i j * c mu i) (i : I) (lam : X) :
    ∃ (_ : Fact (IsBubbleCompatible α h Q c))
      (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
        ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j))),
      U.unit k α h Q c i lam ∈
        (U.grading k α h Q c C hα hQ0 hQ).deg _ _ ((C.d i : ℤ) * (1 + h i lam)) := by
  have hcomp : IsBubbleCompatible α h Q c :=
    isBubbleCompatible_of_scalars hα (t := t)
      (fun i j hij => by rw [hQf i j hij, coeff_single_rouquierQ k C _ T i j hij]) ht₁ hc
  have hf : Fact (IsBubbleCompatible α h Q c) := ⟨hcomp⟩
  exact ⟨hf, fun i j hij => by
      rw [hQf i j hij]
      exact isWeightedHomogeneous_rouquier C _ T hT i j hij,
    U_unit_mem_deg k α h Q c C hα hQ0 _ i lam⟩

end SeveralColours

/-! ### The degrees for `sl₃` -/

/-- The Cartan datum of two vertices joined by an edge: rows `(2, -1)` and `(-1, 2)`,
symmetrizers `1`. -/
def sl3Datum : QuantumGroup.CartanDatum (Fin 2) where
  cartan := !![2, -1; -1, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  d_pos := by decide
  symm := by decide

/-- The simple roots of `sl₃` in the coordinates of its fundamental weights. -/
def sl3Root (j : Fin 2) : Fin 2 → ℤ := fun i => sl3Datum.cartan i j

/-- The simple coroots of `sl₃`: the two coordinates. -/
def sl3Coroot (i : Fin 2) : (Fin 2 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i

/-- The bubble parameters `1` on the weights of `sl₃`. -/
def sl3Bubble : (Fin 2 → ℤ) → Fin 2 → ℚˣ := fun _ _ => 1

/-- For `sl₃`, where the source's polynomials are `Q₀₁ = u + v` and the bubble parameters are
`1`, both hypotheses of `KacMoody.U.grading` hold and the dot of the first colour has degree `2`;
the crossing of the two colours has degree `-(0 · 1) = 1` by `U_grading_standardDatum`. -/
theorem U_grading_sl3 (lam : Fin 2 → ℤ) :
    standardDatum ℚ sl3Datum 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      -sl3Datum.pairing 0 1 = 1 ∧ ∃ (_ : Fact (IsBubbleCompatible sl3Root sl3Coroot (standardDatum ℚ sl3Datum) sl3Bubble))
        (hQ0 : ∀ i, standardDatum ℚ sl3Datum i i = 0),
        U.dot ℚ sl3Root sl3Coroot (standardDatum ℚ sl3Datum) sl3Bubble 0 lam ∈
          (U.grading ℚ sl3Root sl3Coroot (standardDatum ℚ sl3Datum) sl3Bubble sl3Datum
            (fun _ _ => rfl) hQ0 (standardDatum_isWeightedHomogeneous ℚ sl3Datum)).deg _ _ 2 := by
  refine ⟨by simp [standardDatum, sl3Datum], by decide, ?_⟩
  have hf : Fact (IsBubbleCompatible sl3Root sl3Coroot (standardDatum ℚ sl3Datum) sl3Bubble) :=
    ⟨isBubbleCompatible_standardDatum sl3Datum ℚ fun _ _ => rfl⟩
  refine ⟨hf, fun i => if_pos rfl, ?_⟩
  simpa [sl3Datum] using U_dot_mem_deg ℚ sl3Root sl3Coroot (standardDatum ℚ sl3Datum) sl3Bubble
    sl3Datum (fun _ _ => rfl) (fun i => if_pos rfl)
    (standardDatum_isWeightedHomogeneous ℚ sl3Datum) 0 lam


/-! ### The shifted 1-morphisms of `U` -/

section ShiftedU

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- Between the shifted 1-morphisms of `U` formed with its grading, the 2-morphisms from `f{t}`
to `g{t'}` are exactly the 2-morphisms `f ⟶ g` of `U` of degree `t - t'`. -/
theorem U_exists_shifted_hom_iff (lam mu : X) (f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu)
    (t t' : ℤ) (η : f ⟶ g) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (∃ φ : Shifted.shift f t ⟶ Shifted.shift g t', φ.1 = η) ↔
      η ∈ Grading.deg f g (t - t') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact ⟨fun ⟨φ, hφ⟩ => hφ ▸ φ.2, fun hη => ⟨⟨η, hη⟩, rfl⟩⟩

/-- The graded 2-homs of the source: the sum over `s` of the 2-morphisms `x{s} ⟶ y` of shifted
1-morphisms is the group of all 2-morphisms between the underlying 1-morphisms of `U`. -/
theorem U_shifted_enrichedHom_bijective (lam mu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ x y : Shifted.mk (U.obj k α h Q c lam) ⟶ Shifted.mk (U.obj k α h Q c mu),
      Function.Bijective (Shifted.enrichedHom x y) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun x y => Shifted.enrichedHom_bijective x y

/-- The braid relation of three strands of colour `i` is a relation between 2-morphisms
`E_iii 1_λ{t} ⟶ E_iii 1_λ{t + 3 i·i}`, for every `t`: one such 2-morphism has each of the two
sides as its underlying 2-morphism. -/
theorem U_braid_shifted (i : I) (lam mu : X) (hw : lam + α i + α i + α i = mu) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu := threeStrands leftReg leftDom leftCod
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) i i i lam mu hw
    let a : f ⟶ f := onFstSnd (U.cross k α h Q c i i (lam + α i)) hw
    let b : f ⟶ f := onSndThd (U.cross k α h Q c i i lam) hw
    ∃ φ : Shifted.shift f t ⟶ Shifted.shift f (t + 3 * C.pairing i i),
      φ.1 = a ≫ b ≫ a ∧ φ.1 = b ≫ a ≫ b := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro f a b
  have hc := fun lam => U_cross_mem_deg k α h Q c C hα hQ0 hQ i i lam
  have ha : a ∈ Grading.deg _ _ (-(C.pairing i i)) :=
    Grading.mem_of_eq (by simp only [QuantumGroup.CartanDatum.pairing]; ring)
      (Grading.comp_mem (eqToHom_mem_deg_zero _) (Grading.comp_mem
        (Grading.whiskerLeft_mem _ (Grading.whiskerRight_mem _ (hc _)))
        (eqToHom_mem_deg_zero _)))
  have hb : b ∈ Grading.deg _ _ (-(C.pairing i i)) :=
    Grading.mem_of_eq (by simp only [QuantumGroup.CartanDatum.pairing]; ring)
      (Grading.comp_mem (eqToHom_mem_deg_zero _) (Grading.comp_mem
        (Grading.whiskerRight_mem _ (hc _)) (eqToHom_mem_deg_zero _)))
  exact ⟨⟨a ≫ b ≫ a, Grading.mem_of_eq (by ring)
    (Grading.comp_mem ha (Grading.comp_mem hb ha))⟩, rfl,
    U_cross_braid_self k α h Q c i (hQ0 i) lam mu hw⟩

end ShiftedU

/-- For `sl₂` over the rational numbers the dot is a 2-morphism `E 1_{-1}{t} ⟶ E 1_{-1}{t'}`
exactly when `t - t' = 2`. -/
theorem U_shifted_dot_iff (t t' : ℤ) :
    letI := U.grading ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (∃ φ : Shifted.shift (U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t ⟶
        Shifted.shift (U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) t',
      φ.1 = U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) () (-1)) ↔ t - t' = 2 :=
  (U_exists_shifted_hom_iff ℚ _ _ _ _ sl2Datum _ _ _ _ _ _ _ t t' _).trans
    (U_dot_mem_deg_iff (t - t'))

end KacMoody.Sanity
