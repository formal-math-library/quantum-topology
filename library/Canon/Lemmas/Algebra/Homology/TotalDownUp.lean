/-
Total complexes of double complexes with one homological and one cohomological index.
-/
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Tactic.Ring

/-!
# Double complexes with one homological and one cohomological index

The total degree of such a double complex is the second index minus the first. Its summands have
projections, and a map of the column `0` that vanishes on the image of the column `1` gives a map
of the total complex.

## Main definitions

* `ComplexShape.totalDownUp`: the total degree and the signs.
* `HomologicalComplex₂.totalColumnDesc`: the map of the total complex.
* `HomologicalComplex₂.totalπ`: the projections to the summands.
-/

open CategoryTheory Limits

/-- Double complexes with one homological and one cohomological index: the total degree is the
second index minus the first, and the first differential has the sign of the total degree. -/
@[instance_reducible]
def ComplexShape.totalDownUp :
    TotalComplexShape (ComplexShape.down ℕ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  π i := i.2 - i.1
  ε₁ i := (i.2 - i.1).negOnePow
  ε₂ _ := 1
  rel₁ := by
    rintro _ p rfl q
    change q - ((p + 1 : ℕ) : ℤ) + 1 = q - p
    push_cast
    ring
  rel₂ p := by
    rintro q _ rfl
    change q - (p : ℤ) + 1 = q + 1 - p
    ring
  ε₂_ε₁ := by
    rintro _ p q _ rfl rfl
    rw [one_mul, mul_one, add_sub_right_comm, Int.negOnePow_succ]

attribute [local instance] ComplexShape.totalDownUp

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)] {L : CochainComplex C ℤ}

/-- The total degree. -/
theorem π_down_up {p : ℕ} {q m : ℤ} :
    ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = m ↔
      q = m + p :=
  sub_eq_iff_eq_add

/-- The differential of the total complex on the column `0`. -/
theorem ιTotal_zero_d {q m n : ℤ} (h) (h') :
    K.ιTotal (ComplexShape.up ℤ) 0 q m h ≫ (K.total (ComplexShape.up ℤ)).d m n =
      (K.X 0).d q (q + 1) ≫ K.ιTotal (ComplexShape.up ℤ) 0 (q + 1) n h' := by
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₁_eq_zero _ _ _ _ _ (by simp), zero_add,
    K.d₂_eq _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h']
  exact one_smul _ _

/-- The differential of the total complex on the other columns. -/
theorem ιTotal_succ_d {p : ℕ} {q m n : ℤ} (h) (h₁ h₂) :
    K.ιTotal (ComplexShape.up ℤ) (p + 1) q m h ≫ (K.total (ComplexShape.up ℤ)).d m n =
      m.negOnePow • (K.d (p + 1) p).f q ≫ K.ιTotal (ComplexShape.up ℤ) p q n h₁ +
      (K.X (p + 1)).d q (q + 1) ≫ K.ιTotal (ComplexShape.up ℤ) (p + 1) (q + 1) n h₂ := by
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    K.d₁_eq _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl) _ _ h₁,
    K.d₂_eq _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h₂]
  congr 1
  · congr 2
    exact congrArg Int.negOnePow h
  · exact one_smul _ _

/-- The map of the total complex that a map of the column `0` determines when it vanishes on the
image of the column `1`. -/
noncomputable def totalColumnDesc (φ : K.X 0 ⟶ L) (hφ : K.d 1 0 ≫ φ = 0) :
    K.total (ComplexShape.up ℤ) ⟶ L where
  f m := K.totalDesc fun
    | 0, q, h => φ.f q ≫ (L.XIsoOfEq (by simpa [π_down_up] using h)).hom
    | _ + 1, _, _ => 0
  comm' := by
    rintro m _ rfl
    refine total.hom_ext _ fun p q h => ?_
    have hq := π_down_up.1 h
    rw [← Category.assoc, ← Category.assoc, ι_totalDesc]
    match p with
    | 0 =>
      obtain rfl : q = m := by simpa using hq
      rw [ιTotal_zero_d _ h (π_down_up.2 (by simp))]
      simp
    | p + 1 =>
      rw [ιTotal_succ_d _ h (π_down_up.2 (by rw [hq]; push_cast; ring))
        (π_down_up.2 (by rw [hq]; ring)), Preadditive.add_comp, Category.assoc, ι_totalDesc,
        Linear.units_smul_comp, Category.assoc, ι_totalDesc, zero_comp, comp_zero, add_zero]
      match p with
      | 0 =>
        have h0 : (K.d (0 + 1) 0).f q ≫ φ.f q = 0 := HomologicalComplex.congr_hom hφ q
        rw [← Category.assoc, h0, zero_comp, smul_zero]
      | p + 1 => simp

/-- On the column `0` the map of the total complex is the given one. -/
@[reassoc]
theorem ιTotal_totalColumnDesc_zero (φ : K.X 0 ⟶ L) (hφ : K.d 1 0 ≫ φ = 0) (q : ℤ) (h) :
    K.ιTotal (ComplexShape.up ℤ) 0 q q h ≫ (K.totalColumnDesc φ hφ).f q = φ.f q := by
  rw [totalColumnDesc, ι_totalDesc]
  exact Category.comp_id _

/-- On the other columns the map of the total complex is zero. -/
@[reassoc]
theorem ιTotal_totalColumnDesc_succ (φ : K.X 0 ⟶ L) (hφ : K.d 1 0 ≫ φ = 0) (p : ℕ) (q m : ℤ)
    (h) : K.ιTotal (ComplexShape.up ℤ) (p + 1) q m h ≫ (K.totalColumnDesc φ hφ).f m = 0 := by
  rw [totalColumnDesc, ι_totalDesc]

/-- The projection of the total complex to the summand with indices `p` and `q`, which is zero in
the other total degrees. -/
noncomputable def totalπ (p : ℕ) (q m : ℤ) : (K.total (ComplexShape.up ℤ)).X m ⟶ (K.X p).X q :=
  K.totalDesc fun p' q' _ =>
    if h : p' = p ∧ q' = q then (K.XXIsoOfEq _ _ _ h.1 h.2).hom else 0

/-- The projection to a summand is the identity on it. -/
@[reassoc (attr := simp)]
theorem ιTotal_totalπ (p : ℕ) (q m : ℤ) (h) :
    K.ιTotal (ComplexShape.up ℤ) p q m h ≫ K.totalπ p q m = 𝟙 _ := by
  rw [totalπ, ι_totalDesc, dif_pos ⟨rfl, rfl⟩]
  simp

/-- The projection to a summand is zero on the other ones. -/
@[reassoc]
theorem ιTotal_totalπ_of_ne {p p' : ℕ} {q q' m : ℤ} (h) (hp : ¬(p' = p ∧ q' = q)) :
    K.ιTotal (ComplexShape.up ℤ) p' q' m h ≫ K.totalπ p q m = 0 := by
  rw [totalπ, ι_totalDesc, dif_neg hp]

/-- The projection to a summand of another degree is zero. -/
theorem totalπ_eq_zero {p : ℕ} {q m : ℤ} (h : q ≠ m + p) : K.totalπ p q m = 0 :=
  total.hom_ext _ fun p' q' h' => by
    rw [ιTotal_totalπ_of_ne, comp_zero]
    rintro ⟨rfl, rfl⟩
    exact h (π_down_up.1 h')

/-- The components of the differential of the total complex. -/
theorem total_d_totalπ {m n : ℤ} (hn : m + 1 = n) (p : ℕ) {q q₀ : ℤ} (hq : q₀ + 1 = q) :
    (K.total (ComplexShape.up ℤ)).d m n ≫ K.totalπ p q n =
      K.totalπ p q₀ m ≫ (K.X p).d q₀ q +
        m.negOnePow • K.totalπ (p + 1) q m ≫ (K.d (p + 1) p).f q := by
  subst hn hq
  have h1 (p' : ℕ) (q' : ℤ) (h) (h') : ((K.X p').d q' (q' + 1) ≫
      K.ιTotal (ComplexShape.up ℤ) p' (q' + 1) (m + 1) h') ≫ K.totalπ p (q₀ + 1) (m + 1) =
      (K.ιTotal (ComplexShape.up ℤ) p' q' m h ≫ K.totalπ p q₀ m) ≫ (K.X p).d q₀ (q₀ + 1) := by
    rw [Category.assoc]
    by_cases hp : p' = p ∧ q' = q₀
    · obtain ⟨rfl, rfl⟩ := hp
      simp
    · rw [ιTotal_totalπ_of_ne _ _ hp, ιTotal_totalπ_of_ne _ _ (by simpa using hp), zero_comp,
        comp_zero]
  refine total.hom_ext _ fun p' q' h => ?_
  have hq := π_down_up.1 h
  rw [← Category.assoc, Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc,
    ← Category.assoc]
  match p' with
  | 0 =>
    rw [ιTotal_zero_d _ h (π_down_up.2 (by rw [hq]; ring)), h1 _ _ h,
      K.ιTotal_totalπ_of_ne (p := p + 1) h (by simp), zero_comp, smul_zero, add_zero]
  | p' + 1 =>
    rw [ιTotal_succ_d _ h (π_down_up.2 (by rw [hq]; push_cast; ring))
      (π_down_up.2 (by rw [hq]; ring)), Preadditive.add_comp, h1 _ _ h, Linear.units_smul_comp,
      Category.assoc]
    refine (add_comm _ _).trans (congrArg₂ _ rfl (congrArg _ ?_))
    by_cases hp : p' = p ∧ q' = q₀ + 1
    · obtain ⟨rfl, rfl⟩ := hp
      simp
    · rw [ιTotal_totalπ_of_ne _ _ hp, ιTotal_totalπ_of_ne _ _ (by simpa using hp), zero_comp,
        comp_zero]

end HomologicalComplex₂
