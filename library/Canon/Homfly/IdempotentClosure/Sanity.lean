/-
Tests for the closed idempotents of Aiston and Morton.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Homfly.AistonMorton.Sanity
import Canon.Homfly.ClosedSkein.Sanity
import Canon.Homfly.SkeinAlgebra.Sanity
import Canon.Lemmas.Homfly.Annulus.SchurValues

/-!
# Tests for the closed idempotents

* for one cell the closed idempotent is the core of the annulus, and nothing else;
* for a row of two cells it is `(O ∪ O + x⁻¹ s Σ) / (1 + s²)` and for a column of two cells
  `(O ∪ O - (x s)⁻¹ Σ) / (1 + s⁻²)`, `Σ` being the closure of a crossing;
* under the linear form that is `1` on every link, at `v = x = s⁻¹`, the row has the value `1`
  and the column the value `0`, so neither is a solution for the other diagram;
* over a field the solution is unique where the closure of the element is not zero;
* where `s` is transcendental every Young diagram has a closed idempotent, and these multiply like
  the Schur functions: two cells in a row times one cell are three cells in a row and the hook, two
  cells in a column times one cell are the hook and three cells in a column.
-/

noncomputable section

namespace Homfly.Annulus.IdempotentClosureSanity

open YoungDiagram Equiv

variable {R : Type*} [CommRing R]

/-- One cell. -/
abbrev cell : YoungDiagram := ofRowLens [1] (by decide)

/-- A row of two cells. -/
abbrev row : YoungDiagram := ofRowLens [2] (by decide)

/-- A column of two cells. -/
abbrev column : YoungDiagram := ofRowLens [1, 1] (by decide)

lemma rowLen_one {μ : YoungDiagram} (h : (1, 0) ∉ μ) : μ.rowLen 1 = 0 := by
  by_contra hne
  exact h (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))

lemma colLen_one {μ : YoungDiagram} (h : (0, 1) ∉ μ) : μ.colLen 1 = 0 := by
  by_contra hne
  exact h (mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))

/-- The crossing of the first two strands in the skein algebra. -/
abbrev crossing (x s : Rˣ) {n : ℕ} (h : n = 2) :
    SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n :=
  SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := n) ⟨0, by omega⟩)

lemma sum_two (x s : Rˣ) (c : R) {n : ℕ} (h : n = 2) :
    (∑ π : Perm (Fin n), (c ^ Garside.Perm.invCount π) •
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)) =
      1 + c • crossing x s h := by
  subst h
  rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} by decide,
    Finset.sum_pair (show (1 : Perm (Fin 2)) ≠ swap 0 1 by decide),
    show Garside.Perm.invCount (1 : Perm (Fin 2)) = 0 by decide,
    show Garside.Perm.invCount (swap (0 : Fin 2) 1) = 1 by decide,
    AistonMortonSanity.positivePermBraid_one, map_one, pow_zero, pow_one, one_smul,
    show Hecke.positivePermBraid (swap (0 : Fin 2) 1) = Braid.BraidGroup.σ (n := 2) 0 from
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0]
  rfl

lemma row_card : row.cells.card = 2 := rfl

lemma column_card : column.cells.card = 2 := rfl

lemma element_row (x s : Rˣ) :
    aistonMortonElement x s row = 1 + (↑(x⁻¹ * s) : R) • crossing x s row_card :=
  (AistonMortonSanity.aistonMortonElement_row x s row
    (rowLen_one (by simp [mem_ofRowLens]))).trans (sum_two x s _ row_card)

lemma element_column (x s : Rˣ) :
    aistonMortonElement x s column = 1 + (-(↑(x * s)⁻¹ : R)) • crossing x s column_card := by
  refine (?_ : aistonMortonElement x s column = ∑ π : Perm (Fin column.cells.card),
    ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) •
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)).trans
    (sum_two x s _ column_card)
  rw [aistonMortonElement, AistonMortonSanity.aistonMortonSum_column x s column
    (colLen_one (by simp [mem_ofRowLens]))]
  refine (map_sum (RingQuot.mkAlgHom R _) _ _).trans (Finset.sum_congr rfl fun π _ => ?_)
  rw [show ∀ a : R, MonoidAlgebra.single (Hecke.positivePermBraid π) a =
    a • MonoidAlgebra.of R _ (Hecke.positivePermBraid π) by simp, map_smul]
  rfl

/-- `(1 + a g)² = (1 + a² x²) (1 + a g)` where `2 a + a² z x = (1 + a² x²) a`. -/
lemma sq_one_add_smul (x s : Rˣ) (a : R) {n : ℕ} (h2 : n = 2)
    (ha : 2 * a + a * a * ((s : R) - ↑s⁻¹) * x = (1 + a * a * x * x) * a) :
    (1 + a • crossing x s h2) * (1 + a • crossing x s h2) =
      (1 + a * a * x * x : R) • (1 + a • crossing x s h2) := by
  have h := SkeinAlgebraSanity.generator_sq_of_unit (R := R) x⁻¹ ((s : R) - ↑s⁻¹) (k := n)
    ⟨0, by omega⟩
  rw [inv_inv] at h
  simp only [add_mul, mul_add, one_mul, mul_one]
  rw [smul_mul_smul_comm, h]
  match_scalars
  · ring
  · linear_combination ha

lemma closure_one_add (x v s : Rˣ) (a : R) {n : ℕ} (h2 : n = 2) :
    closure x v ((s : R) - ↑s⁻¹) n (1 + a • crossing x s h2) =
      braidClosure x v _ (1 : Braid.BraidGroup 2) +
        a • braidClosure x v _ (Braid.BraidGroup.σ (n := 2) 0) := by
  subst h2
  rw [map_add, map_smul, closure_ofBraid,
    ← map_one (SkeinAlgebra.ofBraid (k := 2) (↑x⁻¹ : R) ((s : R) - ↑s⁻¹)), closure_ofBraid]
  rfl

/-- For a row of two cells `α = 1 + s²` and `Q = (O ∪ O + x⁻¹ s Σ) / α`. -/
theorem isIdempotentClosure_row (x v s : Rˣ) (α : Rˣ) (hα : (α : R) = 1 + s * s) :
    IsIdempotentClosure x v s row ((↑α⁻¹ : R) • (braidClosure x v _ (1 : Braid.BraidGroup 2) +
      (↑(x⁻¹ * s) : R) • braidClosure x v _ (Braid.BraidGroup.σ (n := 2) 0))) := by
  have hx : (↑(x⁻¹ * s) : R) * x = s := by
    rw [Units.val_mul, mul_right_comm, Units.inv_mul, one_mul]
  have hd : 1 + (↑(x⁻¹ * s) : R) * ↑(x⁻¹ * s) * x * x = α := by
    rw [hα]; linear_combination ((↑(x⁻¹ * s) : R) * x + s) * hx
  have ha : 2 * (↑(x⁻¹ * s) : R) + ↑(x⁻¹ * s) * ↑(x⁻¹ * s) * ((s : R) - ↑s⁻¹) * x =
      (1 + (↑(x⁻¹ * s) : R) * ↑(x⁻¹ * s) * x * x) * ↑(x⁻¹ * s) := by
    rw [hd, hα]
    linear_combination (↑(x⁻¹ * s) : R) * ((s : R) - ↑s⁻¹) * hx - (↑(x⁻¹ * s) : R) * s.mul_inv
  refine ⟨α, ?_, ?_⟩
  · rw [element_row, sq_one_add_smul x s _ _ ha, hd]
  · rw [element_row, closure_one_add, smul_smul, Units.mul_inv, one_smul]

/-- For a column of two cells `α = 1 + s⁻²` and `Q = (O ∪ O - (x s)⁻¹ Σ) / α`. -/
theorem isIdempotentClosure_column (x v s : Rˣ) (α : Rˣ) (hα : (α : R) = 1 + ↑s⁻¹ * ↑s⁻¹) :
    IsIdempotentClosure x v s column
      ((↑α⁻¹ : R) • (braidClosure x v _ (1 : Braid.BraidGroup 2) +
        (-(↑(x * s)⁻¹ : R)) • braidClosure x v _ (Braid.BraidGroup.σ (n := 2) 0))) := by
  have hx : (↑(x * s)⁻¹ : R) * x = ↑s⁻¹ := by
    rw [mul_inv, Units.val_mul, mul_right_comm, Units.inv_mul, one_mul]
  have hd : 1 + -(↑(x * s)⁻¹ : R) * -↑(x * s)⁻¹ * x * x = α := by
    rw [hα]; linear_combination ((↑(x * s)⁻¹ : R) * x + ↑s⁻¹) * hx
  have ha : 2 * -(↑(x * s)⁻¹ : R) + -↑(x * s)⁻¹ * -↑(x * s)⁻¹ * ((s : R) - ↑s⁻¹) * x =
      (1 + -(↑(x * s)⁻¹ : R) * -↑(x * s)⁻¹ * x * x) * -↑(x * s)⁻¹ := by
    rw [hd, hα]
    linear_combination (↑(x * s)⁻¹ : R) * ((s : R) - ↑s⁻¹) * hx + (↑(x * s)⁻¹ : R) * s.mul_inv
  refine ⟨α, ?_, ?_⟩
  · rw [element_column, sq_one_add_smul x s _ _ ha, hd]
  · rw [element_column, closure_one_add, smul_smul, Units.mul_inv, one_smul]

lemma one_strand (x v s : Rˣ) {n : ℕ} (h : n = 1) :
    (∑ π : Perm (Fin n), ((↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π) •
      SkeinAlgebra.ofBraid (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) (Hecke.positivePermBraid π)) = 1 ∧
    closure x v _ n (1 : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n) =
      braidClosure x v _ (1 : Braid.BraidGroup 1) ∧
    ∀ a : R, a • (1 : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) n) = 1 → a = 1 := by
  subst h
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rw [show (Finset.univ : Finset (Perm (Fin 1))) = {1} by decide, Finset.sum_singleton,
      AistonMortonSanity.positivePermBraid_one, map_one,
      show Garside.Perm.invCount (1 : Perm (Fin 1)) = 0 by decide, pow_zero, one_smul]
  · rw [← map_one (SkeinAlgebra.ofBraid (k := 1) (↑x⁻¹ : R) ((s : R) - ↑s⁻¹)), closure_ofBraid]
  · obtain ⟨F, hF, -⟩ := SkeinAlgebraSanity.existsUnique_lift_of_unit (R := R) x⁻¹
      ((s : R) - ↑s⁻¹) (k := 1) (1 : Braid.BraidGroup 1 →* R) fun i => i.elim0
    simpa using congrArg F ha

/-- For one cell the closed idempotent is the core of the annulus, and nothing else. -/
theorem isIdempotentClosure_cell_iff (x v s : Rˣ)
    (Q : ClosedSkein region x v ((s : R) - (↑s⁻¹ : R))) :
    IsIdempotentClosure x v s cell Q ↔ Q = braidClosure x v _ (1 : Braid.BraidGroup 1) := by
  obtain ⟨hs, hc, hi⟩ := one_strand x v s (show cell.cells.card = 1 from rfl)
  have he : aistonMortonElement x s cell = 1 := (AistonMortonSanity.aistonMortonElement_row x s
    cell (rowLen_one (by simp [mem_ofRowLens]))).trans hs
  rw [IsIdempotentClosure, he, hc]
  constructor
  · rintro ⟨α, h1, h2⟩
    rw [mul_one] at h1
    rwa [hi _ h1.symm, one_smul] at h2
  · rintro rfl
    exact ⟨1, by rw [Units.val_one, one_smul, mul_one], by rw [Units.val_one, one_smul]⟩

/-- Over a field a Young diagram has at most one closed idempotent. -/
theorem eq_of_isIdempotentClosure {K : Type*} [Field K] (x v s : Kˣ) (μ : YoungDiagram)
    {Q Q' : ClosedSkein region x v ((s : K) - ((s⁻¹ : Kˣ) : K))}
    (h : IsIdempotentClosure x v s μ Q) (h' : IsIdempotentClosure x v s μ Q') : Q = Q' := by
  obtain ⟨α, h1, h2⟩ := h
  obtain ⟨β, h1', h2'⟩ := h'
  have hK : ∀ (c : Kˣ) {u w : ClosedSkein region x v ((s : K) - ((s⁻¹ : Kˣ) : K))},
      (c : K) • u = (c : K) • w → u = w := fun c _ _ h => smul_right_injective _ c.ne_zero h
  by_cases h0 : closure x v _ μ.cells.card (aistonMortonElement x s μ) = 0
  · rw [h0] at h2 h2'
    exact (hK α (h2.trans (smul_zero _).symm)).trans (hK β (h2'.trans (smul_zero _).symm)).symm
  · have hαβ : (α : K) = β := by
      by_contra hne
      have := congrArg (closure x v _ μ.cells.card) (h1.symm.trans h1')
      rw [map_smul, map_smul, ← sub_eq_zero, ← sub_smul] at this
      exact h0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
    rw [← hαβ, ← h2] at h2'
    exact (hK α h2').symm

section Schur

variable {K : Type*} [Field K] [CharZero K] (x v : Kˣ) {s : Kˣ}

/-- A linear map from the symmetric functions to the skein of the annulus, which keeps products, has
the closed idempotent of each diagram as its value at the determinants of Jacobi and Trudi. -/
lemma exists_linearMap_det (hs : Transcendental ℤ (s : K)) :
    ∃ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x v ((s : K) - ((s⁻¹ : Kˣ) : K)),
      (∀ p q, f (p * q) = mul x v _ (f p) (f q)) ∧
      ∀ (μ : YoungDiagram) (N : ℕ), μ.colLen 0 ≤ N → ∀ Q, IsIdempotentClosure x v s μ Q ↔
        Q = f (Matrix.det (Matrix.of fun i j : Fin N =>
          SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) := by
  obtain ⟨f, hmul, hone, hrow⟩ := exists_map_row v (x := x) hs rfl
  refine ⟨f, hmul, fun μ N hN Q => ?_⟩
  obtain ⟨-, α, hα, hsq⟩ := exists_smul_mul_self x s rfl hs μ
  have h : IsIdempotentClosure x v s μ (f (Matrix.det (Matrix.of fun i j : Fin N =>
      SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))))) := by
    refine ⟨Units.mk0 α hα, ?_, ?_⟩
    · rwa [aistonMortonElement_eq_skeinClass]
    · rw [map_jacobiTrudi v hs rfl hmul hone hrow μ hsq N hN, aistonMortonElement_eq_skeinClass,
        Units.val_mk0, smul_inv_smul₀ hα]
  exact ⟨fun hQ => eq_of_isIdempotentClosure x v s μ hQ h, fun hQ => hQ ▸ h⟩

/-- **The closed idempotents are Schur functions.** Where `s` is transcendental, a linear map from
the symmetric functions to the skein of the annulus keeps products and sends the Schur function of
every Young diagram to its one closed idempotent. -/
theorem exists_linearMap_schur_iff (hs : Transcendental ℤ (s : K)) :
    ∃ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x v ((s : K) - ((s⁻¹ : Kˣ) : K)),
      (∀ p q, f (p * q) = mul x v _ (f p) (f q)) ∧
      ∀ μ Q, IsIdempotentClosure x v s μ Q ↔ Q = f (SymmetricFunction.schur K μ) := by
  obtain ⟨f, hmul, hf⟩ := exists_linearMap_det x v hs
  exact ⟨f, hmul, fun μ => hf μ _ le_rfl⟩

/-- Two cells in a row times one cell are three cells in a row and the hook; two cells in a column
times one cell are the hook and three cells in a column. -/
theorem mul_cell (hs : Transcendental ℤ (s : K))
    {A B C D E F : ClosedSkein region x v ((s : K) - ((s⁻¹ : Kˣ) : K))}
    (hA : IsIdempotentClosure x v s row A) (hB : IsIdempotentClosure x v s column B)
    (hC : IsIdempotentClosure x v s cell C)
    (hD : IsIdempotentClosure x v s (ofRowLens [3] (by decide)) D)
    (hE : IsIdempotentClosure x v s (ofRowLens [2, 1] (by decide)) E)
    (hF : IsIdempotentClosure x v s (ofRowLens [1, 1, 1] (by decide)) F) :
    mul x v _ A C = D + E ∧ mul x v _ B C = E + F := by
  obtain ⟨f, hmul, hf⟩ := exists_linearMap_det x v hs
  have hN (w : List ℕ) (hw : w.SortedGE) : (ofRowLens w hw).colLen 0 ≤ w.length := by
    rw [← not_lt, ← mem_iff_lt_colLen, mem_ofRowLens]
    exact fun ⟨h, _⟩ => lt_irrefl _ h
  rw [(hf _ 1 (hN _ _) A).1 hA, (hf _ 2 (hN _ _) B).1 hB, (hf _ 1 (hN _ _) C).1 hC,
    (hf _ 1 (hN _ _) D).1 hD, (hf _ 2 (hN _ _) E).1 hE, (hf _ 3 (hN _ _) F).1 hF, ← hmul, ← hmul,
    ← map_add, ← map_add]
  have hr (w : List ℕ) (hw : w.SortedGE) (i : ℕ) (hi : i < w.length) :
      (ofRowLens w hw).rowLen i = w[i] := rowLen_ofRowLens ⟨i, hi⟩
  constructor <;> congr 1 <;>
    simp [Matrix.det_fin_two, Matrix.det_fin_three, SymmetricFunction.complete, hr]
  ring

end Schur

/-- The linear form that is `1` on every link is `1` on every closed braid. -/
lemma form_braidClosure {x v : Rˣ} {z : R} (φ : ClosedSkein region x v z →ₗ[R] R)
    (hφ : ∀ L, φ (ClosedSkein.mk x v z L) = 1) {n : ℕ} (β : Braid.BraidGroup n) :
    φ (braidClosure x v z β) = 1 := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (closureClass β)
  rw [braidClosure, ← hL]
  exact hφ L

/-- Some parameters and a linear form that is `1` on every link give every closed idempotent of
the row the value `1` and every one of the column the value `0`; both diagrams have one, so
neither is a solution for the other diagram. -/
theorem value_row_and_column :
    ∃ (x v s : ℚˣ) (φ : ClosedSkein region x v ((s : ℚ) - ((s⁻¹ : ℚˣ) : ℚ)) →ₗ[ℚ] ℚ),
      (∀ L, φ (ClosedSkein.mk x v _ L) = 1) ∧
      (∃ Q, IsIdempotentClosure x v s row Q) ∧ (∃ Q, IsIdempotentClosure x v s column Q) ∧
      (∀ Q, IsIdempotentClosure x v s row Q → φ Q = 1) ∧
      ∀ Q, IsIdempotentClosure x v s column Q → φ Q = 0 := by
  set x : ℚˣ := Units.mk0 2 (by norm_num) with hx
  set s : ℚˣ := Units.mk0 (1 / 2) (by norm_num) with hs
  obtain ⟨φ, hφ⟩ := ClosedSkeinSanity.exists_augmentation x x ((s : ℚ) - ↑s⁻¹) region rfl
    (by rw [hx, hs]; simp)
  have hrow := isIdempotentClosure_row x x s (Units.mk0 (5 / 4) (by norm_num))
    (by rw [hs]; norm_num)
  have hcol := isIdempotentClosure_column x x s (Units.mk0 5 (by norm_num))
    (by rw [hs]; norm_num)
  refine ⟨x, x, s, φ, hφ, ⟨_, hrow⟩, ⟨_, hcol⟩, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨α, h1, h2⟩ := hQ
    have he : φ (closure x x _ row.cells.card (aistonMortonElement x s row)) = 5 / 4 := by
      rw [element_row, closure_one_add, map_add, map_smul, form_braidClosure φ hφ,
        form_braidClosure φ hφ, hx, hs]
      norm_num
    have hsq : aistonMortonElement x s row * aistonMortonElement x s row =
        (5 / 4 : ℚ) • aistonMortonElement x s row := by
      rw [element_row, sq_one_add_smul x s _ _ (by rw [hx, hs]; norm_num)]
      congr 1
      rw [hx, hs]; norm_num
    have hα := congrArg (fun e => φ (closure x x _ row.cells.card e)) (h1.symm.trans hsq)
    simp only [map_smul, he, smul_eq_mul] at hα
    have h3 := congrArg φ h2
    rw [map_smul, he, mul_right_cancel₀ (by norm_num) hα, smul_eq_mul] at h3
    linarith
  · obtain ⟨α, -, h2⟩ := hQ
    have he : φ (closure x x _ column.cells.card (aistonMortonElement x s column)) = 0 := by
      rw [element_column, closure_one_add, map_add, map_smul, form_braidClosure φ hφ,
        form_braidClosure φ hφ, hx, hs]
      norm_num
    have h3 := congrArg φ h2
    rw [map_smul, he, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left α.ne_zero

/-- The multiple has to be invertible: where `2 = 0` and `s = x = 1` the element of a row of two
cells is not zero and its square is, so the row has no closed idempotent, even when the skein of
the annulus is zero. -/
theorem not_isIdempotentClosure_row_of_two_eq_zero [Nontrivial R] (h2 : (2 : R) = 0) (v : Rˣ)
    (Q : ClosedSkein region 1 v (((1 : Rˣ) : R) - ((1⁻¹ : Rˣ) : R))) :
    ¬ IsIdempotentClosure 1 v 1 row Q := by
  rintro ⟨α, hα, -⟩
  have he : aistonMortonElement (R := R) 1 1 row = 1 + (1 : R) • crossing 1 1 row_card := by
    rw [element_row]; simp
  have hsq : aistonMortonElement (R := R) 1 1 row * aistonMortonElement 1 1 row = 0 := by
    rw [he, sq_one_add_smul 1 1 1 row_card (by simp; ring)]
    simp [one_add_one_eq_two, h2]
  rw [hsq] at hα
  have h0 : aistonMortonElement (R := R) 1 1 row = 0 := by
    simpa [smul_smul] using congrArg (fun a => (↑α⁻¹ : R) • a) hα.symm
  -- with `z = 0` the braids act as their permutations
  let P := MonoidAlgebra R (Perm (Fin row.cells.card))
  let f : MonoidAlgebra R (Braid.BraidGroup row.cells.card) →ₐ[R] P :=
    MonoidAlgebra.lift R P _
      ((MonoidAlgebra.of R _).comp (Braid.BraidGroup.toPerm row.cells.card))
  have hf : ∀ a b, skeinRel R (↑(1⁻¹ : Rˣ) : R) (((1 : Rˣ) : R) - ((1⁻¹ : Rˣ) : R))
      row.cells.card a b → f a = f b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    simp [f, Braid.BraidGroup.toPerm_σ]
  have h1 : (RingQuot.liftAlgHom R ⟨f, hf⟩
      (1 + (1 : R) • crossing 1 1 row_card) : P) = RingQuot.liftAlgHom R ⟨f, hf⟩ 0 :=
    congrArg _ (he.symm.trans h0)
  have hne : Braid.BraidGroup.toPerm row.cells.card
      (Braid.BraidGroup.σ (⟨0, by decide⟩ : Fin (row.cells.card - 1))) ≠ 1 := by
    rw [Braid.BraidGroup.toPerm_σ]
    decide
  have hc : RingQuot.liftAlgHom R ⟨f, hf⟩ (crossing 1 1 row_card) = f (MonoidAlgebra.of R _
      (Braid.BraidGroup.σ (⟨0, by decide⟩ : Fin (row.cells.card - 1)))) :=
    RingQuot.liftAlgHom_mkAlgHom_apply (A := MonoidAlgebra R (Braid.BraidGroup row.cells.card)) R f hf _
  erw [map_add, map_one, map_smul, map_zero, hc] at h1
  have h3 := congrArg (fun a : P => a.coeff 1) h1
  rw [Braid.BraidGroup.toPerm_σ] at hne
  simp [P, f, MonoidAlgebra.one_def, Finsupp.single_eq_of_ne' hne] at h3

end Homfly.Annulus.IdempotentClosureSanity

end
