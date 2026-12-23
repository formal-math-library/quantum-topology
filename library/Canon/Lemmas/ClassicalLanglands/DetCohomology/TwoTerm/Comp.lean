import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicativity of the determinant of quasi-isomorphisms

The composite of two quasi-isomorphisms of two-term free complexes is a quasi-isomorphism and its
determinant is the product of the two determinants. The proof compares the block matrix of the
composite with the product of the two block matrices, each extended by an identity block.
-/

open Matrix

namespace DetCohomology

universe u

variable {R : Type u} [CommRing R]

section ThreeBlocks

variable {α β γ α' β' γ' α'' β'' γ'' : Type*}

/-- A matrix given by nine blocks. -/
def blocks₃ (a : Matrix α α' R) (b : Matrix α β' R) (c : Matrix α γ' R) (d : Matrix β α' R)
    (e : Matrix β β' R) (f : Matrix β γ' R) (g : Matrix γ α' R) (h : Matrix γ β' R)
    (i : Matrix γ γ' R) : Matrix ((α ⊕ β) ⊕ γ) ((α' ⊕ β') ⊕ γ') R :=
  fromBlocks (fromBlocks a b d e) (fromRows c f) (fromCols g h) i

/-- The product of two matrices given by nine blocks. -/
theorem blocks₃_mul [Fintype α'] [Fintype β'] [Fintype γ']
    (a : Matrix α α' R) (b : Matrix α β' R) (c : Matrix α γ' R) (d : Matrix β α' R)
    (e : Matrix β β' R) (f : Matrix β γ' R) (g : Matrix γ α' R) (h : Matrix γ β' R)
    (i : Matrix γ γ' R) (a' : Matrix α' α'' R) (b' : Matrix α' β'' R) (c' : Matrix α' γ'' R)
    (d' : Matrix β' α'' R) (e' : Matrix β' β'' R) (f' : Matrix β' γ'' R) (g' : Matrix γ' α'' R)
    (h' : Matrix γ' β'' R) (i' : Matrix γ' γ'' R) :
    blocks₃ a b c d e f g h i * blocks₃ a' b' c' d' e' f' g' h' i' =
      blocks₃ (a * a' + b * d' + c * g') (a * b' + b * e' + c * h') (a * c' + b * f' + c * i')
        (d * a' + e * d' + f * g') (d * b' + e * e' + f * h') (d * c' + e * f' + f * i')
        (g * a' + h * d' + i * g') (g * b' + h * e' + i * h') (g * c' + h * f' + i * i') := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    simp [blocks₃, Matrix.mul_apply, Fintype.sum_sum_type]

omit [CommRing R] in
/-- Exchanging the last two blocks of rows and of columns. -/
theorem blocks₃_submatrix_swap (a : Matrix α α' R) (b : Matrix α β' R) (c : Matrix α γ' R)
    (d : Matrix β α' R) (e : Matrix β β' R) (f : Matrix β γ' R) (g : Matrix γ α' R)
    (h : Matrix γ β' R) (i : Matrix γ γ' R) :
    ((blocks₃ a b c d e f g h i).submatrix (swap₂₃ α γ β) id).submatrix id (swap₂₃ α' γ' β') =
      blocks₃ a c b g i h d f e := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> simp [blocks₃, swap₂₃]

omit [CommRing R] in
/-- Exchanging the last two blocks of columns. -/
theorem blocks₃_submatrix_swap_right (a : Matrix α α' R) (b : Matrix α β' R) (c : Matrix α γ' R)
    (d : Matrix β α' R) (e : Matrix β β' R) (f : Matrix β γ' R) (g : Matrix γ α' R)
    (h : Matrix γ β' R) (i : Matrix γ γ' R) :
    (blocks₃ a b c d e f g h i).submatrix id (swap₂₃ α' γ' β') = blocks₃ a c b d f e g i h := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> simp [blocks₃, swap₂₃]

/-- A nine-block matrix with vanishing lower left blocks is block upper triangular. -/
theorem blocks₃_eq_fromBlocks (a : Matrix α α' R) (b : Matrix α β' R) (c : Matrix α γ' R)
    (d : Matrix β α' R) (e : Matrix β β' R) (f : Matrix β γ' R) (i : Matrix γ γ' R) :
    blocks₃ a b c d e f 0 0 i = fromBlocks (fromBlocks a b d e) (fromRows c f) 0 i := by
  rw [blocks₃, fromCols_zero]

end ThreeBlocks

namespace TwoTerm.Hom

variable {C D E : TwoTerm R} {f : Hom C D} {g : Hom D E}

/-- The extension of the block matrix of `f` by an identity block. -/
def left₃ (E : TwoTerm R) (s : Splitting f) : Matrix ((Fin D.rk₀ ⊕ Fin C.rk₁) ⊕ Fin E.rk₁)
    ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁) R :=
  blocks₃ f.f₀ s.u 0 C.d s.v 0 0 0 1

/-- The extension of the block matrix of `g` by an identity block in the middle. -/
def right₃ (C : TwoTerm R) (t : Splitting g) : Matrix ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁)
    ((Fin D.rk₀ ⊕ Fin C.rk₁) ⊕ Fin E.rk₁) R :=
  blocks₃ g.f₀ 0 t.u 0 1 0 D.d 0 t.v

/-- The row operation used to bring the product of the two extensions to triangular form. -/
def rowOp (f : Hom C D) (E : TwoTerm R) : Matrix ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁)
    ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁) R :=
  blocks₃ 1 0 0 0 1 0 0 (-f.f₁) 1

/-- The column operation used to bring the product of the two extensions to triangular form. -/
def colOp (C : TwoTerm R) (t : Splitting g) : Matrix ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁)
    ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁) R :=
  blocks₃ 1 0 0 0 1 t.v 0 0 1

/-- The block matrix of the composite inside the product of the two extensions. -/
def triangular₃ (s : Splitting f) (t : Splitting g) :
    Matrix ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁) ((Fin C.rk₀ ⊕ Fin E.rk₁) ⊕ Fin D.rk₁) R :=
  fromBlocks ((f.comp g).block (g.f₀ * s.u * t.v + t.u) (s.v * t.v))
    (fromRows (g.f₀ * s.u) s.v) 0 (-1)

/-- After elementary operations the product of the extensions is triangular. -/
theorem rowOp_mul_colOp (s : Splitting f) (t : Splitting g) :
    rowOp f E * (right₃ C t * left₃ E s) * colOp C t =
      (triangular₃ s t).submatrix id (swap₂₃ _ _ _) := by
  have h₁ : D.d * f.f₀ - f.f₁ * C.d = 0 := by rw [f.comm, sub_self]
  have h₂ : D.d * s.u - f.f₁ * s.v = -1 := by rw [← neg_sub, s.section_eq]
  rw [triangular₃, block, ← blocks₃_eq_fromBlocks, blocks₃_submatrix_swap_right, rowOp, right₃,
    left₃, colOp, blocks₃_mul, blocks₃_mul, blocks₃_mul]
  simp [Hom.comp, neg_add_eq_sub, h₁, h₂]

/-- The section of the cone of a composite. -/
theorem section_comp (s : Splitting f) (t : Splitting g) :
    (f.comp g).f₁ * (s.v * t.v) - E.d * (g.f₀ * s.u * t.v + t.u) = 1 := by
  calc (f.comp g).f₁ * (s.v * t.v) - E.d * (g.f₀ * s.u * t.v + t.u)
      = g.f₁ * ((f.f₁ * s.v - D.d * s.u) * t.v) - E.d * t.u := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]
        simp only [Hom.comp, ← Matrix.mul_assoc]
        rw [g.comm]
        abel
    _ = 1 := by rw [s.section_eq, Matrix.one_mul, t.section_eq]

/-- The left factor is invertible. -/
theorem exists_inverse_left₃ (s : Splitting f) :
    ∃ J : Matrix ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁) ((Fin D.rk₀ ⊕ Fin C.rk₁) ⊕ Fin E.rk₁) R,
      left₃ E s * J = 1 ∧ J * left₃ E s = 1 := by
  refine ⟨fromBlocks s.inv 0 0 1, ?_, ?_⟩ <;>
    simp [left₃, blocks₃_eq_fromBlocks, fromRows_zero, fromBlocks_multiply,
      ← block.eq_def, s.block_mul_inv, s.inv_mul_block]

/-- The right factor is a renaming of the block matrix of `g` plus an identity block. -/
theorem right₃_eq (t : Splitting g) :
    right₃ C t = ((fromBlocks (g.block t.u t.v) 0 0 1).submatrix (swap₂₃ _ _ _) id).submatrix
      id (swap₂₃ _ _ _) := by
  rw [show fromBlocks (g.block t.u t.v) 0 0 (1 : Matrix (Fin C.rk₁) (Fin C.rk₁) R) =
    blocks₃ g.f₀ t.u 0 D.d t.v 0 0 0 1 by
      rw [blocks₃_eq_fromBlocks, fromRows_zero, block], blocks₃_submatrix_swap, right₃]

/-- The right factor is invertible. -/
theorem exists_inverse_right₃ (t : Splitting g) :
    ∃ J : Matrix ((Fin D.rk₀ ⊕ Fin C.rk₁) ⊕ Fin E.rk₁) ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁) R,
      right₃ C t * J = 1 ∧ J * right₃ C t = 1 := by
  refine ⟨((fromBlocks t.inv 0 0 1).submatrix (swap₂₃ _ _ _) id).submatrix id (swap₂₃ _ _ _),
    ?_, ?_⟩ <;>
    simp [right₃_eq, submatrix_submatrix, submatrix_mul_equiv, fromBlocks_multiply,
      t.block_mul_inv, t.inv_mul_block]

/-- The composite of two quasi-isomorphisms is split by the composed section. -/
theorem exists_splitting_comp (s : Splitting f) (t : Splitting g) :
    ∃ w : Splitting (f.comp g), w.u = g.f₀ * s.u * t.v + t.u ∧ w.v = s.v * t.v := by
  obtain ⟨J₁, hJ₁, hJ₁'⟩ := exists_inverse_left₃ (E := E) s
  obtain ⟨J₂, hJ₂, hJ₂'⟩ := exists_inverse_right₃ (C := C) t
  let P : Matrix ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁) ((Fin E.rk₀ ⊕ Fin C.rk₁) ⊕ Fin D.rk₁) R :=
    blocks₃ 1 0 0 0 1 0 0 f.f₁ 1
  let Q : Matrix ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁) ((Fin C.rk₀ ⊕ Fin D.rk₁) ⊕ Fin E.rk₁) R :=
    blocks₃ 1 0 0 0 1 (-t.v) 0 0 1
  have hr : rowOp f E * P = 1 ∧ P * rowOp f E = 1 := by
    constructor <;> rw [rowOp, blocks₃_mul] <;> simp [blocks₃, fromCols_zero, fromRows_zero]
  have hc : colOp C t * Q = 1 ∧ Q * colOp C t = 1 := by
    constructor <;> rw [colOp, blocks₃_mul] <;> simp [blocks₃, fromCols_zero, fromRows_zero]
  let J := Q * (J₁ * J₂) * P
  let J' := J.submatrix (swap₂₃ (Fin C.rk₀) (Fin D.rk₁) (Fin E.rk₁)).symm id
  have hP : (triangular₃ s t).submatrix id (swap₂₃ _ _ _) * J = 1 := by
    rw [← rowOp_mul_colOp]
    simp only [J, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (colOp C t), hc.1, Matrix.one_mul, ← Matrix.mul_assoc (left₃ E s), hJ₁,
      Matrix.one_mul, ← Matrix.mul_assoc (right₃ C t), hJ₂, Matrix.one_mul, hr.1]
  have hP' : J * (triangular₃ s t).submatrix id (swap₂₃ _ _ _) = 1 := by
    rw [← rowOp_mul_colOp]
    simp only [J, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (rowOp f E), hr.2, Matrix.one_mul, ← Matrix.mul_assoc J₂, hJ₂',
      Matrix.one_mul, ← Matrix.mul_assoc J₁, hJ₁', Matrix.one_mul, hc.2]
  have h₁ : triangular₃ s t * J' = 1 := by
    rw [← hP, ← submatrix_id_id (_ * J), submatrix_mul _ J id
      (swap₂₃ (Fin C.rk₀) (Fin D.rk₁) (Fin E.rk₁)).symm id (Equiv.bijective _)]
    simp [J', submatrix_submatrix]
  have h₂ : J' * triangular₃ s t = 1 := by
    have h := congrArg (fun X => X.submatrix (swap₂₃ (Fin C.rk₀) (Fin D.rk₁) (Fin E.rk₁)).symm
      (swap₂₃ (Fin C.rk₀) (Fin D.rk₁) (Fin E.rk₁)).symm) hP'
    rw [submatrix_one_equiv, submatrix_mul J _ _ id _ Function.bijective_id] at h
    simpa [J', submatrix_submatrix] using h
  obtain ⟨a, b, c, d, hJ'⟩ : ∃ a b c d, J' = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks J').symm⟩
  rw [hJ', triangular₃, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h₁ h₂
  have hc0 : c = 0 := by simpa using h₁.2.2.1
  refine ⟨⟨_, _, a, section_comp s t, ?_, ?_⟩, rfl, rfl⟩
  · simpa [hc0] using h₁.1
  · simpa using h₂.1

/-- The composite of two quasi-isomorphisms is one. -/
theorem IsQuis.comp (hf : f.IsQuis) (hg : g.IsQuis) : (f.comp g).IsQuis := by
  obtain ⟨s⟩ := hf
  obtain ⟨t⟩ := hg
  obtain ⟨w, -, -⟩ := exists_splitting_comp s t
  exact ⟨w⟩

/-- The determinant is multiplicative. -/
theorem det_comp (hf : f.IsQuis) (hg : g.IsQuis) : (f.comp g).det = f.det * g.det := by
  nontriviality R
  obtain ⟨s⟩ := hf
  obtain ⟨t⟩ := hg
  obtain ⟨w, hu, hv⟩ := exists_splitting_comp s t
  have hfr := s.rank_eq
  have hgr := t.rank_eq
  have hwr := w.rank_eq
  let N := C.rk₀ + D.rk₁ + E.rk₁
  have k₁ : D.rk₀ + C.rk₁ + E.rk₁ = N := by omega
  have k₂ : E.rk₀ + C.rk₁ + D.rk₁ = N := by omega
  have k₃ : E.rk₀ + D.rk₁ + C.rk₁ = N := by omega
  have k₄ : D.rk₀ + E.rk₁ + C.rk₁ = N := by omega
  have k₅ : C.rk₀ + E.rk₁ + D.rk₁ = N := by omega
  have hop := congrArg (numberedDet (numbering₃ k₂) (numbering₃ (rfl : _ = N)))
    (rowOp_mul_colOp s t)
  rw [numberedDet_mul _ (numbering₃ rfl), numberedDet_mul _ (numbering₃ k₂),
    numberedDet_mul _ (numbering₃ k₁), numberedDet_self, numberedDet_self,
    numberedDet_swap₂₃_right _ k₅, triangular₃, ← hu, ← hv,
    numberedDet_numbering₃_fromBlocks hwr rfl, right₃_eq, numberedDet_swap₂₃_right _ k₄,
    numberedDet_swap₂₃_left _ k₃, numberedDet_numbering₃_fromBlocks hgr rfl, left₃,
    blocks₃_eq_fromBlocks, numberedDet_numbering₃_fromBlocks hfr rfl] at hop
  have hE₁ : (rowOp f E).det = 1 := by
    rw [rowOp, blocks₃, fromRows_zero, det_fromBlocks_zero₁₂, fromBlocks_one]
    simp
  have hE₂ : (colOp C t).det = 1 := by
    rw [colOp, blocks₃, fromCols_zero, det_fromBlocks_zero₂₁, fromBlocks_one]
    simp
  rw [hE₁, hE₂, det_one, det_one, det_neg, Fintype.card_fin, det_one] at hop
  rw [det_eq s, det_eq t, det_eq w, blockDet, blockDet, blockDet, dif_pos hfr, dif_pos hgr,
    dif_pos hwr]
  simp only [block] at hop ⊢
  set F := numberedDet (numbering₂ hfr) (numbering₂ rfl) (fromBlocks f.f₀ s.u C.d s.v)
  set G := numberedDet (numbering₂ hgr) (numbering₂ rfl) (fromBlocks g.f₀ t.u D.d t.v)
  set H := numberedDet (numbering₂ hwr) (numbering₂ rfl) (fromBlocks (f.comp g).f₀ w.u C.d w.v)
  simp only [mul_one, one_mul] at hop
  generalize C.rk₁ = n at hop ⊢
  generalize D.rk₁ = m at hop ⊢
  generalize E.rk₁ = l at hop ⊢
  have sq : ∀ e : ℕ, ((-1 : R) ^ e) * (-1) ^ e = 1 := fun e => by rw [← mul_pow]; simp
  calc sign R n l * H
      = sign R n l * ((-1) ^ (m * l) * (-1) ^ m) * ((-1) ^ (m * l) * ((-1) ^ m * H)) := by
        rw [show sign R n l * ((-1) ^ (m * l) * (-1) ^ m) * ((-1) ^ (m * l) * ((-1) ^ m * H)) =
          sign R n l * (((-1) ^ (m * l) * (-1) ^ (m * l)) * ((-1) ^ m * (-1) ^ m)) * H by ring,
          sq, sq, mul_one, mul_one]
    _ = sign R n m * F * (sign R m l * G) := by
        rw [show (-1 : R) ^ (m * l) * ((-1) ^ m * H) =
          ((-1) ^ (n * l) * ((-1) ^ (n * m) * G)) * F by linear_combination -hop]
        simp only [sign, Nat.mul_add, mul_one, pow_add]
        linear_combination ((-1 : R) ^ (m * l) * (-1) ^ m * (-1) ^ (n * m) * (-1) ^ n *
          G * F) * sq (n * l)

end TwoTerm.Hom

end DetCohomology
