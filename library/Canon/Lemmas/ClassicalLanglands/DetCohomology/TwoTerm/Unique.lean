import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Criterion
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Extension

/-!
# The determinant is determined by its properties

A determinant gives to each quasi-isomorphism of two-term complexes of free modules an element of
the ring, as the action on determinant lines does in standard generators: composites go to products,
an isomorphism `f` goes to `det f₀ / det f₁`, and an acyclic summand `R^k = R^k` has a fixed value.
There is exactly one, by the theorem of Knudsen and Mumford for these complexes; it is the number of
`Matrix.IsTwoTermDet`.

## Main definitions

* `DetCohomology.TwoTerm.IsDeterminant`: the properties of a determinant.

## Main results

* `DetCohomology.TwoTerm.isDeterminant_det`: there is one.
* `DetCohomology.TwoTerm.IsDeterminant.eq`: there is only one.
* `DetCohomology.TwoTerm.isTwoTermDet_iff`: `Matrix.IsTwoTermDet` is it.
-/

open Matrix

namespace DetCohomology.TwoTerm

universe u

variable {R : Type u} [CommRing R]

/-- The sum of a complex and the acyclic complex `1 : R^k → R^k`. -/
abbrev addCone (C : TwoTerm R) (k : ℕ) : TwoTerm R := extension C ⟨k, k, 1⟩ 0

namespace Hom

/-- The inclusion of a complex in its sum with the acyclic complex `1 : R^k → R^k`. -/
def inl (C : TwoTerm R) (k : ℕ) : Hom C (C.addCone k) where
  f₀ := (fromRows 1 0).submatrix finSumFinEquiv.symm id
  f₁ := (fromRows 1 0).submatrix finSumFinEquiv.symm id
  comm := by
    rw [submatrix_mul_equiv, fromBlocks_mul_fromRows]
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;> simp [Matrix.mul_apply, Matrix.one_apply]

/-- The projection of the sum with an acyclic complex. -/
def fst (C : TwoTerm R) (k : ℕ) : Hom (C.addCone k) C where
  f₀ := (fromCols 1 0).submatrix id finSumFinEquiv.symm
  f₁ := (fromCols 1 0).submatrix id finSumFinEquiv.symm
  comm := by
    rw [submatrix_mul_equiv, fromCols_mul_fromBlocks]
    ext i j
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j <;> simp [Matrix.mul_apply, Matrix.one_apply]

/-- The projection is a retraction of the inclusion. -/
theorem inl_comp_fst (C : TwoTerm R) (k : ℕ) : (inl C k).comp (fst C k) = .id C := by
  ext i j <;> simp [Hom.comp, inl, fst, Hom.id, submatrix_mul_equiv, fromCols_mul_fromRows]

/-- The inclusion of a deformation retract and the retraction are quasi-isomorphisms. -/
theorem isQuis_of_retraction {C D : TwoTerm R} {i : Hom C D} {p : Hom D C}
    (h : Matrix (Fin D.rk₀) (Fin D.rk₁) R) (hpi : i.comp p = .id C)
    (h₀ : i.f₀ * p.f₀ + h * D.d = 1) (h₁ : i.f₁ * p.f₁ + D.d * h = 1) (hi : h * i.f₁ = 0)
    (hp : p.f₀ * h = 0) : i.IsQuis ∧ p.IsQuis := by
  have e₀ : p.f₀ * i.f₀ = 1 := congrArg Hom.f₀ hpi
  have e₁ : p.f₁ * i.f₁ = 1 := congrArg Hom.f₁ hpi
  rw [add_comm] at h₁
  refine ⟨⟨⟨-h, p.f₁, fromBlocks p.f₀ 0 (-D.d) i.f₁, ?_, ?_, ?_⟩⟩,
    ⟨⟨0, i.f₁, fromBlocks i.f₀ h (-C.d) p.f₁, ?_, ?_, ?_⟩⟩⟩
  · simpa [add_comm] using h₁
  · simp [block, fromBlocks_multiply, h₀, e₁, hi, p.comm]
  · simp [block, fromBlocks_multiply, e₀, hp, i.comm, h₁]
  · simp [e₁]
  · simp [block, fromBlocks_multiply, e₀, hp, i.comm, add_comm (i.f₁ * _), h₁]
  · simp [block, fromBlocks_multiply, h₀, e₁, hi, p.comm]

/-- Adding an acyclic summand is a quasi-isomorphism. -/
theorem isQuis_inl (C : TwoTerm R) (k : ℕ) : (inl C k).IsQuis ∧ (fst C k).IsQuis := by
  let e {a b : ℕ} := (finSumFinEquiv (m := a) (n := b)).symm
  have hip (a b : ℕ) : (fromRows 1 0 : Matrix (Fin a ⊕ Fin b) (Fin a) R).submatrix e id *
      (fromCols 1 0 : Matrix (Fin a) (Fin a ⊕ Fin b) R).submatrix id e =
        (fromBlocks 1 0 0 0).submatrix e e := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.zero_mul]
  have h₁ {a b : ℕ} : (fromBlocks 1 0 0 1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R).submatrix
      e e = 1 := by
    rw [fromBlocks_one, submatrix_one_equiv]
  have key {a b : ℕ} {M N : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R} (hM : M = fromBlocks 1 0 0 0)
      (hN : N = fromBlocks 0 0 0 1) : M.submatrix e e + N.submatrix e e = 1 := by
    subst hM hN
    have h := fromBlocks_add (1 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin a) (Fin b) R)
      (0 : Matrix (Fin b) (Fin a) R) (0 : Matrix (Fin b) (Fin b) R) 0 0 0 1
    simp only [add_zero, zero_add] at h
    rw [← h₁, ← h]
    rfl
  refine isQuis_of_retraction ((fromBlocks 0 0 0 1).submatrix e e) (inl_comp_fst C k) ?_ ?_ ?_ ?_
  · exact (congrArg₂ _ (hip _ _) (submatrix_mul_equiv _ _ _ _ _)).trans
      (key rfl (by simp [fromBlocks_multiply]))
  · exact (congrArg₂ _ (hip _ _) (submatrix_mul_equiv _ _ _ _ _)).trans
      (key rfl (by simp [fromBlocks_multiply]))
  · refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    simp [fromBlocks_mul_fromRows]
  · refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    simp [fromCols_mul_fromBlocks]

/-- An isomorphism is a quasi-isomorphism. -/
theorem isQuis_of_inverse {C D : TwoTerm R} (f : Hom C D) {a₀ : Matrix (Fin C.rk₀) (Fin D.rk₀) R}
    {a₁ : Matrix (Fin C.rk₁) (Fin D.rk₁) R} (h₀ : f.f₀ * a₀ = 1) (h₀' : a₀ * f.f₀ = 1)
    (h₁ : f.f₁ * a₁ = 1) (h₁' : a₁ * f.f₁ = 1) : f.IsQuis := by
  let p : Hom D C := ⟨a₀, a₁, by
    calc C.d * a₀ = a₁ * f.f₁ * C.d * a₀ := by rw [h₁', Matrix.one_mul]
      _ = a₁ * D.d := by
        rw [Matrix.mul_assoc a₁, ← f.comm, Matrix.mul_assoc, Matrix.mul_assoc, h₀, Matrix.mul_one]⟩
  exact (isQuis_of_retraction (i := f) (p := p) 0 (Hom.ext h₀' h₁') (by simpa using h₀)
    (by simpa using h₁) (Matrix.zero_mul _) (Matrix.mul_zero _)).1

end Hom

open Hom

/-- The rule `Δ` is a *determinant* for quasi-isomorphisms of two-term complexes of free modules:
the action on determinant lines, in standard generators. -/
structure IsDeterminant (Δ : ∀ {C D : TwoTerm R}, Hom C D → R) : Prop where
  /-- A composite goes to the product. -/
  comp : ∀ {C D E : TwoTerm R} {f : Hom C D} {g : Hom D E}, f.IsQuis → g.IsQuis →
    Δ (f.comp g) = Δ f * Δ g
  /-- An isomorphism `f` goes to `det f₀ / det f₁`. -/
  iso : ∀ {n₀ n₁ : ℕ} {d d' : Matrix (Fin n₁) (Fin n₀) R} (f : Hom ⟨n₀, n₁, d⟩ ⟨n₀, n₁, d'⟩),
    IsUnit f.f₀.det → IsUnit f.f₁.det → Δ f * f.f₁.det = f.f₀.det
  /-- The inclusion of `C` in the sum of `C` and `1 : R^k → R^k` goes to `(-1) ^ k`: the sign chooses
  the generator of `L ⊗ L⁻¹`, for `L` in degree `k` and `L⁻¹ ⊗ L = R` by evaluation. -/
  sum : ∀ (C : TwoTerm R) (k : ℕ), Δ (inl C k) = (-1) ^ k

/-- Two determinants agree on isomorphisms. -/
theorem IsDeterminant.eq_of_inverse {Δ Δ' : ∀ {C D : TwoTerm R}, Hom C D → R}
    (h : IsDeterminant Δ) (h' : IsDeterminant Δ') {C D : TwoTerm R} (f : Hom C D)
    (r₀ : C.rk₀ = D.rk₀) (r₁ : C.rk₁ = D.rk₁)
    {a₀ : Matrix (Fin C.rk₀) (Fin D.rk₀) R} {a₁ : Matrix (Fin C.rk₁) (Fin D.rk₁) R}
    (h₀ : f.f₀ * a₀ = 1) (h₁ : f.f₁ * a₁ = 1) : Δ f = Δ' f := by
  obtain ⟨n₀, n₁, d⟩ := C
  obtain ⟨m₀, m₁, d'⟩ := D
  obtain rfl : n₀ = m₀ := r₀
  obtain rfl : n₁ = m₁ := r₁
  have u₀ := IsUnit.of_mul_eq_one a₀.det (by rw [← det_mul, h₀, det_one])
  have u₁ := IsUnit.of_mul_eq_one a₁.det (by rw [← det_mul, h₁, det_one])
  exact u₁.mul_right_cancel ((h.iso f u₀ u₁).trans (h'.iso f u₀ u₁).symm)

/-- There is only one determinant. -/
theorem IsDeterminant.eq {Δ Δ' : ∀ {C D : TwoTerm R}, Hom C D → R} (h : IsDeterminant Δ)
    (h' : IsDeterminant Δ') {C D : TwoTerm R} {f : Hom C D} (hf : f.IsQuis) : Δ f = Δ' f := by
  nontriviality R
  obtain ⟨s⟩ := hf
  let e {a b : ℕ} := (finSumFinEquiv (m := a) (n := b)).symm
  let g : Hom (C.addCone D.rk₁) (D.addCone C.rk₁) :=
    { f₀ := (f.block s.u s.v).submatrix e e
      f₁ := (fromBlocks f.f₁ (D.d * s.u) 1 s.v).submatrix e e
      comm := by
        refine (submatrix_mul_equiv _ _ _ _ _).trans
          (Eq.trans ?_ (submatrix_mul_equiv _ _ _ _ _).symm)
        rw [block, fromBlocks_multiply, fromBlocks_multiply]
        simp [f.comm, e] }
  have h₀ : g.f₀ * s.inv.submatrix e e = 1 := by
    refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    rw [s.block_mul_inv, submatrix_one_equiv]
  have h₀' : s.inv.submatrix e e * g.f₀ = 1 := by
    refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    rw [s.inv_mul_block, submatrix_one_equiv]
  have hs := s.section_eq
  have h₁ : g.f₁ * (fromBlocks s.v (1 - s.v * f.f₁) (-1) f.f₁).submatrix e e = 1 := by
    refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    have h : f.f₁ * (1 - s.v * f.f₁) + D.d * s.u * f.f₁ = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_add, ← Matrix.sub_mul, hs,
        Matrix.one_mul, sub_self]
    rw [fromBlocks_multiply, h]
    simp [← sub_eq_add_neg, hs]
  have h₁' : (fromBlocks s.v (1 - s.v * f.f₁) (-1) f.f₁).submatrix e e * g.f₁ = 1 := by
    refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
    have h : s.v * (D.d * s.u) + (1 - s.v * f.f₁) * s.v = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub, add_comm,
        ← sub_sub_eq_add_sub, ← Matrix.mul_sub, hs, Matrix.mul_one, sub_self]
    rw [fromBlocks_multiply, h]
    simp [neg_add_eq_sub, hs]
  have hg := isQuis_of_inverse g h₀ h₀' h₁ h₁'
  have hfac : ((inl C D.rk₁).comp g).comp (fst D C.rk₁) = f := by
    have key {a b c d : ℕ} (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) R) :
        (fromCols 1 0 : Matrix (Fin a) (Fin a ⊕ Fin b) R).submatrix id e *
          (M.submatrix e e * (fromRows 1 0 : Matrix (Fin c ⊕ Fin d) (Fin c) R).submatrix e id) =
            M.toBlocks₁₁ := by
      rw [submatrix_mul_equiv, submatrix_mul_equiv, ← fromBlocks_toBlocks M,
        fromBlocks_mul_fromRows, fromCols_mul_fromRows]
      simp
    exact Hom.ext ((key _).trans (toBlocks_fromBlocks₁₁ ..))
      ((key _).trans (toBlocks_fromBlocks₁₁ ..))
  have hi := (isQuis_inl C D.rk₁).1
  have hp := isQuis_inl D C.rk₁
  have hid (Δ : ∀ {C D : TwoTerm R}, Hom C D → R) (h : IsDeterminant Δ) : Δ (.id D) = 1 := by
    simpa [Hom.id] using h.iso (.id D) (by simp [Hom.id]) (by simp [Hom.id])
  have hfst : Δ (fst D C.rk₁) = Δ' (fst D C.rk₁) := by
    have e := h.comp hp.1 hp.2
    have e' := h'.comp hp.1 hp.2
    rw [inl_comp_fst, hid _ h, h.sum] at e
    rw [inl_comp_fst, hid _ h', h'.sum] at e'
    exact (IsUnit.of_mul_eq_one _ e.symm).mul_left_cancel (e.symm.trans e')
  rw [← hfac, h.comp (hi.comp hg) hp.2, h'.comp (hi.comp hg) hp.2, h.comp hi hg, h'.comp hi hg,
    h.sum, h'.sum, hfst, h.eq_of_inverse h' g (C := C.addCone D.rk₁) s.rank_eq.symm (add_comm _ _)
      h₀ h₁]

/-- The determinant of the inclusion of zero in the acyclic complex `1 : R^k → R^k`. -/
theorem det_zero_cone (k : ℕ) (f : Hom (⟨0, 0, 0⟩ : TwoTerm R) ⟨k, k, 1⟩) :
    f.IsQuis ∧ f.det = (-1) ^ k := by
  let s : Splitting f :=
    { u := -1
      v := 0
      inv := fromBlocks 0 0 (-1) 0
      section_eq := by simp
      block_mul_inv := by
        ext i j
        rcases i with i | i
        · rcases j with j | j
          · simp [block, fromBlocks_multiply, Matrix.one_apply]
          · exact j.elim0
        · exact i.elim0
      inv_mul_block := by
        ext i j
        rcases i with i | i
        · exact i.elim0
        · rcases j with j | j
          · exact j.elim0
          · simp [block, fromBlocks_multiply, Matrix.one_apply] }
  refine ⟨⟨s⟩, ?_⟩
  have h : (⟨k, k, 1⟩ : TwoTerm R).rk₀ + (⟨0, 0, 0⟩ : TwoTerm R).rk₁ =
      (⟨0, 0, 0⟩ : TwoTerm R).rk₀ + (⟨k, k, 1⟩ : TwoTerm R).rk₁ := by simp
  have hM : (f.block s.u s.v).submatrix (numbering₂ h).symm (numbering₂ rfl).symm = -1 := by
    ext i j
    obtain ⟨i, rfl⟩ := (numbering₂ h).surjective i
    obtain ⟨j, rfl⟩ := (numbering₂ rfl).surjective j
    rcases i with i | i
    · rcases j with j | j
      · exact j.elim0
      · rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp [block, s, Matrix.one_apply, numbering₂, Fin.ext_iff]
        rfl
    · exact i.elim0
  rw [det_eq s, blockDet, dif_pos h, numberedDet, hM, det_neg]
  simp [sign]

/-- The determinant computed from the cone is one. -/
theorem isDeterminant_det : IsDeterminant (R := R) Hom.det where
  comp := det_comp
  iso {n₀ n₁ d d'} f h₀ h₁ := by
    have h : IsTwoTermDet d d' f.f₀ f.f₁ (f.f₀.det * (f.f₁⁻¹).det) := by
      refine ⟨f.comm, rfl, 0, f.f₁⁻¹, by simp [mul_nonsing_inv _ h₁],
        h₀.mul (isUnit_nonsing_inv_det _ h₁), ?_⟩
      rw [(Nat.even_mul_succ_self n₁).neg_one_pow, one_mul, ← det_fromBlocks_zero₁₂ f.f₀ d f.f₁⁻¹]
      exact (det_submatrix_equiv_self finSumFinEquiv.symm _).symm
    rw [(f.isQuis_and_det_eq_of_isTwoTermDet h).2, mul_assoc, ← det_mul, nonsing_inv_mul _ h₁,
      det_one, mul_one]
  sum C k := by
    let z : TwoTerm R := ⟨0, 0, 0⟩
    have hz : (extension C z 0).d = C.d := by
      ext i j
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases i with i | i
      · rcases j with j | j
        · simp
          rfl
        · exact j.elim0
      · exact i.elim0
    let F : Hom (extension C z 0) (C.addCone k) :=
      ⟨(inl C k).f₀, (inl C k).f₁, (inl C k).comm.trans (congrArg (_ * ·) hz.symm)⟩
    obtain ⟨hc, hd⟩ := det_zero_cone (R := R) k ⟨0, 0, by ext i j; exact j.elim0⟩
    have hF := (det_ext (F := F) (f' := .id C) (g₀ := 0) (g₁ := 0) ⟨?_, ?_⟩ ⟨splittingId C⟩ hc).2
    · have hI {d : Matrix (Fin C.rk₁) (Fin C.rk₀) R} (h : d = C.d)
          (F : Hom ⟨C.rk₀, C.rk₁, d⟩ (C.addCone k)) (h₀ : F.f₀ = (inl C k).f₀)
          (h₁ : F.f₁ = (inl C k).f₁) : F.det = (inl C k).det := by
        subst h
        exact congrArg Hom.det (Hom.ext h₀ h₁)
      have hs : (-1 : R) ^ (C.rk₁ * (k + k)) = 1 := ((Even.add_self k).mul_left _).neg_one_pow
      rw [← hI hz F rfl rfl, ← hd]
      simpa [extSign, z, hs, det_id] using hF
    · ext i j
      rcases j with j | j
      · rcases i with i | i
        · simp [F, inl, Hom.id]
          rfl
        · simp [F, inl, Hom.id]
      · exact j.elim0
    · ext i j
      rcases j with j | j
      · rcases i with i | i
        · simp [F, inl, Hom.id]
          rfl
        · simp [F, inl, Hom.id]
      · exact j.elim0

/-- **The relation `Matrix.IsTwoTermDet` is the determinant of Knudsen and Mumford**: the number `δ`
is in this relation to a map of complexes exactly when the map is a quasi-isomorphism and `δ` is the
value of every determinant on it. -/
theorem isTwoTermDet_iff [Nontrivial R] {C D : TwoTerm R} (f : Hom C D) {δ : R} :
    IsTwoTermDet C.d D.d f.f₀ f.f₁ δ ↔ f.IsQuis ∧
      ∀ Δ : ∀ {C D : TwoTerm R}, Hom C D → R, IsDeterminant Δ → Δ f = δ := by
  refine ⟨fun h => ?_, fun ⟨h, hδ⟩ => ?_⟩
  · obtain ⟨hf, rfl⟩ := f.isQuis_and_det_eq_of_isTwoTermDet h
    exact ⟨hf, fun Δ hΔ => hΔ.eq isDeterminant_det hf⟩
  · obtain rfl := hδ _ isDeterminant_det
    exact f.isTwoTermDet_det h h.some.rank_eq

end DetCohomology.TwoTerm
