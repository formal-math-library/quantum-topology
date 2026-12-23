import Canon.Lemmas.GeometricCanonicalBasis.SequencePoints

/-!
# Exact sequences of representations of a graph: tests

* `range_inc_eq_ker_proj`: at every point of the base the sequence is exact in the middle.
* `existsUnique_of_stable`: a family of sequences is the same as a family of representations on the
  middle with an exact sequence of vector bundles that it stabilises, the form of the source.
* `existsUnique_units`, `exists_units`: the families with the same representation on the middle and
  the same image are a torsor under the pairs of families of invertible matrices.
* `exists_of_block`: block triangular matrices give exact sequences, with the diagonal blocks on the
  two ends.
* `inc_ne_zero`: there is no exact sequence in which the first homomorphism is zero, unless its
  source is zero.
* `pointMatrix_mid_eq_zero`: an arrow acts by zero if it starts at a vertex where the subspace is
  everything and ends at one where it is zero.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.RepSequence

universe u

open CategoryTheory Opposite AlgebraicGeometry

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {S S' : Scheme.{u}}

/-- At every point of the base the sequence of vector spaces is exact in the middle. -/
theorem range_inc_eq_ker_proj (q : RepSequence out inn k t w S) (i : I) (s : S) :
    ((q.inc i).map (S.evaluation ⊤ s trivial)).mulVecLin.range =
      ((q.proj i).map (S.evaluation ⊤ s trivial)).mulVecLin.ker := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, q.proj_mul_inc, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
  · have h₁ := LinearMap.finrank_range_of_inj (f := Matrix.mulVecLin _) (q.injective i s)
    have h₂ := ((q.proj i).map (S.evaluation ⊤ s trivial)).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (q.surjective i s), finrank_top] at h₂
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₁ h₂
    rw [h₁]
    exact (Nat.add_left_cancel h₂).symm

/-- Given an exact sequence of vector bundles at every vertex, a family of representations on the
middle stabilises the subbundles if and only if it belongs, with these sequences, to a family of
exact sequences of representations, and then this family is unique. -/
theorem existsUnique_of_stable (x : S ⟶ repSpace out inn k (t + w))
    (inc : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(S, ⊤))
    (proj : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(S, ⊤)) (h₀ : ∀ i, proj i * inc i = 0)
    (h₁ : ∀ i s, Function.Injective ((inc i).map (S.evaluation ⊤ s trivial)).mulVec)
    (h₂ : ∀ i s, Function.Surjective ((proj i).map (S.evaluation ⊤ s trivial)).mulVec) :
    (∀ h, proj (inn h) * pointMatrix x h * inc (out h) = 0) ↔
      ∃! q : RepSequence out inn k t w S, q.mid = x ∧ q.inc = inc ∧ q.proj = proj := by
  refine ⟨existsUnique x inc proj h₀ h₁ h₂, ?_⟩
  rintro ⟨q, ⟨rfl, rfl, rfl⟩, -⟩ h
  rw [q.proj_mul_mid, Matrix.mul_assoc, h₀, Matrix.mul_zero]

/-- Two families of exact sequences with the same image of `W` at a vertex differ there by exactly
one pair of invertible matrices of functions, on `W` and on `T`. -/
theorem existsUnique_units (q q' : RepSequence out inn k t w S) (i : I)
    (h : ∀ s, ((q.inc i).map (S.presheaf.germ ⊤ s trivial)).mulVecLin.range =
      ((q'.inc i).map (S.presheaf.germ ⊤ s trivial)).mulVecLin.range) :
    ∃! g : (Matrix (Fin (w i)) (Fin (w i)) Γ(S, ⊤))ˣ × (Matrix (Fin (t i)) (Fin (t i)) Γ(S, ⊤))ˣ,
      q.inc i * g.1.val = q'.inc i ∧ g.2.val * q.proj i = q'.proj i := by
  have h₀ {q q' : RepSequence out inn k t w S}
      (h : ∀ s, ((q'.inc i).map (S.presheaf.germ ⊤ s trivial)).mulVecLin.range ≤
        ((q.inc i).map (S.presheaf.germ ⊤ s trivial)).mulVecLin.range) :
      q.proj i * q'.inc i = 0 := by
    refine Matrix.ext fun a b => section_ext fun s => ?_
    obtain ⟨v, hv⟩ := h s ⟨Pi.single b 1, rfl⟩
    have e := congrArg (fun M => (M.map (S.presheaf.germ ⊤ s trivial)).mulVec v) (q.proj_mul_inc i)
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at e
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hv
    rw [hv, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mulVec_single_one,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e
    exact (congrFun e a).trans (map_zero _).symm
  have hc : Fintype.card (Fin ((t + w) i)) = Fintype.card (Fin (t i)) + Fintype.card (Fin (w i)) :=
    by simp only [Fintype.card_fin]; rfl
  have key₁ {q q' : RepSequence out inn k t w S} (h : q.proj i * q'.inc i = 0) :=
    existsUnique_mul_eq hc (q.proj_mul_inc i) (q.injective i) (q.surjective i) h
  have key₂ {q q' : RepSequence out inn k t w S} (h : q'.proj i * q.inc i = 0) :=
    existsUnique_eq_mul hc (q.proj_mul_inc i) (q.injective i) (q.surjective i) h
  obtain ⟨A, hA, uA⟩ := key₁ (h₀ fun s => (h s).ge)
  obtain ⟨A', hA', -⟩ := key₁ (h₀ fun s => (h s).le)
  obtain ⟨B, hB, uB⟩ := key₂ (h₀ fun s => (h s).le)
  obtain ⟨B', hB', -⟩ := key₂ (h₀ fun s => (h s).ge)
  have hAA' : A * A' = 1 := (key₁ (q.proj_mul_inc i)).unique
    (by rw [← Matrix.mul_assoc, hA, hA']) (Matrix.mul_one _)
  have hBB' : B' * B = 1 := (key₂ (q.proj_mul_inc i)).unique
    (by rw [Matrix.mul_assoc, hB, hB']) (Matrix.one_mul _)
  exact ⟨(⟨A, A', hAA', mul_eq_one_comm.1 hAA'⟩, ⟨B, B', mul_eq_one_comm.1 hBB', hBB'⟩), ⟨hA, hB⟩,
    fun g hg => Prod.ext (Units.ext (uA _ hg.1)) (Units.ext (uB _ hg.2))⟩

/-- Invertible matrices of functions on `W` and on `T` turn a family of exact sequences into another
one with the same representation on `V`. -/
theorem exists_units (q : RepSequence out inn k t w S)
    (g : ∀ i, (Matrix (Fin (w i)) (Fin (w i)) Γ(S, ⊤))ˣ)
    (g' : ∀ i, (Matrix (Fin (t i)) (Fin (t i)) Γ(S, ⊤))ˣ) :
    ∃ q' : RepSequence out inn k t w S, q'.mid = q.mid ∧ (∀ i, q'.inc i = q.inc i * (g i).val) ∧
      ∀ i, q'.proj i = (g' i).val * q.proj i := by
  obtain ⟨q', ⟨h, h₁, h₂⟩, -⟩ := existsUnique q.mid (fun i => q.inc i * (g i).val)
    (fun i => (g' i).val * q.proj i)
    (fun i => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (q.proj i), q.proj_mul_inc, Matrix.zero_mul,
        Matrix.mul_zero])
    (fun i s => by
      have := (q.injective i s).comp (injective_mulVec_of_mul_eq_one (g i).inv_mul s)
      simpa only [Function.comp_def, Matrix.mulVec_mulVec, ← Matrix.map_mul] using this)
    (fun i s => by
      have := (surjective_mulVec_of_mul_eq_one (g' i).mul_inv s).comp (q.surjective i s)
      simpa only [Function.comp_def, Matrix.mulVec_mulVec, ← Matrix.map_mul] using this)
    fun h => by
      rw [Matrix.mul_assoc (g' _).val, q.proj_mul_mid, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (q.proj _), q.proj_mul_inc, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_zero]
  exact ⟨q', h, congrFun h₁, congrFun h₂⟩

/-- A family of representations on `V` by block triangular matrices belongs to a family of exact
sequences with the diagonal blocks as the representations on `W` and on `T`. -/
theorem exists_of_block (x : S ⟶ repSpace out inn k (t + w))
    (hx : ∀ h a b, pointMatrix x h (Fin.castAdd (w (inn h)) a) (Fin.natAdd (t (out h)) b) = 0) :
    ∃ q : RepSequence out inn k t w S, q.mid = x ∧
      (∀ h, pointMatrix q.sub h = (pointMatrix x h).submatrix (Fin.natAdd _) (Fin.natAdd _)) ∧
      ∀ h, pointMatrix q.quot h = (pointMatrix x h).submatrix (Fin.castAdd _) (Fin.castAdd _) := by
  let inc (i : I) : Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(S, ⊤) :=
    (1 : Matrix (Fin (t i + w i)) (Fin (t i + w i)) Γ(S, ⊤)).submatrix id (Fin.natAdd (t i))
  let proj (i : I) : Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(S, ⊤) :=
    (1 : Matrix (Fin (t i + w i)) (Fin (t i + w i)) Γ(S, ⊤)).submatrix (Fin.castAdd (w i)) id
  let ret (i : I) : Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(S, ⊤) :=
    (1 : Matrix (Fin (t i + w i)) (Fin (t i + w i)) Γ(S, ⊤)).submatrix (Fin.natAdd (t i)) id
  let sec (i : I) : Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(S, ⊤) :=
    (1 : Matrix (Fin (t i + w i)) (Fin (t i + w i)) Γ(S, ⊤)).submatrix id (Fin.castAdd (w i))
  have mul_inc {m : Type} (i : I) (M : Matrix m (Fin ((t + w) i)) Γ(S, ⊤)) :
      M * inc i = M.submatrix id (Fin.natAdd (t i)) := by
    ext a b
    simp [inc, Matrix.mul_apply, Matrix.one_apply]
  have mul_sec {m : Type} (i : I) (M : Matrix m (Fin ((t + w) i)) Γ(S, ⊤)) :
      M * sec i = M.submatrix id (Fin.castAdd (w i)) := by
    ext a b
    simp [sec, Matrix.mul_apply, Matrix.one_apply]
  have proj_mul {m : Type} (i : I) (M : Matrix (Fin ((t + w) i)) m Γ(S, ⊤)) :
      proj i * M = M.submatrix (Fin.castAdd (w i)) id := by
    ext a b
    simp [proj, Matrix.mul_apply, Matrix.one_apply]
  have ret_mul {m : Type} (i : I) (M : Matrix (Fin ((t + w) i)) m Γ(S, ⊤)) :
      ret i * M = M.submatrix (Fin.natAdd (t i)) id := by
    ext a b
    simp [ret, Matrix.mul_apply, Matrix.one_apply]
  have h₀ (i : I) : proj i * inc i = 0 := by
    rw [mul_inc]
    refine Matrix.ext fun a b => Matrix.one_apply_ne fun h => ?_
    exact absurd (congrArg Fin.val h) (by simp; omega)
  have ret_inc (i : I) : ret i * inc i = 1 := by
    rw [mul_inc]
    exact Matrix.submatrix_one _ (Fin.natAdd_injective _ _)
  have proj_sec (i : I) : proj i * sec i = 1 := by
    rw [mul_sec]
    exact Matrix.submatrix_one _ (Fin.castAdd_injective _ _)
  obtain ⟨q, ⟨rfl, h₃, h₄⟩, -⟩ := existsUnique x inc proj h₀
    (fun i => injective_mulVec_of_mul_eq_one (ret_inc i))
    (fun i => surjective_mulVec_of_mul_eq_one (proj_sec i)) fun h => by
    rw [proj_mul, mul_inc]
    exact Matrix.ext fun a b => hx h a b
  refine ⟨q, rfl, fun h => ?_, fun h => ?_⟩
  · have e := congrArg (ret (inn h) * ·) (q.mid_mul_inc h)
    simp only [h₃, ← Matrix.mul_assoc, ret_inc, Matrix.one_mul] at e
    rw [← e, mul_inc, ret_mul]
    rfl
  · have e := congrArg (· * sec (out h)) (q.proj_mul_mid h)
    simp only [h₄, Matrix.mul_assoc, proj_sec, Matrix.mul_one] at e
    rw [← e, mul_sec, proj_mul]
    rfl

/-- Over a base that is not empty the homomorphism from `W` to `V` is not zero at a vertex where `W`
is not zero. -/
theorem inc_ne_zero [Nonempty S] (q : RepSequence out inn k t w S) (i : I) (hi : w i ≠ 0) :
    q.inc i ≠ 0 := by
  intro h
  have e := q.injective i (Classical.arbitrary S) (a₁ := 0) (a₂ := fun _ => 1) (by
    rw [h, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, Matrix.zero_mulVec])
  exact zero_ne_one (congrFun e ⟨0, Nat.pos_of_ne_zero hi⟩)

/-- If `W` is everything at the source of an arrow and zero at its target, then the arrow acts on
`V` by zero. -/
theorem pointMatrix_mid_eq_zero (q : RepSequence out inn k t w S) (h : Ω) (h₁ : t (out h) = 0)
    (h₂ : w (inn h) = 0) : pointMatrix q.mid h = 0 := by
  have : IsEmpty (Fin (t (out h))) := by rw [h₁]; infer_instance
  have : IsEmpty (Fin (w (inn h))) := by rw [h₂]; infer_instance
  have e₁ : pointMatrix q.mid h * q.inc (out h) = 0 := by
    rw [q.mid_mul_inc]
    exact Matrix.ext fun a b => Matrix.mul_apply.trans (Fintype.sum_empty _)
  obtain ⟨N, hN, -⟩ := existsUnique_eq_mul (by simp only [Fintype.card_fin]; rfl)
    (q.proj_mul_inc (out h)) (q.injective _) (q.surjective _) e₁
  exact hN.symm.trans (Matrix.ext fun a b => Matrix.mul_apply.trans (Fintype.sum_empty _))

end ComparisonTheorems.GeometricCanonicalBasis.RepSequence
