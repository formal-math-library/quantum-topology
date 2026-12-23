import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient

/-!
# A submodule and its orthogonal

For a submodule `N` of `A^ι` with projective quotient, of any rank, the submodule `N × orth N` of
`A^(ι ⊕ ι)` is locally presented by matrices with `card ι` rows: the ranks of the quotients by `N`
and by its orthogonal add up to `card ι`.  This puts the projective quotients of `A^ι` of all
ranks into a single Grassmannian.
-/

open scoped Matrix

universe u v

namespace Grassmannian

variable {A : Type u} [CommRing A] {ι : Type v}

/-- If `A^ι ⧸ N` is projective, some endomorphism of `A^ι` kills `N` and is the identity mod `N`. -/
lemma exists_retraction {N : Submodule A (ι → A)} [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ π : (ι → A) →ₗ[A] (ι → A), N ≤ LinearMap.ker π ∧ ∀ v, v - π v ∈ N := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  refine ⟨σ ∘ₗ N.mkQ, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero N).2 hv]
  · rw [← Submodule.Quotient.eq]
    exact (LinearMap.congr_fun hσ (N.mkQ v)).symm

variable [Fintype ι]

/-- The vectors orthogonal to `N` for the standard pairing. -/
def orth (N : Submodule A (ι → A)) : Submodule A (ι → A) where
  carrier := {w | ∀ v ∈ N, w ⬝ᵥ v = 0}
  add_mem' ha hb v hv := by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
  zero_mem' v _ := zero_dotProduct v
  smul_mem' c w hw v hv := by rw [smul_dotProduct, hw v hv, smul_zero]

lemma mem_orth {N : Submodule A (ι → A)} {w : ι → A} : w ∈ orth N ↔ ∀ v ∈ N, w ⬝ᵥ v = 0 :=
  Iff.rfl

/-- The submodule `N × orth N` of `A^(ι ⊕ ι)`. -/
def doubleSubmodule (N : Submodule A (ι → A)) : Submodule A (ι ⊕ ι → A) :=
  N.comap (LinearMap.funLeft A A Sum.inl) ⊓ (orth N).comap (LinearMap.funLeft A A Sum.inr)

lemma mem_doubleSubmodule {N : Submodule A (ι → A)} {v : ι ⊕ ι → A} :
    v ∈ doubleSubmodule N ↔ v ∘ Sum.inl ∈ N ∧ v ∘ Sum.inr ∈ orth N :=
  Iff.rfl

lemma doubleSubmodule_injective :
    Function.Injective (doubleSubmodule (A := A) (ι := ι)) := by
  intro N N' h
  ext v
  have := SetLike.ext_iff.1 h (Sum.elim v 0)
  simpa [mem_doubleSubmodule, Sum.elim_comp_inl, Sum.elim_comp_inr] using this

/-- The orthogonal of `N` is the image of the transpose of a retraction killing `N`. -/
lemma exists_orth_eq_range (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ P : Matrix ι ι A, N ≤ LinearMap.ker P.mulVecLin ∧ (∀ v, v - P *ᵥ v ∈ N) ∧
      orth N = LinearMap.range Pᵀ.mulVecLin := by
  classical
  obtain ⟨π, hπN, hπ⟩ := exists_retraction (N := N)
  have hP : (LinearMap.toMatrix' π).mulVecLin = π := Matrix.toLin'_toMatrix' π
  have hP' : ∀ v, LinearMap.toMatrix' π *ᵥ v = π v := fun v ↦ LinearMap.congr_fun hP v
  refine ⟨LinearMap.toMatrix' π, hP.symm ▸ hπN, fun v ↦ (hP' v).symm ▸ hπ v, le_antisymm ?_ ?_⟩
  · intro w hw
    refine ⟨w, funext fun i ↦ ?_⟩
    have := hw _ (hπ (Pi.single i 1))
    rw [dotProduct_sub, sub_eq_zero, dotProduct_single_one, ← hP',
      Matrix.dotProduct_mulVec, dotProduct_single_one] at this
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact this.symm
  · rintro _ ⟨u, rfl⟩ v hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hP',
      LinearMap.mem_ker.1 (hπN hv), dotProduct_zero]

/-- The orthogonal commutes with change of rings. -/
lemma extendSubmodule_orth (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)]
    (B : Type*) [CommRing B] [Algebra A B] :
    extendSubmodule B (orth N) = orth (extendSubmodule B N) := by
  classical
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_orth]
    intro v hv
    rw [extendSubmodule] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨v, hv, rfl⟩ := hv
      show (algebraMap A B) ∘ w ⬝ᵥ (algebraMap A B) ∘ v = 0
      rw [← RingHom.map_dotProduct, hw v hv, map_zero]
    | zero => exact dotProduct_zero _
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  · intro w hw
    obtain ⟨P, -, hP, hrange⟩ := exists_orth_eq_range N
    have hw' : w = (P.map (algebraMap A B))ᵀ *ᵥ w := funext fun i ↦ by
      have := hw _ (vectorMap_mem_extendSubmodule (B := B) (hP (Pi.single i 1)))
      rw [map_sub, dotProduct_sub, sub_eq_zero] at this
      have h1 : vectorMap B (Pi.single i (1 : A)) = Pi.single i 1 := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      have h2 : vectorMap B (P *ᵥ Pi.single i 1) = (P.map (algebraMap A B)).col i :=
        funext fun j ↦ by simp
      rw [h1, h2, dotProduct_single_one] at this
      rw [Matrix.mulVec_transpose]
      exact this
    rw [hw', hrange]
    have h3 : (P.map (algebraMap A B))ᵀ *ᵥ w = ∑ j, w j • vectorMap B (Pᵀ *ᵥ Pi.single j 1) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h3]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (vectorMap_mem_extendSubmodule ⟨_, rfl⟩)

/-- `N × orth N` commutes with change of rings. -/
lemma extendSubmodule_doubleSubmodule (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] (B : Type*) [CommRing B] [Algebra A B] :
    extendSubmodule B (doubleSubmodule N) = doubleSubmodule (extendSubmodule B N) := by
  classical
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨vectorMap_mem_extendSubmodule (B := B) (v := v ∘ Sum.inl) hv.1, ?_⟩
    have h := vectorMap_mem_extendSubmodule (B := B) (v := v ∘ Sum.inr) (N := orth N) hv.2
    rw [extendSubmodule_orth] at h
    exact h
  · intro v hv
    obtain ⟨hl, hr⟩ := mem_doubleSubmodule.1 hv
    have hsplit : v = Sum.elim (v ∘ Sum.inl) (0 : ι → B) + Sum.elim (0 : ι → B) (v ∘ Sum.inr) := by
      ext (i | i) <;> simp
    rw [hsplit]
    refine add_mem ?_ ?_
    · rw [extendSubmodule] at hl
      generalize v ∘ Sum.inl = w at hl
      induction hl using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨w, hw, rfl⟩ := hw
        refine Submodule.subset_span
          ⟨Sum.elim w (0 : ι → A), ⟨hw, zero_mem (orth N)⟩, ?_⟩
        ext (i | i) <;> simp
      | zero => simp
      | add a b _ _ ha hb =>
        have : Sum.elim (a + b) (0 : ι → B) = Sum.elim a (0 : ι → B) + Sum.elim b (0 : ι → B) := by
          ext (i | i) <;> simp
        rw [this]
        exact add_mem ha hb
      | smul c a _ ha =>
        have : Sum.elim (c • a) (0 : ι → B) = c • Sum.elim a (0 : ι → B) := by
          ext (i | i) <;> simp
        rw [this]
        exact Submodule.smul_mem _ _ ha
    · rw [← extendSubmodule_orth] at hr
      generalize v ∘ Sum.inr = w at hr
      rw [extendSubmodule] at hr
      induction hr using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨w, hw, rfl⟩ := hw
        refine Submodule.subset_span
          ⟨Sum.elim (0 : ι → A) w, ⟨zero_mem N, hw⟩, ?_⟩
        ext (i | i) <;> simp
      | zero => simp
      | add a b _ _ ha hb =>
        have : Sum.elim (0 : ι → B) (a + b) = Sum.elim (0 : ι → B) a + Sum.elim (0 : ι → B) b := by
          ext (i | i) <;> simp
        rw [this]
        exact add_mem ha hb
      | smul c a _ ha =>
        have : Sum.elim (0 : ι → B) (c • a) = c • Sum.elim (0 : ι → B) a := by
          ext (i | i) <;> simp
        rw [this]
        exact Submodule.smul_mem _ _ ha

/-- The kernel of a matrix with invertible minor, doubled, is presented by `card ι` rows. -/
lemma exists_presents_doubleSubmodule_ker [Nontrivial A] {c : ℕ} {M : Matrix (Fin c) ι A}
    {J : Fin c → ι} (hJ : IsUnit (M.submatrix id J).det) :
    ∃ M' : Matrix (Fin (Fintype.card ι)) (ι ⊕ ι) A,
      Presents M' (doubleSubmodule (LinearMap.ker M.mulVecLin)) := by
  classical
  have hinj : Function.Injective J := fun a b hab ↦ by
    by_contra hne
    rw [Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hab]] at hJ
    exact not_isUnit_zero hJ
  let G := (M.submatrix id J)⁻¹
  let S : Matrix ι (Fin c) A := (1 : Matrix ι ι A).submatrix id J * G
  have hMS : M * S = 1 := by
    have : M * (1 : Matrix ι ι A).submatrix id J = M.submatrix id J := by
      rw [← M.submatrix_id_id, ← Matrix.submatrix_mul _ _ id id J Function.bijective_id,
        Matrix.mul_one]
      rfl
    rw [← Matrix.mul_assoc, this, Matrix.mul_nonsing_inv _ hJ]
  let U : Matrix ι ι A := 1 - S * M
  have hMU : M * U = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMS, Matrix.one_mul, sub_self]
  -- the columns of `U` in the chart vanish, and outside it `U` is the identity
  have hUJ : ∀ i a, U i (J a) = 0 := by
    intro i a
    have h1 : (S * M).submatrix id J = (1 : Matrix ι ι A).submatrix id J := by
      rw [Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.mul_one]
    have := congrFun (congrFun h1 i) a
    change (S * M) i (J a) = (1 : Matrix ι ι A) i (J a) at this
    simp [U, Matrix.sub_apply, this]
  have hUout : ∀ i j, i ∉ Set.range J → U i j = (1 : Matrix ι ι A) i j := by
    intro i j hi
    have : ∀ a, S i a = 0 := fun a ↦ by
      change ∑ b, (1 : Matrix ι ι A) i (J b) * G b a = 0
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Matrix.one_apply_ne (fun h ↦ hi ⟨b, h.symm⟩), zero_mul]
    simp [U, Matrix.sub_apply, Matrix.mul_apply, this]
  have hcard : Fintype.card (Fin c ⊕ ↥(Set.range J)ᶜ) = Fintype.card ι := by
    rw [← Fintype.card_congr (Equiv.Set.sumCompl (Set.range J)), Fintype.card_sum,
      Fintype.card_sum, Set.card_range_of_injective hinj]
  let e : Fin (Fintype.card ι) ≃ Fin c ⊕ ↥(Set.range J)ᶜ :=
    (Fintype.equivFinOfCardEq hcard).symm
  let big : Matrix (Fin c ⊕ ↥(Set.range J)ᶜ) (ι ⊕ ι) A :=
    Matrix.fromBlocks M 0 0 (Uᵀ.submatrix Subtype.val id)
  refine ⟨big.submatrix e id, ⟨Sum.map J Subtype.val ∘ e, ?_⟩, ?_⟩
  · have hblocks : (big.submatrix e id).submatrix id (Sum.map J Subtype.val ∘ e) =
        (Matrix.fromBlocks (M.submatrix id J) 0 0
          (1 : Matrix ↥(Set.range J)ᶜ ↥(Set.range J)ᶜ A)).submatrix e e := by
      ext a b
      simp only [Matrix.submatrix_apply, id, Function.comp_apply]
      rcases e a with i | ⟨i, hi⟩ <;> rcases e b with j | ⟨j, hj⟩
      · simp [big]
      · simp [big]
      · simp [big]
      · simp only [big, Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, id,
          Matrix.transpose_apply]
        rw [hUout _ _ hj, Matrix.one_apply, Matrix.one_apply]
        simp [Subtype.ext_iff, eq_comm]
    rw [hblocks, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one]
    exact hJ
  · ext v
    have hbig : big.submatrix e id *ᵥ v = (Sum.elim (M *ᵥ (v ∘ Sum.inl))
        (fun j : ↥(Set.range J)ᶜ ↦ (Uᵀ *ᵥ (v ∘ Sum.inr)) j)) ∘ e := by
      conv_lhs => rw [← Sum.elim_comp_inl_inr v]
      ext a
      show (big *ᵥ Sum.elim _ _) (e a) = _
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
        Function.comp_apply]
      rfl
    rw [mem_doubleSubmodule, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, hbig]
    constructor
    · rintro ⟨h1, h2⟩
      ext a
      rcases ha : e a with i | j
      · simp [ha, h1]
      · have hcol : U *ᵥ Pi.single (j : ι) 1 ∈ LinearMap.ker M.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMU,
            Matrix.zero_mulVec]
        have := h2 _ hcol
        rw [Matrix.dotProduct_mulVec, dotProduct_single_one, ← Matrix.mulVec_transpose] at this
        simp [ha, this]
    · intro h
      have h1 : M *ᵥ (v ∘ Sum.inl) = 0 := funext fun i ↦ by
        simpa using congrFun h (e.symm (Sum.inl i))
      have h2 : Uᵀ *ᵥ (v ∘ Sum.inr) = 0 := funext fun j ↦ by
        by_cases hj : j ∈ Set.range J
        · obtain ⟨a, rfl⟩ := hj
          simp [Matrix.mulVec, dotProduct, hUJ]
        · simpa using congrFun h (e.symm (Sum.inr ⟨j, hj⟩))
      refine ⟨h1, fun w hw ↦ ?_⟩
      have hwU : U *ᵥ w = w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          show M *ᵥ w = 0 from hw, Matrix.mulVec_zero, sub_zero]
      rw [← hwU, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2, zero_dotProduct]

/-- A submodule with projective quotient, doubled, is locally presented by `card ι` rows. -/
theorem isLocallyPresented_doubleSubmodule (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] :
    IsLocallyPresented (Fintype.card ι) (doubleSubmodule N) := by
  intro p
  obtain ⟨g, hg, M, hM⟩ := exists_presents_of_rankAtStalk_eq (N := N) p rfl
  obtain ⟨q, -⟩ : ∃ q : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap A _) q = p := by
    have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away g))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hg
    exact this
  have : Nontrivial (Localization.Away g) := q.nontrivial
  obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
  obtain ⟨M', hM'⟩ := exists_presents_doubleSubmodule_ker hJ
  refine ⟨g, hg, M', ?_⟩
  rwa [extendSubmodule_doubleSubmodule, hM.eq_ker]

end Grassmannian
