/-
Coordinatized orthogonal spectra as functors.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence

/-!
# Coordinatized orthogonal spectra as functors

A point of `O(ℝⁿ, ℝᵏ)`, `n + m = k`, has the form `(A ι, A (0, v))` for an orthogonal matrix `A`,
the inclusion `ι` and `v ∈ Sᵐ`.  A coordinatized orthogonal spectrum `Z` sends it to the map
`z ↦ A σ(z, v)`.  This is well defined, continuous and compatible with composition.

## Main definitions

* `evalAt`: the action of `O(ℝⁿ, ℝᵏ)` on a coordinatized orthogonal spectrum.

## Main statements

* `exists_comp_eq`: the form of the points of `O(ℝⁿ, ℝᵏ)`.
* `continuous_evalAt`, `evalAt_id`, `evalAt_evalAt`: the action is that of a functor.
-/

universe u

open CategoryTheory Topology CoordinateFreeOrthogonalSpectrum
open scoped OnePoint Matrix

noncomputable section

namespace ComplementaryLemmas.BoxProduct

theorem blockVec_eq {n m k : ℕ} (h : n + m = k) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    blockVec h x y = Sum.elim x y ∘ (finSumFinEquiv.trans (finCongr h)).symm := by
  subst h
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [blockVec, Fin.append_left]
  · simp [blockVec, Fin.append_right]

/-- An orthogonal matrix that fixes the vectors `(x, 0)` has the form `1 ⊕ B`. -/
theorem exists_fromBlocks {n m k : ℕ} (h : n + m = k) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : ∀ x : Fin n → ℝ, (C : Matrix (Fin k) (Fin k) ℝ) *ᵥ blockVec h x 0 = blockVec h x 0) :
    ∃ B : Matrix.orthogonalGroup (Fin m) ℝ, (C : Matrix (Fin k) (Fin k) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks (1 : Matrix.orthogonalGroup (Fin n) ℝ).1 0 0 B.1) := by
  let e := finSumFinEquiv.trans (finCongr h)
  obtain ⟨M, hM⟩ : ∃ M, C.1 = Matrix.reindex e e M :=
    ⟨_, ((Matrix.reindex e e).apply_symm_apply C.1).symm⟩
  have h1 (x : Fin n → ℝ) : M *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
    have h2 := hC x
    rw [hM, blockVec_eq, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h2
    exact e.symm.surjective.injective_comp_right h2
  have h2 : Mᵀ * M = 1 := (Matrix.reindex e e).injective (by
    have h3 := (Matrix.mem_orthogonalGroup_iff' _ _).1 C.2
    rw [hM, Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv] at h3
    rw [Matrix.reindex_apply, h3, Matrix.reindex_apply, Matrix.submatrix_one_equiv])
  rw [hM]
  rw [← M.fromBlocks_toBlocks] at h1 h2 ⊢
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
    add_zero] at h1
  have h3 : M.toBlocks₁₁ = 1 := Matrix.ext_of_mulVec_single fun i => by
    rw [Matrix.one_mulVec]
    exact congrArg (· ∘ Sum.inl) (h1 (Pi.single i 1))
  have h4 : M.toBlocks₂₁ = 0 := Matrix.ext_of_mulVec_single fun i => by
    rw [Matrix.zero_mulVec]
    exact congrArg (· ∘ Sum.inr) (h1 (Pi.single i 1))
  rw [h3, h4, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at h2
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    add_zero] at h2
  obtain ⟨-, h5, -, h6⟩ := h2
  rw [h5, Matrix.transpose_zero, Matrix.zero_mul, zero_add] at h6
  exact ⟨⟨_, (Matrix.mem_orthogonalGroup_iff' _ _).2 h6⟩, by rw [h3, h4, h5]; rfl⟩

/-- The value `A σ(z, v)` depends only on the point `(A ι, A (0, v))` of `O(ℝⁿ, ℝᵏ)`. -/
theorem act_σ_eq (Z : OrthogonalSpectrum.{u}) {n m k : ℕ} (h : n + m = k)
    {A A' : Matrix.orthogonalGroup (Fin k) ℝ} {v v' : OnePoint (Fin m → ℝ)}
    (e : (structurePt (n := n) h v).comp (matrixPt A) = (structurePt h v').comp (matrixPt A'))
    (z : Z.X n) :
    Z.act k A (Z.σ n m k h z v) = Z.act k A' (Z.σ n m k h z v') := by
  induction v using OnePoint.rec with
  | infty =>
    induction v' using OnePoint.rec with
    | infty => rw [Z.σ_infty, Z.act_base, Z.act_base]
    | coe v' => exact (OnePoint.infty_ne_coe _ e).elim
  | coe v =>
    induction v' using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty _ e).elim
    | coe v' =>
      have e' := congrArg Subtype.val (Option.some.inj e)
      have h1 (x : Fin n → ℝ) : A.1 *ᵥ blockVec h x 0 = A'.1 *ᵥ blockVec h x 0 :=
        congrArg (fun q => WithLp.ofLp (q.1 (WithLp.toLp 2 x))) e'
      have h2 : A.1 *ᵥ blockVec h 0 v = A'.1 *ᵥ blockVec h 0 v' :=
        (add_zero _).symm.trans ((congrArg (fun q => WithLp.ofLp q.2) e').trans (add_zero _))
      have h3 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
      obtain ⟨B, hB⟩ := exists_fromBlocks h (A⁻¹ * A') fun x => by
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, h3,
          Matrix.one_mulVec]
      have h4 := mulVec_blockVec h _ _ _ hB 0 v'
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← h2, Matrix.mulVec_mulVec, h3,
          Matrix.one_mulVec] at h4
      have h5 : v = B.1 *ᵥ v' := funext fun i => by
        simpa [blockVec] using congrFun h4 (Fin.cast h (Fin.natAdd n i))
      have h6 := Z.σ_equivariant n m k h 1 B (A⁻¹ * A') hB z v'
      rw [Z.act_one, OnePoint.map_some, ← h5] at h6
      rw [h6, ← Z.act_mul, mul_inv_cancel_left]

/-- A point of `O(ℝⁿ, ℝᵏ)`, `n + m = k`, has the form `(A ι, A (0, v))` for an orthogonal matrix `A`
and the inclusion `ι`. -/
theorem exists_comp_eq {n m k : ℕ} (h : n + m = k)
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    ∃ q : Matrix.orthogonalGroup (Fin k) ℝ × OnePoint (Fin m → ℝ),
      (structurePt h q.2).comp (matrixPt q.1) = f := by
  induction f using OnePoint.rec with
  | infty => exact ⟨(1, ∞), rfl⟩
  | coe p =>
    obtain ⟨⟨φ, w⟩, hφ, hw⟩ := p
    let i : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      ⟨(inclCLM h).toLinearMap, norm_inclCLM h⟩
    let j : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := ⟨φ.toLinearMap, hφ⟩
    let e := (j.comp i.equivRange.symm.toLinearIsometry).extend.toLinearIsometryEquiv rfl
    have he (x) : e (inclCLM h x) = φ x := by
      refine (LinearIsometry.extend_apply _ (i.equivRange x)).trans ?_
      exact congrArg φ (i.equivRange.symm_apply_apply x)
    let u := WithLp.ofLp (e.symm w)
    let a : Fin n → ℝ := fun i => u (Fin.cast h (Fin.castAdd m i))
    let v : Fin m → ℝ := fun i => u (Fin.cast h (Fin.natAdd n i))
    have hu : u = blockVec h a v := by
      subst h
      exact Fin.append_castAdd_natAdd.symm
    have ha : a = 0 := by
      have h1 : inner ℝ (inclCLM h (WithLp.toLp 2 a)) (e.symm w) = 0 := by
        rw [← e.inner_map_map, he, e.apply_symm_apply]
        exact hw _
      rw [PiLp.inner_apply, inclCLM_apply] at h1
      have h2 := sum_blockVec h (fun s t => inner ℝ s t) a a 0 v
      rw [← hu] at h2
      have h3 := h2.symm.trans h1
      simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero] at h3
      exact funext fun i => inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => real_inner_self_nonneg).1 h3 i (Finset.mem_univ i))
    have hA := (orthogonalIsometry k).apply_symm_apply e
    refine ⟨((orthogonalIsometry k).symm e, v), congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun x => (DFunLike.congr_fun hA _).trans (he x)) ?_))⟩
    refine (add_zero _).trans ((DFunLike.congr_fun hA _).trans (e.symm.injective ?_))
    exact (e.symm_apply_apply _).trans (congrArg (WithLp.toLp 2)
      ((congrArg (blockVec h · v) ha.symm).trans hu.symm))

/-- If `k < n`, then `∞` is the only point of `O(ℝⁿ, ℝᵏ)`. -/
theorem eq_infty_of_lt {n k : ℕ} (h : k < n)
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    f = ∞ := by
  induction f using OnePoint.rec with
  | infty => rfl
  | coe p =>
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := p.1.1.toLinearMap)
      ((⟨p.1.1.toLinearMap, p.2.1⟩ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _).injective)
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    exact (not_lt.2 h1 h).elim

variable (Z : OrthogonalSpectrum.{u})

/-- The action of `O(ℝⁿ, ℝᵏ)` on a coordinatized spectrum `Z`: the point `(A ι, A (0, v))` sends
`z ∈ Z(n)` to `A σ(z, v) ∈ Z(k)`. -/
def evalAt {n k : ℕ} (z : Z.X n)
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) : Z.X k :=
  if h : n ≤ k then
    Z.act k (exists_comp_eq (Nat.add_sub_of_le h) f).choose.1 (Z.σ n (k - n) k
      (Nat.add_sub_of_le h) z (exists_comp_eq (Nat.add_sub_of_le h) f).choose.2)
  else Z.base k

theorem evalAt_comp {n m k : ℕ} (h : n + m = k) (z : Z.X n) (A : Matrix.orthogonalGroup (Fin k) ℝ)
    (v : OnePoint (Fin m → ℝ)) : evalAt Z z ((structurePt h v).comp (matrixPt A)) =
      Z.act k A (Z.σ n m k h z v) := by
  obtain rfl : m = k - n := by omega
  exact (dif_pos (by omega)).trans (act_σ_eq Z h (exists_comp_eq h _).choose_spec z)

theorem evalAt_infty {n k : ℕ} (z : Z.X n) : evalAt Z z ∞ = Z.base k := by
  rcases le_or_gt n k with h | h
  · refine (evalAt_comp Z (Nat.add_sub_of_le h) z 1 ∞).trans ?_
    rw [Z.σ_infty, Z.act_base]
  · exact dif_neg (not_le.2 h)

theorem continuous_evalAt (n k : ℕ) : Continuous fun p : Z.X n × OrthogonalEmbeddingSpace
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) => evalAt Z p.1 p.2 := by
  rcases le_or_gt n k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    let q : Matrix.orthogonalGroup (Fin (n + m)) ℝ × OnePoint (Fin m → ℝ) → OrthogonalEmbeddingSpace
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + m))) := fun p =>
        (structurePt rfl p.2).comp (matrixPt p.1)
    have hq : Continuous q := (continuous_orthogonalEmbeddingSpace_comp _ _ _).comp
      (((continuous_structurePt rfl).comp continuous_snd).prodMk
        ((continuous_matrixPt _).comp continuous_fst))
    have := OrthogonalSpectrum.compactSpace_orthogonalGroup (n + m)
    have := t2Space_orthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n + m)))
    have hq' := (isProperMap_id (X := Z.X n)).prodMap hq.isProperMap
    refine (hq'.isClosedMap.isQuotientMap hq'.continuous
      (Function.surjective_id.prodMap (exists_comp_eq rfl))).continuous_iff.2 ?_
    exact ((Z.continuous_act _).comp (continuous_snd.fst.prodMk ((Z.continuous_σ n m _ rfl).comp
      (continuous_fst.prodMk continuous_snd.snd)))).congr fun p =>
        (evalAt_comp Z rfl p.1 p.2.1 p.2.2).symm
  · exact continuous_const.congr fun p => (dif_neg (not_le.2 h)).symm

theorem matrixPt_one (n : ℕ) :
    matrixPt (1 : Matrix.orthogonalGroup (Fin n) ℝ) = OrthogonalEmbeddingSpace.id _ :=
  OrthogonalEmbeddingSpace.rhoPt_one (V := euclid n) (orthogonalIsometry n).toMonoidHom

theorem matrixPt_mul {n : ℕ} (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixPt (A * B) = (matrixPt B).comp (matrixPt A) :=
  OrthogonalEmbeddingSpace.rhoPt_mul (V := euclid n) (orthogonalIsometry n).toMonoidHom A B

section Comp

variable {U V W T : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup T]
  [InnerProductSpace ℝ T]

theorem comp_assoc (f : OrthogonalEmbeddingSpace U V) (g : OrthogonalEmbeddingSpace V W)
    (h : OrthogonalEmbeddingSpace W T) : (f.comp g).comp h = f.comp (g.comp h) := by
  cases f <;> cases g <;> cases h
  case some.some.some p q r =>
    exact congrArg OnePoint.some (Subtype.ext (Prod.ext rfl
      ((congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _))))
  all_goals rfl

theorem id_comp (f : OrthogonalEmbeddingSpace V W) :
    (OrthogonalEmbeddingSpace.id V).comp f = f := by
  cases f
  · rfl
  · exact congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.comp_id _)
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))))

theorem comp_id (f : OrthogonalEmbeddingSpace V W) :
    f.comp (OrthogonalEmbeddingSpace.id W) = f := by
  cases f
  · rfl
  · exact congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.id_comp _)
      (add_zero _)))

end Comp

theorem evalAt_structurePt {n m k : ℕ} (h : n + m = k) (z : Z.X n) (v : OnePoint (Fin m → ℝ)) :
    evalAt Z z (structurePt h v) = Z.σ n m k h z v := by
  have e := evalAt_comp Z h z 1 v
  rwa [matrixPt_one, comp_id, Z.act_one] at e

theorem evalAt_matrixPt {n : ℕ} (z : Z.X n) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    evalAt Z z (matrixPt A) = Z.act n A z := by
  have e := evalAt_comp (m := 0) (k := n) Z rfl z A ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  rwa [structurePt_zero, id_comp, Z.σ_zero] at e

theorem evalAt_id {n : ℕ} (z : Z.X n) : evalAt Z z (OrthogonalEmbeddingSpace.id _) = z := by
  rw [← matrixPt_one, evalAt_matrixPt, Z.act_one]

theorem evalAt_base {n k : ℕ}
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    evalAt Z (Z.base n) f = Z.base k := by
  rcases lt_or_ge k n with h | h
  · exact dif_neg (not_le.2 h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨⟨A, v⟩, rfl⟩ := exists_comp_eq rfl f
  rw [evalAt_comp, Z.σ_base, Z.act_base]

theorem evalAt_evalAt {n k l : ℕ} (z : Z.X n)
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))
    (g : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))) :
    evalAt Z (evalAt Z z f) g = evalAt Z z (f.comp g) := by
  have h₀ : evalAt Z (evalAt Z z ∞) g = evalAt Z z (OrthogonalEmbeddingSpace.comp ∞ g) := by
    rw [evalAt_infty, evalAt_base]
    exact (evalAt_infty Z z).symm
  have h₁ (hg : g = ∞) : evalAt Z (evalAt Z z f) g = evalAt Z z (f.comp g) := by
    rw [hg, evalAt_infty, show f.comp (∞ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin l))) = ∞ by cases f <;> rfl, evalAt_infty]
  rcases lt_or_ge k n with h | h
  · rwa [eq_infty_of_lt h f]
  rcases lt_or_ge l k with h' | h'
  · exact h₁ (eq_infty_of_lt h' g)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h'
  obtain ⟨⟨A, v⟩, rfl⟩ := exists_comp_eq rfl f
  obtain ⟨⟨B, w⟩, rfl⟩ := exists_comp_eq rfl g
  induction v using OnePoint.rec with
  | infty => exact h₀
  | coe v =>
    induction w using OnePoint.rec with
    | infty => exact h₁ rfl
    | coe w =>
      have e := matrixPt_comp_structurePt rfl A 1 (OrthogonalSmash.extend rfl A) rfl
        (w : OnePoint (Fin p → ℝ))
      rw [OnePoint.map_some, OneMemClass.coe_one, Matrix.one_mulVec] at e
      rw [evalAt_comp, evalAt_comp, OrthogonalSmash.σ_act, ← Z.act_mul, Z.σ_assoc, comp_assoc,
        ← comp_assoc (matrixPt A), e, comp_assoc, ← matrixPt_mul, ← comp_assoc,
        structurePt_comp rfl rfl (by omega), evalAt_comp]

end ComplementaryLemmas.BoxProduct
