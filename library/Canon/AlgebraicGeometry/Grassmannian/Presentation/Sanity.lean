import Canon.AlgebraicGeometry.Grassmannian.Presentation
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tests for submodules presented by matrices

* The graph of a linear map is presented by its matrix next to an identity block, and the diagonal
  of the plane by the row `(1, -1)`.
* The quotient by a presented submodule is free of rank `d`; over a local ring, so in particular
  over a field, every submodule with such a quotient is presented.
* Over the integers the kernel of the row `(2, 3)` has a free quotient, but no row presents it.
* Being presented locally on the spectrum is being a point of Mathlib's Grassmannian.
* A presenting matrix may be replaced exactly by its multiples by invertible matrices, and it
  stays a presenting matrix under every change of the base ring.
-/

namespace Grassmannian.PresentsSanity

open scoped Matrix

universe u w

section Ring

variable {A : Type u} [CommRing A] {ι : Type w} [Fintype ι] {d : ℕ}

/-- The graph of a linear map `A^κ → A^d` is presented by an identity block followed by the
negative of its matrix. -/
theorem presents_graph {κ : Type w} [Fintype κ] (B : Matrix (Fin d) κ A)
    (N : Submodule A (Fin d ⊕ κ → A))
    (hN : ∀ v, v ∈ N ↔ v ∘ Sum.inl = B *ᵥ (v ∘ Sum.inr)) :
    Presents (Matrix.fromCols 1 (-B)) N where
  exists_isUnit_minor := ⟨Sum.inl, by
    rw [show (Matrix.fromCols 1 (-B)).submatrix id Sum.inl = (1 : Matrix (Fin d) (Fin d) A) from rfl,
      Matrix.det_one]
    exact isUnit_one⟩
  eq_ker := by
    ext v
    rw [hN, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, Matrix.one_mulVec,
      Matrix.neg_mulVec, add_neg_eq_zero]

/-- The diagonal of the plane is presented by the row `(1, -1)`. -/
theorem presents_diagonal (N : Submodule A (Fin 2 → A)) (hN : ∀ v, v ∈ N ↔ v 0 = v 1) :
    Presents !![1, -1] N where
  exists_isUnit_minor := ⟨fun _ => 0, by simp⟩
  eq_ker := by
    ext v
    rw [hN, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Fin.forall_fin_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_neg_eq_zero]

/-- The quotient by a presented submodule is free of rank `d`. -/
theorem nonempty_quotient_equiv {M : Matrix (Fin d) ι A} {N : Submodule A (ι → A)}
    (h : Presents M N) : Nonempty (((ι → A) ⧸ N) ≃ₗ[A] (Fin d → A)) := by
  obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hJ
  exact ⟨Submodule.quotEquivOfEq _ _ h.eq_ker ≪≫ₗ M.mulVecLin.quotKerEquivOfSurjective fun v =>
    ⟨S *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩⟩

/-- The matrices that present the submodule presented by `M` are the products of `M` with an
invertible matrix. -/
theorem presents_iff_exists_mul {M M' : Matrix (Fin d) ι A} {N : Submodule A (ι → A)}
    (h : Presents M N) :
    Presents M' N ↔ ∃ g : Matrix (Fin d) (Fin d) A, IsUnit g.det ∧ M' = g * M := by
  refine ⟨h.exists_eq_mul, ?_⟩
  rintro ⟨g, hg, rfl⟩
  obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
  refine ⟨⟨J, ?_⟩, ?_⟩
  · rw [Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
    exact hg.mul hJ
  · rw [h.eq_ker]
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [← Matrix.mulVec_mulVec]
    refine ⟨fun hv => by rw [hv, Matrix.mulVec_zero], fun hv => ?_⟩
    have := congrArg (g⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this

/-- A presenting matrix stays one under every change of the base ring. -/
theorem presents_baseChange : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (d n : ℕ) (M : Matrix (Fin d) (Fin n) A) (N : Submodule A (Fin n → A)), Presents M N →
    Presents (M.map (algebraMap A B)) (extendSubmodule B N) :=
  fun _ B _ _ _ _ _ _ _ h => h.map B

/-- Over a local ring the presented submodules are those with a free quotient of rank `d`. -/
theorem exists_presents_iff_of_isLocalRing [IsLocalRing A] {N : Submodule A (ι → A)} :
    (∃ M : Matrix (Fin d) ι A, Presents M N) ↔
      Nonempty (((ι → A) ⧸ N) ≃ₗ[A] (Fin d → A)) := by
  classical
  refine ⟨fun ⟨_, h⟩ => nonempty_quotient_equiv h, fun ⟨e⟩ => ?_⟩
  let f : (ι → A) →ₗ[A] (Fin d → A) := e.toLinearMap ∘ₗ N.mkQ
  have hf : (LinearMap.toMatrix' f).mulVecLin = f := Matrix.toLin'_toMatrix' f
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (e.surjective.comp N.mkQ_surjective))
  have hS : LinearMap.toMatrix' f * LinearMap.toMatrix' s = 1 := by
    rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]
  obtain ⟨J, hJ⟩ := exists_minor_notMem hS (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  refine ⟨LinearMap.toMatrix' f, ⟨J, not_not.1 fun h => hJ ((IsLocalRing.mem_maximalIdeal _).2 h)⟩,
    ?_⟩
  rw [hf, LinearEquiv.ker_comp, Submodule.ker_mkQ]

/-- A submodule is presented locally on the spectrum exactly when it is a point of Mathlib's
Grassmannian of quotients of rank `d`. -/
theorem exists_grassmannian_iff {N : Submodule A (ι → A)} :
    (∃ Q : Module.Grassmannian A (ι → A) d, Q.toSubmodule = N) ↔
      ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal, ∃ M : Matrix (Fin d) ι (Localization.Away g),
        Presents M (extendSubmodule (Localization.Away g) N) :=
  ⟨fun ⟨Q, hQ⟩ => hQ ▸ (grassmannianEquiv d Q).2,
    fun h => ⟨(grassmannianEquiv d).symm ⟨N, h⟩, rfl⟩⟩

end Ring

/-- Over a field the presented subspaces are those of codimension `d`. -/
theorem exists_presents_iff_finrank {K : Type u} [Field K] {ι : Type w} [Fintype ι] {d : ℕ}
    {N : Submodule K (ι → K)} :
    (∃ M : Matrix (Fin d) ι K, Presents M N) ↔ Module.finrank K ((ι → K) ⧸ N) = d := by
  rw [exists_presents_iff_of_isLocalRing]
  refine ⟨fun ⟨e⟩ => by rw [e.finrank_eq, Module.finrank_fin_fun], fun h => ?_⟩
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [h, Module.finrank_fin_fun])⟩

/-- The row `(2, 3)` of integers maps onto the integers, so the quotient by its kernel is free of
rank one, but no entry is invertible and no row presents this kernel. -/
theorem not_exists_presents_two_three :
    Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.ker (!![2, 3] : Matrix (Fin 1) (Fin 2) ℤ).mulVecLin) ≃ₗ[ℤ]
        (Fin 1 → ℤ)) ∧
      ¬ ∃ M : Matrix (Fin 1) (Fin 2) ℤ,
        Presents M (LinearMap.ker (!![2, 3] : Matrix (Fin 1) (Fin 2) ℤ).mulVecLin) := by
  have happly : ∀ v : Fin 2 → ℤ, (!![2, 3] : Matrix (Fin 1) (Fin 2) ℤ).mulVecLin v =
      fun _ => 2 * v 0 + 3 * v 1 := fun v => by
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨LinearMap.quotKerEquivOfSurjective _ fun c => ⟨![-c 0, c 0], ?_⟩⟩, ?_⟩
  · rw [happly]
    ext i
    fin_cases i
    simp
    ring
  · rintro ⟨M, ⟨J, hJ⟩, hker⟩
    have hmem : (![3, -2] : Fin 2 → ℤ) ∈ LinearMap.ker M.mulVecLin := by
      rw [← hker, LinearMap.mem_ker, happly]
      ext i
      simp
    have h0 := congrFun (LinearMap.mem_ker.1 hmem) 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, id, Int.isUnit_iff] at hJ
    generalize hj : J 0 = j at hJ
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hJ <;> omega

end Grassmannian.PresentsSanity
