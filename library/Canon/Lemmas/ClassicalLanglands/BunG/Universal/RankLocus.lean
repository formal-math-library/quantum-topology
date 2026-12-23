/-
The locus of parameters where twisted matrices have the full rank on both charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Locus
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.MatrixAlgebra
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor

/-!
# The rank locus of twisted matrices

Over a two-chart curve the parameters at which the minors of size `N` of two matrices differing
on the overlap by a twist generate the unit ideal on both charts form an open set.

* `ClassicalLanglands.Picard.TwoChartCurve.exists_rankLocus`: finitely many parameters cutting it
  out.
-/

noncomputable section

open TensorProduct

universe u

/-- In a ring where a power of `u` times any element comes from `B₀`, and `u` does, a power of `u`
times any element of the extension of an ideal comes from the ideal. -/
theorem Ideal.exists_pow_mul_mem_of_mem_map {B₀ B : Type*} [CommRing B₀] [CommRing B]
    (r : B₀ →+* B) {t : B₀} {u : B} (ht : r t = u)
    (hloc : ∀ x, ∃ n : ℕ, u ^ n * x ∈ Set.range r) (J : Ideal B₀) {x : B} (hx : x ∈ J.map r) :
    ∃ n : ℕ, ∃ a ∈ J, r a = u ^ n * x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨0, a, ha, by simp⟩
  | zero => exact ⟨0, 0, J.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, a, ha, hai⟩ := hx
    obtain ⟨j, b, hb, hbj⟩ := hy
    refine ⟨i + j, t ^ j * a + t ^ i * b,
      J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ht, hai, hbj]
    ring
  | smul y x _ hx =>
    obtain ⟨i, a, ha, hai⟩ := hx
    obtain ⟨j, d, hd⟩ := hloc y
    refine ⟨i + j, d * a, J.mul_mem_left _ ha, ?_⟩
    rw [map_mul, hd, hai, smul_eq_mul]
    ring

namespace Algebra.TensorProduct

/-- An ideal that becomes the unit ideal after an extension of the field of coefficients is the
unit ideal. -/
theorem eq_top_of_map_eq_top {k K L A : Type*} [CommRing k] [Field K] [Algebra k K] [CommRing L]
    [Nontrivial L] [Algebra k L] [CommRing A] [Algebra k A] (j : K →ₐ[k] L) (J : Ideal (K ⊗[k] A))
    (hJ : J.map (Algebra.TensorProduct.map j (AlgHom.id k A)) = ⊤) : J = ⊤ := by
  let : Algebra K L := j.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algHom j
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  let r' : L ⊗[k] A →ₗ[k] K ⊗[k] A := (r.restrictScalars k).rTensor A
  have hr' : ∀ (x : K ⊗[k] A) (y : L ⊗[k] A),
      r' (Algebra.TensorProduct.map j (AlgHom.id k A) x * y) = x * r' y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_mul, hu, hv]
    | tmul x a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, mul_add, hu, hv]
      | tmul y b =>
        have h : r (j x * y) = x * r y := by
          rw [show j x * y = x • y from (Algebra.smul_def x y).symm, map_smul, smul_eq_mul]
        simp [r', h]
  have h1 : ∀ z ∈ J.map (Algebra.TensorProduct.map j (AlgHom.id k A)), ∀ y, r' (z * y) ∈ J := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact fun y ↦ by rw [hr']; exact J.mul_mem_right _ hx
    | zero => exact fun y ↦ by simp
    | add a b _ _ ha hb => exact fun y ↦ by rw [add_mul, map_add]; exact J.add_mem (ha y) (hb y)
    | smul s z _ hz => exact fun y ↦ by rw [smul_eq_mul, mul_comm s, mul_assoc]; exact hz (s * y)
  refine J.eq_top_iff_one.2 ?_
  have h := h1 1 (hJ ▸ Submodule.mem_top) 1
  rw [one_mul, Algebra.TensorProduct.one_def] at h
  have h0 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  simpa [r', h0, Algebra.TensorProduct.one_def] using h

end Algebra.TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {m : ℤ} {a : ℕ} {R : Type u} [CommRing R]
  [Algebra k R] {G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)}
  {G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)}

/-- The minors of twisted matrices differ on the overlap by a power of the coordinate. -/
theorem IsTwistedMatrix.res_det (h : C.IsTwistedMatrix m G₀ G₁) {N : ℕ}
    (f g : Fin N → Fin a) : C.res₀ R (G₀.submatrix f g).det =
      (↑(C.coord R ^ m) : R ⊗[k] C.A) ^ N * C.res₁ R (G₁.submatrix f g).det := by
  rw [AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  have e : (G₀.submatrix f g).map (C.res₀ R) =
      (↑(C.coord R ^ m) : R ⊗[k] C.A) • (G₁.submatrix f g).map (C.res₁ R) :=
    Matrix.ext fun i j ↦ h (f i) (g j)
  rw [e, Matrix.det_smul, Fintype.card_fin]

/-- Finitely many parameters with multiples of the minors of size `N` of twisted matrices on
both charts, not all zero at a point where these generate the unit ideals. -/
theorem exists_rankLocus [IsNoetherianRing R] (h : C.IsTwistedMatrix m G₀ G₁) (N : ℕ) :
    ∃ s : Finset R,
      (∀ g ∈ s,
        algebraMap R (R ⊗[k] C.A₀) g ∈ Ideal.span (Set.range
          fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦ (G₀.submatrix fg.1 fg.2).det) ∧
        algebraMap R (R ⊗[k] C.A₁) g ∈ Ideal.span (Set.range
          fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦ (G₁.submatrix fg.1 fg.2).det)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (φ : R →ₐ[k] K),
        Ideal.span (Set.range fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
          ((G₀.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₀))).submatrix fg.1 fg.2).det) =
            ⊤ →
        Ideal.span (Set.range fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
          ((G₁.map (Algebra.TensorProduct.map φ (AlgHom.id k C.A₁))).submatrix fg.1 fg.2).det) =
            ⊤ →
        ∃ g ∈ s, φ g ≠ 0 := by
  classical
  let J₀ : Ideal (R ⊗[k] C.A₀) := Ideal.span (Set.range
    fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦ (G₀.submatrix fg.1 fg.2).det)
  let J₁ : Ideal (R ⊗[k] C.A₁) := Ideal.span (Set.range
    fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦ (G₁.submatrix fg.1 fg.2).det)
  let I : Ideal R := J₀.comap (algebraMap R _) ⊓ J₁.comap (algebraMap R _)
  obtain ⟨s, hs⟩ : I.FG := IsNoetherian.noetherian I
  have hu : IsUnit ((↑(C.coord R ^ m) : R ⊗[k] C.A) ^ N) := (Units.isUnit _).pow _
  have h₁₀ : J₁.map (C.res₁ R) ≤ J₀.map (C.res₀ R) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨fg, rfl⟩, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1
      (h.res_det fg.1 fg.2 ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨fg, rfl⟩))
  have h₀₁ : J₀.map (C.res₀ R) ≤ J₁.map (C.res₁ R) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨fg, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, h.res_det fg.1 fg.2]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨fg, rfl⟩))
  refine ⟨s, fun g hg ↦ (hs ▸ Ideal.subset_span hg : g ∈ I), fun K _ _ φ hK₀ hK₁ ↦ ?_⟩
  by_contra! hsφ
  let p := RingHom.ker φ.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hI : I ≤ p := hs ▸ Ideal.span_le.2 hsφ
  let j : p.ResidueField →ₐ[k] K := Ideal.ResidueField.liftₐ p φ le_rfl
    fun x hx ↦ IsUnit.mk0 _ hx
  have hj : j.comp (IsScalarTower.toAlgHom k R p.ResidueField) = φ :=
    AlgHom.ext fun x ↦ Ideal.ResidueField.liftₐ_algebraMap p φ le_rfl
      (fun x hx ↦ IsUnit.mk0 _ hx) x
  have key : ∀ {B : Type u} [CommRing B] [Algebra k B] (G : Matrix (Fin a) (Fin a) (R ⊗[k] B)),
      Ideal.span (Set.range fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
        ((G.map (Algebra.TensorProduct.map φ (AlgHom.id k B))).submatrix fg.1 fg.2).det) = ⊤ →
      (Ideal.span (Set.range fun fg : (Fin N → Fin a) × (Fin N → Fin a) ↦
        (G.submatrix fg.1 fg.2).det)).map (Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom k R p.ResidueField) (AlgHom.id k B)) = ⊤ := by
    intro B _ _ G hG
    refine Algebra.TensorProduct.eq_top_of_map_eq_top j _ ?_
    rw [Ideal.map_mapₐ, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hj, Ideal.map_span,
      ← Set.range_comp, ← hG]
    refine congrArg _ (congrArg _ (funext fun fg ↦ ?_))
    rw [Function.comp_apply, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.submatrix_map]
  obtain ⟨g, hgp, hg⟩ := C.exists_notMem_algebraMap_mem J₀ J₁
    (fun b hb ↦ Ideal.exists_pow_mul_mem_of_mem_map (C.res₀ R).toRingHom (C.res₀_tmul_t R)
      (C.exists_pow_res₀ R) J₀ (h₁₀ (Ideal.mem_map_of_mem _ hb)))
    (fun b hb ↦ Ideal.exists_pow_mul_mem_of_mem_map (C.res₁ R).toRingHom (C.res₁_tmul_s R)
      (C.exists_pow_res₁ R) J₁ (h₀₁ (Ideal.mem_map_of_mem _ hb)))
    p (key G₀ hK₀) (key G₁ hK₁)
  exact hgp (hI hg)

end ClassicalLanglands.Picard.TwoChartCurve
