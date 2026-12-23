/-
The constant open topological conformal field theory.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointFunctor

/-!
# The constant open theory

For `d = 0` the ground ring at every boundary type is an open topological conformal field theory: a
cell acts by `1` in dimension zero and by `0` otherwise.  It is the theory of the Frobenius
algebra `K` with the identity trace, on every set of branes.

## Main definitions

* `ChainFactorization.constantOpenTheory`: the theory.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable (K : Type u) [Field K] [CharZero K] (L : Type u)

/-- The degree-zero grading of the ground field. -/
def constantDeg (n : ℤ) : Submodule K K := if n = 0 then ⊤ else ⊥

variable {K L}

theorem mem_constantDeg {n : ℤ} {x : K} : x ∈ constantDeg K n ↔ n = 0 ∨ x = 0 := by
  by_cases h : n = 0 <;> simp [constantDeg, h]

variable (K L)

/-- The module that is the ground field everywhere, a cell acting by its count. -/
def constantModule : LeftModule.{u, u, u, u} K (Open K 0 L) where
  obj _ := ModuleCat.of K K
  deg _ := constantDeg K
  decomposition _ := DirectSum.IsInternal.chooseDecomposition _ (by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun n => ?_, top_unique (le_iSup_of_le (0 : ℤ) (by simp [constantDeg]))⟩
    by_cases h : n = 0
    · subst h
      simp +contextual [constantDeg]
    · simp [constantDeg, h])
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {a a'} :=
    { toFun := fun φ => pointChainCount K a.obj.boundary a'.obj.boundary φ.hom • LinearMap.id
      map_add' := fun φ ψ => by
        show (pointChainCount K _ _ (φ.hom + ψ.hom)) • LinearMap.id = _
        rw [map_add, add_smul]
      map_smul' := fun c φ => by
        show (pointChainCount K _ _ (c • φ.hom)) • LinearMap.id = _
        rw [map_smul, RingHom.id_apply, smul_assoc] }
  act_mem {a a' p q φ x} hφ hx := by
    show pointChainCount K _ _ φ.hom • x ∈ constantDeg K (q + p)
    rcases eq_or_ne p 0 with rfl | hp
    · exact Submodule.smul_mem _ _ (by simpa using hx)
    · erw [pointChainCount_of_ne hp (show φ.hom ∈ chainsOfDegree K 0 _ _ p from hφ)]
      exact (zero_smul K x).symm ▸ zero_mem _
  d_act {a a' p φ} x _ := by
    show (0 : K) = pointChainCount K _ _ (ChainDGCategory.d (R := K) a a' φ).hom • x +
      p.negOnePow • (pointChainCount K _ _ φ.hom • (0 : K))
    rw [boundary_count]
    simp
  act_id {a} x := by
    show pointChainCount K _ _ (surfaceRelabel K 0 (BoundaryIso.refl a.obj.boundary)) • x = x
    rw [relabel_count, one_smul]
  act_comp φ ψ x := by
    show pointChainCount K _ _ (φ ≫ ψ).hom • x =
      pointChainCount K _ _ ψ.hom • (pointChainCount K _ _ φ.hom • x)
    rw [openComp_count, smul_smul, mul_comm]
  μ _ _ := (TensorProduct.lid K K).toLinearMap
  μ_mem {a a' p q x y} hx hy := by
    show (x : K) * y ∈ constantDeg K (p + q)
    rw [mem_constantDeg]
    rcases mem_constantDeg.1 hx with rfl | rfl
    · rcases mem_constantDeg.1 hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (mul_zero x)
    · exact Or.inr (zero_mul y)
  d_μ {a a' p x} y hx := by
    show (0 : K) = (0 : K) * y + p.negOnePow • ((x : K) * 0)
    simp
  μ_act {a b a' b' p q} φ {ψ x} y hx hψ := by
    show (pointChainCount K _ _ φ.hom * x) * (pointChainCount K _ _ ψ.hom * y) =
      (p * q).negOnePow • (pointChainCount K _ _ (tensorHom φ ψ).hom * (x * y))
    rcases mem_constantDeg.1 hx with rfl | rfl
    · show _ = _ • (pointChainCount K _ _ (CellList.unionChains K 0 _ _ _ _ φ.hom ψ.hom) * _)
      rw [union_count, zero_mul, Int.negOnePow_zero, one_smul]
      ring
    · simp
  μ_assoc {a a' a''} x y z := by
    show pointChainCount K _ _
        (surfaceRelabel K 0 (BoundaryIso.assoc a.obj.boundary a'.obj.boundary a''.obj.boundary)) *
      (x * y * z) = x * (y * z)
    rw [relabel_count, one_mul, mul_assoc]
  μ_braiding {a a' p q x y} hx hy := by
    show pointChainCount K _ _
        (surfaceRelabel K 0 (BoundaryIso.swap a.obj.boundary a'.obj.boundary)) * (x * y) =
      (p * q).negOnePow • ((y : K) * x)
    rw [relabel_count, one_mul]
    rcases mem_constantDeg.1 hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul, mul_comm]
    · simp

variable {K L}

private theorem isHomologyIso_bijective {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {dM : M →ₗ[K] M} {dN : N →ₗ[K] N} {f : M →ₗ[K] N}
    (hM : dM = 0) (hN : dN = 0)
    (h : Function.Bijective f) : IsHomologyIso dM dN f := by
  subst hM hN
  refine ⟨by simp, fun x _ hr => ?_, fun z _ => ?_⟩
  · obtain ⟨y, hy⟩ := hr
    exact ⟨0, h.1 (by rw [map_zero, map_zero, ← hy, LinearMap.zero_apply])⟩
  · obtain ⟨x, rfl⟩ := h.2 z
    exact ⟨x, rfl, by simp⟩

variable (K L)

private theorem bijective_toSpanSingleton_one :
    Function.Bijective (LinearMap.toSpanSingleton K K (1 : K)) :=
  ⟨fun x y h => by simpa using h, fun z => ⟨z, by simp⟩⟩

private theorem tensorD_constant (a a' : Open K 0 L) :
    tensorD (constantModule K L).toComplexFamily (constantModule K L).toComplexFamily a a' = 0 := by
  have hd : ∀ b, (constantModule K L).d b = 0 := fun _ => rfl
  simp only [tensorD, hd, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]

/-- The constant open theory, in dimension `0`. -/
def constantOpenTheory : OpenTCFT K 0 L :=
  ⟨constantModule K L,
    fun a a' => isHomologyIso_bijective (tensorD_constant K L a a') rfl
      (TensorProduct.lid K K).bijective⟩

/-- The constant theory has the homology of the ground field at the empty boundary type. -/
theorem hasUnitHomology_constantOpenTheory :
    HasUnitHomology (constantOpenTheory K L).obj (emptyOpen K 0 L) :=
  ⟨(1 : K), (mem_constantDeg (K := K)).2 (Or.inl rfl),
    isHomologyIso_bijective rfl rfl (bijective_toSpanSingleton_one K)⟩

end ChainFactorization

end
