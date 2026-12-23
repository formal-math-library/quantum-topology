import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramChains
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The normalised complex of a diagram of modules

The normalised complex has a generator of degree `n` for each nondegenerate `n`-simplex and each
basis element of its module. Its differential is the alternating sum of the faces with the
degenerate simplices left out.

* `DerivedGeometry.diagramProj W p n`: leaving out the degenerate simplices, which kills the
  degeneracies and commutes with the alternating sum of the faces.
* `DerivedGeometry.diagramComplex W p`: the semifree module, with
  `DerivedGeometry.diagramComplexIncl`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

open AlgebraicTopology.AlternatingFaceMapComplex (objD d_squared)

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u} [Field k]
  (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- A nondegenerate simplex and a basis element of its module. -/
abbrev DiagramModuleCell (n : ℕ) : Set (DiagramBasis p W (op ⦋n⦌)) :=
  {i | i.1 ∈ K.nonDegenerate n}

/-- Leaving out the degenerate simplices. -/
def diagramProj (n : ℕ) :
    (DiagramBasis p W (op ⦋n⦌) →₀ k) →ₗ[k] DiagramModuleCell p W n →₀ k :=
  Finsupp.lsubtypeDomain _

/-- The combinations of nondegenerate simplices. -/
def diagramSect (n : ℕ) :
    (DiagramModuleCell p W n →₀ k) →ₗ[k] DiagramBasis p W (op ⦋n⦌) →₀ k :=
  Finsupp.lmapDomain k k Subtype.val

theorem diagramProj_diagramSect (n : ℕ) :
    diagramProj p W n ∘ₗ diagramSect p W n = LinearMap.id := by
  ext i j
  simp only [diagramProj, diagramSect]
  simpa [Finsupp.lsubtypeDomain_apply] using
    Finsupp.single_apply_left Subtype.val_injective i j (1 : k)

theorem diagramProj_incl_eq_zero {n : ℕ} {σ : K _⦋n⦌} (h : σ ∈ K.degenerate n)
    (v : (firstModules p W).obj (K.elementsMk (op ⦋n⦌) σ)) :
    diagramProj p W n (diagramModuleIncl p W (K.elementsMk (op ⦋n⦌) σ) v) = 0 := by
  refine Finsupp.ext fun i => ?_
  show Finsupp.mapDomain (Sigma.mk σ) _ i.1 = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨b, hb⟩
    exact i.2 (show i.1.1 ∈ K.degenerate n from hb ▸ h))

/-- Degeneracies are left out. -/
theorem diagramProj_σ {n : ℕ} (j : Fin (n + 1)) (a : DiagramBasis p W (op ⦋n⦌) →₀ k) :
    diagramProj p W (n + 1) (diagramModuleMap p W (SimplexCategory.σ j).op a) = 0 := by
  suffices h : diagramProj p W (n + 1) ∘ₗ diagramModuleMap p W (SimplexCategory.σ j).op = 0 from
    LinearMap.congr_fun h a
  refine diagramChains_hom_ext p W fun σ v => ?_
  refine (congrArg (diagramProj p W (n + 1)) (diagramModuleMap_incl p W
    (CategoryOfElements.homMk (K.elementsMk (op ⦋n⦌) σ)
      (K.elementsMk (op ⦋n + 1⦌) (K.map (SimplexCategory.σ j).op σ))
      (SimplexCategory.σ j).op rfl) v)).trans ?_
  exact diagramProj_incl_eq_zero p W (SSet.σ_mem_degenerate K j σ) _

theorem diagramSect_proj_incl {n : ℕ} {σ : K _⦋n⦌} (h : σ ∉ K.degenerate n)
    (v : (firstModules p W).obj (K.elementsMk (op ⦋n⦌) σ)) :
    diagramSect p W n (diagramProj p W n (diagramModuleIncl p W (K.elementsMk (op ⦋n⦌) σ) v)) =
      diagramModuleIncl p W (K.elementsMk (op ⦋n⦌) σ) v := by
  refine Finsupp.ext fun i => ?_
  by_cases hi : i ∈ DiagramModuleCell p W n
  · exact (Finsupp.mapDomain_apply Subtype.val_injective _ ⟨i, hi⟩).trans rfl
  · refine (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi)).trans
      (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm
    rintro ⟨b, rfl⟩
    exact hi h

/-- An element at a degenerate simplex is a degeneracy. -/
theorem exists_σ_eq_incl {n : ℕ} {σ : K _⦋n + 1⦌} (h : σ ∈ K.degenerate (n + 1))
    (v : (firstModules p W).obj (K.elementsMk (op ⦋n + 1⦌) σ)) :
    ∃ (j : Fin (n + 1)) (a : DiagramBasis p W (op ⦋n⦌) →₀ k),
      diagramModuleMap p W (SimplexCategory.σ j).op a =
        diagramModuleIncl p W (K.elementsMk (op ⦋n + 1⦌) σ) v := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
  obtain ⟨j, y, hy⟩ := h
  let g : K.elementsMk (op ⦋n⦌) y ⟶ K.elementsMk (op ⦋n + 1⦌) σ :=
    CategoryOfElements.homMk (K.elementsMk (op ⦋n⦌) y) (K.elementsMk (op ⦋n + 1⦌) σ)
      (SimplexCategory.σ j).op hy
  have h₀ : IsIso ((firstVertexFunctor p).map g) :=
    isIso_firstVertexMap p g (Fin.predAbove_right_zero (i := j))
  have h₁ : IsIso ((firstModules p W).map g) := Functor.map_isIso W ((firstVertexFunctor p).map g)
  refine ⟨j, diagramModuleIncl p W _ ((inv ((firstModules p W).map g)).hom v),
    (diagramModuleMap_incl p W g _).trans (congrArg _ ?_)⟩
  exact LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (IsIso.inv_hom_id ((firstModules p W).map g))) v

/-- The alternating sum of the faces. -/
abbrev diagramD (n : ℕ) :
    (DiagramBasis p W (op ⦋n + 1⦌) →₀ k) →ₗ[k] DiagramBasis p W (op ⦋n⦌) →₀ k :=
  (objD (diagramModuleChains p W) n).hom

theorem diagramD_apply {n : ℕ} (a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k) :
    diagramD p W n a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • diagramModuleMap p W (SimplexCategory.δ i).op a := by
  let ev : ((diagramModuleChains p W) _⦋n + 1⦌ ⟶ (diagramModuleChains p W) _⦋n⦌) →+
      (diagramModuleChains p W) _⦋n⦌ := AddMonoidHom.mk' (fun g => g.hom a) fun _ _ => rfl
  refine (map_sum ev (fun i : Fin (n + 2) =>
    (-1 : ℤ) ^ (i : ℕ) • (diagramModuleChains p W).δ i) Finset.univ).trans ?_
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

/-- The alternating sum of the faces of a degeneracy is left out. -/
theorem diagramProj_diagramD_σ {n : ℕ} (j : Fin (n + 1)) (a : DiagramBasis p W (op ⦋n⦌) →₀ k) :
    diagramProj p W n (diagramD p W n (diagramModuleMap p W (SimplexCategory.σ j).op a)) = 0 := by
  have hc : ∀ i : Fin (n + 2),
      diagramModuleMap p W (SimplexCategory.δ i).op
          (diagramModuleMap p W (SimplexCategory.σ j).op a) =
        diagramModuleMap p W (SimplexCategory.δ i ≫ SimplexCategory.σ j).op a := fun i =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((diagramModuleChains p W).map_comp (SimplexCategory.σ j).op (SimplexCategory.δ i).op)) a).symm
  rw [diagramD_apply, map_sum]
  simp only [hc, map_zsmul]
  have h0 : ∀ i : Fin (n + 2), i ≠ j.castSucc → i ≠ j.succ →
      diagramProj p W n (diagramModuleMap p W (SimplexCategory.δ i ≫ SimplexCategory.σ j).op a)
        = 0 := by
    intro i h₁ h₂
    cases n with
    | zero =>
      obtain rfl := Fin.fin_one_eq_zero j
      fin_cases i
      · exact absurd rfl h₁
      · exact absurd rfl h₂
    | succ m =>
      have hs : ∃ (l : Fin (m + 1)) (i' : Fin (m + 2)),
          SimplexCategory.δ i ≫ SimplexCategory.σ j =
            SimplexCategory.σ l ≫ SimplexCategory.δ i' := by
        rcases lt_or_gt_of_ne h₁ with h | h
        · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2
            (show j ≠ 0 from fun h' => by subst h'; exact absurd h (Fin.not_lt_zero i))
          refine ⟨l, i.castPred (fun h' => by subst h'; simp [Fin.lt_def] at h; omega), ?_⟩
          rw [← SimplexCategory.δ_comp_σ_of_le (i := i.castPred _) (j := l)]
          · simp
          · simp [Fin.lt_def, Fin.le_def] at h ⊢; omega
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2
            (show i ≠ 0 from fun h' => by subst h'; simp at h)
          obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2
            (show j ≠ Fin.last (m + 1) from fun h' => by
            subst h'; apply h₂; simp [Fin.lt_def, Fin.ext_iff] at h ⊢; omega)
          refine ⟨l, i', SimplexCategory.δ_comp_σ_of_gt ?_⟩
          simp [Fin.lt_def, Fin.ext_iff] at h h₂ ⊢; omega
      obtain ⟨l, i', e⟩ := hs
      rw [e]
      refine (congrArg (diagramProj p W (m + 1)) (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_comp (SimplexCategory.δ i').op
          (SimplexCategory.σ l).op)) a)).trans ?_
      exact diagramProj_σ p W l _
  rw [← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ}) (fun i _ hi => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [h0 i hi.1 hi.2, smul_zero])]
  rw [Finset.sum_pair Fin.castSucc_lt_succ.ne, SimplexCategory.δ_comp_σ_self,
    SimplexCategory.δ_comp_σ_succ, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, add_neg_cancel]

/-- The alternating sum of the faces passes to the nondegenerate simplices. -/
theorem diagramProj_diagramD_sect {n : ℕ} (a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k) :
    diagramProj p W n (diagramD p W n (diagramSect p W (n + 1) (diagramProj p W (n + 1) a))) =
      diagramProj p W n (diagramD p W n a) := by
  suffices h : (diagramProj p W n ∘ₗ diagramD p W n) ∘ₗ
      (diagramSect p W (n + 1) ∘ₗ diagramProj p W (n + 1)) =
        diagramProj p W n ∘ₗ diagramD p W n from LinearMap.congr_fun h a
  refine diagramChains_hom_ext p W fun σ v => ?_
  simp only [LinearMap.comp_apply]
  by_cases h : σ ∈ K.degenerate (n + 1)
  · obtain ⟨j, b, hb⟩ := exists_σ_eq_incl p W h v
    rw [← hb, diagramProj_σ, map_zero, map_zero, map_zero]
    exact (diagramProj_diagramD_σ p W j b).symm
  · rw [diagramSect_proj_incl p W h]

/-- The differential on nondegenerate simplices. -/
def diagramCellD (n : ℕ) :
    (DiagramModuleCell p W (n + 1) →₀ k) →ₗ[k] DiagramModuleCell p W n →₀ k :=
  diagramProj p W n ∘ₗ diagramD p W n ∘ₗ diagramSect p W (n + 1)

theorem diagramCellD_proj {n : ℕ} (a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k) :
    diagramCellD p W n (diagramProj p W (n + 1) a) = diagramProj p W n (diagramD p W n a) :=
  diagramProj_diagramD_sect p W a

theorem diagramCellD_comp (n : ℕ) (a : DiagramModuleCell p W (n + 2) →₀ k) :
    diagramCellD p W n (diagramCellD p W (n + 1) a) = 0 := by
  refine (diagramCellD_proj p W _).trans ?_
  rw [LinearMap.comp_apply]
  rw [show diagramD p W n (diagramD p W (n + 1) (diagramSect p W (n + 2) a)) = 0 from
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (d_squared (diagramModuleChains p W) n))
      (diagramSect p W (n + 2) a), map_zero]

/-- The generators. -/
abbrev DiagramGenerator : Type u :=
  Σ n, DiagramModuleCell p W n

/-- The generators of one dimension. -/
abbrev diagramGenerator (n : ℕ) (i : DiagramModuleCell p W n) : DiagramGenerator p W :=
  ⟨n, i⟩

/-- The differential of a generator. -/
def diagramDifferential (g : DiagramGenerator p W) : DiagramGenerator p W →₀ k :=
  match g with
  | ⟨0, _⟩ => 0
  | ⟨n + 1, i⟩ =>
    Finsupp.mapDomain (diagramGenerator p W n) (diagramCellD p W n (Finsupp.single i 1))

theorem linearCombination_diagramDifferential {n : ℕ}
    (a : DiagramModuleCell p W (n + 1) →₀ k) :
    Finsupp.linearCombination k (diagramDifferential p W)
        (Finsupp.mapDomain (diagramGenerator p W (n + 1)) a) =
      Finsupp.mapDomain (diagramGenerator p W n) (diagramCellD p W n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single i c =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, diagramDifferential,
      ← Finsupp.mapDomain_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem linearCombination_diagramDifferential_zero (a : DiagramModuleCell p W 0 →₀ k) :
    Finsupp.linearCombination k (diagramDifferential p W)
      (Finsupp.mapDomain (diagramGenerator p W 0) a) = 0 := by
  rw [Finsupp.linearCombination_mapDomain]
  exact LinearMap.congr_fun (Finsupp.linearCombination_zero _ _ k) a

theorem extendD_single_ground {ι : Type u} (δ : ι → (ι →₀ (groundAlgebra k).obj.carrier)) (i : ι)
    (c : (groundAlgebra k).obj.carrier) :
    SemifreeModule.extendD (groundAlgebra k).obj δ (Finsupp.single i c) = c • δ i := by
  refine (SemifreeModule.extendD_single δ i c).trans ?_
  have h₀ : (groundAlgebra k).obj.d c = 0 := rfl
  have h₁ : Twist.twist (groundAlgebra k).obj c = c := by
    rw [Twist.twist_apply (n := 0) (show c ∈ (groundAlgebra k).obj.deg 0 by
      show (_ : k) ∈ groundDeg k 0
      simp [groundDeg])]
    simp
  rw [h₀, h₁, Finsupp.single_zero, zero_add]

/-- Over the ground ring the differential is linear. -/
theorem extendD_ground {ι : Type u} (δ : ι → (ι →₀ (groundAlgebra k).obj.carrier))
    (x : ι →₀ (groundAlgebra k).obj.carrier) :
    SemifreeModule.extendD (groundAlgebra k).obj δ x =
      (show ι →₀ (groundAlgebra k).obj.carrier from
        Finsupp.linearCombination k (show ι → (ι →₀ k) from δ) (show ι →₀ k from x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    exact (extendD_single_ground δ i c).trans
      (Finsupp.linearCombination_single k (v := (show ι → (ι →₀ k) from δ)) c i).symm

/-- The normalised complex of a diagram of modules. -/
def diagramComplex : SemifreeModule (groundAlgebra k).obj where
  basis := DiagramGenerator p W
  degree i := i.1
  rank i := i.1
  differential := diagramDifferential p W
  differential_mem := by
    rintro ⟨_ | n, i⟩ ⟨m, j⟩
    · exact zero_mem _
    · show _ ∈ groundDeg k _
      rcases eq_or_ne m n with rfl | hm
      · rw [show ((m + 1 : ℕ) : ℤ) - 1 - (m : ℤ) = 0 by push_cast; ring]
        simp [groundDeg]
      · rw [show (diagramDifferential p W ⟨n + 1, i⟩) ⟨m, j⟩ = 0 from
          Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨a, ha⟩
          exact hm (congrArg (fun g : DiagramGenerator p W => g.1) ha).symm)]
        exact zero_mem _
  rank_lt := by
    rintro ⟨_ | n, i⟩ ⟨m, j⟩ h
    · exact absurd rfl h
    · rcases eq_or_ne m n with rfl | hm
      · exact Nat.lt_succ_self _
      · exact absurd (Finsupp.mapDomain_of_notMem_range _ _
          (by
          rintro ⟨a, ha⟩
          exact hm (congrArg (fun g : DiagramGenerator p W => g.1) ha).symm)) h
  differential_sq := by
    rintro ⟨_ | _ | n, i⟩ <;> refine (extendD_ground _ _).trans ?_
    · exact map_zero _
    · exact linearCombination_diagramDifferential_zero p W _
    · refine (linearCombination_diagramDifferential p W _).trans ?_
      rw [diagramCellD_comp, Finsupp.mapDomain_zero]

/-- The inclusion of the combinations of nondegenerate simplices of one dimension. -/
def diagramComplexIncl (n : ℕ) :
    (DiagramModuleCell p W n →₀ k) →+ (diagramComplex p W).toDGModule.carrier :=
  Finsupp.mapDomain.addMonoidHom (diagramGenerator p W n)

theorem diagramComplexIncl_mem (n : ℕ) (a : DiagramModuleCell p W n →₀ k) :
    diagramComplexIncl p W n a ∈ (diagramComplex p W).toDGModule.deg n := by
  rintro ⟨m, j⟩
  show _ ∈ groundDeg k _
  rcases eq_or_ne m n with rfl | hm
  · simp [groundDeg, diagramComplex]
  · show Finsupp.mapDomain (diagramGenerator p W n) a ⟨m, j⟩ ∈ groundDeg k _
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨b, hb⟩
      exact hm (congrArg (fun g : DiagramGenerator p W => g.1) hb).symm)]
    exact zero_mem _

theorem d_diagramComplexIncl {n : ℕ} (a : DiagramModuleCell p W (n + 1) →₀ k) :
    (diagramComplex p W).toDGModule.d (diagramComplexIncl p W (n + 1) a) =
      diagramComplexIncl p W n (diagramCellD p W n a) :=
  (extendD_ground _ _).trans (linearCombination_diagramDifferential p W a)

theorem d_diagramComplexIncl_zero (a : DiagramModuleCell p W 0 →₀ k) :
    (diagramComplex p W).toDGModule.d (diagramComplexIncl p W 0 a) = 0 := by
  exact (extendD_ground _ _).trans (linearCombination_diagramDifferential_zero p W a)

end DerivedGeometry
