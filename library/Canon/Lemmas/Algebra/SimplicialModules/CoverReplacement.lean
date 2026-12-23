import Canon.Lemmas.Algebra.SimplicialModules.Graded
import Canon.Lemmas.Algebra.SimplicialModules.Resolution
import Canon.Lemmas.Algebra.SimplicialModules.Semifree
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# Semifree replacements of simplicial modules

The terms above the bottom of the resolution of a module over a simplicial ring by free modules
on simplices sum to a module with a differential that is semifree at every level.  It maps onto
the module, and at every level a cycle of the kernel is a boundary in the kernel.  A map from the
ring to the module lifts to it.

## Main definitions and results

* `SimplicialDifferential.coverReplacement M`, with `coverDiff M` and `coverProj M`.
* `SimplicialDifferential.isLevelwiseSemifree_coverReplacement`.
* `SimplicialDifferential.exists_kernel_coverProj_boundary`, `exists_lift_coverProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum PresheafOfModules Limits

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- The terms of the resolution above the bottom. -/
noncomputable abbrev coverTerm (j : ℕ) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  cover (syzygy M j)

/-- The sum of the terms of the resolution above the bottom. -/
noncomputable abbrev coverReplacement :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  ∐ coverTerm M

/-- A map of the resolution between terms above the bottom. -/
noncomputable def coverStep (j : ℕ) : coverTerm M (j + 1) ⟶ coverTerm M j :=
  resolutionMap M (j + 1)

/-- The map of the resolution onto the bottom. -/
noncomputable def coverStart : coverTerm M 0 ⟶ M :=
  resolutionMap M 0

/-- The differential of the replacement. -/
noncomputable def coverDiff : coverReplacement M ⟶ coverReplacement M :=
  sumMap (coverStep M)

/-- The map onto the module, zero above the first term. -/
noncomputable def coverProj : coverReplacement M ⟶ M :=
  Sigma.desc fun j =>
    match j with
    | 0 => coverStart M
    | _ + 1 => 0

/-- The sign of the replacement: that of the index. -/
noncomputable def coverSign : coverReplacement M ⟶ coverReplacement M :=
  Sigma.desc fun j => ((-1 : ℤ) ^ j) • Sigma.ι (coverTerm M) j

/-- The part of even index. -/
noncomputable def coverEven : coverReplacement M ⟶ coverReplacement M :=
  Sigma.desc fun j => if Even j then Sigma.ι (coverTerm M) j else 0

/-- The first term is not moved. -/
theorem ι_zero_coverDiff : Sigma.ι (coverTerm M) 0 ≫ coverDiff M = 0 := by
  simp [coverDiff, sumMap]

/-- The differential on a higher term. -/
theorem ι_succ_coverDiff (j : ℕ) : Sigma.ι (coverTerm M) (j + 1) ≫ coverDiff M =
    coverStep M j ≫ Sigma.ι (coverTerm M) j := by
  simp [coverDiff, sumMap]

/-- The maps of the resolution compose to zero. -/
theorem coverStep_comp (j : ℕ) : coverStep M (j + 1) ≫ coverStep M j = 0 :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (exact_resolutionMap M (j + 1) n).apply_apply_eq_zero x)

/-- The last two maps of the resolution compose to zero. -/
theorem coverStep_comp_coverStart : coverStep M 0 ≫ coverStart M = 0 :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (exact_resolutionMap M 0 n).apply_apply_eq_zero x)

/-- The differential has square zero. -/
theorem coverDiff_comp_self : coverDiff M ≫ coverDiff M = 0 := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rcases j with _ | _ | j
  · simp [reassoc_of% (ι_zero_coverDiff M)]
  · simp [reassoc_of% (ι_succ_coverDiff M 0), ι_zero_coverDiff]
  · simp [reassoc_of% (ι_succ_coverDiff M (j + 1)), ι_succ_coverDiff,
      reassoc_of% (coverStep_comp M j)]

/-- The map onto the module kills boundaries. -/
theorem coverDiff_comp_coverProj : coverDiff M ≫ coverProj M = 0 := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rcases j with _ | _ | j
  · simp [reassoc_of% (ι_zero_coverDiff M)]
  · simp [reassoc_of% (ι_succ_coverDiff M 0), coverProj, coverStep_comp_coverStart]
  · simp [reassoc_of% (ι_succ_coverDiff M (j + 1)), coverProj]

theorem coverSign_comp_self : coverSign M ≫ coverSign M = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun j => ?_
  simp [coverSign, smul_smul, ← mul_pow]

theorem coverSign_comp_coverDiff : coverSign M ≫ coverDiff M = -(coverDiff M ≫ coverSign M) := by
  refine Sigma.hom_ext _ _ fun j => ?_
  cases j with
  | zero => simp [coverSign, ι_zero_coverDiff, reassoc_of% (ι_zero_coverDiff M)]
  | succ j =>
    simp [coverSign, ι_succ_coverDiff, reassoc_of% (ι_succ_coverDiff M j), pow_succ]

theorem coverEven_comp_self : coverEven M ≫ coverEven M = coverEven M := by
  refine Sigma.hom_ext _ _ fun j => ?_
  by_cases h : Even j <;> simp [coverEven, h]

theorem coverEven_comp_coverDiff :
    coverEven M ≫ coverDiff M = coverDiff M ≫ (𝟙 _ - coverEven M) := by
  refine Sigma.hom_ext _ _ fun j => ?_
  cases j with
  | zero => simp [coverEven, ι_zero_coverDiff, reassoc_of% (ι_zero_coverDiff M)]
  | succ j =>
    by_cases h : Even j <;>
      simp [coverEven, h, Nat.even_add_one, ι_succ_coverDiff,
        reassoc_of% (ι_succ_coverDiff M j)]

theorem coverEven_sub : coverEven M - (𝟙 _ - coverEven M) = coverSign M := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rcases Nat.even_or_odd j with h | h
  · simp [coverEven, coverSign, h, h.neg_one_pow]
  · simp [coverEven, coverSign, Nat.not_even_iff_odd.2 h, h.neg_one_pow]

/-- The values of the terms, as the level of the sum. -/
noncomputable def coverLevelMap (n : SimplexCategoryᵒᵖ) :
    (⨁ j, (coverTerm M j).obj n) →ₗ[A.obj n] (coverReplacement M).obj n :=
  DirectSum.toModule _ _ _ fun j => ((Sigma.ι (coverTerm M) j).app n).hom

theorem bijective_coverLevelMap (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (coverLevelMap M n) := by
  have hP : ∀ j x, (projection (coverTerm M) j).app n (coverLevelMap M n x) = x j := fun j x => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
    | of i v =>
      rw [← DirectSum.lof_eq_of (A.obj n), coverLevelMap, DirectSum.toModule_lof,
        DirectSum.lof_eq_of]
      rcases eq_or_ne i j with rfl | h
      · rw [DirectSum.of_eq_same]
        exact app_congr (ι_projection_self i) n v
      · rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
        exact app_congr (ι_projection_of_ne h) n v
  refine ⟨fun x y h => DFinsupp.ext fun j => ?_, fun y => ?_⟩
  · rw [← hP j x, ← hP j y, h]
  · obtain ⟨N, hN⟩ := exists_sum_projection n y
    refine ⟨∑ j ∈ Finset.range N,
      DirectSum.lof (A.obj n) ℕ _ j ((projection (coverTerm M) j).app n y), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun j _ => DirectSum.toModule_lof _ _ _).trans (hN N le_rfl)

/-- **The replacement is semifree at every level.** -/
theorem isLevelwiseSemifree_coverReplacement :
    IsLevelwiseSemifree (coverDiff M) (coverSign M) := by
  refine ⟨coverDiff_comp_self M, coverSign_comp_self M, coverSign_comp_coverDiff M, fun n => ?_⟩
  classical
  let η : ℕ → Type u := fun j =>
    (simplices fun e : Σ l : ℕ, (syzygy M j).obj (op ⦋l⦌) => e.1).obj n
  let b : ∀ j, Module.Basis (η j) (A.obj n) ((coverTerm M j).obj n) := fun j =>
    (Finsupp.basisSingleOne : Module.Basis (η j) (A.obj n) (η j →₀ A.obj n))
  let B₀ : Module.Basis (Σ j, η j) (A.obj n) (⨁ j, (coverTerm M j).obj n) := DFinsupp.basis b
  let B := B₀.map (LinearEquiv.ofBijective _ (bijective_coverLevelMap M n))
  have hB₀ : ∀ j i, B₀ ⟨j, i⟩ = DirectSum.lof (A.obj n) ℕ _ j (b j i) := fun j i => by
    refine B₀.repr.injective (Finsupp.ext fun ⟨l, m⟩ => ?_)
    rw [B₀.repr_self]
    change _ = (b l).repr ((DirectSum.lof (A.obj n) ℕ (fun j => (coverTerm M j).obj n) j (b j i) :
      ⨁ j, (coverTerm M j).obj n) l) m
    rcases eq_or_ne j l with rfl | h
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, (b j).repr_self]
      exact Finsupp.single_apply_left sigma_mk_injective _ _ _
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero,
        Finsupp.single_eq_of_ne (by simp [Ne.symm h])]
      rfl
  have hB : ∀ j i, B ⟨j, i⟩ = (Sigma.ι (coverTerm M) j).app n (b j i) := fun j i => by
    rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, hB₀]
    exact DirectSum.toModule_lof _ _ _
  refine ⟨Σ j, η j, B, fun i => i.1, fun ⟨j, i⟩ => ⟨?_, ?_⟩⟩
  · cases j with
    | zero =>
      rw [hB]
      exact Eq.subst (motive := (· ∈ _)) (app_congr (ι_zero_coverDiff M) n (b 0 i)).symm
        (Submodule.zero_mem _)
    | succ j =>
      rw [hB]
      refine Eq.subst (motive := (· ∈ _))
        (app_congr (ι_succ_coverDiff M j) n (b (j + 1) i)).symm ?_
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
        ((Sigma.ι (coverTerm M) j).app n).hom
        ((b j).mem_span ((coverStep M j).app n (b (j + 1) i))))
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, c⟩, j.lt_succ_self, hB j c⟩
  · have h := app_congr (by simp [coverSign] :
      Sigma.ι (coverTerm M) j ≫ coverSign M = ((-1 : ℤ) ^ j) • Sigma.ι (coverTerm M) j) n (b j i)
    rw [hB]
    rcases Nat.even_or_odd j with hj | hj <;> rw [hj.neg_one_pow] at h
    · exact Or.inl (h.trans (app_congr (one_smul ℤ _) n _))
    · exact Or.inr (h.trans (app_congr (neg_one_smul ℤ _) n _))

/-- The map onto the module is surjective at every level. -/
theorem surjective_coverProj (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((coverProj M).app n) := fun y => by
  obtain ⟨x, rfl⟩ := surjective_coverMap M n y
  exact ⟨(Sigma.ι (coverTerm M) 0).app n x,
    app_congr (by simp [coverProj] : Sigma.ι (coverTerm M) 0 ≫ coverProj M = coverStart M) n x⟩

/-- **A cycle of the kernel at one level is a boundary in the kernel.** -/
theorem exists_kernel_coverProj_boundary (n : SimplexCategoryᵒᵖ)
    (x : (coverReplacement M).obj n) (hx : (coverProj M).app n x = 0)
    (hdx : (coverDiff M).app n x = 0) :
    ∃ y, (coverProj M).app n y = 0 ∧ (coverDiff M).app n y = x := by
  have h₀ : projection (coverTerm M) 0 ≫ coverStart M = coverProj M := by
    refine Sigma.hom_ext _ _ fun j => ?_
    cases j with
    | zero => simp [reassoc_of% (ι_projection_self (X := coverTerm M) 0), coverProj]
    | succ j =>
      simp [reassoc_of% (ι_projection_of_ne (X := coverTerm M) (Nat.succ_ne_zero j)), coverProj]
  have hz : ∀ j, ∃ z, (coverStep M j).app n z =
      (projection (coverTerm M) j).app n x := fun j => by
    refine ((exact_resolutionMap M j n) _).1 ?_
    cases j with
    | zero => exact (app_congr h₀ n x).trans hx
    | succ j =>
      exact ((app_congr (sumMap_projection (coverStep M) j) n x).symm.trans
        (congrArg ((projection (coverTerm M) j).app n) hdx)).trans (map_zero _)
  choose z hz using hz
  obtain ⟨N, hN⟩ := exists_sum_projection n x
  refine ⟨∑ j ∈ Finset.range N, (Sigma.ι (coverTerm M) (j + 1)).app n (z j), ?_, ?_⟩
  · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
    exact app_congr (by simp [coverProj] : Sigma.ι (coverTerm M) (j + 1) ≫ coverProj M = 0) n _
  · refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (hN N le_rfl))
    exact (app_congr (ι_succ_coverDiff M j) n _).trans (congrArg _ (hz j))

/-- A map from the ring lifts to the part of index zero. -/
theorem exists_lift_coverProj
    (η : 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ M) :
    ∃ s : 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ coverReplacement M,
      s ≫ coverProj M = η ∧ s ≫ coverEven M = s ∧ s ≫ coverDiff M = 0 := by
  let σ := M.unitHomEquiv η
  let x : ∀ n : SimplexCategoryᵒᵖ,
      (simplices fun e : Σ l : ℕ, M.obj (op ⦋l⦌) => e.1).obj n := fun n =>
    ⟨⟨0, σ.1 (op ⦋0⦌)⟩, SimplexCategory.const n.unop ⦋0⦌ 0⟩
  have hx : ∀ {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l),
      (simplices fun e : Σ l : ℕ, M.obj (op ⦋l⦌) => e.1).map θ (x n) = x l := fun θ =>
    Sigma.ext rfl (heq_of_eq rfl)
  let s₀ : 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ coverTerm M 0 :=
    (coverTerm M 0).unitHomEquiv.symm (sectionsMk (fun n => ModuleCat.freeMk (x n))
      fun n l θ => (ModuleCat.freeDesc_apply _ _).trans (congrArg ModuleCat.freeMk (hx θ)))
  have hs₀ : s₀ ≫ coverStart M = η := by
    refine M.unitHomEquiv.injective (Subtype.ext (funext fun n => ?_))
    change (coverStart M).app n (s₀.app n (1 : A.obj n)) = σ.1 n
    have h₁ : s₀.app n (1 : A.obj n) = ModuleCat.freeMk (x n) := one_smul _ _
    rw [h₁]
    exact (ModuleCat.freeDesc_apply _ _).trans (σ.2 (SimplexCategory.const n.unop ⦋0⦌ 0).op)
  refine ⟨s₀ ≫ Sigma.ι (coverTerm M) 0, ?_, ?_, ?_⟩
  · simpa [coverProj] using hs₀
  · simp [coverEven]
  · rw [Category.assoc, ι_zero_coverDiff, comp_zero]

end SimplicialDifferential
