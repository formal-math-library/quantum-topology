import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Weights
import Canon.Lemmas.ComplementaryLemmas.RealizedMap.Common

/-!
# The realisation of the multicocycles is the space of linear combinations

The realisation of the simplicial set of `n`-fold cocycles with values in `A` is homeomorphic to the
space of linear combinations of points of the `n`-sphere with coefficients in `A`.

## Main definitions

* `ComplementaryLemmas.MultiCocycle.realization`: the homeomorphism, with `realization_simplexMap`.
-/

open CategoryTheory Finset Function Simplicial
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.MultiCocycle

variable {A : Type} [AddCommGroup A] {n N : ℕ}

/-- The cocycle with one value that separates the vertices before given places. -/
def separate (pos : Fin n → Fin (N + 1)) (a : A) : MultiCocycle A (Fin (N + 1)) n :=
  ⟨fun p => (∏ l, ((if pos l ≤ (p l).2 then 1 else 0) - if pos l ≤ (p l).1 then 1 else 0) : ℤ) • a,
    fun i p x y z => by
      simp only [← add_smul, ← mul_prod_erase univ _ (mem_univ i), update_self]
      have h (q : Fin (N + 1) × Fin (N + 1)) :
          (∏ l ∈ univ.erase i, ((if pos l ≤ (update p i q l).2 then 1 else 0) -
            if pos l ≤ (update p i q l).1 then 1 else 0) : ℤ) =
          ∏ l ∈ univ.erase i, ((if pos l ≤ (p l).2 then 1 else 0) -
            if pos l ≤ (p l).1 then 1 else 0) :=
        prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]
      rw [h, h, h]
      congr 1
      ring⟩

open Classical in
/-- The linear combination of that cocycle is a multiple of a point. -/
theorem coeff_point_separate {pos : Fin n → Fin (N + 1)} {t : stdSimplex ℝ (Fin (N + 1))}
    {u : Fin n → I} (h : ∀ l, upperWeight t (pos l) = u l) (a : A) (x : Fin n → ℝ) :
    (point (separate pos a) t).coeff x = if cubeCollapse u = x then a else 0 := by
  rw [coeff_point]
  change (∏ l, ((if pos l ≤ (jump t (x l)).2 then 1 else 0) -
    if pos l ≤ (jump t (x l)).1 then 1 else 0) : ℤ) • a = _
  have e (l : Fin n) : ((if pos l ≤ (jump t (x l)).2 then 1 else 0) -
      if pos l ≤ (jump t (x l)).1 then 1 else 0 : ℤ) = if u l = place (x l) then 1 else 0 := by
    simp only [le_jump_snd_iff, le_jump_fst_iff, h, Subtype.coe_le_coe, Subtype.coe_lt_coe]
    rcases lt_trichotomy (u l) (place (x l)) with hl | hl | hl
    · simp [hl.not_ge, hl.not_gt, hl.ne]
    · simp [hl]
    · simp [hl, hl.le, hl.ne']
  simp only [e, prod_boole, mem_univ, true_imp_iff, ite_smul, one_smul, zero_smul,
    cubeCollapse_eq_coe_iff]

/-- The sum of such cocycles gives a linear combination of the given points. -/
theorem point_sum_separate {ι : Type} [Fintype ι] {pos : ι → Fin n → Fin (N + 1)}
    {t : stdSimplex ℝ (Fin (N + 1))} {u : ι → Fin n → I}
    (h : ∀ i l, upperWeight t (pos i l) = u i l) (a : ι → A) :
    point (∑ i, separate (pos i) (a i)) t =
      LinearSphere.combination a fun i => cubeCollapse (u i) := by
  classical
  ext x
  rw [coeff_point, LinearSphere.coeff_combination, AddSubgroup.val_finsetSum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => (coeff_point _ _ _).symm.trans (coeff_point_separate (h i) _ x)

/-- The linear combinations given by the points of a simplex. -/
def pointMap (c : (space A n) _⦋N⦌) : C(stdSimplex ℝ (Fin (N + 1)), LinearSphere A n) :=
  ⟨point (k := N) c, continuous_point _⟩

variable (A n) in
/-- There is a map from the realisation of the multicocycles to the space of linear combinations. -/
theorem exists_realizationMap : ∃ F : C(SSet.toTop.obj (space A n), LinearSphere A n),
    ∀ k (c : (space A n) _⦋k⦌) t, F (SSet.simplexMap c t) = pointMap c t :=
  exists_map_simplexMap (X := space A n) (fun _ c => pointMap c) fun _ _ f c t =>
    point_map c f.toOrderHom.monotone t

variable (A n) in
/-- The map from the realisation of the multicocycles to the space of linear combinations. -/
def realizationMap : C(SSet.toTop.obj (space A n), LinearSphere A n) :=
  (exists_realizationMap A n).choose

theorem realizationMap_simplexMap (c : (space A n) _⦋N⦌) (t : stdSimplex ℝ (Fin (N + 1))) :
    realizationMap A n (SSet.simplexMap c t) = point (k := N) c t :=
  (exists_realizationMap A n).choose_spec N c t

/-- The sum of the cocycles that separate the vertices before given places, as a simplex. -/
def grid {ι : Type} [Fintype ι] (pos : ι → Fin n → Fin (N + 1)) (a : ι → A) :
    (space A n) _⦋N⦌ :=
  ∑ i, separate (pos i) (a i)

/-- The linear combinations of given points come from the simplices of those sums. -/
theorem realizationMap_grid {ι : Type} [Fintype ι] {pos : ι → Fin n → Fin (N + 1)}
    {t : stdSimplex ℝ (Fin (N + 1))} {u : ι → Fin n → I}
    (h : ∀ i l, upperWeight t (pos i l) = u i l) (a : ι → A) :
    realizationMap A n (SSet.simplexMap (grid pos a) t) =
      LinearSphere.combination a fun i => cubeCollapse (u i) :=
  (realizationMap_simplexMap _ t).trans (point_sum_separate h a)

theorem bijective_realizationMap : Bijective (realizationMap A n) := by
  refine ⟨fun x y h => ?_, fun f => ?_⟩
  · obtain ⟨k, c, d, w, hw, rfl, rfl⟩ := exists_common_coordinates x y
    rw [realizationMap_simplexMap, realizationMap_simplexMap] at h
    rw [point_injective hw h]
  · obtain ⟨j, a, x, rfl⟩ := LinearSphere.exists_combination_coe_eq f
    obtain ⟨pos, t, h⟩ := exists_upperWeight_eq fun i : Fin j × Fin n => place (x i.1 i.2)
    refine ⟨_, (realizationMap_grid (pos := curry pos) (fun i l => h (i, l)) a).trans ?_⟩
    exact congrArg _ (funext fun i => (cubeCollapse_eq_coe_iff _ _).2 fun _ => rfl)

/-- A map out of a compact space onto a Hausdorff space detects continuity. -/
theorem continuous_of_comp {Q X Z : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] {U : Q → X} (hU : Continuous U)
    (hs : Surjective U) {G : X → Z} (h : Continuous (G ∘ U)) : Continuous G :=
  (hU.isClosedMap.isQuotientMap hU hs).continuous_iff.2 h

variable (A n) in
/-- The bijection from the realisation of the multicocycles to the space of linear combinations. -/
def realizationEquiv : SSet.toTop.obj (space A n) ≃ LinearSphere A n :=
  Equiv.ofBijective _ bijective_realizationMap

/-- The inverse map is continuous in the points of the cube. -/
theorem continuous_realizationEquiv_symm_collapse {j : ℕ} (a : Fin j → A) :
    Continuous fun u : Fin j → Fin n → I => (realizationEquiv A n).symm
      (LinearSphere.combination a fun i => cubeCollapse (u i)) := by
  let ι := Fin j × Fin n
  let U : (ι → Fin (Fintype.card ι + 1)) × stdSimplex ℝ (Fin (Fintype.card ι + 1)) →
      Fin j → Fin n → I := fun q i l => weightPlace q.2 (q.1 (i, l))
  have hs : Surjective U := fun u => by
    obtain ⟨pos, t, h⟩ := exists_upperWeight_eq fun i : ι => u i.1 i.2
    exact ⟨(pos, t), funext fun i => funext fun l => Subtype.ext (h (i, l))⟩
  have hU : Continuous U := continuous_prod_of_discrete_left.2 fun pos => continuous_pi fun i =>
    continuous_pi fun l => (continuous_upperWeight _).subtype_mk _
  refine continuous_of_comp hU hs (continuous_prod_of_discrete_left.2 fun pos => ?_)
  refine (SSet.simplexMap (grid (curry pos) a)).continuous.congr fun t => ?_
  refine (Equiv.eq_symm_apply _).2 (realizationMap_grid (fun i l => rfl) a)

variable (A n) in
theorem continuous_realizationEquiv_symm : Continuous (realizationEquiv A n).symm := by
  refine LinearSphere.continuous_iff.2 fun j a => ?_
  cases n with
  | zero =>
    have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
    exact continuous_of_discreteTopology
  | succ d =>
    refine continuous_of_comp (U := fun u : Fin j → Fin (d + 1) → I => fun i => cubeCollapse (u i))
      (continuous_pi fun i => continuous_cubeCollapse.comp (continuous_apply i)) (fun y => ?_)
      (continuous_realizationEquiv_symm_collapse a)
    choose u hu using fun i =>
      (FurtherTheory.StableConjugation.isQuotientMap_cubeToSphere d).surjective (y i)
    exact ⟨u, funext fun i => (cubeCollapse_eq_cubeToSphere _).trans (hu i)⟩

variable (A n) in
/-- The homeomorphism from the realisation of the multicocycles to the space of linear
combinations. -/
def realization : SSet.toTop.obj (space A n) ≃ₜ LinearSphere A n where
  toEquiv := realizationEquiv A n
  continuous_toFun := (realizationMap A n).continuous
  continuous_invFun := continuous_realizationEquiv_symm A n

theorem realization_simplexMap (c : (space A n) _⦋N⦌) (t : stdSimplex ℝ (Fin (N + 1))) :
    realization A n (SSet.simplexMap c t) = point (k := N) c t :=
  realizationMap_simplexMap c t

end ComplementaryLemmas.MultiCocycle
