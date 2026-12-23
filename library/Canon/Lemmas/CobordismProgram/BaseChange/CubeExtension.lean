import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Extending lifts over open sets of Euclidean space, cube by cube

A map has cube lifts when every map of a cube into its target, with a lift over the boundary, has
a lift extending that one.  Such a map then lifts maps of relatively open subsets of a closed
cubical subset of `ℝ^M`, extending any lift given over a closed cubical part: the open set is
exhausted by finite unions of dyadic cubes, which are filled in face by face.

## Main definitions

* `CobordismProgram.BaseChange.HasCubeLifts p`: the lifting property.
* `CobordismProgram.BaseChange.IsCubical j S`: `S` is a union of faces of the grid of mesh `2⁻ʲ`.

## Main results

* `CobordismProgram.BaseChange.HasCubeLifts.exists_lift_inter`: lifts over open sets.
-/

open Set Metric Filter
open scoped Topology unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Maps of cubes into the target lift, extending any lift given over the boundary. -/
def HasCubeLifts (p : C(A, B)) : Prop :=
  ∀ (k : ℕ) (b : C(Fin k → I, B)) (a : C(Cube.boundary (Fin k), A)), (∀ z, p (a z) = b z) →
    ∃ c : C(Fin k → I, A), (∀ z : Cube.boundary (Fin k), c z = a z) ∧ ∀ u, p (c u) = b u

/-- A map with cube lifts onto a nonempty target has a nonempty source. -/
theorem HasCubeLifts.nonempty {p : C(A, B)} (hp : HasCubeLifts p) (b : B) : Nonempty A := by
  have hb : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z => z.2.elim fun i _ => i.elim0⟩
  obtain ⟨c, -, -⟩ := hp 0 (ContinuousMap.const _ b) ⟨fun z => isEmptyElim z, by fun_prop⟩
    fun z => isEmptyElim z
  exact ⟨c fun i => i.elim0⟩

variable {M : ℕ} {j : ℕ}

/-- The integers next to the coordinates of a point in the grid of mesh `2⁻ʲ`. -/
def key (j : ℕ) (x : Fin M → ℝ) : Fin M → ℤ × ℤ := fun i => (⌊x i * 2 ^ j⌋, ⌈x i * 2 ^ j⌉)

/-- The smallest closed face of the grid of mesh `2⁻ʲ` containing a point. -/
def star (j : ℕ) (x : Fin M → ℝ) : Set (Fin M → ℝ) :=
  {y | ∀ i, (⌊x i * 2 ^ j⌋ : ℝ) ≤ y i * 2 ^ j ∧ y i * 2 ^ j ≤ ⌈x i * 2 ^ j⌉}

/-- A union of faces of the grid of mesh `2⁻ʲ`. -/
def IsCubical (j : ℕ) (S : Set (Fin M → ℝ)) : Prop :=
  ∀ x ∈ S, star j x ⊆ S

/-- The number of directions in which the face of a point is extended. -/
def dim (k : Fin M → ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun i => (k i).1 ≠ (k i).2).card

/-- A point lies in its face. -/
theorem mem_star_self (x : Fin M → ℝ) : x ∈ star j x :=
  fun _ => ⟨Int.floor_le _, Int.le_ceil _⟩

/-- Points with the same neighbouring integers have the same face. -/
theorem star_congr {x y : Fin M → ℝ} (h : key j x = key j y) : star j x = star j y := by
  have h' : ∀ i, ⌊x i * 2 ^ j⌋ = ⌊y i * 2 ^ j⌋ ∧ ⌈x i * 2 ^ j⌉ = ⌈y i * 2 ^ j⌉ := fun i =>
    Prod.ext_iff.1 (congrFun h i)
  ext z
  exact forall_congr' fun i => by rw [(h' i).1, (h' i).2]

/-- The integers next to a point of a face lie between those of the face. -/
theorem le_key_of_mem_star {x y : Fin M → ℝ} (h : y ∈ star j x) (i : Fin M) :
    ⌊x i * 2 ^ j⌋ ≤ ⌊y i * 2 ^ j⌋ ∧ ⌈y i * 2 ^ j⌉ ≤ ⌈x i * 2 ^ j⌉ :=
  ⟨Int.le_floor.2 (h i).1, Int.ceil_le.2 (h i).2⟩

/-- The face of a point of a face lies in that face. -/
theorem star_subset_of_mem {x y : Fin M → ℝ} (h : y ∈ star j x) : star j y ⊆ star j x :=
  fun _ hz i => ⟨(Int.cast_le.2 (le_key_of_mem_star h i).1).trans (hz i).1,
    (hz i).2.trans (Int.cast_le.2 (le_key_of_mem_star h i).2)⟩

/-- Faces of a finer grid are smaller. -/
theorem star_succ_subset (x : Fin M → ℝ) : star (j + 1) x ⊆ star j x := by
  intro z hz i
  have e : ∀ t : ℝ, t * 2 ^ (j + 1) = 2 * (t * 2 ^ j) := fun t => by ring
  have h1 : (2 * ⌊x i * 2 ^ j⌋ : ℤ) ≤ ⌊x i * 2 ^ (j + 1)⌋ := by
    rw [Int.le_floor, e]
    push_cast
    linarith [Int.floor_le (x i * 2 ^ j)]
  have h2 : ⌈x i * 2 ^ (j + 1)⌉ ≤ (2 * ⌈x i * 2 ^ j⌉ : ℤ) := by
    rw [Int.ceil_le, e]
    push_cast
    linarith [Int.le_ceil (x i * 2 ^ j)]
  have h1' : (2 * ⌊x i * 2 ^ j⌋ : ℝ) ≤ ⌊x i * 2 ^ (j + 1)⌋ := by exact_mod_cast h1
  have h2' : (⌈x i * 2 ^ (j + 1)⌉ : ℝ) ≤ 2 * ⌈x i * 2 ^ j⌉ := by exact_mod_cast h2
  obtain ⟨hl, hr⟩ := hz i
  have := e (z i)
  constructor <;> linarith

/-- A face is closed. -/
theorem isClosed_star (x : Fin M → ℝ) : IsClosed (star j x) := by
  rw [star, Set.ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [Set.ofPred_and]
  exact (isClosed_le continuous_const ((continuous_apply i).mul continuous_const)).inter
    (isClosed_le ((continuous_apply i).mul continuous_const) continuous_const)

/-- Unions of cubical sets are cubical. -/
theorem IsCubical.union {S T : Set (Fin M → ℝ)} (hS : IsCubical j S) (hT : IsCubical j T) :
    IsCubical j (S ∪ T) := fun x hx => hx.elim (fun h => (hS x h).trans subset_union_left)
      fun h => (hT x h).trans subset_union_right

/-- Intersections of cubical sets are cubical. -/
theorem IsCubical.inter {S T : Set (Fin M → ℝ)} (hS : IsCubical j S) (hT : IsCubical j T) :
    IsCubical j (S ∩ T) := fun x hx => subset_inter (hS x hx.1) (hT x hx.2)

/-- Cubical sets stay so for finer grids. -/
theorem IsCubical.succ {S : Set (Fin M → ℝ)} (hS : IsCubical j S) : IsCubical (j + 1) S :=
  fun x hx => (star_succ_subset x).trans (hS x hx)

/-- A face is cubical. -/
theorem isCubical_star (x : Fin M → ℝ) : IsCubical j (star j x) :=
  fun _ hy => star_subset_of_mem hy

/-- Only finitely many faces meet a bounded set. -/
theorem finite_key_image {S : Set (Fin M → ℝ)} (hS : Bornology.IsBounded S) :
    (key j '' S).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  refine (Set.Finite.pi fun _ : Fin M => ((finite_Icc ⌊-R * 2 ^ j⌋ ⌈R * 2 ^ j⌉).prod
    (finite_Icc ⌊-R * 2 ^ j⌋ ⌈R * 2 ^ j⌉))).subset ?_
  rintro _ ⟨x, hx, rfl⟩ i -
  have hxi : |x i| ≤ R := (Real.norm_eq_abs (x i)) ▸
    (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 (hR hx))
  have hp : (0 : ℝ) ≤ 2 ^ j := by positivity
  have hlo : -R * 2 ^ j ≤ x i * 2 ^ j := mul_le_mul_of_nonneg_right (abs_le.1 hxi).1 hp
  have hhi : x i * 2 ^ j ≤ R * 2 ^ j := mul_le_mul_of_nonneg_right (abs_le.1 hxi).2 hp
  exact ⟨⟨Int.floor_mono hlo, (Int.floor_mono hhi).trans (Int.floor_le_ceil _)⟩,
    ⟨(Int.floor_mono hlo).trans (Int.floor_le_ceil _), Int.ceil_mono hhi⟩⟩

/-- The neighbouring integers of an inner coordinate differ by one. -/
theorem ceil_eq_floor_add_one {t : ℝ} (h : ⌊t⌋ ≠ ⌈t⌉) : ⌈t⌉ = ⌊t⌋ + 1 :=
  le_antisymm (Int.ceil_le_floor_add_one t)
    (Int.add_one_le_iff.2 (lt_of_le_of_ne (Int.floor_le_ceil t) h))

/-- A point of a face that has other neighbouring integers lies on an end of an extended
direction. -/
theorem exists_eq_of_key_ne {x y : Fin M → ℝ} (h : y ∈ star j x) (hne : key j y ≠ key j x) :
    ∃ i, ⌊x i * 2 ^ j⌋ ≠ ⌈x i * 2 ^ j⌉ ∧
      (y i * 2 ^ j = ⌊x i * 2 ^ j⌋ ∨ y i * 2 ^ j = ⌈x i * 2 ^ j⌉) := by
  by_contra hc
  push Not at hc
  refine hne (funext fun i => ?_)
  obtain ⟨hl, hr⟩ := h i
  by_cases he : ⌊x i * 2 ^ j⌋ = ⌈x i * 2 ^ j⌉
  · have hy : y i * 2 ^ j = ⌊x i * 2 ^ j⌋ := le_antisymm (he ▸ hr) hl
    simp only [key, hy, Int.floor_intCast, Int.ceil_intCast]
    exact Prod.ext rfl he
  · obtain ⟨h1, h2⟩ := hc i he
    have hl' := lt_of_le_of_ne hl (Ne.symm h1)
    have hr' := lt_of_le_of_ne hr h2
    have hce := ceil_eq_floor_add_one he
    have hce' : (⌈x i * 2 ^ j⌉ : ℝ) = ⌊x i * 2 ^ j⌋ + 1 := by exact_mod_cast hce
    simp only [key, Prod.mk.injEq, Int.floor_eq_iff, Int.ceil_eq_iff]
    exact ⟨⟨hl, by linarith⟩, by linarith, hr⟩

/-- A point of a face that has other neighbouring integers has a face of smaller dimension. -/
theorem dim_lt_of_key_ne {x y : Fin M → ℝ} (h : y ∈ star j x) (hne : key j y ≠ key j x) :
    dim (key j y) < dim (key j x) := by
  obtain ⟨i, hi, hyi⟩ := exists_eq_of_key_ne h hne
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i' hi' => ?_).2 ⟨i, ?_, ?_⟩)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun he => ?_⟩
    obtain ⟨h1, h2⟩ := le_key_of_mem_star h i'
    have he' : ⌈x i' * 2 ^ j⌉ = ⌊x i' * 2 ^ j⌋ := he.symm
    exact (Finset.mem_filter.1 hi').2
      (le_antisymm (Int.floor_le_ceil _) (h2.trans (he'.le.trans h1)))
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  · refine fun hm => (Finset.mem_filter.1 hm).2 ?_
    rcases hyi with e | e <;> simp [key, e]

variable {p : C(A, B)} {b : (Fin M → ℝ) → B}

/-- A lift over a set: continuous there and over the given map there. -/
def IsLift (p : C(A, B)) (b : (Fin M → ℝ) → B) (S : Set (Fin M → ℝ))
    (g : (Fin M → ℝ) → A) : Prop :=
  ContinuousOn g S ∧ EqOn (p ∘ g) b S

/-- A lift extends over one more face when the part of the face of smaller dimension is in its
domain already. -/
theorem HasCubeLifts.exists_lift_insert (hp : HasCubeLifts p) {S : Set (Fin M → ℝ)}
    {x : Fin M → ℝ} (hS : IsClosed S) (hcub : IsCubical j S) (hx : x ∉ S)
    (hbdry : ∀ y ∈ star j x, key j y ≠ key j x → y ∈ S) (hb : ContinuousOn b (star j x))
    {g : (Fin M → ℝ) → A} (hg : IsLift p b S g) :
    ∃ g', IsLift p b (S ∪ star j x) g' ∧ EqOn g' g S := by
  classical
  let J := Finset.univ.filter fun i => ⌊x i * 2 ^ j⌋ ≠ ⌈x i * 2 ^ j⌉
  let e : Fin J.card ≃ J := J.equivFin.symm
  let φ : (Fin J.card → I) → Fin M → ℝ := fun u i =>
    ((⌊x i * 2 ^ j⌋ : ℝ) + if h : i ∈ J then (u (e.symm ⟨i, h⟩) : ℝ) else 0) / 2 ^ j
  let ψ : (Fin M → ℝ) → Fin J.card → I := fun y t =>
    projIcc 0 1 zero_le_one (y (e t).1 * 2 ^ j - ⌊x (e t).1 * 2 ^ j⌋)
  have hφc : Continuous φ := continuous_pi fun i => by
    by_cases h : i ∈ J <;> simp only [φ, h, dite_true, dite_false] <;> fun_prop
  have hψc : Continuous ψ := continuous_pi fun t => continuous_projIcc.comp (by fun_prop)
  have hp2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hJ : ∀ i ∈ J, (⌈x i * 2 ^ j⌉ : ℝ) = ⌊x i * 2 ^ j⌋ + 1 := fun i hi => by
    exact_mod_cast ceil_eq_floor_add_one (Finset.mem_filter.1 hi).2
  have hnJ : ∀ i ∉ J, (⌈x i * 2 ^ j⌉ : ℝ) = ⌊x i * 2 ^ j⌋ := fun i hi => by
    have : ⌊x i * 2 ^ j⌋ = ⌈x i * 2 ^ j⌉ := by simpa [J] using hi
    rw [this]
  have hφ : ∀ u, φ u ∈ star j x := fun u i => by
    simp only [φ, div_mul_cancel₀ _ hp2]
    by_cases h : i ∈ J
    · rw [dif_pos h, hJ i h]
      exact ⟨le_add_of_nonneg_right (u _).2.1, add_le_add le_rfl (u _).2.2⟩
    · rw [dif_neg h, hnJ i h, add_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hφψ : ∀ y ∈ star j x, φ (ψ y) = y := fun y hy => funext fun i => by
    obtain ⟨hl, hr⟩ := hy i
    simp only [φ]
    rw [div_eq_iff hp2]
    by_cases h : i ∈ J
    · rw [dif_pos h]
      rw [hJ i h] at hr
      simp only [ψ, Equiv.apply_symm_apply]
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      ring
    · rw [dif_neg h, add_zero]
      rw [hnJ i h] at hr
      exact le_antisymm hl hr
  have hφb : ∀ u : Cube.boundary (Fin J.card), φ u ∈ S := fun ⟨u, t, ht⟩ => by
    refine hbdry _ (hφ u) fun hk => ?_
    have hi := (e t).2
    have hne : ⌊x (e t).1 * 2 ^ j⌋ ≠ ⌈x (e t).1 * 2 ^ j⌉ := (Finset.mem_filter.1 hi).2
    have hv : φ u (e t).1 * 2 ^ j = (⌊x (e t).1 * 2 ^ j⌋ : ℝ) + (u t : ℝ) := by
      simp [φ, div_mul_cancel₀ _ hp2, hi]
    obtain ⟨k, hk'⟩ : ∃ k : ℤ, φ u (e t).1 * 2 ^ j = k := by
      rcases ht with h0 | h1
      · exact ⟨⌊x (e t).1 * 2 ^ j⌋, by rw [hv, h0]; simp⟩
      · exact ⟨⌊x (e t).1 * 2 ^ j⌋ + 1, by rw [hv, h1]; simp⟩
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 (congrFun hk (e t).1)
    simp only [key, hk', Int.floor_intCast, Int.ceil_intCast] at hk1 hk2
    exact hne (hk1.symm.trans hk2)
  obtain ⟨c, hc, hcp⟩ := hp J.card ⟨fun u => b (φ u), hb.comp_continuous hφc hφ⟩
    ⟨fun u => g (φ u), hg.1.comp_continuous (hφc.comp continuous_subtype_val) hφb⟩
    fun u => hg.2 (hφb u)
  refine ⟨S.piecewise g (c ∘ ψ), ⟨?_, fun y hy => ?_⟩, fun y hy => S.piecewise_eq_of_mem _ _ hy⟩
  · have hagree : ∀ y ∈ star j x, y ∈ S → c (ψ y) = g y := fun y hy hyS => by
      have hne : key j y ≠ key j x := fun hk =>
        hx (hcub y hyS (star_congr hk ▸ mem_star_self x))
      obtain ⟨i, hi, hyi⟩ := exists_eq_of_key_ne hy hne
      have hiJ : i ∈ J := by simp [J, hi]
      have hmem : ψ y ∈ Cube.boundary (Fin J.card) := by
        refine ⟨e.symm ⟨i, hiJ⟩, ?_⟩
        simp only [ψ, Equiv.apply_symm_apply]
        rcases hyi with h | h
        · left
          rw [h, sub_self]
          exact projIcc_left zero_le_one
        · right
          rw [h, hJ i hiJ, add_sub_cancel_left]
          exact projIcc_right zero_le_one
      exact (hc ⟨_, hmem⟩).trans (congrArg g (hφψ y hy))
    have hon : ContinuousOn (c ∘ ψ) (star j x) := (c.continuous.comp hψc).continuousOn
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS (isClosed_star x)
    · exact hg.1.congr fun y hy => S.piecewise_eq_of_mem _ _ hy
    · refine hon.congr fun y hy => ?_
      by_cases hyS : y ∈ S
      · rw [S.piecewise_eq_of_mem _ _ hyS]
        exact (hagree y hy hyS).symm
      · rw [S.piecewise_eq_of_notMem _ _ hyS]
  · by_cases hyS : y ∈ S
    · rw [Function.comp_apply, S.piecewise_eq_of_mem _ _ hyS]
      exact hg.2 hyS
    · rw [Function.comp_apply, S.piecewise_eq_of_notMem _ _ hyS]
      exact (hcp _).trans (congrArg b (hφψ y (hy.resolve_left hyS)))

/-- A lift over a closed cubical part of a bounded cubical set extends over all of it. -/
theorem HasCubeLifts.exists_lift_bounded (hp : HasCubeLifts p) {S T : Set (Fin M → ℝ)}
    (hT : IsCubical j T) (hTb : Bornology.IsBounded T) (hS : IsClosed S) (hScub : IsCubical j S)
    (hST : S ⊆ T) (hb : ContinuousOn b T) {g : (Fin M → ℝ) → A} (hg : IsLift p b S g) :
    ∃ g', IsLift p b T g' ∧ EqOn g' g S := by
  classical
  suffices key' : ∀ (N : ℕ) (S : Set (Fin M → ℝ)), IsClosed S → IsCubical j S → S ⊆ T →
      ((finite_key_image (j := j) hTb).toFinset.filter
        fun k => ∃ y ∈ T, y ∉ S ∧ key j y = k).card ≤ N → ∀ g, IsLift p b S g →
      ∃ g', IsLift p b T g' ∧ EqOn g' g S from key' _ S hS hScub hST le_rfl g hg
  intro N
  induction N with
  | zero =>
    intro S _ _ hST hcard g hg
    have hTS : T ⊆ S := fun y hy => by
      by_contra hyS
      exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hcard))
        (key j y) (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨y, hy, rfl⟩, y,
          hy, hyS, rfl⟩)
    exact ⟨g, subset_antisymm hST hTS ▸ hg, eqOn_refl _ _⟩
  | succ N ih =>
    intro S hS hScub hST hcard g hg
    set R := (finite_key_image (j := j) hTb).toFinset.filter
      fun k => ∃ y ∈ T, y ∉ S ∧ key j y = k with hR
    rcases R.eq_empty_or_nonempty with h0 | hne
    · exact ih S hS hScub hST (by rw [← hR, h0]; simp) g hg
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image R dim hne
    obtain ⟨x, hxT, hxS, rfl⟩ := (Finset.mem_filter.1 hk).2
    obtain ⟨g₁, hg₁, hg₁eq⟩ := hp.exists_lift_insert hS hScub hxS (fun y hy hne' => by
      by_contra hyS
      exact absurd (hmin _ (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨y, hT x hxT hy, rfl⟩, y, hT x hxT hy, hyS, rfl⟩)) (dim_lt_of_key_ne hy hne').not_ge)
      (hb.mono (hT x hxT)) hg
    obtain ⟨g₂, hg₂, hg₂eq⟩ := ih (S ∪ star j x) (hS.union (isClosed_star x))
      (hScub.union (isCubical_star x)) (union_subset hST (hT x hxT))
      (by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hcard)
        refine (Finset.ssubset_iff_of_subset fun k hk' => ?_).2 ⟨key j x, hk, fun hk' => ?_⟩
        · obtain ⟨h1, y, hy, hyn, hyk⟩ := Finset.mem_filter.1 hk'
          exact Finset.mem_filter.2 ⟨h1, y, hy, fun h => hyn (Or.inl h), hyk⟩
        · obtain ⟨-, y, -, hyn, hyk⟩ := Finset.mem_filter.1 hk'
          exact hyn (Or.inr (star_congr hyk ▸ mem_star_self y)))
      g₁ hg₁
    exact ⟨g₂, hg₂, fun y hy => (hg₂eq (Or.inl hy)).trans (hg₁eq hy)⟩

/-- The exhausting cubical compact subsets of the trace of an open set. -/
def exhaust (Q O : Set (Fin M → ℝ)) (j : ℕ) : Set (Fin M → ℝ) :=
  {x | x ∈ Q ∧ star j x ⊆ O ∩ closedBall 0 j}

section Exhaust

variable {Q O : Set (Fin M → ℝ)}

/-- The exhausting sets lie in the open set and in the closed set. -/
theorem exhaust_subset : exhaust Q O j ⊆ Q ∩ O :=
  fun x hx => ⟨hx.1, (hx.2 (mem_star_self x)).1⟩

/-- The exhausting sets are cubical. -/
theorem isCubical_exhaust (hQ : IsCubical j Q) : IsCubical j (exhaust Q O j) :=
  fun x hx _ hy => ⟨hQ x hx.1 hy, (star_subset_of_mem hy).trans hx.2⟩

/-- The exhausting sets are bounded. -/
theorem isBounded_exhaust : Bornology.IsBounded (exhaust Q O j) :=
  isBounded_closedBall.subset fun x hx => (hx.2 (mem_star_self x)).2

/-- A bounded cubical part of a closed cubical set is closed. -/
theorem IsCubical.isClosed {S : Set (Fin M → ℝ)} (hS : IsCubical j S)
    (hb : Bornology.IsBounded S) : IsClosed S := by
  have hsel : ∀ k ∈ key j '' S, ∃ x ∈ S, key j x = k := fun k hk => hk
  choose x hx hxk using hsel
  have e : S = ⋃ k : key j '' S, star j (x k.1 k.2) := by
    refine Subset.antisymm (fun y hy => mem_iUnion.2 ⟨⟨key j y, y, hy, rfl⟩, ?_⟩)
      (iUnion_subset fun k => hS _ (hx k.1 k.2))
    rw [star_congr (hxk (key j y) ⟨y, hy, rfl⟩)]
    exact mem_star_self y
  have := (finite_key_image (j := j) hb).to_subtype
  exact e ▸ isClosed_iUnion_of_finite fun k => isClosed_star _

/-- The exhausting sets increase. -/
theorem exhaust_succ_subset : exhaust Q O j ⊆ exhaust Q O (j + 1) := fun x hx =>
  ⟨hx.1, (star_succ_subset x).trans (hx.2.trans
    (inter_subset_inter_right _ (closedBall_subset_closedBall (by simp))))⟩

/-- Near every point of the trace some exhausting set is everything. -/
theorem exists_exhaust_eventually (hO : IsOpen O) {x : Fin M → ℝ} (hx : x ∈ O) :
    ∃ j, ∀ᶠ y in 𝓝 x, y ∈ Q → y ∈ exhaust Q O j := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖x‖ + ε)
  let N := max N₁ N₂
  refine ⟨N, Metric.eventually_nhds_iff.2 ⟨ε / 2, half_pos hε, fun y hy hyQ => ⟨hyQ, ?_⟩⟩⟩
  intro z hz
  have hpow : (1 / 2 : ℝ) ^ N < ε / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N₁ N₂)) hN₁
  have hzy : dist z y ≤ (1 / 2 : ℝ) ^ N := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have hpos : (0 : ℝ) < 2 ^ N := by positivity
    obtain ⟨hl, hr⟩ := hz i
    have hw : (⌈y i * 2 ^ N⌉ : ℝ) ≤ ⌊y i * 2 ^ N⌋ + 1 := by
      exact_mod_cast Int.ceil_le_floor_add_one _
    have habs : |z i * 2 ^ N - y i * 2 ^ N| ≤ 1 := abs_le.2
      ⟨by linarith [Int.floor_le (y i * 2 ^ N), Int.le_ceil (y i * 2 ^ N)],
        by linarith [Int.floor_le (y i * 2 ^ N), Int.le_ceil (y i * 2 ^ N)]⟩
    rw [← sub_mul, abs_mul, abs_of_pos hpos] at habs
    rw [Real.dist_eq, div_pow, one_pow, le_div_iff₀ hpos]
    exact habs
  have hzx : dist z x < ε := (dist_triangle z y x).trans_lt (by linarith)
  refine ⟨hball hzx, mem_closedBall_zero_iff.2 ?_⟩
  calc ‖z‖ ≤ ‖x‖ + dist z x := by
        rw [dist_eq_norm]
        exact (norm_le_norm_add_norm_sub' z x)
    _ ≤ N₂ := le_trans (by linarith) hN₂
    _ ≤ N := by exact_mod_cast le_max_right N₁ N₂

end Exhaust

/-- **Lifts over open sets.** A map with cube lifts lifts a map of the trace of an open set on a
closed set cubical for all grids, extending a lift over a closed part cubical for all grids. -/
theorem HasCubeLifts.exists_lift_inter (hp : HasCubeLifts p) {Q A₀ O : Set (Fin M → ℝ)}
    (hQ : ∀ j, IsCubical j Q) (hA₀ : ∀ j, IsCubical j A₀)
    (hAQ : A₀ ⊆ Q) (hO : IsOpen O) (hb : ContinuousOn b (Q ∩ O)) {g₀ : (Fin M → ℝ) → A}
    (hg₀ : IsLift p b (A₀ ∩ O) g₀) :
    ∃ g, IsLift p b (Q ∩ O) g ∧ EqOn g g₀ (A₀ ∩ O) := by
  classical
  let K : ℕ → Set (Fin M → ℝ) := exhaust Q O
  have hKA : ∀ j, K j ∩ A₀ ⊆ A₀ ∩ O := fun j y hy => ⟨hy.2, (exhaust_subset hy.1).2⟩
  have hnext : ∀ j g, IsLift p b (K j) g ∧ EqOn g g₀ (K j ∩ A₀) →
      ∃ g', (IsLift p b (K (j + 1)) g' ∧ EqOn g' g₀ (K (j + 1) ∩ A₀)) ∧ EqOn g' g (K j) := by
    rintro j g ⟨hg, hgA⟩
    set T := K (j + 1) ∩ A₀
    have hSc : IsCubical j (K j) := isCubical_exhaust (hQ j)
    have hTc : IsCubical (j + 1) T := (isCubical_exhaust (hQ _)).inter (hA₀ _)
    have hScl : IsClosed (K j) := hSc.isClosed isBounded_exhaust
    have hTcl : IsClosed T := hTc.isClosed (isBounded_exhaust.subset inter_subset_left)
    have hpw : IsLift p b (K j ∪ T) ((K j).piecewise g g₀) := by
      refine ⟨ContinuousOn.union_of_isClosed
        (hg.1.congr fun y hy => (K j).piecewise_eq_of_mem _ _ hy)
        ((hg₀.1.mono (hKA _)).congr fun y hy => ?_) hScl hTcl, fun y hy => ?_⟩
      · by_cases h : y ∈ K j
        · rw [(K j).piecewise_eq_of_mem _ _ h]
          exact hgA ⟨h, hy.2⟩
        · rw [(K j).piecewise_eq_of_notMem _ _ h]
      · by_cases h : y ∈ K j
        · rw [Function.comp_apply, (K j).piecewise_eq_of_mem _ _ h]
          exact hg.2 h
        · rw [Function.comp_apply, (K j).piecewise_eq_of_notMem _ _ h]
          exact hg₀.2 (hKA _ (hy.resolve_left h))
    obtain ⟨g', hg', heq⟩ := hp.exists_lift_bounded (T := K (j + 1)) (isCubical_exhaust (hQ _))
      isBounded_exhaust (hScl.union hTcl) (hSc.succ.union hTc)
      (union_subset exhaust_succ_subset inter_subset_left) (hb.mono exhaust_subset) hpw
    refine ⟨g', ⟨hg', fun y hy => ?_⟩, fun y hy =>
      (heq (Or.inl hy)).trans ((K j).piecewise_eq_of_mem _ _ hy)⟩
    rw [heq (Or.inr hy)]
    by_cases h : y ∈ K j
    · rw [(K j).piecewise_eq_of_mem _ _ h]
      exact hgA ⟨h, hy.2⟩
    · rw [(K j).piecewise_eq_of_notMem _ _ h]
  obtain ⟨g₁, hg₁, hg₁A⟩ := hp.exists_lift_bounded (T := K 0) (isCubical_exhaust (hQ 0))
    isBounded_exhaust (((isCubical_exhaust (hQ 0)).inter (hA₀ 0)).isClosed
      (isBounded_exhaust.subset inter_subset_left)) ((isCubical_exhaust (hQ 0)).inter (hA₀ 0))
    inter_subset_left (hb.mono exhaust_subset) ⟨hg₀.1.mono (hKA 0), hg₀.2.mono (hKA 0)⟩
  choose F hF hFeq using hnext
  let seq : ∀ j, {g // IsLift p b (K j) g ∧ EqOn g g₀ (K j ∩ A₀)} := fun j =>
    Nat.rec ⟨g₁, hg₁, hg₁A⟩ (fun j g => ⟨F j g.1 g.2, hF j g.1 g.2⟩) j
  have hmono : ∀ {i j}, i ≤ j → K i ⊆ K j ∧ EqOn (seq j).1 (seq i).1 (K i) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨subset_rfl, eqOn_refl _ _⟩
    | step _ ih =>
      exact ⟨ih.1.trans exhaust_succ_subset,
        fun y hy => (hFeq _ _ (seq _).2 (ih.1 hy)).trans (ih.2 hy)⟩
  have hcov : ∀ x ∈ Q ∩ O, ∃ j, x ∈ K j := fun x hx =>
    (exists_exhaust_eventually (Q := Q) hO hx.2).imp fun j h => h.self_of_nhds hx.1
  let g : (Fin M → ℝ) → A := fun x => if h : ∃ j, x ∈ K j then (seq (Nat.find h)).1 x else g₁ x
  have hg : ∀ {x j}, x ∈ K j → g x = (seq j).1 x := by
    intro x j hx
    have h : ∃ j, x ∈ K j := ⟨j, hx⟩
    simp only [g, dif_pos h]
    exact ((hmono (Nat.find_min' h hx)).2 (Nat.find_spec h)).symm
  refine ⟨g, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := exists_exhaust_eventually (Q := Q) hO hx.2
    have hev : ∀ᶠ y in 𝓝[Q ∩ O] x, y ∈ K j := by
      filter_upwards [hj.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h h' using
        h h'.1
    refine ((((seq j).2.1.1 x (hj.self_of_nhds hx.1)).mono_of_mem_nhdsWithin
        hev)).congr_of_eventuallyEq
      (hev.mono fun y hy => hg hy) (hg (hj.self_of_nhds hx.1))
  · obtain ⟨j, hj⟩ := hcov x hx
    rw [Function.comp_apply, hg hj]
    exact (seq j).2.1.2 hj
  · obtain ⟨j, hj⟩ := hcov x ⟨hAQ hx.1, hx.2⟩
    rw [hg hj]
    exact (seq j).2.2 ⟨hj, hx.1⟩

end CobordismProgram.BaseChange
