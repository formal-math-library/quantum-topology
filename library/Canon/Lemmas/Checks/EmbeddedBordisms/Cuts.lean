/-
The conditions under which an embedded bordism may be cut.
-/
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Cutting embedded bordisms

An element of the level `k` of the space of bordisms of Calaque and Scheimbauer is a manifold `N` in
`ℝ^r × ℝ^d` with intervals in the `d` box directions.  Over the intervals of the direction `i` the
projection of `N` to *all* box coordinates from `i` on is submersive, condition (3) of Definitions
5.1 and 6.1.  Lurie's conditions (3̃) and (4̃) of Definition 6.6 are weaker.

## Main definitions

* `Checks.EmbeddedBordisms.boxProj r d S`: the projection `p_S` to the box coordinates in `S`.
* `Checks.EmbeddedBordisms.IsWeaklyCut n I N`: the conditions (3̃) and (4̃), for intervals.

## Main results

* `Checks.EmbeddedBordisms.isWeaklyCut`: Lemma 6.7, condition (3) implies (3̃) and (4̃).
* `Checks.EmbeddedBordisms.exists_isWeaklyCut`: as in Example 6.8, the converse fails.
-/

open HigherBord
open scoped ContDiff

namespace Checks.EmbeddedBordisms

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The projection `p_S` of `ℝ^r × ℝ^d` to the box coordinates in `S`. -/
def boxProj (r d : ℕ) (S : Set (Fin d)) : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (LinearMap.pi fun m : S => LinearMap.proj (m : Fin d)) ∘ₗ
    LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)

/-- The number `t` lies in one of the intervals of the direction `i`. -/
def MemInterval (I : ∀ i : Fin d, IntSimplex (k i) 0) (i : Fin d) (t : ℝ) : Prop :=
  ∃ j, (I i).a j (ExtSimplex.vertex 0) ≤ t ∧ t ≤ (I i).b j (ExtSimplex.vertex 0)

/-- The conditions (3̃) and (4̃) on a manifold `N` with intervals `I`: `p_S` is submersive at the
points that lie over intervals in all directions of `S`, and over an interval of the direction `i`
the projection to the later directions is submersive. -/
def IsWeaklyCut (n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) 0)
    (N : Set ((Fin r → ℝ) × (Fin d → ℝ))) : Prop :=
  (∀ S, ∀ y ∈ N, (∀ i ∈ S, MemInterval I i (y.2 i)) →
    IsSubmersiveOnAt n N (boxProj r d S) ⊤ y) ∧
  ∀ i, ∀ y ∈ N, MemInterval I i (y.2 i) →
    IsSubmersiveOnAt n N (boxProj r d (Set.Ioi i)) ⊤ y

/-- Over an interval of the direction `i` the projection to any set of directions from `i` on is
submersive. -/
theorem isSubmersiveOnAt_boxProj (σ : PBordSimplex r n d k 0) {i : Fin d} {S : Set (Fin d)}
    (hS : S ⊆ Set.Ici i) {y : (Fin r → ℝ) × (Fin d → ℝ)}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M) (h : MemInterval σ.I i (y.2 i)) :
    IsSubmersiveOnAt n {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} (boxProj r d S) ⊤ y := by
  obtain ⟨j, h1, h2⟩ := h
  refine (σ.isSubmersiveOnAt_base i j y hy h1 h2).mono
    (LinearMap.funLeft ℝ ℝ fun m : S => (⟨m, hS m.2⟩ : {m : Fin d // i ≤ m}))
    (fun w _ => ?_) fun _ _ => trivial
  obtain ⟨v, hv⟩ := LinearMap.funLeft_surjective_of_injective ℝ ℝ
    (fun m : S => (⟨m, hS m.2⟩ : {m : Fin d // i ≤ m}))
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) w
  exact ⟨v, trivial, hv⟩

/-- **Lemma 6.7**: bordisms satisfy the conditions (3̃) and (4̃). -/
theorem isWeaklyCut (σ : PBordSimplex r n d k 0) :
    IsWeaklyCut n σ.I {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} := by
  refine ⟨fun S y hy h => ?_, fun i y hy h =>
    isSubmersiveOnAt_boxProj σ Set.Ioi_subset_Ici_self hy h⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨c, F, hc, hF⟩ := σ.isSubmanifold_base y hy
    exact ⟨hy, c, F, hc, hF, fun _ _ => trivial, fun w _ => ⟨0, map_zero _, Subsingleton.elim _ _⟩⟩
  · obtain ⟨i, hi, hmin⟩ := S.toFinite.exists_minimalFor id S hS
    exact isSubmersiveOnAt_boxProj σ
      (fun m hm => (le_total i m).elim id fun hmi => hmin hm hmi) hy (h i hi)

/-- The surface `v ^ 2 + (t₁ - t₀) ^ 2 = 1 / 4` over the strip `0 < t₀ < 1 / 8`, a tube around the
diagonal of the box. -/
def tube : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  {y | y.1 0 ^ 2 + (y.2 1 - y.2 0) ^ 2 = 1 / 4 ∧ 0 < y.2 0 ∧ y.2 0 < 1 / 8}

/-- The equation of the tube. -/
noncomputable def tubeEquation (y : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 1 → ℝ :=
  fun _ => y.1 0 ^ 2 + (y.2 1 - y.2 0) ^ 2 - 1 / 4

/-- The equation of the tube is smooth. -/
theorem contDiff_tubeEquation : ContDiff ℝ ∞ tubeEquation :=
  contDiff_pi.2 fun _ => by unfold tubeEquation; fun_prop

/-- The derivative of the equation of the tube. -/
theorem fderiv_tubeEquation (y e : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ tubeEquation y e =
      fun _ => 2 * y.1 0 * e.1 0 + 2 * (y.2 1 - y.2 0) * (e.2 1 - e.2 0) := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_tubeEquation.differentiable (by simp) y) fun _ => ?_
  have h (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h1 := (((h (y.1 0) (e.1 0)).pow 2).add
    (((h (y.2 1) (e.2 1)).sub (h (y.2 0) (e.2 0))).pow 2)).sub_const (1 / 4)
  simpa [tubeEquation] using h1

/-- The tube is cut out by its equation near each of its points. -/
theorem isLocalEquation_tube {y : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hy : y ∈ tube) :
    IsLocalEquation tube y tubeEquation := by
  refine ⟨contDiff_tubeEquation,
    fun w => ⟨(fun _ => 2 * y.1 0 * w 0, ![0, 2 * (y.2 1 - y.2 0) * w 0]), ?_⟩,
    (fun z => z.2 0) ⁻¹' Set.Ioo 0 (1 / 8), ?_, hy.2, ?_⟩
  · rw [fderiv_tubeEquation]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination 4 * w 0 * hy.1
  · exact isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_snd)
  · ext z
    simp [tube, tubeEquation, funext_iff, sub_eq_zero]

/-- The projection of the tube to each single box direction is submersive. -/
theorem isSubmersiveOnAt_tube {S : Set (Fin 2)} (hS : S.Subsingleton)
    {y : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hy : y ∈ tube) :
    IsSubmersiveOnAt 2 tube (boxProj 1 2 S) ⊤ y := by
  refine ⟨hy, 1, tubeEquation, by simp, isLocalEquation_tube hy, fun _ _ => trivial, fun w _ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ m : S, w m = c := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨0, fun m => m.2.elim⟩
    · exact ⟨w ⟨i, hi⟩, fun m => congrArg w (Subtype.ext (hS m.2 hi))⟩
  refine ⟨(0, fun _ => c), ?_, funext fun m => (hc m).symm⟩
  rw [fderiv_tubeEquation]
  funext _
  simp

/-- The intervals `[0, 1 / 8]` in the first direction, taken twice, and `[-1, -3 / 4] ≤ [3 / 4, 1]`,
on both sides of the tube, in the second. -/
noncomputable def tubeIntervals : Fin 2 → IntSimplex 1 0 :=
  ![IntSimplex.constPair 0 0 (1 / 8) 0 (1 / 8) (by norm_num) (by norm_num) le_rfl le_rfl,
    IntSimplex.constPair 0 (-1) (-3 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]

/-- The tube lies between the intervals of the second direction. -/
theorem lt_of_mem_tube {y : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hy : y ∈ tube) :
    -3 / 4 < y.2 1 ∧ y.2 1 < 3 / 4 := by
  obtain ⟨h, h0, h1⟩ := hy
  constructor <;> nlinarith [sq_nonneg (y.1 0)]

/-- No interval of the second direction contains a value of the tube. -/
theorem not_memInterval_of_mem_tube {y : (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hy : y ∈ tube) :
    ¬ MemInterval tubeIntervals 1 (y.2 1) := by
  rintro ⟨j, h1, h2⟩
  have := lt_of_mem_tube hy
  fin_cases j
  · exact absurd h2 (not_le.2 this.1)
  · exact absurd h1 (not_le.2 this.2)

/-- The tube satisfies the conditions (3̃) and (4̃) for its intervals. -/
theorem isWeaklyCut_tube : IsWeaklyCut 2 tubeIntervals tube := by
  refine ⟨fun S y hy h => isSubmersiveOnAt_tube ?_ hy, fun i y hy _ =>
    isSubmersiveOnAt_tube ?_ hy⟩
  · have hS (i) (hi : i ∈ S) : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd (h 1 hi) (not_memInterval_of_mem_tube hy)
    exact fun i hi j hj => (hS i hi).trans (hS j hj).symm
  · exact fun a ha b hb => by
      have ha : i < a := ha
      have hb : i < b := hb
      omega

/-- The tube fails condition (3): at a fold over an interval of the direction `i = 0` the projection
to the directions from `i` on is not submersive. The condition (4̃) leaves out the direction `i`
itself, as in the source; with it, the tube would fail (4̃). -/
theorem exists_not_isSubmersiveOnAt_tube :
    ∃ i, ∃ y ∈ tube, MemInterval tubeIntervals i (y.2 i) ∧
      ¬ IsSubmersiveOnAt 2 tube (boxProj 1 2 (Set.Ici i)) ⊤ y := by
  have hy : (0, ![1 / 16, 9 / 16]) ∈ tube := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  refine ⟨0, _, hy, ⟨0, by norm_num [tubeIntervals, IntSimplex.constPair],
    by norm_num [tubeIntervals, IntSimplex.constPair]⟩, ?_⟩
  rintro ⟨-, c, F, -, hF, -, hT⟩
  obtain ⟨e, he, hpe⟩ := hT (fun m => ((m : Fin 2) : ℕ)) trivial
  have h0 : e.2 0 = 0 := (congrFun hpe ⟨0, Set.mem_Ici.2 le_rfl⟩).trans Nat.cast_zero
  have h1 : e.2 1 = 1 := (congrFun hpe ⟨1, Fin.zero_le 1⟩).trans Nat.cast_one
  have he' : fderiv ℝ tubeEquation (0, ![1 / 16, 9 / 16]) e = 0 := by
    have : e ∈ LinearMap.ker (fderiv ℝ F (0, ![1 / 16, 9 / 16]) : _ →ₗ[ℝ] Fin c → ℝ) := by
      simpa using he
    rw [hF.ker_fderiv_eq (isLocalEquation_tube hy) hy] at this
    simpa using this
  rw [fderiv_tubeEquation] at he'
  have := congrFun he' 0
  norm_num [h0, h1] at this

/-- As in **Example 6.8** of the source, the conditions (3̃) and (4̃) do not imply (3): the tube
with its intervals has all other properties of a bordism, and is none. -/
theorem exists_isWeaklyCut (B : Set (Fin 2 → ℝ))
    (hB : B = Set.univ.pi fun i => Set.Ioo ((tubeIntervals i).a 0 (ExtSimplex.vertex 0))
      ((tubeIntervals i).b (Fin.last 1) (ExtSimplex.vertex 0))) :
    tube ⊆ Set.univ ×ˢ B ∧ Bornology.IsBounded (Prod.fst '' tube) ∧
      closure tube ∩ Set.univ ×ˢ B ⊆ tube ∧ IsSubmanifold 2 tube ∧
      IsWeaklyCut 2 tubeIntervals tube ∧
      ¬ ∃ σ : PBordSimplex 1 2 2 (fun _ => 1) 0,
        σ.I = tubeIntervals ∧ σ.M = {x | (x.1, x.2.1) ∈ tube} := by
  have hmem (t : Fin 2 → ℝ) : t ∈ B ↔ (0 < t 0 ∧ t 0 < 1 / 8) ∧ -1 < t 1 ∧ t 1 < 1 := by
    rw [hB, Set.mem_univ_pi, Fin.forall_fin_two]
    rfl
  refine ⟨fun y hy => ⟨trivial, (hmem _).2 ⟨hy.2, ?_⟩⟩, ?_, ?_,
    fun y hy => ⟨1, tubeEquation, by simp, isLocalEquation_tube hy⟩, isWeaklyCut_tube, ?_⟩
  · have := lt_of_mem_tube hy
    constructor <;> linarith
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
    rintro _ ⟨y, ⟨h, -⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (y.2 1 - y.2 0)]
  · rintro y ⟨hy, -, hyB⟩
    have hcl : IsClosed {y : (Fin 1 → ℝ) × (Fin 2 → ℝ) |
        y.1 0 ^ 2 + (y.2 1 - y.2 0) ^ 2 = 1 / 4} := isClosed_eq (by fun_prop) (by fun_prop)
    exact ⟨closure_minimal (fun z hz => hz.1) hcl hy, ((hmem _).1 hyB).1⟩
  · rintro ⟨σ, hI, hM⟩
    have hN : {y : (Fin 1 → ℝ) × (Fin 2 → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} = tube := by
      rw [hM]
      rfl
    obtain ⟨i, y, hy, hi, hnot⟩ := exists_not_isSubmersiveOnAt_tube
    exact hnot (hN ▸ isSubmersiveOnAt_boxProj σ subset_rfl (hN.ge hy) (hI ▸ hi))

end Checks.EmbeddedBordisms
