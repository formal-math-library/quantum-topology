import Canon.Bridge.Proofs.HigherBord.Smoothing.FamilyEquation
import Canon.CobordismLow.Structured.Proofs.Continuous.ClassesLift
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.FamilyImage

/-!
# Round discs from vectors, tilts and frames

Continuous orthonormal pairs in `ℝ^N` and tilts of length at most one move a disc over an
extended simplex.  When the projections to the planes and the vectors of the tilts in them are
smooth the discs form a smooth tuple, as they are cut out by smooth equations, and continuous
frames along the parameters make it a tuple of round discs with these data.

## Main definitions

* `CobordismProgram.Oriented.extendPair`: a pair in `ℝ^N` in `ℝ^∞`.
* `CobordismProgram.Oriented.discFamily`: the moving disc, as a tuple of families.

## Main results

* `CobordismProgram.Oriented.exists_disc`
-/

open CategoryTheory Simplicial Opposite Set Filter Bundle Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

variable {l N : ℕ} {k : Fin 2 → ℕ}

/-- A pair in `ℝ^N` as one in `ℝ^∞`. -/
def extendPair (u : Fin 2 → Fin N → ℝ) : StableTuple 2 := fun j ↦ extendZero N (u j)

/-- A pair in `ℝ^N` is orthonormal for the sums over its coordinates. -/
def IsPair (u : Fin 2 → Fin N → ℝ) : Prop :=
  ∀ i j, ∑ r, u i r * u j r = if i = j then 1 else 0

/-- A pair orthonormal in `ℝ^N` is orthonormal in `ℝ^∞`. -/
theorem IsPair.isOrthonormalPair {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) :
    IsOrthonormalPair (extendPair u) := by
  refine ⟨N, fun i r hr ↦ dif_neg (not_lt.2 hr), fun i j ↦ ?_⟩
  rw [Finset.sum_range, ← hu i j]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [extendPair, extendZero]

/-- Restricting a stable tuple to the first coordinates. -/
theorem exists_truncation (u : C(ExtSimplex l, StableTuple 2))
    (hu : ∀ s j r, N ≤ r → u s j r = 0) :
    ∃ W : C(ExtSimplex l, Fin 2 → Fin N → ℝ), ∀ s, extendPair (W s) = u s := by
  refine ⟨⟨fun s j r ↦ u s j r, by fun_prop⟩, fun s ↦ funext fun j ↦ funext fun r ↦ ?_⟩
  by_cases hr : r < N
  · simp [extendPair, extendZero, hr]
  · simp [extendPair, extendZero, hr, hu s j r (not_lt.1 hr)]

/-- A pair orthonormal in `ℝ^∞` is orthonormal in enough coordinates. -/
theorem _root_.CobordismProgram.IsOrthonormalPair.isPair {W : Fin 2 → Fin N → ℝ}
    (h : IsOrthonormalPair (extendPair W)) : IsPair W := fun i j ↦ by
  obtain ⟨K, hK, hdot⟩ := h
  have hz : ∀ i r, min K N ≤ r → extendPair W i r = 0 := fun i r hr ↦ by
    rcases min_le_iff.1 hr with h' | h'
    · exact hK i r h'
    · exact dif_neg (not_lt.2 h')
  have hsum : ∀ n, min K N ≤ n →
      ∑ r ∈ Finset.range n, extendPair W i r * extendPair W j r =
        ∑ r ∈ Finset.range (min K N), extendPair W i r * extendPair W j r := fun n hn ↦
    (Finset.sum_subset (Finset.range_subset_range.2 hn) fun r _ hr' ↦ by
      rw [hz i r (not_lt.1 fun h' ↦ hr' (Finset.mem_range.2 h')), zero_mul]).symm
  rw [← hdot i j, hsum K (min_le_left _ _), ← hsum N (min_le_right _ _), Finset.sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [extendPair, extendZero]

/-- The point of a tilted disc in `ℝ^N` under `w`. -/
def discParam (u : Fin 2 → Fin N → ℝ) (c w : Fin 2 → ℝ) : (Fin N → ℝ) × (Fin 2 → ℝ) :=
  (w 0 • u 0 + w 1 • u 1, ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)])

/-- The point of the disc in `ℝ^∞`. -/
theorem inclLinear_discParam (u : Fin 2 → Fin N → ℝ) (c w : Fin 2 → ℝ) :
    inclLinear 2 N (discParam u c w) = discPoint (extendPair u) c w := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  by_cases hr : r < N <;> simp [inclLinear, discParam, discPoint, extendPair, extendZero, hr]

/-- The derivative of a disc at `w`. -/
def discDeriv (u : Fin 2 → Fin N → ℝ) (c w : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (a 0 • u 0 + a 1 • u 1,
        ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))])
      map_add' := fun a b ↦ Prod.ext (by simp [add_smul]; abel) (funext (Fin.forall_fin_two.2
        ⟨by simp; ring, by simp; ring⟩))
      map_smul' := fun t a ↦ Prod.ext (by simp [smul_smul, smul_add]) (funext (Fin.forall_fin_two.2
        ⟨by simp; ring, by simp; ring⟩)) }

/-- The value of the derivative. -/
theorem discDeriv_apply (u : Fin 2 → Fin N → ℝ) (c w a : Fin 2 → ℝ) :
    discDeriv u c w a = (a 0 • u 0 + a 1 • u 1,
      ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))]) :=
  rfl

/-- The derivative of a disc is injective for an orthonormal pair. -/
theorem injective_discDeriv {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) (c w : Fin 2 → ℝ) :
    Function.Injective (discDeriv u c w) := fun a b h ↦ funext fun i ↦ by
  have h1 := congrArg (fun e : (Fin N → ℝ) × (Fin 2 → ℝ) ↦ ∑ r, e.1 r * u i r) h
  simp only [discDeriv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, show ∀ i j, ∑ r, u i r * u j r = _ from hu] at h1
  fin_cases i <;> simpa using h1

/-- The disc has that derivative. -/
theorem hasFDerivAt_discParam (u : Fin 2 → Fin N → ℝ) (c w : Fin 2 → ℝ) :
    HasFDerivAt (discParam u c) (discDeriv u c w) w := by
  let P : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hp : ∀ i, HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i) (P i) w := fun i ↦ (P i).hasFDerivAt
  refine (((hp 0).smul_const (u 0)).add ((hp 1).smul_const (u 1))).prodMk
    (f₂' := ContinuousLinearMap.pi ![c 0 • P 0 + c 1 • P 1,
      -((2 * w 0) • P 0 + (2 * w 1) • P 1)]) (hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    |>.congr_fderiv (ContinuousLinearMap.ext fun a ↦ ?_)
  · simpa using ((hp 0).const_mul (c 0)).fun_add ((hp 1).const_mul (c 1))
  · simpa using (((hp 0).pow 2).fun_add ((hp 1).pow 2)).fun_neg
  · rw [discDeriv_apply]
    refine Prod.ext (by simp [P]) (funext (Fin.forall_fin_two.2 ⟨by simp [P], ?_⟩))
    simp [P]
    ring

/-- The coordinate vectors are the images of the standard ones. -/
theorem inclLinear_discDeriv (u : Fin 2 → Fin N → ℝ) (c w a : Fin 2 → ℝ) :
    inclLinear 2 N (discDeriv u c w a) = ∑ j, a j • discFrame (extendPair u) c w j := by
  rw [sum_smul_discFrame, discDeriv_apply]
  refine Prod.ext (funext fun r ↦ ?_) rfl
  by_cases hr : r < N <;> simp [inclLinear, extendPair, extendZero, hr]

variable (k) in
/-- The intervals `[-4, -2] ≤ [2, 4]` over an extended simplex. -/
def discIntervals (l : ℕ) : ∀ i, IntSimplex (k i) l := fun _ ↦
  { a := fun j _ ↦ if (j : ℕ) = 0 then -4 else 2
    b := fun j _ ↦ if (j : ℕ) = 0 then -2 else 4
    smooth_a := fun _ ↦ ⟨fun _ ↦ _, contDiff_const, fun _ ↦ rfl⟩
    smooth_b := fun _ ↦ ⟨fun _ ↦ _, contDiff_const, fun _ ↦ rfl⟩
    lt := fun j _ ↦ by split_ifs <;> norm_num
    a_mono := fun i j hij _ ↦ by
      have : (i : ℕ) ≤ (j : ℕ) := hij
      split_ifs <;> first | omega | norm_num
    b_mono := fun i j hij _ ↦ by
      have : (i : ℕ) ≤ (j : ℕ) := hij
      split_ifs <;> first | omega | norm_num }

variable (V : C(ExtSimplex l, Fin 2 → Fin N → ℝ)) (C : C(ExtSimplex l, Fin 2 → ℝ))

/-- The points of the moving disc. -/
def discSet : Set (Bordism.Ambient 2 × ExtSimplex l) :=
  {q | ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
    discPoint (extendPair (V q.2)) (C q.2) w = q.1}

/-- The coordinates of a point in the moving pair. -/
def discCoords (q : ((Fin N → ℝ) × (Fin 2 → ℝ)) × ExtSimplex l) (i : Fin 2) : ℝ :=
  ∑ r, q.1.1 r * V q.2 i r

/-- Coordinates are continuous. -/
theorem continuous_discCoords : Continuous (discCoords V) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun r _ ↦
    ((continuous_apply r).comp (continuous_fst.comp continuous_fst)).mul ((continuous_apply r).comp
      ((continuous_apply i).comp (V.continuous.comp continuous_snd)))

/-- The points of the disc in `ℝ^N`. -/
theorem paramIncl_mem_discSet_iff (q : ((Fin N → ℝ) × (Fin 2 → ℝ)) × ExtSimplex l) :
    paramIncl N q ∈ discSet V C ↔
      ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧ discParam (V q.2) (C q.2) w = q.1 := by
  rw [paramIncl_eq]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Function.LeftInverse.injective projLinear_inclLinear)
      ((inclLinear_discParam _ _ _).trans h)
  · exact (inclLinear_discParam _ _ _).symm.trans (congrArg _ h)

/-- Points of the disc use the first `N` coordinates. -/
theorem eq_zero_of_mem_discSet {p : Bordism.Ambient 2 × ExtSimplex l} (hp : p ∈ discSet V C)
    (j : ℕ) (hj : N ≤ j) : p.1.1 j = 0 := by
  obtain ⟨w, -, hw⟩ := hp
  rw [← hw]
  simp [discPoint, extendPair, extendZero, not_lt.2 hj]

variable {V C} (hV : ∀ s, IsPair (V s)) (hC : ∀ s, C s 0 ^ 2 + C s 1 ^ 2 ≤ 1)
include hV

/-- Coordinates of a point of the disc. -/
theorem discCoords_discParam (s : ExtSimplex l) (c w : Fin 2 → ℝ) :
    discCoords V (discParam (V s) c w, s) = w := by
  funext i
  simp only [discCoords, discParam, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, hV s _ _]
  fin_cases i <;> simp

/-- The moving disc is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_discSet :
    IsFibrewiseSubmanifold 2 (paramIncl N ⁻¹' discSet V C) := by
  rintro ⟨e, s⟩ he
  obtain ⟨w₀, hw₀, he'⟩ := (paramIncl_mem_discSet_iff V C _).1 he
  obtain rfl : discParam (V s) (C s) w₀ = e := he'
  set O : Set ((Fin 2 → ℝ) × ExtSimplex l) := {x | x.1 0 ^ 2 + x.1 1 ^ 2 < 4}
  let f : (Fin 2 → ℝ) × ExtSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun x ↦ discParam (V x.2) (C x.2) x.1
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hg : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ((Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ)) ↦
      discParam z.2.1 z.2.2 z.1 := by
    unfold discParam
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hf : IsSmoothAlongFibres f O :=
    IsSmoothAlongFibres.of_contDiff_param hg (φ := fun s ↦ (V s, C s))
      (V.continuous.prodMk C.continuous) O
  have hd : fibreDeriv f (w₀, s) = discDeriv (V s) (C s) w₀ :=
    (hasFDerivAt_discParam (V s) (C s) w₀).fderiv
  obtain ⟨Φ, L, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_chart_of_parametrisation hO hf
    (x₀ := (w₀, s)) hw₀ (hd ▸ injective_discDeriv (hV s) _ _)
    (S := paramIncl N ⁻¹' discSet V C)
    (fun x hx ↦ (paramIncl_mem_discSet_iff V C _).2 ⟨x.1, hx, rfl⟩) fun O' hO' ↦ by
      have hc : Tendsto (fun q ↦ (discCoords V q, q.2)) (𝓝 (f (w₀, s), s)) (𝓝 (w₀, s)) :=
        ((continuous_discCoords V).prodMk continuous_snd).tendsto' _ _
          (Prod.ext (discCoords_discParam hV s (C s) w₀) rfl)
      filter_upwards [hc hO'] with q hq hqS
      obtain ⟨w, -, hwq⟩ := (paramIncl_mem_discSet_iff V C q).1 hqS
      refine ⟨w, ?_, hwq⟩
      have : discCoords V q = w := by
        rw [← Prod.mk.eta (p := q), ← hwq]
        exact discCoords_discParam hV q.2 _ w
      exact this ▸ hq
  exact ⟨Φ, L, h₁, h₂.trans (Module.finrank_fin_fun ℝ), h₃, h₄, h₅, h₆⟩

/-- The tangent space of the disc at a point is spanned by its coordinate vectors. -/
theorem paramTangent_discSet {s : ExtSimplex l} {w : Fin 2 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 < 4) :
    paramTangent (discSet V C) (discPoint (extendPair (V s)) (C s) w, s) =
      Submodule.span ℝ (range (discFrame (extendPair (V s)) (C s) w)) := by
  have hq : paramIncl N (discParam (V s) (C s) w, s) =
      (discPoint (extendPair (V s)) (C s) w, s) := by
    rw [paramIncl_eq, inclLinear_discParam]
  rw [← hq, paramTangent_paramIncl fun p hp j hj ↦ eq_zero_of_mem_discSet V C hp j hj]
  set S := paramIncl N ⁻¹' discSet V C
  have hmem : LinearMap.range (discDeriv (V s) (C s) w).toLinearMap ≤
      Submodule.span ℝ (tangentConeAt ℝ {v | (v, s) ∈ S} (discParam (V s) (C s) w)) := by
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ?_
    set U : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 4}
    have hU : U ∈ 𝓝 w := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hw
    have h₁ : a ∈ tangentConeAt ℝ U w := by
      rw [← univ_inter U, tangentConeAt_inter_nhds hU, tangentConeAt_univ]
      trivial
    refine tangentConeAt_mono (image_subset_iff.2 fun x hx ↦ ?_)
      ((hasFDerivAt_discParam _ _ w).hasFDerivWithinAt.mapsTo_tangent_cone h₁)
    exact (paramIncl_mem_discSet_iff V C _).2 ⟨x, hx, rfl⟩
  rw [← Submodule.eq_of_le_of_finrank_eq hmem
    ((LinearMap.finrank_range_of_inj (injective_discDeriv (hV s) _ _)).trans
      (((isFibrewiseSubmanifold_discSet hV).finrank_span_tangentConeAt
        (p := (discParam (V s) (C s) w, s))
        ((paramIncl_mem_discSet_iff V C _).2 ⟨w, hw, rfl⟩)).trans
          (Module.finrank_fin_fun ℝ).symm).symm)]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine (inclLinear_discDeriv (V s) (C s) w a).symm ▸ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · rintro _ ⟨j, rfl⟩
    refine ⟨_, ⟨Pi.single j 1, rfl⟩, (inclLinear_discDeriv (V s) (C s) w _).trans ?_⟩
    simp [Pi.single_apply, Finset.sum_ite_eq']

include hC

omit hV in
/-- The tilt moves the time by less than two. -/
theorem sq_tilt_lt (s : ExtSimplex l) {w : Fin 2 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 < 4) :
    (C s 0 * w 0 + C s 1 * w 1) ^ 2 < 4 := by
  nlinarith [hC s, sq_nonneg (C s 0 * w 1 - C s 1 * w 0), sq_nonneg (C s 0), sq_nonneg (C s 1),
    sq_nonneg (w 0), sq_nonneg (w 1)]

/-- The moving disc is a family of bordisms over the intervals of a round disc. -/
theorem isParamFamilyIn_discSet (hk : ∀ i, 1 ≤ k i) :
    IsParamFamilyIn 2 N (ParamGrid.ofIntSimplex (discIntervals k l)) (discSet V C) := by
  have hlast : ∀ i : Fin 2, ((Fin.last (k i) : Fin (k i + 1)) : ℕ) ≠ 0 := fun i ↦ by
    have := hk i
    simp
    omega
  have hbox : ∀ (t : Fin 2 → ℝ) (s : ExtSimplex l),
      ((t, s) ∈ (ParamGrid.ofIntSimplex (discIntervals k l)).box ↔ ∀ i, -4 < t i ∧ t i < 4) := by
    intro t s
    simp only [mem_box_ofIntSimplex, boxFamily, discIntervals, mem_ofPred_eq, Fin.val_zero,
      if_true, hlast, if_false]
  refine
    { mem_box := ?_
      eq_zero := fun p hp ↦ eq_zero_of_mem_discSet V C hp
      isFibrewiseSubmanifold := isFibrewiseSubmanifold_discSet hV
      isClosed := ?_
      bounded := ?_
      submersive := ?_ }
  · rintro ⟨e, s⟩ ⟨w, hw, he⟩
    obtain rfl : discPoint (extendPair (V s)) (C s) w = e := he
    refine (hbox _ s).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have := abs_lt_of_sq_lt_sq (sq_tilt_lt hC s hw |>.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2))
        zero_le_two
      rw [abs_lt] at this
      simp only [discPoint, Matrix.cons_val_zero]
      constructor <;> linarith
    · simp only [discPoint, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · intro p hp hpbox
    set co : Bordism.Ambient 2 × ExtSimplex l → Fin 2 → ℝ :=
      fun x ↦ discCoords V (projLinear 2 N x.1, x.2)
    have hco : Continuous co := (continuous_discCoords V).comp
      (((projLinear 2 N).continuous.comp continuous_fst).prodMk continuous_snd)
    let φ : Bordism.Ambient 2 × ExtSimplex l → Bordism.Ambient 2 :=
      fun x ↦ discPoint (extendPair (V x.2)) (C x.2) (co x)
    have hclosed : IsClosed {x | φ x = x.1} := by
      refine isClosed_eq ?_ continuous_fst
      have hw : ∀ i, Continuous fun x ↦ co x i := fun i ↦ (continuous_apply i).comp hco
      have hu : ∀ j, Continuous fun x : Bordism.Ambient 2 × ExtSimplex l ↦
          extendPair (V x.2) j := fun j ↦ continuous_pi fun r ↦ by
        by_cases hr : r < N
        · refine ((continuous_apply (⟨r, hr⟩ : Fin N)).comp
            ((continuous_apply j).comp (V.continuous.comp continuous_snd))).congr fun x ↦ ?_
          simp [extendPair, extendZero, hr]
        · simpa [extendPair, extendZero, hr] using continuous_const
      have hc : ∀ i, Continuous fun x : Bordism.Ambient 2 × ExtSimplex l ↦ C x.2 i := fun i ↦
        (continuous_apply i).comp (C.continuous.comp continuous_snd)
      exact (((hw 0).smul (hu 0)).add ((hw 1).smul (hu 1))).prodMk (continuous_pi
        (Fin.forall_fin_two.2 ⟨((hc 0).mul (hw 0)).add ((hc 1).mul (hw 1)),
          (((hw 0).pow 2).add ((hw 1).pow 2)).neg⟩))
    have hsub : discSet V C ⊆ {x | φ x = x.1} := by
      rintro x ⟨w, -, hw⟩
      show discPoint _ _ (co x) = x.1
      suffices co x = w by rw [this]; exact hw
      show discCoords V (projLinear 2 N x.1, x.2) = w
      rw [← hw, ← inclLinear_discParam, projLinear_inclLinear]
      exact discCoords_discParam hV x.2 _ w
    have hx := closure_minimal hsub hclosed hp
    refine ⟨co p, ?_, hx⟩
    have h1 : -4 < p.1.2 1 := ((hbox p.1.2 p.2).1 hpbox 1).1
    rw [← hx] at h1
    simp only [φ, discPoint, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun r ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 4)).subset ?_
    rintro _ ⟨_, ⟨⟨e, s⟩, ⟨w, hw, he⟩, rfl⟩, rfl⟩
    obtain rfl : discPoint (extendPair (V s)) (C s) w = e := he
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    simp only [Function.eval, discPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r < N
    · have hsq : ∀ i, V s i ⟨r, hr⟩ ^ 2 ≤ 1 := fun i ↦ by
        have h := hV s i i
        rw [if_pos rfl] at h
        refine le_of_eq_of_le (pow_two _) (le_of_le_of_eq ?_ h)
        exact Finset.single_le_sum (f := fun r' ↦ V s i r' * V s i r')
          (fun r' _ ↦ mul_self_nonneg _) (Finset.mem_univ _)
      simp only [extendPair, extendZero, dif_pos hr]
      rw [abs_le]
      constructor <;> nlinarith [hsq 0, hsq 1, sq_nonneg (w 0 - V s 0 ⟨r, hr⟩),
        sq_nonneg (w 1 - V s 1 ⟨r, hr⟩), sq_nonneg (w 0 + V s 0 ⟨r, hr⟩),
        sq_nonneg (w 1 + V s 1 ⟨r, hr⟩)]
    · simp [extendPair, extendZero, hr]
  · rintro ⟨e, s⟩ ⟨w, hw, he⟩ i j hij
    obtain rfl : discPoint (extendPair (V s)) (C s) w = e := he
    rw [paramTangent_discSet hV hw]
    intro t
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exfalso
      have := abs_lt.1 (abs_lt_of_sq_lt_sq
        (sq_tilt_lt hC s hw |>.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2)) zero_le_two)
      obtain ⟨h1, h2⟩ := hij
      simp only [ParamGrid.ofIntSimplex, discIntervals, ContinuousMap.coe_mk, discPoint,
        Matrix.cons_val_zero] at h1 h2
      split_ifs at h1 h2 <;> linarith
    · have hw0 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun e ↦ by
        obtain ⟨h1, h2⟩ := hij
        simp only [ParamGrid.ofIntSimplex, discIntervals, ContinuousMap.coe_mk, discPoint,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
        split_ifs at h1 h2 <;> linarith
      let a : Fin 2 → ℝ := (-(t 1) / (2 * (w 0 ^ 2 + w 1 ^ 2))) • w
      refine ⟨_, Submodule.sum_mem (t := Finset.univ) _ fun j _ ↦
        Submodule.smul_mem _ (a j) (Submodule.subset_span (mem_range_self j)), fun j hj ↦ ?_⟩
      obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
      rw [sum_smul_discFrame]
      simp only [a, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring

/-- The moving disc as a tuple of one family. -/
def discFamily (hk : ∀ i, 1 ≤ k i) : ParamFamily 2 2 1 k (ExtSimplex l) where
  grid := ParamGrid.ofIntSimplex (discIntervals k l)
  part _ := discSet V C
  isFamily _ := ⟨N, isParamFamilyIn_discSet hV hC hk⟩
  disjoint _ _ h := absurd (Subsingleton.elim _ _) h

variable (hP : ExtSimplex.IsSmooth fun s ↦ fun r r' : Fin N ↦ ∑ j, V s j r * V s j r')
  (hu : ExtSimplex.IsSmooth fun s ↦ fun r : Fin N ↦ ∑ j, C s j * V s j r)
include hP hu

/-- With smooth projections and tilt vectors the moving disc is smooth. -/
theorem isSmooth_discFamily (hk : ∀ i, 1 ≤ k i) :
    (discFamily hV hC hk).IsSmooth := by
  refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := N) _
    (fun i j ↦ (discIntervals k l i).smooth_a j) (fun i j ↦ (discIntervals k l i).smooth_b j)
    (fun _ p hp ↦ eq_zero_of_mem_discSet V C hp) ?_
  set γ : (Fin l → ℝ) → ExtSimplex l := fun v ↦ (ExtSimplex.chart l).symm v
  set S : Set (((Fin N → ℝ) × (Fin 2 → ℝ)) × (Fin l → ℝ)) :=
    {x | paramIncl N (x.1, γ x.2) ∈ (discFamily hV hC hk).total}
  have htot : (discFamily hV hC hk).total = discSet V C :=
    Set.ext fun p ↦ mem_iUnion.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩
  have hS : IsFibrewiseSubmanifold 2 S := by
    simp only [S, htot]
    exact (isFibrewiseSubmanifold_discSet hV).preimage (f := γ)
      (ExtSimplex.chart l).symm.continuous
  refine isSmoothFamilyOn_of_equations hS fun x hx ↦ ?_
  let P : (Fin l → ℝ) → Fin N → Fin N → ℝ := fun v r r' ↦ ∑ j, V (γ v) j r * V (γ v) j r'
  let u : (Fin l → ℝ) → Fin N → ℝ := fun v r ↦ ∑ j, C (γ v) j * V (γ v) j r
  have hPd : ContDiff ℝ ∞ P := hP.contDiff_comp ExtSimplex.contDiff_chart_symm
  have hud : ContDiff ℝ ∞ u := hu.contDiff_comp ExtSimplex.contDiff_chart_symm
  let G : ((Fin N → ℝ) × (Fin 2 → ℝ)) × (Fin l → ℝ) → (Fin N → ℝ) × ℝ × ℝ := fun q ↦
    (fun r ↦ q.1.1 r - ∑ r', P q.2 r r' * q.1.1 r',
      q.1.2 0 - ∑ r, u q.2 r * q.1.1 r, q.1.2 1 + ∑ r, q.1.1 r * q.1.1 r)
  have hG : ContDiff ℝ ∞ G := by fun_prop
  refine ⟨_, inferInstance, inferInstance, inferInstance, G, univ, isOpen_univ, trivial,
    hG.contDiffOn, fun q _ hq ↦ ?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := (paramIncl_mem_discSet_iff V C _).1 (htot ▸ hq :
      paramIncl N (q.1, γ q.2) ∈ discSet V C)
    have hsum : ∀ j, ∑ r, V (γ q.2) j r * q.1.1 r = w j := fun j ↦ by
      refine Eq.trans ?_ (congrFun (discCoords_discParam hV (γ q.2) (C (γ q.2)) w) j)
      simp only [discCoords, hw]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext ?_ ?_)
    · show q.1.1 r - ∑ r', P q.2 r r' * q.1.1 r' = 0
      simp only [P, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum]
      rw [← hw]
      simp [discParam, Fin.sum_univ_two]
      ring
    · show q.1.2 0 - ∑ r, u q.2 r * q.1.1 r = 0
      simp only [u, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum]
      rw [← hw]
      simp [discParam, Fin.sum_univ_two]
    · show q.1.2 1 + ∑ r, q.1.1 r * q.1.1 r = 0
      have : ∑ r, q.1.1 r * q.1.1 r = w 0 * w 0 + w 1 * w 1 := by
        conv_lhs =>
          enter [2, r, 1]
          rw [← hw]
          simp only [discParam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      rw [this, ← hw]
      simp [discParam]
      ring
  · set s := γ x.2
    have hd : ∀ e : (Fin N → ℝ) × (Fin 2 → ℝ), fibreDeriv G x e =
        (fun r ↦ e.1 r - ∑ r', P x.2 r r' * e.1 r', e.2 0 - ∑ r, u x.2 r * e.1 r,
          e.2 1 + 2 * ∑ r, x.1.1 r * e.1 r) := by
      intro e
      let F := (Fin N → ℝ) × (Fin 2 → ℝ)
      let p : Fin N → F →L[ℝ] ℝ := fun r ↦
        (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _)
      let t : Fin 2 → F →L[ℝ] ℝ := fun i ↦
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
      have hp : ∀ r, HasFDerivAt (fun z : F ↦ z.1 r) (p r) x.1 := fun r ↦ (p r).hasFDerivAt
      have ht : ∀ i, HasFDerivAt (fun z : F ↦ z.2 i) (t i) x.1 := fun i ↦ (t i).hasFDerivAt
      have h := (hasFDerivAt_pi.2 fun r ↦
          (hp r).sub (HasFDerivAt.fun_sum (u := Finset.univ) fun r' _ ↦
            (hp r').const_mul (P x.2 r r'))).prodMk
        (((ht 0).sub (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
            (hp r).const_mul (u x.2 r))).prodMk
          ((ht 1).add (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ (hp r).mul (hp r))))
      rw [show fibreDeriv G x = _ from h.fderiv]
      refine Prod.ext (funext fun r ↦ ?_) (Prod.ext ?_ ?_) <;>
        simp [p, t, Finset.mul_sum, two_mul]
    let J : LinearMap.ker (fibreDeriv G x).toLinearMap →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun e i ↦ ∑ r, V s i r * e.1.1 r
        map_add' := fun a b ↦ by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a b ↦ by funext i; simp [Finset.mul_sum, mul_left_comm] }
    refine (LinearMap.finrank_le_finrank_of_injective (f := J) ?_).trans_eq
      (Module.finrank_fin_fun ℝ)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨e, he⟩ (h0 : J ⟨e, he⟩ = 0)
    have hJ : ∀ i, ∑ r, V s i r * e.1 r = 0 := fun i ↦ congrFun h0 i
    have he' := (hd e).symm.trans he
    have he1 : e.1 = 0 := funext fun r ↦ by
      have h := congrFun (congrArg Prod.fst he') r
      simp only [P, Finset.sum_mul, mul_assoc] at h
      rw [Finset.sum_comm] at h
      simpa [← Finset.mul_sum, s, hJ] using h
    have h2 := congrArg (fun z : (Fin N → ℝ) × ℝ × ℝ ↦ z.2.1) he'
    have h3 := congrArg (fun z : (Fin N → ℝ) × ℝ × ℝ ↦ z.2.2) he'
    simp [he1] at h2 h3
    refine Subtype.ext (Prod.ext he1 (funext (Fin.forall_fin_two.2 ⟨h2, h3⟩)))

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- **Round discs with given data exist.** -/
theorem exists_disc (hk : ∀ i, 1 ≤ k i) (β : C(ExtSimplex l, OrthonormalFrameB 2 E)) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      IsRoundDiscFamily E p.1.1 (p.1.2 0) ∧
        ∀ s, IsDiscData p s (β s) (extendPair (V s)) (C s) := by
  obtain ⟨T, hT⟩ := isSmooth_discFamily hV hC hP hu hk
  set F := discFamily hV hC hk
  have htot : ∀ {e s}, e ∈ (F.member s).union → (e, s) ∈ discSet V C := fun {e s} h ↦ by
    obtain ⟨_, hi⟩ := mem_iUnion.1 (ParamFamily.mem_union_member.1 h)
    exact hi
  let coords : totalSet F.member → Fin 2 → ℝ := fun q ↦
    discCoords V (projLinear 2 N q.1.1, q.1.2)
  have hcoords : ∀ q : totalSet F.member, coords q 0 ^ 2 + coords q 1 ^ 2 < 4 ∧
      discPoint (extendPair (V q.1.2)) (C q.1.2) (coords q) = q.1.1 := fun q ↦ by
    obtain ⟨w, hw, he⟩ := htot q.2
    have : coords q = w := by
      show discCoords V (projLinear 2 N q.1.1, q.1.2) = w
      rw [← he, ← inclLinear_discParam, projLinear_inclLinear]
      exact discCoords_discParam hV q.1.2 _ w
    exact this.symm ▸ ⟨hw, he⟩
  let value : totalSet F.member → FrameClass 2 E := fun q ↦
    Quotient.mk _ (β q.1.2, discFrame (extendPair (V q.1.2)) (C q.1.2) (coords q))
  have hvalue : Continuous value := by
    have hs : Continuous fun q : totalSet F.member ↦ q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hco : Continuous coords := (continuous_discCoords V).comp
      (((projLinear 2 N).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk hs)
    refine continuous_quotient_mk'.comp ((β.continuous.comp hs).prodMk
      (continuous_pi fun j ↦ Continuous.prodMk (continuous_pi fun r ↦ ?_) (continuous_pi
        (Fin.forall_fin_two.2 ⟨(continuous_apply j).comp (C.continuous.comp hs),
          ((continuous_const (y := (2 : ℝ))).mul ((continuous_apply j).comp hco)).neg⟩))))
    by_cases hr : r < N
    · refine ((continuous_apply (⟨r, hr⟩ : Fin N)).comp
        ((continuous_apply j).comp (V.continuous.comp hs))).congr fun q ↦ ?_
      simp [extendPair, extendZero, hr]
    · simpa [extendPair, extendZero, hr] using continuous_const
  have hfield : IsFieldMemberFamily
      (withValue (D := structureClassType 2 (OrthonormalFrameB 2 E)) F.member value) := by
    refine isFieldMemberFamily_withValue ⟨F, rfl⟩ hvalue fun q u a hua ↦ ?_
    obtain ⟨g, -, hga⟩ := Quotient.exact hua
    obtain ⟨hw, he⟩ := hcoords q
    have hli : LinearIndependent ℝ (discFrame (extendPair (V q.1.2)) (C q.1.2) (coords q)) :=
      LinearIndependent.of_comp (LinearMap.fst ℝ (ℕ → ℝ) (Fin 2 → ℝ))
        (hV q.1.2).isOrthonormalPair.linearIndependent
    obtain rfl : Canon.frameSMul g _ = a := hga
    refine ⟨linearIndependent_frameSMul g hli, (span_range_frameSMul g _).trans ?_⟩
    rw [← paramTangent_discSet hV hw, he]
    refine congrArg (fun M ↦ Submodule.span ℝ (tangentConeAt ℝ M q.1.1)) (Set.ext fun e ↦ ?_)
    exact ⟨fun h ↦ ParamFamily.mem_union_member.2 (mem_iUnion.2 ⟨0, h⟩), fun h ↦ htot h⟩
  obtain ⟨p, hp⟩ := exists_strMembers_eq hfield (T := T) (by rw [hT]; rfl)
  have hpF : p.forget.toFamily = F := ParamFamily.member_injective
    (congrArg (fun v ↦ fun s ↦ FieldMember.base (v s)) hp :)
  have hpT : p.forget = T := StablePBordTuple.toFamily_injective (hpF.trans hT.symm)
  have hdata : ∀ s, IsDiscData p s (β s) (extendPair (V s)) (C s) := fun s ↦ by
    have hrep : ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 →
        ∀ a : Fin 2 → ℝ, ((FramedTuple.pointInf (discPoint (extendPair (V s)) (C s) w, s),
          ∑ j, a j • discFrame (extendPair (V s)) (C s) w j),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (β s).proj
            (∑ j, a j • (β s).basis j)) ∈ p.1.2 0 := fun w hw a ↦ by
      obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p 0
      have hpart : (discPoint (extendPair (V s)) (C s) w, s) ∈ p.forget.toFamily.part 0 :=
        hpF ▸ (⟨w, hw, rfl⟩ : _ ∈ discSet V C)
      obtain ⟨x, hx⟩ := exists_strPoint p hM hpart
      obtain ⟨b⟩ := nonempty_fibreBasis (n := 2) (E := E) (σ.base x)
      let q : totalSet F.member := ⟨(_, s), ParamFamily.mem_union_member.2
        (mem_iUnion.2 ⟨0, hpF ▸ hpart⟩)⟩
      have hco : coords q = w := by
        show discCoords V (projLinear 2 N (discPoint (extendPair (V s)) (C s) w), s) = w
        rw [← inclLinear_discParam, projLinear_inclLinear]
        exact discCoords_discParam hV s _ w
      have hcl := congrArg (fun v ↦ (v s).value (discPoint (extendPair (V s)) (C s) w)) hp
      rw [strMembers_value p (mem_iUnion.2 ⟨0, hpart⟩)] at hcl
      have hcl' := Option.some_injective _ (hcl.trans (dif_pos q.2))
      rw [classAt_eq hG hx b] at hcl'
      obtain ⟨b', hu', hv'⟩ := exists_basis_of_strClass_eq (hcl'.trans (congrArg
        (fun u ↦ (Quotient.mk _ (β s, discFrame (extendPair (V s)) (C s) u) : FrameClass 2 E))
        hco))
      rw [← hG, mem_graphInf_iff]
      refine ⟨x, (σ.triv x).symm (∑ j, a j • b' j), ?_⟩
      rw [LinearEquiv.apply_symm_apply, ← sum_smul_strVec x b' a, ← hv', hu', ← hx]
      rfl
    refine ⟨(hV s).isOrthonormalPair, hC s, fun z hz ↦ ⟨fun hzG ↦ ?_, ?_⟩⟩
    · obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p 0
      have hzF : ((z.1.1.1, z.1.1.2.1), s) ∈ discSet V C := by
        have : ((z.1.1.1, z.1.1.2.1), s) ∈ p.forget.toFamily.part 0 :=
          ⟨z, hzG, Prod.ext rfl (Prod.ext rfl hz)⟩
        rw [hpF] at this
        exact this
      obtain ⟨w, hw, he⟩ := hzF
      have hz1 : z.1.1 = FramedTuple.pointInf (discPoint (extendPair (V s)) (C s) w, s) :=
        Prod.ext (congrArg Prod.fst he).symm (Prod.ext (congrArg Prod.snd he).symm hz)
      obtain ⟨x', w', rfl⟩ := mem_graphInf_iff.1 (hG.symm ▸ hzG)
      obtain ⟨b', hu', hv'⟩ := exists_basis_of_isRepAt hG (x := x')
        (q := (discPoint (extendPair (V s)) (C s) w, s)) hz1 (u := β s)
        (v := discFrame (extendPair (V s)) (C s) w) ⟨0, hrep w hw⟩
      let a : Fin 2 → ℝ := fun j ↦ b'.repr (σ.triv x' w') j
      have ha : ∑ j, a j • b' j = σ.triv x' w' := b'.sum_repr _
      refine ⟨w, a, hw, ?_⟩
      have hfib : TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (β s).proj
          (∑ j, a j • (β s).basis j) = TotalSpace.mk' _ (σ.base x') (σ.triv x' w') := by
        rw [hu', ← ha]
        rfl
      refine Prod.ext (Prod.ext hz1 ?_) ?_
      · show inclLinear 2 r w' = _
        rw [show inclLinear 2 r w' = ∑ j, a j • discFrame (extendPair (V s)) (C s) w j by
          rw [hv', sum_smul_strVec, ha, LinearEquiv.symm_apply_apply], sum_smul_discFrame]
        rfl
      · refine hfib.symm.trans ?_
        rw [Fin.sum_univ_two]
        rfl
    · rintro ⟨w, a, hw, rfl⟩
      have := hrep w hw a
      rw [sum_smul_discFrame, Fin.sum_univ_two] at this
      exact this
  refine ⟨p, ⟨fun i j s ↦ ?_, fun s ↦ ?_⟩, hdata⟩
  · have h1 : p.1.1 = T.1.1 := (congrArg (fun t : StablePBordTuple 2 2 1 k l ↦ t.1.1) hpT :)
    have hlo := congrArg (fun G : ParamFamily 2 2 1 k (ExtSimplex l) ↦ G.grid.lo i j s) hT
    have hhi := congrArg (fun G : ParamFamily 2 2 1 k (ExtSimplex l) ↦ G.grid.hi i j s) hT
    rw [h1]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hv, hc, hiff⟩ := hdata s
    exact ⟨_, C s, _, _, hv, hc, (β s).basis.orthonormal, hiff⟩

end CobordismProgram.Oriented

end
