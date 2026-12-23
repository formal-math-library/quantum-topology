import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Jets adapted to the coordinate flag

At a critical point of a function on coordinate space let `H` be the Hessian, `T` the third
derivative and `ω` a covector, the label.  A pivot of level `j` is a vector in the first `j + 1`
coordinates which `H` makes orthogonal to the first `j` ones.  The level is in position when the
label has no zero on a nonpositive pivot and has the sign of the cubic term on a pivot in the
kernel of the block of level `j + 1`.  Adapted jets ask the second condition only at vectors in
the kernel of `H` itself, so it does not depend on the coordinates.  Both conditions are open,
force kernels of blocks to be lines and make the next pivot positive where a kernel continues.

## Main definitions

* `CobordismGeneral.FramedFunctions.flag`: the subspace of the first coordinates.
* `CobordismGeneral.FramedFunctions.IsFlagStep`, `IsInPosition`: position at a level, up to one.
* `CobordismGeneral.FramedFunctions.IsAdapted`: the condition on framed functions.

## Main results

* `CobordismGeneral.FramedFunctions.IsInPosition.isAdapted`.
* `CobordismGeneral.FramedFunctions.IsInPosition.smul_eq_smul`: kernels of blocks are lines.
* `CobordismGeneral.FramedFunctions.IsFlagStep.pivot_pos`,
  `IsInPosition.isFlagStep_of_coupled`: a degenerate block.
* `CobordismGeneral.FramedFunctions.isFlagStep_iff_isGoodJet`: a nondegenerate block.
* `CobordismGeneral.FramedFunctions.isOpen_setOf_isInPosition`, `isOpen_setOf_isAdapted`.
-/

open Set Filter Metric
open CobordismLow.DimensionTwo (IsGoodJet)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- The vectors whose coordinates from the `j`-th on vanish. -/
def flag (n j : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {u | ∀ i : Fin n, j ≤ (i : ℕ) → u i = 0}
  add_mem' hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' _ _ := rfl
  smul_mem' r _ hu i hi := by simp [hu i hi]

/-- Membership in the flag. -/
theorem mem_flag {j : ℕ} {u : Fin n → ℝ} : u ∈ flag n j ↔ ∀ i : Fin n, j ≤ (i : ℕ) → u i = 0 :=
  Iff.rfl

/-- The levels up to the dimension are Mathlib's flag of the standard basis. -/
theorem flag_eq_basisFun_flag (k : Fin (n + 1)) :
    flag n (k : ℕ) = (Pi.basisFun ℝ (Fin n)).flag k := by
  ext u
  rw [mem_flag, Module.Basis.flag, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
    Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc]
  exact forall_congr' fun i ↦ ⟨fun h hi ↦ not_le.1 fun hle ↦ hi (h hle),
    fun h hle ↦ by_contra fun hi ↦ (h hi).not_ge hle⟩

/-- The flag increases. -/
theorem flag_mono {j l : ℕ} (h : j ≤ l) : flag n j ≤ flag n l :=
  fun _ hu i hi ↦ hu i (h.trans hi)

/-- The first subspace of the flag is zero. -/
theorem eq_zero_of_mem_flag_zero {u : Fin n → ℝ} (hu : u ∈ flag n 0) : u = 0 :=
  funext fun i ↦ hu i (Nat.zero_le _)

/-- From the dimension on the flag is the whole space. -/
theorem mem_flag_of_le {j : ℕ} (h : n ≤ j) (u : Fin n → ℝ) : u ∈ flag n j :=
  fun i hi ↦ absurd (h.trans hi) i.2.not_ge

/-- Taking out the multiple of a vector with one in the next coordinate leads one level down. -/
theorem sub_smul_mem_flag {j : Fin n} {u v : Fin n → ℝ} (hu : u ∈ flag n (j + 1))
    (hv : v ∈ flag n (j + 1)) (hvj : v j = 1) : u - u j • v ∈ flag n j := by
  intro i hi
  rcases hi.eq_or_lt with h | h
  · obtain rfl : j = i := Fin.ext h
    simp [hvj]
  · simp [hu i h, hv i h]

variable (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
  (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (ω : (Fin n → ℝ) →L[ℝ] ℝ)

/-- A vector in the first `j + 1` coordinates orthogonal to the first `j` ones. -/
def IsPivot (j : ℕ) (u : Fin n → ℝ) : Prop :=
  u ∈ flag n (j + 1) ∧ ∀ v ∈ flag n j, H u v = 0

/-- The label has no zero on a nonpositive pivot. -/
def IsFramedPivot (j : ℕ) : Prop :=
  ∀ u : Fin n → ℝ, u ≠ 0 → IsPivot H j u → H u u ≤ 0 → ω u ≠ 0

/-- The level is in position: nonpositive pivots are labelled and on pivots in the kernel of the
block the label has the sign of the cubic term. -/
def IsFlagStep (j : ℕ) : Prop :=
  IsFramedPivot H ω j ∧
    ∀ u : Fin n → ℝ, u ≠ 0 → IsPivot H j u → (∀ v ∈ flag n (j + 1), H u v = 0) →
      0 < T u u u * ω u

/-- The levels below `m` are in position. -/
def IsInPosition (m : ℕ) : Prop := ∀ j < m, IsFlagStep H T ω j

/-- The data are adapted to the flag: nonpositive pivots are labelled and on the kernel of the
Hessian the label has the sign of the cubic term. -/
def IsAdapted : Prop :=
  (∀ j < n, IsFramedPivot H ω j) ∧ ∀ u : Fin n → ℝ, u ≠ 0 → H u = 0 → 0 < T u u u * ω u

variable {H T ω}

/-- Nothing is asked up to level zero. -/
theorem isInPosition_zero : IsInPosition H T ω 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- Position up to one more level. -/
theorem isInPosition_succ {m : ℕ} :
    IsInPosition H T ω (m + 1) ↔ IsInPosition H T ω m ∧ IsFlagStep H T ω m := by
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (hj.trans m.lt_succ_self), h m m.lt_succ_self⟩, fun h j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  exacts [h.1 j hj, h.2]

/-- Position up to the dimension is adapted. -/
theorem IsInPosition.isAdapted (h : IsInPosition H T ω n) : IsAdapted H T ω := by
  refine ⟨fun j hj ↦ (h j hj).1, fun u hu hker ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (funext fun i ↦ i.elim0) hu
  · exact (h (n - 1) (by omega)).2 u hu
      ⟨mem_flag_of_le (by omega) u, fun v _ ↦ by simp [hker]⟩ fun v _ ↦ by simp [hker]

/-- A nonzero vector in the kernel of a block in position is labelled. -/
theorem IsInPosition.label_ne_zero {m : ℕ} (h : IsInPosition H T ω m) {u : Fin n → ℝ}
    (hu : u ∈ flag n m) (hker : ∀ v ∈ flag n m, H u v = 0) (hne : u ≠ 0) : ω u ≠ 0 := by
  obtain _ | m := m
  · exact absurd (eq_zero_of_mem_flag_zero hu) hne
  · exact (h m m.lt_succ_self).1 u hne
      ⟨hu, fun v hv ↦ hker v (flag_mono m.le_succ hv)⟩ (hker u hu).le

/-- The kernel of a block in position is at most a line. -/
theorem IsInPosition.smul_eq_smul {m : ℕ} (h : IsInPosition H T ω m) {u v : Fin n → ℝ}
    (hu : u ∈ flag n m) (hku : ∀ z ∈ flag n m, H u z = 0) (hv : v ∈ flag n m)
    (hkv : ∀ z ∈ flag n m, H v z = 0) : ω v • u = ω u • v := by
  by_contra hne
  exact h.label_ne_zero ((flag n m).sub_mem ((flag n m).smul_mem _ hu) ((flag n m).smul_mem _ hv))
    (fun z hz ↦ by simp [hku z hz, hkv z hz]) (sub_ne_zero.2 hne) (by simp [mul_comm])

/-- Where the kernel of a block continues to the next block the next pivot is positive. -/
theorem IsFlagStep.pivot_pos {j : Fin n} (h : IsFlagStep H T ω j) {w u : Fin n → ℝ}
    (hw : w ∈ flag n j) (hker : ∀ v ∈ flag n (j + 1), H w v = 0) (hne : w ≠ 0)
    (hu : IsPivot H j u) (huj : u j = 1) : 0 < H u u := by
  have hwj : w j = 0 := hw j le_rfl
  have hwp : IsPivot H j w :=
    ⟨flag_mono (Nat.le_succ _) hw, fun v hv ↦ hker v (flag_mono (Nat.le_succ _) hv)⟩
  have hωw : ω w ≠ 0 := h.1 w hne hwp (hker w hwp.1).le
  have hval : H (ω w • u - ω u • w) (ω w • u - ω u • w) = ω w ^ 2 * H u u := by
    simp [hu.2 w hw, hker u hu.1, hker w hwp.1]
    ring
  by_contra hle
  refine h.1 (ω w • u - ω u • w) (fun h0 ↦ hωw ?_)
    ⟨(flag n (j + 1)).sub_mem (Submodule.smul_mem _ _ hu.1) (Submodule.smul_mem _ _ hwp.1),
      fun v hv ↦ by simp [hu.2 v hv, hwp.2 v hv]⟩
    (hval.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hle)))
    (by simp [mul_comm])
  simpa [huj, hwj] using congrFun h0 j

/-- A pivot of a level above a degenerate block is either off it, or a multiple of the kernel. -/
theorem IsInPosition.exists_smul_eq {m : ℕ} (h : IsInPosition H T ω m) {w u : Fin n → ℝ}
    (hw : w ∈ flag n m) (hker : ∀ v ∈ flag n m, H w v = 0) (hne : w ≠ 0) (hu : u ∈ flag n m)
    (huk : ∀ v ∈ flag n m, H u v = 0) : ∃ r : ℝ, u = r • w := by
  refine ⟨(ω w)⁻¹ * ω u, ?_⟩
  rw [mul_smul, ← h.smul_eq_smul hu huk hw hker, smul_smul,
    inv_mul_cancel₀ (h.label_ne_zero hw hker hne), one_smul]

/-- A degenerate block whose kernel is not orthogonal to the next direction is in position at the
next level. -/
theorem IsInPosition.isFlagStep_of_coupled (hsymm : ∀ v z, H v z = H z v) {j : Fin n}
    (h : IsInPosition H T ω j) {w e : Fin n → ℝ} (hw : w ∈ flag n j)
    (hker : ∀ v ∈ flag n j, H w v = 0) (he : e ∈ flag n (j + 1)) (hej : e j = 1)
    (hwe : H w e ≠ 0) : IsFlagStep H T ω j := by
  have hne : w ≠ 0 := fun h0 ↦ hwe (by simp [h0])
  have key : ∀ u, IsPivot H j u → ∃ r : ℝ, u = r • w := by
    intro u hu
    have hy := sub_smul_mem_flag hu.1 he hej
    have huw : H w (u - u j • e) + u j * H w e = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← map_add, sub_add_cancel, hsymm w u, hu.2 w hw]
    rw [hker _ hy, zero_add] at huw
    refine h.exists_smul_eq hw hker hne ?_ hu.2
    simpa [(mul_eq_zero.1 huw).resolve_right hwe] using hy
  refine ⟨fun u hu hp _ ↦ ?_, fun u hu hp hk ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := key u hp
    simpa using mul_ne_zero (left_ne_zero_of_smul hu) (h.label_ne_zero hw hker hne)
  · obtain ⟨r, rfl⟩ := key u hp
    exact absurd (by simpa [left_ne_zero_of_smul hu] using hk e he) hwe

/-- A nondegenerate block is in position at the next level exactly when the value zero, the pivot,
the cubic term and the label on it form a good jet. -/
theorem isFlagStep_iff_isGoodJet {j : Fin n}
    (hreg : ∀ y ∈ flag n j, (∀ v ∈ flag n j, H y v = 0) → y = 0) {e : Fin n → ℝ}
    (he : IsPivot H j e) (hej : e j = 1) :
    IsFlagStep H T ω j ↔ IsGoodJet 0 (H e e) (T e e e) (ω e) := by
  have hne : e ≠ 0 := fun h0 ↦ by simp [h0] at hej
  have hmul : ∀ u, IsPivot H j u → u = u j • e := fun u hu ↦
    sub_eq_zero.1 (hreg _ (sub_smul_mem_flag hu.1 he.1 hej)
      fun v hv ↦ by simp [hu.2 v hv, he.2 v hv])
  constructor
  · intro h
    rcases lt_trichotomy (H e e) 0 with hb | hb | hb
    · exact .inr (.inr (.inl ⟨hb, h.1 e hne he hb.le⟩))
    · refine .inr (.inr (.inr ?_))
      rw [mul_comm]
      refine h.2 e hne he fun v hv ↦ ?_
      rw [← sub_add_cancel v (v j • e), map_add, he.2 _ (sub_smul_mem_flag hv he.1 hej)]
      simp [hb]
    · exact .inr (.inl hb)
  · intro hg
    have hlab : H e e ≤ 0 → ω e ≠ 0 := fun hle ↦ by
      rcases hg with h | h | ⟨-, h⟩ | h
      exacts [absurd rfl h, absurd h hle.not_gt, h, left_ne_zero_of_mul h.ne']
    refine ⟨fun u hu hp hle ↦ ?_, fun u hu hp hk ↦ ?_⟩
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r • e := ⟨_, hmul u hp⟩
      have hr := left_ne_zero_of_smul hu
      simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at hle
      simpa using mul_ne_zero hr
        (hlab (nonpos_of_mul_nonpos_right hle (mul_self_pos.2 hr)))
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r • e := ⟨_, hmul u hp⟩
      have hr := left_ne_zero_of_smul hu
      have h0 : H e e = 0 := by simpa [hr] using hk e he.1
      rcases hg with h | h | ⟨h, -⟩ | h
      · exact absurd rfl h
      · exact absurd h (by simp [h0])
      · exact absurd h (by simp [h0])
      · calc (0 : ℝ) < (r ^ 2) ^ 2 * (ω e * T e e e) := by positivity
          _ = T (r • e) (r • e) (r • e) * ω (r • e) := by simp; ring

/-- A condition at nonzero vectors which is kept by nonzero multiples and open on pairs holds for
all vectors on an open set of data. -/
theorem isOpen_setOf_forall_ne_zero {X : Type*} [TopologicalSpace X]
    {p : X → (Fin n → ℝ) → Prop} (hp : IsOpen {q : X × (Fin n → ℝ) | p q.1 q.2})
    (hsmul : ∀ x u (r : ℝ), r ≠ 0 → p x u → p x (r • u)) :
    IsOpen {x | ∀ u : Fin n → ℝ, u ≠ 0 → p x u} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  filter_upwards [(isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    fun u hu ↦ hp.eventually_mem (show (x, u) ∈ {q : X × (Fin n → ℝ) | p q.1 q.2} from
      hx u fun h0 ↦ by simp [h0] at hu)] with y hy u hu
  have := hy (‖u‖⁻¹ • u) (by simp [norm_smul, hu])
  simpa [smul_smul, hu] using hsmul y _ ‖u‖ (norm_ne_zero_iff.2 hu) this

/-- The jets of a Hessian, a cubic term and a label. -/
abbrev FlagJet (n : ℕ) :=
  ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ×
    ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) × ((Fin n → ℝ) →L[ℝ] ℝ)

/-- Multiples of pivots are pivots. -/
theorem isPivot_smul_iff {j : ℕ} {u : Fin n → ℝ} {r : ℝ} (hr : r ≠ 0) :
    IsPivot H j (r • u) ↔ IsPivot H j u := by
  simp [IsPivot, hr, (flag n (j + 1)).smul_mem_iff hr]

/-- Being a pivot is a closed condition. -/
theorem isClosed_setOf_isPivot (j : ℕ) :
    IsClosed {q : FlagJet n × (Fin n → ℝ) | IsPivot q.1.1 j q.2} := by
  simp only [IsPivot, mem_flag, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq
      ((continuous_apply i).comp continuous_snd) continuous_const).inter
    (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)

/-- Labelled nonpositive pivots are an open condition. -/
theorem isOpen_setOf_isFramedPivot (j : ℕ) :
    IsOpen {z : FlagJet n | IsFramedPivot z.1 z.2.2 j} := by
  refine isOpen_setOf_forall_ne_zero
    (p := fun (z : FlagJet n) u ↦ IsPivot z.1 j u → z.1 u u ≤ 0 → z.2.2 u ≠ 0)
    ?_ fun (z : FlagJet n) u r hr h hp hle ↦ ?_
  · simp only [imp_iff_not_or, ofPred_or, not_le]
    exact (isClosed_setOf_isPivot j).isOpen_compl.union
      ((isOpen_lt continuous_const (by fun_prop)).union (isOpen_ne_fun (by fun_prop) (by fun_prop)))
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at hle
    simpa using mul_ne_zero hr
      (h ((isPivot_smul_iff hr).1 hp) (nonpos_of_mul_nonpos_right hle (mul_self_pos.2 hr)))

/-- Position at a level is an open condition. -/
theorem isOpen_setOf_isFlagStep (j : ℕ) :
    IsOpen {z : FlagJet n | IsFlagStep z.1 z.2.1 z.2.2 j} := by
  simp only [IsFlagStep, ofPred_and]
  refine (isOpen_setOf_isFramedPivot j).inter
    (isOpen_setOf_forall_ne_zero (p := fun (z : FlagJet n) u ↦
    IsPivot z.1 j u → (∀ v ∈ flag n (j + 1), z.1 u v = 0) → 0 < z.2.1 u u u * z.2.2 u)
    ?_ fun (z : FlagJet n) u r hr h hp hk ↦ ?_)
  · simp only [imp_iff_not_or (a := IsPivot _ _ _), imp_iff_not_or (a := ∀ _ ∈ _, _), ofPred_or]
    refine (isClosed_setOf_isPivot j).isOpen_compl.union (.union ?_
      (isOpen_lt continuous_const (by fun_prop)))
    refine IsClosed.isOpen_compl (s := {q : FlagJet n × (Fin n → ℝ) |
      ∀ v ∈ flag n (j + 1), q.1.1 q.2 v = 0}) (self := ?_)
    simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const
  · have h' := h ((isPivot_smul_iff hr).1 hp) fun v hv ↦ by simpa [hr] using hk v hv
    calc (0 : ℝ) < (r ^ 2) ^ 2 * (z.2.1 u u u * z.2.2 u) := by positivity
      _ = z.2.1 (r • u) (r • u) (r • u) * z.2.2 (r • u) := by simp; ring

/-- Position up to a level is an open condition. -/
theorem isOpen_setOf_isInPosition (m : ℕ) :
    IsOpen {z : FlagJet n | IsInPosition z.1 z.2.1 z.2.2 m} := by
  simp only [IsInPosition, ofPred_forall]
  exact (Set.finite_Iio m).isOpen_biInter fun j _ ↦ isOpen_setOf_isFlagStep j

/-- Adapted data are an open condition. -/
theorem isOpen_setOf_isAdapted : IsOpen {z : FlagJet n | IsAdapted z.1 z.2.1 z.2.2} := by
  simp only [IsAdapted, ofPred_and, ofPred_forall]
  refine ((Set.finite_Iio n).isOpen_biInter fun j _ ↦ isOpen_setOf_isFramedPivot j).inter ?_
  simp only [← ofPred_forall]
  refine isOpen_setOf_forall_ne_zero
    (p := fun (z : FlagJet n) u ↦ z.1 u = 0 → 0 < z.2.1 u u u * z.2.2 u)
    ?_ fun (z : FlagJet n) u r hr h hk ↦ ?_
  · simp only [imp_iff_not_or, ofPred_or]
    exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
      (isOpen_lt continuous_const (by fun_prop))
  · have h' := h (by simpa [hr] using hk)
    calc (0 : ℝ) < (r ^ 2) ^ 2 * (z.2.1 u u u * z.2.2 u) := by positivity
      _ = z.2.1 (r • u) (r • u) (r • u) * z.2.2 (r • u) := by simp; ring

/-- Adaptedness reads the cubic term only on the kernel of the Hessian. -/
theorem IsAdapted.congr_cubic
    {T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} (h : IsAdapted H T ω)
    (hT : ∀ u, H u = 0 → T' u u u = T u u u) : IsAdapted H T' ω :=
  ⟨h.1, fun u hu hk ↦ (hT u hk).symm ▸ h.2 u hu hk⟩

end CobordismGeneral.FramedFunctions
