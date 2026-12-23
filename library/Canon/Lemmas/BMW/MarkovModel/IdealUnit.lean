import Canon.Lemmas.BMW.MarkovModel.IdealFrame
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The unit of the ideal of the basic construction

The sum `z` of the range idempotents of a frame of the ideal is its unit; it is idempotent
and central in the level of `m + 2` strands. Its complement `1 - z` cuts out the
quotient of a Hecke algebra: there the exchange relations of the Jucys–Murphy elements lose their
last term.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q}

open Classical in
/-- The neighbours of `a` which are reached at `m`. -/
noncomputable def lowNbr (Γ : WalkGraph r q) (m : ℕ) (a : Γ.V) : Finset Γ.V :=
  (Γ.nbr a).filter (Γ.Reach m)

open Classical in
/-- The neighbours of `a` which are not reached at `m`. -/
noncomputable def upNbr (Γ : WalkGraph r q) (m : ℕ) (a : Γ.V) : Finset Γ.V :=
  (Γ.nbr a).filter fun b => ¬Γ.Reach m b

/-- The lower neighbours are the neighbours within reach at level `m`. -/
theorem mem_lowNbr {m : ℕ} {a b : Γ.V} :
    b ∈ lowNbr Γ m a ↔ b ∈ Γ.nbr a ∧ Γ.Reach m b := by
  simp [lowNbr]

/-- The upper neighbours are the neighbours out of reach at level `m`. -/
theorem mem_upNbr {m : ℕ} {a b : Γ.V} :
    b ∈ upNbr Γ m a ↔ b ∈ Γ.nbr a ∧ ¬Γ.Reach m b := by
  simp [upNbr]

open Classical in
/-- The two sorts of neighbours make up all of them. -/
theorem sum_lowNbr_add_sum_upNbr {A : Type*} [AddCommMonoid A] {m : ℕ} (a : Γ.V) (f : Γ.V → A) :
    ∑ b ∈ lowNbr Γ m a, f b + ∑ b ∈ upNbr Γ m a, f b = ∑ b ∈ Γ.nbr a, f b :=
  Finset.sum_filter_add_sum_filter_not _ _ _

variable {m : ℕ} {S : M.System Γ (m + 1)} (F : M.IdealFrame S)

namespace IdealFrame

/-- The range idempotent of a walk and a vertex reached at `m`. -/
def range {a : Γ.V} (t : Γ.Walk (m + 1) a) (ν : Γ.V) : B :=
  F.Y t ν * F.Y' t ν

/-- The range idempotent fixes its element. -/
theorem range_mul_Y {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    F.range t ν * F.Y t ν = F.Y t ν := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.mp h
  rw [range, mul_assoc, F.Y'_mul_Y t ν h1 h2, F.Y_mul_proj]

/-- The range idempotent fixes the element on the other side. -/
theorem Y'_mul_range {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    F.Y' t ν * F.range t ν = F.Y' t ν := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.mp h
  rw [range, ← mul_assoc, F.Y'_mul_Y t ν h1 h2, F.proj_mul_Y']

/-- The range idempotents are idempotent. -/
theorem range_mul_self {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    F.range t ν * F.range t ν = F.range t ν := by
  conv_lhs => arg 2; rw [range]
  rw [← mul_assoc, F.range_mul_Y t h]
  rfl

/-- The range idempotents lie under the projections of their walks. -/
theorem P_mul_range {a : Γ.V} (t : Γ.Walk (m + 1) a) (ν : Γ.V) :
    S.P t * F.range t ν = F.range t ν := by
  rw [range, ← mul_assoc, F.P_mul_Y]

/-- The same on the other side. -/
theorem range_mul_P {a : Γ.V} (t : Γ.Walk (m + 1) a) (ν : Γ.V) :
    F.range t ν * S.P t = F.range t ν := by
  rw [range, mul_assoc, F.Y'_mul_P]

/-- The trace of a range idempotent. -/
theorem tr_range {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    M.tr (F.range t ν) = Γ.D ν / loop r q ^ (m + 2) := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.mp h
  rw [range, M.tr_mul_comm, F.Y'_mul_Y t ν h1 h2, F.tr_proj ν h2]

/-- A range idempotent kills the elements of the other walks and vertices. -/
theorem range_mul_Y_ne {a a' : Γ.V} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') {ν ν' : Γ.V}
    (h : (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a) ≠ ⟨a', t'⟩ ∨ ν ≠ ν') :
    F.range t ν * F.Y t' ν' = 0 := by
  rcases h with h | h
  · rw [← F.range_mul_P, ← F.P_mul_Y t' ν', mul_assoc, ← mul_assoc (S.P t),
      S.orth t t' le_rfl h, zero_mul, mul_zero]
  · rw [range, mul_assoc, F.Y'_mul_Y_ne t t' ν ν' h, mul_zero]

/-- The elements on the other side kill the other range idempotents. -/
theorem Y'_mul_range_ne {a a' : Γ.V} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') {ν ν' : Γ.V}
    (h : (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a) ≠ ⟨a', t'⟩ ∨ ν ≠ ν') :
    F.Y' t ν * F.range t' ν' = 0 := by
  rcases h with h | h
  · rw [← F.P_mul_range t' ν', ← F.Y'_mul_P t ν, mul_assoc, ← mul_assoc (S.P t),
      S.orth t t' le_rfl h, zero_mul, mul_zero]
  · rw [range, ← mul_assoc, F.Y'_mul_Y_ne t t' ν ν' h, zero_mul]

/-- Different range idempotents are orthogonal. -/
theorem range_mul_range_ne {a a' : Γ.V} (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a')
    {ν ν' : Γ.V} (h : (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a) ≠ ⟨a', t'⟩ ∨ ν ≠ ν') :
    F.range t ν * F.range t' ν' = 0 := by
  conv_lhs => arg 2; rw [range]
  rw [← mul_assoc, F.range_mul_Y_ne t t' h, zero_mul]

/-- The range idempotents belong to the ideal. -/
theorem range_mem_sandwich (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (ν : Γ.V) :
    F.range t ν ∈ M.sandwich m :=
  M.mem_sandwich_mul hx (M.sandwich_le m (F.Y'_mem t ν)) (F.Y_mem t ν)

/-- The unit of the ideal. -/
noncomputable def unit : B :=
  ∑ t ∈ Γ.walks (m + 1), ∑ ν ∈ lowNbr Γ m t.1, F.range t.2 ν

/-- The unit belongs to the ideal. -/
theorem unit_mem_sandwich (hx : loop r q ≠ 0) : F.unit ∈ M.sandwich m :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => F.range_mem_sandwich hx _ _

/-- The unit belongs to the level of `m + 2` strands. -/
theorem unit_mem (hx : loop r q ≠ 0) : F.unit ∈ M.level (m + 2) :=
  M.sandwich_le m (F.unit_mem_sandwich hx)

/-- The unit cuts the idempotent of a walk down to the range idempotents of that walk. -/
theorem unit_mul_P {a : Γ.V} (t : Γ.Walk (m + 1) a) :
    F.unit * S.P t = ∑ ν ∈ lowNbr Γ m a, F.range t ν := by
  rw [unit, Finset.sum_mul, Finset.sum_eq_single (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a)]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ => F.range_mul_P t ν
  · intro t' _ hne
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [← F.range_mul_P, mul_assoc, S.orth t'.2 t le_rfl hne, mul_zero]
  · exact fun h => absurd (Γ.mem_walks t) h

/-- The unit fixes a element of the frame. -/
theorem unit_mul_Y {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    F.unit * F.Y t ν = F.Y t ν := by
  rw [← F.P_mul_Y, ← mul_assoc, F.unit_mul_P, F.P_mul_Y, Finset.sum_mul,
    Finset.sum_eq_single ν]
  · exact F.range_mul_Y t h
  · exact fun ν' _ hne => F.range_mul_Y_ne t t (Or.inr hne)
  · exact fun hne => absurd h hne

/-- The same on the other side. -/
theorem P_mul_unit {a : Γ.V} (t : Γ.Walk (m + 1) a) :
    S.P t * F.unit = ∑ ν ∈ lowNbr Γ m a, F.range t ν := by
  rw [unit, Finset.mul_sum, Finset.sum_eq_single (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a)]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => F.P_mul_range t ν
  · intro t' _ hne
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [← F.P_mul_range, ← mul_assoc, S.orth t t'.2 le_rfl hne.symm, zero_mul]
  · exact fun h => absurd (Γ.mem_walks t) h

/-- The unit fixes the element on the other side of a frame. -/
theorem Y'_mul_unit {a : Γ.V} (t : Γ.Walk (m + 1) a) {ν : Γ.V} (h : ν ∈ lowNbr Γ m a) :
    F.Y' t ν * F.unit = F.Y' t ν := by
  rw [← F.Y'_mul_P, mul_assoc, F.P_mul_unit, F.Y'_mul_P, Finset.mul_sum,
    Finset.sum_eq_single ν]
  · exact F.Y'_mul_range t h
  · exact fun ν' _ hne => F.Y'_mul_range_ne t t (Or.inr hne.symm)
  · exact fun hne => absurd h hne

/-- The unit is a left unit of the ideal. -/
theorem unit_mul_of_mem {X : B} (hX : X ∈ M.sandwich m) : F.unit * X = X := by
  rw [S.eq_sum le_rfl X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h := F.span X hX t.2 t'.2
  generalize S.P t.2 * X * S.P t'.2 = Z at h ⊢
  induction h using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨ν, h1, -, h3, rfl⟩ := hW
    rw [← mul_assoc, F.unit_mul_Y _ (mem_lowNbr.mpr ⟨h1, h3⟩)]
  | zero => rw [mul_zero]
  | add W W' _ _ hW hW' => rw [mul_add, hW, hW']
  | smul c W _ hW => rw [mul_smul_comm, hW]

/-- The unit is a right unit of the ideal. -/
theorem mul_unit_of_mem {X : B} (hX : X ∈ M.sandwich m) : X * F.unit = X := by
  rw [S.eq_sum le_rfl X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h := F.span X hX t.2 t'.2
  generalize S.P t.2 * X * S.P t'.2 = Z at h ⊢
  induction h using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨ν, -, h2, h3, rfl⟩ := hW
    rw [mul_assoc, F.Y'_mul_unit _ (mem_lowNbr.mpr ⟨h2, h3⟩)]
  | zero => rw [zero_mul]
  | add W W' _ _ hW hW' => rw [add_mul, hW, hW']
  | smul c W _ hW => rw [smul_mul_assoc, hW]

/-- The unit is central in the level of `m + 2` strands. -/
theorem commute_unit (hx : loop r q ≠ 0) {c : B} (hc : c ∈ M.level (m + 2)) :
    Commute F.unit c := by
  have h1 := F.mul_unit_of_mem (M.mem_sandwich_mul hx hc (F.unit_mem_sandwich hx))
  have h2 := F.unit_mul_of_mem (M.mul_mem_sandwich hx hc (F.unit_mem_sandwich hx))
  show F.unit * c = c * F.unit
  rw [← h1, mul_assoc, h2]

/-- The complement of the unit: the Hecke part. -/
noncomputable def hecke : B :=
  1 - F.unit

/-- The Hecke part belongs to the level of `m + 2` strands. -/
theorem hecke_mem (hx : loop r q ≠ 0) : F.hecke ∈ M.level (m + 2) :=
  sub_mem (one_mem _) (F.unit_mem hx)

/-- The Hecke part is idempotent. -/
theorem hecke_mul_self (hx : loop r q ≠ 0) : F.hecke * F.hecke = F.hecke := by
  rw [hecke, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one,
    F.unit_mul_of_mem (F.unit_mem_sandwich hx)]
  abel

/-- The Hecke part kills the ideal. -/
theorem hecke_mul_of_mem {X : B} (hX : X ∈ M.sandwich m) : F.hecke * X = 0 := by
  rw [hecke, sub_mul, one_mul, F.unit_mul_of_mem hX, sub_self]

/-- The Hecke part is central in the level of `m + 2` strands. -/
theorem commute_hecke (hx : loop r q ≠ 0) {c : B} (hc : c ∈ M.level (m + 2)) :
    Commute F.hecke c :=
  (Commute.one_left c).sub_left (F.commute_unit hx hc)

/-- The new cup over a cap dies in the Hecke part. -/
theorem hecke_mul_E : F.hecke * M.E m = 0 :=
  F.hecke_mul_of_mem (M.E_mem_sandwich m)

/-- The first exchange relation in the Hecke part. -/
theorem hecke_mul_L_mul_G (hx : loop r q ≠ 0) (hη : eta q ≠ 0) :
    F.hecke * ((M.L m : B) * M.G m) =
      F.hecke * ((M.G m : B) * M.L (m + 1) - eta q • (M.L (m + 1) : B)) := by
  rw [M.L_mul_G hη, mul_add, mul_smul_comm, F.hecke_mul_of_mem (M.mem_sandwich_mul hx
    (M.L_inv_mem_of_lt (by omega)) (M.E_mem_sandwich m)), smul_zero, add_zero]

/-- The second exchange relation in the Hecke part. -/
theorem hecke_mul_G_mul_L (hx : loop r q ≠ 0) (hη : eta q ≠ 0) :
    F.hecke * ((M.G m : B) * M.L m) =
      F.hecke * ((M.L (m + 1) : B) * M.G m - eta q • (M.L (m + 1) : B)) := by
  rw [M.G_mul_L hη, mul_add, mul_smul_comm, F.hecke_mul_of_mem (M.mul_mem_sandwich hx
    (M.L_inv_mem_of_lt (by omega)) (M.E_mem_sandwich m)), smul_zero, add_zero]

end IdealFrame

end MarkovModel

end BMW
