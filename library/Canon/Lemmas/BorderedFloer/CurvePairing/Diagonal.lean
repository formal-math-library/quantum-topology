/-
The diagonal values of morphisms of arc systems as compatible families on runs.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.ArcSystem
import Canon.Lemmas.BorderedFloer.CurvePairing.Runs

/-!
# Diagonal values and runs

Two crossings with one idempotent are followed along both systems as long as the arcs stay
together.  A diagonal value has no class in the squares exactly when it is transported along such
runs and vanishes where a run ends in a class.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.across`: the other end of the arc at an end.
* `BorderedFloer.CurvePairing.ArcSystem.runSystem`: the runs of two arc systems.
* `BorderedFloer.CurvePairing.ArcSystem.diagonalKernelEquiv`: the values without class.
-/

namespace BorderedFloer.CurvePairing

/-- The coefficient with which a slot with equal sides reaches the class of its pair of arcs. -/
def classCoeff (S : Slot → Bool) (σ : Slot) : ZMod 2 :=
  ∑ τ, slotProj S τ * slotStep τ σ

/-- The slots present for two arcs between given sides. -/
def sidePattern (a b c e : Fin 4) (σ : Slot) : Bool :=
  decide ((if σ.1 then b else a) < (if σ.2 then e else c))

/-- The two sides of a slot are equal. -/
def HasEqualSides (a b c e : Fin 4) (σ : Slot) : Prop :=
  (if σ.1 then b else a) = (if σ.2 then e else c)

instance (a b c e : Fin 4) (σ : Slot) : Decidable (HasEqualSides a b c e σ) := by
  unfold HasEqualSides
  infer_instance

/-- The slot of the other ends. -/
def oppositeSlot (σ : Slot) : Slot :=
  (!σ.1, !σ.2)

set_option synthInstance.maxSize 1000 in
/-- When both ends of two arcs have equal sides, these slots carry the class. -/
theorem equalSides_shared : ∀ a b c e : Fin 4, a < b → c < e → ∀ σ,
    HasEqualSides a b c e σ → HasEqualSides a b c e (oppositeSlot σ) →
    HasClass (sidePattern a b c e) ∧ classCoeff (sidePattern a b c e) σ = 1 ∧
      ∀ τ, HasEqualSides a b c e τ → τ = σ ∨ τ = oppositeSlot σ := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- When only one end of two arcs has equal sides, its coefficient decides the class. -/
theorem equalSides_single : ∀ a b c e : Fin 4, a < b → c < e → ∀ σ,
    HasEqualSides a b c e σ → ¬ HasEqualSides a b c e (oppositeSlot σ) →
    (HasClass (sidePattern a b c e) ↔ classCoeff (sidePattern a b c e) σ = 1) ∧
      ∀ τ, HasEqualSides a b c e τ → τ = σ := by
  decide +kernel

namespace ArcSystem

open CurveClassification

variable {n n' : ℕ} (B : ArcSystem n) (B' : ArcSystem n')

/-- The other end of the arc at an end. -/
def across (z : B.Pos × Bool) : B.Pos × Bool :=
  B.endpoint ((B.endpoint.symm z).1, !(B.endpoint.symm z).2)

/-- The other end of the other end. -/
theorem across_across (z : B.Pos × Bool) : B.across (B.across z) = z := by
  simp [across]

/-- The other end is of the other kind. -/
theorem across_snd (z : B.Pos × Bool) : (B.across z).2 = !z.2 := by
  rw [across, B.endpoint_snd, Equiv.apply_symm_apply]

/-- The other end of an end of a given kind. -/
theorem across_mk (i : B.Pos) (b : Bool) : B.across (i, b) = ((B.across (i, b)).1, !b) :=
  Prod.ext rfl (B.across_snd (i, b))

/-- The points at which the runs live: two crossings and a direction along the second. -/
abbrev Point : Type := B.Pos × B'.Pos × Bool

/-- One step forward along both systems. -/
def shift : Equiv.Perm (B.Point B') where
  toFun x := ((B.across (x.1, true)).1, (B'.across (x.2.1, x.2.2)).1, x.2.2)
  invFun x := ((B.across (x.1, false)).1, (B'.across (x.2.1, !x.2.2)).1, x.2.2)
  left_inv x := by
    obtain ⟨i, j, b⟩ := x
    have h₁ : B.across ((B.across (i, true)).1, false) = (i, true) := by
      rw [show ((B.across (i, true)).1, false) = B.across (i, true) from (B.across_mk i true).symm,
        across_across]
    have h₂ : B'.across ((B'.across (j, b)).1, !b) = (j, b) := by
      rw [← B'.across_mk j b, across_across]
    simp [h₁, h₂]
  right_inv x := by
    obtain ⟨i, j, b⟩ := x
    have h₁ : B.across ((B.across (i, false)).1, true) = (i, false) := by
      rw [show ((B.across (i, false)).1, true) = B.across (i, false) from
        (B.across_mk i false).symm, across_across]
    have h₂ : B'.across ((B'.across (j, !b)).1, b) = (j, !b) := by
      rw [show ((B'.across (j, !b)).1, b) = B'.across (j, !b) from
        ((B'.across_mk j (!b)).trans (by rw [Bool.not_not])).symm, across_across]
    simp [h₁, h₂]

/-- The two crossings leave through the same side. -/
def Matched (x : B.Point B') : Prop :=
  B.side (x.1, true) = B'.side (x.2.1, x.2.2)

/-- The pair of arcs at two ends. -/
def pairAt (z : B.Pos × Bool) (z' : B'.Pos × Bool) : B.Arc × B'.Arc :=
  ((B.endpoint.symm z).1, (B'.endpoint.symm z').1)

/-- The slot of two ends in their pair of arcs. -/
def slotAt (z : B.Pos × Bool) (z' : B'.Pos × Bool) : Slot :=
  ((B.endpoint.symm z).2, (B'.endpoint.symm z').2)

/-- The slot of two ends has equal sides. -/
def IsEqualAt (P : B.Arc × B'.Arc) (σ : Slot) : Prop :=
  B.side (B.endpoint (P.1, σ.1)) = B'.side (B'.endpoint (P.2, σ.2))

/-- The sides of a slot. -/
theorem isEqualAt_iff (P : B.Arc × B'.Arc) (σ : Slot) :
    B.IsEqualAt B' P σ ↔ HasEqualSides (B.side (B.endpoint (P.1, false)))
      (B.side (B.endpoint (P.1, true))) (B'.side (B'.endpoint (P.2, false)))
      (B'.side (B'.endpoint (P.2, true))) σ := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> rfl

/-- The pattern of a pair is the one of its four sides. -/
theorem pattern_eq (P : B.Arc × B'.Arc) :
    B.pattern B' P = sidePattern (B.side (B.endpoint (P.1, false)))
      (B.side (B.endpoint (P.1, true))) (B'.side (B'.endpoint (P.2, false)))
      (B'.side (B'.endpoint (P.2, true))) :=
  funext fun σ => by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl

/-- The coefficient of a slot of a pair in its class. -/
def coeffAt (P : B.Arc × B'.Arc) (σ : Slot) : ZMod 2 :=
  classCoeff (B.pattern B' P) σ

/-- Both slots of a pair with equal sides carry the class. -/
theorem shared_spec {P : B.Arc × B'.Arc} {σ : Slot} (h : B.IsEqualAt B' P σ)
    (h' : B.IsEqualAt B' P (oppositeSlot σ)) :
    HasClass (B.pattern B' P) ∧ B.coeffAt B' P σ = 1 ∧
      ∀ τ, B.IsEqualAt B' P τ → τ = σ ∨ τ = oppositeSlot σ := by
  rw [coeffAt, pattern_eq]
  simp only [isEqualAt_iff] at h h' ⊢
  exact equalSides_shared _ _ _ _ (B.side_lt _) (B'.side_lt _) σ h h'

/-- A single slot with equal sides decides the class. -/
theorem single_spec {P : B.Arc × B'.Arc} {σ : Slot} (h : B.IsEqualAt B' P σ)
    (h' : ¬ B.IsEqualAt B' P (oppositeSlot σ)) :
    (HasClass (B.pattern B' P) ↔ B.coeffAt B' P σ = 1) ∧
      ∀ τ, B.IsEqualAt B' P τ → τ = σ := by
  rw [coeffAt, pattern_eq]
  simp only [isEqualAt_iff] at h h' ⊢
  exact equalSides_single _ _ _ _ (B.side_lt _) (B'.side_lt _) σ h h'

/-- The pair and slot of two ends give back the ends. -/
theorem endpoint_pairAt (z : B.Pos × Bool) (z' : B'.Pos × Bool) :
    B.endpoint ((B.pairAt B' z z').1, (B.slotAt B' z z').1) = z ∧
      B'.endpoint ((B.pairAt B' z z').2, (B.slotAt B' z z').2) = z' :=
  ⟨B.endpoint.apply_symm_apply z, B'.endpoint.apply_symm_apply z'⟩

/-- The slot of two ends has equal sides when the ends have. -/
theorem isEqualAt_pairAt (z : B.Pos × Bool) (z' : B'.Pos × Bool) :
    B.IsEqualAt B' (B.pairAt B' z z') (B.slotAt B' z z') ↔ B.side z = B'.side z' := by
  rw [IsEqualAt, (B.endpoint_pairAt B' z z').1, (B.endpoint_pairAt B' z z').2]

/-- The opposite slot is the one of the two other ends. -/
theorem isEqualAt_opposite (z : B.Pos × Bool) (z' : B'.Pos × Bool) :
    B.IsEqualAt B' (B.pairAt B' z z') (oppositeSlot (B.slotAt B' z z')) ↔
      B.side (B.across z) = B'.side (B'.across z') :=
  Iff.rfl

/-- A side and its opposite. -/
theorem side_add_two_inj {a b : Fin 4} : a + 2 = b + 2 ↔ a = b :=
  add_left_inj 2

/-- The step of a point is matched when the arcs stay together. -/
theorem matched_shift_iff (x : B.Point B') :
    B.Matched B' (B.shift B' x) ↔
      B.side (B.across (x.1, true)) = B'.side (B'.across (x.2.1, x.2.2)) := by
  obtain ⟨i, j, b⟩ := x
  show B.side ((B.across (i, true)).1, true) = B'.side ((B'.across (j, b)).1, b) ↔ _
  conv_rhs => rw [B.across_mk, B'.across_mk]
  rw [show true = !false from rfl, B.side_not, Bool.not_false,
    show B'.side ((B'.across (j, b)).1, b) = B'.side ((B'.across (j, b)).1, !b) + 2 by
      rw [← B'.side_not, Bool.not_not]]
  exact side_add_two_inj

/-- The step back of a point is matched when the arcs behind stay together. -/
theorem matched_shift_symm_iff (x : B.Point B') :
    B.Matched B' ((B.shift B').symm x) ↔
      B.side (B.across (x.1, false)) = B'.side (B'.across (x.2.1, !x.2.2)) := by
  obtain ⟨i, j, b⟩ := x
  show B.side ((B.across (i, false)).1, true) = B'.side ((B'.across (j, !b)).1, b) ↔ _
  conv_rhs => rw [B.across_mk, B'.across_mk, Bool.not_not]
  rfl

/-- A matched point behind has equal sides. -/
theorem matched_iff_behind (x : B.Point B') :
    B.Matched B' x ↔ B.side (x.1, false) = B'.side (x.2.1, !x.2.2) := by
  have e₁ : B.side (x.1, true) = B.side (x.1, false) + 2 := B.side_not x.1 false
  have e₂ : B'.side (x.2.1, x.2.2) = B'.side (x.2.1, !x.2.2) + 2 := by
    rw [← B'.side_not, Bool.not_not]
  rw [Matched, e₁, e₂, side_add_two_inj]

/-- The crossings of a matched point have one idempotent. -/
theorem idem_eq_of_matched {x : B.Point B'} (h : B.Matched B' x) :
    B.idem x.1 = B'.idem x.2.1 := by
  rw [← B.sideIdem_side x.1 true, h, B'.sideIdem_side]

/-- Equal sides determine the direction. -/
theorem eq_of_matched {i : B.Pos} {j : B'.Pos} {b b' : Bool} (h : B.Matched B' (i, j, b))
    (h' : B.Matched B' (i, j, b')) : b = b' :=
  B'.eq_of_side_eq (h.symm.trans h')

/-- Moving to the lower ends, as a linear equivalence. -/
def toLowerEquiv (e : B.Arc × Bool) (e' : B'.Arc × Bool) :
    Value n n' ≃ₗ[ZMod 2] Value n n' where
  toFun := B.toLower B' e e'
  map_add' u v := by simp [toLower, Matrix.mul_add, Matrix.add_mul]
  map_smul' r u := by simp [toLower, Matrix.mul_smul, Matrix.smul_mul]
  invFun := B.fromLower B' e e'
  left_inv u := B.fromLower_toLower B' e e' u
  right_inv u := B.toLower_fromLower B' e e' u

/-- The runs of two arc systems. -/
def runSystem : RunSystem (ZMod 2) (B.Point B') (Value n n') where
  step := B.shift B'
  matched := B.Matched B'
  transport x :=
    (B.toLowerEquiv B' (B.endpoint.symm (x.1, true)) (B'.endpoint.symm (x.2.1, x.2.2))).trans
      (B.toLowerEquiv B' (B.endpoint.symm (B.across (x.1, true)))
        (B'.endpoint.symm (B'.across (x.2.1, x.2.2)))).symm
  zeroStart x := B.coeffAt B' (B.pairAt B' (x.1, false) (x.2.1, !x.2.2))
    (B.slotAt B' (x.1, false) (x.2.1, !x.2.2)) = 1
  zeroEnd x := B.coeffAt B' (B.pairAt B' (x.1, true) (x.2.1, x.2.2))
    (B.slotAt B' (x.1, true) (x.2.1, x.2.2)) = 1

/-- The map from the diagonal values to the classes. -/
def classMap : (B.PairPoint B' → Value n n') →ₗ[ZMod 2]
    (ClassPair (B.pattern B') → Value n n') :=
  (squareProj (Value n n') (B.pattern B')).comp (diagonalMap B B')

/-- The class of diagonal values is the combination of the slots with equal sides. -/
theorem classMap_apply (v : B.PairPoint B' → Value n n') (P : ClassPair (B.pattern B')) :
    B.classMap B' v P = ∑ σ, B.coeffAt B' P.1 σ • equalPart B B' v P.1 σ := by
  simp only [classMap, diagonalMap, LinearMap.comp_apply, squareProj_apply, coeffAt, classCoeff,
    Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.smul_sum]
  by_cases hτ : B.pattern B' P.1 τ = true
  · refine congrArg _ ?_
    exact dif_pos hτ
  · have h0 : slotProj (B.pattern B' P.1) τ = 0 :=
      not_not.1 fun h => hτ ((slot_support _ (B.isPattern_pattern B' P.1)).2.1 τ h)
    rw [h0, zero_smul, zero_smul]

/-- The diagonal value at two ends with equal sides. -/
theorem equalPart_pairAt (v : B.PairPoint B' → Value n n') {z : B.Pos × Bool} {z' : B'.Pos × Bool}
    (h : B.side z = B'.side z') :
    equalPart B B' v (B.pairAt B' z z') (B.slotAt B' z z') =
      B.toLower B' (B.endpoint.symm z) (B'.endpoint.symm z')
        (v ⟨(z.1, z'.1), by
          rw [← B.sideIdem_side z.1 z.2, h]; exact B'.sideIdem_side z'.1 z'.2⟩) := by
  rw [equalPart_of_eq v ((B.isEqualAt_pairAt B' z z').2 h)]
  have h₁ := (B.endpoint_pairAt B' z z').1
  have h₂ := (B.endpoint_pairAt B' z z').2
  refine congrArg (B.toLower B' _ _) (congrArg v (Subtype.ext (Prod.ext ?_ ?_)))
  · show (B.endpoint _).1 = z.1
    rw [h₁]
  · show (B'.endpoint _).1 = z'.1
    rw [h₂]

open Classical in
/-- The family on points of diagonal values. -/
noncomputable def onPoints :
    (B.PairPoint B' → Value n n') →ₗ[ZMod 2] (B.Point B' → Value n n') where
  toFun v x := if h : B.Matched B' x then v ⟨(x.1, x.2.1), B.idem_eq_of_matched B' h⟩ else 0
  map_add' v w := by ext1 x; by_cases h : B.Matched B' x <;> simp [h]
  map_smul' r v := by ext1 x; by_cases h : B.Matched B' x <;> simp [h]

/-- The value of the family at a matched point. -/
theorem onPoints_of_matched (v : B.PairPoint B' → Value n n') {x : B.Point B'}
    (h : B.Matched B' x) :
    B.onPoints B' v x = v ⟨(x.1, x.2.1), B.idem_eq_of_matched B' h⟩ := dif_pos h

/-- The direction in which a pair with one idempotent is matched. -/
theorem exists_matched (x : B.PairPoint B') : ∃ b, B.Matched B' (x.1.1, x.1.2, b) :=
  ⟨_, (B'.side_endWith ((x.2.symm).trans (B.sideIdem_side x.1.1 true).symm)).symm⟩

open Classical in
/-- The diagonal values of a family on points. -/
noncomputable def ofPoints :
    (B.Point B' → Value n n') →ₗ[ZMod 2] (B.PairPoint B' → Value n n') :=
  LinearMap.funLeft (ZMod 2) (Value n n') fun x =>
    (x.1.1, x.1.2, (B.exists_matched B' x).choose)

/-- Diagonal values are determined by their family on points. -/
theorem ofPoints_onPoints (v : B.PairPoint B' → Value n n') :
    B.ofPoints B' (B.onPoints B' v) = v :=
  funext fun x => dif_pos (B.exists_matched B' x).choose_spec

/-- Families on matched points come from diagonal values. -/
theorem onPoints_ofPoints (f : B.Point B' → Value n n')
    (hf : ∀ x, ¬ B.Matched B' x → f x = 0) : B.onPoints B' (B.ofPoints B' f) = f := by
  classical
  funext x
  by_cases h : B.Matched B' x
  · refine (dif_pos h).trans ?_
    obtain ⟨i, j, b⟩ := x
    show f (i, j, _) = _
    exact congrArg (fun c => f (i, j, c)) (B.eq_of_matched B'
      (B.exists_matched B' ⟨(i, j), B.idem_eq_of_matched B' h⟩).choose_spec h)
  · exact (dif_neg h).trans (hf x h).symm

/-- A value on a matched point, read as the diagonal value of its ends. -/
theorem equalPart_of_matched (v : B.PairPoint B' → Value n n') {x : B.Point B'}
    (h : B.Matched B' x) :
    equalPart B B' v (B.pairAt B' (x.1, true) (x.2.1, x.2.2))
        (B.slotAt B' (x.1, true) (x.2.1, x.2.2)) =
      B.toLower B' (B.endpoint.symm (x.1, true)) (B'.endpoint.symm (x.2.1, x.2.2))
        (B.onPoints B' v x) := by
  rw [B.equalPart_pairAt B' v h]
  exact congrArg (B.toLower B' _ _) (B.onPoints_of_matched B' v h).symm

/-- A value on a matched point, read at its ends behind. -/
theorem equalPart_of_matched_behind (v : B.PairPoint B' → Value n n') {x : B.Point B'}
    (h : B.Matched B' x) :
    equalPart B B' v (B.pairAt B' (x.1, false) (x.2.1, !x.2.2))
        (B.slotAt B' (x.1, false) (x.2.1, !x.2.2)) =
      B.toLower B' (B.endpoint.symm (x.1, false)) (B'.endpoint.symm (x.2.1, !x.2.2))
        (B.onPoints B' v x) := by
  rw [B.equalPart_pairAt B' v ((B.matched_iff_behind B' x).1 h)]
  exact congrArg (B.toLower B' _ _) (B.onPoints_of_matched B' v h).symm

/-- The values at the ends where the arcs leave together. -/
theorem equalPart_opposite (v : B.PairPoint B' → Value n n') {x : B.Point B'}
    (h' : B.Matched B' (B.shift B' x)) :
    equalPart B B' v (B.pairAt B' (x.1, true) (x.2.1, x.2.2))
        (oppositeSlot (B.slotAt B' (x.1, true) (x.2.1, x.2.2))) =
      B.toLower B' (B.endpoint.symm (B.across (x.1, true)))
        (B'.endpoint.symm (B'.across (x.2.1, x.2.2))) (B.onPoints B' v (B.shift B' x)) := by
  have hs := (B.matched_shift_iff B' x).1 h'
  have key := B.equalPart_pairAt B' v hs
  have hP : B.pairAt B' (B.across (x.1, true)) (B'.across (x.2.1, x.2.2)) =
      B.pairAt B' (x.1, true) (x.2.1, x.2.2) := by simp [pairAt, across]
  have hσ : B.slotAt B' (B.across (x.1, true)) (B'.across (x.2.1, x.2.2)) =
      oppositeSlot (B.slotAt B' (x.1, true) (x.2.1, x.2.2)) := by
    simp [slotAt, across, oppositeSlot]
  rw [hP, hσ] at key
  rw [key]
  refine congrArg (B.toLower B' _ _) ?_
  exact (B.onPoints_of_matched B' v h').symm

/-- Twice a value is zero. -/
theorem add_eq_zero_iff_eq {u w : Value n n'} : u + w = 0 ↔ u = w :=
  ⟨fun h => Matrix.ext fun a b => by
      have := congrFun (congrFun h a) b
      simp only [Matrix.add_apply, Matrix.zero_apply] at this
      exact CharTwo.add_eq_zero.1 this,
    fun h => h ▸ Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _⟩

/-- Diagonal values have no class exactly when their family is compatible along the runs. -/
theorem classMap_eq_zero_iff (v : B.PairPoint B' → Value n n') :
    B.classMap B' v = 0 ↔ B.onPoints B' v ∈ (B.runSystem B').compatible := by
  classical
  constructor
  · intro hv x
    have hcl : ∀ P, HasClass (B.pattern B' P) →
        ∑ σ, B.coeffAt B' P σ • equalPart B B' v P σ = 0 := fun P hP =>
      (B.classMap_apply B' v ⟨P, hP⟩).symm.trans (congrFun hv _)
    refine ⟨fun h => dif_neg h, fun h h' => ?_, fun h h' hz => ?_, fun h h' hz => ?_⟩
    · change B.Matched B' x at h
      change B.Matched B' (B.shift B' x) at h'
      set z := (x.1, true)
      set z' := (x.2.1, x.2.2)
      set σ := B.slotAt B' z z'
      have hσ := (B.isEqualAt_pairAt B' z z').2 h
      have hσ' := (B.isEqualAt_opposite B' z z').2 ((B.matched_shift_iff B' x).1 h')
      obtain ⟨hc, h1, honly⟩ := B.shared_spec B' hσ hσ'
      have h1' : B.coeffAt B' (B.pairAt B' z z') (oppositeSlot σ) = 1 :=
        (B.shared_spec B' hσ' (by rwa [show oppositeSlot (oppositeSlot σ) = σ by
          simp [oppositeSlot]])).2.1
      have hsum := hcl _ hc
      have hne : σ ≠ oppositeSlot σ := fun e => by
        have := congrArg Prod.fst e
        simp [oppositeSlot] at this
      rw [Fintype.sum_eq_add σ (oppositeSlot σ) hne fun τ hτ => by
          rw [equalPart_of_ne v fun e => hτ.1 ((honly τ e).resolve_right hτ.2), smul_zero],
        h1, h1', one_smul, one_smul, B.equalPart_of_matched B' v h,
        B.equalPart_opposite B' v h', add_eq_zero_iff_eq] at hsum
      show _ = ((B.toLowerEquiv B' _ _).trans (B.toLowerEquiv B' _ _).symm) _
      rw [LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
      exact hsum.symm
    · change B.Matched B' x at h
      have hσ := (B.isEqualAt_pairAt B' _ _).2 ((B.matched_iff_behind B' x).1 h)
      obtain ⟨hiff, honly⟩ := B.single_spec B' hσ fun e =>
        h' ((B.matched_shift_symm_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have hsum := hcl _ (hiff.2 hz)
      rw [Fintype.sum_eq_single _ fun τ hτ => by
          rw [equalPart_of_ne v fun e => hτ (honly τ e), smul_zero],
        show B.coeffAt B' _ _ = 1 from hz, one_smul, B.equalPart_of_matched_behind B' v h]
        at hsum
      exact (B.toLowerEquiv B' _ _).map_eq_zero_iff.1 hsum
    · change B.Matched B' x at h
      have hσ := (B.isEqualAt_pairAt B' _ _).2 h
      obtain ⟨hiff, honly⟩ := B.single_spec B' hσ fun e =>
        h' ((B.matched_shift_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have hsum := hcl _ (hiff.2 hz)
      rw [Fintype.sum_eq_single _ fun τ hτ => by
          rw [equalPart_of_ne v fun e => hτ (honly τ e), smul_zero],
        show B.coeffAt B' _ _ = 1 from hz, one_smul, B.equalPart_of_matched B' v h] at hsum
      exact (B.toLowerEquiv B' _ _).map_eq_zero_iff.1 hsum
  · intro hf
    funext P
    rw [classMap_apply, Pi.zero_apply]
    obtain ⟨P, hP⟩ := P
    by_cases hex : ∃ σ, B.IsEqualAt B' P σ
    swap
    · refine Finset.sum_eq_zero fun σ _ => ?_
      rw [equalPart_of_ne v fun e => hex ⟨σ, e⟩, smul_zero]
    obtain ⟨σ, hσ⟩ := hex
    by_cases hσ' : B.IsEqualAt B' P (oppositeSlot σ)
    · -- shared: read it from the end of the first kind
      wlog hsnd : (B.endpoint (P.1, σ.1)).2 = true generalizing σ
      · exact this (oppositeSlot σ) hσ'
          (by rwa [show oppositeSlot (oppositeSlot σ) = σ by simp [oppositeSlot]])
          (by simpa [oppositeSlot, B.endpoint_snd] using hsnd)
      let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
        (B'.endpoint (P.2, σ.2)).2)
      have hz : ((x.1, true) : B.Pos × Bool) = B.endpoint (P.1, σ.1) := Prod.ext rfl hsnd.symm
      have hPeq : B.pairAt B' (x.1, true) (x.2.1, x.2.2) = P ∧
          B.slotAt B' (x.1, true) (x.2.1, x.2.2) = σ := by
        rw [hz]; simp [x, pairAt, slotAt]
      have hx : B.Matched B' x := by
        show B.side (x.1, true) = _
        rw [hz]; exact hσ
      have hx' : B.Matched B' (B.shift B' x) := by
        refine (B.matched_shift_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 ?_)
        rwa [hPeq.1, hPeq.2]
      obtain ⟨-, h1, honly⟩ := B.shared_spec B' hσ hσ'
      have h1' : B.coeffAt B' P (oppositeSlot σ) = 1 :=
        (B.shared_spec B' hσ' (by rwa [show oppositeSlot (oppositeSlot σ) = σ by
          simp [oppositeSlot]])).2.1
      have hne : σ ≠ oppositeSlot σ := fun e => by
        have := congrArg Prod.fst e
        simp [oppositeSlot] at this
      rw [Fintype.sum_eq_add σ (oppositeSlot σ) hne fun τ hτ => by
          rw [equalPart_of_ne v fun e => hτ.1 ((honly τ e).resolve_right hτ.2), smul_zero],
        h1, h1', one_smul, one_smul, add_eq_zero_iff_eq]
      have e₁ := B.equalPart_of_matched B' v hx
      have e₂ := B.equalPart_opposite B' v hx'
      rw [hPeq.1, hPeq.2] at e₁ e₂
      rw [e₁, e₂]
      have hstep : B.onPoints B' v (B.shift B' x) =
          (B.runSystem B').transport x (B.onPoints B' v x) := (hf x).2.1 hx hx'
      rw [hstep]
      exact ((B.toLowerEquiv B' _ _).apply_symm_apply _).symm
    · obtain ⟨hiff, honly⟩ := B.single_spec B' hσ hσ'
      rw [Fintype.sum_eq_single σ fun τ hτ => by
          rw [equalPart_of_ne v fun e => hτ (honly τ e), smul_zero]]
      by_cases hsnd : (B.endpoint (P.1, σ.1)).2 = true
      · let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
          (B'.endpoint (P.2, σ.2)).2)
        have hz : ((x.1, true) : B.Pos × Bool) = B.endpoint (P.1, σ.1) := Prod.ext rfl hsnd.symm
        have hPeq : B.pairAt B' (x.1, true) (x.2.1, x.2.2) = P ∧
            B.slotAt B' (x.1, true) (x.2.1, x.2.2) = σ := by
          rw [hz]; simp [x, pairAt, slotAt]
        have hx : B.Matched B' x := by
          show B.side (x.1, true) = _
          rw [hz]; exact hσ
        have e₁ := B.equalPart_of_matched B' v hx
        rw [hPeq.1, hPeq.2] at e₁
        have hend : B.onPoints B' v x = 0 := (hf x).2.2.2 hx (fun h => hσ' (by
          have := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_iff B' x).1 h)
          rwa [hPeq.1, hPeq.2] at this)) (by
            show B.coeffAt B' _ _ = 1
            rw [hPeq.1, hPeq.2]
            exact hiff.1 hP)
        rw [e₁, hend]
        simp [toLower]
      · let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
          !(B'.endpoint (P.2, σ.2)).2)
        have hz : ((x.1, false) : B.Pos × Bool) = B.endpoint (P.1, σ.1) :=
          Prod.ext rfl (by simpa using hsnd)
        have hz' : ((x.2.1, !x.2.2) : B'.Pos × Bool) = B'.endpoint (P.2, σ.2) :=
          Prod.ext rfl (Bool.not_not _)
        have hPeq : B.pairAt B' (x.1, false) (x.2.1, !x.2.2) = P ∧
            B.slotAt B' (x.1, false) (x.2.1, !x.2.2) = σ := by
          rw [hz, hz']; simp [pairAt, slotAt]
        have hx : B.Matched B' x := (B.matched_iff_behind B' x).2 (by rw [hz, hz']; exact hσ)
        have e₁ := B.equalPart_of_matched_behind B' v hx
        rw [hPeq.1, hPeq.2] at e₁
        have hend : B.onPoints B' v x = 0 := (hf x).2.2.1 hx (fun h => hσ' (by
          have := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_symm_iff B' x).1 h)
          rwa [hPeq.1, hPeq.2] at this)) (by
            show B.coeffAt B' _ _ = 1
            rw [hPeq.1, hPeq.2]
            exact hiff.1 hP)
        rw [e₁, hend]
        simp [toLower]

/-- The diagonal values without class are the compatible families of the runs. -/
noncomputable def diagonalKernelEquiv :
    LinearMap.ker (B.classMap B') ≃ₗ[ZMod 2] (B.runSystem B').compatible where
  toFun v := ⟨B.onPoints B' v.1, (B.classMap_eq_zero_iff B' v.1).1 v.2⟩
  map_add' u w := Subtype.ext (map_add _ _ _)
  map_smul' r u := Subtype.ext (map_smul _ _ _)
  invFun f := ⟨B.ofPoints B' f.1, (B.classMap_eq_zero_iff B' _).2 (by
    rw [B.onPoints_ofPoints B' f.1 fun x hx => (f.2 x).1 hx]
    exact f.2)⟩
  left_inv v := Subtype.ext (B.ofPoints_onPoints B' v.1)
  right_inv f := Subtype.ext (B.onPoints_ofPoints B' f.1 fun x hx => (f.2 x).1 hx)

end ArcSystem

end BorderedFloer.CurvePairing
