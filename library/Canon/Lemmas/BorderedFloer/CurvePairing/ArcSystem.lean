/-
Loops of arcs with one local system and the coordinates of their morphisms.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.MorphismComplex
import Canon.Lemmas.BorderedFloer.CurvePairing.Squares
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Arc systems

An arc system is a set of crossings with two ends on opposite sides, joined by arcs from a lower to
a higher side that carry invertible matrices.  A morphism between the type D structures of two
systems is the same as its diagonal values at pairs of crossings and its values at the places of
the pairs of arcs, moved along the arcs to their lower ends.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem`: the data.
* `BorderedFloer.CurvePairing.ArcSystem.morphismCoords`: the coordinates of morphisms.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification

/-- Crossings, their ends on opposite sides and arcs between the ends, each with an invertible
matrix of size `n`. -/
structure ArcSystem (n : ℕ) where
  /-- The crossings. -/
  Pos : Type
  [fintypePos : Fintype Pos]
  [decidableEqPos : DecidableEq Pos]
  /-- The arcs. -/
  Arc : Type
  [fintypeArc : Fintype Arc]
  [decidableEqArc : DecidableEq Arc]
  /-- The two ends of an arc, the lower one first, as ends of crossings. -/
  endpoint : Arc × Bool ≃ Pos × Bool
  /-- An arc joins a first end to a second end. -/
  endpoint_snd : ∀ p x, (endpoint (p, !x)).2 = !(endpoint (p, x)).2
  /-- The side of an end. -/
  side : Pos × Bool → Fin 4
  /-- The ends of a crossing are on opposite sides. -/
  side_not : ∀ i b, side (i, !b) = side (i, b) + 2
  /-- The arcs run upwards. -/
  side_lt : ∀ p, side (endpoint (p, false)) < side (endpoint (p, true))
  /-- The matrix along an arc, upwards. -/
  link : Arc → GL (Fin n) (ZMod 2)

namespace ArcSystem

variable {n n' : ℕ} (B : ArcSystem n) (B' : ArcSystem n')

instance : Fintype B.Pos := B.fintypePos

instance : DecidableEq B.Pos := B.decidableEqPos

instance : Fintype B.Arc := B.fintypeArc

instance : DecidableEq B.Arc := B.decidableEqArc

/-- The idempotent of a crossing. -/
def idem (i : B.Pos) : ZMod 2 :=
  sideIdem (B.side (i, false))

/-- Each end of a crossing has the parity of its idempotent. -/
theorem sideIdem_side (i : B.Pos) (b : Bool) : sideIdem (B.side (i, b)) = B.idem i := by
  cases b
  · rfl
  · rw [idem, show true = !false from rfl, B.side_not, sideIdem_add_two]

/-- Two ends of one crossing on one side are equal. -/
theorem eq_of_side_eq {i : B.Pos} {b b' : Bool} (h : B.side (i, b) = B.side (i, b')) : b = b' := by
  by_contra hne
  have hb : b = !b' := by revert hne; cases b <;> cases b' <;> decide
  rw [hb, B.side_not] at h
  revert h
  generalize B.side (i, b') = s
  revert s; decide

/-- A type D structure on the strands is the one of the arc system. -/
def IsDefined (N : TypeD (B.Pos × Fin n)) : Prop :=
  (∀ z, N.idem z = B.idem z.1) ∧ ∀ z w s t, (N.δ z w).1 s t = ∑ p,
    if z.1 = (B.endpoint (p, false)).1 ∧ s = B.side (B.endpoint (p, false)) ∧
        w.1 = (B.endpoint (p, true)).1 ∧ t = B.side (B.endpoint (p, true)) then
      (B.link p).1 z.2 w.2 else 0

/-- The matrix that moves an end to the lower end of its arc. -/
def gauge (e : B.Arc × Bool) : GL (Fin n) (ZMod 2) :=
  if e.2 then B.link e.1 else 1

/-- The end of a crossing with a given side of the right parity. -/
def endWith (i : B.Pos) (k : Fin 4) : B.Pos × Bool :=
  (i, decide (k ≠ B.side (i, false)))

/-- The chosen end has the given side. -/
theorem side_endWith {i : B.Pos} {k : Fin 4} (h : B.idem i = sideIdem k) :
    B.side (B.endWith i k) = k := by
  by_cases hk : k = B.side (i, false)
  · simp [endWith, ← hk]
  · rw [endWith, decide_eq_true hk, show true = !false from rfl, B.side_not]
    have key : ∀ a b : Fin 4, sideIdem a = sideIdem b → b ≠ a → a + 2 = b := by decide
    exact key _ _ h hk

/-- The chosen end of an end is that end. -/
theorem endWith_side (z : B.Pos × Bool) : B.endWith z.1 (B.side z) = z :=
  Prod.ext rfl (B.eq_of_side_eq (B.side_endWith (B.sideIdem_side z.1 z.2).symm))

/-- The pairs of crossings with one idempotent. -/
abbrev PairPoint : Type := {x : B.Pos × B'.Pos // B.idem x.1 = B'.idem x.2}

/-- The pattern of present slots of a pair of arcs. -/
def pattern (P : B.Arc × B'.Arc) (σ : Slot) : Bool :=
  decide (B.side (B.endpoint (P.1, σ.1)) < B'.side (B'.endpoint (P.2, σ.2)))

/-- The presence of slots is a pattern. -/
theorem isPattern_pattern (P : B.Arc × B'.Arc) : IsPattern (B.pattern B' P) := by
  have h := B.side_lt P.1
  have h' := B'.side_lt P.2
  simp only [IsPattern, pattern, decide_eq_true_eq]
  omega

/-- The values of morphisms at a pair of ends. -/
abbrev Value (n n' : ℕ) : Type := Matrix (Fin n) (Fin n') (ZMod 2)

/-- The coordinates of morphisms. -/
abbrev Coords : Type :=
  (B.PairPoint B' → Value n n') × (Place (B.pattern B') → Value n n')

/-- A value moved to the lower ends of two arcs. -/
def toLower (e : B.Arc × Bool) (e' : B'.Arc × Bool) (u : Value n n') : Value n n' :=
  (B.gauge e).1 * u * ((B'.gauge e')⁻¹).1

/-- A value moved back from the lower ends of two arcs. -/
def fromLower (e : B.Arc × Bool) (e' : B'.Arc × Bool) (u : Value n n') : Value n n' :=
  ((B.gauge e)⁻¹).1 * u * (B'.gauge e').1

/-- Moving to the lower ends and back. -/
theorem fromLower_toLower (e : B.Arc × Bool) (e' : B'.Arc × Bool) (u : Value n n') :
    B.fromLower B' e e' (B.toLower B' e e' u) = u := by
  simp only [fromLower, toLower, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- Moving back and to the lower ends again. -/
theorem toLower_fromLower (e : B.Arc × Bool) (e' : B'.Arc × Bool) (u : Value n n') :
    B.toLower B' e e' (B.fromLower B' e e' u) = u := by
  simp only [fromLower, toLower, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

variable {B B'} {N : TypeD (B.Pos × Fin n)} {N' : TypeD (B'.Pos × Fin n')}

/-- The values of a matrix at two ends. -/
def block (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra) (z : B.Pos × Bool)
    (z' : B'.Pos × Bool) : Value n n' :=
  Matrix.of fun a b => (f (z.1, a) (z'.1, b)).1 (B.side z) (B'.side z')

/-- A value below the diagonal vanishes. -/
theorem block_eq_zero_of_lt (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra)
    {z : B.Pos × Bool} {z' : B'.Pos × Bool} (h : B'.side z' < B.side z) : block f z z' = 0 :=
  Matrix.ext fun a b => (f (z.1, a) (z'.1, b)).2.1 _ _ h

/-- A diagonal value does not depend on which of the two sides it is read at. -/
theorem block_eq_diag (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra)
    {z : B.Pos × Bool} {z' : B'.Pos × Bool} (h : B.side z = B'.side z') (a : Fin n) (b : Fin n') :
    block f z z' a b =
      (f (z.1, a) (z'.1, b)).1 (B.side (z.1, false)) (B.side (z.1, false)) := by
  have key : ∀ (M : TorusAlgebra) (k : Fin 4), M.1 (k + 2) (k + 2) = M.1 k k := by
    intro M k
    fin_cases k
    · exact M.2.2.1.symm
    · exact M.2.2.2.symm
    · exact M.2.2.1
    · exact M.2.2.2
  obtain ⟨i, o⟩ := z
  show (f (i, a) (z'.1, b)).1 (B.side (i, o)) (B'.side z') = _
  rw [← h]
  cases o
  · rfl
  · rw [show true = !false from rfl, B.side_not]
    exact key _ _

/-- An entry of the differential at the first strand's end is read along its arc. -/
theorem block_δ_mul (hN : B.IsDefined N) (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra)
    (e : B.Arc × Bool) (z' : B'.Pos × Bool) :
    block (N.δ * f) (B.endpoint e) z' =
      if e.2 = false then (B.link e.1).1 * block f (B.endpoint (e.1, true)) z' else 0 := by
  ext a b
  simp only [block, Matrix.of_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
    Matrix.sum_apply, coe_mul_apply, hN.2, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (B.endpoint (e.1, true)).1 ?h₁ (by simp)]
  case h₁ =>
    intro i _ hi
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨h₁, h₂, h₃, -⟩
    have hp : B.endpoint e = B.endpoint (p, false) :=
      Prod.ext h₁ (B.eq_of_side_eq (by
        show B.side ((B.endpoint e).1, (B.endpoint e).2) = _
        rw [h₂]; congr 1; exact Prod.ext h₁.symm rfl))
    obtain rfl := B.endpoint.injective hp
    exact hi h₃
  by_cases he : e.2 = false
  · obtain ⟨p₀, x⟩ := e
    obtain rfl : x = false := he
    simp only [if_true, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (B.side (B.endpoint (p₀, true))) ?h₂ (by simp)]
    case h₂ =>
      intro m _ hm
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg, zero_mul]
      rintro ⟨h₁, h₂, -, h₄⟩
      have hp : B.endpoint (p₀, false) = B.endpoint (p, false) :=
        Prod.ext h₁ (B.eq_of_side_eq (by
          show B.side ((B.endpoint (p₀, false)).1, (B.endpoint (p₀, false)).2) = _
          rw [h₂]; congr 1; exact Prod.ext h₁.symm rfl))
      obtain rfl : p₀ = p := congrArg Prod.fst (B.endpoint.injective hp)
      exact hm h₄
    rw [Finset.sum_eq_single p₀ ?h₃ (by simp), if_pos ⟨rfl, rfl, rfl, rfl⟩]
    case h₃ =>
      intro p _ hp
      rw [if_neg, zero_mul]
      rintro ⟨-, -, h₃, h₄⟩
      have hq : B.endpoint (p₀, true) = B.endpoint (p, true) :=
        Prod.ext h₃ (B.eq_of_side_eq (by
          show B.side ((B.endpoint (p₀, true)).1, (B.endpoint (p₀, true)).2) = _
          rw [h₄]; congr 1; exact Prod.ext h₃.symm rfl))
      exact hp (Prod.ext_iff.1 (B.endpoint.injective hq)).1.symm
  · rw [if_neg he, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨h₁, h₂, -, -⟩
    have hp : B.endpoint e = B.endpoint (p, false) :=
      Prod.ext h₁ (B.eq_of_side_eq (by
        show B.side ((B.endpoint e).1, (B.endpoint e).2) = _
        rw [h₂]; congr 1; exact Prod.ext h₁.symm rfl))
    exact he (by rw [B.endpoint.injective hp])

/-- An entry of the differential at the second strand's end is read along its arc. -/
theorem block_mul_δ (hN' : B'.IsDefined N')
    (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra) (z : B.Pos × Bool)
    (e : B'.Arc × Bool) :
    block (f * N'.δ) z (B'.endpoint e) =
      if e.2 = true then block f z (B'.endpoint (e.1, false)) * (B'.link e.1).1 else 0 := by
  ext a b
  simp only [block, Matrix.of_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
    Matrix.sum_apply, coe_mul_apply, hN'.2, Finset.mul_sum, Fintype.sum_prod_type]
  have hend : ∀ (x : Bool) (p : B'.Arc), (B'.endpoint e).1 = (B'.endpoint (p, x)).1 →
      B'.side (B'.endpoint e) = B'.side (B'.endpoint (p, x)) → e = (p, x) := fun x p h₁ h₂ =>
    B'.endpoint.injective (Prod.ext h₁ (B'.eq_of_side_eq (by
      show B'.side ((B'.endpoint e).1, (B'.endpoint e).2) = _
      rw [h₂]; congr 1; exact Prod.ext h₁.symm rfl)))
  by_cases he : e.2 = true
  · obtain ⟨p₀, x⟩ := e
    obtain rfl : x = true := he
    simp only [if_true, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (B'.endpoint (p₀, false)).1 ?h₁ (by simp)]
    case h₁ =>
      intro i _ hi
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ =>
        Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨h₁, -, h₃, h₄⟩
      obtain rfl : p₀ = p := congrArg Prod.fst (hend _ _ h₃ h₄)
      exact hi h₁
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (B'.side (B'.endpoint (p₀, false))) ?h₂ (by simp)]
    case h₂ =>
      intro m _ hm
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨-, h₂, h₃, h₄⟩
      obtain rfl : p₀ = p := congrArg Prod.fst (hend _ _ h₃ h₄)
      exact hm h₂
    rw [Finset.sum_eq_single p₀ ?h₃ (by simp), if_pos ⟨rfl, rfl, rfl, rfl⟩]
    case h₃ =>
      intro p _ hp
      rw [if_neg, mul_zero]
      rintro ⟨-, -, h₃, h₄⟩
      exact hp (Prod.ext_iff.1 (hend _ _ h₃ h₄)).1.symm
  · rw [if_neg he, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨-, -, h₃, h₄⟩
    exact he (by rw [hend _ _ h₃ h₄])

/-- The values of a matrix moved to the lower ends, at all the slots of the pairs of arcs. -/
def slotValues (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra) (P : B.Arc × B'.Arc)
    (σ : Slot) : Value n n' :=
  B.toLower B' (P.1, σ.1) (P.2, σ.2) (block f (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)))

/-- On the values moved to the lower ends the differential has constant coefficients. -/
theorem slotValues_diff (hN : B.IsDefined N) (hN' : B'.IsDefined N')
    (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra) (P : B.Arc × B'.Arc) (σ : Slot) :
    slotValues (N.δ * f + f * N'.δ) P σ = ∑ τ, slotStep σ τ • slotValues f P τ := by
  have hsplit : block (N.δ * f + f * N'.δ) (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)) =
      block (N.δ * f) (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)) +
        block (f * N'.δ) (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)) := rfl
  rw [slotValues, hsplit, block_δ_mul hN, block_mul_δ hN']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, slotStep]
  rcases σ with ⟨_ | _, _ | _⟩ <;>
    simp [slotValues, toLower, gauge, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]

variable (B B') in
/-- The diagonal values, moved to the lower ends, at the slots with equal sides. -/
def equalPart : (B.PairPoint B' → Value n n') →ₗ[ZMod 2]
    (B.Arc × B'.Arc → Slot → Value n n') where
  toFun v P σ :=
    if h : B.side (B.endpoint (P.1, σ.1)) = B'.side (B'.endpoint (P.2, σ.2)) then
      B.toLower B' (P.1, σ.1) (P.2, σ.2) (v ⟨((B.endpoint (P.1, σ.1)).1,
        (B'.endpoint (P.2, σ.2)).1), by
          rw [← B.sideIdem_side _ (B.endpoint (P.1, σ.1)).2, h]; exact B'.sideIdem_side _ _⟩)
    else 0
  map_add' v w := by
    ext1 P; ext1 σ
    simp only [Pi.add_apply]
    split_ifs <;> simp [toLower, Matrix.mul_add, Matrix.add_mul]
  map_smul' r v := by
    ext1 P; ext1 σ
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [toLower, Matrix.mul_smul, Matrix.smul_mul]

/-- Slot values are additive. -/
theorem slotValues_add (f g : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra)
    (P : B.Arc × B'.Arc) (σ : Slot) :
    slotValues (f + g) P σ = slotValues f P σ + slotValues g P σ := by
  have h : ∀ z z', block (f + g) z z' = block f z z' + block g z z' := fun _ _ => rfl
  simp only [slotValues, toLower, h, Matrix.mul_add, Matrix.add_mul]

/-- Slot values are homogeneous. -/
theorem slotValues_smul (r : ZMod 2) (f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra)
    (P : B.Arc × B'.Arc) (σ : Slot) : slotValues (r • f) P σ = r • slotValues f P σ := by
  have h : ∀ z z', block (r • f) z z' = r • block f z z' := fun _ _ => rfl
  simp only [slotValues, toLower, h, Matrix.mul_smul, Matrix.smul_mul]

/-- The diagonal value at a slot with equal sides. -/
theorem equalPart_of_eq (v : B.PairPoint B' → Value n n') {P : B.Arc × B'.Arc} {σ : Slot}
    (h : B.side (B.endpoint (P.1, σ.1)) = B'.side (B'.endpoint (P.2, σ.2))) :
    equalPart B B' v P σ = B.toLower B' (P.1, σ.1) (P.2, σ.2) (v ⟨((B.endpoint (P.1, σ.1)).1,
      (B'.endpoint (P.2, σ.2)).1), by
        rw [← B.sideIdem_side _ (B.endpoint (P.1, σ.1)).2, h]; exact B'.sideIdem_side _ _⟩) :=
  dif_pos h

/-- There is no diagonal value at a slot with different sides. -/
theorem equalPart_of_ne (v : B.PairPoint B' → Value n n') {P : B.Arc × B'.Arc} {σ : Slot}
    (h : B.side (B.endpoint (P.1, σ.1)) ≠ B'.side (B'.endpoint (P.2, σ.2))) :
    equalPart B B' v P σ = 0 :=
  dif_neg h

variable (N N') in
/-- The coordinates of a morphism: its diagonal values and its values at the places. -/
def toCoords : morphisms N N' →ₗ[ZMod 2] B.Coords B' where
  toFun f :=
    (fun x => Matrix.of fun a b =>
      (f.1 (x.1.1, a) (x.1.2, b)).1 (B.side (x.1.1, false)) (B.side (x.1.1, false)),
    fun z => slotValues f.1 z.1.1 z.1.2)
  map_add' f g := by
    exact Prod.ext (funext fun x => rfl) (funext fun z => slotValues_add f.1 g.1 z.1.1 z.1.2)
  map_smul' r f := by
    exact Prod.ext (funext fun x => rfl) (funext fun z => slotValues_smul r f.1 z.1.1 z.1.2)

/-- All the slot values of a morphism follow from its coordinates. -/
theorem slotValues_eq (f : morphisms N N') (P : B.Arc × B'.Arc) (σ : Slot) :
    slotValues f.1 P σ =
      extendPlaces (Value n n') (B.pattern B') (toCoords N N' f).2 P σ +
        equalPart B B' (toCoords N N' f).1 P σ := by
  have hext : ∀ (u : Place (B.pattern B') → Value n n'),
      extendPlaces (Value n n') (B.pattern B') u P σ =
      if h : B.pattern B' P σ then u ⟨(P, σ), h⟩ else 0 := fun _ => rfl
  rw [hext]
  rcases lt_trichotomy (B.side (B.endpoint (P.1, σ.1))) (B'.side (B'.endpoint (P.2, σ.2))) with
    h | h | h
  · rw [dif_pos (show B.pattern B' P σ = true from decide_eq_true h), equalPart_of_ne _ h.ne,
      add_zero]
    rfl
  · rw [dif_neg (show ¬ B.pattern B' P σ = true from fun h' => (of_decide_eq_true h').ne h),
      equalPart_of_eq _ h, zero_add]
    exact congrArg (B.toLower B' _ _) (Matrix.ext fun a b => block_eq_diag f.1 h a b)
  · rw [dif_neg (show ¬ B.pattern B' P σ = true from fun h' => (of_decide_eq_true h').not_gt h),
      equalPart_of_ne _ h.ne', add_zero, slotValues, block_eq_zero_of_lt _ h, toLower,
      Matrix.mul_zero, Matrix.zero_mul]

/-- A morphism whose coordinates vanish is zero. -/
theorem toCoords_injective (hN : B.IsDefined N) (hN' : B'.IsDefined N') :
    Function.Injective (toCoords (B := B) (B' := B') N N') := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  refine Subtype.ext (Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => Subtype.ext (Matrix.ext fun k l => ?_))
  by_cases hkl : B.idem i = sideIdem k ∧ B'.idem j = sideIdem l
  · have hblock : ∀ (e : B.Arc × Bool) (e' : B'.Arc × Bool),
        block f.1 (B.endpoint e) (B'.endpoint e') = 0 := fun e e' => by
      have h := slotValues_eq f (e.1, e'.1) (e.2, e'.2)
      rw [LinearMap.mem_ker.1 hf] at h
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Pi.zero_apply, add_zero] at h
      have := congrArg (B.fromLower B' e e') h
      rw [slotValues, fromLower_toLower] at this
      simpa [fromLower] using this
    obtain ⟨e, he⟩ := B.endpoint.surjective (B.endWith i k)
    obtain ⟨e', he'⟩ := B'.endpoint.surjective (B'.endWith j l)
    have := congrFun (congrFun (hblock e e') a) b
    rw [he, he'] at this
    simp only [block, Matrix.of_apply, B.side_endWith hkl.1, B'.side_endWith hkl.2] at this
    exact this
  · exact coe_apply_eq_zero_of_isCompatible f.2 fun h =>
      hkl ⟨(hN.1 (i, a)).symm.trans h.1, (hN'.1 (j, b)).symm.trans h.2⟩

/-- Every coordinate vector comes from a morphism. -/
theorem toCoords_surjective (hN : B.IsDefined N) (hN' : B'.IsDefined N') :
    Function.Surjective (toCoords (B := B) (B' := B') N N') := by
  classical
  rintro ⟨v, u⟩
  -- the value at two ends
  let val : B.Pos × Bool → B'.Pos × Bool → Value n n' := fun z z' =>
    B.fromLower B' (B.endpoint.symm z) (B'.endpoint.symm z')
      (extendPlaces (Value n n') (B.pattern B') u
          ((B.endpoint.symm z).1, (B'.endpoint.symm z').1)
          ((B.endpoint.symm z).2, (B'.endpoint.symm z').2))
  let entry : B.Pos × Fin n → B'.Pos × Fin n' → Fin 4 → Fin 4 → ZMod 2 := fun z w k l =>
    if B.idem z.1 = sideIdem k ∧ B'.idem w.1 = sideIdem l then
      if k = l then
        if h : B.idem z.1 = B'.idem w.1 then v ⟨(z.1, w.1), h⟩ z.2 w.2 else 0
      else if k < l then val (B.endWith z.1 k) (B'.endWith w.1 l) z.2 w.2 else 0
    else 0
  let f : Matrix (B.Pos × Fin n) (B'.Pos × Fin n') TorusAlgebra := fun z w =>
    ⟨Matrix.of (entry z w), fun k l hlk => by
      simp only [Matrix.of_apply, entry, if_neg hlk.ne', if_neg hlk.not_gt, ite_self],
      by simp only [Matrix.of_apply, entry, show sideIdem (0 : Fin 4) = sideIdem 2 by decide,
          if_true],
      by simp only [Matrix.of_apply, entry, show sideIdem (1 : Fin 4) = sideIdem 3 by decide,
          if_true]⟩
  have hf : N.IsCompatible N' f := fun z w => by
    refine Subtype.ext (Matrix.ext fun k l => ?_)
    rw [coe_ι_mul_mul_ι_apply]
    split_ifs with h
    · rfl
    · exact (if_neg fun h' => h ⟨h'.1.symm.trans (hN.1 z).symm,
        h'.2.symm.trans (hN'.1 w).symm⟩).symm
  refine ⟨⟨f, hf⟩, Prod.ext (funext fun x => Matrix.ext fun a b => ?_) (funext fun z => ?_)⟩
  · show entry (x.1.1, a) (x.1.2, b) _ _ = _
    simp only [entry]
    rw [if_pos ⟨rfl, x.2.symm.trans rfl⟩, dif_pos x.2]
    rfl
  · obtain ⟨⟨P, σ⟩, hz⟩ := z
    show slotValues f P σ = u ⟨(P, σ), hz⟩
    have hlt : B.side (B.endpoint (P.1, σ.1)) < B'.side (B'.endpoint (P.2, σ.2)) := by
      simpa [pattern] using hz
    have hb : block f (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)) =
        val (B.endpoint (P.1, σ.1)) (B'.endpoint (P.2, σ.2)) := by
      ext a b
      show entry ((B.endpoint (P.1, σ.1)).1, a) ((B'.endpoint (P.2, σ.2)).1, b) _ _ = _
      simp only [entry, if_neg hlt.ne, if_pos hlt, B.endWith_side, B'.endWith_side]
      rw [if_pos ⟨(B.sideIdem_side _ _).symm, (B'.sideIdem_side _ _).symm⟩]
    rw [slotValues, hb]
    simp only [val, Equiv.symm_apply_apply, toLower_fromLower]
    exact dif_pos hz

/-- The coordinates of morphisms. -/
noncomputable def morphismCoords (hN : B.IsDefined N) (hN' : B'.IsDefined N') :
    morphisms N N' ≃ₗ[ZMod 2] B.Coords B' :=
  LinearEquiv.ofBijective (toCoords N N')
    ⟨toCoords_injective hN hN', toCoords_surjective hN hN'⟩

variable (B B') in
/-- The map from the diagonal values to the places. -/
def diagonalMap : (B.PairPoint B' → Value n n') →ₗ[ZMod 2]
    (Place (B.pattern B') → Value n n') :=
  (restrictPlaces _ (B.pattern B')).comp ((blockMap fun _ => slotStep).comp (equalPart B B'))

/-- In the coordinates the complex of morphisms maps the diagonal values into the squares. -/
theorem morphismCoords_diff (hN : B.IsDefined N) (hN' : B'.IsDefined N') (f : morphisms N N') :
    morphismCoords hN hN' (morphismDiff N N' f) =
      coneMap (diagonalMap B B') (squareDiff (Value n n') (B.pattern B'))
        (morphismCoords hN hN' f) := by
  refine Prod.ext (funext fun x => Matrix.ext fun a b => ?_) (funext fun z => ?_)
  · show ((N.δ * f.1 + f.1 * N'.δ) (x.1.1, a) (x.1.2, b)).1 _ _ = 0
    obtain ⟨⟨i, j⟩, hij⟩ := x
    obtain ⟨e, he⟩ := B.endpoint.surjective (i, false)
    obtain ⟨e', he'⟩ := B'.endpoint.surjective (B'.endWith j (B.side (i, false)))
    have hs : B'.side (B'.endWith j (B.side (i, false))) = B.side (i, false) :=
      B'.side_endWith hij.symm
    have h : block (N.δ * f.1 + f.1 * N'.δ) (B.endpoint e) (B'.endpoint e') =
        block (N.δ * f.1) (B.endpoint e) (B'.endpoint e') +
          block (f.1 * N'.δ) (B.endpoint e) (B'.endpoint e') := rfl
    rw [block_δ_mul hN, block_mul_δ hN'] at h
    have h0 : block (N.δ * f.1 + f.1 * N'.δ) (B.endpoint e) (B'.endpoint e') = 0 := by
      rw [h]
      have hzero : ∀ {c d : Value n n'}, c = 0 → d = 0 → c + d = 0 := by
        rintro c d rfl rfl; exact add_zero 0
      refine hzero ?_ ?_
      · split_ifs with hx
        · rw [block_eq_zero_of_lt, Matrix.mul_zero]
          have := B.side_lt e.1
          rw [show (e.1, false) = e from Prod.ext rfl hx.symm, he] at this
          rw [he', hs]
          exact this
        · rfl
      · split_ifs with hy
        · rw [block_eq_zero_of_lt, Matrix.zero_mul]
          have := B'.side_lt e'.1
          rw [show (e'.1, true) = e' from Prod.ext rfl hy.symm, he', hs] at this
          rw [he]
          exact this
        · rfl
    rw [he, he'] at h0
    have := congrFun (congrFun h0 a) b
    rw [show block (N.δ * f.1 + f.1 * N'.δ) (i, false) (B'.endWith j (B.side (i, false))) a b =
      ((N.δ * f.1 + f.1 * N'.δ) (i, a) (j, b)).1 (B.side (i, false))
        (B'.side (B'.endWith j (B.side (i, false)))) from rfl, hs] at this
    exact this
  · have key := slotValues_diff hN hN' f.1 z.1.1 z.1.2
    change slotValues (N.δ * f.1 + f.1 * N'.δ) z.1.1 z.1.2 = _
    rw [key]
    simp only [coneMap, diagonalMap, squareDiff, LinearMap.comp_apply, LinearMap.inr_apply,
      LinearMap.coprod_apply, Pi.add_apply, restrictPlaces_apply, blockMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [slotValues_eq, smul_add, add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hτ : B.pattern B' z.1.1 τ = true
    · rw [slotDiff, if_pos ⟨z.2, hτ⟩]
      rfl
    · simp [extendPlaces, hτ]

end ArcSystem

end BorderedFloer.CurvePairing
