import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.Slices.Proofs.Suspension
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Upper
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.PositionMove
import Canon.CobordismProgram.Wall.Proofs.Base.IndexSwap

/-!
# Turning bordisms towards the wall

The geometry of the general caps is carried to the wall by moving the position `k`, negated, to
the wall's coordinate and the positions before it up by one.  On sliced values the height, the
last index, changes places with the index `k`, which is then negated, so the halves become those
at the height before the last.  On frames one dimension up the last two vectors do likewise, and in
the same dimension the last vector is negated, so that turning commutes with products by intervals
and with tilts into halves.

## Main definitions

* `CobordismProgram.Walls.turnPositions k`: the signed permutation of positions.
* `CobordismProgram.Walls.turnSliced k`, `turnTilted k`, `turnFrames k`: the maps of bordisms.

## Main results

* `CobordismProgram.Walls.halfTilt_turnSliced`: turning commutes with tilts.
* `CobordismProgram.Walls.suspension_turnFrames`: turning commutes with products.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismGeneral.Slices (slicedType forgetLast suspension upVec suspFrame suspPart
  dropPoint)
open CobordismGeneral.Assembly (framesIso)
open CobordismGeneral.Values (flipLast flipVector isAdmissible_flipLast isAdmissible_flipVector
  halfSub halfTilt tiltValue timeSign)

noncomputable section

namespace CobordismProgram.Walls

variable (k : ℕ)

/-- **The positions turned towards the wall**: the position `k`, negated, first, those before it
one up. -/
def turnPositions : PositionPerm where
  perm :=
    { toFun := fun r ↦ if r = 0 then k else if r ≤ k then r - 1 else r
      invFun := fun r ↦ if r = k then 0 else if r < k then r + 1 else r
      left_inv := fun r ↦ by grind
      right_inv := fun r ↦ by grind }
  sign r := if r = 0 then -1 else 1
  sign_mul_self r := by split_ifs <;> norm_num
  bound := k + 1
  perm_eq_self r hr := show (if r = 0 then k else if r ≤ k then r - 1 else r) = r by
    split_ifs <;> omega

variable {k} {n : ℕ}

/-- The coordinate of the wall is the negated position `k`. -/
theorem turnPositions_place_zero (e : Ambient n) :
    ((turnPositions k).place n e).1 0 = -e.1 k := by
  simp [turnPositions]

/-- The positions before it move up by one. -/
theorem turnPositions_place_succ (e : Ambient n) {i : ℕ} (hi : i < k) :
    ((turnPositions k).place n e).1 (i + 1) = e.1 i := by
  simp [turnPositions, Nat.succ_le_of_lt hi]

/-- Those after it stay. -/
theorem turnPositions_place_of_lt (e : Ambient n) {i : ℕ} (hi : k < i) :
    ((turnPositions k).place n e).1 i = e.1 i := by
  simp [turnPositions, (Nat.zero_lt_of_lt hi).ne', hi.not_ge]

variable (k)

/-- A sliced value with the height and the index `k` exchanged, the latter negated. -/
def turnedValue : C((slicedType (k + 1)).Value, (slicedType (k + 1)).Value) :=
  (flipLast (n := k)).comp (permutedValue (heightSwap k))

/-- Turned values are admissible. -/
theorem isAdmissible_turnedValue (W : Submodule ℝ (Ambient (k + 1)))
    (x : (slicedType (k + 1)).Value) (h : (slicedType (k + 1)).IsAdmissible W x) :
    (slicedType (k + 1)).IsAdmissible W (turnedValue k x) :=
  isAdmissible_flipLast _ _ (isAdmissible_permutedValue _ _ _ h)

/-- A frame with the last two vectors exchanged and then the last negated. -/
def turnedFrame :
    C((frameType (k + 1 + 1) (k + 1 + 1)).Value, (frameType (k + 1 + 1) (k + 1 + 1)).Value) :=
  (flipVector (Fin.last (k + 1))).comp
    ⟨fun v i ↦ v (heightSwap k i), continuous_pi fun _ ↦ continuous_apply _⟩

/-- Turned frames are frames of the same space. -/
theorem isAdmissible_turnedFrame (W : Submodule ℝ (Ambient (k + 1 + 1)))
    (v : (frameType (k + 1 + 1) (k + 1 + 1)).Value)
    (h : (frameType (k + 1 + 1) (k + 1 + 1)).IsAdmissible W v) :
    (frameType (k + 1 + 1) (k + 1 + 1)).IsAdmissible W (turnedFrame k v) :=
  isAdmissible_flipVector _ _ _
    ⟨h.1.comp _ (heightSwap k).injective, fun i ↦ h.2 (heightSwap k i)⟩

/-- **Sliced bordisms turned towards the wall.** -/
def turnSliced : fieldBord (slicedType (k + 1)) ⟶ fieldBord (slicedType (k + 1)) :=
  positionMove _ (turnPositions k) ≫ fieldBordMap (turnedValue k) (isAdmissible_turnedValue k)

/-- **Framed bordisms turned towards the wall, one dimension below the slices.** -/
def turnTilted :
    fieldBord (frameType (k + 1) (k + 1)) ⟶ fieldBord (frameType (k + 1) (k + 1)) :=
  positionMove _ (turnPositions k) ≫
    fieldBordMap (flipVector (Fin.last k)) (isAdmissible_flipVector _)

/-- **Framed bordisms turned towards the wall.** -/
def turnFrames :
    fieldBord (frameType (k + 1 + 1) (k + 1 + 1)) ⟶ fieldBord (frameType (k + 1 + 1) (k + 1 + 1)) :=
  positionMove _ (turnPositions k) ≫ fieldBordMap (turnedFrame k) (isAdmissible_turnedFrame k)

variable {k}

/-- The tilt of a turned frame is the turned tilt. -/
theorem turnedValue_tiltValue {ε : ℝ} (h : ε ≠ 0) (w : (frameType (k + 1) (k + 1)).Value) :
    turnedValue k ((slicedType (k + 1)).map
        ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1))
        (tiltValue ε h w)) =
      heightTilt ε h (flipVector (Fin.last k) ((frameType (k + 1) (k + 1)).map
        ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1)) w)) := by
  refine Eq.trans ?_ (heightTilt_eq_permutedValue h _).symm
  let u : Fin (k + 1) → Ambient (k + 1) := w
  let u' : Fin (k + 1) → Ambient (k + 1) := fun a ↦
    timeSign (Fin.last k) a • (turnPositions k).place (k + 1) (u a)
  have hlast : ∀ v : Fin (k + 1) → Ambient (k + 1),
      (tiltValue ε h v).1 (Fin.last (k + 1)) = -ε⁻¹ • ∑ a, (v a).2 (Fin.last k) • v a :=
    fun v ↦ Fin.snoc_last (α := fun _ ↦ Ambient (k + 1)) _ _
  have hcast : ∀ (v : Fin (k + 1) → Ambient (k + 1)) (a : Fin (k + 1)),
      (tiltValue ε h v).1 a.castSucc = v a :=
    fun v a ↦ Fin.snoc_castSucc (α := fun _ ↦ Ambient (k + 1)) _ _ a
  have hsign : ∀ a : Fin (k + 1),
      timeSign (Fin.last (k + 1)) ((heightIndex k).succAbove a) = timeSign (Fin.last k) a := by
    refine Fin.lastCases ?_ fun a ↦ ?_
    · rw [heightIndex_succAbove_last, CobordismGeneral.Values.timeSign_self,
        CobordismGeneral.Values.timeSign_self]
    · rw [heightIndex_succAbove_castSucc,
        CobordismGeneral.Values.timeSign_of_ne _ (Fin.castSucc_ne_last _),
        CobordismGeneral.Values.timeSign_of_ne _ (Fin.castSucc_ne_last _)]
  have hheight : timeSign (Fin.last (k + 1)) (heightIndex k) = 1 :=
    CobordismGeneral.Values.timeSign_of_ne _ (Fin.castSucc_ne_last _)
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (funext fun i ↦ ?_))
  · change timeSign (Fin.last (k + 1)) i •
        (turnPositions k).place (k + 1) ((tiltValue ε h u).1 (heightSwap k i)) =
      (tiltValue ε h u').1 (heightSwap k i)
    induction i using Fin.succAboveCases (heightIndex k) with
    | x =>
      rw [hheight, one_smul, heightSwap_heightIndex]
      refine (congrArg ((turnPositions k).place (k + 1)) (hlast u)).trans
        (Eq.trans ?_ (hlast u').symm)
      rw [map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
      change _ = (timeSign (Fin.last k) a * (u a).2 (Fin.last k)) •
        timeSign (Fin.last k) a • (turnPositions k).place (k + 1) (u a)
      rw [map_smul, smul_smul, mul_comm _ ((u a).2 _), mul_assoc,
        CobordismGeneral.Values.timeSign_mul_self, mul_one]
    | p i =>
      rw [heightSwap_succAbove, hsign]
      exact (congrArg (fun e ↦ timeSign (Fin.last k) i • (turnPositions k).place (k + 1) e)
        (hcast u i)).trans (hcast u' i).symm
  · change timeSign (Fin.last (k + 1)) i * (tiltValue ε h u).2.1 (heightSwap k i) =
      (tiltValue ε h u').2.1 (heightSwap k i)
    induction i using Fin.succAboveCases (heightIndex k) with
    | x =>
      rw [hheight, one_mul, heightSwap_heightIndex]
      exact (CobordismGeneral.Values.tiltValue_last ε h u).trans
        (CobordismGeneral.Values.tiltValue_last ε h u').symm
    | p i =>
      rw [heightSwap_succAbove, hsign]
      exact (congrArg (timeSign (Fin.last k) i * ·)
        (CobordismGeneral.Values.tiltValue_castSucc ε h u i)).trans
        (CobordismGeneral.Values.tiltValue_castSucc ε h u' i).symm

/-- **Turning commutes with the tilts into halves.** -/
theorem halfTilt_turnSliced {ε : ℝ} (h : ε ≠ 0) :
    halfTilt (n := k) h ≫ (halfSub k ε).ι ≫ turnSliced k =
      turnTilted k ≫ heightHalfTilt k h ≫ (heightHalf k ε).ι := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_)
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := ρ
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) fun p hp hp' ↦ ?_
  refine (turnedValue_tiltValue h (value σ ((turnPositions k).oldPoint ⟨p, hp⟩))).trans ?_
  exact (value_heightHalfTilt h (((turnTilted k).app d).app L ρ) ⟨p, hp'⟩).symm

/-- The frame of a product over a turned value is the turned frame. -/
theorem suspFrame_turnedValue (y : (slicedType (k + 1)).Value) :
    suspFrame (turnedValue k ((slicedType (k + 1)).map
        ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1)) y)) =
      turnedFrame k ((frameType (k + 1 + 1) (k + 1 + 1)).map
        ((turnPositions k).place (k + 1 + 1) : Ambient (k + 1 + 1) →ₗ[ℝ] Ambient (k + 1 + 1))
        (suspFrame y)) := by
  funext i
  change upVec (timeSign (Fin.last (k + 1)) i •
      (turnPositions k).place (k + 1) (y.1 (heightSwap k i)))
      (timeSign (Fin.last (k + 1)) i * y.2.1 (heightSwap k i)) =
    timeSign (Fin.last (k + 1)) i • (turnPositions k).place (k + 1 + 1)
      (upVec (y.1 (heightSwap k i)) (y.2.1 (heightSwap k i)))
  refine Prod.ext rfl (funext fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last =>
    exact (CobordismGeneral.Slices.upVec_last _ _).trans
      (congrArg (timeSign (Fin.last (k + 1)) i * ·) (CobordismGeneral.Slices.upVec_last _ _).symm)
  | cast j =>
    exact (CobordismGeneral.Slices.upVec_castSucc _ _ j).trans
      (congrArg (timeSign (Fin.last (k + 1)) i * ·)
        (CobordismGeneral.Slices.upVec_castSucc _ _ j).symm)

/-- **Turning commutes with the products with the last interval.** -/
theorem suspension_turnFrames :
    Functor.whiskerLeft (forgetLast (k + 1)) (turnSliced k) ≫ suspension ≫
        (framesIso (k + 1 + 1)).hom =
      suspension ≫ (framesIso (k + 1 + 1)).hom ≫ turnFrames k := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_)
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
    fun p hp hp' ↦ ?_
  let σ : StructuredFamily (fieldStructure (slicedType (k + 1))) _
    (fun j ↦ (d.2.unop j.castSucc).len) L.unop := ρ
  let τ : BordismFamily (k + 1 + 1) _ (fun i ↦ (d.2.unop i).len) L.unop.len :=
    CobordismGeneral.Slices.suspBordism σ.family
  have hp₀ : (turnPositions k).symm.point p ∈ suspPart σ.family.total :=
    (CobordismGeneral.Slices.total_suspBordism (k := fun i ↦ (d.2.unop i).len) σ.family).le
      (((turnPositions k).mem_total_movedFamily (σ := τ)).1 hp')
  exact suspFrame_turnedValue (value σ ⟨dropPoint ((turnPositions k).symm.point p), hp₀.2⟩)

end CobordismProgram.Walls
