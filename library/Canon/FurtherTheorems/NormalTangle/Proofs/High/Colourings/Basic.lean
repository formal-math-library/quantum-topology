/-
Colourings of framed tangles.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Parametrisation

/-!
# Colourings of framed tangles

The bases of a framed tangle in the cube, completed to positive bases of the space, have two lifts
to the spin group at each point.  A colouring gives a colour to each lift, locally constantly, so
that the signs act on the colours.  The number of colourings with given colours at the ends counts
the circles, and it tells how the arcs join the ends and how often the bases turn along them.

## Main definitions

* `FieldTheoryResults.FramedCurves.lifts M`: the lifts of the bases of the framed tangle `M`.
* `FieldTheoryResults.FramedCurves.Colouring M S`: the colourings with colours in `S`.
* `FieldTheoryResults.FramedCurves.numColourings M x y`: the number of those with the colours `x` at the
  bottom and `y` at the top.
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool}

theorem row_ne_height : (row : Fin (k + 2)) ≠ height := (Fin.castSucc_lt_last _).ne

section EndLift

/-- A path in the spin group over a full turn of the plane of the row and the height. -/
def fullTurn (k : ℕ) : Path (1 : spin (EuclideanSpace ℝ (Fin (k + 2)))) (spinSign (k + 2) (-1)) :=
  (exists_path_planeRotation (row : Fin (k + 2)) height row_ne_height).choose

theorem rotation_fullTurn (t : unitInterval) : (rotation (k + 2) (fullTurn k t)).1 =
    planeRotation (row : Fin (k + 2)) height (Circle.exp (2 * Real.pi * t) : ℂ) :=
  (exists_path_planeRotation (row : Fin (k + 2)) height row_ne_height).choose_spec t

/-- Half a turn of the plane of the row and the height. -/
def halfTurn (k : ℕ) : spin (EuclideanSpace ℝ (Fin (k + 2))) :=
  fullTurn k ⟨1 / 2, by norm_num, by norm_num⟩

theorem rotation_halfTurn :
    (rotation (k + 2) (halfTurn k)).1 = planeRotation (row : Fin (k + 2)) height (-1) := by
  rw [halfTurn, rotation_fullTurn, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Half a turn exchanges the standard bases. -/
theorem planeRotation_signFrame (j : Fin (k + 1)) :
    toEuclideanLin (planeRotation (row : Fin (k + 2)) height (-1)) (signFrame true j) =
      signFrame false j := by
  have h0 := signFrame_height (k := k) true j
  have h1 : signFrame (k := k) false j = coordReflection row (signFrame true j) := rfl
  rw [h1]
  generalize (signFrame true j : EuclideanSpace ℝ (Fin (k + 2))) = x at h0
  ext l
  have h2 : toEuclideanLin (planeRotation (row : Fin (k + 2)) height (-1)) x l =
      ∑ m, planeRotation (row : Fin (k + 2)) height (-1) l m * x m := rfl
  rw [h2, coordReflection_apply]
  by_cases hr : l = row
  · simp [planeRotation_apply, hr]
    ring
  · by_cases hh : l = height
    · simp [planeRotation_apply, hh, h0, row_ne_height.symm]
    · simp [planeRotation_apply, hr, hh]

/-- A lift of the positive standard basis to the spin group. -/
def endLiftTrue (k : ℕ) : spin (EuclideanSpace ℝ (Fin (k + 2))) :=
  (rotation_surjective (k + 2) ⟨polar (completion (signFrame true)),
    polar_mem (completion_mem (linearIndependent_signFrame true))⟩).choose

/-- The lifts of the standard bases to the spin group.  They differ by half a turn. -/
def endLift (s : Bool) : spin (EuclideanSpace ℝ (Fin (k + 2))) :=
  bif s then endLiftTrue k else halfTurn k * endLiftTrue k

theorem rotation_endLift (s : Bool) : (rotation (k + 2) (endLift s)).1 =
    polar (completion (signFrame s : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))) := by
  have h : (rotation (k + 2) (endLiftTrue k)).1 = polar (completion (signFrame true)) :=
    congrArg Subtype.val (rotation_surjective (k + 2) ⟨polar (completion (signFrame true)),
      polar_mem (completion_mem (linearIndependent_signFrame true))⟩).choose_spec
  cases s
  · have h1 : (rotation (k + 2) (halfTurn k)).1 ∈ specialOrthogonalGroup (Fin (k + 2)) ℝ :=
      (rotation (k + 2) (halfTurn k)).2
    rw [endLift, cond_false, map_mul]
    show (rotation (k + 2) (halfTurn k)).1 * (rotation (k + 2) (endLiftTrue k)).1 = _
    rw [h, ← polar_mul_left h1, ← completion_map h1, rotation_halfTurn]
    exact congrArg (fun V => polar (completion V)) (funext planeRotation_signFrame)
  · exact h

end EndLift

variable (M : FramedCurves k a b)

/-- The lifts to the spin group of the bases at the points of a framed tangle in the cube. -/
def lifts : Set (EuclideanSpace ℝ (Fin (k + 2)) × spin (EuclideanSpace ℝ (Fin (k + 2)))) :=
  {y | y.1 ∈ M.carrier ∧ y.1 height ∈ Icc (0 : ℝ) 1 ∧
    (rotation (k + 2) y.2).1 = polar (completion (M.frameAt y.1))}

instance : MulAction ℤˣ (lifts M) where
  smul ε y := ⟨(y.1.1, spinSign (k + 2) ε * y.1.2), y.2.1, y.2.2.1, by
    rw [map_mul, rotation_spinSign, one_mul]
    exact y.2.2.2⟩
  one_smul y := Subtype.ext (Prod.ext rfl (by
    show spinSign (k + 2) 1 * y.1.2 = _
    rw [map_one, one_mul]))
  mul_smul ε ε' y := Subtype.ext (Prod.ext rfl (by
    show spinSign (k + 2) (ε * ε') * y.1.2 = spinSign (k + 2) ε * (spinSign (k + 2) ε' * y.1.2)
    rw [map_mul, mul_assoc]))

/-- A colouring of a framed tangle gives a colour to each lift of its bases, locally constantly, so
that the signs act on the colours. -/
@[ext]
structure Colouring (S : Type*) [MulAction ℤˣ S] where
  /-- The colour of a lift. -/
  colour : lifts M → S
  isLocallyConstant : IsLocallyConstant colour
  colour_smul (ε : ℤˣ) (y : lifts M) : colour (ε • y) = ε • colour y

variable {M} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ}

/-- The sign of an end. -/
abbrev endSign (z : Fin a.length ⊕ Fin b.length) : Bool := z.elim a.get b.get

/-- The standard lift at an end. -/
def HasPositions.lift (h : HasPositions M p q) (z : Fin a.length ⊕ Fin b.length) : lifts M :=
  ⟨(endPoint p q z, endLift (endSign z)), (h.endPoint_mem z).1, by
    rcases z with r | r <;> simp [endPoint], by
    rw [(h.endPoint_mem z).2]
    exact rotation_endLift _⟩

variable (M)

/-- The lifts `l` are the standard ones at the points at the height `t`, from left to right. -/
structure IsRow (t : ℝ) (w : List Bool) (l : List (lifts M)) : Prop where
  map_eq : l.map (fun y => y.1.2) = w.map endLift
  pairwise : l.Pairwise fun y z => y.1.1 row < z.1.1 row
  mem_iff (x) (hx : x ∈ M.carrier) : x height = t ↔ ∃ y ∈ l, y.1.1 = x

variable {M}

theorem HasPositions.isRow_bottom (h : HasPositions M p q) :
    IsRow M 0 a (List.ofFn fun r => h.lift (.inl r)) where
  map_eq := by
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get a, List.map_ofFn]
    rfl
  pairwise := List.pairwise_ofFn.2 fun i j hij => by
    simpa [HasPositions.lift, endPoint] using h.strictMono_bottom hij
  mem_iff x hx := by
    simp only [List.mem_ofFn', mem_range, exists_exists_eq_and]
    constructor
    · intro h0
      obtain ⟨r, hr⟩ := (h.bottom x h0.le).1.1 hx
      exact ⟨r, by rw [hr, h0]; rfl⟩
    · rintro ⟨r, rfl⟩
      simp [HasPositions.lift, endPoint]

theorem HasPositions.isRow_top (h : HasPositions M p q) :
    IsRow M 1 b (List.ofFn fun r => h.lift (.inr r)) where
  map_eq := by
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get b, List.map_ofFn]
    rfl
  pairwise := List.pairwise_ofFn.2 fun i j hij => by
    simpa [HasPositions.lift, endPoint] using h.strictMono_top hij
  mem_iff x hx := by
    simp only [List.mem_ofFn', mem_range, exists_exists_eq_and]
    constructor
    · intro h0
      obtain ⟨r, hr⟩ := (h.top x h0.ge).1.1 hx
      exact ⟨r, by rw [hr, h0]; rfl⟩
    · rintro ⟨r, rfl⟩
      simp [HasPositions.lift, endPoint]

variable (M)

theorem exists_isRow_bottom : ∃ l, IsRow M 0 a l :=
  let ⟨_, _, h⟩ := exists_hasPositions M
  ⟨_, h.isRow_bottom⟩

theorem exists_isRow_top : ∃ l, IsRow M 1 b l :=
  let ⟨_, _, h⟩ := exists_hasPositions M
  ⟨_, h.isRow_top⟩

/-- The standard lifts at the bottom. -/
def bottom : List (lifts M) := (exists_isRow_bottom M).choose

/-- The standard lifts at the top. -/
def top : List (lifts M) := (exists_isRow_top M).choose

theorem isRow_bottom : IsRow M 0 a (bottom M) := (exists_isRow_bottom M).choose_spec

theorem isRow_top : IsRow M 1 b (top M) := (exists_isRow_top M).choose_spec

variable {M}

/-- The row at a height is unique. -/
theorem IsRow.eq {t : ℝ} {w : List Bool} {l l' : List (lifts M)} (h : IsRow M t w l)
    (h' : IsRow M t w l') : l = l' := by
  have hn : ∀ {l : List (lifts M)}, IsRow M t w l → (l.map fun y => y.1.1).Nodup ∧
      ∀ x, x ∈ l.map (fun y => y.1.1) ↔ x ∈ M.carrier ∧ x height = t := fun {l} h => by
    refine ⟨List.Pairwise.map _ (fun y z (hyz : y.1.1 row < z.1.1 row) h => ?_) h.pairwise,
      fun x => ?_⟩
    · rw [h] at hyz
      exact lt_irrefl _ hyz
    · rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2.1, (h.mem_iff _ y.2.1).2 ⟨y, hy, rfl⟩⟩
      · exact fun ⟨hx, hx'⟩ => (h.mem_iff x hx).1 hx'
  have h1 : l.map (fun y => y.1.1) = l'.map fun y => y.1.1 :=
    List.Perm.eq_of_pairwise (le := fun x y => x row < y row)
      (fun _ _ _ _ h h' => absurd h h'.asymm)
      (h.pairwise.map _ fun _ _ => id) (h'.pairwise.map _ fun _ _ => id)
      ((List.perm_ext_iff_of_nodup (hn h).1 (hn h').1).2 fun x =>
        ((hn h).2 x).trans ((hn h').2 x).symm)
  have h2 : l.map (fun y => y.1.2) = l'.map fun y => y.1.2 := h.map_eq.trans h'.map_eq.symm
  have h3 : l.length = l'.length := by simpa using congrArg List.length h1
  refine List.ext_getElem h3 fun i hi hi' => Subtype.ext (Prod.ext ?_ ?_)
  · simpa [hi, hi'] using congrArg (fun l => l[i]?) h1
  · simpa [hi, hi'] using congrArg (fun l => l[i]?) h2

variable (M) {S : Type*} [MulAction ℤˣ S]

/-- The number of colourings with the colours `x` at the bottom and `y` at the top. -/
def numColourings (x y : List S) : ℕ :=
  Nat.card {c : Colouring M S // (bottom M).map c.colour = x ∧ (top M).map c.colour = y}

end FieldTheoryResults.FramedCurves
