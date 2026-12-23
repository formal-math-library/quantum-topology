import Canon.CobordismGeneral.Rotation.Proofs.SignReading
import Canon.Lemmas.CobordismGeneral.Rotation.Levels
import Canon.Lemmas.CobordismGeneral.Rotation.StraightGauge
import Canon.Lemmas.CobordismGeneral.Rotation.TurnLoop
import Canon.Lemmas.CobordismGeneral.Rotation.TurnStraight

/-!
# The signs of straight arcs

The straight arcs form a convex set, so a sign reading of the framed bordisms gives each straight
object a number, the sign of the path to it from the line without turn. The sign of a path or of a
1-morphism of straight arcs is the sum of the numbers at its ends, and translating the parameter
with a whole turn of the angle changes the number by the sign of the turn.

## Main definitions

* `CobordismGeneral.Rotation.straightCell D J`: straight arcs as a simplex of framed bordisms.
* `CobordismGeneral.Rotation.straightSign R X J`: the number of a straight object.

## Main results

* `CobordismGeneral.Rotation.val_straightCell`: the sign of a straight path.
* `CobordismGeneral.Rotation.cellSign_straightCell`, `cellSign_straightArrow`: the sign of a
  straight 1-morphism.
* `CobordismGeneral.Rotation.straightSign_translate`: the change under translation.
* `CobordismGeneral.Rotation.val_fullTurnLoop`: the sign of the full turn.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l : ℕ}

/-- The intervals of one level over the point. -/
abbrev VertexBox (n : ℕ) (K : (Fin (n + 2) → SimplexCategory)ᵒᵖ) : Type :=
  ∀ d : Fin (n + 2), IntSimplex (K.unop d).len 0

/-- Straight arcs and intervals at the vertices as a simplex of the framed bordisms. -/
def straightCell {K : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → VertexBox n K) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj K) _⦋l⦌ :=
  straightTuple D J

/-- A face of a simplex of straight arcs. -/
theorem δ_straightCell {K : (Fin (n + 2) → SimplexCategory)ᵒᵖ}
    (D : Fin (l + 2) → StraightArc r) (J : Fin (l + 2) → VertexBox n K) (i : Fin (l + 2)) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj K).δ i (straightCell D J) =
      straightCell (fun j => D (i.succAbove j)) fun j => J (i.succAbove j) :=
  straightTuple_spatial D J (Fin.succAbove_right_injective (p := i))

/-- The image of a simplex of straight arcs along a map of levels. -/
theorem map_straightCell {K K' : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (u : K ⟶ K')
    (D : Fin (l + 1) → StraightArc r) (J : Fin (l + 1) → VertexBox n K) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map u).app _ (straightCell D J) =
      straightCell D fun i d => (J i d).reindex (u.unop d).toOrderHom :=
  straightTuple_reindex D J fun d => (u.unop d).toOrderHom

/-- Equal vertices give the degenerate path. -/
theorem σ_straightCell {K : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (X : StraightArc r)
    (J : VertexBox n K) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj K).σ 0
        (straightCell (fun _ => X) fun _ => J) =
      straightCell (fun _ : Fin 2 => X) fun _ => J := by
  refine Eq.trans ?_ (straightTuple_const (l := 1) X J)
  exact congrArg (fun f => StableStrTuple.spatial f (straightTuple (fun _ : Fin 1 => X) fun _ => J))
    (funext fun i => Subsingleton.elim (α := Fin 1) _ _)

/-- The line without turn. -/
def baseLine (r : ℕ) : StraightArc r :=
  StraightArc.line (0 : Fin r → ℝ) one_pos 0 (ContinuousMap.const ℝ 0)

/-- The unit box of the objects. -/
def unitBox (n : ℕ) : VertexBox n (op (zeroIndex (n + 2))) :=
  fun _ => IntSimplex.unitFamily 0 0

variable (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- The number of a straight object: the sign of the path to it from the line without turn. -/
def straightSign (X : StraightArc r) (J : VertexBox n (op (zeroIndex (n + 2)))) : ZMod 2 :=
  R.val (straightCell ![baseLine r, X] ![unitBox n, J]) 0

/-- The sign of a path of straight objects is the sum of the numbers at its ends. -/
theorem val_straightCell (X X' : StraightArc r) (J J' : VertexBox n (op (zeroIndex (n + 2)))) :
    R.val (straightCell ![X, X'] ![J, J']) 0 = straightSign R X J + straightSign R X' J' := by
  have h := congrFun (R.val_triangle (straightCell ![baseLine r, X, X'] ![unitBox n, J, J'])) 0
  rw [δ_straightCell, δ_straightCell, δ_straightCell, Pi.add_apply] at h
  have e : ∀ {α : Type} (a b c : α), (fun j => ![a, b, c] ((1 : Fin 3).succAbove j)) = ![a, c] ∧
      (fun j => ![a, b, c] ((2 : Fin 3).succAbove j)) = ![a, b] ∧
      (fun j => ![a, b, c] ((0 : Fin 3).succAbove j)) = ![b, c] := fun a b c =>
    ⟨funext fun j => by fin_cases j <;> rfl, funext fun j => by fin_cases j <;> rfl,
      funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨e₁, e₂, e₀⟩ := e (baseLine r) X X'
  obtain ⟨f₁, f₂, f₀⟩ := e (unitBox n) J J'
  rw [e₁, e₂, e₀, f₁, f₂, f₀] at h
  rw [straightSign, straightSign, h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- A constant path has sign zero. -/
theorem val_straightCell_const (X : StraightArc r) (J : VertexBox n (op (zeroIndex (n + 2)))) :
    R.val (straightCell ![X, X] ![J, J]) 0 = 0 := by
  rw [val_straightCell, CharTwo.add_self_eq_zero]

/-- The line without turn has the number zero. -/
theorem straightSign_baseLine : straightSign R (baseLine r) (unitBox n) = 0 := by
  have h : straightCell ![baseLine r, baseLine r] ![unitBox n, unitBox n] =
      straightCell (fun _ => baseLine r) fun _ => unitBox n := by
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  rw [straightSign, h, ← σ_straightCell, R.val_degenerate]
  rfl

/-- A degenerate 1-morphism has sign zero. -/
theorem cellSign_degenerate {m : ℕ} {L L₀ : (Fin (n + 2) → SimplexCategory)ᵒᵖ}
    (s t : L ⟶ L₀) (p : L₀ ⟶ L) (hs : p ≫ s = 𝟙 L₀) (ht : p ≫ t = 𝟙 L₀)
    (x : (((PBordFrGamma (n + 2) (n + 2)).obj m).obj L₀) _⦋0⦌) :
    R.cellSign s t ((((PBordFrGamma (n + 2) (n + 2)).obj m).map p).app _ x) = 0 := by
  funext c
  have h₁ := congrFun (R.indexTurn_comp p s x) c
  have h₂ := congrFun (R.indexTurn_comp p t x) c
  rw [hs, Pi.add_apply] at h₁
  rw [ht, Pi.add_apply] at h₂
  simp only [SignReading.cellSign, Pi.add_apply, Pi.zero_apply]
  grind

/-- The sign of a straight 1-morphism is the sum of the numbers at its source and target. -/
theorem cellSign_straightCell {L : (Fin (n + 2) → SimplexCategory)ᵒᵖ}
    (s t : L ⟶ op (zeroIndex (n + 2))) (p : op (zeroIndex (n + 2)) ⟶ L) (hs : p ≫ s = 𝟙 _)
    (ht : p ≫ t = 𝟙 _) (X : StraightArc r) (J : VertexBox n L) :
    R.cellSign s t (straightCell (fun _ => X) fun _ => J) 0 =
      straightSign R X (fun d => (J d).reindex (s.unop d).toOrderHom) +
        straightSign R X (fun d => (J d).reindex (t.unop d).toOrderHom) := by
  set S : VertexBox n (op (zeroIndex (n + 2))) := fun d => (J d).reindex (s.unop d).toOrderHom
    with hS
  set T : VertexBox n (op (zeroIndex (n + 2))) := fun d => (J d).reindex (t.unop d).toOrderHom
    with hT
  let P : VertexBox n L := fun d => (S d).reindex (p.unop d).toOrderHom
  have hback : ∀ (v : L ⟶ op (zeroIndex (n + 2))), p ≫ v = 𝟙 _ →
      (fun d => (P d).reindex (v.unop d).toOrderHom) = S := fun v hv => funext fun d => by
    have e : (p.unop d).toOrderHom.comp (v.unop d).toOrderHom = OrderHom.id := by
      have := congrArg (fun w => (w.unop d).toOrderHom) hv
      exact this
    show ((S d).reindex (p.unop d).toOrderHom).reindex (v.unop d).toOrderHom = S d
    rw [← IntSimplex.reindex_comp, e, IntSimplex.reindex_id]
  have h := congrFun (R.cellSign_edge s t (straightCell ![X, X] ![J, P])) 0
  have e₁ : (fun j => ![X, X] ((1 : Fin 2).succAbove j)) = fun _ : Fin 1 => X :=
    funext fun j => by fin_cases j; rfl
  have e₀ : (fun j => ![X, X] ((0 : Fin 2).succAbove j)) = fun _ : Fin 1 => X :=
    funext fun j => by fin_cases j; rfl
  have f₁ : (fun j => ![J, P] ((1 : Fin 2).succAbove j)) = fun _ : Fin 1 => J :=
    funext fun j => by fin_cases j; rfl
  have f₀ : (fun j => ![J, P] ((0 : Fin 2).succAbove j)) = fun _ : Fin 1 => P :=
    funext fun j => by fin_cases j; rfl
  have g : ∀ v : L ⟶ op (zeroIndex (n + 2)),
      (fun i d => (![J, P] i d).reindex (v.unop d).toOrderHom) =
        ![fun d => (J d).reindex (v.unop d).toOrderHom,
          fun d => (P d).reindex (v.unop d).toOrderHom] := fun v =>
    funext fun i => by fin_cases i <;> rfl
  rw [Pi.add_apply, Pi.add_apply, δ_straightCell, δ_straightCell, e₁, e₀, f₁, f₀,
    map_straightCell, map_straightCell, g, g, hback s hs, hback t ht, ← hS, ← hT,
    val_straightCell, val_straightCell] at h
  have hd : R.cellSign s t (straightCell (fun _ => X) fun _ => P) 0 = 0 := by
    rw [← map_straightCell p (fun _ => X) fun _ => S]
    exact congrFun (cellSign_degenerate R s t p hs ht _) 0
  rw [hd] at h
  grind

/-- The sign of a straight 1-morphism at the level `(1, 0, …, 0)`. -/
theorem cellSign_straightArrow (X : StraightArc r) (J : VertexBox n (arrowLevel n)) :
    R.cellSign (sourceHom n) (targetHom n) (straightCell (fun _ => X) fun _ => J) 0 =
      straightSign R X (fun d => (J d).reindex (endFace n 0 d)) +
        straightSign R X (fun d => (J d).reindex (endFace n 1 d)) := by
  refine cellSign_straightCell R (sourceHom n) (targetHom n)
    (levelHom fun _ => OrderHom.const _ 0) ?_ ?_ X J
  all_goals
    refine congrArg Quiver.Hom.op (funext fun i => SimplexCategory.Hom.ext _ _ ?_)
    ext x
    have hx : (x : ℕ) < 1 := x.isLt
    simp only [Nat.lt_one_iff] at hx
    exact hx.symm

/-- Translating both ends of a path alike keeps its sign. -/
theorem straightSign_translate_add (X X' : StraightArc r)
    (J J' : VertexBox n (op (zeroIndex (n + 2)))) (c δ : ℝ)
    (hδ : ∀ θ, planeRotation n (θ + δ) = planeRotation n θ) :
    straightSign R (X.translate c δ) J + straightSign R (X'.translate c δ) J' =
      straightSign R X J + straightSign R X' J' := by
  have h : straightCell ![X.translate c δ, X'.translate c δ] ![J, J'] =
      straightCell ![X, X'] ![J, J'] := by
    refine Eq.trans ?_ (straightTuple_translate ![X, X'] ![J, J'] c δ hδ)
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← val_straightCell, h, val_straightCell]

/-- The line of slope one raised by `c`, with the constant angle `θ`. -/
def raisedLine (r : ℕ) (c θ : ℝ) : StraightArc r :=
  StraightArc.line (0 : Fin r → ℝ) one_pos c (ContinuousMap.const ℝ θ)

/-- Raising a line does not change its number. -/
theorem straightSign_raisedLine (c θ : ℝ) :
    straightSign R (raisedLine r c θ) (unitBox n) =
      straightSign R (raisedLine r 0 θ) (unitBox n) := by
  have h := straightSign_translate_add R (raisedLine r 0 θ) (raisedLine r (c / 2) θ) (unitBox n)
    (unitBox n) (c / 2) 0 fun θ => by rw [add_zero]
  have e : ∀ b, (raisedLine r b θ).translate (c / 2) 0 = raisedLine r (b + c / 2) θ := fun b => by
    simp [raisedLine, StraightArc.line, StraightArc.translate]
    exact ⟨funext fun a => by ring, rfl⟩
  rw [e, e, zero_add, add_halves] at h
  grind

/-- A translation with a shift of the angles by a number which does not move the rotations
changes all numbers by that of the line turned by this number. -/
theorem straightSign_translate (X : StraightArc r) (J : VertexBox n (op (zeroIndex (n + 2))))
    (c δ : ℝ) (hδ : ∀ θ, planeRotation n (θ + δ) = planeRotation n θ) :
    straightSign R (X.translate c δ) J =
      straightSign R X J + straightSign R (raisedLine r 0 δ) (unitBox n) := by
  have h := straightSign_translate_add R (baseLine r) X (unitBox n) J c δ hδ
  have e : (baseLine r).translate c δ = raisedLine r c δ := by
    simp [baseLine, raisedLine, StraightArc.line, StraightArc.translate, add_comm]
    rfl
  rw [e, straightSign_raisedLine, straightSign_baseLine, zero_add] at h
  grind

/-- The sign of the full turn is the number of the line turned once backwards. -/
theorem val_fullTurnLoop (r : ℕ) :
    R.val (fullTurnLoop n).edge 0 =
      straightSign R (raisedLine r 0 (-(2 * Real.pi))) (unitBox n) := by
  have ht := congrFun (R.val_triangle (fullTurnTriangle n).simplex) 0
  have d₀ : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (zeroIndex (n + 2)))).δ 0
      (fullTurnTriangle n).simplex = _ := (fullTurnTriangle n).d₀
  have d₁ : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (zeroIndex (n + 2)))).δ 1
      (fullTurnTriangle n).simplex = _ := (fullTurnTriangle n).d₁
  have d₂ : (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (zeroIndex (n + 2)))).δ 2
      (fullTurnTriangle n).simplex = _ := (fullTurnTriangle n).d₂
  rw [d₀, d₁, d₂] at ht
  have hid : R.val (SSet.Edge.id (X := NUpleSimplicialSpace.core
      ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))) (PBordFrGamma.point (n + 2))).edge 0 = 0 :=
    congrFun (R.val_degenerate _) 0
  rw [Pi.add_apply] at ht
  have ht' : R.val (mixedTurn n).edge 0 = R.val (fullTurnLoop n).edge 0 :=
    ht.trans ((congrArg (R.val (fullTurnLoop n).edge 0 + ·) hid).trans (add_zero _))
  have hcell : straightCell ![raisedLine r 0 (-(2 * Real.pi)), baseLine r]
      ![unitBox n, unitBox n] = (mixedTurn n).edge := by
    refine Eq.trans ?_ (straightTuple_line_edge n r)
    refine congrArg₂ straightTuple ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  rw [← ht', ← hcell, val_straightCell, straightSign_baseLine, add_zero]

end CobordismGeneral.Rotation

end
