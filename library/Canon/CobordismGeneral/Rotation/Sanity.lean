import Canon.CobordismGeneral.Rotation
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.StableHomotopy.PlaneTurn

/-!
# Tests for the full turn of the framing of the point

The framing of the loop is computed: a quarter of the way round it takes the first coordinate
vector to the second, half way round it reverses both, it never moves the other coordinates, it
is back at the standard framing only at whole turns and it has determinant one throughout, so
that the loop is not the constant one.  The underlying bordism stays the point.  The map of spaces
of objects of a functor that comes from a natural transformation is the component of that
transformation, and on an object it is the evaluation of the functor at the object.  So a field
theory with any target carries the loop to a loop at its value on the point, the value of the
action of the plane rotations.
-/

namespace CobordismGeneral.RotationSanity

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherBord

universe u

/-- The graphs of the framings of edges in the space of objects of framed bordisms. -/
abbrev Graph (n : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 1

/-- The parameter of the interval at the time `t`. -/
def time (t : ℝ) : ExtSimplex 1 :=
  ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩

/-- The centre of the cube at the time `t`, with the tangent vector `w` and the value `v`. -/
noncomputable def centre (n : ℕ) (t : ℝ) (w : Fin (n + 2) → ℝ) (v : Fin (n + 2) → ℝ) : Graph n :=
  (((0, fun _ => 1 / 2, time t), (0, w)), ⟨PUnit.unit, WithLp.toLp 2 v⟩)

/-- The framing of the loop at the centre of the cube: at the time `t` it takes `w` to `v`
exactly when `v` is `w` turned by `2πt`. -/
theorem centre_mem_fullTurnLoop (n : ℕ) (t : ℝ) (w v : Fin (n + 2) → ℝ) :
    centre n t w v ∈ (fullTurnLoop n).edge.1.2 0 ↔
      v = (planeRotation n (2 * Real.pi * t) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).mulVec w := by
  constructor
  · rintro ⟨z', hz', he⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have h := ((PBordFrGamma.mem_point_graph (n + 2) _).1 hz').2.2.2
    change rotateTotal _ (_, z'.2) = _ at e2
    rw [show z'.2 = ⟨PUnit.unit, WithLp.toLp 2 z'.1.2.2⟩ from h] at e2
    rw [e1] at e2
    have := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) => WithLp.ofLp e.2) e2
    exact this.symm
  · rintro rfl
    exact ⟨(((0, fun _ => 1 / 2, time t), (0, w)), ⟨PUnit.unit, WithLp.toLp 2 w⟩),
      (PBordFrGamma.mem_point_graph (n + 2) _).2 ⟨rfl, fun _ =>
        ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl, rfl⟩, rfl⟩

/-- A quarter of the way round, the first coordinate vector has become the second. -/
theorem quarter_turn (n : ℕ) :
    centre n (1 / 4) (Pi.single 0 1) (Pi.single 1 1) ∈ (fullTurnLoop n).edge.1.2 0 := by
  rw [centre_mem_fullTurnLoop]
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Matrix.mulVec_single_one]
  ext i
  obtain ⟨i, rfl⟩ := (firstTwoEquiv n).surjective i
  rw [show (0 : Fin (n + 2)) = firstTwoEquiv n (.inl 0) from rfl,
    show (1 : Fin (n + 2)) = firstTwoEquiv n (.inl 1) from rfl]
  obtain i | i := i
  · fin_cases i <;> simp [planeRotation, planeRotationMatrix]
  · simp [planeRotation, planeRotationMatrix]

/-- Half way round, the first two coordinate vectors are reversed. -/
theorem half_turn (n : ℕ) (j : Fin 2) :
    centre n (1 / 2) (Pi.single (Fin.castLE (Nat.le_add_left 2 n) j) 1)
        (Pi.single (Fin.castLE (Nat.le_add_left 2 n) j) (-1)) ∈
      (fullTurnLoop n).edge.1.2 0 := by
  rw [centre_mem_fullTurnLoop]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Matrix.mulVec_single_one]
  rw [show Fin.castLE (Nat.le_add_left 2 n) j = firstTwoEquiv n (.inl j) from Fin.ext rfl]
  ext i
  obtain ⟨i, rfl⟩ := (firstTwoEquiv n).surjective i
  obtain i | i := i
  · fin_cases i <;> fin_cases j <;> simp [planeRotation, planeRotationMatrix]
  · simp [planeRotation, planeRotationMatrix]

/-- At every time the coordinate vectors after the first two are fixed. -/
theorem other_coordinates_fixed (n : ℕ) (t : ℝ) (j : Fin n) :
    centre n t (Pi.single (j.natAdd 2 |>.cast (Nat.add_comm 2 n)) 1)
        (Pi.single (j.natAdd 2 |>.cast (Nat.add_comm 2 n)) 1) ∈
      (fullTurnLoop n).edge.1.2 0 := by
  rw [centre_mem_fullTurnLoop, Matrix.mulVec_single_one,
    show (j.natAdd 2).cast (Nat.add_comm 2 n) = firstTwoEquiv n (.inr j) from rfl]
  ext i
  obtain ⟨i, rfl⟩ := (firstTwoEquiv n).surjective i
  obtain i | i := i
  · simp [planeRotation, planeRotationMatrix]
  · simp [planeRotation, planeRotationMatrix, Pi.single_apply, Matrix.one_apply]

/-- Turning by an angle is trivial exactly at the whole turns, so the loop goes round once. -/
theorem planeRotation_eq_one_iff (n : ℕ) (θ : ℝ) :
    planeRotation n θ = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = θ := by
  rw [← Real.cos_eq_one_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun g : Matrix.orthogonalGroup (Fin (n + 2)) ℝ =>
      (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (firstTwoEquiv n (.inl 0))
        (firstTwoEquiv n (.inl 0))) h
    simpa [planeRotation, planeRotationMatrix] using this
  · have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    refine Subtype.ext ?_
    simp [planeRotation, planeRotationMatrix, h, hs, ← Matrix.one_fin_two]

/-- The rotations have determinant one: the loop lies in the special orthogonal group. -/
theorem det_planeRotation (n : ℕ) (θ : ℝ) :
    (planeRotation n θ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).det = 1 := by
  simp only [planeRotation, planeRotationMatrix, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The loop is not the constant loop. -/
theorem fullTurnLoop_ne_id (n : ℕ) :
    fullTurnLoop n ≠ SSet.Edge.id (PBordFrGamma.point (n + 2)) := fun h => by
  have h1 := half_turn n 0
  rw [h] at h1
  have := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) => WithLp.ofLp e.2 0)
    ((PBordFrGamma.mem_point_graph (n + 2) _).1 h1).2.2.2
  replace this : (Pi.single (0 : Fin (n + 2)) (-1 : ℝ) : Fin (n + 2) → ℝ) 0 =
      (Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) 0 := this
  norm_num at this

/-- The turn changes only the framing: the underlying family of manifolds is the constant
family at the point. -/
theorem forget_fullTurnLoop (n : ℕ) :
    StableStrTuple.forget (fullTurnLoop n).edge =
      StableStrTuple.forget (SSet.Edge.id (PBordFrGamma.point (n + 2))).edge :=
  StableStrTuple.forget_rotate _ _

/-- The loop is the image of the full turn, a simplex of the orthogonal group, under the action of
that group on the space of objects of the framed bordisms. -/
theorem fullTurnLoop_eq_smul (n : ℕ) :
    (fullTurnLoop n).edge =
      (((PBordFrGamma.mod (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (zeroIndex (n + 2)))).mod.smul.app
        (op ⦋1⦌) (fullTurn n, (SSet.Edge.id (PBordFrGamma.point (n + 2))).edge) :=
  rfl

/-- The rotations are those of the library in the plane of the coordinates `0` and `1`. -/
theorem planeRotation_eq_planeTurn (n : ℕ) (θ : ℝ) :
    (planeRotation n θ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) =
      SymmetryType.PlaneLift.planeTurn 0 1 θ := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  obtain ⟨k, rfl⟩ := (firstTwoEquiv n).surjective k
  have h0 : (0 : Fin (n + 2)) = firstTwoEquiv n (.inl 0) := rfl
  have h1 : (1 : Fin (n + 2)) = firstTwoEquiv n (.inl 1) := rfl
  funext i
  obtain ⟨i, rfl⟩ := (firstTwoEquiv n).surjective i
  rw [h0, h1]
  rcases k with k | k
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [SymmetryType.PlaneLift.planeTurn_mulVec_left ((firstTwoEquiv n).injective.ne (by simp))]
      rcases i with i | i
      · fin_cases i <;> simp [planeRotation, planeRotationMatrix]
      · simp [planeRotation, planeRotationMatrix]
    · rw [SymmetryType.PlaneLift.planeTurn_mulVec_right ((firstTwoEquiv n).injective.ne (by simp))]
      rcases i with i | i
      · fin_cases i <;> simp [planeRotation, planeRotationMatrix]
      · simp [planeRotation, planeRotationMatrix]
  · rw [SymmetryType.PlaneLift.planeTurn_mulVec_of_ne ((firstTwoEquiv n).injective.ne (by simp))
      ((firstTwoEquiv n).injective.ne (by simp))]
    rcases i with i | i
    · simp [planeRotation, planeRotationMatrix]
    · simp [planeRotation, planeRotationMatrix, Matrix.one_apply, Pi.single_apply]

/-- Turning by a sum of angles is turning twice. -/
theorem planeRotation_add (n : ℕ) (θ φ : ℝ) :
    planeRotation n (θ + φ) = planeRotation n θ * planeRotation n φ := by
  refine Subtype.ext ?_
  simp [planeRotation, planeRotationMatrix, Matrix.fromBlocks_multiply, Real.cos_add, Real.sin_add]
  ring_nf

/-- For a functor that comes from a natural transformation the map of spaces of objects is the
component of the transformation. -/
theorem valueOnObjects_ofNatTrans {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ B) :
    valueOnObjects (symmMonoidalFun.ofNatTrans F) = (F.app (1 : ℕ)).app (op (zeroIndex n)) := by
  ext q a
  refine (congrArg (fun g => ((fst (Functor.uncurry.obj A) _ ≫ Functor.uncurry.map F).app
      (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _)).app q
        (g.app q (a, ULift.up (Quot.mk _ (toZero (zeroIndex n))))))
    ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map_id _)).trans ?_
  rfl

/-- The identity functor keeps the full turn. -/
theorem map_id_fullTurnLoop (n : ℕ) :
    ((fullTurnLoop n).map
      (valueOnObjects (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 2) (n + 2)))))).edge =
      (fullTurnLoop n).edge := by
  exact congrArg (fun g => g.app (op ⦋1⦌) (fullTurnLoop n).edge)
    (valueOnObjects_ofNatTrans (𝟙 _))

/-- On an object the map of spaces of objects is evaluation of the functor at the object. -/
theorem valueOnObjects_app_eq_evalObj {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A B).Obj) (p : (A.obj (1 : ℕ)).Obj) :
    (valueOnObjects Z).app (op ⦋0⦌) p = (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z := by
  rw [symmMonoidalFun.evalObj_eq]
  show (Z.1 0 _).app _ _ = (Z.1 0 _).app _ _
  refine congrArg ((Z.1 0 _).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · refine Prod.ext ?_ rfl
    change p = ((A.obj (1 : ℕ)).obj (op (zeroIndex n))).map
      ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op p
    rw [show ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))

/-- At the point the map of spaces of objects is the evaluation at the point. -/
theorem valueOnObjects_app_point (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2))
    (Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj) :
    (valueOnObjects Z).app (op ⦋0⦌) (PBordFrGamma.point (n + 2)) =
      (PBordFrGamma.evalPoint (n + 2) C).app (op ⦋0⦌) Z :=
  valueOnObjects_app_eq_evalObj Z _

/-- A field theory carries the full turn to a loop that begins and ends at its value on the point,
the object of the target that it classifies. -/
theorem δ_map_fullTurnLoop (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2))
    (Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj) (i : Fin 2) :
    (C.obj (1 : ℕ)).core.δ i ((fullTurnLoop n).map (valueOnObjects Z)).edge =
      (PBordFrGamma.evalPoint (n + 2) C).app (op ⦋0⦌) Z := by
  rw [← valueOnObjects_app_point]
  fin_cases i
  · exact ((fullTurnLoop n).map (valueOnObjects Z)).tgt_eq
  · exact ((fullTurnLoop n).map (valueOnObjects Z)).src_eq

/-- In every target the loop of a field theory is the value of the generating loop of the plane
rotations acting on the framed point. -/
theorem map_fullTurnLoop_eq_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2))
    (Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj) :
    ((fullTurnLoop n).map (valueOnObjects Z)).edge =
      (valueOnObjects Z).app (op ⦋1⦌)
        ((((PBordFrGamma.mod (n + 2) (n + 2)).obj (1 : ℕ)).obj
          (op (zeroIndex (n + 2)))).mod.smul.app (op ⦋1⦌)
            (fullTurn n, (SSet.Edge.id (PBordFrGamma.point (n + 2))).edge)) :=
  rfl

end CobordismGeneral.RotationSanity
