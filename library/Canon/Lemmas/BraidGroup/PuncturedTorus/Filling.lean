/-
Filling in the puncture: the braid group of the closed torus.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.ClosedTorus
import Canon.Lemmas.BraidGroup.PuncturedTorus.StandardRelations
import Canon.Lemmas.Topology.UnorderedConfiguration
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The braid group of the closed torus

Filling in the puncture gives a homomorphism `fill` from the braid group of the punctured torus to
that of the closed one, which takes a loop of real coordinates to the same loop. The closed torus
acts on itself by translations, so the loop that translates a configuration once along a cycle is
central (`commute_diagonalLoop`); it is the product of the vertical loops of the points, so the
standard loops of the closed torus satisfy the relations of the presented elliptic braid group
(`exists_torusBraidGroup_hom_loops`).
-/

open EllipticBraid EllipticBraidRelations unitInterval

noncomputable section

namespace PuncturedTorusBraid

variable {hole : Prop} {m n : ℕ}

/-- The inclusion of the punctured torus in the closed one. -/
def fillPoint (p : PuncturedTorus True) : PuncturedTorus False :=
  ⟨p.1, False.elim⟩

/-- Filling in the puncture, on configurations. -/
def fillConfig (n : ℕ) : C(UnorderedConfigurationSpace (Fin n) (PuncturedTorus True),
    UnorderedConfigurationSpace (Fin n) (PuncturedTorus False)) :=
  ⟨UnorderedConfigurationSpace.map fillPoint fun _ _ h => Subtype.ext (congrArg (·.1) h),
    UnorderedConfigurationSpace.continuous_map (continuous_subtype_val.subtype_mk _) _⟩

/-- Filling in the puncture, on braid groups. -/
def fill (n : ℕ) : PuncturedTorusBraidGroup True n →* PuncturedTorusBraidGroup False n :=
  FundamentalGroup.mapOfEq (fillConfig n) (x := EllipticBraid.basepoint True n)
    (y := EllipticBraid.basepoint False n) rfl

/-- A loop of real coordinates is filled to the same loop. -/
theorem fill_loopOfFamily (f : I → Fin n → ℝ × ℝ) (hc : Continuous f)
    (h : ∀ t, IsAdmissible (f t)) (p : Equiv.Perm (Fin n)) (h₀ : f 0 = basePoints n)
    (h₁ : ∀ i, torusPoint (f 1 i) = torusPoint (basePoints n (p i))) :
    fill n (loopOfFamily True f hc h p h₀ h₁) = loopOfFamily False f hc h p h₀ h₁ := by
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  rfl

/-- The exchanges are filled to the exchanges. -/
theorem fill_exchange (i : Fin (n - 1)) : fill n (exchange True i) = exchange False i :=
  fill_loopOfFamily _ _ _ _ _ _

/-- The horizontal loops are filled to the horizontal loops. -/
theorem fill_horizontalLoop (j : Fin n) : fill n (horizontalLoop True j) = horizontalLoop False j :=
  fill_loopOfFamily _ _ _ _ _ _

/-- The vertical loops are filled to the vertical loops. -/
theorem fill_verticalLoop (j : Fin n) : fill n (verticalLoop True j) = verticalLoop False j :=
  fill_loopOfFamily _ _ _ _ _ _

/-- The coordinates of the base points translated together upwards by `t`. -/
def diagonalPoints (n : ℕ) (t : ℝ) (j : Fin n) : ℝ × ℝ :=
  basePoints n j + t • ((0, 1) : ℝ × ℝ)

/-- The translated base points are admissible. -/
theorem isAdmissible_diagonal (n : ℕ) (t : ℝ) : IsAdmissible (diagonalPoints n t) := by
  have e : ∀ j, (diagonalPoints n t j).1 = (basePoints n j).1 := fun j => by
    simp [diagonalPoints]
  refine ⟨fun i h => coe_ne_zero (basePoints_mem i).1 (e i ▸ congrArg Prod.fst h), fun i j h => ?_⟩
  by_contra hne
  exact coe_ne_coe (basePoints_mem i).1 (basePoints_mem j).1 (basePoints_ne hne).1
    (by rw [← e, ← e]; exact congrArg Prod.fst h)

/-- The loop in which all points go once upwards together. -/
def diagonalLoop (punctured : Prop) (n : ℕ) : PuncturedTorusBraidGroup punctured n :=
  loopOfFamily punctured (fun t : I => diagonalPoints n t)
    (continuous_pi fun j => by unfold diagonalPoints; fun_prop)
    (fun t => isAdmissible_diagonal n t) 1
    (funext fun j => by simp [diagonalPoints])
    fun j => by simp [diagonalPoints, torusPoint]

/-- Translation of the points of a configuration of the closed torus. -/
def shiftTuple (v : UnitAddCircle × UnitAddCircle)
    (w : TopCat.configurationSpace (Fin n) (PuncturedTorus False)) :
    TopCat.configurationSpace (Fin n) (PuncturedTorus False) :=
  ⟨fun i => ⟨(w.1 i).1 + v, False.elim⟩,
    fun _ _ h => w.2 (Subtype.ext (add_right_cancel (congrArg (·.1) h)))⟩

/-- Translation of the configurations of the closed torus. -/
def shiftConfig (v : UnitAddCircle × UnitAddCircle) :
    UnorderedConfigurationSpace (Fin n) (PuncturedTorus False) →
      UnorderedConfigurationSpace (Fin n) (PuncturedTorus False) :=
  UnorderedConfigurationSpace.descend (fun w => UnorderedConfigurationSpace.mk (shiftTuple v w))
    fun τ _w => (UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨τ, rfl⟩).symm

/-- Translation is continuous in the vector and the configuration. -/
theorem continuous_shiftConfig :
    Continuous fun q : (UnitAddCircle × UnitAddCircle) ×
      UnorderedConfigurationSpace (Fin n) (PuncturedTorus False) => shiftConfig q.1 q.2 :=
  UnorderedConfigurationSpace.continuous_descend_prod
    (f := fun v w => UnorderedConfigurationSpace.mk (shiftTuple v w)) _ <|
    UnorderedConfigurationSpace.continuous_mk.comp <|
      UnorderedConfigurationSpace.continuous_tuple fun i =>
        ((continuous_subtype_val.comp
          ((UnorderedConfigurationSpace.continuous_entry i).comp continuous_snd)).add
            continuous_fst).subtype_mk _

/-- The common translation once upwards is central in the braid group of the closed torus. -/
theorem commute_diagonalLoop (g : PuncturedTorusBraidGroup False n) :
    Commute (diagonalLoop False n) g := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  let U := UnorderedConfigurationSpace (Fin n) (PuncturedTorus False)
  let up : ℝ → UnitAddCircle × UnitAddCircle := fun s => (0, (s : UnitAddCircle))
  have hup : Continuous up := continuous_const.prodMk (AddCircle.continuous_mk' 1)
  have hz : ∀ S : U, shiftConfig 0 S = S := fun S => by
    obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective S
    exact congrArg UnorderedConfigurationSpace.mk
      (Subtype.ext (funext fun i => Subtype.ext (add_zero (w.1 i).1)))
  let H : (ContinuousMap.id U).Homotopy (ContinuousMap.id U) :=
    { toFun := fun q => shiftConfig (up q.1) q.2
      continuous_toFun := continuous_shiftConfig.comp
        (((hup.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun S => by simpa [up, ← Prod.zero_eq_mk] using hz S
      map_one_left := fun S => by simpa [up, AddCircle.coe_period, ← Prod.zero_eq_mk] using hz S }
  have h := Path.Homotopic.map_trans_evalAt H p
  have hd : diagonalLoop False n = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (H.evalAt (EllipticBraid.basepoint False n))) := by
    refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => congrArg (Quot.mk _) (Subtype.ext (funext fun i =>
        Subtype.ext ?_)))))
    simp [diagonalPoints, torusPoint, shiftTuple, up]
  rw [hd]
  have hp : Path.map p (map_continuous (ContinuousMap.id U)) = p := Path.ext rfl
  rw [hp] at h
  exact (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
    ((Path.Homotopic.Quotient.eq.2 h).trans (Path.Homotopic.Quotient.mk_trans _ _))

/-- The loop of all points upwards is the product of the vertical loops of the points. -/
theorem diagonalLoop_eq_cls :
    diagonalLoop hole (m + 1) = cls hole (baseCoord m) (moveBy 1 0 (baseCoord m)) := by
  have hV : ∀ t : ℝ, turnCoord (diagonalPoints (m + 1) t) =
      fun j => ((baseCoord m j).1 + t, (baseCoord m j).2) := by
    intro t
    funext j
    simp [turnCoord, diagonalPoints, EllipticBraid.basePoints, baseCoord]
  refine (loopOfFamily_eq_cls (admissible_yOrdered 1) (convex_yOrdered 1) _ _ _ _ _ _
    fun t => ⟨fun j => ?_, fun i j h => ?_⟩).trans ?_
  · simpa [hV, flipCoord, baseCoord] using baseCoord_mem_Ioo j
  · simpa [hV, flipCoord, baseCoord] using baseCoord_lt h
  · rw [Set.Icc.coe_zero, Set.Icc.coe_one, hV, hV]
    congr 1
    · funext j; simp
    · funext j; simp [moveBy]

/-- The loop generators numbered from the last point are the loops of the points. -/
theorem loopGen_fromLast (i : ℕ) (hi : i ≤ m) :
    loopGen (fromLast fun l : Fin m => exchange hole (n := m + 1) l)
        (horizontalLoop hole (Fin.last m)) i =
          horizontalLoop hole (⟨m - i, by omega⟩ : Fin (m + 1)) ∧
      loopGen (fromLast fun l : Fin m => exchange hole (n := m + 1) l)
        (verticalLoop hole (Fin.last m)) i =
          verticalLoop hole (⟨m - i, by omega⟩ : Fin (m + 1)) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have e : (⟨m - (i + 1), by omega⟩ : Fin (m + 1)) = (⟨m - 1 - i, by omega⟩ : Fin m).castSucc :=
      Fin.ext (by simp; omega)
    have e' : (⟨m - i, by omega⟩ : Fin (m + 1)) = (⟨m - 1 - i, by omega⟩ : Fin m).succ :=
      Fin.ext (by simp; omega)
    rw [loopGen_succ, loopGen_succ, (ih (by omega)).1, (ih (by omega)).2,
      fromLast_of_lt _ (by omega : i < m), e, e', horizontalLoop_castSucc, verticalLoop_castSucc]
    exact ⟨rfl, rfl⟩

/-- The products of the vertical loops are common translations. -/
theorem loopProd_eq_cls (l : ℕ) (hl : l ≤ m + 1) :
    loopProd (fromLast fun i : Fin m => exchange hole (n := m + 1) i)
        (verticalLoop hole (Fin.last m)) l =
      cls hole (baseCoord m)
        (moveBy (fun j : Fin (m + 1) => if m < (j : ℕ) + l then 1 else 0) 0 (baseCoord m)) := by
  induction l with
  | zero =>
    rw [loopProd_zero, show (fun j : Fin (m + 1) => if m < (j : ℕ) + 0 then (1 : ℤ) else 0) = 0 from
      funext fun j => if_neg (by omega)]
    rw [moveBy_zero, cls_self]
  | succ l ih =>
    rw [loopProd_succ, ih (by omega), (loopGen_fromLast l (by omega)).2, verticalLoop_eq_cls,
      ← cls_moveBy_add_zero]
    refine congrArg (fun k => cls hole (baseCoord m) (moveBy k 0 (baseCoord m)))
      (funext fun j => ?_)
    simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- On the closed torus the product of all vertical loops is central. -/
theorem commute_loopProd (g : PuncturedTorusBraidGroup False (m + 1)) :
    Commute (loopProd (fromLast fun i : Fin m => exchange False (n := m + 1) i)
      (verticalLoop False (Fin.last m)) (m + 1)) g := by
  have e : (fun j : Fin (m + 1) => if m < (j : ℕ) + (m + 1) then (1 : ℤ) else 0) = 1 :=
    funext fun j => if_pos (by omega)
  rw [loopProd_eq_cls (m + 1) le_rfl, e, ← diagonalLoop_eq_cls]
  exact commute_diagonalLoop g

/-- The standard loops of the torus satisfy the relations of the standard generators. -/
theorem standardRel (m : ℕ) :
    GenRel (fun i : Fin m => exchange hole (n := m + 1) i) (horizontalLoop hole (Fin.last m))
      (verticalLoop hole (Fin.last m)) where
  braid := ⟨fun i j h => exchange_comm i j h, fun i j h => exchange_braid i j h⟩
  comm_x i h := horizontalLoop_comm i fun e => by
    have := congrArg Fin.val e; simp at this; omega
  comm_y i h := verticalLoop_comm i fun e => by
    have := congrArg Fin.val e; simp at this; omega
  refl_x i h := by
    have := horizontalLoop_reflection (hole := hole) i (Fin.ext (by simpa using h))
    simpa only [Commute, SemiconjBy, ← mul_assoc] using this
  refl_y i h := by
    have := verticalLoop_reflection (hole := hole) i (Fin.ext (by simpa using h))
    simpa only [Commute, SemiconjBy, ← mul_assoc] using this
  cross i h := by
    simpa only [← mul_assoc] using verticalLoop_cross (hole := hole) i (Fin.ext (by simpa using h))

/-- The presented elliptic braid group maps to the braid group of the closed torus, the
generators to the standard loops numbered from the last point. -/
theorem exists_torusBraidGroup_hom_loops (m : ℕ) :
    ∃ ρ : TorusBraidGroup (m + 1) →* PuncturedTorusBraidGroup False (m + 1),
      (∀ i : Fin (m + 1 - 1), ρ (TorusBraidGroup.T i) =
        exchange False (⟨m - 1 - i, by omega⟩ : Fin (m + 1 - 1))) ∧
      ∀ j : Fin (m + 1), ρ (TorusBraidGroup.X j) = horizontalLoop False j.rev ∧
        ρ (TorusBraidGroup.Y j) = verticalLoop False j.rev := by
  obtain ⟨ρ, hT, hXY⟩ := (standardRel (hole := False) m).exists_torusBraidGroup_hom_of_commute
    (commute_loopProd _)
  refine ⟨ρ, hT, fun j => ?_⟩
  have hj : (⟨m - j, by omega⟩ : Fin (m + 1)) = j.rev := Fin.ext (by simp [Fin.val_rev])
  obtain ⟨gx, gy⟩ := loopGen_fromLast (hole := False) (m := m) j (by omega)
  exact ⟨(hXY j).1.trans (gx.trans (by rw [hj])), (hXY j).2.trans (gy.trans (by rw [hj]))⟩

end PuncturedTorusBraid

end
