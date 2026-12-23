import Canon.HigherCat.DualizableObject
import Canon.Lemmas.CobordismProgram.MonotoneSquareHo
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.HoArrowUnit

/-!
# Adjunctions on the two objects of the 2-category with 2-morphisms in one direction

In the 2-category of the unit and `Z` with the 2-morphisms going upwards, the adjunction of
`Z ⟶ 1` and `1 ⟶ Z` is an adjunction in the full sub-(∞,2)-category on the two objects.  A
2-morphism is determined by its ends, and in neither 2-category is the counit of an adjunction
an endomorphism of a composite through `Z` of the unit.

## Main definitions

* `CobordismProgram.counitModel.labels`: the two objects.
* `CobordismProgram.counitModel.chain`: a chain of two 1-morphisms, as a triangle of the levels.

## Main results

* `CobordismProgram.counitModel.exists_adjunction`
* `CobordismProgram.counitModel.eq_of_ends`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.monotoneSquareHo HigherCat.monotoneSquareNerve

namespace CobordismProgram.counitModel

variable {up : Bool}

/-- The objects `Z` and the unit, as the two labels. -/
def labels (up : Bool) : Fin 2 → (target up).Obj := ![object up false, object up true]

/-- A chain of two 1-morphisms, as a triangle of the levels. -/
def chain (up : Bool) (d : ZeroLineChain 2) : ((pairLevels (target up) _⦋2⦌) _⦋0⦌) _⦋0⦌ :=
  chainPoint up d

/-- The two labels are all the objects, so the sub-(∞,2)-category on them is everything. -/
theorem isIso_twoObjectsFst_labels : IsIso (twoObjectsFst (target up) (labels up)) := by
  refine isIso_twoObjectsFst _ _ (fun k => hasConstantPaths_discrete _) fun k => ?_
  have : ∀ d, IsIso (((labelPoints (target up) (labels up)).app k).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun i j hij => ?_, fun c => ?_⟩
    · have hv := congrArg (fun z : MonoidChain (monotoneSquares up 0 (k.unop 0).len) 1 =>
        (z.1 0 1).1.val 0 0 0 0) hij
      have key : ∀ i : Fin 2, ((show MonoidChain (monotoneSquares up 0 (k.unop 0).len) 1 from
          ((labelPoints (target up) (labels up)).app k).app d i).1 0 1).1.val 0 0 0 0 =
            ![false, true] i := fun i => by fin_cases i <;> rfl
      exact (show ∀ i j : Fin 2, ![false, true] i = ![false, true] j → i = j by decide) i j
        ((key i).symm.trans (hv.trans (key j)))
    · let z := ((show MonoidChain (monotoneSquares up 0 (k.unop 0).len) 1 from c).1 0 1)
      refine ⟨(if z.1.val 0 0 0 0 then 1 else 0 : Fin 2), ?_⟩
      refine MonoidChain.ext_one (M := monotoneSquares up 0 (k.unop 0).len)
        (monotoneSquares.ext_of_zero ?_)
      by_cases hz : z.1.val 0 0 0 0 = true
      · rw [if_pos hz]
        exact hz.symm
      · rw [if_neg hz]
        exact (Bool.eq_false_iff.2 hz).symm
  exact NatIso.isIso_of_isIso_app _

/-- The image of the triangle `0, 1, 2` of a simplex with labels. -/
noncomputable def image (a : Fin 2 → (target up).Obj)
    (ω : (((twoObjects (target up) a) _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    ((monotoneSquareNerve up _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
  (((twoObjectsFst (target up) a).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω

/-- Forgetting the labels takes a triangle of a simplex to that triangle of the image. -/
theorem triangleOf_image (a : Fin 2 → (target up).Obj)
    (ω : (((twoObjects (target up) a) _⦋4⦌) _⦋0⦌) _⦋0⦌) (i j k : Fin 5) :
    (((twoObjectsFst (target up) a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf (twoObjects (target up) a) ω i j k) =
      triangleOf (monotoneSquareNerve up) (image a ω) i j k :=
  (triangleOf_map (twoObjectsFst (target up) a) ω i j k).symm

/-- A 2-morphism of the levels is determined by its ends. -/
theorem eq_of_ends (e e' : HoArrow (monotoneSquareNerve true _⦋1⦌)) (hs : e.src = e'.src)
    (ht : e.tgt = e'.tgt) : e = e' := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve true _⦋1⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow true 1 1).obj (op ⦋0⦌))) e
  obtain ⟨c', rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve true _⦋1⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow true 1 1).obj (op ⦋0⦌))) e'
  refine congrArg HoArrow.ofEdge (ext_val fun a b u v => ?_)
  have h₀ : (square c).val a b 0 0 = (square c').val a b 0 0 :=
    congrArg (fun z : ((monotoneSquareNerve true _⦋1⦌) _⦋0⦌) _⦋0⦌ =>
      (square z).val a b 0 0) hs
  have h₁ : (square c).val a b 1 1 = (square c').val a b 1 1 :=
    congrArg (fun z : ((monotoneSquareNerve true _⦋1⦌) _⦋0⦌) _⦋0⦌ =>
      (square z).val a b 0 0) ht
  have hm := ((show MonoidChain (monotoneSquares true 1 1) 1 from c).1 0 1).2
  have hm' := ((show MonoidChain (monotoneSquares true 1 1) 1 from c').1 0 1).2
  fin_cases u <;> fin_cases v
  · exact h₀
  · exact (hm a b 0 1 (by decide)).trans (h₀.trans (hm' a b 0 1 (by decide)).symm)
  · exact ((square c).symm₂ a b 1 0).trans (((hm a b 0 1 (by decide)).trans
      (h₀.trans (hm' a b 0 1 (by decide)).symm)).trans ((square c').symm₂ a b 1 0).symm)
  · exact h₁

/-- With the 2-morphisms going upwards `Z ⟶ 1` is left adjoint to `1 ⟶ Z` in the
sub-(∞,2)-category on the two objects. -/
theorem exists_adjunction :
    ∃ (ω : (((twoObjects (target true) (labels true)) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((twoObjects (target true) (labels true)) _⦋1⦌)),
      IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects (target true) (labels true)) ω η ε ∧
        image (labels true) ω = fourChain ∧
        (ε.map ((twoObjectsFst (target true) (labels true)).app (op ⦋1⦌))).src =
          chainPoint true (ZeroLineChain.alternating 1 true true false) ∧
        (ε.map ((twoObjectsFst (target true) (labels true)).app (op ⦋1⦌))).tgt =
          chainPoint true (ZeroLineChain.alternating 1 true true true) := by
  let φ : twoObjects (target true) (labels true) ⟶ monotoneSquareNerve true :=
    twoObjectsFst (target true) (labels true)
  have : IsIso φ := isIso_twoObjectsFst_labels
  obtain ⟨η, ε, h⟩ :=
    (unitCounitCell_iff_exists_unitCounitCellOf fourChain).1 unitCounitCell_fourChain
  let ψ : monotoneSquareNerve true ⟶ twoObjects (target true) (labels true) := inv φ
  have hψ : ψ ≫ φ = 𝟙 _ := IsIso.inv_hom_id φ
  have h' := h.map ψ
  have back : ∀ (i : ℕ) (z : ((monotoneSquareNerve true _⦋i⦌) _⦋0⦌) _⦋0⦌),
      ((φ.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((ψ.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) = z := fun i z =>
    congrArg (fun t => ((t.app (op ⦋i⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) hψ
  refine ⟨_, _, _, h', back 4 _, ?_, ?_⟩
  · rw [HoArrow.src_map, HoArrow.src_map]
    refine (back 1 ε.src).trans ((UnitCounitCellOf.ends h).2.2.1.trans ?_)
    exact ext_val (by decide)
  · rw [HoArrow.tgt_map, HoArrow.tgt_map]
    refine (back 1 ε.tgt).trans ((UnitCounitCellOf.ends h).2.2.2.trans ?_)
    exact ext_val (by decide)

/-- An isomorphism of triangles fixes the vertices: a vertex of the source triangle of a
simplex has the value of the target at that place. -/
theorem vertex_eq {a : Fin 2 → (target up).Obj}
    {ω : (((twoObjects (target up) a) _⦋4⦌) _⦋0⦌) _⦋0⦌} (W : HoArrow (monotoneSquareNerve up _⦋2⦌))
    {i j k : Fin 5} (hij : i ≤ j) (hjk : j ≤ k)
    (hs : W.src = triangleOf (monotoneSquareNerve up) (image a ω) i j k) (m : Fin 3) :
    (square (image a ω)).val (![i, j, k] m) (![i, j, k] m) 0 0 =
      (square W.tgt).val m m 0 0 := by
  refine Eq.trans ?_ (object_eq W m)
  rw [hs]
  have key : ∀ m : Fin 3, ![i, j, k] m = ![i, i ⊔ j, i ⊔ j ⊔ k] m := by
    rw [sup_eq_right.2 hij, sup_eq_right.2 hjk]
    exact fun _ => rfl
  rw [key m]
  fin_cases m <;> rfl

/-- With the 2-morphisms going downwards the left adjoint of an adjunction does not go from `Z`
to the unit. -/
theorem not_adjunction_down {a : Fin 2 → (target false).Obj}
    {ω : (((twoObjects (target false) a) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow ((twoObjects (target false) a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects (target false) a) ω η ε)
    (h₁ : (square (image a ω)).val 1 1 0 0 = false)
    (h₂ : (square (image a ω)).val 2 2 0 0 = true) : False :=
  not_isAdjointPair (l := edgeOf (monotoneSquareNerve false) (image a ω) 1 2)
    (r := edgeOf (monotoneSquareNerve false) (image a ω) 2 3) h₁ h₂
    ⟨_, (unitCounitCell_iff_exists_unitCounitCellOf _).2
        ⟨_, _, UnitCounitCellOf.map (twoObjectsFst (target false) a) h⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩

/-- With the 2-morphisms going upwards the left adjoint of an adjunction does not go from the
unit to `Z`. -/
theorem not_adjunction_up {a : Fin 2 → (target true).Obj}
    {ω : (((twoObjects (target true) a) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow ((twoObjects (target true) a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects (target true) a) ω η ε)
    (h₁ : (square (image a ω)).val 1 1 0 0 = true)
    (h₂ : (square (image a ω)).val 2 2 0 0 = false) : False :=
  not_isAdjointPair_up (l := edgeOf (monotoneSquareNerve true) (image a ω) 1 2)
    (r := edgeOf (monotoneSquareNerve true) (image a ω) 2 3) h₁ h₂
    ⟨_, (unitCounitCell_iff_exists_unitCounitCellOf _).2
        ⟨_, _, UnitCounitCellOf.map (twoObjectsFst (target true) a) h⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩

/-- With the 2-morphisms going upwards a 2-morphism out of an arrow with value `true` ends at
one with value `true`. -/
theorem tgt_val_true (e : HoArrow (monotoneSquareNerve true _⦋1⦌))
    (h : (square e.src).val 0 1 0 0 = true) : (square e.tgt).val 0 1 0 0 = true :=
  tgt_of_src e 0 1 h

end CobordismProgram.counitModel
