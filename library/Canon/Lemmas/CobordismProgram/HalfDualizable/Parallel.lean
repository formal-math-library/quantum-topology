import Canon.Lemmas.CobordismProgram.HalfDualizable.SelfAdjoint

/-!
# Parallel 2-morphisms between labelled lines

In the full sub-(∞,2)-category on two copies of the object of the graded lines there are two
2-morphisms from each labelled line to itself, and for each pair of degrees there are a unit and
a counit.  The triangle identities are what singles out the inverse degrees.

## Main definitions and results

* `CobordismProgram.labelledLines k t`: the cells of the lines with labelled vertices.
* `CobordismProgram.exists_ne_parallel_lineHom`
* `CobordismProgram.exists_unit_counit_lineHom`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

variable {A : Type} [Monoid A]

/-- The cells of the lines with their vertices labelled by `t`. -/
def labelledLines (k : SimplexCategory) (t : Fin (k.len + 1) → Fin 2) :
    (lineNerve A).obj (op k) ⟶
      (twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
        (![lineObj A, lineObj A] p)).obj (op k) :=
  (linePairLevelsIso A).inv.app (op k) ≫ labelledCells _ lineTarget_subsingleton _ k t

/-- The labelled line of degree `x` is the arrow of degree `x` with labelled vertices. -/
theorem labelledArrow_lineHom (i j : Fin 2) (x : A)
    (f : (((truncation 1 1).obj (lineTarget A)).homSpace
      (![lineObj A, lineObj A] i) (![lineObj A, lineObj A] j)).Obj) (hf : HEq f (lineHom x)) :
    labelledArrow (lineTarget A) ![lineObj A, lineObj A] i j f =
      ((labelledLines (A := A) ⦋1⦌ ![i, j]).app (op ⦋0⦌)).app (op ⦋0⦌) (lineNerve.arrow x) := by
  fin_cases i <;> fin_cases j <;> cases eq_of_heq hf <;>
    refine (labelledArrow_eq_labelledCells _ lineTarget_subsingleton _ _ _ _).trans ?_ <;>
    rw [← levelPoint_lineHom x] <;>
    exact (congrArg (((labelledCells _ lineTarget_subsingleton _ _ _).app (op ⦋0⦌)).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (NatTrans.congr_app (linePairLevelsIso A).hom_inv_id (op ⦋1⦌)) (op ⦋0⦌)) (op ⦋0⦌)) _)).symm

/-- The edges of a labelled simplex are the labelled edges. -/
theorem edgeOf_labelledLines (v : Fin 5 → Fin 2) (ω : (((lineNerve A) _⦋4⦌) _⦋0⦌) _⦋0⦌)
    {i j : Fin 5} (h : i ≤ j) :
    edgeOf (twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
        (![lineObj A, lineObj A] p)) (((labelledLines ⦋4⦌ v).app (op ⦋0⦌)).app (op ⦋0⦌) ω) i j =
      ((labelledLines ⦋1⦌ ![v i, v j]).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgeOf (lineNerve A) ω i j) := by
  let θ := SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left
  have hθ : labelledLines (A := A) ⦋4⦌ v ≫ (twoObjects (lineTarget A) fun p =>
        ofTruncObj (lineTarget A) (![lineObj A, lineObj A] p)).map θ.op =
      (lineNerve A).map θ.op ≫ labelledLines ⦋1⦌ (v ∘ θ.toOrderHom) := by
    unfold labelledLines
    rw [Category.assoc, labelledCells_comp_map, ← Category.assoc, ← Category.assoc,
      (linePairLevelsIso A).inv.naturality]
  refine (congrArg (fun f : (lineNerve A).obj (op ⦋4⦌) ⟶ _ =>
    (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω) hθ).trans ?_
  refine congrArg (fun t => ((labelledLines ⦋1⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌)
    (edgeOf (lineNerve A) ω i j)) ?_
  refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
  show v (i ⊔ j) = v j
  rw [sup_eq_right.2 h]

/-- The zero map from a line to itself. -/
def zeroMap (l : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌) : (((lineNerve A) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  ({ obj := fun p q _ => lineNerve.entry l p q
     coeff := fun p q i j => decide (q ≤ p ∨ j ≤ i)
     obj_of_le := fun _ _ _ h => lineNerve.entry_of_le l h
     obj_mul_obj := fun _ _ _ _ h h' => lineNerve.entry_mul_entry l h h'
     coeff_of_le_left := fun _ _ _ _ h => decide_eq_true (Or.inl h)
     coeff_of_le_right := fun _ _ _ _ h => decide_eq_true (Or.inr h)
     coeff_and_left := by decide
     coeff_and_right := by decide
     obj_eq_of_coeff := fun _ _ _ _ _ _ => rfl } : LineCell A 1 1)

/-- The ends and the scalar of the zero map. -/
theorem zeroMap_spec (l : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.coeff (HoArrow.ofEdge (zeroMap l)) = false ∧
      (HoArrow.ofEdge (zeroMap l)).src = l ∧ (HoArrow.ofEdge (zeroMap l)).tgt = l := by
  refine ⟨?_, lineNerve.ext_point fun _ _ => rfl, lineNerve.ext_point fun _ _ => rfl⟩
  rw [lineNerve.coeff_ofEdge]
  rfl

/-- **Two 2-morphisms from a labelled line to itself**: the identity and the zero map. -/
theorem exists_ne_parallel_lineHom (x : A) :
    ∃ u v : HoArrow ((twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
        (![lineObj A, lineObj A] p)) _⦋1⦌),
      u.src = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
        u.tgt = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
        v.src = u.src ∧ v.tgt = u.tgt ∧ u ≠ v := by
  let l := lineNerve.arrow x
  obtain ⟨hw, hs, ht⟩ := zeroMap_spec l
  let w := HoArrow.ofEdge (zeroMap l)
  refine ⟨(HoArrow.id l).map (labelledLines ⦋1⦌ ![0, 1]), w.map (labelledLines ⦋1⦌ ![0, 1]),
    (labelledArrow_lineHom 0 1 x _ HEq.rfl).symm, (labelledArrow_lineHom 0 1 x _ HEq.rfl).symm,
    (HoArrow.src_map _ _).trans ((congrArg _ hs).trans
      (HoArrow.src_map (labelledLines ⦋1⦌ ![0, 1]) (HoArrow.id l)).symm),
    (HoArrow.tgt_map _ _).trans ((congrArg _ ht).trans
      (HoArrow.tgt_map (labelledLines ⦋1⦌ ![0, 1]) (HoArrow.id l)).symm), fun e => ?_⟩
  let ψ : (twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
      (![lineObj A, lineObj A] p)).obj (op ⦋1⦌) ⟶ (lineNerve A).obj (op ⦋1⦌) :=
    (twoObjectsFst _ _).app (op ⦋1⦌) ≫ (linePairLevelsIso A).hom.app (op ⦋1⦌)
  have hψ : labelledLines ⦋1⦌ ![0, 1] ≫ ψ = 𝟙 _ := by
    simp only [labelledLines, ψ, Category.assoc, reassoc_of% labelledCells_comp_twoObjectsFst]
    exact NatTrans.congr_app (linePairLevelsIso A).inv_hom_id (op ⦋1⦌)
  have e' := congrArg (fun u => lineNerve.coeff (u.map ψ)) e
  have hz : ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌))
      (((labelledLines ⦋1⦌ ![0, 1]).app (op ⦋1⦌)).app (op ⦋0⦌) (zeroMap l)) = zeroMap l :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hψ (op ⦋1⦌)) (op ⦋0⦌)) _
  simp only [HoArrow.map_id_arrow, w, HoArrow.map_ofEdge] at e'
  rw [lineNerve.coeff_id, hz, hw] at e'
  exact Bool.noConfusion e'

/-- **A unit and a counit for every pair of degrees.** -/
theorem exists_unit_counit_lineHom (x y : A) :
    let Y := twoObjects (lineTarget A) fun p => ofTruncObj (lineTarget A)
      (![lineObj A, lineObj A] p)
    ∃ (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (Y _⦋1⦌)),
      edgeOf Y ω 1 2 = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 0 1 (lineHom x) ∧
        edgeOf Y ω 2 3 = labelledArrow (lineTarget A) ![lineObj A, lineObj A] 1 0 (lineHom y) ∧
        η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
        ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 := by
  intro Y
  let v : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]
  let ω := lineNerve.point (MonoidChain.ofList [y, x, y, x] 4)
  obtain ⟨h01, h12, h23, h34⟩ := MonoidChain.ofList_four_entries y x y x
  obtain ⟨η, hη, hη'⟩ := lineNerve.exists_src_tgt (edgeOf (lineNerve A) ω 1 1)
    (edgeOf (lineNerve A) ω 1 3)
  obtain ⟨ε, hε, hε'⟩ := lineNerve.exists_src_tgt (edgeOf (lineNerve A) ω 0 2)
    (edgeOf (lineNerve A) ω 2 2)
  have hl : edgeOf (lineNerve A) ω 1 2 = lineNerve.arrow x := lineNerve.ext_one (by
    rw [lineNerve.entry_edgeOf _ (by decide), lineNerve.entry_arrow, lineNerve.entry_point, h12])
  have hr : edgeOf (lineNerve A) ω 2 3 = lineNerve.arrow y := lineNerve.ext_one (by
    rw [lineNerve.entry_edgeOf _ (by decide), lineNerve.entry_arrow, lineNerve.entry_point, h23])
  refine ⟨((labelledLines ⦋4⦌ v).app (op ⦋0⦌)).app (op ⦋0⦌) ω,
    η.map (labelledLines ⦋1⦌ ![v 1, v 3]), ε.map (labelledLines ⦋1⦌ ![v 0, v 2]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (edgeOf_labelledLines v ω (by decide)).trans ((congrArg _ hl).trans
      (labelledArrow_lineHom 0 1 x _ HEq.rfl).symm)
  · exact (edgeOf_labelledLines v ω (by decide)).trans ((congrArg _ hr).trans
      (labelledArrow_lineHom 1 0 y _ HEq.rfl).symm)
  · exact (congrArg _ hη).trans (edgeOf_labelledLines v ω (i := 1) (j := 1) le_rfl).symm
  · exact (congrArg _ hη').trans (edgeOf_labelledLines v ω (i := 1) (j := 3) (by decide)).symm
  · exact (congrArg _ hε).trans (edgeOf_labelledLines v ω (i := 0) (j := 2) (by decide)).symm
  · exact (congrArg _ hε').trans (edgeOf_labelledLines v ω (i := 2) (j := 2) le_rfl).symm

end CobordismProgram
