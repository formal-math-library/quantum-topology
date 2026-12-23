import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.CobordismLow.DimensionTwo.Proofs.FullyDualizableValue
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Cover
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Part
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The values of theories of framed curves are objects with duals

A theory of framed curves in a symmetric monoidal complete Segal space has dualizable values at
all objects, by the dimension-one theorem.  So in a target in two directions the theories of
coloured curves, read in two directions, only meet objects with duals, whatever the target.

## Main results

* `CobordismProgram.Noncompact.isDualizable_evalAt_framedCurves`
* `CobordismProgram.Noncompact.mem_dualizableObjects_evalAt_curves`
* `CobordismProgram.Noncompact.mem_dualizableObjects_evalAt_colouredCurves`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge HigherBord
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast appendLast forgetAppendIso)
open HigherCat.NUpleSimplicialSpace (truncation objMap)

noncomputable section

namespace CobordismProgram.Noncompact

/-- **The values of a theory of framed curves are dualizable.** -/
theorem isDualizable_evalAt_framedCurves {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hT : IsSymmetricMonoidalComplete T)
    (Z : (coherentNat (Functor.uncurry.obj (PBordFrGamma 1 1)) (Functor.uncurry.obj T)) _⦋0⦌)
    (m : SegalGamma) (p : (((PBordFrGamma 1 1).obj m).obj (op (zeroIndex 1))) _⦋0⦌)
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    IsDualizable hT.1 (objMap (T.map g)
      ((coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma 1 1))
        (G := Functor.uncurry.obj T) ((m, op (zeroIndex 1)) : Local.Index 1) p).app (op ⦋0⦌)
        Z)) := by
  obtain ⟨c, hc⟩ := (DimensionOne.isWeakEquivalence_coreToContBord T hT).bijective_mapπ₀.2 (.mk Z)
  obtain ⟨Z', rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨D, F, hD, hDd, hv⟩ := exists_hasDualCells_value (n := 0) T hT Z'
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K ↦
    (hD.1 m).1.kanComplex_obj 0 K.unop
  obtain ⟨e, he⟩ := hv m (op (zeroIndex 1)) p
  have hval : SSet.π₀.mk (((F.app m).app (op (zeroIndex 1))).app (op ⦋0⦌) e) =
      SSet.π₀.mk ((coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma 1 1))
        (G := Functor.uncurry.obj T) ((m, op (zeroIndex 1)) : Local.Index 1) p).app
          (op ⦋0⦌) Z) := by
    refine he.trans (Eq.trans ?_ (π₀_mk_app_eq _ hc))
    exact congrArg SSet.π₀.mk (congrArg (fun t ↦ t.app (op ⦋0⦌) Z')
      (coherentNat.precomp_evalAt (G := Functor.uncurry.obj T)
        (symmMonoidalFun.pointCell (PBordFrGamma 1 1))
        ((m, op (zeroIndex 1)) : Local.Index 1) p)).symm
  refine (nonempty_hasRightDual_hoSymmMonoidal_iff hT.1
    (π₀_mk_app_eq ((T.map g).app (op (zeroIndex 1))) hval)).1 ?_
  refine Eq.mp (congrArg (IsDualizable hT.1) (congrArg (fun t ↦ (t.app (op (zeroIndex 1))).app
    (op ⦋0⦌) e) (F.naturality g))) ?_
  exact DualLink.isDualizable_objMap hD hT.1 F
    ((DualLink.hasDuals_iff_forall_isDualizable hD).1 (hDd.hasDuals kD) (objMap (D.map g) e))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- At an index with a zero appended the images of the values of a theory of framed curves read in
two directions are dualizable in the truncation. -/
theorem isDualizable_evalAt_curves_appendLast (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (m : SegalGamma)
    (q : ((forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)).obj
      (appendLast.obj ((m, op (zeroIndex 1)) : Local.Index 1))) _⦋0⦌)
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hC).1
      (objMap ((C ⋙ truncation 1 1).map g)
        ((coherentNat.evalAt (G := Functor.uncurry.obj C)
          (appendLast.obj ((m, op (zeroIndex 1)) : Local.Index 1)) q).app (op ⦋0⦌) Z)) := by
  let d : Local.Index 1 := (m, op (zeroIndex 1))
  let θ : Functor.uncurry.obj (PBordFrGamma 1 1) ⟶
      appendLast ⋙ forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1) :=
    Functor.whiskerRight forgetAppendIso.inv (Functor.uncurry.obj (PBordFrGamma 1 1))
  let read := coherentNat.reindex appendLast
      (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)) (Functor.uncurry.obj C) ≫
    coherentNat.precomp θ _
  have : IsIso (θ.app d) :=
    inferInstanceAs (IsIso ((Functor.uncurry.obj (PBordFrGamma 1 1)).map
      (forgetAppendIso.inv.app d)))
  obtain ⟨p, rfl⟩ : ∃ p, (θ.app d).app (op ⦋0⦌) p = q :=
    ⟨(inv (θ.app d)).app (op ⦋0⦌) q, by
      rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
      rfl⟩
  have e : read ≫ coherentNat.evalAt d p =
      coherentNat.evalAt (G := Functor.uncurry.obj C) (appendLast.obj d)
        ((θ.app d).app (op ⦋0⦌) p) := by
    rw [Category.assoc, coherentNat.precomp_evalAt]
    exact coherentNat.reindex_evalAt appendLast _ _ d _
  rw [← e]
  exact isDualizable_evalAt_framedCurves (Slices.isSymmetricMonoidalComplete_truncation hC)
    (read.app (op ⦋0⦌) Z) m p g

/-- The arrow to a vertex of an index. -/
abbrev vertexArrow (d : Local.Index 2) (v : zeroIndex 2 ⟶ d.2.unop) :
    d ⟶ ((d.1, op (zeroIndex 2)) : Local.Index 2) :=
  Prod.mkHom (𝟙 d.1) v.op

/-- The arrow to a vertex reads the vertex. -/
theorem uncurry_map_vertexArrow (d : Local.Index 2) (v : zeroIndex 2 ⟶ d.2.unop)
    (z : ((Functor.uncurry.obj C).obj d) _⦋0⦌) :
    ((Functor.uncurry.obj C).map (vertexArrow d v)).app (op ⦋0⦌) z =
      ((C.obj d.1).map v.op).app (op ⦋0⦌) z := by
  change ((C.map (𝟙 d.1)).app d.2 ≫ (C.obj d.1).map v.op).app (op ⦋0⦌) z = _
  rw [C.map_id]
  rfl

/-- **The vertices of the values of a theory of framed curves read in two directions are
dualizable.** -/
theorem mem_dualizableObjects_evalAt_curves (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (d : Local.Index 2)
    (x : ((forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)).obj d) _⦋0⦌)
    (v : zeroIndex 2 ⟶ d.2.unop) :
    ((C.obj d.1).map v.op).app (op ⦋0⦌)
        ((coherentNat.evalAt (G := Functor.uncurry.obj C) d x).app (op ⦋0⦌) Z) ∈
      dualizableObjects hC d.1 := by
  refine mem_dualizableObjects_congr hC
    ((coherentNat.π₀_mk_evalAt_map Z (vertexArrow d v) x).trans
      (congrArg SSet.π₀.mk (uncurry_map_vertexArrow d v _))) ?_
  generalize ((forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)).map
    (vertexArrow d v)).app (op ⦋0⦌) x = y
  intro g
  let deg : ((d.1, op (zeroIndex 2)) : Local.Index 2) ⟶
      appendLast.obj ((d.1, op (zeroIndex 1)) : Local.Index 1) :=
    Prod.mkHom (𝟙 d.1) (toZero truncIndex).op
  have h := coherentNat.π₀_mk_evalAt_map Z deg y
  refine (nonempty_hasRightDual_hoSymmMonoidal_iff
    (Slices.isSymmetricMonoidalComplete_truncation hC).1
    (π₀_mk_app_eq ((C.map g).app (op truncIndex)) (h.trans (congrArg SSet.π₀.mk ?_)))).1
      (isDualizable_evalAt_curves_appendLast hC Z d.1 _ g)
  change ((C.map (𝟙 d.1)).app _ ≫ (C.obj d.1).map (toZero truncIndex).op).app (op ⦋0⦌) _ = _
  rw [C.map_id]
  rfl

/-- Framed curves with one colour from a simplicial set of colours. -/
def colourCurves {K : SSet.{0}} (c : K _⦋0⦌) :
    Functor.uncurry.obj (PBordFrGamma 1 1) ⟶
      Functor.uncurry.obj (PBordFrGamma 1 1) ⊗ (Functor.const _).obj K :=
  CartesianMonoidalCategory.lift (𝟙 _)
    { app := fun _ ↦ SSet.const c
      naturality := fun _ _ _ ↦ by ext; rfl }

/-- **The vertices of the values of a theory of coloured curves are dualizable.** -/
theorem mem_dualizableObjects_evalAt_colouredCurves (hC : IsSymmetricMonoidalComplete C)
    {K : SSet.{0}}
    (Z : (coherentNat (Slices.curveTensor.obj K) (Functor.uncurry.obj C)) _⦋0⦌)
    (d : Local.Index 2) (x : ((Slices.curveTensor.obj K).obj d) _⦋0⦌)
    (v : zeroIndex 2 ⟶ d.2.unop) :
    ((C.obj d.1).map v.op).app (op ⦋0⦌)
        ((coherentNat.evalAt (G := Functor.uncurry.obj C) d x).app (op ⦋0⦌) Z) ∈
      dualizableObjects hC d.1 := by
  obtain ⟨p, c⟩ := x
  let s : forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1) ⟶ Slices.curveTensor.obj K :=
    Functor.whiskerLeft forgetLast (colourCurves c)
  have h := mem_dualizableObjects_evalAt_curves hC
    ((coherentNat.precomp s _).app (op ⦋0⦌) Z) d p v
  have hx : (s.app d).app (op ⦋0⦌) p = (p, c) := by
    refine Prod.ext rfl ?_
    change K.map _ c = c
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp
  rw [← hx]
  refine Eq.mp (congrArg (fun t ↦ ((C.obj d.1).map v.op).app (op ⦋0⦌) t ∈
    dualizableObjects hC d.1) ?_) h
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun t ↦ t.app (op ⦋0⦌) Z) (coherentNat.precomp_evalAt s d p))

end CobordismProgram.Noncompact
