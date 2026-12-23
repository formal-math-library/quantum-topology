import Canon.CobordismSingularities.Link.Sanity
import Canon.CobordismSingularities.LoopMorphisms.Sanity
import Canon.CobordismSingularities.Structured.FreeBoundaryAction.Sanity
import Canon.CobordismSingularities.Structured.LoopTheories
import Canon.CobordismSingularities.Structured.LoopTheorySpaces
import Canon.Bordism.Higher.BordFrGamma.Sanity
import Canon.CobordismSingularities.Structured.Suspension.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.CobordismSingularities.CubeAdjunct
import Canon.Lemmas.CobordismSingularities.SignedCountTheory
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Tests for the spaces of framed theories with values in a looping

* With no looping the theories are the symmetric monoidal functors out of the framed bordisms and
  out of the bordisms with free boundary, `O(d)` acting as the matrices `diag(g, 1)` of `O(d + 1)`.
* A strict theory is a natural map to the looping at the unit of the target, with the value of the
  theory at the point.
* With values in a symmetric monoidal complete target the theories form Kan complexes, and with
  values in the integers, a target with duals, the signed count is a theory with value `1` at the
  point and `-1` at the negative point.
* A strict theory takes a cell of length zero in a looped direction to the unit, and some theory
  takes a full cell off the unit.
* The translate by `g` of a strict theory takes a cell to the value at its translate by `g⁻¹`, and
  the universal framed theory is moved by every matrix of `O(d + 1)` other than the unit one.
* The action of `O(d)` on the framed theories is that of `O(d + 1)`, restricted along
  `g ↦ diag(g, 1)`.
* Restriction to empty free boundary commutes with the actions; the universal theory with free
  boundary restricts to the interior as the point with empty free boundary, and takes the
  half-interval, a 1-morphism to its boundary, off the unit.
-/

namespace CobordismSingularities.LoopTheorySpacesSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord
open LoopMorphismsSanity (generator not_looped_id not_outOfUnit_id)

/-- The direction after the looped ones. -/
abbrev loopDirection {n k d : ℕ} (e : k + (d + 1) = n) : Fin n := ⟨k, by omega⟩

/-- A map of multi-indices from the zero one to the last entries of the looped cell. -/
def fromZero {n k d : ℕ} (e : k + (d + 1) = n) :
    zeroIndex (d + 1) ⟶ (lastDirections e).obj (morphismIndex n k) :=
  fun _ => SimplexCategory.const _ _ 0

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n)

/-- The suspension of the framed bordisms with the action of `O(d + 1)`. -/
noncomputable abbrev framedFull :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing (d + 1)) :=
  framedSuspensionOf k d e (PBordFrGamma.mod (d + 1) (d + 1))

/-- The framed bordisms with the action of `O(d)`, as a diagram. -/
noncomputable abbrev framedDiagram :
    SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d) :=
  Functor.uncurry.obj (framedBlockMod d)

/-- The bordisms with free boundary with the action of `O(d)`, as a diagram. -/
noncomputable abbrev boundaryDiagram :
    SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d) :=
  Functor.uncurry.obj (halfIntervalEndMod d)

/-- A cell of the framed bordisms at the zero multi-index, suspended. -/
noncomputable abbrev suspendedObject
    (p : ((framedDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌) :
    ((cubeProductUnitOnBoundary e (framedDiagram d ⋙ Mod.forget _)).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌ :=
  ((cubeProductCell (orthogonalSing d) k e (framedDiagram d) p).app _).app _
    (generator _ (not_looped_id (loopDirection e)))

/-- A cell at the zero multi-index is recovered from its suspension. -/
theorem cubeProductCell_recover {n k m : ℕ} (G : SSet.{0}) [GrpObj G] (e : k + m = n)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (hB : ¬ (UnitPart.looped k (morphismIndex n k)).Mem (𝟙 _))
    (v : zeroIndex m ⟶ (lastDirections e).obj (morphismIndex n k))
    (r : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌) :
    (A.map (Prod.mkHom (𝟙 _) v.op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex m)))).hom.app (op ⦋0⦌)
      (((cubeProductCell G k e A r).app _).app _ (generator _ hB)).1.2 = r := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  show (A.map _).hom.app _ ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((A.map _).hom.app _ ((A.map _).hom.app _ r))) = r
  rw [h0, op_id, CategoryTheory.Functor.map_id]
  show (A.map _).hom.app _ ((A.map _).hom.app _ ((A.map _).hom.app _ r)) = r
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Mod.comp_hom', ← Mod.comp_hom',
    ← A.map_comp, ← A.map_comp]
  refine Eq.trans (congrArg (fun t => (A.map t).hom.app _ r) (a₂ := 𝟙 _) (Prod.ext ?_ ?_)) ?_
  · refine SegalGamma.hom_ext fun t => ?_
    fin_cases t <;> rfl
  · exact Quiver.Hom.unop_inj (SuspensionSanity.hom_ext_of_zero (fun _ => rfl) _ _)
  · rw [CategoryTheory.Functor.map_id]
    rfl

/-- Different cells at the zero multi-index have different suspensions. -/
theorem suspendedObject_injective : Function.Injective (suspendedObject k d e) := by
  intro p q h
  have hp := cubeProductCell_recover (orthogonalSing d) e (framedDiagram d)
    (not_looped_id (loopDirection e)) (fromZero e) p
  have hq := cubeProductCell_recover (orthogonalSing d) e (framedDiagram d)
    (not_looped_id (loopDirection e)) (fromZero e) q
  exact hp.symm.trans ((congrArg
    (fun s => ((framedDiagram d).map (Prod.mkHom (𝟙 _) (fromZero e).op :
    (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ s.1.2) h).trans hq)

/-- The `Γ`-object of the suspended framed bordisms. -/
noncomputable abbrev suspendedFramed : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  Functor.curry.obj (cubeProductUnitOnBoundary e (framedDiagram d ⋙ Mod.forget _))

/-- The universal strict map. -/
noncomputable def universalMap :
    cubeProductUnitOnBoundary e (framedDiagram d ⋙ Mod.forget _) ⟶
      Functor.uncurry.obj (suspendedFramed k d e) :=
  (Functor.currying.counitIso.app _).inv

/-- The `Γ`-object of the suspended bordisms with free boundary. -/
noncomputable abbrev suspendedBoundary : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  Functor.curry.obj (cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _))

/-- The universal strict map of bordisms with free boundary. -/
noncomputable def universalBoundaryMap :
    cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _) ⟶
      Functor.uncurry.obj (suspendedBoundary k d e) :=
  (Functor.currying.counitIso.app _).inv

section Looping

/-- A suspended cell is at the unit only if the cell is. -/
theorem cubeProductCell_ne_unit {m : ℕ} (G : SSet.{0}) [GrpObj G] (e : k + m = n)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (v : zeroIndex m ⟶ (lastDirections e).obj (morphismIndex n k))
    (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (A.map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
      (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex m)))).hom.app _ p ≠ p) :
    ((cubeProductUnitOnBoundaryMod G k e A ⋙ Mod.forget _).map
      (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _))).app _
        (((cubeProductCell G k e A p).app _).app _ (SuspensionSanity.loopGenerator n k)) ≠
      ((cubeProductCell G k e A p).app (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)).app _
        (SuspensionSanity.loopGenerator n k) := by
  classical
  intro h
  let B := UnitPart.looped k (morphismIndex n k)
  have hB : ¬ B.Mem (𝟙 _) := SuspensionSanity.not_looped_id n k
  have hr := cubeProductCell_recover G e A hB v p
  have h2 := congrArg (fun s => (A.map (Prod.mkHom (𝟙 _) v.op :
    (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex m)))).hom.app _ s.1.2) h
  refine hp (Eq.trans ?_ (h2.trans hr))
  let z : (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _) ⟶
      ((1 : ℕ), op (morphismIndex n k)) := Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _)
  let c := ((cubeProductCell G k e A p).app (((1 : ℕ), op (morphismIndex n k)) :
    SegalGamma × _)).app _ (SuspensionSanity.loopGenerator n k)
  have hφ : c.1.1 = 𝟙 _ := (Category.comp_id _)
  have hs : ¬ B.Mem (z.2.unop ≫ c.1.1) := by
    rw [hφ]
    simpa [z] using hB
  let F := inLastDirections e A ⋙ Mod.forget _
  have hstep : pointedProductStep B F z c.1.1 _ c.1.2 = (F.map z).app _ c.1.2 :=
    if_neg hs
  refine Eq.trans ?_ (congrArg ((A.map (Prod.mkHom (𝟙 _) v.op :
    (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex m)))).hom.app (op ⦋0⦌)) hstep).symm
  refine (congrArg _ hr.symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((A ⋙ Mod.forget _).map_comp _ _).symm
    _) c.1.2).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((A ⋙ Mod.forget _).map_comp _ _) _) c.1.2))
  refine congrArg (fun t => ((A ⋙ Mod.forget _).map t).app (op ⦋0⦌) c.1.2) (Prod.ext ?_ ?_)
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · show v.op ≫ 𝟙 (op (zeroIndex m)) =
      (lastDirections e).op.map (𝟙 (op (morphismIndex n k))) ≫ v.op
    rw [(lastDirections e).op.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The point pushed to the base point is empty. -/
theorem toBasePoint_point_empty :
    (((framedDiagram d).map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (PBordFrGamma.point (d + 1))).1.2
      (0 : Fin 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz.1
  obtain ⟨hb, -⟩ := Set.mem_iUnion.1 hβ
  exact (Fin.succ_ne_zero _ ((toBasePoint_toFun _ _).symm.trans hb).symm).elim

/-- The framed point is not empty. -/
theorem point_nonempty : ((PBordFrGamma.point (d + 1)).1.2 (0 : Fin 1)).Nonempty := by
  let t : Fin (d + 1) → ℝ := fun _ => 1 / 2
  exact ⟨_, (StrSimplex.mem_graphInf_box _ _ _
    ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), (0 : Fin (d + 1) → ℝ))),
      ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm 0⟩)).2
    ⟨rfl, fun q => by norm_num [t, IntSimplex.unitFamily], rfl, rfl⟩⟩

/-- The empty manifold is not the point. -/
theorem point_ne_unit :
    ((framedDiagram d).map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (PBordFrGamma.point (d + 1)) ≠
      PBordFrGamma.point (d + 1) := fun h =>
  (point_nonempty d).ne_empty (h ▸ toBasePoint_point_empty d :)

/-- The point with empty free boundary. -/
noncomputable abbrev boundaryPoint :
    ((boundaryDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌ :=
  ((Functor.uncurry.map (halfIntervalEndModInclusion d)).app
    (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom.app _ (PBordFrGamma.point (d + 1))

/-- The interior of a manifold included with empty free boundary is the manifold. -/
theorem inclusion_interior
    (q : (((PBordFrGamma (d + 1) (d + 1)).obj (1 : ℕ)).obj (op (zeroIndex (d + 1)))) _⦋0⦌) :
    ((((halfIntervalEnd d).frInclusion.app (1 : ℕ)).app (op (zeroIndex (d + 1)))).app
        (op ⦋0⦌) q).1.2 0 (0 : Fin 1) =
      (halfIntervalEnd d).datum.baseGraph (Link.regularLabel (0 : Fin (d + 1)).val) '' q.1.2 0 :=
  congrFun ((halfIntervalEnd d).datum.baseInclusion_graphs _ _ q).2.1 0

/-- The empty manifold is not the point with empty free boundary. -/
theorem boundaryPoint_ne_unit :
    ((boundaryDiagram d).map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (boundaryPoint d) ≠ boundaryPoint d := by
  intro h
  let q := ((framedDiagram d).map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
    (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app (op ⦋0⦌) (PBordFrGamma.point (d + 1))
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app ((Functor.whiskerRight
    (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)).naturality
      (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) : (((1 : ℕ), op (zeroIndex (d + 1))) :
        SegalGamma × _) ⟶ ((1 : ℕ), op (zeroIndex (d + 1))))) (op ⦋0⦌))
    (PBordFrGamma.point (d + 1))
  have h1 := congrArg (fun p => p.1.2 0 (0 : Fin 1)) (hn.trans h)
  have h3 := ((inclusion_interior d q).symm.trans h1).trans
    (inclusion_interior d (PBordFrGamma.point (d + 1)))
  rw [show q.1.2 (0 : Fin 1) = ∅ from toBasePoint_point_empty d, Set.image_empty] at h3
  exact ((point_nonempty d).image _).ne_empty h3.symm

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- **The looping.**  A strict theory takes a cell of length `0` in a looped direction to the
unit. -/
theorem framedLoopTheories_looped_unit {l : SegalGamma} {c : Fin n → SimplexCategory} {i : Fin n}
    (hi : i.val < k) (hc : c i = ⦋0⦌)
    (α : framedSuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (Z : (framedLoopTheories k d e C).X _⦋0⦌) (hZ : Z = coherentNat.ofNatTrans α)
    (x : ((framedSuspension k d e ⋙ Mod.forget _).obj ((l, op c) : SegalGamma × _)) _⦋0⦌) :
    ((Functor.uncurry.obj C).map (Prod.mkHom (toBasePoint l) (𝟙 (op c)))).app _
        ((coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _) _ x).app _ Z) =
      (coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _) _ x).app _ Z := by
  subst hZ
  erw [coherentNat.evalAt_ofNatTrans]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) x).symm.trans ?_
  exact congrArg ((α.app _).app _)
    (SuspensionSanity.atUnit_of_length_zero e
      (Functor.uncurry.obj (framedBlockMod d) ⋙ Mod.forget _) hi hc x)

/-- **The looping with free boundary.**  A strict theory with free boundary takes a cell of length
`0` in a looped direction to the unit. -/
theorem boundaryLoopTheories_looped_unit {l : SegalGamma} {c : Fin n → SimplexCategory} {i : Fin n}
    (hi : i.val < k) (hc : c i = ⦋0⦌)
    (α : boundarySuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (Z : (boundaryLoopTheories k d e C).X _⦋0⦌) (hZ : Z = coherentNat.ofNatTrans α)
    (x : ((boundarySuspension k d e ⋙ Mod.forget _).obj ((l, op c) : SegalGamma × _)) _⦋0⦌) :
    ((Functor.uncurry.obj C).map (Prod.mkHom (toBasePoint l) (𝟙 (op c)))).app _
        ((coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _) _ x).app _ Z) =
      (coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _) _ x).app _ Z := by
  subst hZ
  erw [coherentNat.evalAt_ofNatTrans]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) x).symm.trans ?_
  exact congrArg ((α.app _).app _)
    (SuspensionSanity.atUnit_of_length_zero e
      (Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _) hi hc x)

/-- Two values of the universal map are equal only if the cells are. -/
theorem curried_injective (S : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Injective (((Functor.currying.counitIso.app S).inv.app X).app (op ⦋0⦌)) :=
  fun a b h => by
    have e1 := congrArg ((((Functor.currying.counitIso.app S).hom.app X)).app (op ⦋0⦌)) h
    rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app,
      Iso.inv_hom_id] at e1

/-- **An example.**  A theory with values in the suspended framed bordisms takes a full looped cell
off the unit. -/
theorem framedLoopTheories_exists_ne_unit :
    ∃ (Z : (framedLoopTheories k d e
        (Functor.curry.obj (framedSuspension k d e ⋙ Mod.forget _))).X _⦋0⦌)
      (x : ((framedSuspension k d e ⋙ Mod.forget _).obj
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌),
      ((Functor.uncurry.obj (Functor.curry.obj (framedSuspension k d e ⋙ Mod.forget _))).map
          (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 (op (morphismIndex n k))))).app _
        ((coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _)
          (G := Functor.uncurry.obj (Functor.curry.obj (framedSuspension k d e ⋙ Mod.forget _)))
            _ x).app _ Z) ≠
      (coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _)
        (G := Functor.uncurry.obj (Functor.curry.obj (framedSuspension k d e ⋙ Mod.forget _)))
          _ x).app _ Z := by
  refine ⟨coherentNat.ofNatTrans (universalMap k d e),
    suspendedObject k d e (PBordFrGamma.point (d + 1)), ?_⟩
  intro h
  have he := coherentNat.evalAt_ofNatTrans
    (F := framedSuspension k d e ⋙ Mod.forget _)
    (G := Functor.uncurry.obj (Functor.curry.obj (framedSuspension k d e ⋙ Mod.forget _)))
  refine (cubeProductCell_ne_unit k _ e _ (fromZero e) _ (point_ne_unit d))
    (curried_injective _ _ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((universalMap k d e).naturality (Prod.mkHom (toBasePoint (1 : ℕ))
      (𝟙 (op (morphismIndex n k))))) (op ⦋0⦌)) _).trans ?_
  exact (congrArg _ (he (universalMap k d e) _ _).symm).trans
    (h.trans (he (universalMap k d e) _ _))

/-- **An example with free boundary.**  A theory with values in the suspended bordisms with free
boundary takes a full looped cell off the unit. -/
theorem boundaryLoopTheories_exists_ne_unit :
    ∃ (Z : (boundaryLoopTheories k d e
        (Functor.curry.obj (boundarySuspension k d e ⋙ Mod.forget _))).X _⦋0⦌)
      (x : ((boundarySuspension k d e ⋙ Mod.forget _).obj
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌),
      ((Functor.uncurry.obj (Functor.curry.obj (boundarySuspension k d e ⋙ Mod.forget _))).map
          (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 (op (morphismIndex n k))))).app _
        ((coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _)
          (G := Functor.uncurry.obj (Functor.curry.obj (boundarySuspension k d e ⋙ Mod.forget _)))
            _ x).app _ Z) ≠
      (coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _)
        (G := Functor.uncurry.obj (Functor.curry.obj (boundarySuspension k d e ⋙ Mod.forget _)))
          _ x).app _ Z := by
  refine ⟨coherentNat.ofNatTrans (universalBoundaryMap k d e),
    ((cubeProductCell (orthogonalSing d) k e (boundaryDiagram d) (boundaryPoint d)).app _).app _
      (SuspensionSanity.loopGenerator n k), ?_⟩
  intro h
  have he := coherentNat.evalAt_ofNatTrans
    (F := boundarySuspension k d e ⋙ Mod.forget _)
    (G := Functor.uncurry.obj (Functor.curry.obj (boundarySuspension k d e ⋙ Mod.forget _)))
  refine (cubeProductCell_ne_unit k _ e _ (fromZero e) _ (boundaryPoint_ne_unit d))
    (curried_injective _ _ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((universalBoundaryMap k d e).naturality (Prod.mkHom (toBasePoint (1 : ℕ))
      (𝟙 (op (morphismIndex n k))))) (op ⦋0⦌)) _).trans ?_
  exact (congrArg _ (he (universalBoundaryMap k d e) _ _).symm).trans
    (h.trans (he (universalBoundaryMap k d e) _ _))

/-- **The action.**  The translate by `g` of a strict theory takes a cell to the value at its
translate by `g⁻¹`. -/
theorem framedLoopTheories_smul_ofNatTrans (g : (orthogonalSing d) _⦋0⦌)
    (α : framedSuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((framedSuspension k d e ⋙ Mod.forget _).obj X) _⦋0⦌) :
    (coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _) X x).app _
        (smulApp (orthogonalSing d) (framedLoopTheories k d e C).X g (coherentNat.ofNatTrans α)) =
      (α.app X).app _ (smulApp (orthogonalSing d)
        ((framedSuspension k d e ⋙ Mod.forget _).obj X) (invApp (orthogonalSing d) g) x) := by
  show SSet.yonedaEquiv (((CoherentFamily.ofNatTrans α _).translate (orthogonalSing d)
    (SSet.yonedaEquiv.symm g)).evalAt X x) = _
  rw [SSet.yonedaEquiv_symm_zero, CoherentFamily.evalAt_translate_const,
    CoherentFamily.evalAt_ofNatTrans, SSet.yonedaEquiv_const]

/-- **The action of `O(d + 1)`.**  The translate of a strict theory by a matrix `g` of size `d + 1`
takes a cell to the value at the cell with its framings changed by `g⁻¹`. -/
theorem framedLoopTheories_smul_full_ofNatTrans (g : (orthogonalSing (d + 1)) _⦋0⦌)
    (α : framedFull k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((framedFull k d e ⋙ Mod.forget _).obj X) _⦋0⦌) :
    letI := ((framedFull k d e).obj X).mod
    (coherentNat.evalAt (F := framedFull k d e ⋙ Mod.forget _) X x).app _
        (smulApp (orthogonalSing (d + 1)) (framedLoopTheories k d e C).X g
          (coherentNat.ofNatTrans α)) =
      (α.app X).app _ (smulApp (orthogonalSing (d + 1))
        ((framedFull k d e).obj X).X (invApp (orthogonalSing (d + 1)) g) x) := by
  let : ∀ Y, ModObj (orthogonalSing (d + 1)) ((framedFull k d e ⋙ Mod.forget _).obj Y) :=
    fun Y => ((framedFull k d e).obj Y).mod
  show SSet.yonedaEquiv (((CoherentFamily.ofNatTrans α _).translate (orthogonalSing (d + 1))
    (SSet.yonedaEquiv.symm g)).evalAt X x) = _
  rw [SSet.yonedaEquiv_symm_zero, CoherentFamily.evalAt_translate_const,
    CoherentFamily.evalAt_ofNatTrans, SSet.yonedaEquiv_const]
  rfl

/-- **The action on theories with free boundary.**  The translate by `g` of a strict theory takes
a cell to the value at its translate by `g⁻¹`. -/
theorem boundaryLoopTheories_smul_ofNatTrans (g : (orthogonalSing d) _⦋0⦌)
    (α : boundarySuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((boundarySuspension k d e ⋙ Mod.forget _).obj X) _⦋0⦌) :
    (coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _) X x).app _
        (smulApp (orthogonalSing d) (boundaryLoopTheories k d e C).X g (coherentNat.ofNatTrans α)) =
      (α.app X).app _ (smulApp (orthogonalSing d)
        ((boundarySuspension k d e ⋙ Mod.forget _).obj X) (invApp (orthogonalSing d) g) x) := by
  show SSet.yonedaEquiv (((CoherentFamily.ofNatTrans α _).translate (orthogonalSing d)
    (SSet.yonedaEquiv.symm g)).evalAt X x) = _
  rw [SSet.yonedaEquiv_symm_zero, CoherentFamily.evalAt_translate_const,
    CoherentFamily.evalAt_ofNatTrans, SSet.yonedaEquiv_const]

end Looping

/-- The inclusion of matrices fixing the last vector is injective. -/
theorem blockInclusion_injective : Function.Injective (blockInclusion d) := by
  intro g h hgh
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have := congrFun (congrFun (congrArg Subtype.val hgh) a.castSucc) b.castSucc
  change Matrix.blockOne (Nat.le_succ d) (g : Matrix (Fin d) (Fin d) ℝ) a.castSucc b.castSucc =
    Matrix.blockOne (Nat.le_succ d) (h : Matrix (Fin d) (Fin d) ℝ) a.castSucc b.castSucc at this
  simpa [Matrix.blockOne_apply] using this

/-- The universal framed theory is moved by every matrix other than the unit one. -/
theorem framedLoopTheories_smul_universal_ne {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ≠ 1) :
    smulApp (orthogonalSing d) (framedLoopTheories k d e (suspendedFramed k d e)).X
        (FreeBoundaryActionSanity.vertexAt g) (coherentNat.ofNatTrans (universalMap k d e)) ≠
      coherentNat.ofNatTrans (universalMap k d e) := by
  intro h
  have h1 := congrArg ((coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _)
    (G := Functor.uncurry.obj (suspendedFramed k d e)) _
      (suspendedObject k d e (PBordFrGamma.point (d + 1)))).app (op ⦋0⦌)) h
  erw [framedLoopTheories_smul_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h1
  have h2 := suspendedObject_injective k d e ((SuspensionSanity.smul_suspensionCell
    (orthogonalSing d) k e (framedDiagram d) _ (PBordFrGamma.point (d + 1)) _).symm.trans h1)
  refine PBordFrGamma.rotate_point_ne (d + 1) (g := blockInclusion d g⁻¹) (fun e1 => ?_) h2
  exact inv_ne_one.2 hg (blockInclusion_injective d (e1.trans (map_one _).symm))

/-- The universal framed theory is moved by every matrix of size `d + 1` other than the unit one,
those that move the last vector included. -/
theorem framedLoopTheories_smul_full_universal_ne
    {g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ} (hg : g ≠ 1) :
    smulApp (orthogonalSing (d + 1)) (framedLoopTheories k d e (suspendedFramed k d e)).X
        (FreeBoundaryActionSanity.vertexAt g)
        (coherentNat.ofNatTrans (universalMap k d e)) ≠
      coherentNat.ofNatTrans (universalMap k d e) := by
  intro h
  let : ∀ Y, ModObj (orthogonalSing (d + 1)) ((framedFull k d e ⋙ Mod.forget _).obj Y) :=
    fun Y => ((framedFull k d e).obj Y).mod
  have h1 := congrArg ((coherentNat.evalAt (F := framedFull k d e ⋙ Mod.forget _)
    (G := Functor.uncurry.obj (suspendedFramed k d e)) _
      (suspendedObject k d e (PBordFrGamma.point (d + 1)))).app (op ⦋0⦌)) h
  erw [framedLoopTheories_smul_full_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h1
  have h2 := suspendedObject_injective k d e ((SuspensionSanity.smul_suspensionCell
    (orthogonalSing (d + 1)) k e (Functor.uncurry.obj (PBordFrGamma.mod (d + 1) (d + 1))) _
      (PBordFrGamma.point (d + 1)) _).symm.trans h1)
  exact PBordFrGamma.rotate_point_ne (d + 1) (g := g⁻¹) (inv_ne_one.2 hg) h2

/-- A restriction of groups acting compatibly on a diagram restricts the translates of families of
maps. -/
theorem translate_restrict {D : Type} [SmallCategory D] {G H : SSet.{0}} [GrpObj G] [GrpObj H]
    (χ : G ⟶ H) (hχ : ∀ c (g : G.obj c), χ.app c (invApp G g) = invApp H (χ.app c g))
    {F C : D ⥤ SSet.{0}} [∀ X, ModObj G (F.obj X)] [∀ X, ModObj H (F.obj X)]
    (hF : ∀ (X : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj X).obj c),
      smulApp G (F.obj X) g x = smulApp H (F.obj X) (χ.app c g) x)
    {K : SSet.{0}} (γ : K ⟶ G) (φ : CoherentFamily F C K) :
    φ.translate H (γ ≫ χ) = φ.translate G γ := by
  funext m σ
  refine congrArg (· ≫ φ m σ) (NatTrans.ext (funext fun c => ?_))
  ext x
  refine Prod.ext ?_ rfl
  show smulApp H (F.obj σ.left) (invApp H (χ.app c (γ.app c x.2.2))) x.1 =
    smulApp G (F.obj σ.left) (invApp G (γ.app c x.2.2)) x.1
  rw [hF, hχ]

/-- Suspending commutes with restricting the action to `O(d)`. -/
theorem smul_framedSuspension (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (g : (orthogonalSing d).obj c)
    (x : ((framedSuspension k d e ⋙ Mod.forget _).obj X).obj c) :
    smulApp (orthogonalSing d) ((framedSuspension k d e ⋙ Mod.forget _).obj X) g x =
      smulApp (orthogonalSing (d + 1)) ((framedFull k d e).obj X).X
        ((extSing.map (blockInclusion d)).app c g) x :=
  rfl

/-- **Compatibility.**  A simplex `g` of `O(d)` acts on the framed theories, with any target, as
`diag(g, 1)` of `O(d + 1)` does. -/
theorem framedLoopTheories_smul_restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {Δ : SimplexCategoryᵒᵖ} (g : (orthogonalSing d).obj Δ)
    (Z : (framedLoopTheories k d e C).X.obj Δ) :
    smulApp (orthogonalSing (d + 1)) (framedLoopTheories k d e C).X
        ((extSing.map (blockInclusion d)).app Δ g) Z =
      smulApp (orthogonalSing d) (framedLoopTheories k d e C).X g Z := by
  let : ∀ X, ModObj (orthogonalSing (d + 1))
      ((framedSuspension k d e ⋙ Mod.forget _).obj X) := fun X => ((framedFull k d e).obj X).mod
  let S := framedSuspension k d e ⋙ Mod.forget _
  let φ : CoherentFamily S (Functor.uncurry.obj C) (SSet.stdSimplex.obj Δ.unop) := Z.1
  refine Subtype.ext ?_
  show φ.translate (orthogonalSing (d + 1))
      (SSet.yonedaEquiv.symm ((extSing.map (blockInclusion d)).app Δ g)) =
    φ.translate (orthogonalSing d) (SSet.yonedaEquiv.symm g)
  let χ : C(Matrix.orthogonalGroup (Fin d) ℝ, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :=
    blockInclusion d
  let γ : SSet.stdSimplex.obj Δ.unop ⟶ orthogonalSing d := SSet.yonedaEquiv.symm g
  refine Eq.trans (congrArg (fun γ' => φ.translate (orthogonalSing (d + 1)) γ') ?_)
    (translate_restrict (extSing.map χ)
      (fun c g => ContinuousMap.ext fun _ => map_inv (blockInclusion d) _)
      (smul_framedSuspension k d e) γ φ)
  exact (SSet.yonedaEquiv_symm_comp (n := Δ.unop) g (extSing.map χ)).symm

/-- A reflection moves the universal theory. -/
theorem framedLoopTheories_smul_neg_one_ne (hd : 1 ≤ d) :
    smulApp (orthogonalSing d) (framedLoopTheories k d e (suspendedFramed k d e)).X
        (FreeBoundaryActionSanity.vertexAt (-1)) (coherentNat.ofNatTrans (universalMap k d e)) ≠
      coherentNat.ofNatTrans (universalMap k d e) :=
  framedLoopTheories_smul_universal_ne k d e (neg_one_ne_one_orthogonalGroup hd)

/-- The suspension of a cell of the bordisms with free boundary at the zero multi-index. -/
noncomputable abbrev suspendedBoundaryObject
    (p : ((boundaryDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌) :
    ((cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _)).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌ :=
  ((cubeProductCell (orthogonalSing d) k e (boundaryDiagram d) p).app _).app _
    (generator _ (not_looped_id (loopDirection e)))

/-- A rotated point with empty free boundary is another manifold. -/
theorem smul_boundaryPoint_ne {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ≠ 1) :
    smulApp (orthogonalSing d) _ (FreeBoundaryActionSanity.vertexAt g) (boundaryPoint d) ≠
      boundaryPoint d := by
  intro h
  have he := CobordismLow.app_smulApp (G := orthogonalSing d) ((Functor.uncurry.map
    (halfIntervalEndModInclusion d)).app (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom
    (FreeBoundaryActionSanity.vertexAt g) (PBordFrGamma.point (d + 1))
  have h1 := congrArg (fun p => p.1.2 0 (0 : Fin 1)) (he.trans h)
  have h2 := ((inclusion_interior d _).symm.trans h1).trans
    (inclusion_interior d (PBordFrGamma.point (d + 1)))
  have hG := Set.image_injective.2
    (Function.LeftInverse.injective (LinkSanity.dropRadial_baseGraph _ _)) h2
  refine PBordFrGamma.rotate_point_ne (d + 1) (g := blockInclusion d g)
    (fun e1 => hg (blockInclusion_injective d (e1.trans (map_one _).symm))) ?_
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  rw [Fin.fin_one_eq_zero β]
  exact hG

/-- The universal theory with free boundary is moved by every matrix other than the unit one:
already its value at the point with empty free boundary is. -/
theorem boundaryLoopTheories_smul_universal_ne {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ≠ 1) :
    smulApp (orthogonalSing d) (boundaryLoopTheories k d e (suspendedBoundary k d e)).X
        (FreeBoundaryActionSanity.vertexAt g)
        (coherentNat.ofNatTrans (universalBoundaryMap k d e)) ≠
      coherentNat.ofNatTrans (universalBoundaryMap k d e) := by
  intro h
  have h1 := congrArg ((coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _)
    (G := Functor.uncurry.obj (suspendedBoundary k d e)) _
      (suspendedBoundaryObject k d e (boundaryPoint d))).app (op ⦋0⦌)) h
  erw [boundaryLoopTheories_smul_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h1
  have hs := (SuspensionSanity.smul_suspensionCell
    (orthogonalSing d) k e (boundaryDiagram d) _ (boundaryPoint d) _).symm.trans h1
  have hr : ∀ p, ((boundaryDiagram d).map (Prod.mkHom (𝟙 _) (fromZero e).op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app (op ⦋0⦌)
      (suspendedBoundaryObject k d e p).1.2 = p := fun p =>
    cubeProductCell_recover (orthogonalSing d) e (boundaryDiagram d)
      (not_looped_id (loopDirection e)) (fromZero e) p
  refine smul_boundaryPoint_ne d (g := g⁻¹) (fun e1 => hg (inv_eq_one.1 e1)) ?_
  exact (hr _).symm.trans ((congrArg
    (fun s => ((boundaryDiagram d).map (Prod.mkHom (𝟙 _) (fromZero e).op :
    (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
      ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ s.1.2) hs).trans (hr _))

/-- **The action and the interior.**  Restriction to the manifolds with empty free boundary
commutes with the actions of `O(d)`. -/
theorem boundaryLoopTheories_smul_interior {Δ : SimplexCategoryᵒᵖ} (g : (orthogonalSing d).obj Δ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (Z : (boundaryLoopTheories k d e C).X.obj Δ) :
    (coherentNat.precomp (cubeProductMap e (Functor.whiskerRight
        (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _))) _).app Δ
          (smulApp (orthogonalSing d) (boundaryLoopTheories k d e C).X g Z) =
      smulApp (orthogonalSing d) (framedLoopTheories k d e C).X g
        ((coherentNat.precomp (cubeProductMap e (Functor.whiskerRight
          (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _))) _).app Δ Z) := by
  let t := Functor.whiskerRight (cubeProductModMap (orthogonalSing d) k e
    (Functor.uncurry.map (halfIntervalEndModInclusion d))) (Mod.forget _)
  have : ∀ x, IsModHom (orthogonalSing d) (t.app x) := fun _ => Mod.Hom.isModHom _
  exact Subtype.ext
    (CoherentFamily.translate_precomp (orthogonalSing d) t (SSet.yonedaEquiv.symm g) Z.1)

section Boundary

/-- An arrow is recovered from its suspension. -/
theorem cubeProductUnitCell_recover {n k m : ℕ} (G : SSet.{0}) [GrpObj G] (e : k + (m + 1) = n)
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (hB : ¬ (UnitPart.outOfUnit
      (⟨k, Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.succ_pos m)) e⟩ : Fin n)
      (morphismIndex n (k + 1))).Mem (𝟙 _))
    (r : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hr : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) r) :
    (A.map (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex e).symm).op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n (k + 1)))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (morphismIndex (m + 1) 1)))).hom.app (op ⦋0⦌)
      (((cubeProductUnitCell G k e A r hr).app _).app _ (generator _ hB)).1.2 = r := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  show (A.map _).hom.app _ ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((A.map _).hom.app _ ((A.map _).hom.app _ r))) = r
  rw [h0, op_id, CategoryTheory.Functor.map_id]
  show (A.map _).hom.app _ ((A.map _).hom.app _ ((A.map _).hom.app _ r)) = r
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Mod.comp_hom', ← Mod.comp_hom',
    ← A.map_comp, ← A.map_comp]
  refine Eq.trans (congrArg (fun t => (A.map t).hom.app _ r) (a₂ := 𝟙 _) (Prod.ext ?_ ?_)) ?_
  · refine SegalGamma.hom_ext fun t => ?_
    fin_cases t <;> rfl
  · refine Quiver.Hom.unop_inj ?_
    show (eqToHom (lastDirections_morphismIndex e).symm ≫
        (lastDirections e).map (𝟙 (morphismIndex n (k + 1)))) ≫
      eqToHom (lastDirections_morphismIndex e) = 𝟙 _
    simp
  · rw [CategoryTheory.Functor.map_id]
    rfl

/-- A theory with free boundary gives one on the interior: along the inclusion the universal one
takes the point to the point with empty free boundary, which is not the empty manifold. -/
theorem boundaryLoopTheories_universal_interior :
    (coherentNat.evalAt (F := framedSuspension k d e ⋙ Mod.forget _)
        (G := Functor.uncurry.obj (suspendedBoundary k d e)) _
          (suspendedObject k d e (PBordFrGamma.point (d + 1)))).app (op ⦋0⦌)
      ((coherentNat.precomp (cubeProductMap e (Functor.whiskerRight
          (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)))
        (Functor.uncurry.obj (suspendedBoundary k d e))).app _
          (coherentNat.ofNatTrans (universalBoundaryMap k d e))) =
      suspendedBoundaryObject k d e (boundaryPoint d) ∧
    suspendedBoundaryObject k d e (boundaryPoint d) ≠
      suspendedBoundaryObject k d e (((boundaryDiagram d).map
        (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
          (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
            ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (boundaryPoint d)) := by
  refine ⟨?_, fun h => boundaryPoint_ne_unit d ?_⟩
  · rw [coherentNat.precomp_ofNatTrans]
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (SuspensionSanity.cubeProductCell_map (orthogonalSing d) k e (framedDiagram d)
        (Functor.uncurry.map (halfIntervalEndModInclusion d)) (PBordFrGamma.point (d + 1))) _) _) _
  · have hr : ∀ p, ((boundaryDiagram d).map (Prod.mkHom (𝟙 _) (fromZero e).op :
        (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
          ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app (op ⦋0⦌)
        (suspendedBoundaryObject k d e p).1.2 = p := fun p =>
      cubeProductCell_recover (orthogonalSing d) e (boundaryDiagram d)
        (not_looped_id (loopDirection e)) (fromZero e) p
    exact (hr _).symm.trans ((congrArg
      (fun s => ((boundaryDiagram d).map (Prod.mkHom (𝟙 _) (fromZero e).op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ s.1.2) h.symm).trans (hr _))

/-- A theory with free boundary gives an arrow out of the unit: the universal one takes the
half-interval to a 1-morphism that is no arrow of a bordism with empty far end. -/
theorem boundaryLoopTheories_universal_halfInterval :
    ∃ hp : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
        (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _))
        ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel),
      ∀ (q : ((boundaryDiagram d).obj
          (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
        (hq : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
          (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) q),
        q.1.2 (Fin.last 1) (0 : Fin 1) = ∅ →
        let value := fun p hp => (coherentNat.evalAt (F := boundarySuspension k d e ⋙ Mod.forget _)
            (G := Functor.uncurry.obj (suspendedBoundary k d e)) _
              (((cubeProductUnitCell (orthogonalSing d) k e (boundaryDiagram d) p hp).app _).app _
                (generator _ (not_outOfUnit_id (loopDirection e))))).app (op ⦋0⦌)
          (coherentNat.ofNatTrans (universalBoundaryMap k d e))
        value ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) hp ≠
          value q hq := by
  have hp : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _))
      ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) := by
    intro l φ hφ
    have h := (halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel φ hφ
    simp only [Functor.curry_obj_obj_map, Functor.curry_obj_map_app, Functor.comp_map,
      Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id, Mod.forget_map]
    exact h
  refine ⟨hp, fun q hq hempty => ?_⟩
  intro value h
  simp only [value] at h
  erw [coherentNat.evalAt_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h
  have h2 := (cubeProductUnitCell_recover (orthogonalSing d) e (boundaryDiagram d)
      (not_outOfUnit_id (loopDirection e))
      ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) hp).symm.trans
    ((congrArg (fun s => ((boundaryDiagram d).map (Prod.mkHom (𝟙 _)
      (eqToHom (lastDirections_morphismIndex e).symm).op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n (k + 1)))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (morphismIndex (d + 1) 1)))).hom.app _ s.1.2) h).trans
      (cubeProductUnitCell_recover (orthogonalSing d) e (boundaryDiagram d)
        (not_outOfUnit_id (loopDirection e)) q hq))
  obtain ⟨z, hz, -⟩ := FreeBoundaryActionSanity.exists_mem_rotatedCone
    (1 : Matrix.orthogonalGroup (Fin d) ℝ) 0
  rw [FreeBoundaryActionSanity.rotatedCone_one] at hz
  change z ∈ ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel).1.2 (Fin.last 1)
    (0 : Fin 1) at hz
  rw [h2, hempty] at hz
  exact Set.notMem_empty z hz

end Boundary

section ValuesInLooping

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- **Values in the looping.**  A strict theory is a natural map from the framed bordisms to the
looping at the unit `loopingAtUnit` of `C`, whose value at a closed manifold is the suspended
value of the theory, and at the point is the value of the theory there. -/
theorem framedLoopTheories_loopingAtUnit
    (α : framedSuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (Z : (framedLoopTheories k d e C).X _⦋0⦌) (hZ : Z = coherentNat.ofNatTrans α) :
    ∃ β : framedDiagram d ⋙ Mod.forget _ ⟶ CubeAdjunct.loopingDiagram e C,
      let at₀ := β.app (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)
      (∀ p, at₀.app (op ⦋0⦌) p =
        ((coherentNat.precomp (cubeProductCell (orthogonalSing d) k e (framedDiagram d) p) _).app
          _ Z : (loopObjects ⟨k, by omega⟩ C) _⦋0⦌)) ∧
      at₀.app (op ⦋0⦌) (PBordFrGamma.point (d + 1)) =
        (evalLoopPoint k d e C).app (op ⦋0⦌) Z := by
  subst hZ
  exact ⟨CubeAdjunct.adjunct e C α,
    CubeAdjunct.adjunct_app_cell e C (orthogonalSing d) (framedDiagram d) (by omega) α,
    CubeAdjunct.adjunct_app_cell e C (orthogonalSing d) (framedDiagram d) (by omega) α
      (PBordFrGamma.point (d + 1))⟩

/-- **Values in the looping, with free boundary.**  A strict theory with free boundary is a
natural map from those bordisms to the looping at the unit, and the value of that map at the
point with empty free boundary is the value of the restricted theory at the point. -/
theorem boundaryLoopTheories_loopingAtUnit
    (α : boundarySuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (Z : (boundaryLoopTheories k d e C).X _⦋0⦌) (hZ : Z = coherentNat.ofNatTrans α) :
    ∃ β : boundaryDiagram d ⋙ Mod.forget _ ⟶ CubeAdjunct.loopingDiagram e C,
      (β.app (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).app (op ⦋0⦌)
          (boundaryPoint d) =
        (evalLoopPoint k d e C).app (op ⦋0⦌)
          ((loopTheoriesRestriction k d e C).app (op ⦋0⦌) Z) := by
  subst hZ
  let t := Functor.whiskerRight
    (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)
  refine ⟨CubeAdjunct.adjunct e C α, ?_⟩
  refine (CubeAdjunct.adjunct_app_cell e C (orthogonalSing d) (boundaryDiagram d) (by omega) α
    (boundaryPoint d)).trans ?_
  refine Eq.trans ?_ (congrArg ((evalLoopPoint k d e C).app (op ⦋0⦌))
    (coherentNat.precomp_ofNatTrans _ α).symm)
  refine (coherentNat.precomp_ofNatTrans _ α).trans (Eq.trans ?_
    (coherentNat.precomp_ofNatTrans _ _).symm)
  refine congrArg coherentNat.ofNatTrans (Eq.trans (congrArg (· ≫ α)
    (SuspensionSanity.cubeProductCell_map (orthogonalSing d) k e (framedDiagram d)
      (Functor.uncurry.map (halfIntervalEndModInclusion d))
      (PBordFrGamma.point (d + 1))).symm) (Category.assoc _ _ _))

end ValuesInLooping

section NoLooping

variable (e0 : 0 + (d + 1) = d + 1)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))

/-- A symmetric monoidal functor out of a `Γ`-object as a coherent map out of its suspension with
no looped direction. -/
noncomputable def coreToLoop (A : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (orthogonalSing d))
    (A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
    (ι : A ⋙ Mod.forget _ ⟶ Functor.uncurry.obj A') :
    (symmMonoidalFun A' C).core ⟶
      coherentNat (cubeProductUnitOnBoundary e0 (A ⋙ Mod.forget _)) (Functor.uncurry.obj C) :=
  coherentNat.precomp (SuspensionSanity.zeroHom e0 _ ≫ ι ≫ lift (𝟙 _) (toPointCell _)) _

/-- The comparison with framed theories when there is no looping. -/
noncomputable def framedCoreHom :
    (symmMonoidalFun (PBordFrGamma (d + 1) (d + 1)) C).core ⟶ (framedLoopTheories 0 d e0 C).X :=
  coreToLoop d e0 C (framedDiagram d) (PBordFrGamma (d + 1) (d + 1)) { app := fun X => 𝟙 _ }

/-- The comparison with theories with free boundary when there is no looping. -/
noncomputable def boundaryCoreHom :
    (symmMonoidalFun (halfIntervalEnd d).datum.bord C).core ⟶ (boundaryLoopTheories 0 d e0 C).X :=
  coreToLoop d e0 C (boundaryDiagram d) (halfIntervalEnd d).datum.bord { app := fun X => 𝟙 _ }

/-- Maps to the walking cell of the zero multi-index are equal. -/
theorem pointCell_hom_ext {F : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (a b : F ⟶ CategoryTheory.Prod.snd SegalGamma (Fin (d + 1) → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} (d + 1)).obj (zeroIndex (d + 1))) : a = b := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg ULift.up
    ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex (d + 1) X.2).elim _ _)

/-- Precomposition with an isomorphism is an isomorphism. -/
theorem isIso_precomp {F F' G : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (f : F' ⟶ F) [IsIso f] : IsIso (coherentNat.precomp f G) :=
  ⟨⟨coherentNat.precomp (inv f) G,
    (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t => coherentNat.precomp t _) (IsIso.inv_hom_id f)).trans
        (coherentNat.precomp_id _ _)),
    (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t => coherentNat.precomp t _) (IsIso.hom_inv_id f)).trans
        (coherentNat.precomp_id _ _))⟩⟩

/-- The two comparisons are isomorphisms. -/
theorem isIso_coreHoms : IsIso (framedCoreHom d e0 C) ∧ IsIso (boundaryCoreHom d e0 C) := by
  have hl : ∀ F : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0},
      IsIso (lift (𝟙 F) (toPointCell F)) := fun F =>
    ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (pointCell_hom_ext d _ _)⟩⟩
  have h : ∀ (A : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing d))
      (A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
      (ι : A ⋙ Mod.forget _ ⟶ Functor.uncurry.obj A'),
      (∀ X, IsIso (ι.app X)) → IsIso (coreToLoop d e0 C A A' ι) := fun A A' ι hι => by
    have := SuspensionSanity.isIso_zeroHom e0 (A ⋙ Mod.forget _)
    have := NatIso.isIso_of_isIso_app ι
    have := hl (Functor.uncurry.obj A')
    exact isIso_precomp d (SuspensionSanity.zeroHom e0 _ ≫ ι ≫ lift (𝟙 _) (toPointCell _))
  exact ⟨h _ _ _ fun X => inferInstanceAs (IsIso (𝟙 _)),
    h _ _ _ fun X => inferInstanceAs (IsIso (𝟙 _))⟩

/-- **The restricted action.**  With no looping a simplex `g` of `O(d)` acts on the theories as
`diag(g, 1)` acts on framed field theories by changing the framings. -/
theorem framedCoreHom_smul {Δ : SimplexCategoryᵒᵖ} (g : (orthogonalSing d).obj Δ)
    (Z : (symmMonoidalFun (PBordFrGamma (d + 1) (d + 1)) C).core.obj Δ) :
    (framedCoreHom d e0 C).app Δ
        (smulApp
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (d + 1)) ℝ))
          (symmMonoidalFun (PBordFrGamma (d + 1) (d + 1)) C).core
          ((extSing.map (blockInclusion d)).app Δ g) Z) =
      smulApp (orthogonalSing d) (framedLoopTheories 0 d e0 C).X g
        ((framedCoreHom d e0 C).app Δ Z) := by
  let H : SSet.{0} :=
    ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
  let χ : C(Matrix.orthogonalGroup (Fin d) ℝ, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :=
    blockInclusion d
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ Z.1 m σ) (NatTrans.ext (funext fun c => ?_))
  ext x
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  rotate_left
  · rfl
  · rfl
  have hγ : (SSet.yonedaEquiv.symm ((extSing.map χ).app Δ g)).app c x.2.2 =
      (extSing.map χ).app c
        ((SSet.yonedaEquiv.symm g).app c x.2.2) :=
    (NatTrans.naturality_apply (extSing.map χ) _ g :).symm
  let h := (SSet.yonedaEquiv.symm g).app c x.2.2
  show smulApp H (((PBordFrGamma (d + 1) (d + 1)).obj σ.left.1).obj σ.left.2)
      (invApp H ((SSet.yonedaEquiv.symm ((extSing.map χ).app Δ g)).app c x.2.2))
        (((SuspensionSanity.zeroHom e0 (framedDiagram d ⋙ Mod.forget _)).app σ.left).app c x.1) =
    ((SuspensionSanity.zeroHom e0 (framedDiagram d ⋙ Mod.forget _)).app σ.left).app c
      (smulApp (orthogonalSing d) ((framedSuspension 0 d e0).obj σ.left).X
        (invApp (orthogonalSing d) h) x.1)
  rw [hγ]
  refine Eq.trans ?_ (map_hom_smulApp (orthogonalSing d) (framedDiagram d)
    (SuspensionSanity.allDirections e0 σ.left) c (invApp (orthogonalSing d) h) x.1.1.2).symm
  refine congrArg (fun t => smulApp H _ t _) ?_
  exact ContinuousMap.ext fun t => (map_inv (blockInclusion d) _).symm

end NoLooping

/-- **Targets of the source's kind.**  With values in a symmetric monoidal complete target both
spaces are Kan complexes. -/
theorem kanComplex_loopTheories (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hC : IsSymmetricMonoidalComplete C) :
    SSet.KanComplex (framedLoopTheories k d e C).X ∧
      SSet.KanComplex (boundaryLoopTheories k d e C).X :=
  ⟨coherentNat.kanComplex_of_kanComplex fun X => (hC.2 X.1).2.1 X.2.unop,
    coherentNat.kanComplex_of_kanComplex fun X => (hC.2 X.1).2.1 X.2.unop⟩

/-- With no looping a suspended cell, read in all directions, is the cell. -/
theorem exists_suspended_eq (e0 : 0 + (d + 1) = d + 1)
    (p : ((framedDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌) :
    ∃ x : ((framedSuspension 0 d e0 ⋙ Mod.forget _).obj
        (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)) _⦋0⦌,
      ((SuspensionSanity.zeroHom e0 (framedDiagram d ⋙ Mod.forget _)).app
        (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).app _ x = p :=
  ⟨((cubeProductCell (orthogonalSing d) 0 e0 (framedDiagram d) p).app _).app _
      ⟨⟨(fun _ => SimplexCategory.const _ _ 0, (1 : Fin 2)),
        fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩,
    SuspensionSanity.zeroHom_suspensionCell e0 (orthogonalSing d) (framedDiagram d) p
      (fun _ => SimplexCategory.const _ _ 0) _ rfl⟩

/-- The integers with only identity morphisms. -/
noncomputable abbrev integers : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  (gammaConst 1).obj (AddCommMonCat.of ℤ)

/-- **A theory of the source's kind.**  The integers with only identity morphisms are symmetric
monoidal complete with duals.  With no looping, counting with signs is a framed theory with values
in them, whose value at the suspended `±` point is `±1`. -/
theorem exists_framedLoopTheory_integers (e0 : 0 + (0 + 1) = 1) :
    IsSymmetricMonoidalComplete integers ∧ HasDuals integers ∧
      SSet.KanComplex (framedLoopTheories 0 0 e0 integers).X ∧
      ∃ Z : (framedLoopTheories 0 0 e0 integers).X _⦋0⦌, ∀ ε : ℤˣ,
        ∃ x : ((framedSuspension 0 0 e0 ⋙ Mod.forget _).obj
            (((1 : ℕ), op (zeroIndex 1)) : SegalGamma × _)) _⦋0⦌,
          (coherentNat.evalAt (F := framedSuspension 0 0 e0 ⋙ Mod.forget _)
              (G := Functor.uncurry.obj integers) _ x).app _ Z =
            gammaConst.ofElement 1 (op (zeroIndex 1)) ((ε : ℤˣ) : ℤ) := by
  let α : framedSuspension 0 0 e0 ⋙ Mod.forget _ ⟶ Functor.uncurry.obj integers :=
    SuspensionSanity.zeroHom e0 (framedDiagram 0 ⋙ Mod.forget _) ≫
      { app := fun X => (SignedCount.signedCountGamma.app X.1).app X.2
        naturality := fun _ _ f =>
          (Functor.uncurry.map SignedCount.signedCountGamma).naturality f }
  refine ⟨isSymmetricMonoidalComplete_gammaConst 1 ℤ, hasDuals_monoidGamma_int 1,
    (kanComplex_loopTheories 0 0 e0 integers (isSymmetricMonoidalComplete_gammaConst 1 ℤ)).1,
    coherentNat.ofNatTrans α, fun ε => ?_⟩
  obtain ⟨x, hx⟩ := exists_suspended_eq 0 e0 (PBordFrGamma.signedPoint 1 ε)
  refine ⟨x, (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_⟩
  refine (congrArg (((SignedCount.signedCountGamma.app (1 : ℕ)).app
      (op (zeroIndex 1))).app (op ⦋0⦌)) hx).trans ?_
  exact (SignedCount.signedCountGamma_app_vertex _).trans
    (funext fun _ => BordFrGammaSanity.signedCount_signedPoint ε)

end CobordismSingularities.LoopTheorySpacesSanity
