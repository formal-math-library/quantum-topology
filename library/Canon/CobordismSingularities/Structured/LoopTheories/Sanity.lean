import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.LoopMorphisms.Sanity
import Canon.CobordismSingularities.Structured.FreeBoundaryAction.Sanity
import Canon.CobordismSingularities.Structured.LoopTheories
import Canon.CobordismSingularities.Structured.LoopTheorySpaces.Sanity
import Canon.CobordismSingularities.Structured.Suspension.Sanity
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.CobordismSingularities.CubeAdjunctArrow
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Tests for framed theories with values in a looping

* With no looping restriction is restriction along the inclusion and the two evaluations are those
  at the point and at the half-interval; the first is `Z ↦ Z(∗)` of framed field theories.
* A theory given by a strict map takes the suspended point and the suspended half-interval to
  their images; translated by `g` it takes them to the images of their translates by `g⁻¹`.
* The universal theory with free boundary is not fixed by a matrix other than the unit one, and
  the universal theories take the point and the half-interval off the unit, with their standard
  framings, also after restriction.
* The target of the value at the half-interval is the value of the restriction at the framed end.
* As a natural map to the looping at the unit, a strict theory takes the half-interval to its
  value there.
* The value at the half-interval lands in the fibre over the unit of the source map on all
  1-morphisms of the looping, and is an equivalence onto it when it is one onto the arrows.
* In the natural numbers as a 2-category no theory in the looping takes the point to `0 ≤ 1`.
-/

namespace CobordismSingularities.LoopTheoriesSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord
open LoopTheorySpacesSanity
open LoopMorphismsSanity (value generator not_looped_id not_outOfUnit_id)

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n)

/-- The half-interval. -/
noncomputable abbrev halfInterval (d : ℕ) :
    ((boundaryDiagram d).obj (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌ :=
  (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel

section Values

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The cell of a point of the looping. -/
noncomputable abbrev objectValue :
    loopObjects (loopDirection e) C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  value _ (not_looped_id (loopDirection e)) C

/-- The cell of an arrow out of the unit of the looping. -/
noncomputable abbrev arrowValue :
    loopUnitArrows (loopDirection e) C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  value _ (not_outOfUnit_id (loopDirection e)) C

/-- A strict theory takes the point to the image of the suspended point. -/
theorem evalLoopPoint_ofNatTrans
    (α : cubeProductUnitOnBoundary e (framedDiagram d ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C) :
    (objectValue k d e C).app _ ((evalLoopPoint k d e C).app _ (coherentNat.ofNatTrans α)) =
      (α.app _).app _ (suspendedObject k d e (PBordFrGamma.point (d + 1))) := by
  refine (congrArg ((objectValue k d e C).app _) (coherentNat.precomp_ofNatTrans _ _)).trans ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The half-interval, suspended. -/
noncomputable abbrev suspendedArrow
    (p : ((boundaryDiagram d).obj
      (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) p) :
    ((cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _)).obj
      (((1 : ℕ), op (morphismIndex n (k + 1))) : SegalGamma × _)) _⦋0⦌ :=
  ((cubeProductUnitCell (orthogonalSing d) k e (boundaryDiagram d) p hp).app _).app _
    (generator _ (not_outOfUnit_id (loopDirection e)))

/-- A strict theory takes the half-interval to the image of the suspended half-interval. -/
theorem evalLoopHalfInterval_ofNatTrans
    (α : cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C) :
    (arrowValue k d e C).app _
        ((evalLoopHalfInterval k d e C).app _ (coherentNat.ofNatTrans α)) =
      (α.app _).app _ (suspendedArrow k d e (halfInterval d) (isTrivialOn_halfInterval d)) := by
  refine (congrArg ((arrowValue k d e C).app _) (coherentNat.precomp_ofNatTrans _ _)).trans ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- Restriction of a strict theory is precomposition with the inclusion. -/
theorem loopTheoriesRestriction_ofNatTrans
    (α : cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C) :
    (loopTheoriesRestriction k d e C).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (cubeProductMap e (Functor.whiskerRight
        (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)) ≫ α) :=
  coherentNat.precomp_ofNatTrans _ _

/-- **The action.**  The theory `g • Z` takes the point to the value of `Z` at `g⁻¹ • point`. -/
theorem evalLoopPoint_smul_ofNatTrans (g : (orthogonalSing d) _⦋0⦌)
    (α : cubeProductUnitOnBoundary e (framedDiagram d ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C) :
    (objectValue k d e C).app _ ((evalLoopPoint k d e C).app _
        (smulApp (orthogonalSing d) (framedLoopTheories k d e C).X g (coherentNat.ofNatTrans α))) =
      (α.app _).app _ (suspendedObject k d e (smulApp (orthogonalSing d)
        ((framedDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X
        (invApp (orthogonalSing d) g) (PBordFrGamma.point (d + 1)))) := by
  let F := framedSuspension k d e ⋙ Mod.forget _
  let α' : F ⟶ Functor.uncurry.obj C := α
  show SSet.yonedaEquiv ((((CoherentFamily.ofNatTrans α' _).translate (orthogonalSing d)
    (SSet.yonedaEquiv.symm g)).precomp (cubeProductCell (orthogonalSing d) k e (framedDiagram d)
      (PBordFrGamma.point (d + 1)))).evalAt _ _) = _
  rw [CoherentFamily.evalAt_precomp, SSet.yonedaEquiv_symm_zero,
    CoherentFamily.evalAt_translate_const, CoherentFamily.evalAt_ofNatTrans,
    SSet.yonedaEquiv_const]
  exact congrArg ((α.app _).app _) (SuspensionSanity.smul_suspensionCell (orthogonalSing d) k e
    (framedDiagram d) (invApp (orthogonalSing d) g) (PBordFrGamma.point (d + 1)) _)

/-- A vertex of the group takes a suspended arrow to the suspension of the translate. -/
theorem smul_suspensionUnitCell (g : (orthogonalSing d) _⦋0⦌)
    (p : ((boundaryDiagram d).obj
      (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) p)
    (hq : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _))
      (smulApp (orthogonalSing d) ((boundaryDiagram d).obj _).X g p)) :
    smulApp (orthogonalSing d)
        ((boundarySuspension k d e ⋙ Mod.forget _).obj
          (((1 : ℕ), op (morphismIndex n (k + 1))) : SegalGamma × _)) g
        (suspendedArrow k d e p hp) =
      suspendedArrow k d e (smulApp (orthogonalSing d) ((boundaryDiagram d).obj _).X g p) hq := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  show smulApp (orthogonalSing d) _ g
      (((boundaryDiagram d).obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _) =
    ((boundaryDiagram d).obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _
  rw [h0]
  simp only [op_id, CategoryTheory.Functor.map_id]
  exact (map_hom_smulApp (orthogonalSing d) _ _ _ _ _).symm.trans
    (congrArg _ (map_hom_smulApp (orthogonalSing d) (boundaryDiagram d) _ _ _ _).symm)

/-- A translated half-interval starts at the unit. -/
theorem isTrivialOn_smul_halfInterval (g : (orthogonalSing d) _⦋0⦌) :
    (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _))
      (smulApp (orthogonalSing d) ((boundaryDiagram d).obj _).X g (halfInterval d)) := by
  intro l φ hφ
  show ((boundaryDiagram d).map _).hom.app _ (((boundaryDiagram d).map _).hom.app _ _) =
    ((boundaryDiagram d).map _).hom.app _ _
  rw [map_hom_smulApp, map_hom_smulApp]
  exact congrArg _ (isTrivialOn_halfInterval d φ hφ)

/-- **The action on theories with free boundary.**  The theory `g • Z` takes the half-interval to
the value of `Z` at its translate by `g⁻¹`. -/
theorem evalLoopHalfInterval_smul_ofNatTrans (g : (orthogonalSing d) _⦋0⦌)
    (α : cubeProductUnitOnBoundary e (boundaryDiagram d ⋙ Mod.forget _) ⟶ Functor.uncurry.obj C) :
    (arrowValue k d e C).app _ ((evalLoopHalfInterval k d e C).app _
        (smulApp (orthogonalSing d) (boundaryLoopTheories k d e C).X g
          (coherentNat.ofNatTrans α))) =
      (α.app _).app _ (suspendedArrow k d e (smulApp (orthogonalSing d)
        ((boundaryDiagram d).obj _).X (invApp (orthogonalSing d) g) (halfInterval d))
        (isTrivialOn_smul_halfInterval d _)) := by
  let F := boundarySuspension k d e ⋙ Mod.forget _
  let α' : F ⟶ Functor.uncurry.obj C := α
  show SSet.yonedaEquiv ((((CoherentFamily.ofNatTrans α' _).translate (orthogonalSing d)
    (SSet.yonedaEquiv.symm g)).precomp (halfIntervalSuspensionCell k d e)).evalAt _ _) = _
  rw [CoherentFamily.evalAt_precomp, SSet.yonedaEquiv_symm_zero,
    CoherentFamily.evalAt_translate_const, CoherentFamily.evalAt_ofNatTrans,
    SSet.yonedaEquiv_const]
  exact congrArg ((α.app _).app _) (smul_suspensionUnitCell k d e _ _ _ _)

/-- **Values in the looping.**  As a natural map to the looping at the unit of `C`, a strict theory
with free boundary takes the half-interval to the value of the theory there, an arrow out of the
unit read among the arrows of the looping. -/
theorem evalLoopHalfInterval_loopingAtUnit
    (α : boundarySuspension k d e ⋙ Mod.forget _ ⟶ Functor.uncurry.obj C)
    (Z : (boundaryLoopTheories k d e C).X _⦋0⦌) (hZ : Z = coherentNat.ofNatTrans α) :
    ∃ β : boundaryDiagram d ⋙ Mod.forget _ ⟶ CubeAdjunct.loopingDiagram e C,
      (β.app (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).app (op ⦋0⦌)
          (halfInterval d) =
        (coherentNat.precomp (CubeAdjunct.toUnitArrowCell e) _).app _
          ((evalLoopHalfInterval k d e C).app (op ⦋0⦌) Z) := by
  subst hZ
  exact ⟨CubeAdjunct.adjunct e C α, CubeAdjunct.adjunct_app_arrow e C (orthogonalSing d)
    (boundaryDiagram d) α (halfInterval d) (isTrivialOn_halfInterval d)⟩

end Values

section Universal

/-- **An example.**  The universal theory takes the point to the suspended point. -/
theorem evalLoopPoint_universal :
    (objectValue k d e _).app _ ((evalLoopPoint k d e (suspendedFramed k d e)).app _
        (coherentNat.ofNatTrans (universalMap k d e))) =
      suspendedObject k d e (PBordFrGamma.point (d + 1)) :=
  (evalLoopPoint_ofNatTrans k d e _ _).trans (by rfl)

/-- The value of the universal theory at the point is not the unit: it is not the suspension of
the empty manifold, the image of the point under the zero morphism of `⟨1⟩`. -/
theorem evalLoopPoint_universal_ne_unit :
    (objectValue k d e _).app _ ((evalLoopPoint k d e (suspendedFramed k d e)).app _
        (coherentNat.ofNatTrans (universalMap k d e))) ≠
      suspendedObject k d e (((framedDiagram d).map (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
        (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
          ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (PBordFrGamma.point (d + 1))) := by
  intro h
  have h2 := suspendedObject_injective k d e ((evalLoopPoint_universal k d e).symm.trans h).symm
  have h3 := congrArg (fun p => p.1.2 (0 : Fin 1)) h2
  have h4 : (PBordFrGamma.point (d + 1)).1.2 (0 : Fin 1) = ∅ := by
    rw [← h3]
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz.1
    obtain ⟨hb, -⟩ := Set.mem_iUnion.1 hβ
    exact (Fin.succ_ne_zero _ ((toBasePoint_toFun _ _).symm.trans hb).symm).elim
  obtain ⟨z, hz⟩ : ((PBordFrGamma.point (d + 1)).1.2 (0 : Fin 1)).Nonempty := by
    let t : Fin (d + 1) → ℝ := fun _ => 1 / 2
    exact ⟨_, (StrSimplex.mem_graphInf_box _ _ _
      ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), (0 : Fin (d + 1) → ℝ))),
        ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm 0⟩)).2
      ⟨rfl, fun q => by norm_num [t, IntSimplex.unitFamily], rfl, rfl⟩⟩
  exact Set.notMem_empty z (h4 ▸ hz)

/-- Different arrows have different suspensions. -/
theorem suspendedArrow_injective {p q} (hp) (hq)
    (h : suspendedArrow k d e p hp = suspendedArrow k d e q hq) : p = q :=
  (cubeProductUnitCell_recover (orthogonalSing d) e (boundaryDiagram d)
      (not_outOfUnit_id (loopDirection e)) p hp).symm.trans
    ((congrArg (fun s => ((boundaryDiagram d).map (Prod.mkHom (𝟙 _)
      (eqToHom (lastDirections_morphismIndex e).symm).op :
      (((1 : ℕ), op ((lastDirections e).obj (morphismIndex n (k + 1)))) : SegalGamma × _) ⟶
        ((1 : ℕ), op (morphismIndex (d + 1) 1)))).hom.app _ s.1.2) h).trans
      (cubeProductUnitCell_recover (orthogonalSing d) e (boundaryDiagram d)
        (not_outOfUnit_id (loopDirection e)) q hq))

/-- The universal theory with free boundary takes the half-interval to the suspended
half-interval. -/
theorem evalLoopHalfInterval_universal :
    (arrowValue k d e _).app _ ((evalLoopHalfInterval k d e (suspendedBoundary k d e)).app _
        (coherentNat.ofNatTrans (universalBoundaryMap k d e))) =
      suspendedArrow k d e (halfInterval d) (isTrivialOn_halfInterval d) :=
  (evalLoopHalfInterval_ofNatTrans k d e _ _).trans (by rfl)

/-- The action on theories with free boundary is free on the universal one. -/
theorem smul_universalBoundary_ne {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ≠ 1) :
    smulApp (orthogonalSing d) (boundaryLoopTheories k d e (suspendedBoundary k d e)).X
        (FreeBoundaryActionSanity.vertexAt g)
        (coherentNat.ofNatTrans (universalBoundaryMap k d e)) ≠
      coherentNat.ofNatTrans (universalBoundaryMap k d e) := by
  intro h
  have h1 := congrArg (fun Z => (arrowValue k d e _).app (op ⦋0⦌)
    ((evalLoopHalfInterval k d e (suspendedBoundary k d e)).app _ Z)) h
  have h2 := suspendedArrow_injective k d e (isTrivialOn_smul_halfInterval d
      (invApp (orthogonalSing d) (FreeBoundaryActionSanity.vertexAt g)))
    (isTrivialOn_halfInterval d)
    ((evalLoopHalfInterval_smul_ofNatTrans k d e _ _ _).symm.trans
      (h1.trans (evalLoopHalfInterval_universal k d e)))
  exact inv_ne_one.2 hg (FreeBoundaryActionSanity.rotatedCone_injective
    (Eq.trans h2 FreeBoundaryActionSanity.rotatedCone_one.symm))

/-- The value of the universal theory with free boundary at the half-interval is not the unit: it
is no arrow of the empty manifold. -/
theorem evalLoopHalfInterval_universal_ne_unit
    (q : ((boundaryDiagram d).obj
      (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hq : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) q)
    (hempty : q.1.2 (Fin.last 1) (0 : Fin 1) = ∅) :
    (arrowValue k d e _).app _ ((evalLoopHalfInterval k d e (suspendedBoundary k d e)).app _
        (coherentNat.ofNatTrans (universalBoundaryMap k d e))) ≠ suspendedArrow k d e q hq := by
  intro h
  have h2 := suspendedArrow_injective k d e _ _
    ((evalLoopHalfInterval_universal k d e).symm.trans h)
  obtain ⟨z, hz, -⟩ := FreeBoundaryActionSanity.exists_mem_rotatedCone
    (1 : Matrix.orthogonalGroup (Fin d) ℝ) 0
  rw [FreeBoundaryActionSanity.rotatedCone_one] at hz
  change z ∈ (halfInterval d).1.2 (Fin.last 1) (0 : Fin 1) at hz
  rw [h2, hempty] at hz
  exact Set.notMem_empty z hz

/-- The restriction of the universal theory with free boundary takes the point to the suspension
of the point with empty free boundary, which is not the suspension of the empty manifold. -/
theorem evalLoopPoint_restriction_universal :
    (objectValue k d e _).app _ ((evalLoopPoint k d e (suspendedBoundary k d e)).app _
        ((loopTheoriesRestriction k d e (suspendedBoundary k d e)).app _
          (coherentNat.ofNatTrans (universalBoundaryMap k d e)))) =
      ((cubeProductCell (orthogonalSing d) k e (boundaryDiagram d)
        (((Functor.uncurry.map (halfIntervalEndModInclusion d)).app
          (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom.app _
            (PBordFrGamma.point (d + 1)))).app _).app _
        (generator _ (not_looped_id (loopDirection e))) := by
  rw [loopTheoriesRestriction_ofNatTrans]
  refine (evalLoopPoint_ofNatTrans k d e _ _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (SuspensionSanity.cubeProductCell_map (orthogonalSing d) k e (framedDiagram d)
      (Functor.uncurry.map (halfIntervalEndModInclusion d)) (PBordFrGamma.point (d + 1))) _) _) _

/-- **The standard framing of the point.** The universal theory takes the point to the suspension
of a non-empty framed bordism at whose points every vector has itself as its framing. -/
theorem evalLoopPoint_universal_framing :
    ∃ p : ((framedDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌,
      (objectValue k d e _).app _ ((evalLoopPoint k d e (suspendedFramed k d e)).app _
          (coherentNat.ofNatTrans (universalMap k d e))) = suspendedObject k d e p ∧
        (p.1.2 (0 : Fin 1)).Nonempty ∧
        ∀ z ∈ p.1.2 (0 : Fin 1),
          (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) = WithLp.toLp 2 z.1.2.2 := by
  refine ⟨_, evalLoopPoint_universal k d e, LoopTheorySpacesSanity.point_nonempty d,
    fun z hz => ?_⟩
  rw [((PBordFrGamma.mem_point_graph (d + 1) z).1 hz).2.2.2]

/-- **The framing along the free boundary.** The universal theory takes the half-interval to the
suspension of an arrow on whose free boundary every vector `w` is tangent and is framed by `w`. -/
theorem evalLoopHalfInterval_universal_framing :
    ∃ (q : ((boundaryDiagram d).obj
        (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
      (hq : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
        (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) q),
      (arrowValue k d e _).app _ ((evalLoopHalfInterval k d e (suspendedBoundary k d e)).app _
          (coherentNat.ofNatTrans (universalBoundaryMap k d e))) = suspendedArrow k d e q hq ∧
        ∀ w : Fin d → ℝ, ∃ z ∈ q.1.2 (Fin.last 1) (0 : Fin 1),
          (fun a => z.1.2.2 a.succ) = w ∧
            WithLp.ofLp (show EuclideanSpace ℝ (Fin d) from z.2.snd) = w := by
  refine ⟨_, _, evalLoopHalfInterval_universal k d e, fun w => ?_⟩
  obtain ⟨z, hz, hw⟩ :=
    FreeBoundaryActionSanity.exists_mem_rotatedCone (1 : Matrix.orthogonalGroup (Fin d) ℝ) w
  have hf := FreeBoundaryActionSanity.rotatedCone_vertex _ hz
  rw [FreeBoundaryActionSanity.rotatedCone_one] at hz
  exact ⟨z, hz, hw, by simpa [hw] using hf⟩

/-- **Restriction keeps the framing and the side.** The restriction of the universal theory with
free boundary takes the point to the suspension of a manifold with every vector framed by itself,
at the radial coordinate `1`, off the free boundary. -/
theorem evalLoopPoint_restriction_universal_framing :
    ∃ q : ((boundaryDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌,
      (objectValue k d e _).app _ ((evalLoopPoint k d e (suspendedBoundary k d e)).app _
          ((loopTheoriesRestriction k d e (suspendedBoundary k d e)).app _
            (coherentNat.ofNatTrans (universalBoundaryMap k d e)))) =
        ((cubeProductCell (orthogonalSing d) k e (boundaryDiagram d) q).app _).app _
          (generator _ (not_looped_id (loopDirection e))) ∧
      ∀ v : Fin (d + 1) → ℝ, ∃ z ∈ q.1.2 0 (0 : Fin 1), z.1.1.1 0 = 1 ∧ z.1.2.2 = v ∧
        (show EuclideanSpace ℝ (Fin (d + 1)) from z.2.snd) = WithLp.toLp 2 v :=
  ⟨_, evalLoopPoint_restriction_universal k d e,
    FreeBoundaryActionSanity.inclusion_point d⟩

end Universal

section NoLooping

variable (e0 : 0 + (d + 1) = d + 1)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))

/-- With no looping, restriction is restriction along the inclusion of the framed bordisms. -/
theorem boundaryCoreHom_restriction :
    boundaryCoreHom d e0 C ≫ loopTheoriesRestriction 0 d e0 C =
      (symmMonoidalFun.precomp (halfIntervalEnd d).frInclusion C).app (op (zeroIndex (d + 1))) ≫
        framedCoreHom d e0 C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  refine congrArg (fun t => coherentNat.precomp t _) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (pointCell_hom_ext d _ _))
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((Functor.whiskerRight
    (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)).naturality
      (SuspensionSanity.allDirections e0 X)) Δ) s.1.2).symm

/-- The vertices of the looped cell over the point. -/
def zeroHomIndex (d : ℕ) : morphismIndex (d + 1) (0 : Fin (d + 1)).val ⟶ zeroIndex (d + 1) :=
  toZero _

/-- A degenerate cell on an object, restricted and moved. -/
theorem map_map_toZero {N : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) {X : SegalGamma}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X) {c c' : Fin N → SimplexCategory} (φ : c' ⟶ c)
    (z : c ⟶ zeroIndex N) (p : (A.obj (1 : ℕ)).Obj) :
    ((A.map g).app (op c')).app _ (((A.obj (1 : ℕ)).map φ.op).app _
        (((A.obj (1 : ℕ)).map z.op).app _ p)) =
      ((Functor.uncurry.obj A).map (Prod.mkHom g (toZero c').op :
        (((1 : ℕ), op (zeroIndex N)) : SegalGamma × _) ⟶ (X, op c'))).app _ p := by
  have hz : z.op ≫ φ.op = (toZero c').op :=
    Quiver.Hom.unop_inj (SuspensionSanity.hom_ext_of_zero (fun _ => rfl) _ _)
  have h1 : ((A.obj (1 : ℕ)).map φ.op).app _ (((A.obj (1 : ℕ)).map z.op).app _ p) =
      ((A.obj (1 : ℕ)).map (toZero c').op).app _ p := by
    rw [← hz, CategoryTheory.Functor.map_comp]
    rfl
  rw [h1]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((A.map g).naturality (toZero c').op) (op ⦋0⦌)) p

/-- With no looping, a suspended cell read in all directions is the degenerate cell, moved. -/
theorem cubeProductCell_zeroHom_app {m : ℕ} (G : SSet.{0}) [GrpObj G] (e0 : 0 + m = m)
    (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌)
    (X : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (s : ((pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex m 0))).obj X).obj Δ) :
    ((cubeProductCell G 0 e0 A p ≫ SuspensionSanity.zeroHom e0 (A ⋙ Mod.forget _)).app X).app Δ s =
      (A.obj X).X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        ((A.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2) (toZero X.2.unop).op :
          (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _) ⟶ X)).hom.app _ p) := by
  show (A.map _).hom.app Δ ((A.obj _).X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
    ((A.map _).hom.app _ ((A.map _).hom.app _ p))) = _
  rw [NatTrans.naturality_apply]
  refine congrArg _ ?_
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Mod.comp_hom', ← Mod.comp_hom',
    ← A.map_comp, ← A.map_comp]
  refine congrArg (fun t => (A.map t).hom.app _ p)
    (Prod.ext ?_ (Quiver.Hom.unop_inj (SuspensionSanity.hom_ext_of_zero (fun _ => rfl) _ _)))
  exact SegalGamma.hom_ext fun t => by fin_cases t <;> rfl

/-- A restricted and moved cell. -/
theorem map_uncurry {N : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) {X : SegalGamma}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X) {c c' : Fin N → SimplexCategory} (φ : c' ⟶ c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) :
    ((A.map g).app (op c')).app _ (((A.obj (1 : ℕ)).map φ.op).app _ p) =
      ((Functor.uncurry.obj A).map (Prod.mkHom g φ.op :
        (((1 : ℕ), op c) : SegalGamma × _) ⟶ (X, op c'))).app _ p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((A.map g).naturality φ.op) (op ⦋0⦌)) p

/-- With no looping, a suspended arrow read in all directions is the arrow, restricted and
moved. -/
theorem cubeProductUnitCell_zeroHom_app {m : ℕ} (G : SSet.{0}) [GrpObj G]
    (e0 : 0 + (m + 1) = m + 1)
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p)
    (X : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (s : ((pointedCellDiagram.{0} (UnitPart.outOfUnit (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))
      (morphismIndex (m + 1) (0 + 1)))).obj X).obj Δ) :
    ((cubeProductUnitCell G 0 e0 A p hp ≫
        SuspensionSanity.zeroHom e0 (A ⋙ Mod.forget _)).app X).app Δ s =
      (A.obj X).X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        ((A.map (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2) s.down.1.1.op :
          (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶ X)).hom.app _ p) := by
  show (A.map _).hom.app Δ ((A.obj _).X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
    ((A.map _).hom.app _ ((A.map _).hom.app _ p))) = _
  rw [NatTrans.naturality_apply]
  refine congrArg _ ?_
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Mod.comp_hom', ← Mod.comp_hom',
    ← A.map_comp, ← A.map_comp]
  refine congrArg (fun t => (A.map t).hom.app _ p) (Prod.ext ?_ ?_)
  · exact SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
  · refine Quiver.Hom.unop_inj (funext fun j => ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    refine (SuspensionSanity.eqToHom_val (lastDirections_morphismIndex e0) j _).trans ?_
    have key : ∀ {c c' : Fin (m + 1) → SimplexCategory} (f : c ⟶ c') (i : Fin (m + 1))
        (h : i = j) (w : c j ⟶ c i) (_ : ∀ y, ((w.toOrderHom y) : ℕ) = y.val) (y),
        ((f i).toOrderHom (w.toOrderHom y) : ℕ) = ((f j).toOrderHom y : ℕ) := by
      rintro c c' f i rfl w hw y
      rw [show w.toOrderHom y = y from Fin.ext (hw y)]
    refine key s.down.1.1 _ (SuspensionSanity.lastDirection_zero e0 j) _ (fun y => ?_) x
    have kv : ∀ {a b : SimplexCategory} (p : a = b) (z : Fin (a.len + 1)),
        ((eqToHom p).toOrderHom z).val = z.val := by
      rintro a b rfl z
      rfl
    exact kv (congrArg X.2.unop (SuspensionSanity.lastDirection_zero e0 j).symm) y

/-- With no looping, the value at the point is evaluation of functors at the point. -/
theorem framedCoreHom_evalLoopPoint :
    framedCoreHom d e0 C ≫ evalLoopPoint 0 d e0 C =
      loopObjectsEval (0 : Fin (d + 1))
        ((((PBordFrGamma (d + 1) (d + 1)).obj (1 : ℕ)).map (zeroHomIndex d).op).app _
          (PBordFrGamma.point (d + 1))) (fun _ _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)) C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
  refine congrArg (fun t => coherentNat.precomp t _) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (pointCell_hom_ext d _ _))
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine (cubeProductCell_zeroHom_app (orthogonalSing d) e0 (framedDiagram d)
    (PBordFrGamma.point (d + 1)) X Δ s).trans ?_
  refine congrArg ((((PBordFrGamma (d + 1) (d + 1)).obj X.1).obj X.2).map _) ?_
  exact (map_map_toZero (PBordFrGamma (d + 1) (d + 1)) _ s.down.1.1 (zeroHomIndex d)
    (PBordFrGamma.point (d + 1))).symm

/-- With no looping, the value at the half-interval is evaluation of functors at the cone. -/
theorem boundaryCoreHom_evalLoopHalfInterval :
    boundaryCoreHom d e0 C ≫ evalLoopHalfInterval 0 d e0 C =
      loopUnitArrowsEval (0 : Fin (d + 1))
        ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel)
        ((halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel) C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
  refine congrArg (fun t => coherentNat.precomp t _) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (pointCell_hom_ext d _ _))
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine (cubeProductUnitCell_zeroHom_app (orthogonalSing d) e0 (boundaryDiagram d)
    (halfInterval d) (isTrivialOn_halfInterval d) X Δ s).trans ?_
  refine congrArg ((((halfIntervalEnd d).datum.bord.obj X.1).obj X.2).map _) ?_
  exact (map_uncurry (halfIntervalEnd d).datum.bord _ s.down.1.1 (halfInterval d)).symm

/-- With no looping, the value at the point is the evaluation `Z ↦ Z(∗)` of framed field
theories. -/
theorem framedCoreHom_evalPoint :
    framedCoreHom d e0 C ≫ evalLoopPoint 0 d e0 C ≫ objectValue 0 d e0 C =
      PBordFrGamma.evalPoint (d + 1) C := by
  rw [← Category.assoc, framedCoreHom_evalLoopPoint, PBordFrGamma.evalPoint,
    symmMonoidalFun.evalObj_eq]
  refine (coherentNat.precomp_evalAt _ _ _).trans ?_
  congr 1
  refine Prod.ext ?_ (congrArg ULift.up
    ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex (d + 1) _).elim _ _))
  have h1 : SegalGamma.ofFun (m := 1) (fun _ => (1 : Fin 2)) = 𝟙 _ :=
    SegalGamma.hom_ext fun t => by fin_cases t <;> rfl
  have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h3 : (zeroHomIndex d).op = 𝟙 (op (zeroIndex (d + 1))) :=
    Quiver.Hom.unop_inj (SuspensionSanity.hom_ext_of_zero (fun _ => rfl) _ _)
  let A := PBordFrGamma (d + 1) (d + 1)
  change ((A.obj (1 : ℕ)).obj (op (zeroIndex (d + 1)))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (((A.map (SegalGamma.ofFun (m := 1) fun _ => (1 : Fin 2))).app (op (zeroIndex (d + 1)))).app _
      (((A.obj (1 : ℕ)).map (𝟙 (zeroIndex (d + 1))).op).app _
        (((A.obj (1 : ℕ)).map (zeroHomIndex d).op).app _ (PBordFrGamma.point (d + 1))))) = _
  rw [h1, h2, h3, A.map_id, op_id, op_id, CategoryTheory.Functor.map_id]
  erw [(A.obj (1 : ℕ)).map_id]
  rfl

end NoLooping

section Target

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The end of the half-interval as a framed manifold at the zero multi-index. -/
noncomputable def framedEnd (d : ℕ) :
    ((framedDiagram d).obj (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌ :=
  (((PBordFrGamma (d + 1) (d + 1)).obj (1 : ℕ)).map (Quiver.Hom.op
    (X := zeroIndex (d + 1)) (Y := morphismIndex (d + 1) (0 : Fin (d + 1)).val)
    fun _ => SimplexCategory.const _ _ 0)).app _ (halfIntervalEnd d).object

/-- The inclusion takes the framed end to the target of the half-interval. -/
theorem inclusion_framedEnd :
    (((Functor.uncurry.map (halfIntervalEndModInclusion d)).app
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom.app _ (framedEnd d)) =
      ((boundaryDiagram d).map (Prod.mkHom (𝟙 _) (SuspensionSanity.lastVertex d).op :
        (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶
          ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (halfInterval d) := by
  let z : zeroIndex (d + 1) ⟶ morphismIndex (d + 1) (0 : Fin (d + 1)).val :=
    fun _ => SimplexCategory.const _ _ 0
  have hz : z ≫ targetHom (0 : Fin (d + 1)) = SuspensionSanity.lastVertex d := by
    funext j
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    show ((targetHom (0 : Fin (d + 1)) j).toOrderHom ((z j).toOrderHom x)).val =
      (morphismIndex (d + 1) 1 j).len
    by_cases hj : j = 0
    · subst hj
      exact targetHom_self_val _ _
    · have h1 : morphismIndex (d + 1) 1 j = ⦋0⦌ :=
        morphismIndex_of_le (Nat.one_le_iff_ne_zero.2 fun h => hj (Fin.ext h))
      refine (targetHom_ne_val hj _).trans ?_
      show (0 : ℕ) = _
      rw [h1]
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    (((halfIntervalEnd d).frInclusion.app (1 : ℕ)).naturality z.op) (op ⦋0⦌))
    (halfIntervalEnd d).object
  refine Eq.trans hn ((congrArg (fun t =>
    (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map z.op).app (op ⦋0⦌) t)
      (halfIntervalEnd d).target_cone.symm).trans ?_)
  refine Eq.trans ?_ (map_uncurry (halfIntervalEnd d).datum.bord (𝟙 _)
    (SuspensionSanity.lastVertex d) (halfInterval d))
  rw [← hz, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map_comp (targetHom (0 : Fin (d + 1))).op z.op)
    (op ⦋0⦌)) (halfInterval d)).symm

/-- **The target.**  The target of the value at the half-interval is the value of the restriction
at the framed end. -/
theorem evalLoopHalfInterval_comp_loopTarget :
    evalLoopHalfInterval k d e C ≫ loopTarget (loopDirection e) C =
      loopTheoriesRestriction k d e C ≫
        coherentNat.precomp (cubeProductCell (orthogonalSing d) k e (framedDiagram d) (framedEnd d))
          (Functor.uncurry.obj C) := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  refine congrArg (fun t => coherentNat.precomp t _) ?_
  refine (SuspensionSanity.target_suspensionUnitCell (orthogonalSing d) k e (boundaryDiagram d)
    (halfInterval d) (isTrivialOn_halfInterval d)).trans (Eq.trans ?_
      (SuspensionSanity.cubeProductCell_map (orthogonalSing d) k e (framedDiagram d)
        (Functor.uncurry.map (halfIntervalEndModInclusion d)) (framedEnd d)).symm)
  exact congrArg (cubeProductCell (orthogonalSing d) k e (boundaryDiagram d))
    (inclusion_framedEnd d).symm

/-- **Among all 1-morphisms.**  For Kan levels, contractible at `⟨0⟩`, the value at the half-interval
lands in the homotopy fibre over the unit of the source map on all 1-morphisms of the looping, and
identifies the theories with free boundary with that fibre as soon as it identifies them with the
arrows out of the unit. -/
theorem evalLoopHalfInterval_sourceFibre (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (cC : ∀ K, IsWeakEquivalence (toUnit ((C.obj (0 : ℕ)).obj K))) :
    ∃ f : (boundaryLoopTheories k d e C).X ⟶ hoPullback (Z := loopObjects (loopDirection e) C)
        (((loopingAtUnit (loopDirection e).castSucc C).obj (1 : ℕ)).map
          (LoopingSource.loopSource (loopDirection e) :
            zeroIndex (n - k) ⟶ morphismIndex (n - k) 1).op)
        (LoopingSource.zeroToObjects (loopDirection e) C),
      (∃ g, IsWeakEquivalence g ∧ f = evalLoopHalfInterval k d e C ≫ g) ∧
      (IsWeakEquivalence (evalLoopHalfInterval k d e C) → IsWeakEquivalence f) := by
  obtain ⟨g, hg, -⟩ := LoopMorphismsSanity.isWeakEquivalence_sourceFibre (loopDirection e) C kC cC
  exact ⟨_, ⟨g, hg, rfl⟩, fun h => h.comp hg⟩

end Target

/-- **A non-example.**  In the natural numbers as a 2-category no theory in the looping takes the
point to `0 ≤ 1`: both ends of the looped direction are at the unit. -/
theorem not_exists_twoArrow :
    ¬ ∃ Z : (framedLoopTheories 1 0 (rfl : 1 + 1 = 2) LoopMorphismsSanity.natTwo).X _⦋0⦌,
      (objectValue 1 0 rfl LoopMorphismsSanity.natTwo).app _
          ((evalLoopPoint 1 0 rfl LoopMorphismsSanity.natTwo).app _ Z) =
        LoopMorphismsSanity.twoArrow 0 1 (Nat.zero_le 1) := by
  rintro ⟨Z, hZ⟩
  exact Nat.one_ne_zero
    ((LoopMorphismsSanity.exists_loopObject_twoArrow_iff 0 1 (Nat.zero_le 1)).1 ⟨_, hZ⟩).2

end CobordismSingularities.LoopTheoriesSanity
