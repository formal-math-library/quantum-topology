import Canon.CobordismGeneral.Values.Proofs.CapGood.ReversedCap
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.GoodCaps
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.SidePairs

/-!
# Right sides of universal caps over a half

Let theories one dimension down be pairs with a cap, forwards, carried to the lower half along a
path from a lower cap.  When the left short edge of the sides is the square of the lower cap and
the path of the boundary in the overlap starts with its top, the right side of a universal cap
over a theory on the lower half, moved back, is a reversed universal cap: lower, universal and
reversed cap share their cells.  So right sides lie in the components carried to the upper half.

## Main results

* `CobordismProgram.Walls.exists_secondEdge_point`: the right short edge is the reversed square.
* `CobordismProgram.Walls.mk_mem_carriedClasses_of_cap`: **the right sides of universal caps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
  CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE pairCorner cornerLeft
  cornerLeft_le cornerSides)
open Canon (mapSpace)
open CobordismGeneral.Slices (forgetLast appendLast)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeIndex cornerCube cubeUnit_cubeAll_val)
open CobordismGeneral.Values

noncomputable section

namespace CobordismProgram.Walls

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **The second short edge of a cap is the square of the reversed cap of one dimension less.** -/
theorem exists_secondEdge_point
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j) :
    ∃ x, (((cubeEdgeFace (j + 1) ≫
        Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1)))).app
            ((lastTwo (j + 1)).obj (Local.Index.mk 1 (DualPart.cellIndex 1 0)))).app (op ⦋0⦌) x) =
      ((cubeAll pairCorner (j + 1)).app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (part pairCorner).toDiagram).app _).app (op ⦋0⦌) secondEdgeElement) ∧
      ((Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)).app _).app (op ⦋0⦌)
          (((forgetLast (j + 2) ⋙ corep (Local.Index.mk 1 (cubeIndex (j + 2)))).map
            (eqToHom (planarIndex j))).app (op ⦋0⦌) x) =
        ((Functor.whiskerLeft (forgetLast (j + 2)) (Functor.whiskerLeft
          (revIndex (Fin.last (j + 1))) (cubeAll pairCorner j))).app _).app (op ⦋0⦌)
            (reversedElement _ boxElement) := by
  obtain ⟨ey, hy⟩ := exists_rightEdgePoint (j + 1)
  obtain ⟨eb, hbox⟩ := reversedElement_val (j := j) _ boxElement
  obtain ⟨ec, hcube⟩ := exists_cornerCube_point j
  refine ⟨(eqToHom ey :), Subtype.ext (hy.trans
    (cubeUnit_cubeAll_val pairCorner (j + 1) _ _ secondEdgeElement).symm), Subtype.ext ?_⟩
  let r := Fin.last (j + 1)
  let f : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ (forgetLast (j + 2)).obj
      ((appendLast (j + 2)).obj ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 1)))) :=
    eqToHom ey ≫ (forgetLast (j + 2)).map (eqToHom (planarIndex j))
  have hr : ((revCell r (Local.Index.mk 1 (cubeIndex (j + 2)))).inv.app _).app (op ⦋0⦌) f =
      (revIndex r).map f := by
    refine Eq.trans (congrArg (((revCell r _).inv.app _).app (op ⦋0⦌))
      (revIndex_map_revIndex_map r f).symm) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (revCell r (Local.Index.mk 1 (cubeIndex (j + 2)))).hom_inv_id _) (op ⦋0⦌)) _
  have hv : ∀ x, ((k.app ((forgetLast (j + 2)).obj ((appendLast (j + 2)).obj
      ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 1)))))).app (op ⦋0⦌) x).1 =
      Local.faceHom (q := cubeIndex (j + 2))
        (CobordismGeneral.Generation.cubeBox j Local.cornerVertices)
        (Function.Embedding.refl (Fin 1)) ≫ x := fun x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hk
      ((forgetLast (j + 2)).obj ((appendLast (j + 2)).obj ((lastTwo j).obj
        (Local.Index.mk 1 (DualPart.cellIndex 1 1)))))) (op ⦋0⦌)) x :)
  refine (congrArg (fun x ↦ ((k.app _).app (op ⦋0⦌) x).1) hr).trans ((hv _).trans
    (Eq.trans ?_ hbox.symm))
  rw [hcube, Category.assoc, eqToHom_trans]
  refine congrArg (_ ≫ ·) ?_
  simp only [f, eqToHom_map, eqToHom_trans]
  rfl

variable {Lp Op : Local.Diagram (j + 3)} {jL : Op ⟶ Lp}

/-- **Right sides of universal caps over a half**, for any presentation: let `lc` be a lower cap
universal in every theory, the first short edge its cell along `l`, the second the cell `k` of the
reversed cap, and let the start `v₀` of the path of the boundary be `lc` on the top. -/
theorem mk_mem_carriedClasses_of_sides (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    {O B E R : Local.Diagram (j + 2)} {i : O ⟶ B} {e : E ⟶ O} {ιE : E ⟶ R} {k : R ⟶ B} [Mono i]
    [Mono ιE] (sq : IsPushout e ιE i k)
    (q' : revIndex (Fin.last (j + 1)) ⋙ cubePart j pairCorner ⟶ B)
    {U : Set (SSet.π₀ (mapSpace B
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1))))}
    (hU : SSet.mapπ₀ (mapSpace.precomp q' _) ⁻¹'
      (SSet.mapπ₀ (revReading (Fin.last (j + 1))
          (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j pairCorner)) ⁻¹'
        capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC))) ⊆ U)
    {w : forgetLast (j + 2) ⋙ E ⟶ Op}
    {Hv : (forgetLast (j + 2) ⋙ O) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op}
    {v₀ vT : forgetLast (j + 2) ⋙ O ⟶ Op}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d) (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hw₀ : ∀ d, SSet.ι₀ ≫
      (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) e) _ ≫ Hv).app d = w.app d)
    {Bc L : Local.Diagram (j + 3)} (β : cubePart (j + 1) pairCorner ⟶ Bc) {σL : L ⟶ Bc}
    {σR : forgetLast (j + 2) ⋙ R ⟶ Bc} {l : L ⟶ Lp}
    {lc : forgetLast (j + 2) ⋙ cubePart j pairCorner ⟶ Lp}
    (hlow : ∀ f : Lp ⟶ Local.model C, SSet.π₀.mk (mapSpace.ofHom (lc ≫ f)) ∈
      SSet.mapπ₀ (readTruncated j pairCorner (Local.model C)) ⁻¹'
        unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC))
    (hfirst : ∃ x, (σL.app _).app (op ⦋0⦌) x = (β.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (part pairCorner).toDiagram).app _).app (op ⦋0⦌) firstEdgeElement) ∧
      (Lp.map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((l.app _).app (op ⦋0⦌) x) =
        (lc.app _).app (op ⦋0⦌) (truncatedElement _ boxElement))
    (hsecond : ∃ x, (σR.app _).app (op ⦋0⦌) x = (β.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (part pairCorner).toDiagram).app _).app (op ⦋0⦌) secondEdgeElement) ∧
      ((Functor.whiskerLeft (forgetLast (j + 2)) k).app _).app (op ⦋0⦌)
          (((forgetLast (j + 2) ⋙ R).map (eqToHom (planarIndex j))).app (op ⦋0⦌) x) =
        ((Functor.whiskerLeft (forgetLast (j + 2)) q').app _).app (op ⦋0⦌)
          (reversedElement _ boxElement))
    (htop : ∃ o, ((Functor.whiskerLeft (forgetLast (j + 2)) i).app _).app (op ⦋0⦌) o =
        ((Functor.whiskerLeft (forgetLast (j + 2)) q').app _).app (op ⦋0⦌)
          (reversedElement _ topElement) ∧
      ((v₀ ≫ jL).app _).app (op ⦋0⦌) o =
        (lc.app _).app (op ⦋0⦌) (truncatedElement _ topElement))
    (z : (mapSpace Lp (Local.model C)) _⦋0⦌)
    (b : (mapSpace Bc (Local.model C)) _⦋0⦌)
    (y : (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0}) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps hC β)
    (hbl : (mapSpace.precomp σL (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp l (Local.model C)).app (op ⦋0⦌) z)
    (hfst : (pullback.fst (mapSpace.precomp w (Local.model C))
        (sideRestriction C ιE)).app (op ⦋0⦌) y =
      (mapSpace.precomp jL (Local.model C)).app (op ⦋0⦌) z)
    (hsnd : (pullback.snd (mapSpace.precomp w (Local.model C))
        (sideRestriction C ιE)).app (op ⦋0⦌) y =
      (mapSpace.precomp σR (Local.model C)).app (op ⦋0⦌) b) :
    SSet.π₀.mk y ∈ carriedClasses sq vT
      (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) e) _ ≫ Hv) w U := by
  obtain ⟨fz, rfl⟩ := mapSpace.ofHom_surjective z
  obtain ⟨fb, rfl⟩ := mapSpace.ofHom_surjective b
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hbl
  rw [mapSpace.precomp_ofHom] at hfst hsnd
  replace hbl := mapSpace.ofHom_injective hbl
  let F := forgetLast (j + 2)
  have hev : Functor.whiskerLeft F e ≫ v₀ = w := NatTrans.ext (funext fun d ↦ by
    rw [← hw₀ d, NatTrans.comp_app _ Hv, NatTrans.comp_app (Functor.whiskerLeft _ _), ← hv₀ d,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Hv.app d) (SSet.ι₀_comp _).symm)
  have hglue : Functor.whiskerLeft F e ≫ v₀ ≫ jL ≫ fz =
      Functor.whiskerLeft F ιE ≫ σR ≫ fb := by
    refine mapSpace.ofHom_injective ?_
    rw [← mapSpace.precomp_ofHom (Functor.whiskerLeft F ιE), ← hsnd,
      ← NatTrans.comp_app_apply, ← pullback.condition, NatTrans.comp_app_apply, hfst,
      mapSpace.precomp_ofHom, ← Category.assoc (Functor.whiskerLeft F e), hev]
  let bu : F ⋙ B ⟶ Local.model C :=
    (isPushout_forgetLast sq).desc (v₀ ≫ jL ≫ fz) (σR ≫ fb) hglue
  rw [mk_mem_carriedClasses_iff hC sq U hv₀ hv₁ rfl hw₀ y (mapSpace.ofHom bu)
    (by rw [mapSpace.precomp_ofHom, hfst, mapSpace.precomp_ofHom, IsPushout.inl_desc])
    (by rw [mapSpace.precomp_ofHom, hsnd, IsPushout.inr_desc])]
  refine hU (Set.mem_preimage.2 ?_)
  have hu := mk_mem_reversedCaps_of_cap hC hA (β ≫ fb) (lc ≫ fz) (Functor.whiskerLeft F q' ≫ bu)
    ?_ (hlow fz) ?_ ?_ ?_
  · rw [Set.mem_preimage, ← mapSpace.precomp_ofHom, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      CobordismGeneral.Slices.precomp_truncationReading, NatTrans.comp_app_apply,
      ← SSet.mapπ₀_mk] at hu
    exact hu
  · rw [presentedCaps, Set.mem_preimage, SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hb
    exact hb
  · obtain ⟨x, hx, hl⟩ := hfirst
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← hx, ← hl, ← NatTrans.comp_app_apply (σL.app _) (fb.app _), ← NatTrans.comp_app, hbl,
      NatTrans.comp_app, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (fz.app _),
      ← fz.naturality, NatTrans.comp_app_apply]
  · obtain ⟨x, hx, hk⟩ := hsecond
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← hx, ← hk, ← NatTrans.comp_app_apply ((Functor.whiskerLeft F k).app _) (bu.app _),
      ← NatTrans.comp_app, IsPushout.inr_desc, NatTrans.comp_app, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply (fb.app _), ← fb.naturality, NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply ((forgetLast (j + 2) ⋙ R).map _), σR.naturality,
      NatTrans.comp_app_apply]
  · obtain ⟨o, ho, hl⟩ := htop
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [← ho, ← hl, ← NatTrans.comp_app_apply ((Functor.whiskerLeft F i).app _) (bu.app _),
      ← NatTrans.comp_app, IsPushout.inl_desc]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

variable {l : (part (cubeWith (j + 1) pairCorner cornerLeft)).toDiagram ⟶ Lp}
  {w : forgetLast (j + 2) ⋙ (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶ Op}

/-- **Right sides of universal caps over the lower half** lie in the carried components. -/
theorem mk_mem_carriedClasses_of_cap (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    {N₁ T₁ : Local.Diagram (j + 2)} {a₁ : N₁ ⟶ T₁}
    {v₁ : (part (cubeCornerBoundary j)).toDiagram ⟶ N₁} {c₁ : (part (cubeCorner j)).toDiagram ⟶ T₁}
    {hc₁ : v₁ ≫ a₁ = Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₁}
    (hP : IsPairsForm hc₁ (presentedCaps (B := (part (cubeCorner j)).toDiagram)
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC) (cubeAll pairCorner j)))
    {φ : forgetLast (j + 2) ⋙ T₁ ⟶ Lp}
    {lc : forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram ⟶ Lp}
    (H : (forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ Lp)
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = lc.app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft (forgetLast (j + 2)) c₁ ≫ φ).app d)
    (hfirst : (Lp.map (eqToHom (planarIndex j))).app (op ⦋0⦌)
        ((l.app _).app (op ⦋0⦌) (leftEdgePoint (j + 1))) =
      (lc.app _).app (op ⦋0⦌) (boxPoint j))
    {e : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram}
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (sq : IsPushout e (part (boundary 1 (cubeIndex (j + 2)))).ι
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) k)
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j)
    {Hv : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op}
    {v₀ vT : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram ⟶ Op}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d) (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hw₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCubeBoundary e)) _ ≫ Hv).app d = w.app d)
    (htop : ((v₀ ≫ jL).app ((appendLast (j + 2)).obj ((lastTwo j).obj
          (Local.Index.mk 1 (DualPart.cellIndex 2 0))))).app (op ⦋0⦌) (topPoint j) =
      (lc.app _).app (op ⦋0⦌) (((Functor.whiskerLeft (forgetLast (j + 2))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))).app _).app (op ⦋0⦌) (topPoint j)))
    (z : (mapSpace Lp (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌)
    (y : (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι) : SSet.{0}) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
      (cubeAll pairCorner (j + 1)))
    (hbl : (mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
        Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
            (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp l (Local.model C)).app (op ⦋0⦌) z)
    (hfst : (pullback.fst (mapSpace.precomp w (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
      (mapSpace.precomp jL (Local.model C)).app (op ⦋0⦌) z)
    (hsnd : (pullback.snd (mapSpace.precomp w (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
      (mapSpace.precomp (cubeEdgeFace (j + 1) ≫
        Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
            (Local.model C)).app (op ⦋0⦌) b) :
    SSet.π₀.mk y ∈ carriedClasses (isPushout_revCell (Fin.last (j + 1)) sq) vT
      (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (reversedCubeBoundary e)) _ ≫ Hv) w
      (reversedCapClasses (presentedCaps (B := (part (cubeCorner j)).toDiagram)
        (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC))
        (cubeAll pairCorner j))) := by
  have : Mono (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) := inferInstance
  have : Mono (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))) :=
    Canon.mono_whiskerLeft (F := revIndex (Fin.last (j + 1))) _ inferInstance
  refine mk_mem_carriedClasses_of_sides hC hA (isPushout_revCell (Fin.last (j + 1)) sq)
    (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (cubeAll pairCorner j :
      cubePart j pairCorner ⟶ (part (cubeCorner j)).toDiagram))
    (preimage_reversedCapClasses_presentedCaps hC _) hv₀ hv₁ hw₀
    (cubeAll pairCorner (j + 1))
    (σL := Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
      Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
    (σR := cubeEdgeFace (j + 1) ≫ Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
      Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
    (lc := Functor.whiskerLeft (forgetLast (j + 2)) (cubeAll pairCorner j) ≫ lc)
    (fun f ↦ mk_mem_preimage_unitCorners_of_pairsForm (B := (part (cubeCorner j)).toDiagram) hC
      (cubeAll pairCorner j) hP H h₀ h₁ f)
    ⟨leftEdgePoint (j + 1), Subtype.ext ((cubeUnit_cubeSide_val _ (j + 1) _ _ _).trans
      (cubeUnit_cubeAll_val pairCorner (j + 1) _ _ firstEdgeElement).symm), hfirst⟩
    (exists_secondEdge_point hk) ⟨topPoint j, Subtype.ext ?_, ?_⟩ z b y hb hbl hfst hsnd
  · obtain ⟨et, ht⟩ := topPoint_val j
    obtain ⟨er, hr⟩ := reversedElement_val (j := j) _ topElement
    exact ht.trans hr.symm
  · refine htop.trans (congrArg ((lc.app _).app (op ⦋0⦌)) (Subtype.ext ?_))
    obtain ⟨et, ht⟩ := topPoint_val j
    obtain ⟨er, hr⟩ := truncatedElement_val (j := j) _ topElement
    exact ht.trans hr.symm

end CobordismProgram.Walls
