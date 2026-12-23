import Canon.CobordismProgram.Wall.Proofs.Base.Cap.SideCaps

/-!
# Pairs with a universal cap are the values on a half

Let the theories of a base be the pairs of theories on two halves agreeing on their overlap, let
the sides of a universal cap lie in the halves, the left part in the lower one and the right short
edge times the cube in the upper one, and give the boundary of the cap up to homotopy.  Let
theories one dimension down, forwards and backwards, be pairs with a cap, carried to the upper
half and the overlap backwards, and let paths join the edges of the sides to the carried caps,
forwards in the lower half and backwards in the upper one, with a common top.  Then evaluation on
the lower half is a weak equivalence on pairs of a theory of the base and a universal cap.

The base is that of the regular walls, the halves those of the last times of their slices, and
the cap one dimension down the corner on the wall.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_cubeCapPairs_of_cover`
* `CobordismProgram.Walls.isWeakEquivalence_capPairs_of_precomp`: pairs along a comparison.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE capPairs pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismGeneral.Slices (forgetLast appendLast)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeIndex cornerCube)
open CobordismGeneral.Values

noncomputable section

namespace CobordismProgram.Walls

/-- **Pairs along a comparison of the base**: when theories of `F` are those of `P` along `φ`,
evaluation on pairs over `P` follows from evaluation at the image on pairs over `F`. -/
theorem isWeakEquivalence_capPairs_of_precomp {n : ℕ} {Z O B P F : Local.Diagram n}
    (hZ : Canon.IsInjectivelyFibrant Z) {φ : P ⟶ F}
    (hφ : Canon.IsWeakEquivalence (mapSpace.precomp φ Z)) (v : O ⟶ P) (i : O ⟶ B) [Mono i]
    (U : Set (SSet.π₀ (mapSpace B Z))) {d : Local.Index n} (x : (P.obj d) _⦋0⦌)
    (h : Canon.IsWeakEquivalence ((capPairs (mapSpace.precomp (v ≫ φ) Z)
      (mapSpace.precomp i Z) U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp (elementMap ((φ.app d).app (op ⦋0⦌) x)) Z)) :
    Canon.IsWeakEquivalence ((capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U).ι ≫
      pullback.fst _ _ ≫ mapSpace.precomp (elementMap x) Z) := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp (v ≫ φ) Z) (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp (v ≫ φ) Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp (v ≫ φ) Z) (mapSpace.precomp i Z))
  have : SSet.KanComplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z))
  let κ : pullback (mapSpace.precomp (v ≫ φ) Z) (mapSpace.precomp i Z) ⟶
      pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) :=
    pullback.map _ _ _ _ (mapSpace.precomp φ Z) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Canon.mapSpace.precomp_comp]) (by simp)
  have hκ : Canon.IsWeakEquivalence κ :=
    CobordismLow.Slices.isWeakEquivalence_pullback_map_flip _ _ hφ (.of_isIso _) (.of_isIso _)
  obtain ⟨g, hg, hgw⟩ := CobordismLow.Local.isWeakEquivalence_capPairs_lift hκ
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
  refine (Canon.IsWeakEquivalence.comp_iff_right hgw).1 ?_
  have hκf : κ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp φ Z :=
    pullback.lift_fst _ _ _
  rw [reassoc_of% hg, reassoc_of% hκf, ← Canon.mapSpace.precomp_comp,
    CobordismGeneral.Slices.elementMap_comp]
  exact h

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Pairs with a universal cap are the values on the lower half**, over a cover of the base. -/
theorem isWeakEquivalence_cubeCapPairs_of_cover (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    {F Lp Rp Op : Local.Diagram (j + 3)} {jL : Op ⟶ Lp} {jR : Op ⟶ Rp} [Mono jL] [Mono jR]
    {iL : Lp ⟶ F} {iR : Rp ⟶ F} (hsq : jL ≫ iL = jR ≫ iR)
    (hcover : Canon.IsWeakEquivalence (pullback.lift (mapSpace.precomp iL (Local.model C))
      (mapSpace.precomp iR (Local.model C))
      (f := mapSpace.precomp jL (Local.model C)) (g := mapSpace.precomp jR (Local.model C))
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hsq])))
    {K : SSet.{0}} {evL : mapSpace Lp (Local.model C) ⟶ K} (hevL : Canon.IsWeakEquivalence evL)
    {ev : mapSpace F (Local.model C) ⟶ K}
    (hev : Canon.IsHomotopic ev (mapSpace.precomp iL (Local.model C) ≫ evL))
    {v : (part (cubeCornerBoundary (j + 1))).toDiagram ⟶ F}
    {g : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶ F}
    {l : (part (cubeWith (j + 1) pairCorner cornerLeft)).toDiagram ⟶ Lp}
    {r : forgetLast (j + 2) ⋙ corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ Rp}
    {w : forgetLast (j + 2) ⋙ (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶ Op}
    (hgL : Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ g = l ≫ iL)
    (hgR : cubeEdgeFace (j + 1) ≫ g = r ≫ iR)
    (hl : cubeEdgeEnds (j + 1) ≫ l = w ≫ jL)
    (hr : w ≫ jR = Functor.whiskerLeft (forgetLast (j + 2))
      (part (boundary 1 (cubeIndex (j + 2)))).ι ≫ r)
    (hhom : Canon.IsHomotopic
      (mapSpace.precomp (Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫ v)
        (Local.model C))
      (mapSpace.precomp g (Local.model C)))
    (hidle : ∀ z, SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (j + 1) ≫ l)
        (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC)
    {N₁ T₁ : Local.Diagram (j + 2)} {a₁ : N₁ ⟶ T₁}
    {v₁ : (part (cubeCornerBoundary j)).toDiagram ⟶ N₁}
    {c₁ : (part (cubeCorner j)).toDiagram ⟶ T₁}
    {hc₁ : v₁ ≫ a₁ = Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₁}
    (hP : IsPairsForm hc₁ (presentedCaps (B := (part (cubeCorner j)).toDiagram)
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC) (cubeAll pairCorner j)))
    (hPrev : IsPairsForm hc₁ (presentedCaps (B := (part (cubeCorner j)).toDiagram)
      (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
        (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC))
      (cubeAll pairCorner j)))
    {φT : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ T₁ ⟶ Rp}
    {φN : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ N₁ ⟶ Op}
    (hφ : Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) a₁) ≫ φT = φN ≫ jR)
    (hφT : Canon.IsWeakEquivalence (mapSpace.precomp φT (Local.model C)))
    (hφN : Canon.IsWeakEquivalence (mapSpace.precomp φN (Local.model C)))
    {e : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram}
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (sq : IsPushout e (part (boundary 1 (cubeIndex (j + 2)))).ι
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) k)
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j)
    {Hv : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op}
    {Hk : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Rp}
    (hH : Hv ≫ jR = Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
        (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ Hk)
    (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = (Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) v₁) ≫ φN).app d)
    (hk₁ : ∀ d, SSet.ι₁ ≫ Hk.app d = (Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) c₁) ≫ φT).app d)
    (hk₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight
        (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫ Hk).app d = r.app d)
    {φ : forgetLast (j + 2) ⋙ T₁ ⟶ Lp}
    {lc : forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram ⟶ Lp}
    (H : (forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ Lp)
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = lc.app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft (forgetLast (j + 2)) c₁ ≫ φ).app d)
    (hfirst : (Lp.map (eqToHom (planarIndex j))).app (op ⦋0⦌)
        ((l.app _).app (op ⦋0⦌) (leftEdgePoint (j + 1))) =
      (lc.app _).app (op ⦋0⦌) (boxPoint j))
    {v₀ : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram ⟶ Op}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d)
    (htop : ((v₀ ≫ jL).app ((appendLast (j + 2)).obj ((lastTwo j).obj
          (Local.Index.mk 1 (DualPart.cellIndex 2 0))))).app (op ⦋0⦌) (topPoint j) =
      (lc.app _).app (op ⦋0⦌) (((Functor.whiskerLeft (forgetLast (j + 2))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))).app _).app (op ⦋0⦌) (topPoint j))) :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp v (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))
        (presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
          (cubeAll pairCorner (j + 1)))).ι ≫ pullback.fst _ _ ≫ ev) := by
  let Z := Local.model C
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF : Canon.IsInjectivelyFibrant Z := Local.isInjectivelyFibrant_model hT
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hK : ∀ W : Local.Diagram (j + 3), SSet.KanComplex (mapSpace W Z) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  have := Canon.mapSpace.fibration_precomp jL hF
  have := Canon.mapSpace.fibration_precomp
    (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1)))) hF
  let ι := (part (boundary 1 (cubeIndex (j + 2)))).ι
  have : Mono (Functor.whiskerLeft (forgetLast (j + 2)) ι) :=
    Canon.mono_whiskerLeft (F := forgetLast (j + 2)) ι inferInstance
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft (forgetLast (j + 2)) ι) hF
  let jS := Sub.homOfLE (part_mono (cubeSides_le_cubeCornerBoundary (n := j + 1)))
  let iO := Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1)))
  have : Mono (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) := inferInstance
  have : Mono (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))) :=
    Canon.mono_whiskerLeft (F := revIndex (Fin.last (j + 1))) _ inferInstance
  have : Fibration (mapSpace.precomp iO Z ≫ mapSpace.precomp jS Z) := by
    rw [← Canon.mapSpace.precomp_comp]
    exact Canon.mapSpace.fibration_precomp (jS ≫ iO) hF
  -- the path of the boundary of the cube
  have hH' : (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (reversedCubeBoundary e)) _ ≫ Hv) ≫ jR =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) ι) _ ≫
        Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫
          Hk := by
    rw [Category.assoc, hH, ← Category.assoc, ← Category.assoc, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
    exact congrArg (fun f ↦ Functor.whiskerRight (Functor.whiskerLeft _ f) _ ≫ Hk)
      (isPushout_revCell (Fin.last (j + 1)) sq).w
  have hw₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCubeBoundary e)) _ ≫ Hv).app d = w.app d := fun d ↦ by
    rw [← cancel_mono (jR.app d), Category.assoc, ← NatTrans.comp_app _ jR, hH',
      ← NatTrans.comp_app w, hr, NatTrans.comp_app _ r, ← hk₀ d,
      NatTrans.comp_app (Functor.whiskerRight (Functor.whiskerLeft _ ι) _), ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCube k)) _ ≫ Hk).app d) (SSet.ι₀_comp _)
  have hw₁ : ∀ d, SSet.ι₁ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCubeBoundary e)) _ ≫ Hv).app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCubeBoundary e) ≫
        Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) v₁) ≫ φN).app d := fun d ↦ by
    rw [NatTrans.comp_app _ Hv, NatTrans.comp_app (Functor.whiskerLeft _ _), ← hv₁ d,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Hv.app d) (SSet.ι₁_comp _)
  have hr₁ : ∀ d, SSet.ι₁ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCube k)) _ ≫ Hk).app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k) ≫
        Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) c₁) ≫ φT).app d := fun d ↦ by
    rw [NatTrans.comp_app _ Hk, NatTrans.comp_app (Functor.whiskerLeft _ _), ← hk₁ d,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Hk.app d) (SSet.ι₁_comp _)
  -- the pairs one dimension down, read backwards
  have hTr := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  let G := (Functor.whiskeringLeft (Local.Index (j + 2)) (Local.Index (j + 2)) SSet.{0}).obj
    (revIndex (Fin.last (j + 1)))
  have : Mono (G.map (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))) :=
    Canon.mono_whiskerLeft (F := revIndex (Fin.last (j + 1))) _ inferInstance
  have hPR := hPrev.map (Local.isInjectivelyFibrant_model
      (Local.isTarget_of_isSymmetricMonoidalComplete
        (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1)) hTr))) G
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hTr))
    (revReading (Fin.last (j + 1)) _)
    (isWeakEquivalence_revReading (Fin.last (j + 1)) _ hTr)
    (fun f ↦ (precomp_revReading (Fin.last (j + 1)) _ f).symm)
    (by rw [← G.map_comp, hc₁, G.map_comp])
  obtain ⟨hρ, hρw⟩ := exists_isWeakEquivalence_carriedPairs hC
    (isPushout_revCell (Fin.last (j + 1)) sq) _ hPR hφ hφT hφN rfl hw₀ hw₁ hH' hk₀ hr₁ hr
  have eL : mapSpace.precomp iO Z ≫ mapSpace.precomp jS Z ≫
      mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le))) Z =
        mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
          jS ≫ iO) Z := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]
  have eR : mapSpace.precomp iO Z ≫ mapSpace.precomp jS Z ≫
      mapSpace.precomp (cubeEdgeFace (j + 1)) Z =
        mapSpace.precomp (cubeEdgeFace (j + 1) ≫ jS ≫ iO) Z := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]
  have hσ := isWeakEquivalence_precomp_cubeSide_cornerLeft (j := j + 1) hF hZ
  refine isWeakEquivalence_capPairs_of_halves (g := mapSpace.precomp v Z)
    (p := mapSpace.precomp iO Z) (r₀ := mapSpace.precomp jS Z)
    ((isLocal_cubeSides_le (j + 1)).isWeakEquivalence_precomp_of_fibrant hF
      (Local.isTarget_of_isSymmetricMonoidalComplete hZ))
    (a := 𝟙 _) (.of_isIso _) (c := mapSpace.precomp g Z) ?_ (u := mapSpace.precomp jL Z)
    (s := mapSpace.precomp jR Z) hcover
    (Canon.mapSpace.isPullback_precomp isPushout_cubeSides Z) (l := mapSpace.precomp l Z)
    (r := mapSpace.precomp r Z) (w := mapSpace.precomp w Z) ?_ ?_ ?_ ?_
    (presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC (cubeAll pairCorner (j + 1)))
    (A₀ := SSet.mapπ₀ (mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (j + 1)) Z) ⁻¹'
        leftSideClasses hC) ?_ (fun z ↦ π₀_mk_mem_preimage_leftSideClasses hC l z (hidle z))
    (cE := 𝟙 _) (bR := 𝟙 _) (q := 𝟙 _) (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (.of_isIso _) (.of_isIso _) (.of_isIso _) _ ⟨hρ, hρw⟩ ?_ ?_ hevL
    (by rw [Category.id_comp, pullback.lift_fst_assoc]; exact hev)
  · rw [Category.id_comp, ← Canon.mapSpace.precomp_comp]
    exact hhom
  · rw [← Canon.mapSpace.precomp_comp, hl, Canon.mapSpace.precomp_comp]
  · rw [← Canon.mapSpace.precomp_comp, ← hr, Canon.mapSpace.precomp_comp]
  · rw [pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      hgL]
  · rw [pullback.lift_snd_assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      hgR]
  · obtain ⟨h, hUA⟩ := exists_isWeakEquivalence_presentedCaps_of_sides hC hA
      (cubeAll pairCorner (j + 1)) hσ
      (r := mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
        jS ≫ iO) Z) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
          (Eq.trans (congrArg (mapSpace.precomp · Z)
            ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Local.Sub.homOfLE_comp _ _)).trans
              (Local.Sub.homOfLE_comp _ _))).trans (cubeSide_cubeAll _ (j + 1))))
            (Canon.mapSpace.precomp_comp _ _ _)))
    refine ⟨fun z ↦ ?_, CobordismLow.Slices.isWeakEquivalence_componentsLift_of_eq eL hUA _⟩
    rw [eL]
    exact h z
  · refine congrArg (fun f ↦ SSet.π₀.mk (Canon.ihomVertex f)) ?_
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    · exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).symm
  · intro z b y hb hz h₁' h₂'
    refine mk_mem_carriedClasses_of_cap hC hA hP H h₀ h₁ hfirst sq hk hv₀ hv₁ hw₀ htop z b y hb
      ?_ ?_ ?_
    · rwa [eL] at hz
    · rwa [Category.comp_id] at h₁'
    · rwa [Category.comp_id, eR] at h₂'

end CobordismProgram.Walls
