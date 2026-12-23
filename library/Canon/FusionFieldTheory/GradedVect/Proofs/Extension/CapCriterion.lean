/-
When a theory of sliced bordisms extends over the cap.
-/
import Canon.CobordismGeneral.Assembly.Proofs.Induction
import Canon.CobordismGeneral.Assembly.Proofs.Step
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SlicedAction
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Extending theories of sliced bordisms over a universal cap

Let the target have duals. By the pairs form of the dimension, framed theories are pairs of a
theory on the bordisms without critical points of the last time and a universal cap. So a theory
of sliced bordisms comes from a framed theory as soon as a universal cap has, on the sides of the
sheared cap, the values of the theory; and universal caps have all left sides, so only the right
side has to be compared.

* `FusionFieldTheory.Extension.exists_theory_of_cap`: extension from a cap with the same sides.
* `FusionFieldTheory.Extension.exists_cap_lowerSide`: caps over every lower half.
* `FusionFieldTheory.Extension.exists_theory_of_rightSide`: the criterion on the right side.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism
  HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.Local (part part_mono Sub.homOfLE pairCorner cornerLeft cornerLeft_le cornerSides
  cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord)
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismGeneral.Slices (forgetLast slicedType regularMap)
open CobordismGeneral.Generation (filtration cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeCapBoundary cubeCapBoundary_comp)
open CobordismGeneral.Values

noncomputable section

namespace FusionFieldTheory.Extension

open CobordismGeneral (forgetLabels)
open CobordismGeneral.Assembly (IsCornerPairsForm isCornerPairsForm_zero forgetFirst
  isLocal_forgetFirst frameCapBoundary frameCapBoundary_ι frameCorner frameCap_cubeCap)

/-- A vertex whose image lies in the component of another vertex can be moved in its component
onto that vertex along a Kan fibration. -/
theorem exists_vertex_over_of_π₀ {E B : SSet.{0}} [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
    (x : E _⦋0⦌) (s : B _⦋0⦌) (h : SSet.π₀.mk (p.app (op ⦋0⦌) x) = SSet.π₀.mk s) :
    ∃ x' : E _⦋0⦌, SSet.π₀.mk x' = SSet.π₀.mk x ∧ p.app (op ⦋0⦌) x' = s := by
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (K := B) h
  obtain ⟨W, hW₁, hW⟩ := InfinityCat.exists_edge_of_fibration p x e.edge e.src_eq
  refine ⟨E.δ 0 W, ?_, ?_⟩
  · exact (SSet.π₀.sound (SSet.Edge.mk W hW₁ rfl)).symm
  · exact (NatTrans.naturality_apply p (SimplexCategory.δ 0).op W).trans
      ((congrArg (B.δ 0) hW).trans e.tgt_eq)

/-- In a fibre product, two vertices with the same first projection whose second projections are
joined by an edge constant on the base lie in one component. -/
theorem π₀_mk_eq_of_isPullback {P L R E : SSet.{0}} {f : P ⟶ L} {g : P ⟶ R} {u : L ⟶ E}
    {v : R ⟶ E} (sq : IsPullback f g u v) (x y : P _⦋0⦌)
    (hf : f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) y) (w : R _⦋1⦌)
    (h₁ : R.δ 1 w = g.app (op ⦋0⦌) x) (h₀ : R.δ 0 w = g.app (op ⦋0⦌) y)
    (hw : v.app (op ⦋1⦌) w = E.σ 0 (v.app (op ⦋0⦌) (g.app (op ⦋0⦌) x))) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  have hP : IsPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)) (u.app (op ⦋1⦌)) (v.app (op ⦋1⦌)) :=
    sq.map ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌))
  have hu : u.app (op ⦋1⦌) (L.σ 0 (f.app (op ⦋0⦌) x)) = v.app (op ⦋1⦌) w := by
    rw [hw]
    refine (NatTrans.naturality_apply u (SimplexCategory.σ 0).op _).trans (congrArg (E.σ 0) ?_)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) x) sq.w
  obtain ⟨W, hW₁, hW₂⟩ := Types.exists_of_isPullback hP _ _ hu
  have hinj : ∀ a b : P _⦋0⦌, f.app (op ⦋0⦌) a = f.app (op ⦋0⦌) b →
      g.app (op ⦋0⦌) a = g.app (op ⦋0⦌) b → a = b := fun a b ha hb ↦
    Types.ext_of_isPullback (sq.map ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌))) ha hb
  refine SSet.π₀.sound (SSet.Edge.mk W (hinj _ _ ?_ ?_) (hinj _ _ ?_ ?_))
  · refine (NatTrans.naturality_apply f (SimplexCategory.δ 1).op W).trans
      ((congrArg (L.δ 1) hW₁).trans ?_)
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := L) (i := 0)) _
  · exact (NatTrans.naturality_apply g (SimplexCategory.δ 1).op W).trans
      ((congrArg (R.δ 1) hW₂).trans h₁)
  · refine (NatTrans.naturality_apply f (SimplexCategory.δ 0).op W).trans
      ((congrArg (L.δ 0) hW₁).trans (Eq.trans ?_ hf))
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := L) (i := 0)) _
  · exact (NatTrans.naturality_apply g (SimplexCategory.δ 0).op W).trans
      ((congrArg (R.δ 0) hW₂).trans h₀)

/-- Restricting twice is restricting along the composite. -/
theorem precomp_app_precomp_app {n : ℕ} {X Y W : Local.Diagram n} (g : X ⟶ Y) (f : Y ⟶ W)
    (Z : Local.Diagram n) (x : (mapSpace W Z) _⦋0⦌) :
    (mapSpace.precomp g Z).app (op ⦋0⦌) ((mapSpace.precomp f Z).app (op ⦋0⦌) x) =
      (mapSpace.precomp (g ≫ f) Z).app (op ⦋0⦌) x := by
  rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]

/-- Forgetting the labels of the products without critical points gives the products. -/
theorem regularMap_forgetFirst_ι (j : ℕ) :
    regularMap (j + 2) ≫ forgetFirst (j + 2) ≫
        (CobordismLow.Slices.regularSub (fieldStructure (frameType (j + 3) (j + 3)))).ι =
      slicedProduct (j + 2) := by
  change CobordismGeneral.Slices.toRegular ≫
      (CobordismLow.Slices.regularSub (framingStructure (j + 3))).ι ≫
        (CobordismGeneral.Assembly.framesIso (j + 3)).hom ≫
          CobordismGeneral.Slices.zeroLabels (j + 3) ≫ forgetLabels (j + 3) = _
  rw [CobordismGeneral.Slices.zeroLabels_forgetLabels, Category.comp_id]
  rfl

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **A theory of sliced bordisms with a cap on its sides extends.** If a universal cap restricts
to the sides as the theory `r` does along the sheared sides, then `r` is, up to a path, the
restriction of a framed theory. -/
theorem exists_theory_of_cap (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (r : (mapSpace (forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)))
      (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
      (cubeAll pairCorner (j + 1)))
    (hsides : SSet.π₀.mk ((mapSpace.precomp
        (Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
        (Local.model C)).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((mapSpace.precomp (shearedSides j) (Local.model C)).app (op ⦋0⦌) r)) :
    ∃ y : (mapSpace (fieldBord (frameType (j + 3) (j + 3))) (Local.model C)) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp (slicedProduct (j + 2)) (Local.model C)).app (op ⦋0⦌) y) =
        SSet.π₀.mk r := by
  let Z := Local.model C
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hK : ∀ W : Local.Diagram (j + 3), SSet.KanComplex (mapSpace W Z) := fun W ↦
    Canon.mapSpace.kanComplex hF (X := W)
  let i := Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1)))
  let jS : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
      (part (cubeCornerBoundary (j + 1))).toDiagram :=
    Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary)
  let v := frameCapBoundary (cubeCapBoundary (j + 1))
  -- the theory without critical points
  obtain ⟨z₀', hz₀⟩ := ((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_precomp_regularMap hC)).bijective_mapπ₀.2 (SSet.π₀.mk r)
  obtain ⟨z', hz⟩ := ((Bridge.isWeakEquivalence_iff _).1
    ((isLocal_forgetFirst (n := j + 2)).isWeakEquivalence hT)).bijective_mapπ₀.2 z₀'
  subst hz
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hz₀
  -- its values on the boundary of the cap
  have hbd : SSet.π₀.mk ((mapSpace.precomp i Z).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((mapSpace.precomp v Z).app (op ⦋0⦌) z) := by
    refine ((Bridge.isWeakEquivalence_iff _).1
      ((isLocal_cubeSides_le (j + 1)).isWeakEquivalence_precomp_of_fibrant hF
        (Local.isTarget_of_isSymmetricMonoidalComplete
          (Local.isSymmetricMonoidalComplete_curry_model hC)))).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    have hr : SSet.π₀.mk ((mapSpace.precomp (shearedSides j) Z).app (op ⦋0⦌) r) =
        SSet.π₀.mk ((mapSpace.precomp (shearedSides j ≫ regularMap (j + 2)) Z).app (op ⦋0⦌)
          ((mapSpace.precomp (forgetFirst (j + 2)) Z).app (op ⦋0⦌) z)) := by
      refine Eq.trans ?_ (congrArg SSet.π₀.mk (precomp_app_precomp_app _ _ _ _))
      exact (SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ (mapSpace.precomp (shearedSides j) Z)) hz₀.symm).trans
          (SSet.mapπ₀_mk _ _))
    refine (congrArg SSet.π₀.mk (precomp_app_precomp_app _ i Z b)).trans
      (hsides.trans (hr.trans ?_))
    refine ((isHomotopic_precomp_shearedSides (j := j) Z).π₀_mk_eq _).symm.trans ?_
    refine congrArg SSet.π₀.mk ?_
    refine Eq.trans ?_ (precomp_app_precomp_app _ v Z z).symm
    refine (precomp_app_precomp_app _ _ Z z).trans ?_
    rw [Category.assoc]
    rfl
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hF
  obtain ⟨b', hb', hbv⟩ := exists_vertex_over_of_π₀ _ b _ hbd
  -- the pairs form
  have hP := (CobordismGeneral.Assembly.evalPoint_and_property_of_step IsCornerPairsForm
    isCornerPairsForm_zero (fun _ h₁ h₂ _ hC' hd' ↦
      CobordismGeneral.Assembly.evalPoint_and_isCornerPairsForm hC' hd' h₁ h₂) (j + 1) C hC hd).2
    v (by rw [← frameCap_cubeCap]; exact frameCapBoundary_ι (cubeCapBoundary_comp (j + 1)))
  let g := mapSpace.precomp v Z
  let p : Δ[0] ⟶ pullback g (mapSpace.precomp i Z) :=
    pullback.lift (SSet.const z) (SSet.const b') (by
      rw [SSet.const_comp, SSet.const_comp, hbv])
  let P := SSet.yonedaEquiv p
  have hP₁ : (pullback.fst g (mapSpace.precomp i Z)).app (op ⦋0⦌) P = z := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hP₂ : (pullback.snd g (mapSpace.precomp i Z)).app (op ⦋0⦌) P = b' := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  obtain ⟨h, hwe⟩ := hP
  obtain ⟨Y, hY⟩ := ((Bridge.isWeakEquivalence_iff _).1 hwe).bijective_mapπ₀.2
    (SSet.π₀.mk ⟨P, fun k ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ k) (𝟙 _), op_id,
        Functor.map_id_apply]
      change SSet.π₀.mk P ∈ _
      rw [Set.mem_preimage, SSet.mapπ₀_mk, hP₂, hb']
      exact hb⟩)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective Y
  refine ⟨y, ?_⟩
  have hYz : SSet.π₀.mk ((mapSpace.precomp
      (CobordismLow.Slices.regularSub (fieldStructure (frameType (j + 3) (j + 3)))).ι Z).app
        (op ⦋0⦌) y) = SSet.π₀.mk z := by
    refine Eq.trans ?_ ((congrArg
      (SSet.mapπ₀ ((componentsSubcomplex _ _).ι ≫ pullback.fst g (mapSpace.precomp i Z))) hY).trans
        ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hP₁)))
    rw [← SSet.mapπ₀_comp_apply, ← Category.assoc, Canon.componentsLift_ι, pairsMap,
      pullback.lift_fst]
    exact (SSet.mapπ₀_mk _ _).symm
  refine Eq.trans ?_ hz₀
  rw [← regularMap_forgetFirst_ι, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hYz,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk]

/-- The inclusion of the left side in the sides of the cap. -/
abbrev sidesLeft (j : ℕ) :
    (part (cubeWith (j + 1) pairCorner cornerLeft)).toDiagram ⟶
      (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram :=
  Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le))

/-- The inclusion of the sides in the cap. -/
abbrev sidesCap (j : ℕ) :
    (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
      (part (cubeCorner (j + 1))).toDiagram :=
  Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
    Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1)))

/-- **Caps over every theory of sliced bordisms.** Some universal cap has exactly the values of
the theory on the left part of the sheared sides. -/
theorem exists_cap_lowerSide (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (r : (mapSpace (forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)))
      (Local.model C)) _⦋0⦌) :
    ∃ b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌,
      SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
        (cubeAll pairCorner (j + 1)) ∧
      (mapSpace.precomp (sidesLeft j ≫ sidesCap j) (Local.model C)).app (op ⦋0⦌) b =
        (mapSpace.precomp (sidesLeft j ≫ shearedSides j) (Local.model C)).app (op ⦋0⦌) r := by
  let Z := Local.model C
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hK : ∀ W : Local.Diagram (j + 3), SSet.KanComplex (mapSpace W Z) := fun W ↦
    Canon.mapSpace.kanComplex hF (X := W)
  let zL := (mapSpace.precomp (Functor.whiskerLeft (forgetLast (j + 2))
    (halfSub (j + 1) (-1)).ι) Z).app (op ⦋0⦌) r
  have hl : (mapSpace.precomp (lowerSide (isLowerLeft_shearedSides (j := j))) Z).app (op ⦋0⦌) zL =
      (mapSpace.precomp (sidesLeft j ≫ shearedSides j) Z).app (op ⦋0⦌) r :=
    (precomp_app_precomp_app _ _ Z r).trans
      (congrArg (fun φ ↦ (mapSpace.precomp φ Z).app (op ⦋0⦌) r) (liftForget_ι _ _ _))
  have hmem := π₀_mk_mem_preimage_leftSideClasses hC
    (lowerSide (isLowerLeft_shearedSides (j := j))) zL
      (π₀_mk_cubeSide_lowerSide_shearedSides_mem hC hd.2 zL)
  rw [hl] at hmem
  obtain ⟨h, hwe⟩ := exists_isWeakEquivalence_presentedCaps_of_sides hC hd.2
    (cubeAll pairCorner (j + 1))
    (isWeakEquivalence_precomp_cubeSide_cornerLeft hF hZ)
    (r := mapSpace.precomp (sidesLeft j ≫ sidesCap j) Z) (by
      refine (Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (Eq.trans (congrArg (mapSpace.precomp · Z) ?_) (Canon.mapSpace.precomp_comp _ _ _))
      exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Local.Sub.homOfLE_comp _ _)).trans
        (Local.Sub.homOfLE_comp _ _))).trans (cubeSide_cubeAll _ (j + 1)))
  obtain ⟨Y, hY⟩ := ((Bridge.isWeakEquivalence_iff _).1 hwe).bijective_mapπ₀.2
    (SSet.π₀.mk ⟨(mapSpace.precomp (sidesLeft j ≫ shearedSides j) Z).app (op ⦋0⦌) r, fun k ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ k) (𝟙 _), op_id,
        Functor.map_id_apply]
      exact hmem⟩)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective Y
  let b := (componentsSubcomplex _ (presentedCaps hC (cubeAll pairCorner (j + 1)))).ι.app
    (op ⦋0⦌) y
  have hb := Canon.π₀_mk_mem_of_componentsSubcomplex _ y
  replace hY := congrArg (SSet.mapπ₀ (componentsSubcomplex _ _).ι) hY
  rw [← SSet.mapπ₀_comp_apply, Canon.componentsLift_ι] at hY
  have hbr : SSet.π₀.mk ((mapSpace.precomp (sidesLeft j ≫ sidesCap j) Z).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((mapSpace.precomp (sidesLeft j ≫ shearedSides j) Z).app (op ⦋0⦌) r) := by
    refine Eq.trans ?_ (hY.trans (SSet.mapπ₀_mk _ _))
    erw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk]
    rfl
  obtain ⟨b', hb', hbr'⟩ := @exists_vertex_over_of_π₀ _ _ (hK _)
    (mapSpace.precomp (sidesLeft j ≫ sidesCap j) Z)
    (Canon.mapSpace.fibration_precomp _ hF) b _ hbr
  refine ⟨b', ?_, hbr'⟩
  rw [hb']
  exact hb

/-- The right short edge times the cube, in the cap. -/
abbrev rightCap (j : ℕ) :
    forgetLast (j + 2) ⋙ Local.corep (Local.Index.mk 1
        (CobordismGeneral.Generation.cubeIndex (j + 2))) ⟶
      (part (cubeCorner (j + 1))).toDiagram :=
  cubeEdgeFace (j + 1) ≫ sidesCap j

/-- The right short edge times the cube, among the sliced bordisms. -/
abbrev rightSliced (j : ℕ) :
    forgetLast (j + 2) ⋙ Local.corep (Local.Index.mk 1
        (CobordismGeneral.Generation.cubeIndex (j + 2))) ⟶
      forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)) :=
  cubeEdgeFace (j + 1) ≫ shearedSides j

/-- **The criterion on the right side.** A theory of sliced bordisms comes from a framed theory
as soon as, for every universal cap with its values on the left part of the sheared sides, the
right side of the cap is joined to the value of the theory on the right side by an edge which is
constant on the ends. -/
theorem exists_theory_of_rightSide (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (r : (mapSpace (forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)))
      (Local.model C)) _⦋0⦌)
    (hright : ∀ b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌,
      SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
        (cubeAll pairCorner (j + 1)) →
      (mapSpace.precomp (sidesLeft j ≫ sidesCap j) (Local.model C)).app (op ⦋0⦌) b =
        (mapSpace.precomp (sidesLeft j ≫ shearedSides j) (Local.model C)).app (op ⦋0⦌) r →
      ∃ e : SSet.Edge ((mapSpace.precomp (rightCap j) (Local.model C)).app (op ⦋0⦌) b)
          ((mapSpace.precomp (rightSliced j) (Local.model C)).app (op ⦋0⦌) r),
        (sideRestriction C (part (Local.boundary 1
            (CobordismGeneral.Generation.cubeIndex (j + 2)))).ι).app (op ⦋1⦌) e.edge =
          (mapSpace (forgetLast (j + 2) ⋙ (part (Local.boundary 1
            (CobordismGeneral.Generation.cubeIndex (j + 2)))).toDiagram) (Local.model C)).σ 0
              ((sideRestriction C (part (Local.boundary 1
                (CobordismGeneral.Generation.cubeIndex (j + 2)))).ι).app (op ⦋0⦌)
                  ((mapSpace.precomp (rightCap j) (Local.model C)).app (op ⦋0⦌) b))) :
    ∃ y : (mapSpace (fieldBord (frameType (j + 3) (j + 3))) (Local.model C)) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp (slicedProduct (j + 2)) (Local.model C)).app (op ⦋0⦌) y) =
        SSet.π₀.mk r := by
  obtain ⟨b, hb, hl⟩ := exists_cap_lowerSide hC hd r
  obtain ⟨e, he⟩ := hright b hb hl
  refine exists_theory_of_cap hC hd r b hb ?_
  let Z := Local.model C
  refine π₀_mk_eq_of_isPullback (Canon.mapSpace.isPullback_precomp isPushout_cubeSides Z) _ _
    ?_ e.edge ?_ ?_ ?_
  · exact (precomp_app_precomp_app _ _ Z b).trans
      (hl.trans (precomp_app_precomp_app _ _ Z r).symm)
  · exact e.src_eq.trans (precomp_app_precomp_app _ _ Z b).symm
  · exact e.tgt_eq.trans (precomp_app_precomp_app _ _ Z r).symm
  · exact he.trans (congrArg (fun x ↦ (mapSpace _ Z).σ 0 ((sideRestriction C _).app (op ⦋0⦌) x))
      (precomp_app_precomp_app _ _ Z b).symm)

end FusionFieldTheory.Extension
