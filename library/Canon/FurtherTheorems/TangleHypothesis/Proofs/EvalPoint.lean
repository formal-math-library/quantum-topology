import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction
import Canon.Lemmas.FurtherTheory.HigherFusion.IntervalValues
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.FunctorsToGroupoid
import Canon.FurtherTheorems.TangleHypothesis.Proofs.PositiveCodimension
import Canon.TangleGeneral.Free.Proofs.Freeness.SameUniverse

/-!
# Evaluation of functors out of the tangles at the point

For a `k`-fold category with `m` monoidal directions in which all cells have adjoints, the space of
monoidal functors out of the framed tangles is equivalent to its space of objects.  The functors
preserve the unit, so they are maps of diagrams on the product with an arrow.  Those are compared
with the pointed maps out of the tangles, for which the statement is the freeness of the tangles.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open Canon (IsInjectivelyFibrant mapSpace)
open CobordismLow.Powers (reindexMap)
open CobordismLurie.FunctorCategory (mapsToCoherent isWeakEquivalence_mapsToCoherent)

namespace FurtherTheorems.TangleHypothesis

variable {D : Type} [SmallCategory D]

/-- Maps into an injectively fibrant diagram with contractible levels form a contractible space. -/
theorem isWeakEquivalence_toUnit_mapSpace (A : D ⥤ SSet.{0}) {Y : D ⥤ SSet.{0}}
    (hY : IsInjectivelyFibrant Y) (h : ∀ d, IsWeakEquivalence (toUnit (Y.obj d))) :
    IsWeakEquivalence (toUnit (mapSpace A Y)) := by
  let β : Y ⟶ (Functor.const D).obj (𝟙_ SSet.{0}) :=
    { app := fun _ => toUnit _
      naturality := fun _ _ _ => toUnit_unique _ _ }
  refine (isWeakEquivalence_toUnit_iff
    ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent A hY))).2 ?_
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_postcomp A (β := β) h (kanComplex_obj hY)
    fun _ => kanComplex_tensorUnit)).2 (FurtherTheory.isWeakEquivalence_toUnit_coherentNat_unit A)

variable {F Y : Fin 2 × D ⥤ SSet.{0}}

/-- Let the first end of an injectively fibrant diagram `Y` on the product with the arrow have
contractible levels.  Then a map out of the maps at the second end is a weak equivalence on all
maps when it is one on the pointed maps, those given by one map `p` to the first end. -/
theorem isWeakEquivalence_reindexMap_comp (hY : IsInjectivelyFibrant Y)
    (h : ∀ d, IsWeakEquivalence (toUnit (Y.obj ((0 : Fin 2), d))))
    (p : Prod.sectR (0 : Fin 2) D ⋙ F ⟶ Prod.sectR (0 : Fin 2) D ⋙ Y) {K : SSet.{0}}
    (e : mapSpace (Prod.sectR (1 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ Y) ⟶ K)
    (he : IsWeakEquivalence (hoPullback.fst
      (mapSpace.precomp (transition F) (Prod.sectR (1 : Fin 2) D ⋙ Y))
      (SSet.const (mapSpace.ofHom (p ≫ transition Y)) : Δ[0] ⟶ _) ≫ e)) :
    IsWeakEquivalence (reindexMap (Prod.sectR (1 : Fin 2) D) F Y ≫ e) := by
  have := fibration_postcomp (isInjectiveFibration_transition hY) (Prod.sectR (0 : Fin 2) D ⋙ F)
  have : SSet.KanComplex (mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (0 : Fin 2) D ⋙ Y)) :=
    kanComplex_mapSpace _ (isInjectivelyFibrant_sectR hY 0)
  have : SSet.KanComplex (mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ Y)) :=
    kanComplex_mapSpace _ (isInjectivelyFibrant_sectR hY 1)
  have : SSet.KanComplex (mapSpace (Prod.sectR (1 : Fin 2) D ⋙ F) (Prod.sectR (1 : Fin 2) D ⋙ Y)) :=
    kanComplex_mapSpace _ (isInjectivelyFibrant_sectR hY 1)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hp := (isPullback_reindexMap_ends F Y).flip
  have h₁ := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration hp
  let y : (Δ[0] : SSet.{0}) ⟶
      mapSpace (Prod.sectR (0 : Fin 2) D ⋙ F) (Prod.sectR (0 : Fin 2) D ⋙ Y) :=
    SSet.const (mapSpace.ofHom p)
  have hy : IsWeakEquivalence y := isWeakEquivalence_of_isWeakEquivalence_toUnit y
    (isWeakEquivalence_toUnit_mapSpace _ (isInjectivelyFibrant_sectR hY 0) h)
  have hg : SSet.const (mapSpace.ofHom (p ≫ transition Y)) ≫ 𝟙 _ =
      y ≫ mapSpace.postcomp (Prod.sectR (0 : Fin 2) D ⋙ F) (transition Y) := by
    rw [Category.comp_id, SSet.const_comp]
    rfl
  have h₂ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hy
    (isWeakEquivalence_id _)
    (f := mapSpace.precomp (transition F) (Prod.sectR (1 : Fin 2) D ⋙ Y))
    (f' := mapSpace.precomp (transition F) (Prod.sectR (1 : Fin 2) D ⋙ Y))
    ((Category.comp_id _).trans (Category.id_comp _).symm) hg
  rw [← hoPullback.lift_fst hp.w, Category.assoc]
  refine h₁.comp (h₂.of_comp_left ?_)
  rw [← Category.assoc, hoPullback.map_fst, Category.comp_id]
  exact he

/-- A map of diagrams as a coherent transformation. -/
theorem mapsToCoherent_ofHom {A Y : D ⥤ SSet.{0}} (f : A ⟶ Y) :
    (mapsToCoherent A Y).app (op ⦋0⦌) (mapSpace.ofHom f) = coherentNat.ofNatTrans f := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  refine (CobordismLurie.FunctorCategory.mapsToCoherent_app_apply A Y (mapSpace.ofHom f) σ y t
    s).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality σ.hom) r) y).symm

/-- The evaluation of a simplex of maps. -/
theorem mapsToCoherent_evalAt_apply {A Y : D ⥤ SSet.{0}} {l : SimplexCategoryᵒᵖ}
    (ψ : (mapSpace A Y).obj l) (d : D) (x : (A.obj d) _⦋0⦌) :
    (coherentNat.evalAt d x).app l ((mapsToCoherent A Y).app l ψ) =
      (NatTrans.app (F := A ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) (G := Y) ψ d).app l
        (((SSet.const x : SSet.stdSimplex.obj l.unop ⟶ A.obj d).app l
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)), SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
          (A.obj d).obj l × (SSet.stdSimplex.obj l.unop).obj l) := by
  refine (CobordismLurie.FunctorCategory.mapsToCoherent_app_apply A Y ψ (ComposableArrows.mk₀ d)
    _ _ _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id d) l) _

/-- The evaluation of maps at the second end. -/
theorem mapsToCoherent_comp_evalAt (d : D) (x : (F.obj ((1 : Fin 2), d)) _⦋0⦌) :
    mapsToCoherent F Y ≫ coherentNat.evalAt ((1 : Fin 2), d) x =
      reindexMap (Prod.sectR (1 : Fin 2) D) F Y ≫ mapsToCoherent _ _ ≫
        coherentNat.evalAt (F := Prod.sectR (1 : Fin 2) D ⋙ F) d x := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ψ => ?_
  exact (mapsToCoherent_evalAt_apply ψ ((1 : Fin 2), d) x).trans
    (mapsToCoherent_evalAt_apply ((reindexMap (Prod.sectR (1 : Fin 2) D) F Y).app l ψ) d x).symm

/-- The transition of the diagram of a map is the map. -/
theorem transition_arrowFunctor {A₀ A : D ⥤ SSet.{0}} (j : A₀ ⟶ A) :
    transition (arrowFunctor j) = j :=
  NatTrans.ext (funext fun d => (congrArg (j.app d ≫ ·) (A.map_id d)).trans (Category.comp_id _))

section Pointed

variable {N : ℕ} {A₀ A : NUpleSimplicialSpace.{0} N} (j : A₀ ⟶ A)
  {Y : Fin 2 × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- Evaluation of the maps between diagrams on the product with the arrow is a weak equivalence
when that of pointed maps is. -/
theorem isWeakEquivalence_evalAt_one (hY : IsInjectivelyFibrant Y)
    (h : ∀ d, IsWeakEquivalence (toUnit (Y.obj ((0 : Fin 2), d))))
    (y : NUpleSimplicialSpace.Obj (Prod.sectR (0 : Fin 2) _ ⋙ Y))
    (K : (Fin N → SimplexCategory)ᵒᵖ) (a : (A.obj K) _⦋0⦌)
    (ha : IsWeakEquivalence (pointedMapSpace.evalAt j (Prod.sectR (1 : Fin 2) _ ⋙ Y)
      (((transition Y).app (op (zeroIndex N))).app (op ⦋0⦌) y) K a)) :
    IsWeakEquivalence (coherentNat.evalAt (F := arrowFunctor j) (G := Y) ((1 : Fin 2), K) a) := by
  refine IsWeakEquivalence.of_comp_left ((isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent (arrowFunctor j) hY)) ?_
  refine (congrArg IsWeakEquivalence (mapsToCoherent_comp_evalAt (F := arrowFunctor j) K a)).mpr ?_
  refine isWeakEquivalence_reindexMap_comp (F := arrowFunctor j) hY h (A₀.constAt y) _ ?_
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hY₁ := isInjectivelyFibrant_sectR hY 1
  have := kanComplex_mapSpace A hY₁
  have := kanComplex_mapSpace A₀ hY₁
  have := kanComplex_coherentNat A (kanComplex_obj hY₁)
  have := kanComplex_coherentNat A₀ (kanComplex_obj hY₁)
  have e : (SSet.const (mapSpace.ofHom (A₀.constAt y ≫ transition Y)) : Δ[0] ⟶ _) ≫
      mapsToCoherent A₀ (Prod.sectR (1 : Fin 2) _ ⋙ Y) =
        𝟙 Δ[0] ≫ SSet.const (coherentNat.ofNatTrans (A₀.constAt
          (((transition Y).app (op (zeroIndex N))).app (op ⦋0⦌) y))) := by
    rw [SSet.const_comp, mapsToCoherent_ofHom, TangleGeneral.constAt_comp, Category.id_comp]
  have h₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent A hY₁)) (isWeakEquivalence_id _)
    ((isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent A₀ hY₁))
    (mapsToCoherent_comp_precomp j _).symm e
  have h₂ := h₁.comp ha
  rw [pointedMapSpace.evalAt, pointedMapSpace.forget, ← Category.assoc, hoPullback.map_fst,
    Category.assoc] at h₂
  exact (congrArg (fun t : A₀ ⟶ A => IsWeakEquivalence (hoPullback.fst (mapSpace.precomp t
    (Prod.sectR (1 : Fin 2) _ ⋙ Y)) (SSet.const (mapSpace.ofHom (A₀.constAt y ≫ transition Y)) :
      Δ[0] ⟶ _) ≫ mapsToCoherent A _ ≫ coherentNat.evalAt K a)) (transition_arrowFunctor j)).mpr h₂

end Pointed

section Cells

variable {F G : D ⥤ SSet.{0}} {n : ℕ}

/-- The objects of coherent transformations with cells evaluate as the transformations. -/
theorem isWeakEquivalence_coherentHom_evalAt (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ)
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (d : D) (x : (F.obj d) _⦋0⦌)
    (h : IsWeakEquivalence (coherentNat.evalAt (G := G) d x)) :
    IsWeakEquivalence (coherentHom.evalAt P (G := G) d x) := by
  let T := P ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)
  have hT (d : D) : IsWeakEquivalence ((fst F T).app d) := by
    have : IsIso ((fst F T).app d) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun l => (isIso_iff_bijective _).2
        ⟨fun a b hab => Prod.ext hab (ULift.ext _ _
          ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n _).elim _ _)),
        fun a => ⟨(a, ULift.up (Quot.mk _ (toZero _))), rfl⟩⟩
    exact isWeakEquivalence_of_isIso _
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_precomp hT hG) ?_
  exact (congrArg IsWeakEquivalence (coherentNat.precomp_evalAt (G := G) (fst F T) d _)).mpr h

end Cells

section Tangles

open HigherTangle TangleGeneral

/-- **Evaluation at the point is an equivalence on the space of monoidal functors.** -/
theorem isWeakEquivalence_evalPoint (m k : ℕ) (C : NUpleSimplicialSpace.{0} (m + k))
    (hC : IsKMonoidal m 0 C) (hA : HasAdjoints C) (x : C.Obj) :
    IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram C x)) := by
  let G := pointedDiagram C x
  have hT := isTangleTarget_of_hasAdjoints hC hA
  have hG : ∀ d, SSet.KanComplex (G.obj d) := by
    rintro ⟨i, K⟩
    fin_cases i
    · exact kanComplex_tensorUnit
    · exact hC.1.2.1 _
  have hY := isInjectivelyFibrant_replacement x fun _ => hC.1.2.1 _
  let u : G ⟶ replacement C x := Canon.InjectiveReplacement.unit G
  have hu (d) : IsWeakEquivalence (u.app d) := (isWeakEquivalence_iff _).1
    (isLevelwiseWeakEquivalence_unit G d)
  have key := isWeakEquivalence_evalAt_point_of_isTangleTarget
    (hT.of_isWeakEquivalence (toReplacement C x) (fun K => (isWeakEquivalence_iff _).1
      (isLevelwiseWeakEquivalence_toReplacement C x K)) fun K => kanComplex_obj hY _)
    fun S ⟨_, _, hi, hS⟩ => (isWeakEquivalence_iff _).1
      (isWeakEquivalence_toUnit_replacementEnd x hC S hi hS)
  have h := isWeakEquivalence_evalAt_one (Tang.empty 0 m k) hY
    (fun d => (isWeakEquivalence_iff _).1 (isWeakEquivalence_toUnit_replacement_zero x d))
    ((u.app ((0 : Fin 2), op (zeroIndex (m + k)))).app (op ⦋0⦌) PUnit.unit) _ _ (key _)
  let F := arrowFunctor (Tang.empty 0 m k)
  refine isWeakEquivalence_coherentHom_evalAt (F := F) _ hG _ _ ?_
  refine IsWeakEquivalence.of_comp_right (hu _) ?_
  refine (congrArg IsWeakEquivalence (coherentNat.postcomp_evalAt (F := F) u
    ((1 : Fin 2), op (cellIndex (m + k) m)) (Tang.point 0 m k))).mp ?_
  exact (isWeakEquivalence_postcomp F hu hG (kanComplex_obj hY)).comp h

end Tangles

end FurtherTheorems.TangleHypothesis
