/-
The loop of the marks of a moving vertex, null homotopic through the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.MovingVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelFamilies
import Canon.FusionFieldTheory.Proofs.Powers.CircleHomotopy
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence

/-!
# Loops of marks through the base

At the first constant chain the values are, after a map of diagrams, a reading of the edges of the
base.  So when the line in the base of the moving vertex of a loop of surfaces is freely null
homotopic, so is, that map being an equivalence, the loop of its marks; in a Kan complex it is
then null homotopic relative to its ends, which pins the moving vertex.

## Main results

* `FusionFieldTheory.exists_square_of_mk_eq_const`: null loops bound squares.
* `FusionFieldTheory.CosliceTwo.SquareValues.nonempty_vertexPins_of_base`: **pins through the
  base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory

/-- A map whose composite with a weak equivalence is null homotopic is null homotopic. -/
theorem exists_mk_eq_const_of_comp {A K K' : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex K']
    {e : K ⟶ K'} (he : HigherCat.IsWeakEquivalence e) {f : A ⟶ K} {v : K' _⦋0⦌}
    (h : HomotopyClass.mk (f ≫ e) = HomotopyClass.mk (SSet.const v)) :
    ∃ u, HomotopyClass.mk f = HomotopyClass.mk (SSet.const u) := by
  obtain ⟨g, hg, -⟩ := he.exists_homotopyInverse
  refine ⟨g.app (op ⦋0⦌) v, ?_⟩
  have h' := HomotopyClass.mk_comp_congr_left h g
  rw [Category.assoc, SSet.const_comp] at h'
  exact ((HomotopyClass.mk_comp_congr_right f hg).trans
    (congrArg HomotopyClass.mk (Category.comp_id f))).symm.trans h'

/-- **Null loops bound squares**: a loop which is null homotopic as a map out of the circle starts
a square whose other edges are constant at its point. -/
theorem exists_square_of_mk_eq_const {K : SSet.{0}} [SSet.KanComplex K] (f : circle ⟶ K)
    {u : K _⦋0⦌} (h : HomotopyClass.mk f = HomotopyClass.mk (SSet.const u)) :
    ∃ H : Δ[1] ⊗ Δ[1] ⟶ K, pathSpace.incl Δ[1] 0 ≫ H = circleProj ≫ f ∧
      pathSpace.incl Δ[1] 1 ≫ H = SSet.const (f.app (op ⦋0⦌) circleBase) ∧
      ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ H =
        SSet.const (f.app (op ⦋0⦌) circleBase) := by
  obtain ⟨G⟩ := nonempty_homotopy_of_homotopyClass_mk_eq h
  let S : Δ[1] ⊗ Δ[1] ⟶ K := (β_ _ _).hom ≫ circleProj ▷ (Δ[1] : SSet.{0}) ≫ G.h
  let t : Δ[1] ⟶ K := lift (SSet.const circleBase) (𝟙 _) ≫ G.h
  have hend : ∀ v : Fin 2, pathSpace.incl Δ[1] v ≫ S =
      circleProj ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ G.h := fun v ↦ by
    refine (congrArg (pathSpace.incl Δ[1] v ≫ ·) (Category.assoc _ _ _).symm).trans
      (((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    ext n x <;> rfl
  have h₀ : pathSpace.incl Δ[1] 0 ≫ S = circleProj ≫ f :=
    (hend 0).trans (congrArg (circleProj ≫ ·) G.h₀)
  have h₁ : pathSpace.incl Δ[1] 1 ≫ S = SSet.const u :=
    (hend 1).trans ((congrArg (circleProj ≫ ·) G.h₁).trans (SSet.comp_const _ _))
  have hside : ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ S = fst _ _ ≫ t := fun j ↦ by
    refine (congrArg (Δ[1] ◁ intervalVertex j ≫ ·) (Category.assoc _ _ _).symm).trans
      (((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _))
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [intervalVertex, SSet.comp_const]
      exact congrArg SSet.const (circleProj_app_vertex j)
    · simp
  obtain ⟨T, w, hT₀, hT₁, hT⟩ := exists_square_of_equal_sides S t hside h₁
  have hw : w = f.app (op ⦋0⦌) circleBase := by
    have e : intervalVertex 0 ≫ pathSpace.incl (Δ[1] : SSet.{0}) 0 =
        pathSpace.incl (Δ[0] : SSet.{0}) 0 ≫ Δ[1] ◁ intervalVertex 0 := by
      ext n x <;> rfl
    have h' := congrArg (intervalVertex 0 ≫ ·) (hT₀.trans h₀)
    rw [reassoc_of% e, hT 0, SSet.comp_const, ← Category.assoc, intervalVertex,
      SSet.const_comp, SSet.const_comp, circleProj_app_vertex] at h'
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h'
  subst hw
  exact ⟨T, hT₀.trans h₀, hT₁, hT⟩

/-- Maps in one component of a mapping space are homotopic at each index. -/
theorem mk_app_eq_of_sameClass {J : Type} [SmallCategory J] {A Y : J ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) {f g : A ⟶ Y} (h : SameClass f g) (j : J) :
    HomotopyClass.mk (f.app j) = HomotopyClass.mk (g.app j) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_sameClass hY h
  exact HomotopyClass.mk_eq_of_homotopy
    { h := H.app j, h₀ := h₀ j, h₁ := h₁ j,
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

namespace CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) Y)
  (hK : Canon.IsInjectivelyFibrant K) (ψ : Y ⟶ K)
  {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ K}
  (hg : SameClass ((atChain 0 _ ≫ V.value) ≫ ψ) (endsBase z₀ ≫ g))

include hK hg in
/-- **Pins through the base**: a loop of surfaces whose moving vertex has a null homotopic line in
the base has pins. -/
theorem nonempty_vertexPins_of_base
    [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hψ : HigherCat.IsWeakEquivalence (ψ.app (op (pairIndex ⦋0⦌ ⦋0⦌))))
    {δ : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)) _⦋0⦌}
    {ℓ : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)) _⦋1⦌}
    (l : circle ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
    (hl : circleProj ≫ l = SSet.yonedaEquiv.symm ℓ) (hδ : l.app (op ⦋0⦌) circleBase = δ)
    {u : ((relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hbase : HomotopyClass.mk (((l ≫ (surfaces Z 1 (totalUnitPoint z₀)).map secondVertex.op) ≫
          lineOfSurface z₀ ⦋0⦌) ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋0⦌))) = HomotopyClass.mk (SSet.const u)) :
    Nonempty (V.VertexPins (surfacePath (SSet.yonedaEquiv.symm ℓ)) (surfaceData δ)) := by
  let P := surfacePath (SSet.yonedaEquiv.symm ℓ)
  have : SSet.KanComplex (Y.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) :=
    ‹SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))›
  have : SSet.KanComplex (K.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) := hK.kanComplex_obj _
  let ρ := surfaceRestrict Z 1 (totalUnitPoint z₀) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
  let s := l ≫ (surfaces Z 1 (totalUnitPoint z₀)).map secondVertex.op
  let μ : circle ⟶ Y.obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
    (s ≫ ρ) ≫ V.valueMap (q := op (pairIndex ⦋0⦌ ⦋0⦌)) firstVertex
  have hμ : circleProj ≫ μ = V.valuePath P firstVertex secondVertex secondVertex
      (isBelow_self _) := by
    have e : P.path secondVertex secondVertex (isBelow_self _) = circleProj ≫ s ≫ ρ := by
      refine (P.path_congr (Category.id_comp _).symm (Category.id_comp _).symm _
        ((isBelow_self (𝟙 ⦋0⦌)).postcomp secondVertex)).trans ?_
      refine (congrArg (_ ≫ ·) (map_surfaceRestrict Z 1 (totalUnitPoint z₀) secondVertex
        (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)).symm).trans ?_
      rw [← hl]
      simp only [s, ρ, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.symm)
  have hD : ∀ j, P.at_ j = surfaceData δ := fun j ↦ by
    refine (at_surfacePath _ j).trans (congrArg surfaceData ?_)
    rw [← hl, HigherCat.pathEnd, ← Category.assoc, intervalVertex, SSet.const_comp,
      circleProj_app_vertex, SSet.const_comp, SSet.yonedaEquiv_const, hδ]
  -- the loop of marks, read
  have hread : V.valueMap (q := op (pairIndex ⦋0⦌ ⦋0⦌)) firstVertex ≫ ψ.app _ =
      ((atChain 0 _ ≫ V.value) ≫ ψ).app (op (pairIndex ⦋0⦌ ⦋0⦌)) := by
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    ext l x <;> rfl
  let e := edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (isBelow_self _)
  have hnull : HomotopyClass.mk (μ ≫ ψ.app (op (pairIndex ⦋0⦌ ⦋0⦌))) =
      HomotopyClass.mk (SSet.const ((e ≫ g.app _).app (op ⦋0⦌) u)) := by
    refine (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
      (congrArg ((s ≫ ρ) ≫ ·) hread))).trans ?_
    refine (HomotopyClass.mk_comp_congr_right (s ≫ ρ) (mk_app_eq_of_sameClass hK hg _)).trans ?_
    refine Eq.trans ?_ ((HomotopyClass.mk_comp_congr_left hbase (e ≫ g.app _)).trans
      (congrArg HomotopyClass.mk (SSet.const_comp _ _)))
    refine congrArg HomotopyClass.mk ?_
    change (s ≫ ρ) ≫ (endsBase z₀).app _ ≫ g.app _ = _
    rw [← Category.assoc, Category.assoc s, surfaceRestrict_endsBase z₀ _ _ (isBelow_self _)]
    simp only [e, s, Category.assoc]
  obtain ⟨u', hu'⟩ := exists_mk_eq_const_of_comp hψ hnull
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_square_of_mk_eq_const μ hu'
  refine V.nonempty_vertexPins (P := P) hD H (hH₀.trans hμ) ?_ fun j ↦ ⟨_, hH j⟩
  refine hH₁.trans (congrArg SSet.const (eq_of_const_eq ?_))
  have e₁ : intervalVertex 0 ≫ circleProj ≫ μ = SSet.const (μ.app (op ⦋0⦌) circleBase) := by
    rw [← Category.assoc, intervalVertex, SSet.const_comp, circleProj_app_vertex, SSet.const_comp]
  refine e₁.symm.trans ((congrArg (intervalVertex 0 ≫ ·) hμ).trans
    ((V.intervalVertex_comp_valuePath P 0 _ _ _ _).trans (congrArg SSet.const ?_)))
  rw [hD, degeneratePoint, SimplexCategory.const_eq_id, op_id, ((stepSpace Y) _⦋0⦌).map_id]
  rfl

end CosliceTwo.SquareValues

end FusionFieldTheory
