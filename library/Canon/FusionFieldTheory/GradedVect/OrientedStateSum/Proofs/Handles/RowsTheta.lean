/-
Pinned families read as their images in the loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedReading
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence

/-!
# Pinned families in the target of the loops

A family of pinned edges of a marked space goes in a hub, up to homotopy, to the edges of a family
of arrows.  When those arrows are, up to homotopy, the images of arrows of a second hub whose map
to the first is full and faithful at the object, and these go to given objects of the target of
the loops, the loops of the family are read as these objects, naturally in the paths of the
parameters.

## Main results

* `FusionFieldTheory.Handles.exists_homotopy_pairPins`: homotopies of pinned families lift.
* `FusionFieldTheory.Handles.exists_rowsTheta`: **families are read as their objects in the
  loops.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins objMark)

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ}

/-- **A family of pinned edges homotopic to that of a family of arrows is the family of arrows
homotopic to it.** -/
theorem exists_homotopy_pairPins {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {K : SSet.{0}}
    {Q : K ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    {σ : K ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1)))}
    (h : HomotopyClass.mk Q =
      HomotopyClass.mk (σ ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌))) :
    ∃ (σ' : K ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1))))
      (H : K ⊗ Δ[1] ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1)))),
      SSet.ι₀ ≫ H = σ' ∧ SSet.ι₁ ≫ H = σ ∧
        σ' ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌) = Q := by
  let i := objLevel (X.homSpace x y) ≫ (pairPins X x y).app (op ⦋0⦌)
  have hp := Dualizable.isComponentInclusion_pairPins X x y (op ⦋0⦌)
  have : SSet.KanComplex (((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    ((isMarked_cells hX).isPinned.segal 1).kanComplex_obj _
  obtain ⟨M⟩ := nonempty_homotopy_of_homotopyClass_mk_eq h
  have e₀ : ∀ c, M.h.app (op ⦋0⦌) ((SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) c) =
      Q.app (op ⦋0⦌) c := fun c ↦ ConcreteCategory.congr_hom (NatTrans.congr_app M.h₀ _) c
  have e₁ : ∀ c, M.h.app (op ⦋0⦌) ((SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) c) =
      ((pairPins X x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((σ ≫ objLevel _).app (op ⦋0⦌) c) := fun c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app M.h₁ _) c
  have hmem : ∀ t, M.h.app (op ⦋0⦌) t ∈ Set.range (((pairPins X x y).app (op ⦋0⦌)).app
      (op ⦋0⦌)) := fun t ↦ by
    obtain ⟨v, hv⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t.2
    fin_cases v
    · have e : t = (SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) t.1 := Prod.ext rfl (hv.symm.trans
        (const_app_vertex (K := K) (SSet.stdSimplex.obj₀Equiv.symm 0) t.1).symm)
      rw [e, e₀]
      exact (hp.mem_range_of_π₀_eq
        (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq h) (SSet.π₀.mk t.1))).2 ⟨_, rfl⟩
    · have e : t = (SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) t.1 := Prod.ext rfl (hv.symm.trans
        (const_app_vertex (K := K) (SSet.stdSimplex.obj₀Equiv.symm 1) t.1).symm)
      rw [e, e₁]
      exact ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hp.exists_lift M.h hmem
  have := hp.mono
  refine ⟨SSet.ι₀ ≫ L ≫ inv (objLevel (X.homSpace x y)), L ≫ inv (objLevel (X.homSpace x y)),
    rfl, ?_, ?_⟩
  · rw [← cancel_mono i]
    simp only [i, Category.assoc, IsIso.inv_hom_id_assoc, hL, M.h₁]
  · simp only [Category.assoc, IsIso.inv_hom_id_assoc, hL, M.h₀]

variable {X X' : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') {x : X.Obj} {x' : X'.Obj}
  (G : MarkMap (isMarked_cells hX) (isMarked_cells hX'))
  [(G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x)).Full]
  [(G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x)).Faithful]
  {T₁ : X.homSpace x x ⟶ X'.homSpace x' x'}
  (hG : edgeFunctor hX x x ⋙ HoPoint.map (hZ' := (isMarked_cells hX').isPinned.segal 1)
      (G.space.app (op ⦋1⦌)) ≅ hoCat.map T₁ ⋙ edgeFunctor hX' x' x')
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (F : MarkMap h (isMarked_cells hX')) {a : MarkedBicat h}
  (E₁ : (a ⟶ a) ⥤ (pt hX x ⟶ pt hX x))
  (hE₁ : E₁ ⋙ G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x) ⋙
      pointFunctor _ _ ≅ F.pseudofunctor.toPrelaxFunctor.mapFunctor a a ⋙ pointFunctor _ _)
  {Y : NUpleSimplicialSpace.{0} (n + 1)} {C : Type*} [Category C] (L : C ⥤ hoCat Y)
  [L.IsEquivalence] (T₂ : X.homSpace x x ⟶ Y) {E₂ : (pt hX x ⟶ pt hX x) ⥤ C}
  (hE₂ : arrFunctor hX x x ⋙ E₂ ⋙ L ≅ hoCat.map T₂)

include hG hE₁ hE₂ in
/-- **Families are read as their objects in the loops**, naturally in the paths of the
parameters. -/
theorem exists_rowsTheta {K : SSet.{0}} (Q : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌))
    {σ' : K ⟶ (X'.homSpace x' x').obj (op (zeroIndex (n + 1)))}
    (hQ : HomotopyClass.mk (Q ≫ (F.space.app (op ⦋1⦌)).app (op ⦋0⦌)) =
      HomotopyClass.mk (σ' ≫ objLevel _ ≫ (pairPins X' x' x').app (op ⦋0⦌)))
    (σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
    (hσ : HomotopyClass.mk (σ ≫ T₁.app (op (zeroIndex (n + 1)))) = HomotopyClass.mk σ')
    (g : K ⟶ Y.obj (op (zeroIndex (n + 1)))) [SSet.KanComplex (Y.obj (op (zeroIndex (n + 1))))]
    (hg : HomotopyClass.mk (σ ≫ T₂.app (op (zeroIndex (n + 1)))) = HomotopyClass.mk g)
    (f : K _⦋0⦌ → (a ⟶ a)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c) :
    ∃ θ : ∀ c, (E₁ ⋙ E₂).obj (f c) ≅ L.inv.obj (hoCat.mk (g.app (op ⦋0⦌) c)),
      ∀ (c c' : K _⦋0⦌) (δ : Δ[1] ⟶ K), intervalVertex 0 ≫ δ = SSet.const c →
        intervalVertex 1 ≫ δ = SSet.const c' → ∀ η : f c ⟶ f c',
        HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Q)).map (constMap _) →
        ∀ (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c))
          (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) c')),
          (E₁ ⋙ E₂).map η ≫ (θ c').hom = (θ c).hom ≫ L.inv.map (pathHom (δ ≫ g) e₀ e₁) := by
  have hmk : HomotopyClass.mk (σ' ≫ objLevel _ ≫ (pairPins X' x' x').app (op ⦋0⦌)) =
      HomotopyClass.mk ((σ ≫ T₁.app (op (zeroIndex (n + 1)))) ≫ objLevel _ ≫
        (pairPins X' x' x').app (op ⦋0⦌)) := HomotopyClass.mk_comp_congr_left hσ.symm _
  obtain ⟨σ₀, H, hH₀, hH₁, hσ₀⟩ := exists_homotopy_pairPins hX' (hQ.trans hmk)
  obtain ⟨i, hi⟩ := exists_reading_family hX hX' G hG F E₁ hE₁ Q σ₀ hσ₀.symm f hf σ H hH₀ hH₁
  obtain ⟨j, hj⟩ := exists_looped_family hX L T₂ hE₂ σ
  obtain ⟨M⟩ := nonempty_homotopy_of_homotopyClass_mk_eq hg
  obtain ⟨m, hm⟩ := exists_iso_of_homotopy M.h M.h₀ M.h₁
  refine ⟨fun c ↦ E₂.mapIso (i c) ≪≫ j c ≪≫ L.inv.mapIso (m c), fun c c' δ u₀ u₁ η hη _ _ ↦ ?_⟩
  have n₁ := congrArg E₂.map (hi δ c c' u₀ u₁ η hη)
  rw [E₂.map_comp, E₂.map_comp] at n₁
  have n₃ := congrArg L.inv.map (hm δ c c' u₀ u₁)
  rw [L.inv.map_comp, L.inv.map_comp] at n₃
  exact ((CommSq.mk n₁.symm).horiz_comp ((CommSq.mk (hj δ c c' u₀ u₁).symm).horiz_comp
    (CommSq.mk n₃.symm))).w.symm

end FusionFieldTheory.Handles
