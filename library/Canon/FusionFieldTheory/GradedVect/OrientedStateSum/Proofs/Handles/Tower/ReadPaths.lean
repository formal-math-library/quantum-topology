/-
Paths of pinned edges at an object, read in the loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StraightReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedHub

/-!
# Paths of pinned edges at an object, read in the loops

A path of pinned edges between two arrows at an object comes from one path of arrows, and the cell
of the path is the morphism of that path.  So an arrow moved along a path and read in the loops
along a second path agrees with the same arrow moved along a third path and read along a path of
edges, as soon as the two composite morphisms in the loops agree.

## Main results

* `FusionFieldTheory.Handles.exists_arrowPath`: **paths of pinned edges are paths of arrows.**
* `FusionFieldTheory.Handles.IsReadAlong.comp_eq`: **two readings of one arrow.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins)

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {x : X.Obj}

/-- **A path of pinned edges between arrows at an object is a path of arrows**, and its cell is
the morphism of that path. -/
theorem exists_arrowPath {t t' : pt hX x ⟶ pt hX x}
    (γ : Δ[1] ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const t.edge)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const t'.edge)
    {a₀ : (X.homSpace x x).Obj} (ha₀ : (arrFunctor hX x x).obj (hoCat.mk a₀) = t) :
    ∃ (a₁ : (X.homSpace x x).Obj) (ha₁ : (arrFunctor hX x x).obj (hoCat.mk a₁) = t')
      (π : Δ[1] ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
      (p₀ : intervalVertex 0 ≫ π = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π = SSet.const a₁),
      π ≫ objLevel _ ≫ (pairPins X x x).app (op ⦋0⦌) = γ ∧
      ∀ η : t ⟶ t', HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
          (pathArrow γ).map (constMap _) →
        η = eqToHom ha₀.symm ≫ (arrFunctor hX x x).map (pathHom π p₀ p₁) ≫ eqToHom ha₁ := by
  subst ha₀
  let i := objLevel (X.homSpace x x) ≫ (pairPins X x x).app (op ⦋0⦌)
  have hp := Dualizable.isComponentInclusion_pairPins X x x (op ⦋0⦌)
  have : SSet.KanComplex (((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    ((isMarked_cells hX).isPinned.segal 1).kanComplex_obj _
  let t₀ := (arrFunctor hX x x).obj (hoCat.mk a₀)
  have hr : t₀.edge ∈ Set.range (((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌)) := ⟨_, rfl⟩
  have e := SSet.π₀.sound (edgeOfEndpoints γ h₀ h₁)
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  have hv : ∀ {j : Fin 2} {c}, intervalVertex j ≫ γ = SSet.const c →
      γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) = c := fun {j c} h =>
    Eq.trans (SSet.yonedaEquiv_comp (intervalVertex j) γ).symm
      ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
  have hmem : ∀ v : (Δ[1] : SSet.{0}) _⦋0⦌, γ.app (op ⦋0⦌) v ∈ Set.range
      (((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌)) := fun v => by
    obtain ⟨v, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases v
    · exact (hv h₀).symm ▸ hr
    · exact (hv h₁).symm ▸ (hp.mem_range_of_π₀_eq e).1 hr
  obtain ⟨L, hL⟩ := hp.exists_lift γ hmem
  have := hp.mono
  let π := L ≫ inv (objLevel (X.homSpace x x))
  have hπ : π ≫ objLevel _ ≫ (pairPins X x x).app (op ⦋0⦌) = γ := by
    simp only [π, Category.assoc, IsIso.inv_hom_id_assoc, hL]
  let a₁ : (X.homSpace x x).Obj := SSet.yonedaEquiv (intervalVertex 1 ≫ π)
  have p₁ : intervalVertex 1 ≫ π = SSet.const a₁ :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans rfl).symm
  have p₀ : intervalVertex 0 ≫ π = SSet.const a₀ := by
    rw [← cancel_mono i]
    simp only [i, Category.assoc, hπ]
    refine h₀.trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    rfl
  have ha₁ : (arrFunctor hX x x).obj (hoCat.mk a₁) = t' := MarkedArr.ext' (by
    refine Eq.trans (SSet.yonedaEquiv_const _).symm
      (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const _))
    refine Eq.trans ?_ h₁
    rw [← hπ, ← Category.assoc, p₁, SSet.const_comp]
    rfl)
  subst ha₁
  refine ⟨a₁, rfl, π, p₀, p₁, hπ, fun η hη => ?_⟩
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  refine HoPoint.arrow_injective (hη.trans ?_)
  exact ((arrow_edgeFunctor_map_pathHom hX π p₀ p₁).trans
    (congrArg (fun t => (pathArrow t).map (constMap _)) hπ)).symm

variable {Y : NUpleSimplicialSpace.{0} (n + 1)} {L : (pt hX x ⟶ pt hX x) ⥤ hoCat Y}
  {T : X.homSpace x x ⟶ Y} {N : arrFunctor hX x x ⋙ L ≅ hoCat.map T}
  {γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌} {i : Fin 2} {t : pt hX x ⟶ pt hX x} {z : hoCat Y}
  {ι : L.obj t ≅ z}

/-- **Two readings of one arrow.** An arrow moved along a path, compared with the loops and moved
on by a morphism, is the arrow moved along another path and read along a path of edges, when the
two morphisms in the loops agree. -/
theorem IsReadAlong.comp_eq (h : IsReadAlong N γ i ι) {a₀ a₁ a : (X.homSpace x x).Obj} {b : Y.Obj}
    {t₀ t₁ : pt hX x ⟶ pt hX x} (ht₀ : (arrFunctor hX x x).obj (hoCat.mk a₀) = t₀)
    (ht₁ : (arrFunctor hX x x).obj (hoCat.mk a₁) = t₁)
    (ht : (arrFunctor hX x x).obj (hoCat.mk a) = t) (hz : hoCat.mk b = z)
    (π₁ π₂ : Δ[1] ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
    (p₀ : intervalVertex 0 ≫ π₁ = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π₁ = SSet.const a₁)
    (p₀' : intervalVertex 0 ≫ π₂ = SSet.const a₀) (p₁' : intervalVertex 1 ≫ π₂ = SSet.const a)
    (q₀ : intervalVertex 0 ≫ π₁ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁ : intervalVertex 1 ≫ π₁ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₁))
    (q₀' : intervalVertex 0 ≫ π₂ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁' : intervalVertex 1 ≫ π₂ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a))
    (u₀ : intervalVertex 0 ≫ edgeEndPath γ i = SSet.const b)
    (u₁ : intervalVertex 1 ≫ edgeEndPath γ i = SSet.const (objMap T a))
    (s : hoCat.mk (objMap T a₁) ⟶ z)
    (hs : pathHom (π₁ ≫ T.app (op (zeroIndex (n + 1)))) q₀ q₁ ≫ s ≫ eqToHom hz.symm ≫
        pathHom (edgeEndPath γ i) u₀ u₁ =
      pathHom (π₂ ≫ T.app (op (zeroIndex (n + 1)))) q₀' q₁') :
    L.map (eqToHom ht₀.symm ≫ (arrFunctor hX x x).map (pathHom π₁ p₀ p₁) ≫ eqToHom ht₁) ≫
        eqToHom (congrArg L.obj ht₁.symm) ≫ N.hom.app (hoCat.mk a₁) ≫ s =
      L.map (eqToHom ht₀.symm ≫ (arrFunctor hX x x).map (pathHom π₂ p₀' p₁') ≫ eqToHom ht) ≫
        ι.hom := by
  subst ht₀ ht₁ ht hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs ⊢
  have key := h.map_comp_hom (a₀ := a₀) rfl rfl π₂ p₀' p₁' q₀' q₁' u₀ u₁
  simp only [eqToHom_refl, Category.comp_id] at key
  have hn := N.hom.naturality (pathHom π₁ p₀ p₁)
  rw [map_pathHom T π₁ p₀ p₁ q₀ q₁] at hn
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) hn)).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ key.symm))
  have := isIso_pathHom (edgeEndPath γ i) u₀ u₁
  refine congrArg (N.hom.app _ ≫ ·) ?_
  exact (IsIso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans hs)

end FusionFieldTheory.Handles
