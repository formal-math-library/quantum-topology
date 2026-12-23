import Canon.HigherCat.FreeWithDuals
import Canon.Lemmas.FurtherTheorems.NormalTangles.FramesConnected
import Canon.Lemmas.FurtherNotions.FreeTangles.CellUlift
import Canon.Lemmas.FurtherNotions.Proofs.FreeTangles.PointedRestriction
import Canon.FurtherTheorems.NormalTangles.Proofs.CocycleSections
import Canon.FurtherTheorems.NormalTangles.Proofs.FrameSections

/-!
# Families of objects over the space of frames

A monoidal functor out of the tangles with trivialised normal bundles is a section of a fibration
over the space of frames, whose fibre is the space of objects of the target. If the tangles were
free on an object, then the sections would be the objects of the target, too. For a target whose
objects are cocycles with values in a finite group, a section would then be its value at a frame,
and all families of objects over the space of frames would be constant.

## Main results

* `FurtherTheorems.NormalTangles.exists_isWeakEquivalence_of_isFree`: functors out of a free higher
  category are objects of the target.
* `FurtherTheorems.NormalTangles.exists_mk_eq_const_of_pointedMapSpace`: families over the frames.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherTangle TangleGeneral TangleGeneral.Labels FurtherNotions.FreeTangles

universe u

noncomputable section

namespace FurtherTheorems.NormalTangles

section Constant

variable {B F G : SSet.{0}} [SSet.KanComplex F]

/-- Maps to a Kan complex that are their values at a vertex are homotopic to constant ones. -/
theorem exists_mk_eq_const_of_evalAt (b : B _⦋0⦌) (h : Canon.IsWeakEquivalence (SSet.evalAt F b))
    (f : B ⟶ F) : ∃ y, HomotopyClass.mk f = HomotopyClass.mk (SSet.const y) := by
  let s : F ⟶ (ihom B).obj F := curry (snd B F)
  have hs : s ≫ SSet.evalAt F b = 𝟙 F := by
    rw [Glued.comp_evalAt, uncurry_curry, lift_snd]
  obtain ⟨g, hg, -⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h).exists_homotopyInverse
  have hgs := HomotopyClass.mk_comp_congr_right s hg
  rw [reassoc_of% hs, Category.comp_id] at hgs
  -- the point of the maps that is `f` is homotopic to a constant map
  let p : Δ[0] ⟶ (ihom B).obj F := curry (fst B Δ[0] ≫ f)
  have hp : HomotopyClass.mk (p ≫ SSet.evalAt F b ≫ s) = HomotopyClass.mk p := by
    have h := (HomotopyClass.mk_comp_congr_right (SSet.evalAt F b) hgs.symm).trans hg
    rw [HomotopyClass.mk_comp_congr_right p h, Category.comp_id]
  have e : uncurry (p ≫ SSet.evalAt F b ≫ s) = snd B Δ[0] ≫ p ≫ SSet.evalAt F b := by
    rw [← Category.assoc, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  have h₂ : HomotopyClass.mk (snd B Δ[0] ≫ p ≫ SSet.evalAt F b) =
      HomotopyClass.mk (fst B Δ[0] ≫ f) :=
    (congrArg HomotopyClass.mk e).symm.trans ((congrArg (homotopyClassCurry B Δ[0] F).symm hp).trans
      (congrArg HomotopyClass.mk (uncurry_curry _)))
  have h₃ := HomotopyClass.mk_comp_congr_right
    (lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B)) h₂
  rw [lift_snd_assoc, lift_fst_assoc, Category.id_comp] at h₃
  refine ⟨SSet.yonedaEquiv (p ≫ SSet.evalAt F b), h₃.symm.trans (congrArg HomotopyClass.mk ?_)⟩
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from B)]
  exact congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm)

/-- A weak equivalence keeps that all maps are homotopic to constant ones. -/
theorem exists_mk_eq_const_of_isWeakEquivalence [SSet.KanComplex G] (w : F ⟶ G)
    (hw : HigherCat.IsWeakEquivalence w)
    (h : ∀ f : B ⟶ F, ∃ y, HomotopyClass.mk f = HomotopyClass.mk (SSet.const y)) (f : B ⟶ G) :
    ∃ y, HomotopyClass.mk f = HomotopyClass.mk (SSet.const y) := by
  obtain ⟨g, -, hg⟩ := hw.exists_homotopyInverse
  obtain ⟨y, hy⟩ := h (f ≫ g)
  refine ⟨w.app _ y, ?_⟩
  have h₁ := HomotopyClass.mk_comp_congr_right f hg
  rw [Category.comp_id, ← Category.assoc] at h₁
  rw [← h₁, HomotopyClass.mk_comp_congr_left hy w, SSet.const_comp]

end Constant

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + n)}

/-- The pointed maps out of a free higher category are the endomorphisms of the base object. -/
theorem exists_isWeakEquivalence_of_isFree {A₀ A : NUpleSimplicialSpace.{0} (k + n)} {j : A₀ ⟶ A}
    {a : A.obj (op (cellIndex (k + n) k)) _⦋0⦌} (h : IsFreeKMonoidalWithDualsOn.{u} j a)
    (hC : IsCompleteNFoldSegal (C ⋙ SSet.uliftFunctor.{u, 0}))
    (hA : HasAdjoints (C ⋙ SSet.uliftFunctor.{u, 0})) (x : C.Obj) :
    ∃ w : pointedMapSpace j C x ⟶ kEnd k C x, IsWeakEquivalence w := by
  obtain ⟨-, -, b, hb, H⟩ := h
  let F := (fullyFaithfulULiftFunctor.{u, 0}.whiskeringRight SimplexCategoryᵒᵖ).whiskeringRight
    (Fin (k + n) → SimplexCategory)ᵒᵖ
  obtain ⟨b₀, hb₀⟩ := F.map_surjective ((boundaryUlift.{u} _).inv ≫ b)
  have w : representableBoundaryι _ ≫ representable.desc a = b₀ ≫ j := F.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hb₀]
    exact (congrArg ((boundaryUlift.{u} _).inv ≫ ·) hb).trans (Category.assoc _ _ _).symm)
  exact ⟨_, (isWeakEquivalence_map_uliftFunctor_iff.{u} b₀ _ w C x).1
    (isWeakEquivalence_map_isIso_comp (H _ hC hA (ULift.up x))
      (E₀ := representableBoundary.{0} _ ⋙ SSet.uliftFunctor.{u, 0}) (g₀ := (boundaryUlift _).inv)
      (g := (cellUlift _).inv) rfl hb₀.symm rfl _)⟩

/-- **Families of cocycles over the frames are constant** if there is a target such that both its
`k`-endomorphisms and the pointed maps to it out of the tangles with frames are these cocycles. -/
theorem exists_mk_eq_const_of_pointedMapSpace {A : Type} [AddCommGroup A] [Finite A] {r : ℕ}
    (hn : 0 < n) (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) {x : C.Obj}
    (hr : ∃ w : SSet.cocycleSpace A r ⟶ kEnd k C x, IsWeakEquivalence w)
    (h : ∃ w : pointedMapSpace (emptyLabelled (P := Frames k n) (framePlane _ _)) C x ⟶ kEnd k C x,
      IsWeakEquivalence w)
    (f : TopCat.toSSet.obj (TopCat.of (Frames k n)) ⟶ SSet.cocycleSpace A r) :
    ∃ y, HomotopyClass.mk f = HomotopyClass.mk (SSet.const y) := by
  obtain ⟨V, ε, _, s, hs, H⟩ := exists_isWeakEquivalence_sectionSpace hC hA x
  obtain ⟨z, hz⟩ := exists_framePlane_eq (basePoint 0 k n)
  obtain ⟨v, hv, -⟩ := H z hz
  obtain ⟨u, hu⟩ := hr
  obtain ⟨w, hw⟩ := h
  have hK (d) : SSet.KanComplex (C.obj d) := hC.2.1 d.unop
  have := SSet.cocycleSpace.kanComplex A r
  have := Local.kanComplex_pointedMapSpace (representableBoundaryι (cellIndex (k + n) k)) hK x
  have := Local.kanComplex_pointedMapSpace (emptyLabelled (P := Frames k n) (framePlane _ _)) hK x
  have := kanComplex_stdSimplex_zero.{0}
  have := SSet.kanComplex_pullback (f := ε)
    (g := SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm z))
  obtain ⟨v, hv⟩ := hv.exists_isWeakEquivalence_symm
  obtain ⟨w, hw⟩ := hw.exists_isWeakEquivalence_symm
  obtain ⟨u', hu'⟩ := (hu.comp hv).exists_isWeakEquivalence_symm
  have : PathConnectedSpace (Frames k n) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_frames _ (by simpa using hn))
  have : Subsingleton (SSet.π₀ (TopCat.toSSet.obj (TopCat.of (Frames k n)))) :=
    have := (pathConnectedSpace_iff_zerothHomotopy.1 this).2
    (TopCat.zerothHomotopyEquiv (X := TopCat.of (Frames k n))).symm.subsingleton
  exact exists_mk_eq_const_of_isWeakEquivalence u' hu' (exists_mk_eq_const_of_evalAt _
    (isWeakEquivalence_evalAt_fibre _ _ ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_sectionEval_of_cocycleSpace _ r _ ⟨_, hu.comp (hw.comp hs)⟩
        ⟨_, hu.comp hv⟩)))) f

end FurtherTheorems.NormalTangles
