/-
Bimodule functors of diagrams with fixed ends.
-/
import Canon.HigherCat.AlgUple
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ConstantPart
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.OneColour
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Transformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleTransformations

/-!
# Bimodule functors of diagrams with fixed ends

A transformation between the diagrams of two bimodules which is an identity at both ends comes
from a functor of bimodules, up to an isomorphism which is an identity at the ends.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.endMap`: the inclusion of the chains at an end of the edge.
* `ComparisonTheorems.TCPresentation.exists_moritaHom_trans_iso`: the functor of bimodules of such a
  transformation.
* `ComparisonTheorems.TCPresentation.mk₁_comp_appFunctor`: a modification that is an identity over a part
  of the shape is constant there.
-/

universe w v u v₀ u₀ v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory Simplicial Canon Canon.LevelCondition InfinityCat Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open Diagrams (restrictObj restrictMap restrictFunctor)

/-- The inclusion of the chains at an end of the edge. -/
abbrev endMap (i : Fin 2) : chainShape.{u} 0 ⟶ chainShape 1 :=
  (NDelta.overFunctor.{u} 1).map fun _ => SimplexCategory.δ i

variable {k : Type w} [Field k]

/-- The functor of an identity is an equivalence. -/
theorem isEquivalence_eqToHom {K : SSet.{w + 2}} {X Y : Diagrams K (RexOp.{w} k)} (h : X = Y)
    (s : K _⦋0⦌) : (Diagrams.Trans.app (eqToHom h) s).functor.IsEquivalence := by
  subst h
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- The inclusion of the chains at an end takes a chain to its image. -/
theorem endMap_chainVertex (i : Fin 2) {r : ℕ} (x : Fin (r + 1) →o Fin 1) :
    (endMap.{u} i).app _ (chainVertex x) =
      chainVertex ((SimplexCategory.δ i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom.comp x) :=
  rfl

/-- The functors at the ends of a transformation which is an identity there are equivalences. -/
theorem isEquivalence_of_ends {X Y : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)} {σ : X ⟶ Y}
    (hσ : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) (i : Fin 2) :
    (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, (SimplexCategory.δ j : (⦋0⦌ : SimplexCategory) ⟶
      ⦋1⦌).toOrderHom.comp (chainPair (le_refl (0 : Fin 1))) = chainPair (le_refl i) := by
    refine ⟨![1, 0] i, OrderHom.ext _ _ (funext fun q => ?_)⟩
    fin_cases i <;> fin_cases q <;> rfl
  rw [← hj, ← endMap_chainVertex]
  obtain ⟨h, hσ⟩ := hσ j
  have key : ∀ τ : restrictObj (endMap j) X ⟶ restrictObj (endMap j) Y, τ = eqToHom h →
      (τ.app (chainVertex (chainPair (le_refl (0 : Fin 1))))).functor.IsEquivalence := by
    rintro _ rfl
    exact isEquivalence_eqToHom h _
  exact key _ hσ

section Chain

variable {K : SSet.{u}} {B : Type v} [Bicategory.{v₀, u₀} B] {X Y : Diagrams K B}

/-- A modification that is an identity over a part of the shape is a constant chain there. -/
theorem mk₁_comp_appFunctor {σ τ : X ⟶ Y} {u : σ ⟶ τ} {A : SSet.{u}} {g : A ⟶ K}
    (hu : ∃ h, (restrictFunctor g X Y).map u = eqToHom h) (a : A _⦋0⦌) :
    ComposableArrows.mk₁ u ⋙ Chains.appFunctor X Y (g.app _ a) =
      (Functor.const _).obj (σ.app (g.app _ a)) := by
  obtain ⟨h, hu⟩ := hu
  have h' : u.app (g.app _ a) = eqToHom (congrArg (fun τ => Diagrams.Trans.app τ a) h) :=
    (congrArg (fun v => Diagrams.Modification.app v a) hu).trans (Diagrams.eqToHom_app h a)
  exact ComposableArrows.ext₁ rfl (congrArg (fun τ => Diagrams.Trans.app τ a) h).symm
    (h'.trans (by
      refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).symm
      exact (eqToHom_trans _ _).symm))

end Chain

section Functor

variable {C D : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {X Y : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)}
  (ρ : PointReading (M.moritaLevel.1.collage (fullColour 1)) X.as)
  (ρ' : PointReading (N.moritaLevel.1.collage (fullColour 1)) Y.as)
  {Φ : LevelHom M.moritaLevel.1 N.moritaLevel.1 ⥤ (X ⟶ Y)}
  (e : Φ ⋙ readFunctor ρ ≅ atPoint _ _ ⋙ writeFunctor ρ')
  {Φ₀ : ∀ i : Fin 2, LevelHom
    (M.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
    (N.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
      (restrictObj (endMap i) X ⟶ restrictObj (endMap i) Y)}
  (hr : ∀ i, Φ ⋙ restrictFunctor (endMap i) X Y = endFunctor _ _ i ⋙ Φ₀ i)

include e hr

/-- A transformation which is an identity at both ends comes from a functor of bimodules. -/
theorem exists_moritaHom_trans_iso [∀ i, (Φ₀ i).Full] [∀ i, (Φ₀ i).Faithful]
    (hΦ : ∀ G, KeepsIndices (Φ.obj G))
    {K : ∀ i, LevelHom (M.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      (N.moritaLevel.1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)}
    (h₁ : K 1 ≍ LevelHom.id (LevelData.ofCollage C.collage))
    (h₀ : K 0 ≍ LevelHom.id (LevelData.ofCollage D.collage))
    (hK : ∀ i, ∃ h, (Φ₀ i).obj (K i) = eqToHom h) {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (β : Φ.obj ((moritaHom M N).obj F) ≅ σ),
        ∀ i, ∃ h, (restrictFunctor (endMap i) X Y).map β.hom = eqToHom h := by
  have := isEquivalence_atPoint (L := M.moritaLevel.1) (L' := N.moritaLevel.1)
    M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  obtain ⟨G, ⟨α⟩⟩ :=
    exists_iso_of_written ρ ρ' (atPoint _ _) Φ e hΦ σ hσ (isEquivalence_of_ends hσ')
  refine exists_obj_moritaHom_iso hr α (K := K) (fun i ↦ ?_) h₁ h₀
  obtain ⟨_, h⟩ := hσ' i
  obtain ⟨_, h'⟩ := hK i
  exact h.trans h'.symm

end Functor

end ComparisonTheorems.TCPresentation
