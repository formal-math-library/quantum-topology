/-
The object inserted at a marked point is an induced module.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedEndomorphisms

/-!
# The universal property of an inserted object

Let `B` be the algebra of internal endomorphisms of an object with a looped action, and let `N` be
any object of a braided module category.  The object inserted at `N` is the `B`-module induced from
`N`: a map from `N` to a `B`-module on which a pair acts at the map by its loop on `N` extends to
exactly one map of modules.  No condition on the internal Hom out of `N` is needed.

* `FactorizationHomology.Bridge.existsUnique_hom_insertedGenerator`
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe v u u' uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  {N : M} {X : (actionMonad (algebra adj) M).Algebra} (v : N ⟶ X.A)

/-- The map of modules out of the free module on `N` that is `v` on the generator. -/
def pureModuleDesc : pureModule adj M O N ⟶ X where
  f := G.obj O ⊴ₗ v ≫ endAct adj X
  h := by
    have h : actOn adj O ⊵ₗ X.A ≫ endAct adj X =
        (αₗ (G.obj O) (G.obj O) X.A).hom ≫ G.obj O ⊴ₗ endAct adj X ≫ endAct adj X :=
      moduleAct_mul X
    change G.obj O ⊴ₗ (G.obj O ⊴ₗ v ≫ endAct adj X) ≫ endAct adj X =
      ((αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N) ≫ G.obj O ⊴ₗ v ≫ endAct adj X
    rw [Category.assoc, ← action_exchange_assoc, h]
    simp

theorem pureGenerator_pureModuleDesc : pureGenerator adj N ≫ (pureModuleDesc adj v).f = v := by
  have h : RightActionEnd.one adj ⊵ₗ X.A ≫ endAct adj X = (λₗ[A] X.A).hom := moduleAct_one X
  change ((λₗ[A] N).inv ≫ RightActionEnd.one adj ⊵ₗ N) ≫ G.obj O ⊴ₗ v ≫ endAct adj X = v
  rw [Category.assoc, ← action_exchange_assoc, h]
  simp

variable [BraidedCategory A] [Canon.BraidedModuleCategory A M] (L : LoopedAction act)
  (c : CoendCowedge A) (μ₀ : c.pt ⟶ G.obj O)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μ₀ = transpose adj (L.contraction O V))

include hμ in
/-- If a pair acts at `v` by its loop on `N`, it does so on the whole of the free module. -/
theorem pair_comp_pureModuleDesc (V : A) [HasRightDual V]
    (hv : loopContraction N V ≫ v =
      ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫ (c.ι V ≫ μ₀) ⊵ₗ X.A ≫ endAct adj X) :
    (c.ι V ≫ μ₀) ⊵ₗ (pureModule adj M O N).A ≫ endAct adj (pureModule adj M O N) ≫
        (pureModuleDesc adj v).f =
      loopContraction (pureModule adj M O N).A V ≫ (pureModuleDesc adj v).f := by
  have : IsIso (LoopedAction.linkPair (G.obj O) V) := by
    rw [LoopedAction.linkPair]; infer_instance
  let x : (Vᘁ : A) ⊗ V ⟶ G.obj O := c.ι V ≫ μ₀
  let f : G.obj O ⊙ₗ N ⟶ X.A := (pureModuleDesc adj v).f
  let l : (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) ⊙ₗ N ⟶ ((Vᘁ : A) ⊗ V) ⊙ₗ (G.obj O ⊙ₗ N) :=
    (LoopedAction.linkPair (G.obj O) V) ⊵ₗ N ≫ (αₗ ((Vᘁ : A) ⊗ V) (G.obj O) N).hom
  have h₁ : l ≫ x ⊵ₗ (G.obj O ⊙ₗ N) ≫ (αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N =
      (G.obj O ◁ x ≫ actOn adj O) ⊵ₗ N := by
    have e : (x ▷ G.obj O ≫ actOn adj O) ⊵ₗ N = (αₗ ((Vᘁ : A) ⊗ V) (G.obj O) N).hom ≫
        x ⊵ₗ (G.obj O ⊙ₗ N) ≫ (αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N := by
      rw [comp_actionHomLeft, whiskerRight_actionHomLeft]
      simp only [Category.assoc]
    refine Eq.trans ?_ ((congrArg (· ⊵ₗ N) (moment_actOn adj L c μ₀ hμ V)).trans
      (comp_actionHomLeft _ (x ▷ G.obj O ≫ actOn adj O) N)).symm
    rw [e]
    exact Category.assoc _ _ _
  have h₂ : l ≫ loopContraction (G.obj O ⊙ₗ N) V =
      (αₗ (G.obj O) ((Vᘁ : A) ⊗ V) N).hom ≫ G.obj O ⊴ₗ loopContraction N V :=
    (Category.assoc _ _ _).trans (loopContraction_act N (G.obj O) V)
  have hm : actOn adj O ⊵ₗ X.A ≫ endAct adj X =
      (αₗ (G.obj O) (G.obj O) X.A).hom ≫ G.obj O ⊴ₗ endAct adj X ≫ endAct adj X :=
    moduleAct_mul X
  have h₃ : (G.obj O ◁ x ≫ actOn adj O) ⊵ₗ N ≫ f =
      ((αₗ (G.obj O) ((Vᘁ : A) ⊗ V) N).hom ≫ G.obj O ⊴ₗ loopContraction N V) ≫ f := by
    change (G.obj O ◁ x ≫ actOn adj O) ⊵ₗ N ≫ G.obj O ⊴ₗ v ≫ endAct adj X =
      ((αₗ (G.obj O) ((Vᘁ : A) ⊗ V) N).hom ≫ G.obj O ⊴ₗ loopContraction N V) ≫
        G.obj O ⊴ₗ v ≫ endAct adj X
    have h₄ : G.obj O ⊴ₗ loopContraction N V ≫ G.obj O ⊴ₗ v = G.obj O ⊴ₗ ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫
        G.obj O ⊴ₗ x ⊵ₗ X.A ≫ G.obj O ⊴ₗ endAct adj X := by
      rw [← actionHomRight_comp, hv]
      simp only [actionHomRight_comp, x]
    rw [Category.assoc, reassoc_of% h₄, ← action_exchange_assoc, comp_actionHomLeft, Category.assoc,
      hm]
    simp [whiskerLeft_actionHomLeft]
  refine (cancel_epi l).1 ?_
  rw [← h₁, ← h₂] at h₃
  simp only [Category.assoc] at h₃
  exact (congrArg (l ≫ x ⊵ₗ (G.obj O ⊙ₗ N) ≫ ·) (Category.assoc _ _ _)).trans h₃

variable (hA : RightDualFamily.{v} A) [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

/-- The generator of the object inserted at `N`. -/
def insertedGenerator (N : M) : N ⟶ (((loopTensor adj M c μ₀ hA).obj O).obj N).obj.A :=
  pureGenerator adj N ≫ insertionπ adj c μ₀ hA N

/-- A pair acts at the generator of the inserted object by its loop on `N`. -/
theorem loopContraction_insertedGenerator (N : M) (V : A) [HasRightDual V] :
    loopContraction N V ≫ insertedGenerator adj c μ₀ hA N =
      ((Vᘁ : A) ⊗ V) ⊴ₗ insertedGenerator adj c μ₀ hA N ≫
        (c.ι V ≫ μ₀) ⊵ₗ (((loopTensor adj M c μ₀ hA).obj O).obj N).obj.A ≫
          endAct adj (((loopTensor adj M c μ₀ hA).obj O).obj N).obj := by
  have h : (c.ι V ≫ μ₀) ⊵ₗ (((loopTensor adj M c μ₀ hA).obj O).obj N).obj.A ≫
      endAct adj (((loopTensor adj M c μ₀ hA).obj O).obj N).obj = loopContraction _ V :=
    (((loopTensor adj M c μ₀ hA).obj O).obj N).property V
  rw [h, loopContraction_natural]

include hμ in
/-- **The universal property of an inserted object**: a map from `N` to a module at which every pair
acts by its loop on `N` extends to exactly one map of modules. -/
theorem existsUnique_hom_insertedGenerator
    (hv : ∀ (V : A) [HasRightDual V], loopContraction N V ≫ v =
      ((Vᘁ : A) ⊗ V) ⊴ₗ v ≫ (c.ι V ≫ μ₀) ⊵ₗ X.A ≫ endAct adj X) :
    ∃! f : (((loopTensor adj M c μ₀ hA).obj O).obj N).obj ⟶ X,
      insertedGenerator adj c μ₀ hA N ≫ f.f = v := by
  have h := (pairs_comp_eq_iff (c := c) (μ := μ₀) (V := hA.obj) (pureModuleDesc adj v)).2 fun i =>
    pair_comp_pureModuleDesc adj v L c μ₀ hμ (hA.obj i) (hv (hA.obj i))
  refine ⟨coequalizer.desc (pureModuleDesc adj v) h, ?_, fun g hg => ?_⟩
  · have e : (loopModuleπ (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).f ≫
        (coequalizer.desc (pureModuleDesc adj v) h).f = (pureModuleDesc adj v).f :=
      congrArg Monad.Algebra.Hom.f (coequalizer.π_desc (pureModuleDesc adj v) h)
    refine (Category.assoc _ _ _).trans ((congrArg (pureGenerator adj N ≫ ·) e).trans ?_)
    exact pureGenerator_pureModuleDesc adj v
  · refine coequalizer.hom_ext ((pureModule_hom_ext adj ?_).trans (coequalizer.π_desc _ h).symm)
    exact ((Category.assoc _ _ _).symm.trans hg).trans (pureGenerator_pureModuleDesc adj v).symm

end FactorizationHomology.Bridge

end
