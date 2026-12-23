import Canon.InfinityCat.CorrespondenceFamily

/-!
# Pullback of families on correspondences

A map of spaces over the operations and over the base pulls the tuples of sections back.

## Main definitions

* `InfinityCat.correspondenceFamily.pullback p g hω hβ`: the map of families.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')

/-- The map of points over parts of a map of spaces over the operations. -/
def partPoints.map (σ : ComposableArrows O n) : partPoints ω' σ ⟶ partPoints ω σ :=
  Limits.pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hω]; exact pullback.condition)

include hβ in
lemma partPoints.map_base (σ : ComposableArrows O n) :
    partPoints.map g hω σ ≫ partPoints.base ω β σ = partPoints.base ω' β' σ := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hβ))
  · exact pullback.lift_fst_assoc _ _ _ _

lemma partPoints.restrict_map (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.map g hω (σ.whiskerLeft τ.monotone.functor) ≫ partPoints.restrict ω σ τ =
      partPoints.restrict ω' σ τ ≫ partPoints.map g hω σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · simp only [Category.assoc, partPoints.restrict, partPoints.map]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
  · simp only [Category.assoc, partPoints.restrict, partPoints.map]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]

include hβ in
lemma IsCorrespondenceSection.comp_map {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
    (h : IsCorrespondenceSection ω β p σ s) :
    IsCorrespondenceSection ω' β' p σ (partPoints.map g hω σ ≫ s) := by
  refine ⟨by rw [Category.assoc, h.1, partPoints.map_base g hω hβ], fun e he => h.2 _ ?_⟩
  have h₁ : partPoints.map g hω σ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
      pullback.fst _ ω' := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

/-- The pullback of families on correspondences along a map of spaces over the operations and
over the base. -/
def correspondenceFamily.pullback :
    correspondenceFamily ω β p ⟶ correspondenceFamily ω' β' p where
  app _ := ↾fun x => ⟨x.1, partPoints.map g hω x.1 ≫ x.2.1, x.2.2.comp_map p g hω hβ⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω' β' p ?_ ?_
    · rfl
    refine Eq.trans ?_ (Category.id_comp _).symm
    change partPoints.map g hω _ ≫ partPoints.restrict ω x.1 θ.unop.toOrderHom ≫ x.2.1 =
      partPoints.restrict ω' x.1 θ.unop.toOrderHom ≫ partPoints.map g hω x.1 ≫ x.2.1
    rw [← Category.assoc, ← Category.assoc, partPoints.restrict_map]

/-- The pullback lies over the operators. -/
lemma correspondenceFamily.pullback_proj :
    correspondenceFamily.pullback p g hω hβ ≫ correspondenceFamily.proj ω' β' p =
      correspondenceFamily.proj ω β p :=
  rfl

end InfinityCat
