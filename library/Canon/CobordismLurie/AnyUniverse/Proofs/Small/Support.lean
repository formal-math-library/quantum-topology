import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Generated
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse

/-!
# Coherent transformations out of a small diagram have small support

A map from a small simplicial set into the coherent transformations out of a small diagram uses
only a small set of simplices of the target, so it factors through every subdiagram above a
certain small one.  With the detection of weak equivalences on pieces this reduces statements on
spaces of symmetric monoidal functors into a large target to its small subdiagrams.

## Main results

* `CobordismLurie.AnyUniverse.exists_coherentNat_support`
* `CobordismLurie.AnyUniverse.exists_symmMonoidalFun_support`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_of_subDiagrams`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

section Diagram

variable {D : Type} [SmallCategory D] {X : D ⥤ SSet.{u}}

/-- Maps into a level of the target whose simplices lie in a subdiagram factor through it. -/
theorem SubDiagram.exists_app_lift (Y : SubDiagram X) {K : SSet.{u}} (d : D) (t : K ⟶ X.obj d)
    (h : ∀ m (a : K.obj m), t.app m a ∈ Y.obj (d, m)) :
    ∃ t' : K ⟶ Y.diagram.obj d, t' ≫ Y.incl.app d = t :=
  ⟨{ app := fun m ↦ ↾fun a ↦ ⟨t.app m a, h m a⟩
     naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
       Y.incl_injective d m' ((NatTrans.naturality_apply t φ a).trans
         (NatTrans.naturality_apply (Y.incl.app d) φ ⟨t.app m a, h m a⟩).symm) },
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- The inclusion of a subdiagram is a monomorphism at each level. -/
theorem SubDiagram.incl_app_cancel (Y : SubDiagram X) {K : SSet.{u}} (d : D)
    {s t : K ⟶ Y.diagram.obj d} (h : s ≫ Y.incl.app d = t ≫ Y.incl.app d) : s = t :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    Y.incl_injective d m (congrArg (fun g : K ⟶ X.obj d ↦ g.app m a) h)

/-- **A map from a small simplicial set to the coherent transformations out of a small diagram
has small support.** -/
theorem exists_coherentNat_support {A : D ⥤ SSet.{u}} (hA : IsSmallDiagram A) {K : SSet.{u}}
    (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ coherentNat A X) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y : SubDiagram X, T ≤ Y →
      ∃ s' : K ⟶ coherentNat A Y.diagram, s' ≫ coherentNat.postcomp A Y.incl = s := by
  let E := Σ (m : SimplexCategoryᵒᵖ) (_ : K.obj m) (n : ℕ) (σ : ComposableArrows D n)
    (m' : SimplexCategoryᵒᵖ), (A.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj m.unop : SSet.{u}).obj m'
  have : ∀ (m : SimplexCategoryᵒᵖ) (n : ℕ) (σ : ComposableArrows D n) (m' : SimplexCategoryᵒᵖ),
      Small.{0} ((A.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj m.unop : SSet.{u}).obj m') :=
    fun m n σ m' ↦
      have := hA σ.left m'
      have := CobordismGeneral.Localisation.small_stdSimplex_obj.{u} ⦋n⦌ m'
      have := CobordismGeneral.Localisation.small_stdSimplex_obj.{u} m.unop m'
      inferInstanceAs (Small.{0} ((A.obj σ.left).obj m' ×
        ((SSet.stdSimplex.obj ⦋n⦌ : SSet.{u}).obj m' ×
          (SSet.stdSimplex.obj m.unop : SSet.{u}).obj m')))
  have := hK
  obtain ⟨T, hT, hmem⟩ := exists_small_subDiagram_mem (X := X) (ι := E)
    (fun e ↦ (e.2.2.2.1.right, e.2.2.2.2.1))
    fun e ↦ ((s.app e.1 e.2.1).1 e.2.2.1 e.2.2.2.1).app e.2.2.2.2.1 e.2.2.2.2.2
  refine ⟨T, hT, fun Y hTY ↦ ?_⟩
  choose φ hφ using fun m (a : K.obj m) n σ ↦ Y.exists_app_lift σ.right ((s.app m a).1 n σ)
    fun m' z ↦ hTY _ (hmem ⟨m, a, n, σ, m', z⟩)
  have hc : ∀ m a, CoherentFamily.IsCoherent (fun n σ ↦ φ m a n σ) := fun m a k n θ σ ↦
    Y.incl_app_cancel _ (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hφ m a n σ))).symm
      refine Eq.trans ?_ ((s.app m a).2 k n θ σ)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
      exact (congrArg (_ ≫ ·) (Y.incl.naturality _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.map _) (hφ _ _ _ _))))
  refine ⟨{ app := fun m ↦ ↾fun a ↦ ⟨fun n σ ↦ φ m a n σ, hc m a⟩
            naturality := fun m m' f ↦ ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext (funext fun n ↦ funext fun σ ↦
      Y.incl_app_cancel _ ((hφ m' _ n σ).trans ?_))
    refine (congrFun (congrFun (congrArg Subtype.val (NatTrans.naturality_apply s f a)) n) σ).trans
      ?_
    show A.obj σ.left ◁ (Δ[n] ◁ SSet.stdSimplex.map f.unop) ≫ (s.app m a).1 n σ =
      (A.obj σ.left ◁ (Δ[n] ◁ SSet.stdSimplex.map f.unop) ≫ φ m a n σ) ≫ Y.incl.app σ.right
    rw [Category.assoc, hφ]
  · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext (funext fun n ↦
      funext fun σ ↦ hφ m a n σ)

/-- **Reduction to small subdiagrams**: a map of Kan complexes is a weak equivalence when maps
from small simplicial sets to its source and target come from every subdiagram above some small
one, the maps from pieces to the target are injective, and above every small subdiagram there is
a piece on which it is a weak equivalence of Kan complexes. -/
theorem isWeakEquivalence_of_subDiagrams {A B : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] (f : A ⟶ B) (good : SubDiagram X → Prop)
    (A' : ∀ Y, good Y → SSet.{u}) (B' : ∀ Y, good Y → SSet.{u})
    (f' : ∀ Y hY, A' Y hY ⟶ B' Y hY) (p : ∀ Y hY, A' Y hY ⟶ A) (q : ∀ Y hY, B' Y hY ⟶ B)
    (w : ∀ Y hY, p Y hY ≫ f = f' Y hY ≫ q Y hY)
    (hq : ∀ Y hY m, Function.Injective ((q Y hY).app m))
    (hσ : ∀ K : SSet.{u}, (∀ m, Small.{0} (K.obj m)) → ∀ s : K ⟶ A, ∃ T : SubDiagram X,
      T.IsSmall ∧ ∀ Y hY, T ≤ Y → ∃ s' : K ⟶ A' Y hY, s' ≫ p Y hY = s)
    (hτ : ∀ K : SSet.{u}, (∀ m, Small.{0} (K.obj m)) → ∀ t : K ⟶ B, ∃ T : SubDiagram X,
      T.IsSmall ∧ ∀ Y hY, T ≤ Y → ∃ t' : K ⟶ B' Y hY, t' ≫ q Y hY = t)
    (h : ∀ T : SubDiagram X, T.IsSmall → ∃ Y, ∃ hY : good Y, T ≤ Y ∧
      SSet.KanComplex (A' Y hY) ∧ SSet.KanComplex (B' Y hY) ∧ IsWeakEquivalence (f' Y hY)) :
    IsWeakEquivalence f := by
  refine isWeakEquivalence_of_factors f fun l σ τ hστ ↦ ?_
  have hΔ : ∀ m, Small.{0} ((Δ[l] : SSet.{u}).obj m) :=
    CobordismGeneral.Localisation.small_stdSimplex_obj ⦋l⦌
  obtain ⟨T₁, hT₁, h₁⟩ := hσ _ (fun m ↦ have := hΔ m; inferInstance) σ
  obtain ⟨T₂, hT₂, h₂⟩ := hτ _ hΔ τ
  obtain ⟨Y, hY, hTY, _, _, hf⟩ := h (T₁ ⊔ T₂) (hT₁.sup hT₂)
  obtain ⟨σ', hσ'⟩ := h₁ Y hY (le_sup_left.trans hTY)
  obtain ⟨τ', hτ'⟩ := h₂ Y hY (le_sup_right.trans hTY)
  refine ⟨_, _, ‹_›, ‹_›, f' Y hY, p Y hY, q Y hY, hf, w Y hY, σ', τ', hσ', hτ', ?_⟩
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ hq Y hY m ?_
  refine congrArg (fun g : _ ⟶ B ↦ g.app m a)
    (show (σ' ≫ f' Y hY) ≫ q Y hY = (∂Δ[l].ι ≫ τ') ≫ q Y hY from ?_)
  rw [Category.assoc, Category.assoc, ← w, reassoc_of% hσ', hτ', hστ]

end Diagram

section Gamma

variable {n : ℕ}

/-- Lifted diagrams, and their products with walking cells, are small diagrams. -/
theorem isSmallDiagram_tensor_cell {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSmallDiagram (Functor.uncurry.obj A)) (k : Fin n → SimplexCategory) :
    IsSmallDiagram (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k)) := fun d m ↦
  have := hA d m
  inferInstanceAs (Small.{0} (((Functor.uncurry.obj A).obj d).obj m ×
    ULift.{u} (Quot (NUpleSimplicialSpace.CellRel (l := d.2.unop) (k := k)))))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Composition with the inclusion of a subdiagram is injective on symmetric monoidal functors. -/
theorem funPostcomp_curriedIncl_injective (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (Y : SubDiagram (Functor.uncurry.obj C)) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((funPostcomp A Y.curriedIncl).app k).app m) :=
  fun _ _ h ↦ Subtype.ext (funext fun j ↦ funext fun σ ↦ SSet.hom_ext fun m' ↦
    ConcreteCategory.hom_ext _ _ fun a ↦ Y.curriedIncl_injective _ _ m'
      (congrArg (fun g ↦ g.app m' a) (congrFun (congrFun (congrArg Subtype.val h) j) σ)))

/-- **A map from a small simplicial set to symmetric monoidal functors out of a small
`Γ`-object has small support**, at every multi-index. -/
theorem exists_symmMonoidalFun_support {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSmallDiagram (Functor.uncurry.obj A)) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {K : SSet.{u}} (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ (symmMonoidalFun A C).obj k) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∃ s' : K ⟶ (symmMonoidalFun A Y.curried).obj k,
        s' ≫ (funPostcomp A Y.curriedIncl).app k = s := by
  obtain ⟨T, hT, h⟩ := exists_coherentNat_support (isSmallDiagram_tensor_cell hA k.unop) hK s
  refine ⟨T, hT, fun Y hY ↦ ?_⟩
  obtain ⟨s', hs'⟩ := h Y hY
  refine ⟨s' ≫ coherentNat.postcomp _ Y.uncurryCurriedIso.inv, ?_⟩
  show (s' ≫ _) ≫ coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl) = s
  rw [Y.uncurry_map_curriedIncl, Category.assoc, ← coherentNat.postcomp_comp,
    Iso.inv_hom_id_assoc, hs']

end Gamma

end CobordismLurie.AnyUniverse
