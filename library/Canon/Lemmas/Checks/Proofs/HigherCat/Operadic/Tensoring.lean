/-
Operadic colimits in monoidal infinity-categories.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# Operadic colimits in a monoidal infinity-category

A colimit in a monoidal infinity-category is operadic when it remains one after tensoring with
objects on either side.  It is so, or not, for all colimits of equivalent diagrams at once, and
operadic colimits correspond along trivial fibrations over the base.

## Main results

* `Checks.OperadicExtension.IsOperadicColimit`, `Checks.OperadicExtension.IsOperadicAt`
* `Checks.OperadicExtension.IsOperadicColimit.of_areNaturallyEquivalent`
* `Checks.OperadicExtension.isOperadicColimit_comp_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat

namespace Checks.OperadicExtension

variable {K C C' : SSet.{u}}

/-- The functors that tensor with finitely many objects, one after the other and on either side. -/
inductive IsTensoring (p : C ⟶ NDelta.{u} 1) :
    ((deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) → Prop
  | id : IsTensoring p (𝟙 _)
  | right {S T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
      (y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) (hS : IsTensoring p S)
      (hT : IsBinaryTensor p S (const y) T) : IsTensoring p T
  | left {S T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
      (y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) (hS : IsTensoring p S)
      (hT : IsBinaryTensor p (const y) S T) : IsTensoring p T

/-- A cocone with vertex `x` is an *operadic colimit* if it is a colimit cocone after tensoring
with any objects on either side. -/
def IsOperadicColimit (p : C ⟶ NDelta.{u} 1) (h : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}))
    (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ T, IsTensoring p T → IsColimitCocone (h ≫ T) (T.app _ x)

/-- The value of an algebra `M` over the morphisms into `I` at a morphism `ξ` out of `[1]` is the
*operadic colimit* of its values at the cellular morphisms through which `ξ` factors by an active
morphism: the cocone of these values factors as an active pushforward followed by an operadic
colimit in the underlying infinity-category. -/
def IsOperadicAt (p : C ⟶ NDelta.{u} 1) {I : Fin 1 → SimplexCategory} (M : NDelta.over.{u} I ⟶ C)
    (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I) : Prop :=
  ∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C)
    (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}))
    (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌),
    (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ∧
      IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying 1 p).ι ∧ IsOperadicColimit p h x

/-- An operadic colimit is a colimit. -/
theorem IsOperadicColimit.isColimitCocone {p : C ⟶ NDelta.{u} 1}
    {h : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsOperadicColimit p h x) :
    IsColimitCocone h x := by
  have := hx (𝟙 _) .id
  rwa [Category.comp_id] at this

/-- Whether a colimit is operadic depends on the diagram alone, up to equivalence. -/
theorem IsOperadicColimit.of_areNaturallyEquivalent {p : C ⟶ NDelta.{u} 1} [InnerFibration p]
    {h h' : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x x' : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsOperadicColimit p h x)
    (hx' : IsColimitCocone h' x') (e : AreNaturallyEquivalent (ι₀ ≫ h) (ι₀ ≫ h')) :
    IsOperadicColimit p h' x' := fun T hT => by
  have key := (PreservesColimitOf.of_isColimitCylinder (g := T) rfl
    (isColimitCocone_iff_isColimitCylinder.1 hx.isColimitCocone)
    (isColimitCocone_iff_isColimitCylinder.1 (hx T hT))).congr_diagram e.areEquivalentMaps
  exact isColimitCocone_iff_isColimitCylinder.2
    (key _ _ rfl (isColimitCocone_iff_isColimitCylinder.1 hx'))

variable {φ : C' ⟶ C} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
  {p : C ⟶ NDelta.{u} 1} [InnerFibration p]
include hφ

/-- A tensor product of functors lifts along a trivial fibration, with its factors. -/
theorem exists_lift_isBinaryTensor {P Q T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    {P' Q' : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p)}
    (hP : P' ≫ fibreComp φ p _ = fibreComp φ p _ ≫ P)
    (hQ : Q' ≫ fibreComp φ p _ = fibreComp φ p _ ≫ Q) (h : IsBinaryTensor p P Q T) :
    ∃ T', IsBinaryTensor (φ ≫ p) P' Q' T' ∧ T' ≫ fibreComp φ p _ = fibreComp φ p _ ≫ T := by
  obtain ⟨F, M, L, hF, hM, rfl, h₀, h₁⟩ := h
  choose F' hF' wF using fun i => (hF i).exists_lift_of_rlp hφ
  obtain ⟨M', hM', wM⟩ := hM.exists_lift_of_rlp hφ
  obtain ⟨L', hL'⟩ := exists_hom_of_rlp (rlp_fibreComp hφ p (NDelta.pt DeltaN.two))
    (fibreComp φ p (NDelta.corolla 1) ≫ L)
  have key : ∀ {E E'}, E' ≫ fibreComp φ p (NDelta.corolla 1) = fibreComp φ p _ ≫ E →
      (L' ≫ E') ≫ fibreComp φ p _ = fibreComp φ p _ ≫ L ≫ E := fun {E E'} w => by
    rw [Category.assoc, w, reassoc_of% hL']
  refine ⟨L' ≫ M', ⟨F', M', L', hF', hM', rfl, ?_, ?_⟩, key wM⟩ <;>
    refine areNaturallyEquivalent_of_comp_rlp (rlp_fibreComp hφ p _) ?_
  · rw [key (wF 0), hP]
    exact h₀.comp_left _
  · rw [key (wF 1), hQ]
    exact h₁.comp_left _

/-- A tensor product of functors can be pushed down along a trivial fibration, to one with given
factors below the given ones. -/
theorem exists_push_isBinaryTensor
    {P Q : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    {P' Q' T' : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p)}
    (hP : AreNaturallyEquivalent (P' ≫ fibreComp φ p _) (fibreComp φ p _ ≫ P))
    (hQ : AreNaturallyEquivalent (Q' ≫ fibreComp φ p _) (fibreComp φ p _ ≫ Q))
    (h : IsBinaryTensor (φ ≫ p) P' Q' T') :
    ∃ T, IsBinaryTensor p P Q T ∧
      AreNaturallyEquivalent (T' ≫ fibreComp φ p _) (fibreComp φ p _ ≫ T) := by
  obtain ⟨F', M', L', hF, hM, rfl, h₀, h₁⟩ := h
  have := (innerFibration_comp_iff_of_rlp hφ p).2 inferInstance
  let c := fibreComp φ p (NDelta.corolla 1)
  let c₂ := fibreComp φ p (NDelta.pt DeltaN.two)
  obtain ⟨s, hs⟩ := exists_hom_of_rlp (rlp_fibreComp hφ p (NDelta.corolla 1)) (𝟙 _)
  obtain ⟨r, hr⟩ := exists_hom_of_rlp (rlp_fibreComp hφ p (NDelta.pt DeltaN.two)) (𝟙 _)
  have ecs : AreNaturallyEquivalent (c ≫ s) (𝟙 _) :=
    areNaturallyEquivalent_of_comp_rlp (rlp_fibreComp hφ p _) (by
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
      exact areNaturallyEquivalent_refl _)
  have ecr : AreNaturallyEquivalent (c₂ ≫ r) (𝟙 _) :=
    areNaturallyEquivalent_of_comp_rlp (rlp_fibreComp hφ p _) (by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
      exact areNaturallyEquivalent_refl _)
  let L := s ≫ L' ≫ c₂
  have key : ∀ E : (fibre (φ ≫ p) (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p),
      AreNaturallyEquivalent (L ≫ r ≫ E ≫ c) (s ≫ (L' ≫ E) ≫ c) := fun E => by
    have := ((ecr.comp_right (E ≫ c)).comp_left L').comp_left s
    simpa [L] using this
  have below : ∀ {A' : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p)}
      {A : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p},
      AreNaturallyEquivalent (A' ≫ c) (c ≫ A) → AreNaturallyEquivalent (s ≫ A' ≫ c) A :=
    fun {A' A} e => by
      have := e.comp_left s
      rwa [reassoc_of% hs] at this
  refine ⟨L ≫ r ≫ M' ≫ c, ⟨fun i => r ≫ F' i ≫ c, r ≫ M' ≫ c, L,
    fun i => (hF i).push hφ hr, hM.push hφ hr, rfl, ?_, ?_⟩, ?_⟩
  · exact (key _).trans_of_quasicategory
      (((h₀.comp_right c).comp_left s).trans_of_quasicategory (below hP))
  · exact (key _).trans_of_quasicategory
      (((h₁.comp_right c).comp_left s).trans_of_quasicategory (below hQ))
  · have h₂ := (ecs.comp_right ((L' ≫ M') ≫ c)).symm_of_quasicategory
    rw [Category.id_comp, Category.assoc] at h₂
    exact h₂.trans_of_quasicategory ((key M').symm_of_quasicategory.comp_left c)

/-- Tensoring with objects lifts along a trivial fibration. -/
theorem IsTensoring.exists_lift {T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hT : IsTensoring p T) :
    ∃ T', IsTensoring (φ ≫ p) T' ∧ T' ≫ fibreComp φ p _ = fibreComp φ p _ ≫ T := by
  have vertex : ∀ y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
      ∃ y', const y' ≫ fibreComp φ p _ = fibreComp φ p (NDelta.corolla 1) ≫ const y := fun y => by
    obtain ⟨y', rfl⟩ := exists_vertex_app_eq_of_rlp (rlp_fibreComp hφ p _) y
    exact ⟨y', by rw [const_comp, comp_const]⟩
  induction hT with
  | id => exact ⟨𝟙 _, .id, by rw [Category.id_comp, Category.comp_id]⟩
  | right y _ hT ih =>
    obtain ⟨S', hS', wS⟩ := ih
    obtain ⟨y', hy⟩ := vertex y
    obtain ⟨T', hT', wT⟩ := exists_lift_isBinaryTensor hφ wS hy hT
    exact ⟨T', hS'.right y' hT', wT⟩
  | left y _ hT ih =>
    obtain ⟨S', hS', wS⟩ := ih
    obtain ⟨y', hy⟩ := vertex y
    obtain ⟨T', hT', wT⟩ := exists_lift_isBinaryTensor hφ hy wS hT
    exact ⟨T', hS'.left y' hT', wT⟩

/-- Tensoring with objects can be pushed down along a trivial fibration. -/
theorem IsTensoring.exists_push
    {T' : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p)}
    (hT : IsTensoring (φ ≫ p) T') :
    ∃ T, IsTensoring p T ∧
      AreNaturallyEquivalent (T' ≫ fibreComp φ p _) (fibreComp φ p _ ≫ T) := by
  have vertex : ∀ y : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) _⦋0⦌,
      AreNaturallyEquivalent (const y ≫ fibreComp φ p _)
        (fibreComp φ p (NDelta.corolla 1) ≫ const ((fibreComp φ p _).app _ y)) := fun y => by
    rw [const_comp, comp_const]
    exact areNaturallyEquivalent_refl _
  induction hT with
  | id =>
    refine ⟨𝟙 _, .id, ?_⟩
    rw [Category.id_comp, Category.comp_id]
    exact areNaturallyEquivalent_refl _
  | right y _ hT ih =>
    obtain ⟨S, hS, wS⟩ := ih
    obtain ⟨T, hT', wT⟩ := exists_push_isBinaryTensor hφ wS (vertex y) hT
    exact ⟨T, hS.right _ hT', wT⟩
  | left y _ hT ih =>
    obtain ⟨S, hS, wS⟩ := ih
    obtain ⟨T, hT', wT⟩ := exists_push_isBinaryTensor hφ (vertex y) wS hT
    exact ⟨T, hS.left _ hT', wT⟩

/-- Along a trivial fibration operadic colimits correspond. -/
theorem isOperadicColimit_comp_iff {h : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 (φ ≫ p) : SSet.{u})}
    {x : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = const x) :
    IsOperadicColimit p (h ≫ fibreComp φ p _) ((fibreComp φ p _).app _ x) ↔
      IsOperadicColimit (φ ≫ p) h x := by
  let c := fibreComp φ p (NDelta.corolla 1)
  have hc := rlp_fibreComp hφ p (NDelta.corolla 1)
  have := (innerFibration_comp_iff_of_rlp hφ p).2 inferInstance
  have end_comp : ∀ T : (deltaUnderlying 1 (φ ≫ p) : SSet.{u}) ⟶ deltaUnderlying 1 (φ ≫ p),
      ι₁ ≫ h ≫ T = const (T.app _ x) := fun T => by rw [← Category.assoc, hx, const_comp]
  refine ⟨fun H T' hT' => ?_, fun H T hT => ?_⟩
  · obtain ⟨T, hT, w⟩ := hT'.exists_push hφ
    refine (isColimitCocone_comp_iff_of_trivialFibration (F := c) hc (end_comp T')).1 ?_
    have := H T hT
    rw [Category.assoc] at this ⊢
    exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent w hx).2 this
  · obtain ⟨T', hT', w⟩ := hT.exists_lift hφ
    have := (isColimitCocone_comp_iff_of_trivialFibration (F := c) hc (end_comp T')).2 (H T' hT')
    rw [Category.assoc, w, ← Category.assoc] at this
    exact (congrArg (IsColimitCocone ((h ≫ c) ≫ T))
      (ConcreteCategory.congr_hom (NatTrans.congr_app w _) x)).mp this

end Checks.OperadicExtension
