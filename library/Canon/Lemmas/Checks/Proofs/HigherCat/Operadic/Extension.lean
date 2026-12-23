/-
Good relative tensor products are operadic left Kan extensions of bimodules.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.DeltaTensors
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.Nerve
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.ShiftRightAdjoint

/-!
# Good relative tensor products as operadic extensions

A pair of bimodules over a common algebra is an algebra over the cellular morphisms into `[2]`.  A
monoidal infinity-category has good relative tensor products exactly when every such pair extends
by operadic colimits to all morphisms into `[2]`, that is when its operadic left Kan extension
exists.  Then the algebras over the cellular morphisms into any `[n]` extend as well, and the
composite algebras are these extensions.

## Main results

* `Checks.OperadicExtension.exists_operadicExtension`
* `Checks.OperadicExtension.hasGoodRelativeTensorProducts_iff`
* `Checks.OperadicExtension.isComposite_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat.Bridge
open Canon (MultiSimplex)

namespace Checks.OperadicExtension

variable {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {I : Fin 1 → SimplexCategory}

/-- The start of the first side of a prism is that of the second side. -/
theorem ι₀_whiskerLeft_δ_two (K : SSet.{u}) : (ι₀ : K ⟶ _) ≫ K ◁ stdSimplex.δ (2 : Fin 3) =
    ι₀ ≫ K ◁ stdSimplex.δ (1 : Fin 3) := by
  rw [ι₀_whiskerLeft_δ, ι₀_whiskerLeft_δ]
  rfl

/-- The end of the first side of a prism is the start of the last side. -/
theorem ι₁_whiskerLeft_δ_two (K : SSet.{u}) : (ι₁ : K ⟶ _) ≫ K ◁ stdSimplex.δ (2 : Fin 3) =
    ι₀ ≫ K ◁ stdSimplex.δ (0 : Fin 3) := by
  rw [ι₀_whiskerLeft_δ, ι₁_whiskerLeft_δ]
  rfl

/-- If the value of an algebra at `ξ` is an operadic colimit, then so is every colimit of the
values, pushed forward, of an algebra that agrees with it on the cellular morphisms below `ξ`. -/
theorem IsOperadicAt.isOperadicColimit (hp : IsDeltaMonoidal 1 p) {M M' : NDelta.over.{u} I ⟶ C}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I} (H : IsOperadicAt p M' ξ)
    (hM : nerveMap (DeltaN.ActCell.toOver ξ).op ≫ M = nerveMap (DeltaN.ActCell.toOver ξ).op ≫ M')
    {G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C}
    {h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    (h₁ : (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M)
    (h₂ : IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G))
    (h₀ : (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying 1 p).ι) (hx : IsColimitCocone h x) :
    IsOperadicColimit p h x := by
  obtain ⟨G', h', x', h₁', h₂', h₀', hx'⟩ := H
  have := hp.isCoCartesianFibration.1
  refine hx'.of_areNaturallyEquivalent hx
    (FoundationalLemmas.exists_invertibleTransformation_of_isActivePushforward hp h₂' h₂ ?_ ?_ ?_)
  · rw [reassoc_of% ι₀_whiskerLeft_δ_two, reassoc_of% ι₀_whiskerLeft_δ_two, h₁, h₁',
      ι₀_nerveCocone_assoc, ι₀_nerveCocone_assoc, hM]
  · rw [reassoc_of% ι₁_whiskerLeft_δ_two, h₀', Category.assoc]
  · rw [reassoc_of% ι₁_whiskerLeft_δ_two, h₀, Category.assoc]

/-- Along a trivial fibration operadic values correspond. -/
theorem isOperadicAt_comp_iff {φ : C' ⟶ C} (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (hp : IsDeltaMonoidal 1 p) {M : NDelta.over.{u} I ⟶ C'}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I} :
    IsOperadicAt (φ ≫ p) M ξ ↔ IsOperadicAt p (M ≫ φ) ξ := by
  have := hp.isCoCartesianFibration.1
  have down : ∀ {G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C'}
      {h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying 1 (φ ≫ p) : SSet.{u})},
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M →
      IsActivePushforward (φ ≫ p) ((_ ◁ stdSimplex.δ 2) ≫ G) →
      (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying 1 (φ ≫ p)).ι →
      (_ ◁ stdSimplex.δ 1) ≫ G ≫ φ = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ≫ φ ∧
        IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G ≫ φ) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G ≫ φ = (h ≫ fibreComp φ p _) ≫ (deltaUnderlying 1 p).ι := by
    intro G h h₁ h₂ h₀
    refine ⟨by rw [reassoc_of% h₁], ?_, by rw [reassoc_of% h₀, Category.assoc]; rfl⟩
    rw [← Category.assoc]
    exact (isActivePushforward_comp_iff_of_rlp hφ p _).1 h₂
  constructor
  · rintro ⟨G, h, x, h₁, h₂, h₀, hx⟩
    obtain ⟨e₁, e₂, e₀⟩ := down h₁ h₂ h₀
    exact ⟨_, _, _, e₁, e₂, e₀, (isOperadicColimit_comp_iff hφ hx.isColimitCocone.1).2 hx⟩
  · intro H
    obtain ⟨G, h, x, h₁, h₂, h₀, hx⟩ := (DeltaAlg.exists_composite_comp_iff_of_rlp hφ p I M ξ).2 (by
      obtain ⟨G, h, x, h₁, h₂, h₀, hx⟩ := H
      exact ⟨G, h, x, h₁, h₂, h₀, hx.isColimitCocone⟩)
    obtain ⟨e₁, e₂, e₀⟩ := down h₁ h₂ h₀
    refine ⟨G, h, x, h₁, h₂, h₀, (isOperadicColimit_comp_iff hφ hx.1).1 ?_⟩
    exact H.isOperadicColimit hp rfl e₁ e₂ e₀
      ((isColimitCocone_comp_iff_of_trivialFibration (rlp_fibreComp hφ p _) hx.1).2 hx)

/-- The only direction of the base for one tensor product is the base itself. -/
theorem lineThrough_eq_id (i : Fin 1) : MultiSimplex.lineThrough i = 𝟭 (MultiSimplex 1) := by
  have key : ∀ j : Fin 1, (if j = i then 𝟭 SimplexCategory else (Functor.const _).obj ⦋1⦌) =
      𝟭 SimplexCategory := fun j => if_pos (Subsingleton.elim j i)
  rw [MultiSimplex.lineThrough, funext key]
  refine CategoryTheory.Functor.hext (fun X => funext fun j => congrArg X (Subsingleton.elim 0 j))
    fun X Y f => Function.hfunext rfl fun j _ h => ?_
  obtain rfl := eq_of_heq h
  obtain rfl := Subsingleton.elim 0 j
  rfl

/-- Operadic extensions of algebras over the cellular morphisms lie over those in a relative nerve
joined with the infinity-category by a span of trivial fibrations. -/
theorem exists_operadicExtension_of_span (D : Canon.EnMonoidalQuasicategory.{u} 1) {E : SSet.{u}}
    {φ : E ⟶ C} {ψ : E ⟶ Canon.relativeNerve D.diagram}
    (hbase : φ ≫ p = ψ ≫ diagramBase D.diagram)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) (hp : HasGoodRelativeTensorProducts p)
    (A : NDelta.cellOver.{u} I ⟶ C) (hA : IsDeltaAlg (NDelta.cellOverProj I) p A) :
    ∃ M : NDelta.over.{u} I ⟶ C, nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧
      IsDeltaAlg (NDelta.overProj I) p M ∧ ∀ ξ, IsOperadicAt p M ξ := by
  have hgood : HasGoodRelativeTensorProducts (diagramBase D.diagram) := by
    rw [← hasGoodRelativeTensorProducts_comp_iff_of_rlp tψ, ← hbase,
      hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ]
    exact hp
  have hD : Canon.HasGoodEnRelativeTensorProducts D := fun i => by
    rw [lineThrough_eq_id i]
    exact hasBarColimits_of_hasGoodRelativeTensorProducts D hgood
  obtain ⟨A', rfl⟩ := exists_hom_of_rlp tφ A
  rw [← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ] at hA
  obtain ⟨M, hM, halg, hop⟩ := exists_operadicExtension_relativeNerve hD (A' ≫ ψ) hA
  have : Mono (nerveMap (DeltaN.cellular.{u} I).ι.op) := mono_nerveMap_of_faithful _ fun X Y h =>
    congrArg op (ObjectProperty.FullSubcategory.ext (congrArg unop h))
  obtain ⟨M', hM', rfl⟩ := exists_lift_of_rlp_mono tψ (nerveMap (DeltaN.cellular.{u} I).ι.op)
    A' M hM.symm
  refine ⟨M' ≫ φ, by rw [← Category.assoc, hM'], ?_, fun ξ => ?_⟩
  · rw [← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ]
    exact halg
  · rw [← isOperadicAt_comp_iff tφ hp.1, hbase, isOperadicAt_comp_iff tψ hgood.1]
    exact hop ξ

/-- **Operadic extensions exist.** In a monoidal infinity-category with good relative tensor
products every algebra over the cellular morphisms into `I` extends to an algebra over all
morphisms into `I` whose values are operadic colimits. -/
theorem exists_operadicExtension (hp : HasGoodRelativeTensorProducts p)
    (A : NDelta.cellOver.{u} I ⟶ C) (hA : IsDeltaAlg (NDelta.cellOverProj I) p A) :
    ∃ M : NDelta.over.{u} I ⟶ C, nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧
      IsDeltaAlg (NDelta.overProj I) p M ∧ ∀ ξ, IsOperadicAt p M ξ := by
  obtain ⟨E, φ, ψ, hbase, tφ, tψ⟩ :=
    Rectification.exists_straighten_span hp.1.isCoCartesianFibration
  exact exists_operadicExtension_of_span (Rectification.enMonoidal hp.1)
    (hbase.trans (comp_reindexIso_inv_diagramBase _ ψ).symm) tφ (rlp_comp_reindexIso_inv _ tψ)
    hp A hA

/-- The active morphism from `[1]` to `[2]`. -/
abbrev longMorphism : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two :=
  MultiSimplex.longEdge

/-- The two-sided bar construction, into the factorisations of the long edge of `[2]`. -/
def barCells : NDelta.{u} 1 ⟶ nerve (DeltaN.ActCell longMorphism.{u})ᵒᵖ :=
  barChains ≫ (DeltaN.ActCell.nerveIso longMorphism).inv

/-- The cellular morphisms into `[2]` of the two-sided bar construction. -/
theorem barCells_toOver : barCells.{u} ≫ nerveMap (DeltaN.ActCell.toOver longMorphism).op =
    NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The two-sided bar construction restricts colimit cocones to colimit cocones. -/
theorem isColimitCocone_barCells {X : SSet.{u}} [Quasicategory X]
    {h : nerve (DeltaN.ActCell longMorphism.{u})ᵒᵖ ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : IsColimitCocone h x) : IsColimitCocone (barCells ▷ Δ[1] ≫ h) x := by
  let i := (DeltaN.ActCell.nerveIso longMorphism.{u}).inv
  rw [isColimitCocone_iff_isColimitCylinder] at hx ⊢
  have h₁ : ι₁ ≫ i ▷ Δ[1] ≫ h = SSet.const x := by
    rw [ι₁_comp_assoc, hx.ι₁_eq_const, SSet.comp_const]
  rw [barCells, comp_whiskerRight, Category.assoc]
  exact (isColimitCylinder_barChains_iff h₁).2
    ((IsColimitCylinder.precomp_iff_rightAnodyne hx.ι₁_eq_const i (rightAnodyne.of_isIso i)).2 hx)

/-- The two-sided bar construction restricts operadic colimits to operadic colimits. -/
theorem IsOperadicColimit.barCells [InnerFibration p]
    {h : nerve (DeltaN.ActCell longMorphism.{u})ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsOperadicColimit p h x) :
    IsOperadicColimit p (barCells ▷ Δ[1] ≫ h) x := fun T hT => by
  rw [Category.assoc]
  exact isColimitCocone_barCells (hx T hT)

/-- If every pair of bimodules over a common algebra has a value over the long edge of `[2]` that is
an operadic colimit, then relative tensor products are good. -/
theorem hasGoodRelativeTensorProducts_of_operadicExtension (hp : IsDeltaMonoidal 1 p)
    (H : ∀ A : NDelta.cellOver.{u} DeltaN.two ⟶ C,
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A → ∃ M : NDelta.over.{u} DeltaN.two ⟶ C,
        nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫ M = A ∧
          IsOperadicAt p M longMorphism.{u}) : HasGoodRelativeTensorProducts p := by
  have := hp.isCoCartesianFibration.1
  refine ⟨hp, fun A d G hA hG h₀ h₁ => ?_⟩
  obtain ⟨M, rfl, G', h, x, e₁, e₂, e₀, hx⟩ := H A hA
  have e : AreNaturallyEquivalent (ι₀ ≫ barCells ▷ Δ[1] ≫ h) d :=
    FoundationalLemmas.exists_invertibleTransformation_of_isActivePushforward hp
      (G := barCells ▷ Δ[1] ≫ (_ ◁ stdSimplex.δ 2) ≫ G') (fun k => by
        rw [← Category.assoc (lift _ _), lift_whiskerRight, const_comp]
        exact e₂ _) hG (by
        rw [ι₀_comp_assoc, reassoc_of% ι₀_whiskerLeft_δ_two, e₁, ι₀_nerveCocone_assoc,
          reassoc_of% barCells_toOver, h₀]) (by
        rw [ι₁_comp_assoc, reassoc_of% ι₁_whiskerLeft_δ_two, e₀, ι₀_comp_assoc, Category.assoc,
          Category.assoc]) h₁
  refine ⟨?_, fun h' x' y T e' hx' hT => ?_⟩
  · obtain ⟨k, z, hk, hz⟩ := exists_isColimitCylinder_congr e.areEquivalentMaps rfl
      (isColimitCocone_iff_isColimitCylinder.1 hx.barCells.isColimitCocone)
    exact ⟨k, z, hk, isColimitCocone_iff_isColimitCylinder.2 hz⟩
  · refine hx.barCells.of_areNaturallyEquivalent hx' (by rwa [e']) T ?_
    exact hT.elim (.right y .id) (.left y .id)

/-- **Good relative tensor products.** A monoidal infinity-category has good relative tensor
products exactly when every pair of bimodules over a common algebra extends, as an algebra over the
morphisms into `[2]`, by operadic colimits. -/
theorem hasGoodRelativeTensorProducts_iff (hp : IsDeltaMonoidal 1 p) :
    HasGoodRelativeTensorProducts p ↔ ∀ A : NDelta.cellOver.{u} DeltaN.two ⟶ C,
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A → ∃ M : NDelta.over.{u} DeltaN.two ⟶ C,
        nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫ M = A ∧
          IsDeltaAlg (NDelta.overProj DeltaN.two) p M ∧ ∀ ξ, IsOperadicAt p M ξ :=
  ⟨fun h A hA => exists_operadicExtension h A hA,
    fun H => hasGoodRelativeTensorProducts_of_operadicExtension hp fun A hA =>
      (H A hA).imp fun _ h => ⟨h.1, h.2.2 _⟩⟩

/-- The only axis of the base for one tensor product is the base itself. -/
theorem incl_eq_id (k : Fin 1) : NDelta.incl.{u} k = 𝟙 (NDelta.{u} 1) := by
  obtain rfl := Subsingleton.elim 0 k
  have e : DeltaN.incl.{u} (0 : Fin 1) = 𝟭 _ := by
    refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f =>
      Function.hfunext rfl fun j _ h => ?_
    · exact congrArg DeltaN.of (funext fun j => by obtain rfl := Subsingleton.elim 0 j; rfl)
    · obtain rfl := eq_of_heq h
      obtain rfl := Subsingleton.elim 0 j
      rfl
  rw [NDelta.incl, e]
  rfl

/-- The only underlying monoidal infinity-category of a monoidal infinity-category is itself. -/
theorem forall_isUnderlyingMonoidal_iff (hp : IsDeltaMonoidal 1 p) :
    (∀ (k : Fin 1) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) ↔
        HasGoodRelativeTensorProducts p := by
  refine ⟨fun h => h 0 C p ⟨hp, 𝟙 C, ?_⟩, fun h k D r ⟨_, t, ht⟩ => ?_⟩
  · rw [incl_eq_id]
    exact IsPullback.of_horiz_isIso ⟨rfl⟩
  · rw [incl_eq_id] at ht
    have := ht.isIso_fst_of_isIso
    rw [← Category.comp_id r, ← ht.w, hasGoodRelativeTensorProducts_comp_iff_of_rlp
      (MorphismProperty.rlp_of_isIso _ t)]
    exact h

/-- **Composite algebras.** For a monoidal infinity-category the composite algebras are those whose
values are operadic colimits of their values at the cellular morphisms. -/
theorem isComposite_iff {M : NDelta.over.{u} I ⟶ C} : DeltaAlg.IsComposite p I M ↔
    HasGoodRelativeTensorProducts p ∧ IsDeltaAlg (NDelta.overProj I) p M ∧
      ∀ ξ, IsOperadicAt p M ξ := by
  refine ⟨fun ⟨hp, hgood, hM, h⟩ => ?_, fun ⟨hp, hM, h⟩ =>
    ⟨hp.1, (forall_isUnderlyingMonoidal_iff hp.1).2 hp, hM, fun ξ => ?_⟩⟩
  · have hgood := (forall_isUnderlyingMonoidal_iff hp).1 hgood
    obtain ⟨M', hM', -, h'⟩ := exists_operadicExtension hgood
      (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M) (isDeltaAlg_cellular hM)
    refine ⟨hgood, hM, fun ξ => ?_⟩
    obtain ⟨G, k, x, h₁, h₂, h₀, hx⟩ := h ξ
    refine ⟨G, k, x, h₁, h₂, h₀, (h' ξ).isOperadicColimit hp ?_ h₁ h₂ h₀ hx⟩
    have e : nerveMap (DeltaN.ActCell.toOver ξ).op = nerveMap ((DeltaN.cellular.{u} I).lift
        (DeltaN.ActCell.toOver ξ) fun a => a.2.2.1).op ≫ nerveMap (DeltaN.cellular.{u} I).ι.op :=
      rfl
    rw [e, Category.assoc, Category.assoc, hM']
  · obtain ⟨G, h, x, h₁, h₂, h₀, hx⟩ := h ξ
    exact ⟨G, h, x, h₁, h₂, h₀, hx.isColimitCocone⟩

end Checks.OperadicExtension
