import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Retarget

/-!
# Functors associated to edges in a relative nerve

Under the isomorphisms of the fibres with the values of the diagram, every functor associated to an
edge of the base is equivalent to the map of the diagram.

## Main results

* `InfinityCat.areEquivalentMaps_of_isAssociatedFunctor`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge (diagramBase downFunctor)
open Canon (MultiSimplex)

namespace InfinityCat

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The two ends of an arrow, as objects in the universe of the base. -/
abbrev ArrowEnds : Type u := InducedCategory (Fin 2) ULift.down.{u}

/-- The chain of a simplex of the interval. -/
def intervalChains : Δ[1] ⟶ nerve ArrowEnds.{u} where
  app m := ↾fun τ =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv τ)).toFunctor ⋙
      ({ obj := fun i => ⟨i⟩, map := fun f => InducedCategory.homMk f } : Fin 2 ⥤ ArrowEnds.{u})
  naturality _ _ _ := rfl

/-- The simplices of an edge of a nerve are its chain restricted. -/
theorem yonedaEquiv_symm_app_nerve {D : Type u} [Category.{0} D] (e : (nerve D) _⦋1⦌)
    {m : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{u}).obj m) :
    (yonedaEquiv.symm e).app m τ =
      (SimplexCategory.toCat.map (stdSimplex.objEquiv τ)).toFunctor ⋙
        (show ComposableArrows D 1 from e) :=
  rfl

/-- The arrow of an edge, on the two ends. -/
def edgeChain (e : (NDelta.{u} n) _⦋1⦌) : ArrowEnds.{u} ⥤ (MultiSimplex n)ᵒᵖ :=
  inducedFunctor _ ⋙ ((show ComposableArrows (DeltaN.{u} n)ᵒᵖ 1 from e) ⋙ (downFunctor.{u} n).op :
    ComposableArrows (MultiSimplex n)ᵒᵖ 1)

/-- The arrow of an edge as a transformation to its end. -/
def edgeTransform (e : (NDelta.{u} n) _⦋1⦌) :
    edgeChain e ⟶ (Functor.const _).obj ((edgeChain e).obj ⟨1⟩) where
  app i := (edgeChain e).map (InducedCategory.homMk (homOfLE (Fin.le_last i.down)))
  naturality i j f := by
    refine ((edgeChain e).map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact congrArg (edgeChain e).map (InducedCategory.hom_ext rfl)

/-- A cylinder over an edge has the arrow of the edge as its chains. -/
theorem base_eq_edgeChain {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ Canon.relativeNerve F)
    (e : (NDelta.{u} n) _⦋1⦌) (hb : h ≫ diagramBase F = snd _ _ ≫ yonedaEquiv.symm e)
    (m : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[1]).obj m) :
    (h.app m z).base = (snd K Δ[1] ≫ intervalChains).app m z ⋙ edgeChain e := by
  have h₁ : (diagramBase F).app m (h.app m z) = (yonedaEquiv.symm e).app m z.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hb m) z
  replace h₁ := h₁.trans (yonedaEquiv_symm_app_nerve e z.2)
  refine (congrArg (fun c : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
    c ⋙ (downFunctor.{u} n).op) h₁).trans ?_
  rfl

variable [∀ c, Quasicategory (F.obj c)] {J J' : MultiSimplex n} (f : J' ⟶ J)

/-- A functor associated to an edge is the map of the diagram up to equivalence. -/
theorem areEquivalentMaps_of_isAssociatedFunctor
    {T : (fibre (diagramBase F) (NDelta.pt.{u} J) : SSet.{u}) ⟶
      (fibre (diagramBase F) (NDelta.pt.{u} J') : SSet.{u})}
    (hT : IsAssociatedFunctor (diagramBase F) (nerve.edgeMk
      (show DeltaN.of.{u} J' ⟶ DeltaN.of.{u} J from f).op) T) :
    AreEquivalentMaps (T ≫ (fibreValueIso F J').hom) ((fibreValueIso F J).hom ≫ F.map f.op) := by
  obtain ⟨h, ⟨hb, hc⟩, h₀, h₁⟩ := hT
  let e : (NDelta.{u} n) _⦋1⦌ :=
    (nerve.edgeMk (show DeltaN.of.{u} J' ⟶ DeltaN.of.{u} J from f).op).edge
  let π : (fibre (diagramBase F) (NDelta.pt.{u} J) : SSet.{u}) ⊗ Δ[1] ⟶ nerve ArrowEnds.{u} :=
    snd _ _ ≫ intervalChains
  have hπ : ∀ m z, (h.app m z).base = π.app m z ⋙ edgeChain e := base_eq_edgeChain h e hb
  let ψ := pushNerve (edgeTransform e) π h hπ
  let H := Canon.RelativeNerve.valueMap ψ (op J') fun m z => rfl
  have e₀ : ι₀ ≫ H = (fibreValueIso F J).hom ≫ F.map f.op := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : h.app m (ι₀.app m x) = x.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) x
    have key : ∀ (t : Canon.RelativeNerve.Simplex F m.unop.len) (_ : t = x.1)
        (ht : t.base = (Functor.const _).obj (op J)) (a : t.base.obj (Fin.last _) ⟶ op J')
        (_ : a ≍ f.op),
        (F.map (𝟙 (op J'))).app m ((F.map a).app m (t.fibre (Fin.last _))) =
          (F.map f.op).app m ((fibreValueIso F J).hom.app m x) := by
      rintro t rfl ht a ha
      have ha' : ∀ {c : (MultiSimplex n)ᵒᵖ} (h : c = op J) (b : c ⟶ op J'),
          b ≍ f.op → b = eqToHom h ≫ f.op := by
        rintro _ rfl b hb'
        simp [eq_of_heq hb']
      rw [CategoryTheory.Functor.map_id, ha' (Functor.congr_obj ht (Fin.last _)) a ha, F.map_comp]
      rfl
    exact key _ hx (hπ m _) _ (Canon.RelativeNerve.eqToHom_comp_app_heq _ _ _)
  have e₁ : ι₁ ≫ H = T ≫ (fibreValueIso F J').hom := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : h.app m (ι₁.app m x) = (T.app m x).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x
    have key : ∀ (t : Canon.RelativeNerve.Simplex F m.unop.len) (_ : t = (T.app m x).1)
        (ht : t.base = (Functor.const _).obj (op J')) (a : t.base.obj (Fin.last _) ⟶ op J')
        (_ : a ≍ 𝟙 (op J')),
        (F.map (𝟙 (op J'))).app m ((F.map a).app m (t.fibre (Fin.last _))) =
          (fibreValueIso F J').hom.app m (T.app m x) := by
      rintro t rfl ht a ha
      have ha' : ∀ {c : (MultiSimplex n)ᵒᵖ} (h : c = op J') (b : c ⟶ op J'),
          b ≍ 𝟙 (op J') → b = eqToHom h := by
        rintro _ rfl b hb'
        exact eq_of_heq hb'
      rw [CategoryTheory.Functor.map_id, ha' (Functor.congr_obj ht (Fin.last _)) a ha]
      rfl
    exact key _ hx (hπ m _) _ ((Canon.RelativeNerve.eqToHom_comp_app_heq _ _ _).trans
      (heq_of_eq ((edgeChain e).map_id _)))
  refine AreEquivalentMaps.symm (AreEquivalentMaps.of_homotopy
    (Homotopy.ofCylinder H e₀ e₁) ((isInvertibleTransformation_iff_isInvertible _).1 fun x => ?_))
  rw [isInvertibleEdge_iff_isEquivalenceEdge]
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl ?_
  refine isEquivalenceEdge_mk'_app (isEquivalenceEdge_mk'_app
    ((isCoCartesianEdge_diagramBase_iff _).1 (hc x)) (F.map _)) (F.map _)

end InfinityCat
