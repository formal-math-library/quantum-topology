import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.AdjunctionMap
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.VerticalPrisms
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CompletePower

/-!
# Powers of adjunctions by simplicial sets

Homotopies pass to powers by simplicial sets, so adjunctions of complete Segal spaces pass to
powers by simplices: a power by a simplex is complete, and an edge of it is invertible when its
edges at all vertices are.

## Main definitions

* `HigherFusion.SegalAdjunction.id`
* `HigherFusion.SegalAdjunction.power`
* `HigherFusion.AdjunctionMap.power`, `HigherFusion.AdjunctionMap.atVertex`

## Main results

* `HigherFusion.isCompleteSegalSpace_power`
* `HigherFusion.isInvertibleEdge_power`
* `HigherFusion.SegalAdjunction.mem_universalClasses_power`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.Subcomplex (range)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

variable {X X' Y Y' : SimplicialSpace.{0}} {P P' D D' : SSet.{0}}

/-- Evaluation of a power at a vertex of the exponent. -/
noncomputable def powerPoint (p : P _⦋0⦌) (X : SimplicialSpace.{0}) : X.power P ⟶ X :=
  pointSection (X.power P) p ≫ (β_ _ _).hom ≫ (ihom.ev (discreteSpace P)).app X

theorem pointSection_naturality (f : X ⟶ Y) (p : P _⦋0⦌) :
    f ≫ pointSection Y p = pointSection X p ≫ f ▷ discreteSpace P :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ rfl)

theorem comp_powerPoint {Z : SimplicialSpace.{0}} (ψ : Z ⟶ X.power P) (p : P _⦋0⦌) :
    ψ ≫ powerPoint p X = (pointSection Z p ≫ (β_ _ _).hom) ≫ uncurry ψ := by
  rw [powerPoint, ← Category.assoc ψ, pointSection_naturality, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq, ← Category.assoc]

/-- The two evaluations of a power at a vertex agree. -/
theorem powerEval_eq (p : P _⦋0⦌) (X : SimplicialSpace.{0}) :
    powerEval (SSet.yonedaEquiv.symm p) X = powerPoint p X := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  obtain ⟨a⟩ := a
  rw [← cancel_epi (evalStd a (X.power P)).hom]
  have e : (evalStd a (X.power P)).hom ≫ (powerPoint p X).app (op a) =
      mapSpace.postcomp _ (powerPoint p X) ≫ (evalStd a X).hom := rfl
  rw [e]
  change _ ≫ powerEvalApp _ _ _ = _
  rw [powerEvalApp, Iso.hom_inv_id_assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
  symm
  refine (comp_powerPoint φ p).trans ?_
  change _ = Functor.whiskerRight (discreteSpaceMap (sectionAt (SSet.yonedaEquiv.symm p) a)) _ ≫
    Functor.whiskerRight (discreteTensorIso P _).inv _ ≫
      (mapSpace.tensorAssocIso _ _ _).hom ≫ uncurry φ
  rw [← Category.assoc (Functor.whiskerRight _ _), ← Category.assoc]
  refine congrArg (· ≫ uncurry φ) (NatTrans.ext (funext fun b ↦ SSet.hom_ext fun m ↦ ?_))
  ext ⟨x, y⟩
  rfl

/-- Evaluation at a vertex is natural. -/
@[reassoc]
theorem map_powerPoint (f : X ⟶ Y) (p : P _⦋0⦌) :
    (ihom (discreteSpace P)).map f ≫ powerPoint p Y = powerPoint p X ≫ f := by
  rw [comp_powerPoint, powerPoint, Category.assoc, Category.assoc, Category.assoc, uncurry_eq]
  exact congrArg (fun t ↦ pointSection _ p ≫ (β_ _ _).hom ≫ t) ((ihom.ev _).naturality f)

/-- The map out of the product with a discrete space, on powers. -/
noncomputable def powerCylinder (P : SSet.{0}) (v : X ⊗ discreteSpace D ⟶ Y) :
    X.power P ⊗ discreteSpace D ⟶ Y.power P :=
  curry ((α_ _ _ _).inv ≫ (ihom.ev (discreteSpace P)).app X ▷ discreteSpace D ≫ v)

theorem powerCylinder_comp (v : X ⊗ discreteSpace D ⟶ Y) (g : Y ⟶ Y') :
    powerCylinder P (v ≫ g) = powerCylinder P v ≫ (ihom (discreteSpace P)).map g := by
  rw [powerCylinder, powerCylinder, ← curry_natural_right]
  simp only [Category.assoc]

theorem powerCylinder_whiskerRight (f : X' ⟶ X) (v : X ⊗ discreteSpace D ⟶ Y) :
    powerCylinder P (f ▷ discreteSpace D ≫ v) =
      (ihom (discreteSpace P)).map f ▷ discreteSpace D ≫ powerCylinder P v := by
  rw [powerCylinder, powerCylinder, ← curry_natural_left]
  refine congrArg curry ?_
  rw [associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun t ↦ (α_ _ _ _).inv ≫ t ▷ discreteSpace D ≫ v)
    ((ihom.ev _).naturality f).symm

theorem powerCylinder_whiskerLeft (c : D' ⟶ D) (v : X ⊗ discreteSpace D ⟶ Y) :
    powerCylinder P (X ◁ discreteSpaceMap c ≫ v) =
      X.power P ◁ discreteSpaceMap c ≫ powerCylinder P v := by
  rw [powerCylinder, powerCylinder, ← curry_natural_left]
  refine congrArg curry ?_
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rfl

theorem pointSection_powerCylinder (q : D _⦋0⦌) (v : X ⊗ discreteSpace D ⟶ Y) :
    pointSection (X.power P) q ≫ powerCylinder P v =
      (ihom (discreteSpace P)).map (pointSection X q ≫ v) := by
  refine uncurry_injective ?_
  rw [powerCylinder, uncurry_natural_left, uncurry_curry, uncurry_eq]
  refine Eq.trans ?_ ((ihom.ev _).naturality _).symm
  rw [← Category.assoc, ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ v) (?_ : _ = (ihom.ev _).app X ≫ pointSection X q))
    (Category.assoc _ _ _)
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
  ext ⟨x, y⟩
  rfl

@[reassoc]
theorem powerCylinder_powerPoint (p : P _⦋0⦌) (v : X ⊗ discreteSpace D ⟶ Y) :
    powerCylinder P v ≫ powerPoint p Y = powerPoint p X ▷ discreteSpace D ≫ v := by
  rw [comp_powerPoint, powerCylinder, uncurry_curry, powerPoint]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  simp only [← Category.assoc]
  refine congrArg (fun t ↦ (t ≫ _) ≫ v) (NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_))
  ext ⟨x, y⟩
  rfl

/-- A power of a complete Segal space by a simplex is complete. -/
theorem isCompleteSegalSpace_power (hX : X.IsCompleteSegalSpace) (hF : X.IsDiscretelyFibrant)
    (m : ℕ) : (X.power (Δ[m] : SSet.{0})).IsCompleteSegalSpace :=
  have hS := hF.isSegalSpace_power hX.toIsSegalSpace (Δ[m] : SSet.{0})
  ⟨hS, ((hF.power _).isWeakEquivalence_toInvertibleEdges_iff hS).2
    (((hF.power _).restrictionEquivalences_iff _).1
      ((restrictionEquivalences_power_iff _).2 (hF.restrictionEquivalences_vertex_tensor hX m)))⟩

/-- An edge of a power as a prism. -/
noncomputable def powerPrism (P : SSet.{0}) (X : SimplicialSpace.{0}) :
    X.power P _⦋1⦌ ≅ mapSpace (discreteSpace ((Δ[1] : SSet.{0}) ⊗ P)) X :=
  (evalStd ⦋1⦌ (X.power P)).symm ≪≫ powerIso P _ X ≪≫
    mapSpace.isoOfIso (Functor.isoWhiskerRight (β_ P (Δ[1] : SSet.{0})) _) X

/-- The edges of the prism of an edge are its values at the vertices. -/
theorem powerPrism_edge (x : P _⦋0⦌) :
    (powerPrism P X).hom ≫ Prism.edge X x = (powerPoint x X).app (op ⦋1⦌) := by
  rw [← powerEval_eq, powerPrism, Prism.edge]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, mapSpace.isoOfIso_hom]
  rw [← reassoc_of% mapSpace.precomp_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ mapSpace.precomp t X ≫ _) ?_
  refine ((Functor.whiskerRight_comp _ _ _).symm).trans (congrArg discreteSpaceMap ?_)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp [Prism.edgeAt])
    (by simp [Prism.edgeAt])

/-- Degenerate edges are degenerate prisms. -/
theorem precomp_snd_powerPrism :
    ∃ z : mapSpace (discreteSpace P) X ⟶ X.power P _⦋0⦌,
      z ≫ (X.power P).σ (0 : Fin 1) ≫ (powerPrism P X).hom =
        mapSpace.precomp (discreteSpaceMap (snd (Δ[1] : SSet.{0}) P)) X := by
  let T : SimplexCategory → SSet.{0} := fun a ↦ SSet.stdSimplex.obj a
  refine ⟨mapSpace.precomp (discreteSpaceMap (fst P (T ⦋0⦌))) X ≫
    (powerIso P (T ⦋0⦌) X).inv ≫ (evalStd ⦋0⦌ (X.power P)).hom, ?_⟩
  rw [powerPrism]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, mapSpace.isoOfIso_hom]
  have h : (evalStd ⦋0⦌ (X.power P)).hom ≫ (X.power P).σ (0 : Fin 1) =
      mapSpace.precomp (discreteSpaceMap (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))))
        (X.power P) ≫ (evalStd ⦋1⦌ (X.power P)).hom :=
    (evalStd_naturality (SimplexCategory.σ (0 : Fin 1)) (X.power P)).symm
  rw [reassoc_of% h, Iso.hom_inv_id_assoc, reassoc_of% powerIso_precomp, Iso.inv_hom_id_assoc,
    ← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  refine congrArg (fun t ↦ mapSpace.precomp t X) ?_
  rw [Category.assoc]
  change discreteSpaceMap (β_ P (Δ[1] : SSet.{0})).inv ≫ discreteSpaceMap _ ≫ discreteSpaceMap _ = _
  rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
  exact congrArg discreteSpaceMap (by simp [T])

/-- When vertically invertible prisms are degenerate, edges of the power invertible at the
vertices are invertible. -/
theorem isInvertibleEdge_power_of_degenerate
    (hP : Canon.IsWeakEquivalence (Prism.degenerate X P))
    (e : ((X.power P) _⦋1⦌) _⦋0⦌)
    (he : ∀ p, X.IsInvertibleEdge (((powerPoint p X).app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    (X.power P).IsInvertibleEdge e := by
  let φ := (powerPrism P X).hom.app (op ⦋0⦌) e
  have hφ : SSet.π₀.mk φ ∈ Prism.verticalClasses X P := fun x ↦ by
    refine ⟨_, ?_, he x⟩
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (powerPrism_edge x) (op ⦋0⦌)) e).symm
  obtain ⟨v, hv⟩ : ∃ v : (Prism.vertical X P) _⦋0⦌,
      (Prism.verticalι X P).app _ v = φ :=
    ⟨⟨φ, fun i ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop i) (𝟙 _), op_id]
      rw [Functor.map_id_apply]
      exact hφ⟩, rfl⟩
  obtain ⟨c, hc⟩ := hP.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨ψ, rfl⟩ := c.mk_surjective
  obtain ⟨z, hz⟩ := precomp_snd_powerPrism (P := P) (X := X)
  refine (SimplicialSpace.isInvertibleEdge_σ _ (z.app _ ψ)).of_π₀_eq ?_
  refine (Canon.IsWeakEquivalence.of_isIso (powerPrism P X).hom).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (Prism.verticalι X P)) hc).trans
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hv)))
  rw [← SSet.mapπ₀_comp_apply, Prism.degenerate_ι, SSet.mapπ₀_mk]
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) ψ
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at this
  exact congrArg SSet.π₀.mk this

/-- **Invertible edges of powers.** An edge of a power by a simplex is invertible when its values
at the vertices are. -/
theorem isInvertibleEdge_power (hX : X.IsCompleteSegalSpace) (hF : X.IsDiscretelyFibrant)
    {m : ℕ} (e : ((X.power (Δ[m] : SSet.{0})) _⦋1⦌) _⦋0⦌)
    (he : ∀ p, X.IsInvertibleEdge (((powerPoint p X).app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    (X.power (Δ[m] : SSet.{0})).IsInvertibleEdge e :=
  isInvertibleEdge_power_of_degenerate (Prism.isWeakEquivalence_degenerate hF hX m) e he

namespace SegalAdjunction

/-- The identity adjunction. -/
noncomputable def id (X : SimplicialSpace.{0}) : SegalAdjunction X X where
  left := 𝟙 X
  right := 𝟙 X
  unit := fst _ _
  unit_src := by ext; rfl
  unit_tgt := by ext; rfl
  counit := fst _ _
  counit_src := by ext; rfl
  counit_tgt := by ext; rfl
  triangle₁ := fst _ _
  triangle₁_first := by simp
  triangle₁_second := by simp
  triangle₁_isInvertible x := by
    rw [CartesianMonoidalCategory.whiskerLeft_fst]
    exact (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (X.map η.op).app _ x)
      (Subsingleton.elim _ (SimplexCategory.σ 0))).symm ▸ SimplicialSpace.isInvertibleEdge_σ _ x
  triangle₂ := fst _ _
  triangle₂_first := by simp
  triangle₂_second := by simp
  triangle₂_isInvertible x := by
    rw [CartesianMonoidalCategory.whiskerLeft_fst]
    exact (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (X.map η.op).app _ x)
      (Subsingleton.elim _ (SimplexCategory.σ 0))).symm ▸ SimplicialSpace.isInvertibleEdge_σ _ x

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁)
  (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

/-- The value at a vertex of the simplices of a power of a homotopy. -/
theorem cylinderSimplex_powerCylinder {a : ℕ} {v : X ⊗ discreteSpace Δ[a] ⟶ Y} (p : P _⦋0⦌)
    (φ : ((X.power P) _⦋0⦌) _⦋0⦌) :
    ((powerPoint p Y).app (op ⦋a⦌)).app (op ⦋0⦌)
        ((cylinderSimplex (powerCylinder P v)).app (op ⦋0⦌) φ) =
      (cylinderSimplex v).app (op ⦋0⦌) (((powerPoint p X).app (op ⦋0⦌)).app (op ⦋0⦌) φ) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← cylinderSimplex_comp,
    powerCylinder_powerPoint, cylinderSimplex_whiskerRight]

/-- The adjunction of the powers by a simplex. -/
noncomputable def power (m : ℕ) :
    SegalAdjunction (C₀.power (Δ[m] : SSet.{0})) (C₁.power (Δ[m] : SSet.{0})) where
  left := (ihom _).map A.left
  right := (ihom _).map A.right
  unit := powerCylinder _ A.unit
  unit_src := by rw [pointSection_powerCylinder, A.unit_src, CategoryTheory.Functor.map_id]
  unit_tgt := by rw [pointSection_powerCylinder, A.unit_tgt, Functor.map_comp]
  counit := powerCylinder _ A.counit
  counit_src := by rw [pointSection_powerCylinder, A.counit_src, Functor.map_comp]
  counit_tgt := by rw [pointSection_powerCylinder, A.counit_tgt, CategoryTheory.Functor.map_id]
  triangle₁ := powerCylinder _ A.triangle₁
  triangle₁_first := by
    rw [← powerCylinder_whiskerLeft, A.triangle₁_first, powerCylinder_comp]
  triangle₁_second := by
    rw [← powerCylinder_whiskerLeft, A.triangle₁_second, powerCylinder_whiskerRight]
  triangle₁_isInvertible φ := isInvertibleEdge_power h₁ hF₁ _ fun p ↦ by
    rw [← powerCylinder_whiskerLeft, cylinderSimplex_powerCylinder]
    exact A.triangle₁_isInvertible _
  triangle₂ := powerCylinder _ A.triangle₂
  triangle₂_first := by
    rw [← powerCylinder_whiskerLeft, A.triangle₂_first, powerCylinder_whiskerRight]
  triangle₂_second := by
    rw [← powerCylinder_whiskerLeft, A.triangle₂_second, powerCylinder_comp]
  triangle₂_isInvertible φ := isInvertibleEdge_power h₀ hF₀ _ fun p ↦ by
    rw [← powerCylinder_whiskerLeft, cylinderSimplex_powerCylinder]
    exact A.triangle₂_isInvertible _

/-- Evaluation at a vertex is a map of adjunctions. -/
noncomputable def atVertex (m : ℕ) (p : (Δ[m] : SSet.{0}) _⦋0⦌) :
    AdjunctionMap (A.power h₀ h₁ hF₀ hF₁ m) A where
  app₀ := powerPoint p C₀
  app₁ := powerPoint p C₁
  left_comm := map_powerPoint A.left p
  right_comm := map_powerPoint A.right p
  unit_comm := powerCylinder_powerPoint p A.unit

/-- An arrow in the powers is universal when its values at the vertices are. -/
theorem mem_universalClasses_power {m : ℕ}
    {c : SSet.π₀ (A.power h₀ h₁ hF₀ hF₁ m).arrows}
    (h : ∀ p, SSet.mapπ₀ (A.atVertex h₀ h₁ hF₀ hF₁ m p).arrowsMap c ∈ A.universalClasses) :
    c ∈ (A.power h₀ h₁ hF₀ hF₁ m).universalClasses := by
  have hp := isCompleteSegalSpace_power h₀ hF₀ m
  obtain ⟨q, rfl⟩ := (mapπ₀_bijective_of_rlp _
    ((A.power h₀ h₁ hF₀ hF₁ m).rlp_transposes hp (hF₀.power _))).2 c
  obtain ⟨q, rfl⟩ := q.mk_surjective
  rw [SSet.mapπ₀_mk, π₀_mk_mem_universalClasses_iff _ hp (hF₀.power _)]
  refine isInvertibleEdge_power h₀ hF₀ _ fun p ↦ ?_
  let g := A.atVertex h₀ h₁ hF₀ hF₁ m p
  have hg := h p
  rw [← SSet.mapπ₀_comp_apply, ← show g.transposesMap ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ g.arrowsMap from pullback.lift_fst _ _ _, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk, π₀_mk_mem_universalClasses_iff _ h₀ hF₀] at hg
  have e : g.transposesMap ≫ A.transposeLong =
      (A.power h₀ h₁ hF₀ hF₁ m).transposeLong ≫ g.app₀.app (op ⦋1⦌) := by
    rw [AdjunctionMap.transposesMap, SegalAdjunction.transposeLong, SegalAdjunction.transposeLong,
      pullback.lift_snd_assoc, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (g.app₀.naturality (SimplexCategory.δ (1 : Fin 3)).op).symm
  have := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) q
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at this
  exact this ▸ hg

end SegalAdjunction

namespace AdjunctionMap

variable {C₀ C₁ D₀ D₁ : SimplicialSpace.{0}} {A : SegalAdjunction C₀ C₁}
  {A' : SegalAdjunction D₀ D₁} (g : AdjunctionMap A A')

/-- Restriction of powers along a map of exponents is natural in homotopies. -/
theorem powerCylinder_pre (c : P' ⟶ P) {f : X ⟶ X'} {g : Y ⟶ Y'}
    {v : X ⊗ discreteSpace D ⟶ Y} {v' : X' ⊗ discreteSpace D ⟶ Y'}
    (e : v ≫ g = f ▷ discreteSpace D ≫ v') :
    powerCylinder P v ≫ (ihom (discreteSpace P)).map g ≫
        (MonoidalClosed.pre (discreteSpaceMap c)).app Y' =
      ((ihom (discreteSpace P)).map f ≫ (MonoidalClosed.pre (discreteSpaceMap c)).app X') ▷
        discreteSpace D ≫ powerCylinder P' v' := by
  rw [← Category.assoc, ← powerCylinder_comp, e, powerCylinder_whiskerRight, 
    MonoidalCategory.comp_whiskerRight,
    Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (uncurry_injective ?_)
  rw [powerCylinder, powerCylinder, uncurry_pre_app, uncurry_curry, uncurry_natural_left,
    uncurry_curry, associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  refine congrArg (fun t ↦ (α_ _ _ _).inv ≫ t ▷ discreteSpace D ≫ v') ?_
  rw [← uncurry_eq, uncurry_pre]

variable (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)
  (k₀ : D₀.IsCompleteSegalSpace) (k₁ : D₁.IsCompleteSegalSpace)
  (kF₀ : D₀.IsDiscretelyFibrant) (kF₁ : D₁.IsDiscretelyFibrant)

/-- The map of powers given by a map of adjunctions and a map of simplices. -/
noncomputable def power {m' m : ℕ} (c : (Δ[m'] : SSet.{0}) ⟶ Δ[m]) :
    AdjunctionMap (A.power h₀ h₁ hF₀ hF₁ m) (A'.power k₀ k₁ kF₀ kF₁ m') where
  app₀ := (ihom _).map g.app₀ ≫ (MonoidalClosed.pre (discreteSpaceMap c)).app D₀
  app₁ := (ihom _).map g.app₁ ≫ (MonoidalClosed.pre (discreteSpaceMap c)).app D₁
  left_comm := by
    change (ihom _).map A.left ≫ _ = _ ≫ (ihom _).map A'.left
    rw [Category.assoc, ← (MonoidalClosed.pre (discreteSpaceMap c)).naturality A'.left,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, g.left_comm]
  right_comm := by
    change (ihom _).map A.right ≫ _ = _ ≫ (ihom _).map A'.right
    rw [Category.assoc, ← (MonoidalClosed.pre (discreteSpaceMap c)).naturality A'.right,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, g.right_comm]
  unit_comm := powerCylinder_pre c g.unit_comm

end AdjunctionMap

end HigherFusion
