/-
A criterion for a map from the nerve of a relative category to be a localisation.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant
import Canon.Bridge.Proofs.InfinityCat.ClassificationComparison

/-!
# Localisations of relative categories through classification diagrams

Let `F` be a map from the nerve of a category `D` to a quasicategory `E` that inverts a class `W`
of arrows, and suppose that the map it gives from the classification diagram of `(D, W)` to the
classifying diagram of `E` is a levelwise weak equivalence.  Every map from the nerve to a
quasicategory that inverts `W` then factors through `F` up to natural equivalence, and two maps
out of `E` are naturally equivalent as soon as their composites with `F` are: classifying
diagrams of quasicategories are injectively fibrant, and their simplices of degree zero are the
simplices of the quasicategories.

## Main results

* `InfinityCat.exists_factor_of_classificationMap`
* `InfinityCat.areNaturallyEquivalent_of_classificationMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {W : MorphismProperty D} [W.IsMultiplicative]
  {A E V : SSet.{u}}

/-- The map of simplicial sets under a map from the simplices, as vertices, into a classifying
diagram. -/
def diagonalMap (h : rowZero A ⟶ classifyingDiagram V) : A ⟶ V where
  app l := ↾fun a ↦ diagonalValue l ((h.app l).app l a)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine Eq.trans ?_ (diagonalValue_map θ ((h.app l).app l a))
    refine congrArg (diagonalValue l') ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality θ) l') a).trans ?_
    exact congrArg (((classifyingDiagram V).map θ).app l')
      (NatTrans.naturality_apply (h.app l) θ a)

/-- The underlying map of the row of a map is the map. -/
theorem diagonalMap_rowZeroMap_classifyingRow (g : A ⟶ V) :
    diagonalMap (rowZeroMap g ≫ classifyingRow V) = g :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    diagonalValue_classifyingRow l (g.app l a)

/-- Underlying maps commute with restriction. -/
theorem diagonalMap_rowZeroMap {B : SSet.{u}} (g : B ⟶ A)
    (h : rowZero A ⟶ classifyingDiagram V) :
    diagonalMap (rowZeroMap g ≫ h) = g ≫ diagonalMap h :=
  rfl

/-- The map out of a product with `K` under a map into a classifying diagram. -/
def diagonalPairing {K : SSet.{u}}
    (H : rowZero A ⋙ tensorRight K ⟶ classifyingDiagram V) : A ⊗ K ⟶ V where
  app l := ↾fun p ↦ diagonalValue l ((H.app l).app l p)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans ?_ (diagonalValue_map θ ((H.app l).app l p))
    refine congrArg (diagonalValue l') ?_
    refine Eq.trans ?_ (congrArg (((classifyingDiagram V).map θ).app l')
      (NatTrans.naturality_apply (H.app l) θ p))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality θ) l')
      (((rowZero A).obj l ⊗ K).map θ p)

/-- A homotopy of maps into a classifying diagram has an invertible underlying transformation. -/
theorem areNaturallyEquivalent_diagonalMap [Quasicategory V]
    {h h' : rowZero A ⟶ classifyingDiagram V}
    (H : rowZero A ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ classifyingDiagram V)
    (h₀ : ∀ j, ι₀ ≫ H.app j = h.app j) (h₁ : ∀ j, ι₁ ≫ H.app j = h'.app j) :
    AreNaturallyEquivalent (diagonalMap h) (diagonalMap h') := by
  refine ⟨diagonalPairing H, ?_, ?_, ?_⟩
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      congrArg (diagonalValue l) (ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ l) l) a)
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      congrArg (diagonalValue l) (ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ l) l) a)
  refine (isInvertibleTransformation_iff_edges _).2 fun a ↦ ?_
  rw [← isInvertibleEdge_iff_isEquivalenceEdge]
  let p : ((rowZero A ⋙ tensorRight (Δ[1] : SSet.{u})).obj (op ⦋0⦌)).obj (op ⦋1⦌) :=
    (a, stdSimplex.objMk₁ 1)
  let y := (H.app (op ⦋0⦌)).app (op ⦋1⦌) p
  have hy : IsInvertibleEdge (Edge.mk' y.1) :=
    isInvertibleEdge_of_edge_eq (f' := Edge.mk' y.1)
      (((ihom (SSet.stdSimplex.{u}.obj ⦋0⦌)).obj V).map_id_apply _ y.1) (y.2 (𝟙 _))
  let k : (SSet.stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine isInvertibleEdge_of_edge_eq ?_ (hy.map (Canon.evalVertex k V))
  have hcube : (H.app (op ⦋1⦌)).app (op ⦋1⦌)
      (((rowZero A ⋙ tensorRight (Δ[1] : SSet.{u})).map
        (SimplexCategory.σ (n := 0) 0).op).app (op ⦋1⦌) p) =
      ((classifyingDiagram V).map (SimplexCategory.σ (n := 0) 0).op).app (op ⦋1⦌) y :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (H.naturality (SimplexCategory.σ (n := 0) 0).op) (op ⦋1⦌)) p
  show (Canon.evalVertex k V).app _ y.1 = diagonalValue _ ((H.app (op ⦋1⦌)).app (op ⦋1⦌)
      (((rowZero A ⋙ tensorRight (Δ[1] : SSet.{u})).map
        (SimplexCategory.σ (n := 0) 0).op).app (op ⦋1⦌) p))
  rw [hcube]
  refine Eq.trans ?_ (evalSimplex_pre_stdSimplex (SimplexCategory.σ (n := 0) 0)
    ((SSet.stdSimplex.objEquiv (n := ⦋1⦌)).symm (𝟙 _)) y.1).symm
  have e := Canon.comp_evalVertex (S := V)
    (𝟙 ((ihom (SSet.stdSimplex.{u}.obj ⦋0⦌)).obj V)) k
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.id_comp _).symm.trans e)
    (op ⦋1⦌)) y.1).trans ?_
  refine congrArg ((evalSimplex ⦋0⦌ V).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A transformation between maps that invert an arrow sends every edge over the arrow to an
invertible edge. -/
theorem isInvertibleEdge_app_pair [Quasicategory V] {α : nerve D ⊗ Δ[1] ⟶ V}
    (hα : IsInvertibleTransformation α) {x y : D} (f : x ⟶ y)
    (h₀ : IsInvertibleEdge (Edge.mk' ((ι₀ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (h₁ : IsInvertibleEdge (Edge.mk' ((ι₁ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' (α.app (op ⦋1⦌) (ComposableArrows.mk₁ f, t))) := by
  obtain ⟨i, rfl⟩ := (stdSimplex.objMk₁_bijective (n := 1)).2 t
  have hval : ∀ z z' : (nerve D ⊗ Δ[1] : SSet.{u}) _⦋1⦌, z.1 = z'.1 →
      (SSet.stdSimplex.objEquiv z.2 = SSet.stdSimplex.objEquiv z'.2) →
      α.app _ z = α.app _ z' := fun z z' e e' ↦
    congrArg (α.app _) (Prod.ext e (SSet.stdSimplex.objEquiv.injective e'))
  fin_cases i
  · refine isInvertibleEdge_of_edge_eq (hval _ _ rfl ?_) h₁
    ext j : 3
    fin_cases j <;> rfl
  rotate_left
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.mk' ((ι₀ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
      (hval (ι₀.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (ComposableArrows.mk₁ f, stdSimplex.objMk₁ 2) rfl ?_) h₀
    ext j : 3
    fin_cases j <;> rfl
  rw [isInvertibleEdge_iff_isEquivalenceEdge] at h₀ ⊢
  have hc := (isInvertibleTransformation_iff_edges α).1 hα
    ((nerve D).δ 0 (ComposableArrows.mk₁ f))
  let T : (nerve D ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
    ((nerve D).σ 1 (ComposableArrows.mk₁ f), (Δ[1] : SSet.{u}).σ 0 (stdSimplex.objMk₁ 1))
  have hT₂ : V.δ 2 (α.app _ T) = (ι₀ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    refine (δ_naturality_apply α 2 T).symm.trans ?_
    exact congrArg (α.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (S := nerve D) (i := 1) _)
      (SSet.stdSimplex.objEquiv.injective (by ext j : 3; fin_cases j <;> rfl)))
  have hT₀ : V.δ 0 (α.app _ T) =
      α.app _ ((nerve D).σ 0 ((nerve D).δ 0 (ComposableArrows.mk₁ f)), stdSimplex.objMk₁ 1) := by
    refine (δ_naturality_apply α 0 T).symm.trans ?_
    exact congrArg (α.app _) (Prod.ext
      (SSet.δ_comp_σ_of_le_apply (S := nerve D) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
      (SSet.δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (i := 0) _))
  have hT₁ : V.δ 1 (α.app _ T) =
      α.app (op ⦋1⦌) (ComposableArrows.mk₁ f, stdSimplex.objMk₁ 1) := by
    refine (δ_naturality_apply α 1 T).symm.trans ?_
    exact congrArg (α.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (S := nerve D) (i := 1) _)
      (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (i := 0) _))
  exact hT₁ ▸ (Canon.isEquivalenceEdge_triangle (α.app _ T) (hT₀ ▸ hc)).1 (hT₂ ▸ h₀)

/-- Currying the evaluation of chains beside a parameter commutes with the maps of simplices. -/
theorem map_whiskerRight_comp_curry (α : nerve D ⊗ Δ[1] ⟶ V) {m m' : SimplexCategoryᵒᵖ}
    (θ : m ⟶ m') :
    W.nerveClassificationDiagram.map θ ▷ Δ[1] ≫
        curry ((α_ _ _ _).inv ≫ evalChain W m' ▷ Δ[1] ≫ α) =
      curry ((α_ _ _ _).inv ≫ evalChain W m ▷ Δ[1] ≫ α) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop)).app V := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_evalChain W θ]

/-- The chains beside an edge of the interval lie in the core. -/
theorem range_curry_evalChain_pair_le [Quasicategory V] {α : nerve D ⊗ Δ[1] ⟶ V}
    (hα : IsInvertibleTransformation α)
    (h₀ : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((ι₀ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (h₁ : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((ι₁ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (curry ((α_ _ _ _).inv ≫ evalChain W m ▷ Δ[1] ≫ α)) ≤
      core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V) := by
  rintro l _ ⟨p, rfl⟩ e
  rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
  intro k
  rw [← isInvertibleEdge_iff_isEquivalenceEdge, ← NatTrans.naturality_apply]
  obtain ⟨⟨τ, t⟩, hp⟩ : ∃ q,
      (W.nerveClassificationDiagram.obj m ⊗ Δ[1] : SSet.{u}).map e.op p = q := ⟨_, rfl⟩
  erw [hp]
  let i : Fin (m.unop.len + 1) := stdSimplex.obj₀Equiv k
  refine isInvertibleEdge_of_edge_eq (Eq.symm ?_)
    (isInvertibleEdge_app_pair hα ((τ.map' 0 1).hom.app i) (h₀ _ ((τ.map' 0 1).property i))
      (h₁ _ ((τ.map' 0 1).property i)) t)
  show ((curry ((α_ _ _ _).inv ≫ evalChain W m ▷ Δ[1] ≫ α)) ≫ Canon.evalVertex k V).app _
    (τ, t) = _
  rw [Canon.comp_evalVertex, uncurry_curry]
  refine congrArg (α.app _) (Prod.ext ?_ rfl)
  have hk : ((SSet.const (X := (W.nerveClassificationDiagram.obj m ⊗ Δ[1] : SSet.{u})) k).app
      (op ⦋1⦌) (τ, t)) = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ m.unop i) := by
    apply stdSimplex.objEquiv.injective
    ext j : 3
    rfl
  show (evalChain W m).app _
    ((SSet.const (X := (W.nerveClassificationDiagram.obj m ⊗ Δ[1] : SSet.{u})) k).app
      (op ⦋1⦌) (τ, t), τ) = _
  rw [hk]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ (τ.map' 0 1).hom.app i) ((τ.obj 0).obj.map_id i)).trans
    (Category.id_comp _)

/-- The homotopy of maps of simplicial spaces given by an invertible transformation. -/
def classificationHomotopy [Quasicategory V] (α : nerve D ⊗ Δ[1] ⟶ V)
    (hα : IsInvertibleTransformation α)
    (h₀ : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((ι₀ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (h₁ : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((ι₁ ≫ α).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    W.nerveClassificationDiagram ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ classifyingDiagram V where
  app m := Subcomplex.lift (curry ((α_ _ _ _).inv ≫ evalChain W m ▷ Δ[1] ≫ α))
    (range_curry_evalChain_pair_le hα h₀ h₁ m)
  naturality _ _ θ := (cancel_mono (core _).ι).1
    ((Category.assoc _ _ _).trans ((map_whiskerRight_comp_curry α θ).trans
      (Category.assoc _ _ _).symm))

omit [W.IsMultiplicative] in
/-- The image of an invertible value is invertible. -/
theorem isInvertibleEdge_comp_app {B : SSet.{u}} {F : B ⟶ E} (φ : E ⟶ V) (e : B _⦋1⦌)
    (h : IsInvertibleEdge (Edge.mk' (F.app _ e))) :
    IsInvertibleEdge (Edge.mk' ((F ≫ φ).app _ e)) :=
  isInvertibleEdge_of_edge_eq (f := (Edge.mk' (F.app _ e)).map φ) rfl (h.map φ)

/-- The classification map followed by a map of classifying diagrams. -/
theorem classificationMap_comp [Quasicategory E] [Quasicategory V] {F : nerve D ⟶ E}
    (hF : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ f))))
    (φ : E ⟶ V) :
    classificationMap F hF ≫ classifyingDiagramMap φ =
      classificationMap (W := W) (F ≫ φ)
        fun _ _ f hf ↦ isInvertibleEdge_comp_app φ _ (hF f hf) := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι).1 ?_
  show curry (evalChain W m ≫ F) ≫ (ihom (SSet.stdSimplex.{u}.obj m.unop)).map φ =
    curry (evalChain W m ≫ F ≫ φ)
  rw [← curry_natural_right, Category.assoc]

variable [Quasicategory E] [Quasicategory V] {F : nerve D ⟶ E}
  (hF : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ f))))
  (hweq : ∀ m, Canon.IsWeakEquivalence ((classificationMap F hF).app m))

include hweq

/-- Restriction along the classification map is a weak equivalence of mapping spaces into the
classifying diagram of a quasicategory. -/
theorem isWeakEquivalence_precomp_classificationMap :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (classificationMap F hF) (classifyingDiagram V)) :=
  Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hweq
    isInjectivelyFibrant_classifyingDiagram

/-- A map from the nerve that inverts the class factors through `F` up to natural equivalence. -/
theorem exists_factor_of_classificationMap (g : nerve D ⟶ V)
    (hg : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f)))) :
    ∃ φ : E ⟶ V, AreNaturallyEquivalent (F ≫ φ) g := by
  have hV : Canon.IsInjectivelyFibrant
      (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    isInjectivelyFibrant_classifyingDiagram
  have := Canon.mapSpace.kanComplex (X := classifyingDiagram E) hV
  have := Canon.mapSpace.kanComplex (X := W.nerveClassificationDiagram) hV
  obtain ⟨c, hc⟩ := (isWeakEquivalence_precomp_classificationMap hF hweq).bijective_mapπ₀.2
    (SSet.π₀.mk (Canon.mapSpace.ofHom (classificationMap g hg)))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨h, rfl⟩ := Canon.mapSpace.ofHom_surjective v
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  obtain ⟨H, H₀, H₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hV hc
  refine ⟨diagonalMap (classifyingRow E ≫ h), ?_⟩
  have e₀ : diagonalMap (constantRow W ≫ classificationMap F hF ≫ h) =
      F ≫ diagonalMap (classifyingRow E ≫ h) := by
    rw [← Category.assoc, constantRow_classificationMap, Category.assoc, diagonalMap_rowZeroMap]
  have e₁ : diagonalMap (constantRow W ≫ classificationMap g hg) = g := by
    rw [constantRow_classificationMap, diagonalMap_rowZeroMap_classifyingRow]
  rw [← e₀]
  refine (congrArg (AreNaturallyEquivalent _) e₁).mp ?_
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (constantRow W) (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j ↦ ?_) fun j ↦ ?_
  · show ι₀ ≫ (constantRow W).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    rfl
  · show ι₁ ≫ (constantRow W).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    rfl

/-- Maps out of `E` with naturally equivalent composites with `F` are naturally equivalent. -/
theorem areNaturallyEquivalent_of_classificationMap {φ φ' : E ⟶ V}
    (h : AreNaturallyEquivalent (F ≫ φ) (F ≫ φ')) : AreNaturallyEquivalent φ φ' := by
  obtain ⟨α, α₀, α₁, hα⟩ := h
  have hV : Canon.IsInjectivelyFibrant
      (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    isInjectivelyFibrant_classifyingDiagram
  have := Canon.mapSpace.kanComplex (X := classifyingDiagram E) hV
  have := Canon.mapSpace.kanComplex (X := W.nerveClassificationDiagram) hV
  have hend : ∀ {ψ : E ⟶ V} ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((F ≫ ψ).app _ (ComposableArrows.mk₁ f))) :=
    fun {ψ} _ _ f hf ↦ isInvertibleEdge_comp_app ψ _ (hF f hf)
  let K := classificationHomotopy (W := W) α hα
    (by rw [α₀]; exact hend) (by rw [α₁]; exact hend)
  have hK₀ : ∀ j, ι₀ ≫ K.app j =
      (classificationMap F hF ≫ classifyingDiagramMap φ).app j := fun j ↦ by
    rw [classificationMap_comp]
    refine (cancel_mono (core _).ι).1 ?_
    show ι₀ ≫ curry ((α_ _ _ _).inv ≫ evalChain W j ▷ Δ[1] ≫ α) =
      curry (evalChain W j ≫ F ≫ φ)
    rw [← curry_natural_left, ← α₀]
    rfl
  have hK₁ : ∀ j, ι₁ ≫ K.app j =
      (classificationMap F hF ≫ classifyingDiagramMap φ').app j := fun j ↦ by
    rw [classificationMap_comp]
    refine (cancel_mono (core _).ι).1 ?_
    show ι₁ ≫ curry ((α_ _ _ _).inv ≫ evalChain W j ▷ Δ[1] ≫ α) =
      curry (evalChain W j ≫ F ≫ φ')
    rw [← curry_natural_left, ← α₁]
    rfl
  have hπ : SSet.π₀.mk (Canon.mapSpace.ofHom (classificationMap F hF ≫ classifyingDiagramMap φ)) =
      SSet.π₀.mk
        (Canon.mapSpace.ofHom (classificationMap F hF ≫ classifyingDiagramMap φ')) :=
    SSet.π₀.sound (Edge.mk (show (Canon.mapSpace W.nerveClassificationDiagram
        (classifyingDiagram V)) _⦋1⦌ from K)
      (NatTrans.ext (funext fun j ↦ by
        show _ ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ K.app j = fst _ _ ≫ _
        rw [← (Canon.fst_comp_ι _).1, Category.assoc, hK₀]))
      (NatTrans.ext (funext fun j ↦ by
        show _ ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ K.app j = fst _ _ ≫ _
        rw [← (Canon.fst_comp_ι _).2, Category.assoc, hK₁])))
  have hπ' : SSet.π₀.mk (Canon.mapSpace.ofHom (classifyingDiagramMap φ)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (classifyingDiagramMap φ')) :=
    (isWeakEquivalence_precomp_classificationMap hF hweq).bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom,
        Canon.mapSpace.precomp_ofHom]
      exact hπ)
  obtain ⟨H, H₀, H₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hV hπ'
  have e : ∀ ψ : E ⟶ V, diagonalMap (classifyingRow E ≫ classifyingDiagramMap ψ) = ψ := fun ψ ↦ by
    rw [classifyingRow_naturality, diagonalMap_rowZeroMap_classifyingRow]
  rw [← e φ, ← e φ']
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (classifyingRow E) (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j ↦ ?_) fun j ↦ ?_
  · show ι₀ ≫ (classifyingRow E).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    rfl
  · show ι₁ ≫ (classifyingRow E).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    rfl

end InfinityCat
