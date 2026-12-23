import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeArrows
import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeSpans

/-!
# Free left modules over the set without points, as spans

Over the set without points the free left modules have universal arrows to their underlying
objects that are free with respect to the spans of the modules in the homotopy category of the
module: a free arrow of the restriction gives a free span in the module, and over the set without
points the underlying object is the value at `[0]` up to an invertible transformation.

See more: Lurie, *Higher algebra*, Proposition 4.2.4.2 and Corollary 4.2.4.8.

## Main results

* `InfinityCat.leftModuleFamily.exists_component_fibre_zero`
* `InfinityCat.leftModuleFamily.isIso_map_toPairsHo_fst`
* `InfinityCat.leftModuleFamily.isFreeSpan_of_isFreeArrow`
* `InfinityCat.leftModuleFamily.exists_universalArrow_free_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.HomotopyAction (toBaseHo)

namespace InfinityCat

/-- A commutative square in the homotopy category is carried by a map to one. -/
theorem homMk_map_square {X Y : SSet.{u}} [Quasicategory Y] (F : X ⟶ Y) {x y y' z : X _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {c : Edge x y'} {d : Edge y' z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk d.toTruncated)
    {x₁ y₁ y₁' z₁ : Y _⦋0⦌} {a₁ : Edge x₁ y₁} {b₁ : Edge y₁ z₁} {c₁ : Edge x₁ y₁'}
    {d₁ : Edge y₁' z₁} (ha : a₁.edge = F.app _ a.edge) (hb : b₁.edge = F.app _ b.edge)
    (hc : c₁.edge = F.app _ c.edge) (hd : d₁.edge = F.app _ d.edge) :
    HomotopyCategory.homMk a₁.toTruncated ≫ HomotopyCategory.homMk b₁.toTruncated =
      HomotopyCategory.homMk c₁.toTruncated ≫ HomotopyCategory.homMk d₁.toTruncated := by
  have key := congrArg (toBaseHo F).map h
  rw [Functor.map_comp, Functor.map_comp] at key
  exact homMk_comp_eq_of_edge_eq (a := a.map F) (b := b.map F) (c := c.map F) (d := d.map F)
    key ha hb hc hd

/-- A commutative triangle in the homotopy category is carried by a map to one. -/
theorem homMk_map_triangle {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated)
    {x₁ y₁ z₁ : Y _⦋0⦌} {a₁ : Edge x₁ y₁} {b₁ : Edge y₁ z₁} {c₁ : Edge x₁ z₁}
    (ha : a₁.edge = F.app _ a.edge) (hb : b₁.edge = F.app _ b.edge)
    (hc : c₁.edge = F.app _ c.edge) :
    HomotopyCategory.homMk a₁.toTruncated ≫ HomotopyCategory.homMk b₁.toTruncated =
      HomotopyCategory.homMk c₁.toTruncated := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := a₁) (e₁₂ := b₁) (e₀₂ := c₁)
    (t.map F).simplex ((t.map F).d₂.trans ha.symm) ((t.map F).d₀.trans hb.symm)
    ((t.map F).d₁.trans hc.symm)).toTruncated

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- An edge of the restriction with invertible image in the monoidal infinity-category has
invertible image in the fibre product of the bases. -/
theorem isIso_map_toPairsHo_fst (h : IsCommutativeModule q s r)
    {W z : commutativeModuleRestriction s _⦋0⦌}
    (ε : Edge W z) (hε : IsInvertibleEdge (ε.map (restrictionMap h))) {a b : M _⦋0⦌}
    (ε' : Edge a b) (he : ε'.edge = (pullback.fst s NMarked.cut.{u}).app _ ε.edge) :
    IsIso (h.toPairsHo.map (HomotopyCategory.homMk ε'.toTruncated)) := by
  have := h.quasicategory
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have sq := IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Unit))
  have := Straightening.innerFibration_of_isPullback sq hq.1
  have : Quasicategory (pullback q (NMarked.collapse.{u} (ι := Unit))) :=
    quasicategory_of_innerFibration (pullback.snd q NMarked.collapse)
  have e₁ : r.app _ ε'.edge = (pullback.fst q (NDelta.cut.{u} 1)).app _
      ((restrictionMap h).app _ ε.edge) := by
    rw [he, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    exact congrArg (fun φ : commutativeModuleRestriction s ⟶ V => φ.app _ ε.edge)
      (pullback.lift_fst _ _ _).symm
  have hrV : IsInvertibleEdge (ε'.map r) :=
    isInvertibleEdge_of_edge_eq
      (f := (ε.map (restrictionMap h)).map (pullback.fst q (NDelta.cut.{u} 1))) e₁.symm (hε.map _)
  have e₂ : s.app _ ε'.edge = NMarked.cut.{u}.app _ ((associativeMonoidal q).app _
      ((restrictionMap h).app _ ε.edge)) := by
    rw [he, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    refine congrArg (fun φ : commutativeModuleRestriction s ⟶ NMarked.{u} Unit =>
      φ.app _ ε.edge) (pullback.condition.trans ?_)
    rw [show pullback.snd s NMarked.cut.{u} = restrictionMap h ≫ associativeMonoidal q from
      (pullback.lift_snd _ _ _).symm, Category.assoc]
  have hsN : IsInvertibleEdge (ε'.map s) :=
    isInvertibleEdge_of_edge_eq
      (f := ((ε.map (restrictionMap h)).map (associativeMonoidal q)).map NMarked.cut.{u}) e₂.symm
      ((hε.map _).map _)
  refine (isInvertibleEdge_iff_isIso_class (ε'.map (pullback.lift r s h.comp_eq))).1 ?_
  refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base
    (p := pullback.snd q NMarked.collapse) inferInstance _ (IsCoCartesianEdge.of_isPullback sq ?_)
    ((isInvertibleEdge_iff_edge (Edge.map _ (pullback.snd q NMarked.collapse))).1 ?_))
  · rw [Edge.map_edge, ← NatTrans.comp_app_apply, pullback.lift_fst]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (ε'.map r) ((isInvertibleEdge_iff_edge _).1 hrV)
  · exact isInvertibleEdge_of_edge_eq (f := ε'.map s) (congrArg
      (fun φ : M ⟶ NMarked.{u} Unit => φ.app _ ε'.edge) (pullback.lift_snd r s h.comp_eq)).symm hsN

variable (h : IsCommutativeModule q s r) (hU : IsUnderlyingFunctor q s r A U)
  {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M} (hs : H ≫ s = fst _ _ ≫ toBase q s r A)
  (h₀ : ι₀ ≫ H = valueAtZero q s r A)
  (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  (h₁ : ι₁ ≫ H = U)

include h hs h₀ hc h₁

/-- Over the set without points the edges to the underlying objects form an invertible
transformation in the fibre from the values at `[0]`. -/
theorem exists_component_fibre_zero :
    ∃ (K : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⊗ Δ[1] ⟶
        (fibre s (NMarked.pt 0) : SSet.{u}))
      (hK₀ : ι₀ ≫ K = underlyingMap A) (hK₁ : ι₁ ≫ K = fibreMap U hU.comp_base (NMarked.pt 0)),
      IsInvertibleTransformation K ∧
        ∀ x, (component K hK₀ hK₁ x).edge.1 = (underlyingEdge H h₀ h₁ x.1).edge := by
  let ι := (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have hq : (ι ▷ Δ[1] ≫ H) ≫ s = SSet.const (NMarked.pt 0) := by
    rw [Category.assoc, hs, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  let K : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⊗ Δ[1] ⟶
      (fibre s (NMarked.pt 0) : SSet.{u}) := Subcomplex.lift _ (range_le_fibre s _ _ hq)
  have hKι : K ≫ (fibre s (NMarked.pt 0)).ι = ι ▷ Δ[1] ≫ H := Subcomplex.lift_ι _ _
  have hK₀ : ι₀ ≫ K = underlyingMap A := by
    rw [← cancel_mono (fibre s (NMarked.pt 0)).ι, Category.assoc, hKι, ι₀_comp_assoc, h₀,
      underlyingMap, Subcomplex.lift_ι, valueAtZero, ← Category.assoc, comp_lift, comp_const,
      Category.comp_id]
  have hK₁ : ι₁ ≫ K = fibreMap U hU.comp_base (NMarked.pt 0) := by
    rw [← cancel_mono (fibre s (NMarked.pt 0)).ι, Category.assoc, hKι, ι₁_comp_assoc, h₁,
      fibreMap, Subcomplex.lift_ι]
  have he : ∀ x, (component K hK₀ hK₁ x).edge.1 = (underlyingEdge H h₀ h₁ x.1).edge := fun x => by
    refine Eq.trans (b := SSet.yonedaEquiv
      ((lift (SSet.const x) (𝟙 Δ[1]) ≫ K) ≫ (fibre s (NMarked.pt 0)).ι))
      (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ K)
        (fibre s (NMarked.pt 0)).ι).symm ?_
    rw [Category.assoc, hKι, lift_whiskerRight_assoc, const_comp]
    rfl
  refine ⟨K, hK₀, hK₁, fun x => ?_, he⟩
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (component K hK₀ hK₁ x).edge) rfl
    (Straightening.isInvertibleEdge_fibre h.isCoCartesianFibration _ ?_)
  rw [he]
  exact hc x.1

omit hs hU in
/-- A free arrow of the restriction gives an arrow that is free with respect to the span of the
left module. -/
theorem isFreeSpan_of_isFreeArrow
    {x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x₁ : commutativeModuleRestriction s _⦋0⦌}
    {e₁ : Edge x₁ ((zeroValue q s r A).app _ (atOrdinal _ 0 x))}
    (hfree : IsFreeArrow (associativeMonoidal q) (restrictionMap h) (zeroValue q s r A) x e₁)
    {y : M _⦋0⦌} {e : Edge y ((value q s r A).app _ (atOrdinal _ 0 x.1))}
    (he : e.edge = (pullback.fst s NMarked.cut.{u}).app _ e₁.edge) {a : Edge y (U.app _ x.1)}
    (ha : HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x.1).toTruncated) :
    IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
      (HomotopyCategory.homMk a.toTruncated) := by
  have := h.quasicategory
  have := h.isLeftTensored.isIsofibration.1
  obtain ⟨W, ε, π, α, hε, hπ, -, hα, hl, hf⟩ := hfree
  let F := pullback.fst s NMarked.cut.{u}
  have hv : zeroValue q s r A ≫ F =
      (NDelta.{u} 1 ◁ (fibre (toBase q s r A) (NMarked.pt 0)).ι) ≫ value q s r A :=
    pullback.lift_fst _ _ _
  have hve : ∀ {d} (z : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})).obj d),
      F.app d ((zeroValue q s r A).app d z) = (value q s r A).app d (z.1, z.2.1) := fun z =>
    congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M =>
      φ.app _ z) hv
  let ε' : Edge (F.app _ W) ((value q s r A).app _ (atOrdinal _ 1 x.1)) :=
    Edge.mk (F.app _ ε.edge) (ε.map F).src_eq ((ε.map F).tgt_eq.trans (hve _))
  let π' : Edge (F.app _ W) y :=
    Edge.mk (F.app _ π.edge) (π.map F).src_eq ((π.map F).tgt_eq.trans
      ((e₁.map F).src_eq.symm.trans ((congrArg (M.δ 1) he.symm).trans e.src_eq)))
  let α' : Edge (F.app _ W) ((value q s r A).app _ (atOrdinal _ 0 x.1)) :=
    Edge.mk (F.app _ α.edge) (α.map F).src_eq ((α.map F).tgt_eq.trans (hve _))
  have hlast : (lastValue (value q s r A) x.1).edge =
      F.app _ (lastValue (zeroValue q s r A) x).edge :=
    (hve ((NDelta.lastVertexEdge.{u} 1).edge,
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}).σ 0 x)).symm
  have hfirst : (firstValue (value q s r A) x.1).edge =
      F.app _ (firstValue (zeroValue q s r A) x).edge :=
    (hve ((NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge,
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}).σ 0 x)).symm
  -- the equations of the free arrow, in the module
  have hl' : HomotopyCategory.homMk ε'.toTruncated ≫
      HomotopyCategory.homMk (lastValue (value q s r A) x.1).toTruncated =
        HomotopyCategory.homMk π'.toTruncated ≫ HomotopyCategory.homMk e.toTruncated :=
    homMk_map_square F (a := ε) (c := π) (d := e₁) hl rfl hlast rfl he
  have hf' : HomotopyCategory.homMk ε'.toTruncated ≫
      HomotopyCategory.homMk (firstValue (value q s r A) x.1).toTruncated =
        HomotopyCategory.homMk α'.toTruncated :=
    homMk_map_triangle F (a := ε) (c := α) hf rfl hfirst rfl
  have hsnd : restrictionMap h ≫ associativeMonoidal q = pullback.snd s NMarked.cut.{u} :=
    pullback.lift_snd _ _ _
  have hcoc : ∀ {a b : commutativeModuleRestriction s _⦋0⦌} (f : Edge a b),
      IsCoCartesianEdge (restrictionMap h ≫ associativeMonoidal q) f.edge →
        IsCoCartesianEdge s (F.app _ f.edge) := fun f hf => by
    rw [hsnd] at hf
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback h.isCoCartesianFibration
      (IsPullback.of_hasPullback s NMarked.cut.{u}) _).2 hf
  refine ⟨HomotopyCategory.mk (F.app _ W), HomotopyCategory.homMk π'.toTruncated,
    HomotopyCategory.homMk ε'.toTruncated, h.isStronglyCocartesian_homMk π' (hcoc π hπ),
    isIso_map_toPairsHo_fst h ε hε ε' rfl, ?_, ?_⟩
  · rw [← Category.assoc, hf']
    exact isStronglyCocartesian_map_comp _ (h.isStronglyCocartesian_homMk α' (hcoc α hα))
      (h.isStronglyCocartesian_homMk _ (hc x.1))
  · rw [ha, ← Category.assoc, ← hl', Category.assoc]

/-- **Free left modules over the set without points**: every object of the underlying
infinity-category has a universal arrow to the underlying object of a left module that is free
with respect to the span of that module, once the left modules over the algebra have free
universal arrows. -/
theorem exists_universalArrow_free_zero
    (hfree : ∀ x : (tensoredUnderlying (associativeMonoidal q) (restrictionMap h) : SSet.{u}) _⦋0⦌,
      ∃ (y : restrictedModules A h _⦋0⦌)
        (e : Edge x ((leftModulesForget (associativeMonoidal q) (restrictionMap h) A).app _ y))
        (e₁ : Edge x.1 ((restrictedFamily A h).app _ (atOrdinal _ 0 y))),
        e₁.edge = e.edge.1 ∧
        IsUniversalArrow (leftModulesForget (associativeMonoidal q) (restrictionMap h) A) e ∧
        IsFreeArrow (associativeMonoidal q) (restrictionMap h) (restrictedFamily A h) y e₁)
    (y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
      (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x)),
      IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt 0)) a ∧
        IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
          (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt 0)).ι).toTruncated) := by
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.quasicategory
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := (isCoCartesianFibration_toBase A h).1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  obtain ⟨x, e, x₁, e₁, he₁, hu, hf⟩ := exists_free_universalArrow A h hfree y
  obtain ⟨K, hK₀, hK₁, hK, hKe⟩ := exists_component_fibre_zero h hU hs h₀ hc h₁
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        e.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        (component K hK₀ hK₁ x).toTruncated)
  refine ⟨x, a, hu.of_isInvertibleTransformation hK₀ hK₁ hK rfl ha.symm, ?_⟩
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (component K hK₀ hK₁ x) a).2 ha.symm
  let tM := t.map (fibre s (NMarked.pt 0)).ι
  have hval : ((underlyingMap (q := q) (s := s) (r := r) A).app _ x).1 =
      (value q s r A).app _ (atOrdinal _ 0 x.1) := by
    refine (congrArg (fun φ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M =>
      φ.app (op ⦋0⦌) x) (Subcomplex.lift_ι _ _ : underlyingMap A ≫ _ = _)).trans ?_
    rfl
  let e' : Edge y.1 ((value q s r A).app _ (atOrdinal _ 0 x.1)) :=
    Edge.mk e.edge.1 (e.map (fibre s (NMarked.pt 0)).ι).src_eq
      ((e.map (fibre s (NMarked.pt 0)).ι).tgt_eq.trans hval)
  refine isFreeSpan_of_isFreeArrow h h₀ hc h₁ (e := e') hf he₁.symm ?_
  exact (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e')
    (e₁₂ := underlyingEdge H h₀ h₁ x.1) (e₀₂ := a.map (fibre s (NMarked.pt 0)).ι)
    tM.simplex tM.d₂ (tM.d₀.trans (hKe x)) tM.d₁).toTruncated).symm

end leftModuleFamily

end InfinityCat
