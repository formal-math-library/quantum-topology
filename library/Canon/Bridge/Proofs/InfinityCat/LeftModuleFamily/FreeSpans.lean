import Canon.Bridge.Proofs.InfinityCat.TensorPairing.UnderlyingLinear
import Canon.Lemmas.InfinityCat.CommutativeModules.FreeSpans
import Canon.Lemmas.InfinityCat.FreeModuleArrows
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Arrows

/-!
# The span of a left module

A left module `x` over `{1, …, n}` has a span in the homotopy category of the module: the pair of
the algebra and `x`, its value at `[1]`, projects to `x` at the last vertex and acts to it at the
first one, both ends read at the underlying object.  The projection is cocartesian and sends no
point to the marked one, the action has cocartesian image in the fibre product of the bases, and a
coCartesian edge of left modules gives a cocartesian morphism of spans.  The arrows that are free
with respect to this span are the free modules (Lurie, *Higher algebra*, Proposition 4.2.4.2).

## Main definitions and results

* `InfinityCat.leftModuleFamily.spanLast`, `InfinityCat.leftModuleFamily.spanFirst`.
* `InfinityCat.leftModuleFamily.spanLast_spec`, `InfinityCat.leftModuleFamily.spanFirst_map`.
* `InfinityCat.leftModuleFamily.spanLast_square`, `InfinityCat.leftModuleFamily.spanFirst_square`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open InfinityCat.HomotopyAction (toBaseHo)

namespace InfinityCat

namespace IsCommutativeModule

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

/-- The index of the class of an edge has the properties of the map below the edge. -/
theorem map_homMk_mem (W : MorphismProperty (MarkedFin.{u} Unit)) [W.RespectsIso] {a b : M _⦋0⦌}
    (e : Edge a b) {x y : MarkedFin.{u} Unit} {f : x ⟶ y} (hf : W f)
    (he : s.app _ e.edge = ComposableArrows.mk₁ f) :
    W ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk e.toTruncated)) := by
  rw [Functor.congr_hom h.toPairsHo_comp]
  refine MorphismProperty.RespectsIso.precomp W _ _
    (MorphismProperty.RespectsIso.postcomp W _ _ ?_)
  rw [indexFunctor_map]
  have key := (mk₁_arrowBelow (p := (show M ⟶ nerve (MarkedFin.{u} Unit) from s)) e).trans he
  have key' : Arrow.mk (arrowBelow (show M ⟶ nerve (MarkedFin.{u} Unit) from s) e) = Arrow.mk f :=
    congrArg (fun c : ComposableArrows (MarkedFin.{u} Unit) 1 => Arrow.mk (c.map' 0 1)) key
  exact (W.arrow_mk_iso_iff (eqToIso key')).2 hf

/-- The image in the fibre product of the bases of the class of an edge with coCartesian image
in `q` is cocartesian. -/
theorem isStronglyCocartesian_map_homMk {a b : M _⦋0⦌} (e : Edge a b)
    (he : IsCoCartesianEdge q (r.app _ e.edge)) :
    (pairsIndex q).IsStronglyCocartesian
      ((pairsIndex q).map (h.toPairsHo.map (HomotopyCategory.homMk e.toTruncated)))
      (h.toPairsHo.map (HomotopyCategory.homMk e.toTruncated)) := by
  have := h.isIsofibration.2.1
  have hc : IsCoCartesianEdge (pullback.snd q NMarked.collapse)
      ((pullback.lift r s h.comp_eq).app _ e.edge) := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_
    rw [← NatTrans.comp_app_apply, pullback.lift_fst]
    exact he
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show pullback q NMarked.collapse ⟶ nerve (MarkedFin.{u} Unit) from
      pullback.snd q NMarked.collapse)) (e := e.map (pullback.lift r s h.comp_eq)) hc _ ?_
  exact ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ _)).trans (mk₁_arrowBelow _ _)).symm

end IsCommutativeModule

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}
  {U : leftModuleFamily q s r A ⟶ M}

/-- The component of the edge to the underlying object. -/
noncomputable abbrev underlyingEdge (H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M)
    (h₀ : ι₀ ≫ H = valueAtZero q s r A) (h₁ : ι₁ ≫ H = U)
    (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    Edge ((value q s r A).app _ (atOrdinal (leftModuleFamily q s r A) 0 x)) (U.app _ x) :=
  component H h₀ h₁ x

/-- The projection of the span of a left module: the last vertex of `[1]`, read at the underlying
object. -/
noncomputable abbrev spanLast (H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M)
    (h₀ : ι₀ ≫ H = valueAtZero q s r A) (h₁ : ι₁ ≫ H = U)
    (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    HomotopyCategory.mk (V := (truncation 2).obj M)
        ((value q s r A).app _ (atOrdinal (leftModuleFamily q s r A) 1 x)) ⟶
      HomotopyCategory.mk (U.app _ x) :=
  HomotopyCategory.homMk (lastValue (value q s r A) x).toTruncated ≫
    HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x).toTruncated

/-- The action of the span of a left module: the first vertex of `[1]`, read at the underlying
object. -/
noncomputable abbrev spanFirst (H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M)
    (h₀ : ι₀ ≫ H = valueAtZero q s r A) (h₁ : ι₁ ≫ H = U)
    (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    HomotopyCategory.mk (V := (truncation 2).obj M)
        ((value q s r A).app _ (atOrdinal (leftModuleFamily q s r A) 1 x)) ⟶
      HomotopyCategory.mk (U.app _ x) :=
  HomotopyCategory.homMk (firstValue (value q s r A) x).toTruncated ≫
    HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x).toTruncated

/-- Adding steps after forgetting all of them sends no point to the marked one. -/
theorem avoidsMarked_addSteps_lastVertex (x : MarkedFin.{u} Unit) (k : ℕ) :
    MarkedFin.avoidsMarked ((MarkedFin.addSteps.{u} ()).map
      ((𝟙 x, Quiver.Hom.op (X := DeltaN.of fun _ : Fin 1 => ⦋0⦌)
          (Y := DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌)
          fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) :
        (x, op (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌)) ⟶
          (x, op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌)))) := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌ :=
    fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)
  intro i
  induction i using Fin.addCases with
  | left j =>
    change MarkedPos.sumMap () (𝟙 x : x ⟶ x) (MarkedFin.cut.{u}.map f.op) (Fin.castAdd _ j) ≠ _
    rw [MarkedPos.sumMap, Fin.addCases_left]
    exact nofun
  | right j =>
    change MarkedPos.sumMap () (𝟙 x : x ⟶ x) (MarkedFin.cut.{u}.map f.op) (Fin.natAdd _ j) ≠ _
    rw [MarkedPos.sumMap, Fin.addCases_right]
    have hnone : ∀ c, DeltaN.cutCell f c = none := fun c => by
      cases hc : DeltaN.cutCell f c with
      | none => rfl
      | some d => exact (d 0).elim0
    have hc : MarkedFin.cutPos f ((DeltaN.cellEquiv _).symm j) = .base := by
      rw [MarkedFin.cutPos, hnone]
      exact if_neg (not_le.2 (Fin.castSucc_lt_last _))
    have e : (MarkedFin.cut.{u}.map f.op : _ → _) j = MarkedPos.base := hc
    rw [e]
    exact nofun

/-- The projection of the span is cocartesian and sends no point to the marked one. -/
theorem spanLast_spec (h : IsCommutativeModule q s r) {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
    (hs : H ≫ s = fst _ _ ≫ toBase q s r A) (h₀ : ι₀ ≫ H = valueAtZero q s r A)
    (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (h₁ : ι₁ ≫ H = U) (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
        ((h.toPairsHo ⋙ pairsIndex q).map (spanLast H h₀ h₁ x)) (spanLast H h₀ h₁ x) ∧
      MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map (spanLast H h₀ h₁ x)) := by
  let e := lastValue (value q s r A) x
  let a := underlyingEdge H h₀ h₁ x
  have he : IsCoCartesianEdge s e.edge := isCoCartesianEdge_value_lastVertex A x
    (NDelta.lastVertexEdge 1).edge ⟨fun k i => by fin_cases i; rfl, rfl⟩
  refine ⟨isStronglyCocartesian_map_comp _ (h.isStronglyCocartesian_homMk e he)
    (h.isStronglyCocartesian_homMk a (hc x)), ?_⟩
  rw [Functor.map_comp]
  refine MarkedFin.avoidsMarked.comp ?_ ?_
  · obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective ((toBase q s r A).app _ x)
    refine h.map_homMk_mem MarkedFin.avoidsMarked e (avoidsMarked_addSteps_lastVertex X 1) ?_
    change ((value q s r A) ≫ s).app (op ⦋1⦌) ((NDelta.lastVertexEdge.{u} 1).edge,
      (leftModuleFamily q s r A : SSet.{u}).σ 0 x) = _
    refine ((congrArg (fun φ : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ NMarked.{u} Unit =>
        φ.app (op ⦋1⦌) ((NDelta.lastVertexEdge.{u} 1).edge,
          (leftModuleFamily q s r A : SSet.{u}).σ 0 x)) (value_comp A)).trans ?_)
    change (MonoidalClosed.uncurry (NMarked.addSteps.{u} ())).app (op ⦋1⦌)
      ((NDelta.lastVertexEdge.{u} 1).edge,
      (toBase q s r A).app _ ((leftModuleFamily q s r A : SSet.{u}).σ 0 x)) = _
    rw [σ_naturality_apply, ← hX, uncurry_addSteps]
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have ha : s.app _ a.edge =
        ComposableArrows.mk₁ (𝟙 (nerveEquiv ((toBase q s r A).app _ x))) := by
      refine (SSet.yonedaEquiv_comp _ s).symm.trans ?_
      rw [Category.assoc, hs, lift_fst_assoc, const_comp]
      refine (SSet.yonedaEquiv_const_one _).trans ?_
      exact (mk₁_id_eq (D := MarkedFin.{u} Unit) (s := (toBase q s r A).app _ x)).symm
    refine h.map_homMk_mem MarkedFin.avoidsMarked a ?_ ha
    intro i
    change MarkedPos.elem i ≠ _
    exact nofun

/-- The action of the span has cocartesian image in the fibre product of the bases. -/
theorem spanFirst_map (h : IsCommutativeModule q s r) {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
    (h₀ : ι₀ ≫ H = valueAtZero q s r A)
    (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (h₁ : ι₁ ≫ H = U) (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    (pairsIndex q).IsStronglyCocartesian
      ((pairsIndex q).map (h.toPairsHo.map (spanFirst H h₀ h₁ x)))
      (h.toPairsHo.map (spanFirst H h₀ h₁ x)) := by
  let a := underlyingEdge H h₀ h₁ x
  rw [h.toPairsHo.map_comp]
  refine isStronglyCocartesian_map_comp (pairsIndex q)
    (h.isStronglyCocartesian_map_homMk _ ?_)
    (h.isStronglyCocartesian_map_homMk a (h.isCoCartesianEdge_map _ (hc x)))
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let P : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
    evaluation q s r A ≫ snd _ _ ≫ snd _ _
  let ε := (pairEdge (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))) (Edge.id x)).map P
  have hcoc : ∀ k : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge q (arrowOf (P.app _ (k, x))).edge :=
    fun k => by
      rw [arrowOf_edge]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((MonoidalClosed.uncurry (leftModuleData.edges q s r A)).app _ (k, x.1)).2.2
  let k₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have hc₀ : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ coefficientHomotopy q s r A) =
      (arrowOf (P.app _ (k₀, x))).edge := by
    rw [arrowOf_edge, coefficientHomotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      ← ihomEdge_app]
    rfl
  have hi : IsInvertibleEdge (arrowOf (P.app _ (k₀, x))) := by
    refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 _
      (hcoc k₀) ((isInvertibleEdge_iff_edge ((arrowOf (P.app _ (k₀, x))).map q)).1 ?_))
    refine isInvertibleEdge_of_edge_eq
      (f := Edge.id ((toBase q s r A ≫ NMarked.collapse).app _ x)) ?_ (isInvertibleEdge_id _)
    refine Eq.trans ?_ (congrArg (q.app _) hc₀)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, coefficientHomotopy_comp, lift_fst_assoc,
      const_comp, SSet.yonedaEquiv_const_one]
    rfl
  have h₁e : (ε.map (arrowEnd V 1)).edge = V.σ 0 ((toAlgebra q s r A).app _ x) :=
    (evaluation_edges_app A (pairEdge (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
      (Edge.id x)).edge).2.2.trans (σ_naturality_apply _ _ _)
  have hi₁ : IsInvertibleEdge (ε.map (arrowEnd V 1)) :=
    isInvertibleEdge_of_edge_eq (f := Edge.id ((toAlgebra q s r A).app _ x)) h₁e.symm
      (isInvertibleEdge_id _)
  have := (isInvertibleEdge_iff_isIso_class _).1 hi
  have := (isInvertibleEdge_iff_isIso_class _).1 hi₁
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (ε.map (arrowEnd V 1)).toTruncated ≫
      inv (HomotopyCategory.homMk (arrowOf (P.app _ (k₀, x))).toTruncated))
  have hgi : IsIso (HomotopyCategory.homMk g.toTruncated) := by
    rw [hg]
    infer_instance
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (arrowOf (P.app _ _)) g (ε.map (arrowEnd V 0))).2
    (by
      rw [hg, ← Category.assoc]
      exact (IsIso.comp_inv_eq _).2 (homMk_arrowOf_square ε))
  have he : (ε.map (arrowEnd V 0)).edge = r.app _ (firstValue (value q s r A) x).edge :=
    (evaluation_edges_app A (pairEdge (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
      (Edge.id x)).edge).2.1
  rw [← he, ← t.d₁]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [t.d₂]
    exact hcoc _
  · rw [t.d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 g
      ((SSet.isInvertibleEdge_iff_isIso_homMk g).2 hgi)

/-- A morphism of left modules gives a morphism of spans at the projections. -/
theorem spanLast_square (h : IsCommutativeModule q s r)
    {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M} (h₀ : ι₀ ≫ H = valueAtZero q s r A)
    (h₁ : ι₁ ≫ H = U) {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    HomotopyCategory.homMk
        ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) f).map (value q s r A)).toTruncated ≫
        spanLast H h₀ h₁ y =
      spanLast H h₀ h₁ x ≫ HomotopyCategory.homMk (f.map U).toTruncated := by
  have := h.quasicategory
  rw [Category.assoc, ← Category.assoc]
  have e : (pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) f).map (value q s r A) =
      f.map (valueAtZero q s r A) := Edge.ext (congrArg ((value q s r A).app _) (Prod.ext
        (const_app_one (A := (leftModuleFamily q s r A : SSet.{u}))
          (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) f.edge).symm rfl))
  refine ((congrArg (· ≫ _) (homMk_square (value q s r A) (NDelta.lastVertexEdge 1) f).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  rw [e]
  exact (homMk_component_square H h₀ h₁ f).symm

/-- A morphism of left modules gives a morphism of spans at the actions. -/
theorem spanFirst_square (h : IsCommutativeModule q s r)
    {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M} (h₀ : ι₀ ≫ H = valueAtZero q s r A)
    (h₁ : ι₁ ≫ H = U) {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    HomotopyCategory.homMk
        ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) f).map (value q s r A)).toTruncated ≫
        spanFirst H h₀ h₁ y =
      spanFirst H h₀ h₁ x ≫ HomotopyCategory.homMk (f.map U).toTruncated := by
  have := h.quasicategory
  rw [Category.assoc, ← Category.assoc]
  have e : (pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) f).map (value q s r A) =
      f.map (valueAtZero q s r A) := Edge.ext (congrArg ((value q s r A).app _) (Prod.ext
        (const_app_one (A := (leftModuleFamily q s r A : SSet.{u}))
          (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) f.edge).symm rfl))
  refine ((congrArg (· ≫ _) (homMk_square (value q s r A)
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))) f).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  rw [e]
  exact (homMk_component_square H h₀ h₁ f).symm

end leftModuleFamily

end InfinityCat
