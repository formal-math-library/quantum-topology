import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Squares
import Canon.Lemmas.InfinityCat.ArrowsFrom.Transfer
import Canon.Lemmas.InfinityCat.LinearTransform.FibreChart
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreCriterion
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange

/-!
# Final arrows into values of a map of tensored infinity-categories

Let `hC : C ⟶ E` be a monoidal functor, `g : A ⟶ C` one into its source, and `φ` the map of `C`,
as tensored over `A`, into `E`, as tensored over `A` through `g ≫ hC`.  A family over `[n]` and a
coCartesian edge from it to its marked entry turn an arrow over `A` out of a value of `φ` into
an arrow out of a value of the map of underlying infinity-categories.  By the Segal condition the
first arrow is final over its target when the second one is.

## Main results

* `InfinityCat.NDelta.lastCellAt`: the edge from `[n + 1]` to `[1]` that keeps the last cell.
* `InfinityCat.edgeSpans.rlp_toEnds_lastCell`: its spans with the marked edge are trivially
  fibred over their ends in a monoidal infinity-category.
* `InfinityCat.IsMonoidalFunctor.isFinalOver_moduleMap`: the criterion for finality.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

namespace NDelta

/-- The edge from `[n + 1]` to `[1]` that keeps the last cell. -/
abbrev lastCell (n : ℕ) : (NDelta.{u} 1) _⦋1⦌ :=
  (edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).edge

/-- The edge from `[n + 1]` to `[1]` that keeps the last cell, as a family over the point. -/
noncomputable def lastCellAt (n : ℕ) :
    Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  curry (fst _ _ ≫ SSet.yonedaEquiv.symm (lastCell n))

/-- Keeping the last cell ends at `[1]`. -/
theorem lastCellAt_arrowEnd_one (n : ℕ) :
    lastCellAt.{u} n ≫ arrowEnd _ 1 = SSet.const (corolla.{u} 1) := by
  rw [lastCellAt, curry_arrowEnd, lift_fst_assoc, const_comp, yonedaEquiv_symm_app_one]
  exact congrArg SSet.const (edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).tgt_eq

/-- Keeping the last cell starts where the marked edge at `[n]` starts. -/
theorem markedEdgeAt_lastCellAt (n : ℕ) :
    markedEdgeAt (pt.{u} fun _ => ⦋n⦌) ≫ arrowEnd _ 0 = lastCellAt.{u} n ≫ arrowEnd _ 0 := by
  rw [Category.assoc, markedArrow_arrowEnd_zero, SSet.yonedaEquiv_symm_zero, const_comp,
    lastCellAt, curry_arrowEnd, lift_fst_assoc, const_comp, yonedaEquiv_symm_app_zero]
  refine congrArg SSet.const (Eq.trans (b := pt.{u} fun _ => ⦋n + 1⦌) (ComposableArrows.ext₀ ?_)
    (edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).src_eq.symm)
  rfl

end NDelta

variable {A C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1}

/-- In a monoidal infinity-category the spans over the marked edge at `[n]` and the edge that
keeps the last cell are trivially fibred over their ends. -/
theorem edgeSpans.rlp_toEnds_lastCell (hE : IsDeltaMonoidal 1 qE) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (edgeSpans.toEnds qE (NDelta.markedEdgeAt (NDelta.pt fun _ => ⦋n⦌))
        (NDelta.lastCellAt n)) := by
  have := quasicategory_nDelta_one.{u}
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  refine edgeSpans.rlp_toEnds (NDelta.markedEdgeAt_lastCellAt n) hE.isCoCartesianFibration
    fun t F G hF hG => hE.isCategoricalEquivalence_of_splitLast n ?_ ?_ hF hG
  · refine (arrowOf_edge _).trans ?_
    rw [NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_zero, const_app_vertex]
    exact ihomEdge_markedArrow (op (DeltaN.of fun _ => ⦋n⦌))
  · refine (arrowOf_edge _).trans ((ihomEdge_app _ t).trans ?_)
    rw [NDelta.lastCellAt, uncurry_curry, lift_fst_assoc, Category.id_comp,
      Equiv.apply_symm_apply]

variable {hC : C ⟶ E} {g : A ⟶ C}

/-- A monoidal functor after a monoidal functor is compatible with the maps to the base. -/
theorem IsMonoidalFunctor.comp_proj (hg : IsMonoidalFunctor p qC g)
    (hh : IsMonoidalFunctor qC qE hC) : (g ≫ hC) ≫ qE = p := by
  rw [Category.assoc, hh.1, hg.1]

/-- An arrow over the base is final over its target when the arrow of the fibres is final, for a
map given over the base. -/
theorem vertArrows.isFinalOver_of_fibre_over {M N S : SSet.{u}} [Quasicategory S] {q : N ⟶ S}
    {F : M ⟶ N} {r : M ⟶ S} (hFr : F ≫ q = r) (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r)
    (hF : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge q (F.app _ e))
    (z : (vertArrows q F (𝟙 N)) _⦋0⦌) {s : S _⦋0⦌} (hs : q.app _ ((π₁ q F (𝟙 N)).app _ z) = s)
    (m : (arrowsFrom (fibreMap F hFr s)) _⦋0⦌)
    (hm₀ : ((arrowsFrom.base _).app _ m).1 = (π₀ q F (𝟙 N)).app _ z)
    (hma : arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (fibre q s).ι =
      lift (snd _ _) (fst _ _) ≫ arrow (SSet.const (X := Δ[0]) z))
    (hm : IsFinalOver (arrowsFrom.π (fibreMap F hFr s)) m) :
    IsFinalOver (π₁ q F (𝟙 N)) z := by
  subst hFr
  exact isFinalOver_of_fibre hq hr hF z hs m hm₀ hma hm

variable {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}

open leftModuleOfFunctor in
/-- **Finality from the marked entry.** An arrow over `A` out of a value of `φ` over `[n]` is
final over its target as soon as a square of coCartesian edges over the edge that keeps the last
cell joins its arrow of marked families to a final arrow out of a value of the map of underlying
infinity-categories, the side at the start being the image of an edge of `C`. -/
theorem IsMonoidalFunctor.isFinalOver_moduleMap (hp : IsCoCartesianFibration p)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g)
    (hh : IsMonoidalFunctor qC qE hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (z : (vertArrows (toAlgebra qE (g ≫ hC)) φ (𝟙 _)) _⦋0⦌) (n : ℕ)
    (hn : p.app _ ((toAlgebra qE (g ≫ hC)).app _ ((vertArrows.π₁ _ φ (𝟙 _)).app _ z)) =
      NDelta.pt fun _ => ⦋n⦌)
    (c : C _⦋1⦌) (hc : IsCoCartesianEdge qC c) (hcq : qC.app _ c = NDelta.lastCell n)
    (hcs : C.δ 1 c = (source qC g).app _ ((vertArrows.π₀ _ φ (𝟙 _)).app _ z))
    (R : Δ[1] ⊗ Δ[1] ⟶ E) (hRq : R ≫ qE = fst _ _ ≫ SSet.yonedaEquiv.symm (NDelta.lastCell n))
    (hRc : ∀ ε : Fin 2, IsCoCartesianEdge qE (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ R)))
    (hR₀ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R =
      SSet.yonedaEquiv.symm c ≫ hC)
    (hRs : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        vertArrows.arrow (SSet.const (X := Δ[0]) z) ≫ source qE (g ≫ hC))
    (m : (arrowsFrom (fibreMap hC hh.1 (NDelta.corolla 1))) _⦋0⦌)
    (hm₀ : ((arrowsFrom.base _).app _ m).1 = C.δ 0 c)
    (hma : arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (fibre qE _).ι =
      snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ R)
    (hm : IsFinalOver (arrowsFrom.π (fibreMap hC hh.1 (NDelta.corolla 1))) m) :
    IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ (𝟙 _)) z := by
  have := quasicategory_nDelta_one.{u}
  have hCc := hqC.isCoCartesianFibration
  have hEc := hqE.isCoCartesianFibration
  have := hp.1
  have : Quasicategory A := quasicategory_of_innerFibration p
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hh, fun e he => hh.2 _ (hg.2 e he)⟩
  have := (isIsofibration_toAlgebra (f := g ≫ hC) hp hEc).2.2.1
  have : InnerFibration (φ ≫ toAlgebra qE (g ≫ hC)) := by
    rw [hφ]
    exact (isIsofibration_toAlgebra (f := g) hp hCc).2.2.1
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
  let u₀ := NDelta.markedEdgeAt s
  let v := NDelta.lastCellAt.{u} n
  let N := leftModuleOfFunctor qE (g ≫ hC)
  -- the arrow and its objects
  let x₀ := (vertArrows.π₀ (toAlgebra qE (g ≫ hC)) φ (𝟙 _)).app _ z
  let a : A _⦋0⦌ := (toAlgebra qC g).app _ x₀
  have hz₁ : (toAlgebra qE (g ≫ hC)).app _ ((vertArrows.π₁ _ φ (𝟙 _)).app _ z) = a := by
    have := congrArg (fun k => k.app (op ⦋0⦌) z)
      (vertArrows.π₁_comp_eq (q := toAlgebra qE (g ≫ hC)) (f₀ := φ) (f₁ := 𝟙 N))
    simp only [Category.id_comp, hφ] at this
    simpa only [NatTrans.comp_app_apply] using this
  have ha : p.app _ a = s := by rw [← hz₁, hn]
  let aK : Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    SSet.const ⟨a, (vertex_mem_fibre_iff _ _ _).2 ha⟩
  let a₁ : Δ[0] ⟶ (fibre p s : SSet.{u}) := SSet.const ⟨a, (vertex_mem_fibre_iff _ _ _).2 ha⟩
  let A₁ : Δ[1] ⟶ N := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    vertArrows.arrow (SSet.const (X := Δ[0]) z)
  have hA₁ : A₁ ≫ toAlgebra qE (g ≫ hC) = SSet.const a := by
    rw [Category.assoc, vertArrows.arrow_comp_proj, hφ]
    simp only [const_comp, comp_const]
    rfl
  have hA₁₀ : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ A₁ =
      SSet.const (φ.app _ x₀) := by
    have h := vertArrows.endIncl_zero_arrow (SSet.const (X := Δ[0]) z)
    rw [const_comp] at h
    refine Eq.trans ?_ h
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  -- the span of the source
  let x : Δ[0] ⟶ leftModuleOfFunctor qC g := SSet.const x₀
  let rc : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (fst _ _ ≫ SSet.yonedaEquiv.symm c)
  have hxa : x ≫ toAlgebra qC g = SSet.const a := const_comp _ _
  have hxq : (x ≫ arrow qC g) ≫ (ihom (Δ[1] : SSet.{u})).map qC = 𝟙 _ ≫ u₀ := by
    have h : pullback.snd g (selfTensored.toOperad qC) ≫ selfTensored.toBase qC =
        toAlgebra qC g ≫ p := by
      rw [selfTensored.toBase, toAlgebra, ← hg.1, pullback.condition_assoc]
    simp only [arrow, Category.assoc, selfTensored.ι_map, reassoc_of% h]
    rw [reassoc_of% hxa]
    simp only [u₀, NDelta.markedEdgeAt, SSet.yonedaEquiv_symm_zero, const_comp, Category.id_comp,
      NatTrans.comp_app_apply, ha]
  obtain ⟨σC, hσCl, hσCr, -⟩ := edgeSpans.exists_lift qC u₀ v (𝟙 _) (x ≫ arrow qC g) rc hxq
    (by rw [← curry_natural_right, Category.assoc, SSet.yonedaEquiv_symm_comp, hcq,
      Category.id_comp]; rfl)
    (by rw [curry_arrowEnd, lift_fst_assoc]
        simp only [x, const_comp, yonedaEquiv_symm_app_zero, hcs]
        rfl)
    (fun k => selfTensored.isCoCartesianEdge_vertex ((pullback.snd g _).app _ (x.app _ k)))
    (fun k => by
      rw [ihomEdge_app, uncurry_curry, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hc)
  simp only [u₀] at hσCl hσCr
  let cC : Δ[0] ⟶ moduleChart p qC g s v := pullback.lift a₁ σC (by
    rw [reassoc_of% hσCl, arrow, Category.assoc]
    have h : (selfTensored qC).ι ≫ arrowEnd C 1 = selfTensored.toOperad qC := rfl
    rw [h, ← pullback.condition, ← toAlgebra, reassoc_of% hxa]
    erw [← Category.assoc, const_comp])
  -- the span of the arrow
  have hNq : (A₁ ≫ arrow qE (g ≫ hC)) ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      stdSimplex.isTerminalObj₀.from _ ≫ u₀ := by
    have h : pullback.snd (g ≫ hC) (selfTensored.toOperad qE) ≫ selfTensored.toBase qE =
        toAlgebra qE (g ≫ hC) ≫ p := by
      rw [selfTensored.toBase, toAlgebra, ← hg.comp_proj hh, pullback.condition_assoc]
    simp only [arrow, Category.assoc, selfTensored.ι_map, reassoc_of% h]
    rw [reassoc_of% hA₁]
    simp only [u₀, NDelta.markedEdgeAt, SSet.yonedaEquiv_symm_zero, const_comp, comp_const,
      NatTrans.comp_app_apply, ha]
  let rE : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj E := curry R
  obtain ⟨σE, hσEl, hσEr, -⟩ := edgeSpans.exists_lift qE u₀ v
    (stdSimplex.isTerminalObj₀.from _) (A₁ ≫ arrow qE (g ≫ hC)) rE hNq
    (by rw [← curry_natural_right, hRq]
        change _ = _ ≫ curry _
        rw [← curry_natural_left, whiskerLeft_fst_assoc])
    (by rw [curry_arrowEnd, hRs, Category.assoc]
        simp only [A₁, Category.assoc]
        rfl)
    (fun k => selfTensored.isCoCartesianEdge_vertex ((pullback.snd (g ≫ hC) _).app _ (A₁.app _ k)))
    (fun k => by
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      rw [ihomEdge_app, uncurry_curry]
      exact hRc ε)
  simp only [u₀] at hσEl hσEr
  let cE : Δ[1] ⟶ moduleChart p qE (g ≫ hC) s v := pullback.lift aK σE (by
    rw [reassoc_of% hσEl, arrow, Category.assoc]
    have h : (selfTensored qE).ι ≫ arrowEnd E 1 = selfTensored.toOperad qE := rfl
    simp only [Category.assoc]
    have hA₁' := hA₁
    simp only [A₁, Category.assoc] at hA₁'
    rw [h, ← pullback.condition, ← toAlgebra, reassoc_of% hA₁']
    erw [← Category.assoc, const_comp])
  have hv : v ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := NDelta.lastCellAt_arrowEnd_one n
  obtain ⟨Ψ, hΨ₁, hΨm, hΨr, hΨl⟩ := moduleChart.exists_map (p := p) (s := s) (v := v) hv hh φ
    hφ hφa
  have hstart : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ cE = cC ≫ Ψ := by
    refine pullback.hom_ext ?_ (edgeSpans.hom_ext qE (NDelta.markedEdgeAt s) v ?_ ?_ ?_)
    · simp only [Category.assoc, hΨ₁, cC, cE, pullback.lift_fst, aK, a₁]
      exact comp_const _ _
    · have hl := congrArg (· ≫ arrow qE (g ≫ hC)) hΨm
      simp only [Category.assoc, hφa] at hl
      rw [moduleChart.toModule_arrow, reassoc_of% moduleChart.toModule_arrow] at hl
      simp only [Category.assoc, cE, pullback.lift_snd_assoc, hσEl]
      rw [reassoc_of% hA₁₀, hl]
      simp only [cC, pullback.lift_snd_assoc]
      rw [reassoc_of% hσCl, ← hφa, ← Category.assoc x]
      exact congrArg (· ≫ arrow qE (g ≫ hC)) (const_comp _ _).symm
    · simp only [Category.assoc, cE, pullback.lift_snd_assoc, hσEr]
      rw [hΨr]
      simp only [cC, pullback.lift_snd_assoc, reassoc_of% hσCr, rE, rc]
      rw [← curry_natural_left, ← curry_natural_right]
      refine congrArg curry ?_
      rw [Category.assoc, ← hR₀, ← Category.assoc]
      refine congrArg (· ≫ R) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [Category.assoc, lift_snd, whiskerLeft_snd, comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let w : Δ[0] ⟶ arrowsFrom Ψ := arrowsFrom.mk cC (snd _ _ ≫ cE) (by
    rw [← hstart, ← Category.assoc]
    exact congrArg (· ≫ cE) (by simp))
  -- the product
  have hAq : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p s
  have sqP : Ψ ≫ lift (pullback.fst _ _) (moduleChart.toLast p qE (g ≫ hC) s v hv) =
      lift (pullback.fst _ _) (moduleChart.toLast p qC g s v hv) ≫
        (fibre p s : SSet.{u}) ◁ fibreMap hC hh.1 (NDelta.corolla 1) := by
    rw [comp_lift, hΨ₁, hΨl, lift_whiskerLeft]
  have hlast : IsFinalOver (arrowsFrom.π Ψ) (SSet.yonedaEquiv w) := by
    refine (arrowsFrom.isFinalOver_map_iff sqP
      (moduleChart.rlp_toProd hv hg.1 (edgeSpans.rlp_toEnds_lastCell hqC n))
      (moduleChart.rlp_toProd hv (hg.comp_proj hh) (edgeSpans.rlp_toEnds_lastCell hqE n)) _).1
      (arrowsFrom.isFinalOver_whiskerLeft _ ?_ ?_)
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
        arrowsFrom.homotopy_map, arrowsFrom.homotopy_mk]
      simp only [Category.assoc, lift_fst, cE, pullback.lift_fst, lift_snd_assoc,
        Category.id_comp, aK]
      refine (congrArg (SSet.IsInvertibleEdge _) ?_).mpr
        ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (X := (fibre p s : SSet.{u}))
          (⟨a, (vertex_mem_fibre_iff _ _ _).2 ha⟩ : (fibre p s : SSet.{u}) _⦋0⦌)))
      refine (congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans
        ((SSet.yonedaEquiv_comp (𝟙 Δ[1]) _).trans ?_)
      exact const_app_one (A := (Δ[1] : SSet.{u})) _ (SSet.yonedaEquiv (𝟙 _))
    · refine (congrArg (IsFinalOver (arrowsFrom.π (fibreMap hC hh.1 (NDelta.corolla 1)))) ?_).mpr hm
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      refine (congrArg SSet.yonedaEquiv (?_ : _ = SSet.const (X := Δ[0]) m)).trans
        (SSet.yonedaEquiv_const m)
      refine arrowsFrom.hom_ext ?_ ((cancel_mono (fibre qE (NDelta.corolla 1)).ι).1 ?_)
      · rw [← cancel_mono (fibre qC (NDelta.corolla 1)).ι]
        simp only [Category.assoc, arrowsFrom.map_base, reassoc_of% arrowsFrom.map_base sqP,
          lift_snd_assoc, moduleChart.toLast_ι]
        simp only [w, ← Category.assoc, arrowsFrom.mk_base]
        simp only [Category.assoc, cC, pullback.lift_snd_assoc, reassoc_of% hσCr, rc,
          curry_arrowEnd, lift_fst_assoc, const_comp, yonedaEquiv_symm_app_one, ← hm₀]
        rfl
      · rw [hma, arrowsFrom.homotopy_map, arrowsFrom.homotopy_map, arrowsFrom.homotopy_mk]
        simp only [Category.assoc, lift_snd_assoc, moduleChart.toLast_ι]
        simp only [cE, pullback.lift_snd_assoc, reassoc_of% hσEr, rE, curry_arrowEnd]
  -- the fibres of the tensored infinity-categories
  have hφp : φ ≫ toAlgebra qE (g ≫ hC) ≫ p = toAlgebra qC g ≫ p := by rw [reassoc_of% hφ]
  have sqF : Ψ ≫ moduleChart.toFibre p qE (g ≫ hC) s v =
      moduleChart.toFibre p qC g s v ≫ fibreMap φ hφp s := by
    rw [← cancel_mono (fibre _ s).ι]
    simp only [Category.assoc, moduleChart.toFibre_ι, hΨm]
    rw [show fibreMap φ hφp s ≫ (fibre (toAlgebra qE (g ≫ hC) ≫ p) s).ι = (fibre _ s).ι ≫ φ from
      Subcomplex.lift_ι _ _, reassoc_of% moduleChart.toFibre_ι]
  have hfib := (arrowsFrom.isFinalOver_map_iff sqF
    (moduleChart.rlp_toFibre hCc hg.1 (NDelta.markedEdgeAt_lastCellAt n))
    (moduleChart.rlp_toFibre hEc (hg.comp_proj hh) (NDelta.markedEdgeAt_lastCellAt n)) _).2 hlast
  refine vertArrows.isFinalOver_of_toBase p (vertArrows.isFinalOver_of_fibre_over hφp
    (hgE.isCoCartesianFibration_module hp hEc) (hg.isCoCartesianFibration_module hp hCc)
    (fun e he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hφ hφa hh hg hp hCc hEc he) _
    ?_ _ ?_ ?_ hfib)
  · rw [← NatTrans.comp_app_apply (vertArrows.toBase p), vertArrows.toBase_π₁,
      NatTrans.comp_app_apply, hn]
  · rw [← NatTrans.comp_app_apply (vertArrows.toBase p), vertArrows.toBase_π₀]
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, arrowsFrom.map_base]
    simp only [w, ← Category.assoc, arrowsFrom.mk_base]
    change (SSet.yonedaEquiv (cC ≫ moduleChart.toFibre p qC g s v)).1 = x₀
    refine (SSet.yonedaEquiv_comp (cC ≫ moduleChart.toFibre p qC g s v)
      (fibre (toAlgebra qC g ≫ p) s).ι).symm.trans ?_
    rw [Category.assoc, moduleChart.toFibre_ι]
    refine (congrArg SSet.yonedaEquiv (?_ : _ = x)).trans (SSet.yonedaEquiv_const _)
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qC).ι).1 ?_)
    · change (cC ≫ _) ≫ toAlgebra qC g = x ≫ toAlgebra qC g
      rw [Category.assoc, moduleChart.toModule_toAlgebra, hxa]
      simp only [cC, pullback.lift_fst_assoc, a₁]
      rfl
    · simp only [Category.assoc]
      change cC ≫ moduleChart.toModule p qC g s v ≫ arrow qC g = x ≫ arrow qC g
      rw [moduleChart.toModule_arrow]
      simp only [cC, pullback.lift_snd_assoc, hσCl]
  · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      arrowsFrom.homotopy_map, arrowsFrom.homotopy_mk, ← const_comp z (vertArrows.toBase p),
      vertArrows.arrow_toBase]
    simp only [Category.assoc, moduleChart.toFibre_ι]
    have : cE ≫ moduleChart.toModule p qE (g ≫ hC) s v = A₁ := by
      refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE).ι).1 ?_)
      · change (cE ≫ _) ≫ toAlgebra qE (g ≫ hC) = A₁ ≫ toAlgebra qE (g ≫ hC)
        rw [Category.assoc, moduleChart.toModule_toAlgebra, hA₁]
        simp only [cE, pullback.lift_fst_assoc, aK]
        rfl
      · simp only [Category.assoc]
        change cE ≫ moduleChart.toModule p qE (g ≫ hC) s v ≫ arrow qE (g ≫ hC) =
          A₁ ≫ arrow qE (g ≫ hC)
        rw [moduleChart.toModule_arrow]
        simp only [cE, pullback.lift_snd_assoc, hσEl]
    rw [this]
    simp only [A₁, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

end InfinityCat
