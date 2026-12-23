import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleFinal
import Canon.InfinityCat.IntegralTransform
import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction

/-!
# The counit of a linear adjunction gives values of a right adjoint

Let a monoidal functor `hC : C ⟶ E` induce `φ` on infinity-categories tensored over `A`.  Over
`[0]` the marked sources identify the map of underlying infinity-categories of `φ` with the one
of `hC`, through charts that are trivially fibred over both.  So an arrow out of a value of `φ`
that is final over its target has as marked arrow a value of a right adjoint of `hC`, and so do
the components of the counit of an adjunction of linear functors.

## Main results

* `InfinityCat.IsRightAdjointValue.of_isFinalOver`
* `InfinityCat.leftModuleOfFunctor.isRightAdjointValue_source`
* `InfinityCat.IsLinearAdjunction.isRightAdjointValue`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- An arrow out of a value of `F` that is final over its target is a strongly final object
over that target. -/
theorem arrowsFrom.isStronglyFinal_ofArrow {C D : SSet.{u}} {F : C ⟶ D}
    {m : (arrowsFrom F) _⦋0⦌} (hm : IsFinalOver (π F) m) :
    IsStronglyFinal (overObjects.ofArrow m) := by
  intro n σ hσ
  let d := (π F).app _ m
  let toArrows : overObjects F d ⟶ arrowsFrom F :=
    mk (overObjects.base F d) (overObjects.homotopy (𝟙 _))
      (by rw [overObjects.ι₀_homotopy, Category.id_comp])
  have hπ : toArrows ≫ π F = SSet.const d := by
    rw [← ι₁_homotopy, homotopy_mk, overObjects.ι₁_homotopy]
  have hhom : ∀ {Z : SSet.{u}} (f : Z ⟶ overObjects F d),
      homotopy (f ≫ toArrows) = overObjects.homotopy f := fun f => by
    rw [homotopy_comp, homotopy_mk, ← overObjects.homotopy_comp, Category.comp_id]
  have hlast : toArrows.app _ (overObjects.ofArrow m) = m := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((SSet.yonedaEquiv.eq_symm_apply).1
      (hom_ext ?_ ?_))
    · rw [Category.assoc, mk_base, overObjects.mk_base]
    · rw [hhom, overObjects.homotopy_mk]
  obtain ⟨l, hlσ, hlτ⟩ := hm n (σ ≫ toArrows) (SSet.const d)
    (by rw [Category.assoc, hπ, comp_const, comp_const])
    ((congrArg (toArrows.app _) hσ).trans hlast)
  refine ⟨overObjects.mk (l ≫ base F) (homotopy l) (ι₀_homotopy l)
    (by rw [ι₁_homotopy, hlτ]), overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, overObjects.mk_base, reassoc_of% hlσ, mk_base]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← homotopy_comp, hlσ, hhom]

variable {A C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C} {hC : C ⟶ E}

/-- An arrow of underlying infinity-categories out of a value of `hC` that is final over its
target is a value of a right adjoint of `hC`. -/
theorem IsRightAdjointValue.of_isFinalOver [InnerFibration qE] [InnerFibration qC]
    {h : hC ≫ qE = qC} {m : (arrowsFrom (fibreMap hC h (NDelta.corolla 1))) _⦋0⦌}
    (hm : IsFinalOver (arrowsFrom.π (fibreMap hC h (NDelta.corolla 1))) m) :
    IsRightAdjointValue hC h ((arrowsFrom.base _).app _ m).1
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (deltaUnderlying 1 qE).ι)) := by
  let F := fibreMap hC h (NDelta.corolla.{u} 1)
  let y := (arrowsFrom.π F).app _ m
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hy : (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})) =
      SSet.yonedaEquiv.symm y := (SSet.yonedaEquiv_symm_zero y).symm
  have key : ∀ (t : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})), t = SSet.yonedaEquiv.symm y →
      ∃ z : (pullback (altSliceOver.forget t) F : SSet.{u}) _⦋0⦌, SSet.IsHomTerminal _ z ∧
        (pullback.snd (altSliceOver.forget t) F).app _ z = (arrowsFrom.base F).app _ m ∧
        lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
            ((pullback.fst (altSliceOver.forget t) F).app _ z).1.1 =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
            arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) := by
    rintro t rfl
    let e := pullbackSymmetry F (altSliceOver.forget (SSet.yonedaEquiv.symm y))
    let u : (overObjects F y) _⦋0⦌ := overObjects.ofArrow m
    have hu : IsStronglyFinal u := arrowsFrom.isStronglyFinal_ofArrow hm
    have := quasicategory_overObjects F y
    have hq : Quasicategory (pullback (altSliceOver.forget (SSet.yonedaEquiv.symm y)) F :
        SSet.{u}) :=
      ((LiftsHomotopiesFromOne.altSliceOver_forget y).of_isPullback
        (IsPullback.of_hasPullback (altSliceOver.forget (SSet.yonedaEquiv.symm y)) F)).quasicategory
    refine ⟨e.hom.app _ u, (isStronglyFinal_iff_isHomTerminal _).1 (IsStronglyFinal.app_of_isIso hu), ?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_snd]
      change (overObjects.base F y).app _ u = _
      exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (overObjects.mk_base _ _ _ _)).trans ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg _ (Equiv.apply_symm_apply _ _))))
    · have h₁ : overObjects.homotopy (SSet.yonedaEquiv.symm u) =
          arrowsFrom.homotopy (SSet.yonedaEquiv.symm m) :=
        (congrArg overObjects.homotopy (SSet.yonedaEquiv.symm_apply_apply _)).trans
          (overObjects.homotopy_mk _ _ _ _)
      rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_fst, ← SSet.yonedaEquiv_symm_zero m,
        ← h₁, overObjects.homotopy, SSet.yonedaEquiv_symm_comp,
        altSliceOver.yonedaEquiv_symm_whiskerRight_cocone, lift_whiskerRight_assoc, comp_lift,
        Category.comp_id]
  obtain ⟨z, hz, hzc, hze⟩ := key _ hy
  refine ⟨y, z, hz, congrArg Subtype.val hzc, congrArg SSet.yonedaEquiv ?_⟩
  rw [← Category.assoc, hze, Category.assoc]

namespace leftModuleOfFunctor

/-- The marked source, as a section of the chart over the fibre at `[0]` whose second edge is
degenerate. -/
theorem exists_section_moduleChart (hqC : IsCoCartesianFibration qC) (hg : g ≫ qC = p) :
    ∃ sec : (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶
        moduleChart p qC g (NDelta.pt fun _ => ⦋0⦌) (NDelta.lastCellAt 0),
      sec ≫ moduleChart.toFibre p qC g _ _ = 𝟙 _ ∧
        sec ≫ pullback.snd _ _ ≫
            edgeSpans.right qC (NDelta.markedEdgeAt (NDelta.pt fun _ => ⦋0⦌))
              (NDelta.lastCellAt 0) =
          curry (snd _ _ ≫ (tensoredUnderlying p (toAlgebra qC g)).ι ≫ source qC g) ∧
        sec ≫ moduleChart.toLast p qC g _ _ (NDelta.lastCellAt_arrowEnd_one 0) =
          fibreSource hg 0 := by
  have := quasicategory_nDelta_one.{u}
  have := hqC.1
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let T := (tensoredUnderlying p (toAlgebra qC g) : SSet.{u})
  let i : T ⟶ leftModuleOfFunctor qC g := (tensoredUnderlying p (toAlgebra qC g)).ι
  have hi : i ≫ toAlgebra qC g ≫ p = SSet.const n₀ := fibre_ι_comp _ _
  let r : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (snd _ _ ≫ i ≫ source qC g)
  have hid : SSet.yonedaEquiv.symm (NDelta.lastCell.{u} 0) = SSet.const (NDelta.corolla 1) := by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one]
    have e : (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last 0))) =
        Edge.id (NDelta.corolla.{u} 1) := by
      refine (congrArg NDelta.edgeOfHom (?_ : _ = 𝟙 ⦋1⦌)).trans (nerve.edgeMk_id _)
      ext i : 3
      fin_cases i <;> rfl
    exact congrArg Edge.edge e
  have hl : (i ≫ arrow qC g) ≫ (ihom (Δ[1] : SSet.{u})).map qC =
      stdSimplex.isTerminalObj₀.from T ≫ NDelta.markedEdgeAt n₀ := by
    simp only [arrow, Category.assoc, selfTensored.ι_map, reassoc_of% snd_toBase hg]
    rw [reassoc_of% hi]
    simp only [NDelta.markedEdgeAt, SSet.yonedaEquiv_symm_zero, const_comp, comp_const]
  have hr : r ≫ (ihom (Δ[1] : SSet.{u})).map qC =
      stdSimplex.isTerminalObj₀.from T ≫ NDelta.lastCellAt 0 := by
    rw [NDelta.lastCellAt, ← curry_natural_right, ← curry_natural_left]
    refine congrArg curry ?_
    simp only [Category.assoc, source_comp hg, reassoc_of% hi, hid, const_comp, comp_const]
    exact congrArg SSet.const (NDelta.addMarked_pt.{u} 0)
  obtain ⟨σ, hσl, hσr, -⟩ := edgeSpans.exists_lift qC (NDelta.markedEdgeAt n₀)
    (NDelta.lastCellAt 0) (stdSimplex.isTerminalObj₀.from T) (i ≫ arrow qC g) r hl hr
    (by
      rw [curry_arrowEnd, lift_snd_assoc, Category.id_comp, Category.assoc]
      rfl)
    (fun k => selfTensored.isCoCartesianEdge_vertex ((pullback.snd g _).app _ (i.app _ k)))
    (fun k => by
      rw [ihomEdge_app, uncurry_curry, lift_snd_assoc, const_comp, SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ hqC.1 _)
  let sec : T ⟶ moduleChart p qC g n₀ (NDelta.lastCellAt 0) :=
    pullback.lift (fibreMap (toAlgebra qC g) rfl n₀) σ (by
      rw [reassoc_of% hσl, ← Category.assoc, fibreMap, Subcomplex.lift_ι, arrow]
      simp only [Category.assoc]
      exact congrArg (i ≫ ·) pullback.condition)
  refine ⟨sec, ?_, ?_, ?_⟩
  · rw [← cancel_mono (fibre _ n₀).ι, Category.assoc, moduleChart.toFibre_ι, Category.id_comp]
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qC).ι).1 ?_)
    · change (sec ≫ moduleChart.toModule p qC g n₀ _) ≫ toAlgebra qC g = i ≫ toAlgebra qC g
      rw [Category.assoc, moduleChart.toModule_toAlgebra, pullback.lift_fst_assoc]
      exact Subcomplex.lift_ι _ _
    · simp only [Category.assoc]
      exact (congrArg (sec ≫ ·) (moduleChart.toModule_arrow _ _ _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans hσl)
  · rw [pullback.lift_snd_assoc, hσr]
  · refine (cancel_mono (deltaUnderlying 1 qC).ι).1 (Eq.trans ?_ (fibreMapTo_ι _ _ _).symm)
    rw [Category.assoc, moduleChart.toLast_ι, pullback.lift_snd_assoc, reassoc_of% hσr,
      curry_arrowEnd, lift_snd_assoc, Category.id_comp]

variable {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}

/-- A final arrow out of a value of `φ` on underlying infinity-categories has as marked arrow a
value of a right adjoint of `hC`. -/
theorem isRightAdjointValue_source (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g)
    (hhC : IsMonoidalFunctor qC qE hC)
    (hφl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qE (g ≫ hC)) φ)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (z : (arrowsFrom hφl.underlying) _⦋0⦌) (hz : IsFinalOver (arrowsFrom.π hφl.underlying) z) :
    IsRightAdjointValue hC hhC.1
      ((source qC g).app _ ((arrowsFrom.base _).app _ z).1)
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        arrowsFrom.homotopy (SSet.const (X := Δ[0]) z) ≫
          (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι ≫ source qE (g ≫ hC))) := by
  have := quasicategory_nDelta_one.{u}
  have hA := hp.isCoCartesianFibration
  have hCc := hqC.isCoCartesianFibration
  have hEc := hqE.isCoCartesianFibration
  have := hA.1
  have := hCc.1
  have := hEc.1
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let v := NDelta.lastCellAt.{u} 0
  have hv : v ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := NDelta.lastCellAt_arrowEnd_one 0
  have hgE : (g ≫ hC) ≫ qE = p := hg.comp_proj hhC
  -- the charts are trivially fibred over the underlying infinity-categories
  have hrlp : ∀ {D : SSet.{u}} {qD : D ⟶ NDelta.{u} 1} {k : A ⟶ D} (hD : IsDeltaMonoidal 1 qD)
      (hk : k ≫ qD = p),
      (MorphismProperty.monomorphisms SSet.{u}).rlp (moduleChart.toLast p qD k n₀ v hv) := by
    intro D qD k hD hk
    have := hD.isCoCartesianFibration.1
    have : Quasicategory (fibre p n₀ : SSet.{u}) := quasicategory_fibre _ _
    have : Quasicategory (fibre qD (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
    have := quasicategory_tensor (X := (fibre p n₀ : SSet.{u}))
      (Y := (fibre qD (NDelta.corolla 1) : SSet.{u}))
    have h₂ := (isIsofibration_snd (fibre p n₀ : SSet.{u}) (fibre qD (NDelta.corolla 1)))
      |>.rlp_monomorphisms_of_isCategoricalEquivalence (hp.isCategoricalEquivalence_snd_pt_zero _)
    have h₁ := moduleChart.rlp_toProd (s := n₀) (v := v) hv hk (edgeSpans.rlp_toEnds_lastCell hD 0)
    have := MorphismProperty.comp_mem _ _ _ h₁ h₂
    rwa [lift_snd] at this
  obtain ⟨Ψ, hΨ₁, hΨm, hΨr, hΨl⟩ := moduleChart.exists_map (p := p) (s := n₀) (v := v) hv hhC φ
    hφl.1 hφa
  obtain ⟨secC, hsC, hsCr, hsCl⟩ := exists_section_moduleChart hCc hg.1
  obtain ⟨secE, hsE, hsEr, hsEl⟩ := exists_section_moduleChart hEc hgE
  -- the three squares
  have hU : hφl.underlying ≫ (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι =
      (tensoredUnderlying p (toAlgebra qC g)).ι ≫ φ := by
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  have w₁ : Ψ ≫ moduleChart.toFibre p qE (g ≫ hC) n₀ v =
      moduleChart.toFibre p qC g n₀ v ≫ hφl.underlying := by
    rw [← cancel_mono (fibre _ n₀).ι, Category.assoc, moduleChart.toFibre_ι, hΨm, Category.assoc]
    exact (congrArg (_ ≫ ·) hU).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ) (moduleChart.toFibre_ι _ _ _ _ _))) |>.symm
  have hsec : ∀ {D : SSet.{u}} {qD : D ⟶ NDelta.{u} 1} {k : A ⟶ D}
      (s : (tensoredUnderlying p (toAlgebra qD k) : SSet.{u}) ⟶ moduleChart p qD k n₀ v),
      s ≫ moduleChart.toFibre p qD k n₀ v = 𝟙 _ →
      s ≫ moduleChart.toModule p qD k n₀ v = (tensoredUnderlying p (toAlgebra qD k)).ι :=
    fun s hs => by rw [← moduleChart.toFibre_ι, ← Category.assoc, hs, Category.id_comp]
  have w₀ : hφl.underlying ≫ secE = secC ≫ Ψ := by
    refine pullback.hom_ext ((cancel_mono (fibre p n₀).ι).1 ?_)
      (edgeSpans.hom_ext qE (NDelta.markedEdgeAt n₀) v ?_ ?_
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · simp only [Category.assoc]
      rw [← moduleChart.toModule_toAlgebra, reassoc_of% hsec secE hsE, reassoc_of% hU, hφl.1,
        reassoc_of% hΨm, hφl.1, reassoc_of% hsec secC hsC]
    · simp only [Category.assoc]
      rw [← moduleChart.toModule_arrow, reassoc_of% hsec secE hsE, reassoc_of% hU, hφa,
        reassoc_of% hΨm, reassoc_of% hsec secC hsC, hφa]
    · simp only [Category.assoc]
      rw [hΨr, reassoc_of% hsCr, hsEr, ← curry_natural_left, ← curry_natural_right]
      refine congrArg curry ?_
      simp only [whiskerLeft_snd_assoc, Category.assoc]
      rw [reassoc_of% hU, IsMonoidalFunctor.moduleMap_source hφa]
  have hz₁ : IsFinalOver (arrowsFrom.π Ψ) ((arrowsFrom.map w₀).app _ z) := by
    refine (arrowsFrom.isFinalOver_map_iff w₁
      (moduleChart.rlp_toFibre hCc hg.1 (NDelta.markedEdgeAt_lastCellAt 0))
      (moduleChart.rlp_toFibre hEc hgE (NDelta.markedEdgeAt_lastCellAt 0)) _).1 ?_
    have e : arrowsFrom.map w₀ ≫ arrowsFrom.map w₁ = 𝟙 _ := by
      refine arrowsFrom.hom_ext ?_ ?_
      · rw [Category.assoc, arrowsFrom.map_base, reassoc_of% arrowsFrom.map_base w₀, hsC,
          Category.comp_id, Category.id_comp]
      · rw [arrowsFrom.homotopy_map, ← Category.id_comp (arrowsFrom.map w₀),
          arrowsFrom.homotopy_map, Category.assoc, hsE, Category.comp_id]
    rwa [← NatTrans.comp_app_apply, e]
  have hz₂ := (arrowsFrom.isFinalOver_map_iff hΨl (hrlp hqC hg.1) (hrlp hqE hgE) _).2 hz₁
  have hv' := IsRightAdjointValue.of_isFinalOver (h := hhC.1) hz₂
  have hc : ((arrowsFrom.base _).app _ ((arrowsFrom.map hΨl).app _
      ((arrowsFrom.map w₀).app _ z))).1 = (source qC g).app _ ((arrowsFrom.base _).app _ z).1 := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, arrowsFrom.map_base,
      reassoc_of% arrowsFrom.map_base w₀, hsCl]
    exact congrArg (fun k : (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶ C =>
      k.app (op ⦋0⦌) ((arrowsFrom.base hφl.underlying).app _ z))
      (fibreMapTo_ι (source qC g) (source_comp hg.1) (NDelta.addMarked_pt.{u} 0))
  rw [hc] at hv'
  convert hv' using 2
  rw [← const_comp (X := Δ[0]), arrowsFrom.homotopy_map, ← const_comp (X := Δ[0]),
    arrowsFrom.homotopy_map]
  simp only [Category.assoc]
  rw [reassoc_of% hsEl]
  exact congrArg (fun k => lift _ _ ≫ arrowsFrom.homotopy _ ≫ k) (fibreMapTo_ι _ _ _).symm

end leftModuleOfFunctor

open leftModuleOfFunctor in
/-- **The counit of a linear adjunction exhibits values of a right adjoint.** -/
theorem IsLinearAdjunction.isRightAdjointValue (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g)
    (hhC : IsMonoidalFunctor qC qE hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (n : (leftModuleOfFunctor qE (g ≫ hC)) _⦋0⦌)
    (hn : (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌)) :
    IsRightAdjointValue hC hhC.1 ((source qC g).app _ (R.app _ n))
      (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ adj.counit ≫ source qE (g ≫ hC))) := by
  obtain ⟨hφ, hR, hη, hε, ⟨σ, hσ, hσ'⟩, τ, hτ, hτ'⟩ := hadj
  have hA := hp.isCoCartesianFibration
  have := (hg.isCoCartesianFibration_module hA hqC.isCoCartesianFibration).1
  have := (IsMonoidalFunctor.isCoCartesianFibration_module
    (⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩ : IsMonoidalFunctor p qE (g ≫ hC))
    hA hqE.isCoCartesianFibration).1
  have := quasicategory_nDelta_one.{u}
  let rM := toAlgebra qC g ≫ p
  let rN := toAlgebra qE (g ≫ hC) ≫ p
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have : Quasicategory (fibre rM n₀ : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre rN n₀ : SSet.{u}) := quasicategory_fibre _ _
  have hRf : R ≫ rM = rN := by rw [← Category.assoc]; exact congrArg (· ≫ p) hR.1
  obtain ⟨adj', hadj'⟩ := exists_adjunction_fibreMap (qC := rM) (qD := rN)
    (by rw [← Category.assoc]; exact congrArg (· ≫ p) hφ.1)
    hRf adj
    (by rw [← Category.assoc, hη, Category.assoc]) (by rw [← Category.assoc, hε, Category.assoc])
    ⟨σ, by rw [← Category.assoc, hσ, Category.assoc], hσ'⟩
    ⟨τ, by rw [← Category.assoc, hτ, Category.assoc], hτ'⟩ n₀
  let n' : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) _⦋0⦌ :=
    ⟨n, (vertex_mem_fibre_iff _ _ _).2 hn⟩
  let u := adj'.counitObject n'
  obtain ⟨z, hzb, hzh, hzf⟩ : ∃ z : (arrowsFrom hφ.underlying) _⦋0⦌,
      ((arrowsFrom.base hφ.underlying).app _ z).1 = R.app _ n ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          arrowsFrom.homotopy (SSet.const (X := Δ[0]) z) =
        lift (SSet.const n') (𝟙 _) ≫ adj'.counit ∧
      IsFinalOver (arrowsFrom.π hφ.underlying) z := by
    let f := SSet.yonedaEquiv.symm u
    let k := arrowsFrom.mk (f ≫ overObjects.base _ n') (overObjects.homotopy f)
      (overObjects.ι₀_homotopy f)
    have hk : (SSet.const (X := Δ[0]) (SSet.yonedaEquiv k)) = k := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hkπ : (arrowsFrom.π hφ.underlying).app _ (SSet.yonedaEquiv k) = n' :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        ((arrowsFrom.ι₁_homotopy k).symm.trans ((congrArg (ι₁ ≫ ·)
          (arrowsFrom.homotopy_mk _ _ _)).trans (overObjects.ι₁_homotopy _)))).trans
        (SSet.yonedaEquiv.eq_symm_apply.1 (SSet.yonedaEquiv_symm_zero n').symm))
    refine ⟨SSet.yonedaEquiv k, ?_, ?_, arrowsFrom.isFinalOver_of_isStronglyFinal u _ hkπ
      (adj'.isStronglyFinal_counitObject n') ?_ ?_⟩
    · refine (congrArg Subtype.val (?_ : (arrowsFrom.base hφ.underlying).app _ (SSet.yonedaEquiv k) =
        (fibreMap R hRf n₀).app _ n')).trans rfl
      exact ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv ((arrowsFrom.mk_base _ _ _).trans
          ((congrArg (· ≫ overObjects.base _ n') (SSet.yonedaEquiv.symm_apply_apply _)).trans
            (overObjects.mk_base _ _ _ _)))).trans
          (SSet.yonedaEquiv.eq_symm_apply.1 (SSet.yonedaEquiv_symm_zero _).symm)))
    · exact (congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ ·)
        ((congrArg arrowsFrom.homotopy hk).trans ((arrowsFrom.homotopy_mk _ _ _).trans
          ((congrArg overObjects.homotopy (SSet.yonedaEquiv.symm_apply_apply _)).trans
            (overObjects.homotopy_mk _ _ _ _))))).trans
        ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun c => lift c (𝟙 _) ≫ adj'.counit)
          ((const_comp _ _).trans (congrArg SSet.const (const_app_vertex _ _)))))
    · exact (congrArg (· ≫ arrowsFrom.base _) (SSet.yonedaEquiv.symm_apply_apply k)).trans
        (arrowsFrom.mk_base _ _ _)
    · exact (congrArg arrowsFrom.homotopy (SSet.yonedaEquiv.symm_apply_apply k)).trans
        (arrowsFrom.homotopy_mk _ _ _)
  have hv := isRightAdjointValue_source hp hqC hqE hg hhC hφ hφa z hzf
  rw [hzb] at hv
  convert hv using 2
  rw [reassoc_of% hzh]
  refine Eq.trans ?_ (congrArg (lift (SSet.const n') (𝟙 _) ≫ · ≫ source qE (g ≫ hC))
    hadj'.symm) |>.trans (by simp only [Category.assoc]; rfl)
  rw [Category.assoc, lift_whiskerRight_assoc, const_comp]
  rfl

end InfinityCat
