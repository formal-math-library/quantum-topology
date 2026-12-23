import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Underlying
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctor
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.SelfEdges
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnitTensor
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LinearTransform.Evaluation
import Canon.Lemmas.InfinityCat.LinearTransform.Restriction
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# The free tensored infinity-category of rank one

For a monoidal functor `g : A ⟶ C` evaluation at a unit object is an equivalence from the linear
functors out of `A`, tensored over itself, to the underlying infinity-category of `C` (Lurie,
*Higher algebra*, 4.2.4.2 and 4.2.4.8).  Its inverse sends `c` to `a ↦ g a ⊗ c`: for a linear `G`
the edges of `A` over itself that tensor the marked object with the unit and go to it exhibit the
values of `G`, after tensoring with the unit, as the tensors of `g a` and the value at the unit.

## Main results

* `InfinityCat.IsDeltaMonoidal.exists_unit_underlying`: a unit object of `A` over itself.
* `InfinityCat.IsDeltaMonoidal.exists_unit_endofunctor`: tensoring with it, a linear equivalence.
* `InfinityCat.IsMonoidalFunctor.areEquivalentMaps_unit`: units go to units.
* `InfinityCat.IsMonoidalFunctor.isEquivalence_evalAt_unit`: **evaluation at the unit is an
  equivalence**.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {g : A ⟶ C}
  {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
  {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
  {u₀ : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}

/-- A monoidal infinity-category over itself has an underlying object with a unit as marked
object. -/
theorem IsDeltaMonoidal.exists_unit_underlying (hp : IsDeltaMonoidal 1 p) :
    ∃ (U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}))
      (y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌)
      (u₀ : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌),
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U ∧
        (leftModuleOfFunctor.source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1 := by
  have hc := hp.isCoCartesianFibration
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  obtain ⟨F, -, -, -, G, -, -⟩ := hp.segal fun _ => ⦋0⦌
  let y := SSet.yonedaEquiv
    ((Pi.lift isEmptyElim : Δ[0] ⟶ ∏ᶜ fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋0⦌ =>
      (deltaUnderlying 1 p : SSet.{u})) ≫ G)
  obtain ⟨σ, -, hστ, hσs⟩ := selfTensored.exists_extension hc
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (SSet.const (U.app _ y).1)
    (Subcomplex.isInitialBot.hom_ext _ _)
    (by
      rw [const_comp, const_comp, NDelta.addMarked_pt.{u} 0]
      exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 (U.app _ y).2))
    (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨U, y, ⟨selfTensored.toModule.app _ (SSet.yonedaEquiv σ),
    (vertex_mem_fibre_iff _ _ _).2 ?_⟩, hU, ?_⟩
  · rw [← NatTrans.comp_app_apply, selfTensored.toModule_toAlgebra_assoc, ← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv hστ).trans (SSet.yonedaEquiv_const _)
  · rw [← NatTrans.comp_app_apply, selfTensored.toModule_source, ← SSet.yonedaEquiv_comp, hσs,
      SSet.yonedaEquiv_const]
    rfl

open leftModuleOfFunctor in
/-- **Tensoring with the unit.** The end of the edges that tensor the marked object with a unit
is a linear endofunctor that is an equivalence on the underlying infinity-category. -/
theorem IsDeltaMonoidal.exists_unit_endofunctor (hp : IsDeltaMonoidal 1 p)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (leftModuleOfFunctor.source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1) :
    ∃ (P : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor p (𝟙 A))
      (e e' : leftModuleOfFunctor p (𝟙 A) ⟶
        (ihom (Δ[1] : SSet.{u})).obj (leftModuleOfFunctor p (𝟙 A)))
      (hP : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra p (𝟙 A)) P),
      IsEquivalence hP.underlying ∧
      e ≫ arrowEnd _ 1 = P ∧
      e ≫ (ihom (Δ[1] : SSet.{u})).map (toAlgebra p (𝟙 A)) = arrow p (𝟙 A) ∧
      (∀ x, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) (ihomEdge (e.app _ x))) ∧
      e' ≫ arrowEnd _ 0 = e ≫ arrowEnd _ 0 ∧ e' ≫ arrowEnd _ 1 = SSet.const u₀.1 ∧
      e' ≫ (ihom (Δ[1] : SSet.{u})).map (toAlgebra p (𝟙 A) ≫ p) =
        (toAlgebra p (𝟙 A) ≫ p) ≫ NDelta.lastVertexArrow ∧
      ∀ x, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) (ihomEdge (e'.app _ x)) := by
  have hc := hp.isCoCartesianFibration
  have hid := IsMonoidalFunctor.id p
  obtain ⟨P, e, R, hP, he₁, her, hec, hRp, hR₀, hR₁, hRc, hval⟩ :=
    selfTensored.exists_action_edges hp (U.app _ y)
  let τ := toAlgebra p (𝟙 A) ≫ p
  have ha : (e ≫ arrowEnd _ 0) ≫ toAlgebra p (𝟙 A) ≫ p = τ ≫ NDelta.addMarked := by
    rw [Category.assoc, ← reassoc_of% map_arrowEnd (toAlgebra p (𝟙 A)) (0 : Fin 2),
      reassoc_of% her]
    exact source_comp hid.1
  obtain ⟨e', he'₀, he'₁, he'm, he'c⟩ := selfTensored.exists_top_edges hc (e ≫ arrowEnd _ 0) τ ha u₀ R hRp
    (by rw [Category.assoc, hR₀]) (by rw [hR₁, hu]) hRc
  refine ⟨P, e, e', hP, ?_, he₁, her, hec, he'₀, he'₁, he'm, he'c⟩
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  have := hc.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := (hid.isCoCartesianFibration_module hc hc).1
  have : Quasicategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have h1 : AreEquivalentMaps (hP.underlying ≫ fibreSource hid.1 0) (fibreSource hid.1 0) := by
    refine (hval hT).trans ?_
    have h := (hT.areEquivalentMaps_unit_right hU (SSet.const y)).precomp (fibreSource hid.1 0)
    have e₂ : fibreSource hid.1 0 ≫ lift (𝟙 _) (SSet.const y ≫ U) ≫ T =
        lift (fibreSource hid.1 0) (SSet.const (U.app _ y)) ≫ T := by
      erw [← Category.assoc, comp_lift, Category.comp_id, const_comp]
    exact (AreEquivalentMaps.of_eq e₂.symm).trans (h.trans (.of_eq (Category.comp_id _)))
  have h0 := isCategoricalEquivalence_fibreSource_zero hp hp hid
  exact ((isEquivalence_iff_isCategoricalEquivalence _).2 h0).of_comp_right
    ((isEquivalence_iff_isCategoricalEquivalence _).2 (h0.congr_areEquivalentMaps h1.symm))

namespace IsMonoidalFunctor

open leftModuleOfFunctor

/-- A family of linear functors out of `A` over itself gives data of integral transforms: at an
object and a parameter the value at the edges to the tensor with the unit and to the unit. -/
theorem exists_freeData (hqC : IsDeltaMonoidal 1 qC) (hp : IsDeltaMonoidal 1 p)
    (hg : IsMonoidalFunctor p qC g)
    {P : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor p (𝟙 A)}
    (hP : P ≫ toAlgebra p (𝟙 A) = toAlgebra p (𝟙 A))
    {e e' : leftModuleOfFunctor p (𝟙 A) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (leftModuleOfFunctor p (𝟙 A))}
    (he₁ : e ≫ arrowEnd _ 1 = P)
    (her : e ≫ (ihom (Δ[1] : SSet.{u})).map (toAlgebra p (𝟙 A)) = arrow p (𝟙 A))
    (hec : ∀ x, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) (ihomEdge (e.app _ x)))
    (he'₀ : e' ≫ arrowEnd _ 0 = e ≫ arrowEnd _ 0)
    (he'₁ : e' ≫ arrowEnd _ 1 = SSet.const u₀.1)
    (he'm : e' ≫ (ihom (Δ[1] : SSet.{u})).map (toAlgebra p (𝟙 A) ≫ p) =
      (toAlgebra p (𝟙 A) ≫ p) ≫ NDelta.lastVertexArrow)
    (he'c : ∀ x, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) (ihomEdge (e'.app _ x)))
    {t : transformData p (𝟙 A) g qC ⟶ leftModuleOfFunctor qC g}
    (ht : t ≫ toAlgebra qC g = pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra p (𝟙 A))
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qC)
    {X : SSet.{u}} (G : leftModuleOfFunctor p (𝟙 A) ⊗ X ⟶ leftModuleOfFunctor qC g)
    (hG : G ≫ toAlgebra qC g = fst _ _ ≫ toAlgebra p (𝟙 A))
    (hGl : ∀ x : X _⦋0⦌, IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g)
      (lift (𝟙 _) (SSet.const x) ≫ G))
    (v : X ⟶ (deltaUnderlying 1 qC : SSet.{u}))
    (hv : v ≫ (deltaUnderlying 1 qC).ι = lift (SSet.const u₀.1) (𝟙 X) ≫ G ≫ source qC g) :
    ∃ S : leftModuleOfFunctor p (𝟙 A) ⊗ X ⟶ transformData p (𝟙 A) g qC,
      S ≫ pullback.fst _ _ = leftModuleOfFunctor p (𝟙 A) ◁ v ∧ S ≫ t = P ▷ X ≫ G := by
  have := quasicategory_nDelta_one.{u}
  have hc := hp.isCoCartesianFibration
  have hCc := hqC.isCoCartesianFibration
  let L := leftModuleOfFunctor p (𝟙 A)
  let τ : L ⊗ X ⟶ NDelta.{u} 1 := fst _ _ ≫ toAlgebra p (𝟙 A) ≫ p
  let k := valueFamily G e
  let k' := valueFamily G e'
  have hGp : G ≫ toAlgebra qC g ≫ p = τ := by rw [reassoc_of% hG]
  have hk := valueFamily.map (s := toAlgebra qC g) G e hG
  have hk' := valueFamily.map (s := toAlgebra qC g) G e' hG
  have hkc := valueFamily.isCoCartesianEdge (p := p) G e hGl hec
  have hk'c := valueFamily.isCoCartesianEdge (p := p) G e' hGl he'c
  -- the square that tensors
  let y₀ : L ⊗ X ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfTensored qC : SSet.{u}) :=
    k ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.snd _ _)
  have hy₀₁ : y₀ ≫ arrowEnd _ 1 = P ▷ X ≫ G ≫ pullback.snd _ _ := by
    rw [Category.assoc, map_arrowEnd, ← Category.assoc, valueFamily.arrowEnd, he₁, Category.assoc]
  have harr : arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map p =
      toAlgebra p (𝟙 A) ≫ p ≫ NDelta.markedArrow := by
    rw [arrow, Category.assoc, selfTensored.ι_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (snd_toBase (Category.id_comp p))
  have hy₀ : y₀ ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.toBase qC) =
      τ ≫ NDelta.markedArrow := by
    rw [Category.assoc, ← Functor.map_comp, snd_toBase hg.1, Functor.map_comp, reassoc_of% hk,
      reassoc_of% her, harr]
    simp only [τ, Category.assoc]
    rfl
  have hy₀b : y₀ ≫ arrowEnd _ 1 ≫ selfTensored.toBase qC = τ := by
    rw [← map_arrowEnd, reassoc_of% hy₀, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range y₀ ≤ selfTensored (selfTensored.toBase qC) := by
    refine selfTensored.range_le _ (by rw [hy₀, hy₀b]) fun z => ?_
    rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
    refine selfTensored.isCoCartesianEdge_toBase hCc ?_
    exact ((hg.isCoCartesianEdge_module_iff hc hCc _).1 (hkc z)).2
  -- the edge to the kernel
  let R : L ⊗ X ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    k' ≫ (ihom (Δ[1] : SSet.{u})).map (source qC g)
  have hRle : Subcomplex.range R ≤ coCartesianArrows qC :=
    range_le_fullSubcomplex R fun z => by
      change IsCoCartesianEdge qC (ihomEdge (((ihom (Δ[1] : SSet.{u})).map (source qC g)).app _
        (k'.app _ z)))
      rw [ihomEdge_ihomMap]
      exact ((hg.isCoCartesianEdge_module_iff hc hCc _).1 (hk'c z)).2
  have hRp : R ≫ (ihom (Δ[1] : SSet.{u})).map qC = τ ≫ NDelta.lastIntervalArrow := by
    rw [Category.assoc, ← Functor.map_comp, source_comp hg.1, Functor.map_comp, Functor.map_comp,
      Category.assoc, reassoc_of% hk', ← Functor.map_comp_assoc, reassoc_of% he'm,
      NDelta.lastVertexArrow_map_addMarked]
    simp only [τ, Category.assoc]
    rfl
  let w : L ⊗ X ⟶ transformSquares qC := pullback.lift (Subcomplex.lift R hRle)
    (Subcomplex.lift y₀ hle) (by
      rw [← Category.assoc, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, R, selfTensored.source, Subcomplex.lift_ι_assoc,
          y₀, map_arrowEnd]
        rw [reassoc_of% map_arrowEnd
            (pullback.snd g (selfTensored.toOperad qC)) (0 : Fin 2), ← Category.assoc k',
          ← Category.assoc k, valueFamily.arrowEnd, valueFamily.arrowEnd, he'₀]
        rfl
      · simp only [Category.assoc, lift_snd]
        rw [hRp]
        rw [show selfTensored.toBase (selfTensored.toBase qC) =
          ((selfTensored (selfTensored.toBase qC)).ι ≫ arrowEnd _ 1) ≫ selfTensored.toBase qC
          from rfl]
        simp only [Category.assoc, Subcomplex.lift_ι_assoc]
        rw [reassoc_of% hy₀b])
  have hin : w ≫ transformSquares.inputs qC = L ◁ v ≫
      ((arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map g) ⊗ₘ (deltaUnderlying 1 qC).ι) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [transformSquares.inputs, Category.assoc, lift_fst, w, pullback.lift_snd_assoc,
        Subcomplex.lift_ι_assoc, y₀, tensorHom_fst, whiskerLeft_fst_assoc]
      rw [← Functor.map_comp, ← pullback.condition, Functor.map_comp]
      change k ≫ (ihom (Δ[1] : SSet.{u})).map (toAlgebra qC g) ≫ _ = _
      rw [reassoc_of% hk, reassoc_of% her]
    · simp only [transformSquares.inputs, Category.assoc, lift_snd, w, pullback.lift_fst_assoc,
        Subcomplex.lift_ι_assoc, R, tensorHom_snd, map_arrowEnd, whiskerLeft_snd_assoc]
      rw [← Category.assoc k', valueFamily.arrowEnd, he'₁, hv, Category.assoc,
        ← Category.assoc (snd _ _)]
      refine congrArg (· ≫ G ≫ source qC g) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [L]
  refine ⟨pullback.lift (L ◁ v) w hin.symm, pullback.lift_fst _ _ _, ?_⟩
  refine pullback.hom_ext ?_ ?_
  · change ((pullback.lift (L ◁ v) w hin.symm) ≫ t) ≫ toAlgebra qC g = _
    rw [Category.assoc, ht, pullback.lift_fst_assoc, whiskerLeft_fst_assoc]
    change _ = (P ▷ X ≫ G) ≫ toAlgebra qC g
    rw [Category.assoc, hG, whiskerRight_fst_assoc, hP]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hts).trans ?_)
    rw [pullback.lift_snd_assoc, transformSquares.output, pullback.lift_snd_assoc,
      selfTensored.toOperad, Subcomplex.lift_ι_assoc, Category.assoc]
    exact hy₀₁

/-- A monoidal functor carries units to units. -/
theorem areEquivalentMaps_unit (hqC : IsDeltaMonoidal 1 qC) (hg : IsMonoidalFunctor p qC g)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    {UC : (fibre qC (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 qC : SSet.{u})}
    (hUC : IsAssociatedFunctor qC (NDelta.edgeOf (SimplexCategory.σ 0)) UC) :
    AreEquivalentMaps (U ≫ fibreMap g hg.1 (NDelta.corolla.{u} 1))
      (fibreMap g hg.1 (NDelta.pt.{u} fun _ => ⦋0⦌) ≫ UC) := by
  have hCc := hqC.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hCc.1
  obtain ⟨h, hh, h₀, h₁⟩ := hU
  refine hUC.areEquivalentMaps_of_transformation hCc (G := h ≫ g)
    ⟨(Category.assoc _ _ _).trans ((congrArg (h ≫ ·) hg.1).trans hh.1), fun k => ?_⟩ ?_ ?_
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hg.2 _ (hh.2 k)
  · rw [reassoc_of% h₀]
    exact (Subcomplex.lift_ι _ _).symm
  · rw [reassoc_of% h₁]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (U ≫ ·) (Subcomplex.lift_ι _ _).symm

/-- **At the unit the families tensored with a kernel are the kernels.** -/
theorem areEquivalentMaps_value_unit (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1)
    {M : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u})} (hM : IsMonoidalProduct qC M)
    {t : transformData p (𝟙 A) g qC ⟶ leftModuleOfFunctor qC g}
    (ht : t ≫ toAlgebra qC g = pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra p (𝟙 A))
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qC)
    {T : leftModuleOfFunctor p (𝟙 A) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      leftModuleOfFunctor qC g}
    {H : transformData p (𝟙 A) g qC ⊗ Δ[1] ⟶ leftModuleOfFunctor qC g}
    (H₀ : ι₀ ≫ H = pullback.fst _ _ ≫ T) (H₁ : ι₁ ≫ H = t)
    (hH : H ≫ toAlgebra qC g = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra p (𝟙 A))
    (hHi : IsInvertibleTransformation H)
    {T₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⊗
      (deltaUnderlying 1 qC : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qC g)}
    (hT₀ : T₀ ≫ (tensoredUnderlying p (toAlgebra qC g)).ι =
      (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ T) :
    AreEquivalentMaps (lift (SSet.const u₀) (𝟙 _) ≫ T₀ ≫ fibreSource hg.1 0) (𝟙 _) := by
  have hid := IsMonoidalFunctor.id p
  have hCc := hqC.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hCc.1
  obtain ⟨UC, hUC⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hCc
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  have hval := transformData.areEquivalentMaps_family hp.isCoCartesianFibration hid hg hg.1 hM
    ht hts H₀ H₁ hH hHi hT₀
  let g₀ := fibreMap g hg.1 (NDelta.pt.{u} fun _ => ⦋0⦌)
  let g₁ := fibreMap g hg.1 (NDelta.corolla.{u} 1)
  have hgu := hg.areEquivalentMaps_unit hqC hU hUC
  refine (hval.precomp _).trans ?_
  erw [lift_whiskerRight_assoc]
  have hlift : ∀ {X Y Z : SSet.{u}} {a b : X ⟶ Y} (c : X ⟶ Z), AreEquivalentMaps a b →
      AreEquivalentMaps (lift a c) (lift b c) := fun c h => by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · rw [lift_fst, lift_fst]
      exact h
    · rw [lift_snd, lift_snd]
      exact .refl _
  refine ((hlift (𝟙 _) ?_).postcomp M).trans
    (hM.areEquivalentMaps_unit_left hUC (SSet.const y ≫ g₀))
  refine (AreEquivalentMaps.of_eq ?_).trans
    ((hgu.precomp (SSet.const (X := (deltaUnderlying 1 qC : SSet.{u})) y)).trans
      (.of_eq (Category.assoc _ _ _).symm))
  erw [← Category.assoc, ← Category.assoc, const_comp, const_comp, const_comp, const_comp]
  exact congrArg (fun z => SSet.const (g₁.app _ z)) (Subtype.ext hu)

/-- **Evaluation at the unit is an equivalence** from the linear functors out of `A` over itself
to the underlying infinity-category of `C`, as tensored over `A` through `g`. -/
theorem isEquivalence_evalAt_unit (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1) :
    IsEquivalence (linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀) := by
  have := quasicategory_nDelta_one.{u}
  have hc := hp.isCoCartesianFibration
  have hCc := hqC.isCoCartesianFibration
  have hid := IsMonoidalFunctor.id p
  have hL := hid.isLeftTensored_module hp hp
  have hN := hg.isLeftTensored_module hp hqC
  have := hN.isIsofibration.2.2.1
  have := hc.1
  have := hCc.1
  have := (hg.isCoCartesianFibration_module hc hCc).1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  obtain ⟨P, e, e', hP, hPe, he₁, her, hec, he'₀, he'₁, he'm, he'c⟩ :=
    hp.exists_unit_endofunctor hU hu
  obtain ⟨t, ht, hts⟩ := transformData.exists_outputs (qB := p) (f := 𝟙 A) (hB := g) (qE := qC)
    (g := g) (Category.id_comp _)
  obtain ⟨T, H, hT, hTl, H₀, H₁, hH, hHi⟩ :=
    transformData.exists_linearFamily hc hc hqC hid hg t ht hts
  obtain ⟨Fr, hFr⟩ := exists_hom_linearFunctorsOn (P := fun _ => True) T hT
    fun c => ⟨hTl c, trivial⟩
  let Lin := linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra qC g) fun _ => True
  let S₀ := fibreSource hg.1 0
  let E₀ : (Lin : SSet.{u}) ⟶ (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
      SSet.evalAt _ u₀
  let ev : (Lin : SSet.{u}) ⟶ (deltaUnderlying 1 qC : SSet.{u}) := E₀ ≫ S₀
  have hE₀ : E₀ ≫ (tensoredUnderlying p (toAlgebra qC g)).ι =
      lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry Lin.ι := restrictToFibre_evalAt u₀
  have hS₀ : IsEquivalence S₀ := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  have hev : ev ≫ (deltaUnderlying 1 qC).ι =
      lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry Lin.ι ≫ source qC g := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (E₀ ≫ ·) (fibreMapTo_ι _ _ _)).trans ?_
    rw [← Category.assoc, hE₀, Category.assoc]
  -- evaluation after the free functors is tensoring with the unit
  have h₂ : IsEquivalence (Fr ≫ ev) := by
    obtain ⟨M, hM⟩ := hqC.exists_isMonoidalProduct
    let T₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⊗
        (deltaUnderlying 1 qC : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qC g) :=
      Subcomplex.lift ((tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ T)
        (range_le_fibre _ _ _ (by
          rw [Category.assoc, reassoc_of% hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
    have hT₀ : T₀ ≫ (tensoredUnderlying p (toAlgebra qC g)).ι =
        (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ T := Subcomplex.lift_ι _ _
    have h := areEquivalentMaps_value_unit hp hqC hg hU hu hM ht hts H₀ H₁ hH hHi hT₀
    have e₀ : Fr ≫ ev = lift (SSet.const u₀) (𝟙 _) ≫ T₀ ≫ S₀ := by
      have e₁ : Fr ≫ E₀ = lift (SSet.const u₀) (𝟙 _) ≫ T₀ := by
        refine (cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι).1 ?_
        have hFr' : Fr ≫ lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry Lin.ι =
            lift (SSet.const u₀.1) (𝟙 _) ≫ T := by
          rw [← hFr, uncurry_natural_left, lift_whiskerLeft_assoc, ← Category.assoc, comp_lift,
            comp_const, Category.comp_id, Category.id_comp]
        refine (Category.assoc _ _ _).trans ((congrArg (Fr ≫ ·) hE₀).trans (hFr'.trans ?_))
        rw [Category.assoc, hT₀, lift_whiskerRight_assoc, const_comp]
        rfl
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S₀) e₁).trans (Category.assoc _ _ _))
    rw [e₀]
    exact (isEquivalence_iff_isCategoricalEquivalence _).2
      ((isCategoricalEquivalence_of_isIso (𝟙 _)).congr_areEquivalentMaps h.symm)
  -- the free functor at the value at the unit is precomposition with tensoring with the unit
  have h₁ : IsEquivalence (ev ≫ Fr) := by
    obtain ⟨S, hS, hSt⟩ := exists_freeData (u₀ := u₀) hqC hp hg hP.1 he₁ her hec he'₀ he'₁ he'm
      he'c ht hts (uncurry Lin.ι)
      (uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left)))
      (fun G => by
        rw [← homVertexEquiv_symm_family Lin.ι G]
        exact (linearFunctorsOn_vertex G).1) ev hev
    refine (hP.isEquivalence_linearRestriction hL hL hN hPe).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.symm ?_)
    refine areNaturallyEquivalent_linearFunctorsOn hN hL.isCoCartesianFibration
      (S ▷ Δ[1] ≫ H) ?_ ?_ ?_ fun m x => ?_
    · rw [ι₀_comp_assoc, H₀, reassoc_of% hS, Category.assoc, uncurry_natural_left, hFr]
    · rw [ι₁_comp_assoc, H₁, hSt, linearRestriction_ι, uncurry_natural_left, uncurry_pre,
        uncurry_eq, ← Category.assoc, ← whisker_exchange, Category.assoc]
    · rw [Category.assoc, hH, whiskerRight_fst_assoc, reassoc_of% hS, whiskerLeft_fst_assoc]
    · refine isInvertibleEdge_of_edge_eq ?_ (hHi (S.app _ (m.1, x)))
      refine congrArg SSet.yonedaEquiv ?_
      rw [lift_whiskerRight_assoc, const_comp]
  exact hS₀.of_comp_right (h₂.of_two_out_of_six h₁)

end IsMonoidalFunctor

end InfinityCat
