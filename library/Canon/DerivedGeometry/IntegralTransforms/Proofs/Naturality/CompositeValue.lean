import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueOfAdjunction
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointFinal
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence

/-!
# Values of right adjoints of composites

If `c` is the value at `d` of a right adjoint of `hC` and `d` the value at `y` of one of `hD`,
then `c`, with the composite edge, is the value at `y` of a right adjoint of `hC ≫ hD`: in the
homotopy categories the two universal properties compose, and where the composite has a right
adjoint this gives finality.

## Main results

* `IntegralKernel.isStronglyFinal_comp`: for quasicategories.
* `IntegralKernel.isRightAdjointValue_comp`: for values of monoidal functors.
* `IntegralKernel.isRightAdjointValue_of_comp`: cancelling an equivalence of
  sources.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat InfinityCat.overObjects

namespace IntegralKernel

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **Final arrows compose.** -/
theorem isStronglyFinal_comp {C D E : SSet.QCat.{u}} {F₁ : C ⟶ D} {F₂ : D ⟶ E} {G : E ⟶ C}
    (adj : InfinityCat.Adjunction (F₁ ≫ F₂) G) {a : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    {y : E.obj _⦋0⦌} {ε₁ : Edge (F₁.hom.app _ a) d} {ε₂ : Edge (F₂.hom.app _ d) y}
    (h₁ : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε₁)))
    (h₂ : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε₂)))
    {ε : Edge ((F₁ ≫ F₂).hom.app _ a) y}
    (s : Edge.CompStruct (ε₁.map F₂.hom) ε₂ ε) :
    IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε)) := by
  rw [adj.isStronglyFinal_pointOfEdge_iff]
  have := C.property
  have := D.property
  have := E.property
  let T := adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk a)
    (HomotopyCategory.mk y) (HomotopyCategory.homMk ε.toTruncated)
  have hb : ∀ x : C.obj _⦋0⦌, Function.Bijective
      fun z : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶ HomotopyCategory.mk a =>
        z ≫ T := fun x => by
    have hc := (bijective_map_comp_of_isStronglyFinal h₂ (F₁.hom.app _ x)).comp
      (bijective_map_comp_of_isStronglyFinal h₁ x)
    have he : ∀ z : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶ HomotopyCategory.mk a,
        (mapHomotopyCategory ((truncation 2).map F₂.hom)).map
            ((mapHomotopyCategory ((truncation 2).map F₁.hom)).map z ≫
              HomotopyCategory.homMk ε₁.toTruncated) ≫ HomotopyCategory.homMk ε₂.toTruncated =
          (HoCat.functor (F₁ ≫ F₂)).map z ≫ HomotopyCategory.homMk ε.toTruncated := fun z => by
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq z
      exact ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans
        (congrArg ((HoCat.functor (F₁ ≫ F₂)).map (HomotopyCategory.homMk e.toTruncated) ≫ ·)
          (HomotopyCategory.homMk_comp_homMk s.toTruncated))
    have hT : ∀ z, z ≫ T = adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x)
        (HomotopyCategory.mk y)
        ((HoCat.functor (F₁ ≫ F₂)).map z ≫ HomotopyCategory.homMk ε.toTruncated) := fun z =>
      (adj.homotopyCategoryAdjunction.homEquiv_naturality_left z _).symm
    rw [funext hT]
    exact (adj.homotopyCategoryAdjunction.homEquiv _ _).bijective.comp (funext he ▸ hc)
  obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective
    ((HoCat.functor G).obj (HomotopyCategory.mk y))
  obtain ⟨x', hx'⟩ := (hb x).2 (eqToHom hx)
  have hinv : (eqToHom hx.symm ≫ x') ≫ T = 𝟙 _ := by
    rw [Category.assoc]
    exact (congrArg (eqToHom hx.symm ≫ ·) hx').trans (by simp)
  refine ⟨eqToHom hx.symm ≫ x', (hb a).1 ?_, hinv⟩
  change (T ≫ eqToHom hx.symm ≫ x') ≫ T = 𝟙 _ ≫ T
  rw [Category.assoc, hinv, Category.comp_id, Category.id_comp]

/-- **Final arrows cancel an equivalence of sources.** If `ε` is final for `F₁ ≫ F₂`, `F₁` is
an equivalence and `F₂` has a right adjoint, then `ε` is final for `F₂`. -/
theorem isStronglyFinal_of_comp_isEquivalence {C D E : SSet.QCat.{u}} {F₁ : C ⟶ D} {F₂ : D ⟶ E}
    {G : E ⟶ D} (adj : InfinityCat.Adjunction F₂ G) (h₁ : IsEquivalence F₁.hom)
    {a : C.obj _⦋0⦌} {y : E.obj _⦋0⦌} {ε : Edge ((F₁ ≫ F₂).hom.app _ a) y}
    (hε : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε)))
    (η : Edge (F₂.hom.app _ (F₁.hom.app _ a)) y) (hη : η.edge = ε.edge) :
    IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge η)) := by
  refine (adj.isStronglyFinal_pointOfEdge_iff _).2 ?_
  have := C.property
  have := D.property
  have := E.property
  have : (HoCat.functor F₁).IsEquivalence := isEquivalence_hoFunctor_map h₁
  let b := HomotopyCategory.mk (V := (truncation 2).obj D.obj) (F₁.hom.app _ a)
  obtain rfl : η = ⟨ε.edge, ε.src_eq, ε.tgt_eq⟩ := Edge.ext hη
  let e₀ := HomotopyCategory.homMk
    (Edge.mk ε.edge ε.src_eq ε.tgt_eq : Edge (F₂.hom.app _ (F₁.hom.app _ a)) y).toTruncated
  let T := adj.homotopyCategoryAdjunction.homEquiv b (HomotopyCategory.mk y) e₀
  have hb : ∀ X, Function.Bijective fun z : X ⟶ b => z ≫ T := fun X => by
    obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective ((HoCat.functor F₁).objPreimage X)
    let i : (HoCat.functor F₁).obj (HomotopyCategory.mk x) ≅ X :=
      (HoCat.functor F₁).mapIso (eqToIso hx) ≪≫ (HoCat.functor F₁).objObjPreimageIso X
    have hT : ∀ z : (HoCat.functor F₁).obj (HomotopyCategory.mk x) ⟶ b, z ≫ T =
        adj.homotopyCategoryAdjunction.homEquiv _ _ ((HoCat.functor F₂).map z ≫ e₀) := fun z =>
      (adj.homotopyCategoryAdjunction.homEquiv_naturality_left z e₀).symm
    have h₀ : Function.Bijective
        fun z : (HoCat.functor F₁).obj (HomotopyCategory.mk x) ⟶ b => z ≫ T := by
      rw [funext hT]
      refine (adj.homotopyCategoryAdjunction.homEquiv _ _).bijective.comp ?_
      have hF : Function.Bijective
          (fun z : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
            HomotopyCategory.mk a => (HoCat.functor F₁).map z) :=
        ⟨(HoCat.functor F₁).map_injective, (HoCat.functor F₁).map_surjective⟩
      refine (Function.Bijective.of_comp_iff _ hF).1 ?_
      have hc := bijective_map_comp_of_isStronglyFinal hε x
      have he : ∀ z : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
            HomotopyCategory.mk a,
          (mapHomotopyCategory ((truncation 2).map (F₁ ≫ F₂).hom)).map z ≫
              HomotopyCategory.homMk ε.toTruncated =
            (HoCat.functor F₂).map ((HoCat.functor F₁).map z) ≫ e₀ := fun z => by
        obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq z
        rfl
      exact (congrArg Function.Bijective (funext he)).mp hc
    refine (Function.Bijective.of_comp_iff _ (Iso.homFromEquiv i).bijective).1 ?_
    have : (fun z : X ⟶ b => z ≫ T) ∘ (Iso.homFromEquiv i) = Iso.homFromEquiv i ∘
        fun z => z ≫ T := funext fun z => Category.assoc i.inv z T
    rw [this]
    exact (Iso.homFromEquiv i).bijective.comp h₀
  obtain ⟨z, hz⟩ := (hb _).2 (𝟙 _)
  refine ⟨z, (hb b).1 ?_, hz⟩
  change (T ≫ z) ≫ T = 𝟙 _ ≫ T
  simp only at hz
  rw [Category.assoc, hz, Category.comp_id, Category.id_comp]

variable {C D E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} [InnerFibration qC] [InnerFibration qD] [InnerFibration qE]
  {hC : C ⟶ D} {hD : D ⟶ E}

/-- A value of a right adjoint is a final arrow of underlying infinity-categories. -/
theorem exists_pointOfEdge_of_value {h : hC ≫ qD = qC} {c : C _⦋0⦌} {e : D _⦋1⦌}
    (hv : IsRightAdjointValue hC h c e) :
    ∃ (a : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌) (y : (deltaUnderlying 1 qD : SSet.{u}) _⦋0⦌)
      (ε : Edge ((fibreMap hC h (NDelta.corolla 1)).app _ a) y),
      a.1 = c ∧ ε.edge.1 = e ∧ IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε)) := by
  obtain ⟨m, hc, he, hm⟩ := hv.exists_isFinalOver
  obtain ⟨a, ε, ha, hε, hu⟩ := exists_pointOfEdge_eq (ofArrow m)
  refine ⟨a, _, ε, ?_, ?_, hu ▸ arrowsFrom.isStronglyFinal_ofArrow hm⟩
  · rw [← ha, ← hc]
    refine congrArg Subtype.val ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [overObjects.mk_base, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · rw [← he, hε, ofArrow, Equiv.symm_apply_apply, overObjects.homotopy_mk,
      SSet.yonedaEquiv_symm_zero, ← Category.assoc]
    exact (SSet.yonedaEquiv_comp _ (deltaUnderlying 1 qD).ι).symm

/-- A final arrow of underlying infinity-categories is a value of a right adjoint. -/
theorem isRightAdjointValue_of_pointOfEdge {h : hC ≫ qD = qC}
    {a : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌} {y : (deltaUnderlying 1 qD : SSet.{u}) _⦋0⦌}
    {ε : Edge ((fibreMap hC h (NDelta.corolla 1)).app _ a) y}
    (hε : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε))) :
    IsRightAdjointValue hC h a.1 ε.edge.1 := by
  let F := fibreMap hC h (NDelta.corolla.{u} 1)
  let pt := pointOfEdge ε
  let k := arrowsFrom.mk (pt ≫ base F y) (overObjects.homotopy pt)
    (overObjects.ι₀_homotopy pt)
  have hk : SSet.const (X := Δ[0]) (SSet.yonedaEquiv k) = k := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have : Quasicategory (deltaUnderlying 1 qD : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hπ : (arrowsFrom.π F).app _ (SSet.yonedaEquiv k) = y := by
    rw [← SSet.yonedaEquiv_comp, ← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk,
      overObjects.ι₁_homotopy, ← Equiv.eq_symm_apply, SSet.yonedaEquiv_symm_zero]
  have hfin := IsRightAdjointValue.of_isFinalOver (h := h)
    (arrowsFrom.isFinalOver_of_isStronglyFinal (SSet.yonedaEquiv pt) _ hπ hε
      (by rw [Equiv.symm_apply_apply, arrowsFrom.mk_base, Equiv.symm_apply_apply])
      (by rw [Equiv.symm_apply_apply, arrowsFrom.homotopy_mk, Equiv.symm_apply_apply]))
  convert hfin using 1
  · rw [← SSet.yonedaEquiv_comp, arrowsFrom.mk_base, pointOfEdge_base, Equiv.apply_symm_apply]
  · rw [hk, arrowsFrom.homotopy_mk, homotopy_pointOfEdge]
    simp only [← Category.assoc, lift_snd, Category.id_comp]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **Values of right adjoints compose.** -/
theorem isRightAdjointValue_comp {h₁ : hC ≫ qD = qC} {h₂ : hD ≫ qE = qD}
    (h₁₂ : (hC ≫ hD) ≫ qE = qC)
    (hF : ∃ (_ : Quasicategory (deltaUnderlying 1 qC : SSet.{u}))
      (_ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}))
      (G : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qC),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, ‹_›⟩) (D := ⟨_, ‹_›⟩)
        (ObjectProperty.homMk (fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla 1)))
        (ObjectProperty.homMk G)))
    {c : C _⦋0⦌} {d : D _⦋0⦌} {e₁ : D _⦋1⦌} {e₂ : E _⦋1⦌}
    (hv₁ : IsRightAdjointValue hC h₁ c e₁) (hv₂ : IsRightAdjointValue hD h₂ d e₂)
    (hd : D.δ 0 e₁ = d) (σ : Δ[2] ⟶ E) (hσ : σ ≫ qE = SSet.const (NDelta.corolla.{u} 1))
    (hσ₂ : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm e₁ ≫ hD)
    (hσ₀ : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm e₂) :
    IsRightAdjointValue (hC ≫ hD) h₁₂ c (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ)) := by
  obtain ⟨hC₀, hE₀, G, ⟨adj⟩⟩ := hF
  obtain ⟨a, y₁, ε₁, rfl, rfl, hf₁⟩ := exists_pointOfEdge_of_value hv₁
  obtain ⟨d₀, y, ε₂, rfl, rfl, hf₂⟩ := exists_pointOfEdge_of_value hv₂
  obtain rfl : y₁ = d₀ :=
    Subtype.ext ((congrArg Subtype.val ε₁.tgt_eq).symm.trans hd)
  have : Quasicategory (deltaUnderlying 1 qD : SSet.{u}) := quasicategory_fibre _ _
  have hcomp : fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla.{u} 1) =
      fibreMap hC h₁ (NDelta.corolla 1) ≫ fibreMap hD h₂ (NDelta.corolla 1) :=
    (cancel_mono (fibre qE _).ι).1 rfl
  let Fd := fibreMap hD h₂ (NDelta.corolla.{u} 1)
  let τ : Δ[2] ⟶ (deltaUnderlying 1 qE : SSet.{u}) := Subcomplex.lift σ (range_le_fibre _ _ _ hσ)
  have hτ : ∀ i : Fin 3, ((deltaUnderlying 1 qE : SSet.{u}).δ i (SSet.yonedaEquiv τ)).1 =
      SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) := fun i => by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv σ) i).symm.trans
      (congrArg (stdSimplex.δ i ≫ ·) (SSet.yonedaEquiv.symm_apply_apply σ))
  have d₂ : (deltaUnderlying 1 qE : SSet.{u}).δ 2 (SSet.yonedaEquiv τ) = (ε₁.map Fd).edge := by
    refine Subtype.ext ((hτ 2).trans ?_)
    rw [hσ₂, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have d₀ : (deltaUnderlying 1 qE : SSet.{u}).δ 0 (SSet.yonedaEquiv τ) = ε₂.edge := by
    refine Subtype.ext ((hτ 0).trans ?_)
    rw [hσ₀, Equiv.apply_symm_apply]
  have key : ∀ (F : (deltaUnderlying 1 qC : SSet.{u}) ⟶ deltaUnderlying 1 qE)
      (_ : InfinityCat.Adjunction (C := ⟨_, hC₀⟩) (D := ⟨_, hE₀⟩) (ObjectProperty.homMk F)
        (ObjectProperty.homMk G))
      (_ : F = fibreMap hC h₁ (NDelta.corolla 1) ≫ Fd),
      ∃ η : Edge (F.app _ a) y,
        η.edge = (deltaUnderlying 1 qE : SSet.{u}).δ 1 (SSet.yonedaEquiv τ) ∧
        IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge η)) := by
    rintro F adj' rfl
    let η : Edge ((fibreMap hC h₁ (NDelta.corolla 1) ≫ Fd).app _ a) y :=
      Edge.mk ((deltaUnderlying 1 qE : SSet.{u}).δ 1 (SSet.yonedaEquiv τ))
        ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) (SSet.yonedaEquiv τ)).trans
          ((congrArg _ d₂).trans (ε₁.map Fd).src_eq))
        ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) (SSet.yonedaEquiv τ)).symm.trans
          ((congrArg _ d₀).trans ε₂.tgt_eq))
    exact ⟨η, rfl, isStronglyFinal_comp (C := ⟨_, hC₀⟩) (D := ⟨_, ‹_›⟩) (E := ⟨_, hE₀⟩)
      (F₁ := ObjectProperty.homMk (fibreMap hC h₁ _)) (F₂ := ObjectProperty.homMk Fd)
      adj' hf₁ hf₂ (Edge.CompStruct.mk (SSet.yonedaEquiv τ) d₂ d₀ rfl)⟩
  obtain ⟨η, hη, hfin⟩ := key _ adj hcomp
  have hv := isRightAdjointValue_of_pointOfEdge (h := h₁₂) (ε := η) hfin
  rwa [hη, hτ] at hv

/-- **Values of right adjoints cancel an equivalence of sources.** -/
theorem isRightAdjointValue_of_comp {h₁ : hC ≫ qD = qC} {h₂ : hD ≫ qE = qD}
    {h₁₂ : (hC ≫ hD) ≫ qE = qC} (hv : IsEquivalence (fibreMap hC h₁ (NDelta.corolla 1)))
    (hF : ∃ (_ : Quasicategory (deltaUnderlying 1 qD : SSet.{u}))
      (_ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}))
      (G : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qD),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, ‹_›⟩) (D := ⟨_, ‹_›⟩)
        (ObjectProperty.homMk (fibreMap hD h₂ (NDelta.corolla 1)))
        (ObjectProperty.homMk G)))
    {c : C _⦋0⦌} {e : E _⦋1⦌} (hval : IsRightAdjointValue (hC ≫ hD) h₁₂ c e) :
    IsRightAdjointValue hD h₂ (hC.app _ c) e := by
  obtain ⟨hD₀, hE₀, G, ⟨adj⟩⟩ := hF
  obtain ⟨a, y, ε, rfl, rfl, hf⟩ := exists_pointOfEdge_of_value hval
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  have hcomp : fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla.{u} 1) =
      fibreMap hC h₁ (NDelta.corolla 1) ≫ fibreMap hD h₂ (NDelta.corolla 1) :=
    (cancel_mono (fibre qE _).ι).1 rfl
  have key : ∀ (F : (deltaUnderlying 1 qC : SSet.{u}) ⟶ deltaUnderlying 1 qE)
      (_ : F = fibreMap hC h₁ (NDelta.corolla 1) ≫ fibreMap hD h₂ (NDelta.corolla 1))
      (η : Edge (F.app _ a) y), IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge η)) →
      IsRightAdjointValue hD h₂ (hC.app _ a.1) η.edge.1 := by
    rintro F rfl η hη
    let F₁ : (⟨_, ‹_›⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD₀⟩ :=
      ObjectProperty.homMk (fibreMap hC h₁ (NDelta.corolla 1))
    let η' : Edge ((fibreMap hD h₂ (NDelta.corolla 1)).app _
        ((fibreMap hC h₁ (NDelta.corolla 1)).app _ a)) y := ⟨η.edge, η.src_eq, η.tgt_eq⟩
    have hfin : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge η')) :=
      isStronglyFinal_of_comp_isEquivalence (F₁ := F₁) (E := ⟨_, hE₀⟩)
        (F₂ := ObjectProperty.homMk (fibreMap hD h₂ (NDelta.corolla 1))) adj hv hη η' rfl
    exact isRightAdjointValue_of_pointOfEdge hfin
  exact key _ hcomp ε hf

end IntegralKernel
