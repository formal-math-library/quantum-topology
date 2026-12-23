import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeArrowsZeroSpan
import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeUniversal
import Canon.Bridge.Proofs.InfinityCat.SectionKan.FreeArrows
import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.FreeModuleArrowsTransport
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Free arrows and the unit of the free left modules, over the set without points

For an adjunction over the sets between a module and its left modules, with an underlying
functor as right adjoint, the arrows of free left modules over the set without points are those of
the unit: such an arrow is universal to the underlying functor, and the components of the unit
are free (Lurie, *Higher algebra*, Proposition 4.2.4.2).

## Main results

* `InfinityCat.leftModuleFamily.exists_zeroValue_edge`
* `InfinityCat.leftModuleFamily.isUniversalArrow_of_isFreeArrow`
* `InfinityCat.leftModuleFamily.isFreeArrow_of_unit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (isInvertibleTransformation_iff)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat.leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} [hMq : Quasicategory M]
  [hTq : Quasicategory (leftModuleFamily q s r A : SSet.{u})]
  {F : (⟨M, hMq⟩ : SSet.QCat.{u}) ⟶ ⟨leftModuleFamily q s r A, hTq⟩}
  {U : (⟨leftModuleFamily q s r A, hTq⟩ : SSet.QCat.{u}) ⟶ ⟨M, hMq⟩}
  {adj : InfinityCat.Adjunction F U}

omit hMq hTq in
/-- An edge of the module into the value at `[0]` of a left module over the set without points,
over the identity of that set, is one of the restriction. -/
theorem exists_zeroValue_edge {y : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {a : M _⦋0⦌} (f : Edge a ((value q s r A).app _ (atOrdinal _ 0 y.1)))
    (hf : s.app _ f.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0)) :
    ∃ (x : commutativeModuleRestriction s _⦋0⦌)
      (e : Edge x ((zeroValue q s r A).app _ (atOrdinal _ 0 y))),
      (restrictionFst s).app _ e.edge = f.edge ∧
        (pullback.snd s NMarked.cut.{u}).app _ e.edge =
          (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) := by
  let b : (NDelta.{u} 1) _⦋1⦌ := (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌)
  have hb : s.app _ f.edge = NMarked.cut.{u}.app _ b :=
    hf.trans (((σ_naturality_apply NMarked.cut.{u} 0 (NDelta.pt fun _ => ⦋0⦌)).trans
      (congrArg ((NMarked.{u} Unit).σ 0) (show NMarked.cut.{u}.app (op ⦋0⦌)
        (NDelta.pt fun _ => ⦋0⦌) = NMarked.pt 0 from ComposableArrows.ext₀ rfl)))).symm
  let w : (commutativeModuleRestriction s) _⦋1⦌ := SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm b)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hb]))
  have hw₁ : (restrictionFst s).app _ w = f.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hw₂ : (pullback.snd s NMarked.cut.{u}).app _ w = b := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨_, Edge.mk w rfl (pullback_simplex_ext ?_ ?_), hw₁, hw₂⟩
  · refine ((δ_naturality_apply _ 0 w).trans ((congrArg _ hw₁).trans f.tgt_eq)).trans ?_
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M =>
      φ.app _ (atOrdinal _ 0 y))
      (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ restrictionFst s = _).symm
  · refine ((δ_naturality_apply _ 0 w).trans (congrArg _ hw₂)).trans
      ((δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _).trans ?_)
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶
      NDelta.{u} 1 => φ.app _ (atOrdinal _ 0 y))
      (pullback.lift_snd _ _ _ : zeroValue q s r A ≫ pullback.snd s NMarked.cut.{u} = fst _ _).symm

variable (h : IsCommutativeModule q s r) (hU : IsUnderlyingFunctor q s r A U.hom)
  (hadj : adj.IsOver s (toBase q s r A)) {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
  (hs : H ≫ s = fst _ _ ≫ toBase q s r A) (h₀ : ι₀ ≫ H = valueAtZero q s r A)
  (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  (h₁ : ι₁ ≫ H = U.hom)

include h hU hadj hs h₀ hc h₁

/-- **Over the set without points a free arrow is universal to the underlying functor.** -/
theorem isUniversalArrow_of_isFreeArrow {y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x₁ : commutativeModuleRestriction s _⦋0⦌}
    {e₁ : Edge x₁ ((zeroValue q s r A).app _ (atOrdinal _ 0 x))}
    (hfree : IsFreeArrow (associativeMonoidal q) (restrictionMap h) (zeroValue q s r A) x e₁)
    {e : Edge y.1 ((value q s r A).app _ (atOrdinal _ 0 x.1))}
    (he : e.edge = (pullback.fst s NMarked.cut.{u}).app _ e₁.edge)
    (a : Edge y.1 (U.hom.app _ x.1))
    (has : s.app _ a.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0))
    (ha : HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x.1).toTruncated) :
    IsUniversalArrow U.hom a := by
  have := h.isCoCartesianFibration.1
  have := (isCoCartesianFibration_toBase A h).1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  let af : Edge y ((fibreMap U.hom hU.comp_base (NMarked.pt 0)).app _ x) :=
    Edge.mk ⟨a.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) has⟩ (Subtype.ext a.src_eq)
      (Subtype.ext a.tgt_eq)
  have hu : IsUniversalArrow (fibreMap U.hom hU.comp_base (NMarked.pt 0)) af :=
    isUniversalArrow_of_free_zero h hU hs h₀ hc h₁
      (exists_universalArrow_free_zero h hU hs h₀ hc h₁
        (SectionKan.exists_free_arrow h.isLeftTensored A))
      af (isFreeSpan_of_isFreeArrow h h₀ hc h₁ hfree he ha)
  obtain ⟨uf, huf, hufu⟩ := hadj.exists_isUniversalArrow_fibreMap_unit (NMarked.pt 0) y
  obtain ⟨γ, hγ, hγe⟩ := IsUniversalArrow.exists_iso hufu hu
  obtain ⟨u, hu', huniv⟩ := adj.isUnitTransformation.2.2 y.1
  let γT : Edge (F.hom.app _ y.1) x.1 := γ.map (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have : IsIso (HomotopyCategory.homMk γT.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class γT).1 (((isInvertibleEdge_iff_isIso_class γ).2 hγ).map _)
  refine huniv.of_homMk_eq γT ?_
  exact homMk_map_triangle (fibre s (NMarked.pt 0)).ι hγe (hu'.trans huf.symm) rfl rfl

/-- **Over the set without points the components of the unit are free.** -/
theorem isFreeArrow_of_unit {y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x₁ : commutativeModuleRestriction s _⦋0⦌}
    (e₁ : Edge x₁ ((zeroValue q s r A).app _
      (atOrdinal _ 0 ((fibreMap F.hom hadj.1 (NMarked.pt 0)).app _ y))))
    (he₁ : (pullback.snd s NMarked.cut.{u}).app _ e₁.edge =
      (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    {e : Edge y.1 ((value q s r A).app _ (atOrdinal _ 0 (F.hom.app _ y.1)))}
    (he : e.edge = (pullback.fst s NMarked.cut.{u}).app _ e₁.edge)
    (u : Edge y.1 (U.hom.app _ (F.hom.app _ y.1)))
    (hu : u.edge = SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj.unit))
    (hue : HomotopyCategory.homMk e.toTruncated ≫
        HomotopyCategory.homMk (underlyingEdge H h₀ h₁ (F.hom.app _ y.1)).toTruncated =
      HomotopyCategory.homMk u.toTruncated) :
    IsFreeArrow (associativeMonoidal q) (restrictionMap h) (zeroValue q s r A)
      ((fibreMap F.hom hadj.1 (NMarked.pt 0)).app _ y) e₁ := by
  have := h.isCoCartesianFibration.1
  have := (isCoCartesianFibration_toBase A h).1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  let x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    (fibreMap F.hom hadj.1 (NMarked.pt 0)).app _ y
  let ιM := (fibre s (NMarked.pt.{u} (ι := Unit) 0)).ι
  obtain ⟨x₀, e₀, x₁', e₁', he₁', hu₀, hf⟩ :=
    exists_free_universalArrow A h (SectionKan.exists_free_arrow h.isLeftTensored A) y
  obtain ⟨K, hK₀, hK₁, hK, hKe⟩ := exists_component_fibre_zero h hU hs h₀ hc h₁
  obtain ⟨a₀, ha₀⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        e₀.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        (MapEdge.component K hK₀ hK₁ x₀).toTruncated)
  have ha₀u := hu₀.of_isInvertibleTransformation hK₀ hK₁ hK rfl ha₀.symm
  obtain ⟨uf, huf, hufu⟩ := hadj.exists_isUniversalArrow_fibreMap_unit (NMarked.pt 0) y
  obtain ⟨γ, hγ, hγe⟩ := IsUniversalArrow.exists_iso ha₀u hufu
  let γT : Edge x₀.1 x.1 := γ.map (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have hγi : IsInvertibleEdge γ := (isInvertibleEdge_iff_isIso_class γ).2 hγ
  -- in the module the two arrows differ by the value at `[0]` of the isomorphism
  let eM : Edge y.1 ((value q s r A).app _ (atOrdinal _ 0 x₀.1)) :=
    Edge.mk e₀.edge.1 (e₀.map ιM).src_eq (e₀.map ιM).tgt_eq
  let g : Edge ((value q s r A).app _ (atOrdinal _ 0 x₀.1))
      ((value q s r A).app _ (atOrdinal _ 0 x.1)) :=
    (pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) γT).map (value q s r A)
  have t₁ : HomotopyCategory.homMk eM.toTruncated ≫
      HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x₀.1).toTruncated =
        HomotopyCategory.homMk (a₀.map ιM).toTruncated :=
    homMk_map_triangle ιM ha₀.symm rfl (hKe x₀).symm rfl
  have t₂ : HomotopyCategory.homMk (a₀.map ιM).toTruncated ≫
      HomotopyCategory.homMk (γT.map U.hom).toTruncated = HomotopyCategory.homMk u.toTruncated :=
    homMk_map_triangle ιM hγe rfl rfl (hu.trans huf.symm)
  have sq : HomotopyCategory.homMk g.toTruncated ≫
        HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x.1).toTruncated =
      HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x₀.1).toTruncated ≫
        HomotopyCategory.homMk (γT.map U.hom).toTruncated := by
    refine homMk_comp_eq_of_edge_eq (homMk_component_square H h₀ h₁ γT).symm ?_ rfl rfl rfl
    exact congrArg (fun d => (value q s r A).app (op ⦋1⦌) (d, γT.edge))
      ((Edge.id_edge _).trans (SSet.const_app_one_eq_σ _ γT.edge).symm)
  have : IsIso (HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x.1).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
      (f := (MapEdge.component K hK₀ hK₁ x).map ιM) (hKe x)
      (((isInvertibleEdge_iff_isIso_class _).2
        ((isInvertibleTransformation_iff K hK₀ hK₁).1 hK x)).map ιM))
  have key : HomotopyCategory.homMk eM.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk e.toTruncated := by
    refine (cancel_mono (HomotopyCategory.homMk (underlyingEdge H h₀ h₁ x.1).toTruncated)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) t₁).trans (t₂.trans ?_))
    exact hue.symm
  -- so the arrow is free
  let πM := restrictionFst s
  have hv : ∀ {n : ℕ} (k : (NDelta.{u} 1) _⦋n⦌)
      (z : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋n⦌),
      πM.app _ ((zeroValue q s r A).app _ (k, z)) = (value q s r A).app _ (k, z.1) := fun k z =>
    congrArg (fun φ : NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M =>
      φ.app _ (k, z)) (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ πM = _)
  have hy : ∀ {z : M _⦋0⦌} (b : Edge y.1 z) {x' : commutativeModuleRestriction s _⦋0⦌}
      {w : commutativeModuleRestriction s _⦋0⦌} (b' : Edge x' w),
      b.edge = πM.app _ b'.edge → πM.app _ x' = y.1 := fun b _ _ b' hb => by
    rw [← b'.src_eq, δ_naturality_apply, ← hb, b.src_eq]
  refine hf.of_isInvertibleEdge h (pullback.lift_snd _ _ _) he₁ γ hγi
    ((hy e e₁ he).trans (hy eM e₁' he₁'.symm).symm) ?_
  exact homMk_map_triangle (𝟙 M) key he₁' (hv _ (γ.edge)) he.symm

end InfinityCat.leftModuleFamily
