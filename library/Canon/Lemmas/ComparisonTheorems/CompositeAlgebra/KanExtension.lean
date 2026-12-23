import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.CellularCones
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeFactorisation
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Composite algebras and operadic left Kan extensions

Let `M` be an algebra over `Δⁿ_{/I}`.  The cone of the values of `M` at the cellular objects with an
active morphism to a morphism `ξ` from the corolla is the cone of its values at the factorisations
of `ξ`.  So `M` is composite if and only if all these cones are weak operadic colimits, and it is
the operadic left Kan extension of its restriction to the cellular objects if and only if they are
operadic colimits.  The two agree if tensoring with objects preserves colimits.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isCellularKanExtension_iff`
* `ComparisonTheorems.CompositeAlgebra.isComposite_iff`
* `ComparisonTheorems.CompositeAlgebra.isComposite_iff_of_preservesColimitsOfShape`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}
  {M : NDelta.over.{u} I ⟶ C} {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I}

/-- A cone `F` of active morphisms in `C` *is the cone of `M` at* `ξ`: it is the image under `M` of
the cone with cone point `ξ` on the cellular objects with an active morphism to `ξ`. -/
def IsConeAt (p : C ⟶ NDelta.{u} n) (M : NDelta.over.{u} I ⟶ C)
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)
    (F : cone (cellularSlice ξ : SSet.{u}) ⟶ (activePart p : SSet.{u})) : Prop :=
  F ≫ (activePart p).ι =
    activeCone (NDelta.overProj I) _ (corollaVertex ξ) ≫ (activePart _).ι ≫ M

/-- A map over the base has a cone at each morphism from the corolla. -/
theorem exists_isConeAt (hM : M ≫ p = NDelta.overProj I) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    ∃ F, IsConeAt p M ξ F := by
  obtain ⟨M', hM'⟩ := exists_activeMap hM
  exact ⟨activeCone _ _ _ ≫ M', by rw [IsConeAt, Category.assoc, hM']⟩

/-- An algebra is the operadic left Kan extension of its restriction to the cellular objects if and
only if all its cones are operadic colimits. -/
theorem isCellularKanExtension_iff (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    IsCellularKanExtension p I M ↔
      ∀ ξ F, IsConeAt p M ξ F → IsDeltaOperadicColimit p F := by
  refine ⟨fun h ξ F hF => ?_, fun h => ⟨hM, fun b hb => ?_⟩⟩
  · obtain ⟨F', hF', hw⟩ := h.2 (corollaVertex ξ) rfl
    obtain rfl : F = F' := (cancel_mono (activePart p).ι).1 (Eq.trans hF hF'.symm)
    exact hw
  · obtain ⟨ξ, rfl⟩ := exists_eq_corollaVertex b hb
    obtain ⟨F, hF⟩ := exists_isConeAt hM.1 ξ
    exact ⟨F, hF, h ξ F hF⟩

/-- The cone of an algebra at `ξ` in terms of the factorisations of `ξ`. -/
theorem IsConeAt.exists_iso {F : cone (cellularSlice ξ : SSet.{u}) ⟶ (activePart p : SSet.{u})}
    (hF : IsConeAt p M ξ F) : ∃ ε : (cellularSlice ξ : SSet.{u}) ≅ nerve (DeltaN.ActCell ξ)ᵒᵖ,
      pushout.inl _ _ ≫ F ≫ (activePart p).ι =
        ε.hom ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M := by
  obtain ⟨ε, hε⟩ := exists_sliceIso ξ
  exact ⟨ε, (congrArg (pushout.inl _ _ ≫ ·) hF).trans
    (by rw [reassoc_of% inl_activeCone ξ, reassoc_of% hε])⟩

/-- The cone point of the cone of an algebra at `ξ` lies over the corolla. -/
theorem IsConeAt.app_coneVertex_mem
    {F : cone (cellularSlice ξ : SSet.{u}) ⟶ (activePart p : SSet.{u})} (hF : IsConeAt p M ξ F)
    (hM : M ≫ p = NDelta.overProj I) :
    (F.app _ (coneVertex _)).1 ∈ (deltaUnderlying n p).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff p _ _).2 ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) (coneVertex _)
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hM (op ⦋0⦌)) (corollaVertex ξ).1
  refine (congrArg (p.app _) (e₁.trans ?_)).trans e₂
  exact congrArg (((activePart _).ι ≫ M).app _) (coneDesc_coneVertex _ _ _)

/-- The cone of an algebra at `ξ` is a weak operadic colimit if and only if the value at `ξ` is the
colimit of the values, pushed forward, at the cellular objects through which `ξ` factors. -/
theorem IsConeAt.isWeak_iff {F : cone (cellularSlice ξ : SSet.{u}) ⟶ (activePart p : SSet.{u})}
    (hF : IsConeAt p M ξ F) (hp : IsCoCartesianFibration p) (hM : M ≫ p = NDelta.overProj I) :
    IsWeakDeltaOperadicColimit p F ↔
      ∃ h x, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) h ∧
        IsColimitCocone h x := by
  have := hp.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨ε, hε⟩ := hF.exists_iso
  refine ⟨fun hw => ?_, fun ⟨h, x, H, hx⟩ => ?_⟩
  · obtain ⟨G, h, h₁, h₂, h₀, hx⟩ := exists_activeFactorisation hp
      (x := ⟨_, hF.app_coneVertex_mem hM⟩) (g := pushout.inl _ _ ≫ F ≫ (activePart p).ι) (by
        rw [reassoc_of% ι₁_inl, const_comp]
        rfl) fun k => isActiveEdge_app (pushout.inl _ _ ≫ F) _
    have H : FactorsThrough p (pushout.inl _ _ ≫ F ≫ (activePart p).ι) h := ⟨G, h₁, h₂, h₀⟩
    refine ⟨_, _, ?_, ((H.isWeakDeltaOperadicColimit_iff hx rfl).1 hw).iso_comp ε.symm⟩
    have H' := H.whiskerRight ε.inv
    rwa [hε, ← comp_whiskerRight_assoc, ε.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp] at H'
  · have H' := H.whiskerRight ε.hom
    rw [← hε] at H'
    exact (H'.isWeakDeltaOperadicColimit_iff (hx.iso_comp ε).1 (H'.app_coneVertex (hx.iso_comp ε).1
      (ε.inv.app _ (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))))).2 (hx.iso_comp ε)

/-- An algebra is composite if and only if all its cones are weak operadic colimits. -/
theorem isComposite_iff (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    DeltaAlg.IsComposite p I M ↔ ∀ ξ F, IsConeAt p M ξ F → IsWeakDeltaOperadicColimit p F := by
  have hc := hp.isCoCartesianFibration
  refine ⟨fun h ξ F hF => ?_, fun h => ⟨hp, hgood, hM, fun ξ => ?_⟩⟩
  · obtain ⟨G, c, x, h₁, h₂, h₀, hx⟩ := h.2.2.2 ξ
    exact (hF.isWeak_iff hc hM.1).2 ⟨c, x, ⟨G, h₁, h₂, h₀⟩, hx⟩
  · obtain ⟨F, hF⟩ := exists_isConeAt hM.1 ξ
    obtain ⟨c, x, ⟨G, h₁, h₂, h₀⟩, hx⟩ := (hF.isWeak_iff hc hM.1).1 (h ξ F hF)
    exact ⟨G, c, x, h₁, h₂, h₀, hx⟩

/-- If tensoring with objects preserves colimits, then an algebra is composite if and only if it is
the operadic left Kan extension of its restriction to the cellular objects. -/
theorem isComposite_iff_of_preservesColimitsOfShape (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (H : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
      (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
      IsPullback t r p (NDelta.incl k) →
        IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
          ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
            PreservesColimitsOfShape (cellularSlice ξ : SSet.{u}) T)
    (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    DeltaAlg.IsComposite p I M ↔ IsCellularKanExtension p I M := by
  rw [isComposite_iff hp hgood hM, isCellularKanExtension_iff hM]
  refine forall₃_congr fun ξ F _ => (isDeltaOperadicColimit_iff_isWeak hp.isCoCartesianFibration
    (fun k D r t sq => (hgood k D r ⟨hp, t, sq⟩).1) (fun k D r t Y T sq hT => ?_) F).symm
  exact H k D r t Y T sq hT ξ

end ComparisonTheorems.CompositeAlgebra
