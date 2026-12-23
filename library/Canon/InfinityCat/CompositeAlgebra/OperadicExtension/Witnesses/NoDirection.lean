/-
Operadic colimits and Kan extensions with no tensor product.
-/
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.WeakOperadicColimit
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.NerveZero
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.TerminalColimit

/-!
# Operadic colimits and Kan extensions with no tensor product

An infinity-category with no tensor products is an infinity-category with its only map to a point.
There the operadic colimits are the colimits, and the operadic left Kan extensions are the left Kan
extensions.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isDeltaOperadicColimit_zero_iff`
* `ComparisonTheorems.CompositeAlgebra.isDeltaOperadicLeftKanExtension_zero_iff`
* `ComparisonTheorems.CompositeAlgebra.isCellularKanExtension_zero`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

variable {B C K : SSet.{u}}

/-- With no tensor products every edge is active. -/
theorem activePart_zero (p : C ⟶ NDelta.{u} 0) : activePart p = ⊤ :=
  top_le_iff.1 fun _ _ _ _ k => k.elim0

/-- With no tensor products the operadic colimits are the colimits. -/
theorem isDeltaOperadicColimit_zero_iff [Quasicategory C] (p : C ⟶ NDelta.{u} 0)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = const x)
    {F : cone K ⟶ (activePart p : SSet.{u})} (hF : F ≫ (activePart p).ι = coneDesc h x hx) :
    IsDeltaOperadicColimit p F ↔ IsColimitCocone h x := by
  have hfib : deltaUnderlying 0 p = ⊤ := fibre_zero_eq_top p _
  have : IsIso (deltaUnderlying 0 p).ι := isIso_ι_of_eq_top hfib
  let F' : cone K ⟶ (deltaUnderlying 0 p : SSet.{u}) :=
    Subcomplex.lift (coneDesc h x hx) (hfib.symm ▸ le_top)
  have hF' : F' ≫ (deltaUnderlying 0 p).ι = coneDesc h x hx := rfl
  refine (and_iff_left fun k => k.elim0).trans ?_
  refine (isWeakDeltaOperadicColimit_iff (F' := F') (G := fst _ _ ≫ coneDesc h x hx)
    (fun k => ⟨?_, fun i => i.elim0⟩) ((ι₀_fst_assoc _ _).trans hF.symm)
    (ι₁_fst_assoc _ _)).trans ?_
  · rw [component_fst_comp]
    exact isCoCartesianEdge_σ_zero (innerFibration_zero p) _
  · rw [← isColimitCocone_comp_iso_iff (deltaUnderlying 0 p).ι, Category.assoc, hF', inl_coneDesc]
    exact iff_of_eq (congrArg (IsColimitCocone h) (coneDesc_coneVertex h x hx))

/-! ### Kan extensions -/

/-- With no tensor products every map is an algebra. -/
theorem isDeltaAlg_zero [Quasicategory B] [Quasicategory C] (π : B ⟶ NDelta.{u} 0)
    (p : C ⟶ NDelta.{u} 0) (F : B ⟶ C) : IsDeltaAlg π p F := by
  refine ⟨NDelta.hom_zero_ext _ _ _, fun e he _ => ?_⟩
  have : Quasicategory (NDelta.{u} 0) := inferInstanceAs (Quasicategory (nerve _))
  have hb : (NDelta.{u} 0).IsInvertibleEdge (π.app _ e) :=
    ⟨(Edge.InvStruct.invStructId (NDelta.corolla 0)).ofEq (Subsingleton.elim _ _)⟩
  obtain ⟨I⟩ := he.isInvertibleEdge_of_base (innerFibration_zero π) (Edge.mk' e) hb
  exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_zero p) ((Edge.mk' e).map F)
    ⟨(I.map F).ofEq rfl⟩

/-- The map from the slice over an object to the slice over its image. -/
noncomputable def sliceMap (f : B ⟶ C) (b : B _⦋0⦌) :
    altSliceOver (yonedaEquiv.symm b) ⟶ altSliceOver (yonedaEquiv.symm (f.app _ b)) where
  app d := ↾fun s => ⟨⟨s.1.1 ≫ f, s.1.2 ≫ f⟩, by rw [← Category.assoc, s.2.1, Category.assoc], by
    rw [← Category.assoc, s.2.2, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective (by simp))⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

/-- The map of slices is compatible with the projections. -/
theorem sliceMap_forget (f : B ⟶ C) (b : B _⦋0⦌) :
    sliceMap f b ≫ altSliceOver.forget _ = altSliceOver.forget _ ≫ f := by
  ext d s
  exact SSet.yonedaEquiv_comp _ _

/-- For an isomorphism the map of slices is bijective. -/
theorem bijective_sliceMap (f : B ⟶ C) [IsIso f] (b : B _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((sliceMap f b).app d) := by
  refine ⟨fun s t h => Subtype.ext (Prod.ext ?_ ?_), fun s => ?_⟩
  · exact (cancel_mono f).1 (congrArg (fun r => r.1.1) h)
  · exact (cancel_mono f).1 (congrArg (fun r => r.1.2) h)
  · refine ⟨⟨⟨s.1.1 ≫ inv f, s.1.2 ≫ inv f⟩, by rw [← Category.assoc, s.2.1, Category.assoc], by
      rw [← Category.assoc, s.2.2, Category.assoc]
      exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective (by simp))⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id])
    · exact (Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id])

/-- With no tensor products the active morphisms from objects of `A` to `b` are the morphisms. -/
theorem exists_activeOver_iso (π : B ⟶ NDelta.{u} 0) (A : B.Subcomplex)
    (b : (activePart π : SSet.{u}) _⦋0⦌) :
    ∃ e : (activeOver π A b : SSet.{u}) ≅ A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1)),
      e.hom ≫ Subcomplex.ι _ = (activeOver π A b).ι ≫ sliceMap (activePart π).ι b := by
  have : IsIso (activePart π).ι := isIso_ι_of_eq_top (activePart_zero π)
  have key : ∀ {d} (s : (altSliceOver (yonedaEquiv.symm b)).obj d),
      (sliceMap (activePart π).ι b).app d s ∈
        (A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1))).obj d ↔
      s ∈ (activeOver π A b).obj d := fun {d} s =>
    iff_of_eq (congrArg (· ∈ A.obj d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sliceMap_forget (activePart π).ι b) d) s))
  let φ : (activeOver π A b : SSet.{u}) ⟶
      A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1)) :=
    Subcomplex.lift ((activeOver π A b).ι ≫ sliceMap (activePart π).ι b) (by
      rintro d _ ⟨s, rfl⟩
      exact (key s.1).2 s.2)
  have : ∀ d, IsIso (φ.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun s t h => Subtype.ext ((bijective_sliceMap _ b d).1 (congrArg Subtype.val h)), fun s => by
      obtain ⟨t, ht⟩ := (bijective_sliceMap (activePart π).ι b d).2 s.1
      exact ⟨⟨t, (key t).1 (ht ▸ s.2)⟩, Subtype.ext ht⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ, rfl⟩

/-- With no tensor products the operadic left Kan extensions are the left Kan extensions: the value
at each object `b` is the colimit of the values at the objects of `A` over `b`. -/
theorem isDeltaOperadicLeftKanExtension_zero_iff [Quasicategory B] [Quasicategory C]
    (π : B ⟶ NDelta.{u} 0) (A : B.Subcomplex) (p : C ⟶ NDelta.{u} 0) (F : B ⟶ C) :
    IsDeltaOperadicLeftKanExtension π A p F ↔ ∀ b : B _⦋0⦌,
      IsColimitCocone ((A.preimage (altSliceOver.forget (yonedaEquiv.symm b))).ι ▷ Δ[1] ≫
        altSliceOver.cocone b ≫ F) (F.app _ b) := by
  have hb : ∀ b : B _⦋0⦌, b ∈ (activePart π).obj (op ⦋0⦌) := fun b => by
    rw [activePart_zero]
    trivial
  have key : ∀ b : (activePart π : SSet.{u}) _⦋0⦌,
      (∃ G : cone (activeOver π A b : SSet.{u}) ⟶ (activePart p : SSet.{u}),
        G ≫ (activePart p).ι = activeCone π A b ≫ (activePart π).ι ≫ F ∧
          IsDeltaOperadicColimit p G) ↔
      IsColimitCocone ((A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1))).ι ▷ Δ[1] ≫
        altSliceOver.cocone b.1 ≫ F) (F.app _ b.1) := fun b => by
    obtain ⟨e, he⟩ := exists_activeOver_iso π A b
    have hx : ι₁ ≫ (A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1))).ι ▷ Δ[1] ≫
        altSliceOver.cocone b.1 ≫ F = const (F.app _ b.1) := by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]
    have w : e.hom ▷ Δ[1] ≫ (A.preimage (altSliceOver.forget (yonedaEquiv.symm b.1))).ι ▷ Δ[1] ≫
        altSliceOver.cocone b.1 ≫ F =
          ((activeOver π A b).ι ▷ Δ[1] ≫ altSliceOver.cocone b) ≫ (activePart π).ι ≫ F :=
      (comp_whiskerRight_assoc _ _ _ _).symm.trans
        ((congrArg (fun φ => φ ▷ Δ[1] ≫ altSliceOver.cocone b.1 ≫ F) he).trans rfl)
    rw [← isColimitCocone_whiskerRight_iff e _ _ hx, w]
    have hx' : ι₁ ≫ ((activeOver π A b).ι ▷ Δ[1] ≫ altSliceOver.cocone b) ≫ (activePart π).ι ≫ F =
        const (F.app _ b.1) := by
      rw [← w, ι₁_comp_assoc, hx, comp_const]
    have hG := coneDesc_comp ((activeOver π A b).ι ▷ Δ[1] ≫ altSliceOver.cocone b) b
      (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]) ((activePart π).ι ≫ F)
    refine ⟨fun ⟨G, h, hc⟩ => (isDeltaOperadicColimit_zero_iff p hx' (h.trans hG)).1 hc,
      fun h => ⟨Subcomplex.lift (activeCone π A b ≫ (activePart π).ι ≫ F)
        (le_top.trans (activePart_zero p).ge), rfl,
        (isDeltaOperadicColimit_zero_iff p hx' hG).2 h⟩⟩
  exact (and_iff_right (isDeltaAlg_zero π p F)).trans
    ⟨fun h b => (key ⟨b, hb b⟩).1 (h _ (Subsingleton.elim _ _)), fun h b _ => (key b).2 (h b.1)⟩

/-- With no tensor products every algebra is the operadic left Kan extension of its restriction to
the cellular objects. -/
theorem isCellularKanExtension_zero [Quasicategory C] (p : C ⟶ NDelta.{u} 0)
    (I : Fin 0 → SimplexCategory) (M : NDelta.over.{u} I ⟶ C) : IsCellularKanExtension p I M := by
  obtain ⟨m, rfl⟩ := NDelta.exists_eq_const_of_over_zero I M
  refine (isDeltaOperadicLeftKanExtension_zero_iff _ _ p _).2 fun b => ?_
  let A : (NDelta.over.{u} I).Subcomplex :=
    Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op)
  let K : (altSliceOver (yonedaEquiv.symm b)).Subcomplex :=
    A.preimage (altSliceOver.forget (yonedaEquiv.symm b))
  have hA : ∀ v : (NDelta.over.{u} I) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v =>
    ⟨nerveEquiv.symm (op ⟨Over.mk (𝟙 _), fun k => k.elim0⟩), Subsingleton.elim _ _⟩
  let v₀ : (K : SSet.{u}) _⦋0⦌ :=
    ⟨⟨⟨const b, const b⟩, NDelta.hom_over_zero_ext _ _ _ _, NDelta.hom_over_zero_ext _ _ _ _⟩, hA _⟩
  have hK : IsTerminal (K : SSet.{u}) := IsTerminal.ofUniqueHom (fun Z => const v₀) fun Z f => by
    ext d z
    exact Subtype.ext (Subtype.ext (Prod.ext (NDelta.hom_over_zero_ext _ _ _ _)
      (NDelta.hom_over_zero_ext _ _ _ _)))
  have h := isColimitCocone_const_of_isTerminal hK m
  rw [← comp_const (K.ι ▷ Δ[1]), ← comp_const (altSliceOver.cocone b)] at h
  exact (congrArg (IsColimitCocone _) (SSet.const_app_vertex m b)).mpr h

end ComparisonTheorems.CompositeAlgebra
