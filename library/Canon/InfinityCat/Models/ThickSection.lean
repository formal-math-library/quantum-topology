import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.Models.ThickPoint
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# The section of a thick point

The section at one object of the monoidal infinity-category `N(Δᵒᵖ) ⊗ N(Bool)`, whose fibres have
two isomorphic objects, has the properties of a left action on a point, except that it is not an
isofibration.

## Main results

* `InfinityCat.ThickPoint.section_properties`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The section at `false` of the thick point. -/
noncomputable def ThickPoint.baseSection : NDelta.{0} 1 ⟶ NDelta.{0} 1 ⊗ nerve (Codiscrete Bool) :=
  lift (𝟙 _) (SSet.const (nerveEquiv.symm (Codiscrete.mk false)))

/-- The section has the properties of a left action on a point, isofibration apart. -/
theorem ThickPoint.section_properties :
    IsDeltaMonoidal 1 (fst (NDelta.{0} 1) (nerve (Codiscrete Bool))) ∧
      IsCoCartesianFibration (ThickPoint.baseSection ≫ fst _ _) ∧
      (∀ e, IsCoCartesianEdge (ThickPoint.baseSection ≫ fst _ _) e →
        IsCoCartesianEdge (fst (NDelta.{0} 1) (nerve (Codiscrete Bool)))
          (ThickPoint.baseSection.app _ e)) ∧
      ∀ n : ℕ, ∃ F : (fibre (ThickPoint.baseSection ≫ fst _ _) (NDelta.pt fun _ => ⦋n⦌) :
          SSet.{0}) ⟶ tensoredUnderlying (fst _ _) ThickPoint.baseSection,
        IsAssociatedFunctor (ThickPoint.baseSection ≫ fst _ _)
            (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) F ∧
          IsEquivalence (lift (fibreMap ThickPoint.baseSection rfl
            (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
  unfold ThickPoint.baseSection
  have := HigherCat.kanComplex_nerve_codiscrete Bool
  let r : NDelta.{0} 1 ⟶ NDelta.{0} 1 ⊗ nerve (Codiscrete Bool) :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (Codiscrete.mk false)))
  let p := fst (NDelta.{0} 1) (nerve (Codiscrete Bool))
  have hr : r ≫ p = 𝟙 _ := lift_fst _ _
  refine ⟨isDeltaMonoidal_fst _ fun _ => ThickPoint.isEquivalence_pi_lift_id _ Bool, ?_,
    fun e _ => isCoCartesianEdge_fst _ _ _, fun n => ?_⟩
  · exact (congrArg IsCoCartesianFibration hr).mpr (isCoCartesianFibration_id _)
  have hpt : ∀ {s : (NDelta.{0} 1) _⦋0⦌} {Δ : SimplexCategoryᵒᵖ}
      (x y : ((fibre (r ≫ p) s : SSet.{0})).obj Δ), x = y := by
    intro s Δ x y
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
    obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 y.2
    refine Subtype.ext (hφ.symm.trans (Eq.trans ?_ hψ))
    rw [Subsingleton.elim φ ψ]
  let s : (NDelta.{0} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n⦌
  let s₀ : (NDelta.{0} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have hsub : ∀ (t : (NDelta.{0} 1) _⦋0⦌) {K : SSet.{0}}
      (f g : K ⟶ (fibre (r ≫ p) t : SSet.{0})), f = g := fun t K f g => by
    ext Δ x
    exact hpt _ _
  have hmem : ∀ (t : (NDelta.{0} 1) _⦋0⦌), t ∈ (fibre (r ≫ p) t).obj (op ⦋0⦌) := fun t =>
    (vertex_mem_fibre_iff _ _ _).2 (congrFun (congrArg (fun φ : NDelta.{0} 1 ⟶ NDelta.{0} 1 =>
      ⇑(φ.app (op ⦋0⦌))) hr) t)
  have hrange : ∀ t (K : SSet.{0}), Subcomplex.range (const (X := K) t) ≤ fibre (r ≫ p) t :=
    fun t K => range_le_fibre _ t _ (by rw [hr, Category.comp_id])
  let pt₀ : (fibre (r ≫ p) s₀ : SSet.{0}) _⦋0⦌ := ⟨s₀, hmem s₀⟩
  let F : (fibre (r ≫ p) s : SSet.{0}) ⟶ fibre (r ≫ p) s₀ := const pt₀
  refine ⟨F, ⟨snd _ _ ≫ yonedaEquiv.symm (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).edge, ⟨?_, fun k => ?_⟩, ?_,
    ?_⟩, ?_⟩
  · rw [Category.assoc, hr]
    exact congrArg (snd _ _ ≫ ·) (Category.comp_id _)
  · exact (congrArg (fun φ => IsCoCartesianEdge φ _) hr).mpr (isCoCartesianEdge_id _)
  · rw [ι₀_snd_yonedaEquiv_symm, (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).src_eq]
    exact (fibre_ι_comp (r ≫ p) s).symm.trans
      ((congrArg ((fibre (r ≫ p) s).ι ≫ ·) hr).trans (Category.comp_id _))
  · rw [ι₁_snd_yonedaEquiv_symm, (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).tgt_eq]
    exact (const_comp pt₀ (fibre (r ≫ p) s₀).ι).symm
  let eS : (fibre (r ≫ p) s : SSet.{0}) ≅ nerve (Codiscrete PUnit.{1}) :=
    { hom := const (nerveEquiv.symm (Codiscrete.mk PUnit.unit))
      inv := const ⟨s, hmem s⟩
      hom_inv_id := hsub s _ _
      inv_hom_id := hom_ext_nerve_codiscrete fun _ => ComposableArrows.ext₀ rfl }
  let eT : nerve (Codiscrete Bool) ≅
      (fibre p s : SSet.{0}) ⊗ (fibre (r ≫ p) s₀ : SSet.{0}) :=
    (fibreFstIso _ _ s).symm ≪≫
      { hom := lift (𝟙 _) (const pt₀)
        inv := fst _ _
        hom_inv_id := lift_fst _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
          ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) (lift_fst _ _)).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
          (hsub s₀ _ _) }
  have hE := (EquivalenceSanity.isEquivalence_nerveMap
    (@Functor.asEquivalence _ _ _ _ (Codiscrete.functorOfFun fun _ : PUnit.{1} => false)
      { faithful := ⟨fun _ => rfl⟩
        full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
        essSurj := ⟨fun _ => ⟨Codiscrete.mk PUnit.unit, ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩⟩⟩⟩ }
      )).iso_comp_iso eS eT
  refine (congrArg IsEquivalence ?_).mp hE
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hsub s₀ _ _)
  refine (cancel_mono (fibreFstIso _ _ s).hom).1 (hom_ext_nerve_codiscrete fun x => ?_)
  rfl

end InfinityCat
