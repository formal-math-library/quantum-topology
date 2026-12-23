/-
Paths of pinned edges are the invertible cells between their ends.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FoldLoop
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.FusionFieldTheory.Proofs.Core.PathArrow

/-!
# Paths of pinned edges and invertible cells

In a complete Segal space the arrow of a path of objects determines the path up to homotopy
relative to its ends, and every invertible arrow is one. So over some labels the paths of pinned
edges between two 1-morphisms, up to homotopy, are the invertible cells between them.

## Main results

* `HigherCat.pathArrow_eq_of_map_constMap`: a path is determined by its arrow.
* `FusionFieldTheory.Boundary.exists_edgePath_of_isIso`: every invertible cell is that of a path.
* `FusionFieldTheory.Boundary.IsPathCell.pathArrow_eq`: paths with one cell are homotopic.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow.DualLink

noncomputable section

namespace HigherCat

variable {Z : SimplicialObject SSet.{0}}

/-- The invertible arrows of a Segal space form a union of components of its arrows. -/
theorem isComponentInclusion_invSpace_ι (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) :
    IsComponentInclusion (invSpace Z).ι where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro m s v ⟨a, ha⟩
    refine ⟨⟨s, fun w => ?_⟩, rfl⟩
    refine (isInvertible_congr_of_π₀_mk_eq hZ ?_).1
      ((congrArg (IsInvertible Z) ha).mp (isInvertible_of_mem_invSpace a.2))
    rw [SimplexCategory.eq_const_of_zero v]
    exact π₀_mk_vertex_eq s _ _

/-- In a complete Segal space arrows of paths with one image are equal. -/
theorem injective_mapπ₀_map_constMap (h : IsCompleteSegalSpace Z) (x y : (Z _⦋0⦌) _⦋0⦌) :
    Function.Injective (SSet.mapπ₀ (mapSpace.map (constMap Z) x y)) := by
  have := h.1.1 0
  have := h.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_invSpace h.1.1
  have key : ∀ (k : Z _⦋0⦌ ⟶ Z _⦋0⦌) (_ : k = 𝟙 _)
      (h₁ : lift (𝟙 _) (𝟙 _) ≫ (k ⊗ₘ k) = (constMap Z).app (op ⦋1⦌) ≫
        lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₂ : lift (SSet.const x) (SSet.const y) ≫ (k ⊗ₘ k) = 𝟙 Δ[0] ≫
        lift (SSet.const (k.app (op ⦋0⦌) x)) (SSet.const (k.app (op ⦋0⦌) y))),
      Function.Injective (SSet.mapπ₀
        (hoPullback.map ((constMap Z).app (op ⦋1⦌)) (𝟙 Δ[0]) (k ⊗ₘ k) h₁ h₂)) := by
    rintro k rfl h₁ h₂
    let T := hoPullback.map (f' := (invSpace Z).ι ≫ FusionFieldTheory.Core.endsMap Z)
      (g := lift (SSet.const x) (SSet.const y)) (g' := lift (SSet.const x) (SSet.const y))
      (toInvSpace Z) (𝟙 Δ[0]) (𝟙 _)
      ((Category.comp_id _).trans (FusionFieldTheory.Core.toInvSpace_endsMap Z).symm) (by simp)
    have hT : IsWeakEquivalence T :=
      isWeakEquivalence_hoPullback_map h.2 (isWeakEquivalence_id _) _ _
    have hI : IsComponentInclusion (FusionFieldTheory.Core.invMapInclusion Z x y) :=
      (isComponentInclusion_invSpace_ι h.1.1).hoPullback_map (.of_isIso _) (.of_isIso _) _ _
    have : SSet.KanComplex (mapSpace Z x y) := kanComplex_hoPullback _ _
    have e : hoPullback.map ((constMap Z).app (op ⦋1⦌)) (𝟙 Δ[0]) (𝟙 _ ⊗ₘ 𝟙 _) h₁ h₂ =
        T ≫ FusionFieldTheory.Core.invMapInclusion Z x y := by
      refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
      congr 1
      · rw [toInvSpace_ι]
        exact congrArg Z.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    intro a b hab
    obtain ⟨a, rfl⟩ := a.mk_surjective
    obtain ⟨b, rfl⟩ := b.mk_surjective
    have hc : ∀ c, SSet.mapπ₀ (FusionFieldTheory.Core.invMapInclusion Z x y)
        (SSet.mapπ₀ T (SSet.π₀.mk c)) =
        SSet.mapπ₀ (hoPullback.map ((constMap Z).app (op ⦋1⦌)) (𝟙 Δ[0]) (𝟙 _ ⊗ₘ 𝟙 _) h₁ h₂)
          (SSet.π₀.mk c) := fun c =>
      (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk T c)).trans ((SSet.mapπ₀_mk _ _).trans
        ((congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) c)) e.symm).trans
          (SSet.mapπ₀_mk _ c).symm))
    exact hT.bijective_mapπ₀.1
      (CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion hI
        ((hc a).trans (hab.trans (hc b).symm)))
  exact key _ (constMap_app_zero Z) _ _

/-- **A path is determined by its arrow** in a complete Segal space. -/
theorem pathArrow_eq_of_map_constMap (h : IsCompleteSegalSpace Z) {P Q : Δ[1] ⟶ Z _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ P = intervalVertex 0 ≫ Q)
    (h₁ : intervalVertex 1 ≫ P = intervalVertex 1 ≫ Q)
    (e : (pathArrow P).map (constMap Z) = (pathArrow Q).map (constMap Z)) :
    pathArrow P = pathArrow Q := by
  have := h.1.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow P)
    (p := ⟨pathEnd P 0⟩) (q := ⟨pathEnd P 1⟩) rfl rfl
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow Q)
    (p := ⟨pathEnd P 0⟩) (q := ⟨pathEnd P 1⟩) (congrArg SSet.yonedaEquiv h₀.symm)
    (congrArg SSet.yonedaEquiv h₁.symm)
  rw [← hu, ← hv] at e ⊢
  rw [← HoPoint.arrow_map (hZ' := h.1), ← HoPoint.arrow_map (hZ' := h.1)] at e
  rw [injective_mapπ₀_map_constMap h _ _ (HoPoint.arrow_injective e)]

end HigherCat

namespace FusionFieldTheory.Boundary

open CobordismLow.DimensionTwo.DualPart HigherCat.Bridge

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {k : SegalGamma} {x y : LabelBicat hC k} {f g e : x ⟶ y}

/-- The pinned edges over some labels form a complete Segal space in the second direction. -/
theorem isCompleteSegalSpace_label_edges (hC : IsSymmetricMonoidalComplete C) (k : SegalGamma) :
    IsCompleteSegalSpace ((pinned ((C.obj k).cells 1)) _⦋1⦌) :=
  isCompleteSegalSpace_pinned_row (isCompleteSegalSpace_cells_row hC k) _

/-- **Every invertible cell is the cell of a path.** -/
theorem exists_edgePath_of_isIso (η : f ⟶ g) [IsIso η] :
    ∃ P : EdgePath C k, intervalVertex 0 ≫ P = SSet.const f.edge ∧
      intervalVertex 1 ≫ P = SSet.const g.edge ∧ IsPathCell η P := by
  have h := isCompleteSegalSpace_label_edges hC k
  have := h.1.1 0
  obtain ⟨η', h₁, h₂⟩ := (inferInstance : IsIso η).out
  let w : MarkedArr.point f ⟶ MarkedArr.point g := η
  have : IsIso w := ⟨η', h₁, h₂⟩
  obtain ⟨u, hs, ht, hu⟩ := isPath_of_isIso h w
  obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq u
  exact ⟨P, hP₀.trans (congrArg SSet.const hs), hP₁.trans (congrArg SSet.const ht),
    hu.symm.trans (congrArg (HoArrow.map _) hP.symm)⟩

/-- **Paths with one cell are homotopic relative to their ends.** -/
theorem IsPathCell.pathArrow_eq {η : f ⟶ g} {P Q : EdgePath C k}
    (h₀ : intervalVertex 0 ≫ P = intervalVertex 0 ≫ Q)
    (h₁ : intervalVertex 1 ≫ P = intervalVertex 1 ≫ Q)
    (hP : IsPathCell η P) (hQ : IsPathCell η Q) : pathArrow P = pathArrow Q :=
  pathArrow_eq_of_map_constMap (isCompleteSegalSpace_label_edges hC k) h₀ h₁
    (hP.symm.trans hQ)

end FusionFieldTheory.Boundary
