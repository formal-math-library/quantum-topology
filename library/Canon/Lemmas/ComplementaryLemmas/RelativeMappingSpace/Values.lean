import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Basic
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The values of the points of a relative mapping space

A point of the relative mapping space of `X` and `Y` over `c` has a value at the identity of `c`, a
map from `X c` to `Y c`.  These maps commute with the maps that `X` and `Y` assign to an edge.

## Main definitions and results

* `ComplementaryLemmas.RelativeMappingSpace.evaluation`: the values, as a transformation.
* `ComplementaryLemmas.RelativeMappingSpace.pointValue`: the value of a point.
* `ComplementaryLemmas.RelativeMappingSpace.pointValue_comp`: the values at the ends of an edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C M T : SSet.{u}}

/-- The identity arrows. -/
def identityArrows (f : T ⟶ C) : T ⟶ arrowsFrom f where
  app k := ↾fun t ↦ ⟨(t, fst _ _ ≫ SSet.yonedaEquiv.symm (f.app k t)), ι₀_fst_assoc _ _⟩
  naturality k j b := ConcreteCategory.hom_ext _ _ fun t ↦ by
    refine Subtype.ext (Prod.ext rfl ?_)
    change fst _ _ ≫ SSet.yonedaEquiv.symm (f.app j (T.map b t)) =
      (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (f.app k t)
    rw [whiskerRight_fst_assoc, SSet.yonedaEquiv_symm_naturality_left, NatTrans.naturality_apply]
    rfl

theorem identityArrows_target (f : T ⟶ C) : identityArrows f ≫ arrowsFrom.target f = f := by
  ext k t
  exact (congrArg SSet.yonedaEquiv (ι₁_fst_assoc _ _)).trans (Equiv.apply_symm_apply _ _)

variable (X Y : C ⟶ M)

/-- The values at the identities of the points of the relative mapping space. -/
def evaluation : relativeMappingSpace X Y ⊗ Δ[1] ⟶ M :=
  identityArrows (relativeMappingSpace.proj X Y) ▷ Δ[1] ≫
    transformation (Category.id_comp (relativeMappingSpace.proj X Y))

theorem ι₀_evaluation : ι₀ ≫ evaluation X Y = relativeMappingSpace.proj X Y ≫ X := by
  rw [evaluation, ι₀_comp_assoc, ι₀_transformation, reassoc_of% identityArrows_target]

theorem ι₁_evaluation : ι₁ ≫ evaluation X Y = relativeMappingSpace.proj X Y ≫ Y := by
  rw [evaluation, ι₁_comp_assoc, ι₁_transformation, reassoc_of% identityArrows_target]

variable {X Y}

/-- The value of a point of the relative mapping space. -/
def pointValue (v : (relativeMappingSpace X Y) _⦋0⦌) :
    Edge (X.app _ ((relativeMappingSpace.proj X Y).app _ v))
      (Y.app _ ((relativeMappingSpace.proj X Y).app _ v)) :=
  MapEdge.component (evaluation X Y) (ι₀_evaluation X Y) (ι₁_evaluation X Y) v

/-- **The values at the ends of an edge** commute with the images of the edge below. -/
theorem pointValue_comp [Quasicategory M] {v w : (relativeMappingSpace X Y) _⦋0⦌} (e : Edge v w) :
    edgeClass (pointValue v) ≫ edgeClass ((e.map (relativeMappingSpace.proj X Y)).map Y) =
      edgeClass ((e.map (relativeMappingSpace.proj X Y)).map X) ≫ edgeClass (pointValue w) :=
  homMk_component_square (evaluation X Y) (ι₀_evaluation X Y) (ι₁_evaluation X Y) e

section Lift

variable {f : T ⟶ C} {l : T ⟶ relativeMappingSpace X Y}
  (hl : l ≫ relativeMappingSpace.proj X Y = f)

include hl in
/-- The evaluation along a lift. -/
theorem whiskerRight_evaluation :
    l ▷ Δ[1] ≫ evaluation X Y = identityArrows f ▷ Δ[1] ≫ transformation hl := by
  subst hl
  ext k ⟨t, s⟩
  rfl

/-- The transformation of the lift given by a transformation. -/
theorem transformation_ofTransformation (θ : arrowsFrom f ⊗ Δ[1] ⟶ M)
    (h₀ : ι₀ ≫ θ = arrowsFrom.target f ≫ X) (h₁ : ι₁ ≫ θ = arrowsFrom.target f ≫ Y) :
    transformation (ofTransformation_proj θ h₀ h₁) = θ := by
  ext k ⟨p, s⟩
  have h : component (ofTransformation_proj θ h₀ h₁) p = SSet.yonedaEquiv.symm p ▷ Δ[1] ≫ θ := by
    obtain ⟨h, e⟩ := (value_eq_some_iff θ).1 (component_eq_some (ofTransformation_proj θ h₀ h₁) p)
    refine e.symm.trans (congrArg (SSet.yonedaEquiv.symm · ▷ Δ[1] ≫ θ) ?_)
    have e₀ : T.map (𝟙 k.unop).op p.1.1 = p.1.1 := Functor.map_id_apply T k p.1.1
    exact Subtype.ext (Prod.ext e₀ rfl)
  refine (congrArg (fun φ : SSet.stdSimplex.obj k.unop ⊗ Δ[1] ⟶ M ↦
    φ.app k (SSet.yonedaEquiv (𝟙 _), s)) h).trans (congrArg (θ.app k) (Prod.ext ?_ rfl))
  exact Equiv.apply_symm_apply SSet.yonedaEquiv p

end Lift

/-- A transformation is that of some lift. -/
theorem exists_transformation_eq {f : T ⟶ C} (θ : arrowsFrom f ⊗ Δ[1] ⟶ M)
    (h₀ : ι₀ ≫ θ = arrowsFrom.target f ≫ X) (h₁ : ι₁ ≫ θ = arrowsFrom.target f ≫ Y) :
    ∃ (l : T ⟶ relativeMappingSpace X Y) (hl : l ≫ relativeMappingSpace.proj X Y = f),
      transformation hl = θ :=
  ⟨ofTransformation θ h₀ h₁, ofTransformation_proj θ h₀ h₁, transformation_ofTransformation θ h₀ h₁⟩

/-- Over an object `c` out of which there are no arrows but the identity, a point of the relative
mapping space may have an identity as its value, if `X` and `Y` have the same value at `c`. -/
theorem exists_pointValue_eq {c : C _⦋0⦌}
    (hc : arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) = SSet.const c)
    (h : X.app _ c = Y.app _ c) : ∃ v : (relativeMappingSpace X Y) _⦋0⦌,
      (relativeMappingSpace.proj X Y).app _ v = c ∧ (pointValue v).edge = M.σ 0 (X.app _ c) := by
  have h₁ : ι₁ ≫ fst (arrowsFrom (SSet.const c : Δ[0] ⟶ C)) Δ[1] ≫
      arrowsFrom.target (SSet.const c) ≫ X = arrowsFrom.target (SSet.const c) ≫ Y := by
    refine (ι₁_fst_assoc _ _).trans ?_
    rw [hc, SSet.const_comp, SSet.const_comp, h]
  obtain ⟨l, hl, ht⟩ := exists_transformation_eq _ (ι₀_fst_assoc _ _) h₁
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have ho : (relativeMappingSpace.proj X Y).app _ (l.app _ o) = c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) o).trans (SSet.const_app_vertex c o)
  refine ⟨l.app _ o, ho, ?_⟩
  have h₂ : l ▷ Δ[1] ≫ evaluation X Y = fst _ _ ≫ SSet.const (X.app _ c) := by
    rw [whiskerRight_evaluation hl, ht, whiskerRight_fst_assoc, reassoc_of% identityArrows_target,
      SSet.const_comp]
  have h₃ : lift (SSet.const (l.app _ o)) (𝟙 Δ[1]) ≫ evaluation X Y =
      lift (SSet.const o) (𝟙 Δ[1]) ≫ fst _ _ ≫ SSet.const (X.app _ c) := by
    rw [← h₂, ← SSet.const_comp, ← Category.comp_id (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc,
      Category.comp_id]
  exact (congrArg SSet.yonedaEquiv h₃).trans ((component_fst_comp _ o).trans
    (congrArg (M.σ 0) (SSet.const_app_vertex _ o)))

end ComplementaryLemmas.RelativeMappingSpace
