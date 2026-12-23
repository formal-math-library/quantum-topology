import Canon.CategoryTheory.InfinityOne.Cat
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.OverSliceLifting

/-!
# The cone space as a pullback of a fat slice

The cones over a diagram `p : K ⟶ X` are the arrows of `Fun(K, X)` from a constant diagram to `p`.
So the simplicial set of cones is the pullback, along the constant-diagram map
`X ⟶ Fun(K, X)`, of the fat slice of `Fun(K, X)` over the vertex `p`.

## Main definitions and results

* `ComparisonTheorems.LimitOfDiagram.toFatSlice`: the map from the cones over `p` to the fat slice of
  `Fun(K, X)` over `p`.
* `ComparisonTheorems.LimitOfDiagram.isPullback_toFatSlice`: the cones form the pullback.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet InfinityCat

namespace ComparisonTheorems.LimitOfDiagram

variable {K X Z : SSet.{u}} {p : K ⟶ X}

/-- A family of cones over `p`, as a family of arrows of `Fun(K, X)`. -/
noncomputable def arrowCylinder (f : Z ⟶ coneSpace p) : Z ⊗ Δ[1] ⟶ (ihom K).obj X :=
  curry ((α_ K Z Δ[1]).inv ≫ coneSpaceCylinder f)

/-- The arrows of a restricted family of cones. -/
theorem arrowCylinder_comp {Z' : SSet.{u}} (j : Z' ⟶ Z) (f : Z ⟶ coneSpace p) :
    arrowCylinder (j ≫ f) = j ▷ Δ[1] ≫ arrowCylinder f := by
  rw [arrowCylinder, arrowCylinder, coneSpaceCylinder_comp, ← curry_natural_left]
  simp

/-- The arrows of a family of cones start at the constant diagrams at the apexes. -/
theorem ι₀_arrowCylinder (f : Z ⟶ coneSpace p) :
    ι₀ ≫ arrowCylinder f = (f ≫ pullback.snd _ _) ≫ constDiagram K X := by
  have e : K ◁ (ι₀ : Z ⟶ Z ⊗ Δ[1]) ≫ (α_ K Z Δ[1]).inv = ι₀ := by
    ext n x <;> rfl
  rw [arrowCylinder, constDiagram, ← curry_natural_left, ← curry_natural_left, reassoc_of% e,
    ι₀_coneSpaceCylinder, whiskerLeft_snd]

/-- The arrows of a family of cones over `p` end at `p`. -/
theorem ι₁_arrowCylinder (f : Z ⟶ coneSpace p) :
    ι₁ ≫ arrowCylinder f = const (diagramVertex p) := by
  have e : K ◁ (ι₁ : Z ⟶ Z ⊗ Δ[1]) ≫ (α_ K Z Δ[1]).inv = ι₁ := by
    ext n x <;> rfl
  rw [arrowCylinder, ← curry_natural_left, reassoc_of% e, ι₁_coneSpaceCylinder, const_diagramVertex]

/-- The arrow of `Fun(K, X)` from a constant diagram to `p` that a cone over `p` is, as a map from
the cones over `p` to the fat slice of `Fun(K, X)` over the vertex `p`. -/
noncomputable def toFatSlice (p : K ⟶ X) :
    coneSpace p ⟶ altSliceOver (SSet.yonedaEquiv.symm (diagramVertex p)) :=
  altSliceOver.lift (fst _ Δ[0] ▷ Δ[1] ≫ arrowCylinder (𝟙 (coneSpace p)))
    (pullback.snd _ _ ≫ constDiagram K X)
    (by rw [ι₀_comp_assoc, ι₀_arrowCylinder, Category.id_comp])
    (by
      rw [ι₁_comp_assoc, ι₁_arrowCylinder, comp_const,
        (Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_const (diagramVertex p)).symm, comp_const])

/-- The fat slice projects a cone to the constant diagram at its apex. -/
theorem toFatSlice_forget (p : K ⟶ X) :
    toFatSlice p ≫ altSliceOver.forget _ = pullback.snd _ _ ≫ constDiagram K X :=
  altSliceOver.lift_forget _ _ _ _

/-- The cylinder of a family of cones in the fat slice is its family of arrows. -/
theorem comp_toFatSlice_cocone (f : Z ⟶ coneSpace p) :
    (f ≫ toFatSlice p) ▷ Δ[1] ≫ altSliceOver.cocone (diagramVertex p) = arrowCylinder f := by
  have h : toFatSlice p ▷ Δ[1] ≫ altSliceOver.cocone (diagramVertex p) =
      arrowCylinder (𝟙 (coneSpace p)) := by
    have e : lift (𝟙 (coneSpace p)) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
        fst (coneSpace p) Δ[0] ▷ Δ[1] = 𝟙 _ := by
      rw [← comp_whiskerRight, lift_fst, id_whiskerRight]
    have h' := (altSliceOver.whiskerRight_comp_cocone (toFatSlice p)).trans
      (altSliceOver.lift_eval _ _ _ _)
    rw [← Category.id_comp (toFatSlice p ▷ Δ[1] ≫ _), ← e, Category.assoc, h', reassoc_of% e]
  rw [comp_whiskerRight_assoc, h, ← arrowCylinder_comp, Category.comp_id]

/-- **The cones over `p` are the pullback of the fat slice of `Fun(K, X)` over the vertex `p`,
along the constant-diagram map.** -/
theorem isPullback_toFatSlice (p : K ⟶ X) :
    IsPullback (toFatSlice p) (pullback.snd _ _) (altSliceOver.forget _) (constDiagram K X) := by
  have hex : ∀ s : PullbackCone (altSliceOver.forget (SSet.yonedaEquiv.symm (diagramVertex p)))
      (constDiagram K X), ∃ f : s.pt ⟶ coneSpace p, f ≫ toFatSlice p = s.fst ∧
        f ≫ pullback.snd _ _ = s.snd := fun s => by
    obtain ⟨f, hf, hf'⟩ := exists_coneSpaceCylinder_eq (p := p) ((α_ K s.pt Δ[1]).hom ≫
      uncurry (s.fst ▷ Δ[1] ≫ altSliceOver.cocone (diagramVertex p))) s.snd
      (by
        have e : (ι₀ : K ⊗ s.pt ⟶ (K ⊗ s.pt) ⊗ Δ[1]) ≫ (α_ K s.pt Δ[1]).hom = K ◁ ι₀ := by
          ext n x <;> rfl
        rw [reassoc_of% e, ← uncurry_natural_left, ι₀_comp_assoc, altSliceOver.ι₀_cocone,
          s.condition, uncurry_natural_left]
        exact (K ◁ s.snd ≫= uncurry_curry _).trans (whiskerLeft_snd _ _))
      (by
        have e : (ι₁ : K ⊗ s.pt ⟶ (K ⊗ s.pt) ⊗ Δ[1]) ≫ (α_ K s.pt Δ[1]).hom = K ◁ ι₁ := by
          ext n x <;> rfl
        rw [reassoc_of% e, ← uncurry_natural_left, ι₁_comp_assoc, altSliceOver.ι₁_cocone,
          comp_const, const_diagramVertex, uncurry_curry])
    refine ⟨f, altSliceOver.hom_ext_cocone ?_, hf'⟩
    rw [comp_toFatSlice_cocone, arrowCylinder, hf, Iso.inv_hom_id_assoc, curry_uncurry]
  refine ⟨⟨toFatSlice_forget p⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (hex s).choose)
    (fun s => (hex s).choose_spec.1) (fun s => (hex s).choose_spec.2) fun s m h₁ h₂ => ?_⟩⟩
  refine coneSpace_hom_ext ?_ (h₂.trans (hex s).choose_spec.2.symm)
  have h := congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.cocone (diagramVertex p))
    (h₁.trans (hex s).choose_spec.1.symm)
  simp only [comp_toFatSlice_cocone] at h
  exact (cancel_epi (α_ K s.pt Δ[1]).inv).1 (curry_injective h)

end ComparisonTheorems.LimitOfDiagram
