import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.ConstantFunctor
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.SmallValues
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor

/-!
# Maps between constant functors

The relative mapping space of two constant functors with values `x` and `y` is the product of the
base with the space of maps from `x` to `y`, up to equivalence over the base.

## Main results

* `ComplementaryLemmas.RelativeMappingSpace.exists_isEquivalenceOver`
* `ComplementaryLemmas.RelativeMappingSpace.exists_isClassifiedBySpaces_constantMaps`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C M T T' : SSet.{u}}

section General

variable {X Y : C ⟶ M} {f : T ⟶ C} {l : T ⟶ relativeMappingSpace X Y}
  (hl : l ≫ relativeMappingSpace.proj X Y = f)

/-- The transformation of a restriction. -/
theorem transformation_comp (g : T' ⟶ T) (hg : (g ≫ l) ≫ relativeMappingSpace.proj X Y = g ≫ f) :
    transformation hg = arrowsFrom.map g f ▷ Δ[1] ≫ transformation hl := by
  subst hl
  ext k ⟨p, s⟩
  rfl

include hl in
/-- Lifts with one transformation are equal. -/
theorem eq_of_transformation_eq {l' : T ⟶ relativeMappingSpace X Y}
    (hl' : l' ≫ relativeMappingSpace.proj X Y = f) (h : transformation hl = transformation hl') :
    l = l' := by
  have h₁ := comp_ofTransformation (transformation hl) (𝟙 T) (ι₀_transformation hl)
    (ι₁_transformation hl) (l := l) hl rfl
  have h₂ := comp_ofTransformation (transformation hl) (𝟙 T) (ι₀_transformation hl)
    (ι₁_transformation hl) (l := l') hl' h
  exact h₁.symm.trans h₂

/-- Values at equal arrows are equal. -/
theorem component_congr {f' : T ⟶ C} (hl' : l ≫ relativeMappingSpace.proj X Y = f')
    {k : SimplexCategoryᵒᵖ} {p : (arrowsFrom f).obj k} {p' : (arrowsFrom f').obj k}
    (h : p.1 = p'.1) : component hl p = component hl' p' :=
  Option.some.inj ((component_eq_some hl p).symm.trans
    ((congrArg (fun q ↦ (l.app _ q.1).1.2 k.unop (𝟙 _) q.2) h).trans (component_eq_some hl' p')))

end General

/-- The part of the interval before a time that depends on the point. -/
def before (s : T ⟶ Δ[1]) : T ⊗ Δ[1] ⟶ T ⊗ Δ[1] :=
  lift (fst _ _) (s ▷ Δ[1] ≫ pullToZero 1)

theorem ι₀_before (s : T ⟶ Δ[1]) : ι₀ ≫ before s = ι₀ := by
  ext d t
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun k ↦ (asOrderHom_pullToZero 1 _ k).trans (ite_self _)

theorem before_zero (k : SimplexCategoryᵒᵖ) :
    before (SSet.yonedaEquiv.symm (endSimplex k 0)) = fst _ _ ≫ ι₀ := by
  ext d t
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun i ↦ (asOrderHom_pullToZero 1 _ i).trans (if_pos rfl)

theorem before_one (k : SimplexCategoryᵒᵖ) :
    before (SSet.yonedaEquiv.symm (endSimplex k 1)) = 𝟙 _ := by
  ext d t
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun i ↦ (asOrderHom_pullToZero 1 _ i).trans
      (if_neg (by change ¬((1 : Fin 2) = 0); decide))

/-- The initial part of an arrow. -/
def shorten (f : T ⟶ C) : arrowsFrom (fst T Δ[1] ≫ f) ⟶ arrowsFrom f where
  app k := ↾fun p ↦ ⟨(p.1.1.1, before (SSet.yonedaEquiv.symm p.1.1.2) ≫ p.1.2), by
    rw [← Category.assoc, ι₀_before]
    exact p.2⟩
  naturality k j b := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Subtype.ext (Prod.ext rfl ?_)
    have e := SSet.yonedaEquiv_symm_naturality_left b.unop p.1.1.2
    exact (congrArg (before · ≫ (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ p.1.2) e.symm).trans rfl

theorem shorten_target_const (f : T ⟶ C) (m : M _⦋0⦌) :
    shorten f ≫ arrowsFrom.target f ≫ SSet.const m = arrowsFrom.target _ ≫ SSet.const m := by
  rw [SSet.comp_const, SSet.comp_const, SSet.comp_const]

/-- A product with `H` is a base change of `H`. -/
theorem isPullback_fst (C H : SSet.{u}) : IsPullback (snd C H) (fst C H)
    (stdSimplex.isTerminalObj₀.from H) (stdSimplex.isTerminalObj₀.from C) :=
  (IsPullback.of_is_product (tensorProductIsBinaryProduct C H) stdSimplex.isTerminalObj₀).flip

/-- A product with a Kan complex is a left fibration. -/
theorem leftFibrations_fst (C H : SSet.{u}) [KanComplex H] : leftFibrations (fst C H) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_fst C H)
    (InfinityFoundations.leftFibrations_toPoint H)

section Constant

variable (C) (x y : M _⦋0⦌)

/-- The maps between constant functors. -/
abbrev constantMaps : SSet.{u} :=
  relativeMappingSpace (SSet.const x : C ⟶ M) (SSet.const y)

/-- The base of the maps between constant functors. -/
abbrev constantMaps.proj : constantMaps C x y ⟶ C :=
  relativeMappingSpace.proj _ _

/-- The maps between constant functors are contracted to their values at the identities. -/
theorem exists_contraction_constantMaps : ∃ (L : constantMaps C x y ⊗ Δ[1] ⟶ constantMaps C x y)
    (hL : L ≫ constantMaps.proj C x y = fst _ _ ≫ constantMaps.proj C x y), ι₁ ≫ L = 𝟙 _ ∧
      transformation hL = shorten (constantMaps.proj C x y) ▷ Δ[1] ≫
        transformation (Category.id_comp (constantMaps.proj C x y)) := by
  obtain ⟨L, hL, hθ⟩ := exists_transformation_eq (X := (SSet.const x : C ⟶ M)) (Y := SSet.const y)
    (shorten (constantMaps.proj C x y) ▷ Δ[1] ≫
      transformation (Category.id_comp (constantMaps.proj C x y)))
    (by rw [ι₀_comp_assoc, ι₀_transformation, shorten_target_const])
    (by rw [ι₁_comp_assoc, ι₁_transformation, shorten_target_const])
  refine ⟨L, hL, ?_, hθ⟩
  refine eq_of_transformation_eq (f := ι₁ ≫ fst _ _ ≫ constantMaps.proj C x y)
    (by rw [Category.assoc, hL]) (ι₁_fst_assoc _ _).symm ?_
  rw [transformation_comp hL, hθ]
  ext k ⟨p, s⟩
  refine congrArg (fun φ : SSet.stdSimplex.obj k.unop ⊗ Δ[1] ⟶ M ↦
    φ.app k (SSet.yonedaEquiv (𝟙 _), s)) (component_congr _ _ (Prod.ext rfl ?_))
  exact (congrArg (· ≫ p.1.2) (before_one k)).trans (Category.id_comp _)

variable {C x y}

/-- The value of a map between constant functors at the identity. -/
theorem exists_value : ∃ e : constantMaps C x y ⟶ homSpace M x y,
    homSpaceCylinder e = lift (snd _ _) (fst _ _) ≫ evaluation (SSet.const x) (SSet.const y) :=
  exists_homSpaceCylinder_eq _
    ((ι₀_evaluation (SSet.const x : C ⟶ M) (SSet.const y)).trans (SSet.comp_const _ _))
    ((ι₁_evaluation (SSet.const x : C ⟶ M) (SSet.const y)).trans (SSet.comp_const _ _))

/-- Constant transformations. -/
theorem exists_constant : ∃ (s : C ⊗ homSpace M x y ⟶ constantMaps C x y)
    (hs : s ≫ constantMaps.proj C x y = fst _ _), transformation hs =
      lift (snd _ _) (fst _ _) ≫ homSpaceCylinder (arrowsFrom.start _ ≫ snd _ _) :=
  exists_transformation_eq (X := (SSet.const x : C ⟶ M)) (Y := SSet.const y) _
    ((lift_const_zero_homSpaceCylinder _).trans (SSet.comp_const _ _).symm)
    ((lift_const_one_homSpaceCylinder _).trans (SSet.comp_const _ _).symm)

/-- **The maps between constant functors are constant families of maps.** -/
theorem exists_isEquivalenceOver [Quasicategory C] [Quasicategory M] :
    ∃ q, IsEquivalenceOver (constantMaps.proj C x y) (fst C (homSpace M x y)) q := by
  obtain ⟨L, hL, hL₁, hθL⟩ := exists_contraction_constantMaps C x y
  obtain ⟨e, he⟩ := exists_value (C := C) (x := x) (y := y)
  obtain ⟨s, hs, hθs⟩ := exists_constant (C := C) (x := x) (y := y)
  have h₁ : s ≫ lift (constantMaps.proj C x y) e = 𝟙 _ := by
    refine (comp_lift _ _ _).trans (CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (hs.trans (Category.id_comp _).symm))
      ((lift_snd _ _).trans (Eq.trans (homSpaceCylinder_injective ?_) (Category.id_comp _).symm)))
    rw [homSpaceCylinder_comp, he]
    refine (congrArg (lift (snd _ _) (fst _ _) ≫ ·) (whiskerRight_evaluation hs)).trans ?_
    rw [hθs]
    exact (homSpaceCylinder_comp (identityArrows (fst C (homSpace M x y))) _).symm
  have h₂ : ι₀ ≫ L = lift (constantMaps.proj C x y) e ≫ s := by
    refine eq_of_transformation_eq (f := ι₀ ≫ fst _ _ ≫ constantMaps.proj C x y)
      (by rw [Category.assoc, hL]) (by rw [Category.assoc, hs, lift_fst, ι₀_fst_assoc]) ?_
    rw [transformation_comp hL, hθL]
    ext k ⟨p, u⟩
    let v : (constantMaps C x y).obj k := p.1.1
    let p' : (arrowsFrom (fst C (homSpace M x y))).obj k :=
      ⟨((lift (constantMaps.proj C x y) e).app k v, p.1.2), p.2⟩
    have h₃ : (transformation hs).app k (p', u) =
        (evaluation (SSet.const x : C ⟶ M) (SSet.const y)).app k (v, u) := by
      have e₁ : homSpaceCylinder (arrowsFrom.start (fst C (homSpace M x y)) ≫ snd _ _) =
          Δ[1] ◁ (arrowsFrom.start _ ≫ snd _ _) ≫ homSpaceCylinder (𝟙 _) := by
        rw [← homSpaceCylinder_comp, Category.comp_id]
      have e₂ : lift (snd _ _) (fst _ _) ≫ evaluation (SSet.const x : C ⟶ M) (SSet.const y) =
          Δ[1] ◁ e ≫ homSpaceCylinder (𝟙 _) := by
        rw [← he, ← homSpaceCylinder_comp, Category.comp_id]
      rw [hθs]
      exact (congrArg (fun φ : Δ[1] ⊗ arrowsFrom (fst C (homSpace M x y)) ⟶ M ↦
        φ.app k (u, p')) e₁).trans
          (congrArg (fun φ : Δ[1] ⊗ constantMaps C x y ⟶ M ↦ φ.app k (u, v)) e₂).symm
    have h₄ (h : (lift (constantMaps.proj C x y) e ≫ s) ≫ constantMaps.proj C x y =
        ι₀ ≫ fst _ _ ≫ constantMaps.proj C x y) : component h p = component hs p' :=
      Option.some.inj ((component_eq_some h p).symm.trans (component_eq_some hs p'))
    have h₅ : component (Category.id_comp (constantMaps.proj C x y)) ((shorten _).app k
        ((arrowsFrom.map ι₀ (fst _ _ ≫ constantMaps.proj C x y)).app k p)) =
          component (Category.id_comp _) ((identityArrows (constantMaps.proj C x y)).app k v) :=
      component_congr _ _ (Prod.ext rfl ((congrArg (· ≫ p.1.2) (before_zero k)).trans
        ((Category.assoc _ _ _).trans (congrArg _ p.2))))
    let φ (ρ : SSet.stdSimplex.obj k.unop ⊗ Δ[1] ⟶ M) := ρ.app k (SSet.yonedaEquiv (𝟙 _), u)
    exact (congrArg φ h₅).trans (h₃.symm.trans (congrArg φ (h₄ _)).symm)
  have hp := leftFibrations_proj (SSet.const x : C ⟶ M) (SSet.const y)
  have := hp.innerFibration
  have hL₀ : L ≫ constantMaps.proj C x y = fst _ _ ≫
      (lift (constantMaps.proj C x y) e ≫ s) ≫ constantMaps.proj C x y := by
    rw [hL, Category.assoc, hs, lift_fst]
  refine ⟨lift (constantMaps.proj C x y) e, lift_fst _ _, s, hs,
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hp)
      (areNaturallyEquivalentOver_of_transformation L h₂ hL₁ hL₀ fun k ↦ ?_), ?_⟩
  · have hk := app_component_eq hL₀ k
    exact CoreKan.isInvertibleEdge_of_invStruct (hp.isInvertibleEdge_of_map
      (hk ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)).some
  · rw [h₁]
    have := kanComplex_homSpace_of_quasicategory x y
    have := (leftFibrations_fst C (homSpace M x y)).innerFibration
    exact .refl _ _

end Constant

/-- **The maps between constant functors are classified by a constant functor.** -/
theorem exists_isClassifiedBySpaces_constantMaps {C M : SSet.{w + 1}} [Quasicategory C]
    [Quasicategory M] (hM : HasSmallFillers.{w} M) (x y : M _⦋0⦌) :
    ∃ z, InfinityFoundations.IsClassifiedBySpaces (constantMaps.proj C x y)
      (SSet.const z : C ⟶ kanComplexNerve.{w}) := by
  have := kanComplex_homSpace_of_quasicategory x y
  have : Quasicategory (Δ[0] : SSet.{w + 1}) := HomInitial.quasicategory_point
  let H := homSpace M x y
  obtain ⟨W, hW, φ, hφ⟩ := hM.locallySmall x y
  obtain ⟨F, hF⟩ := LeftFibration.exists_isClassifiedBySpaces
    (InfinityFoundations.leftFibrations_toPoint H) fun t ↦
      LanglandsSpectral.hasSmallCells_of_iso (Z := H)
        { hom := (fibre _ t).ι
          inv := Subcomplex.lift (𝟙 H)
            (range_le_fibre _ t _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
          hom_inv_id := rfl
          inv_hom_id := rfl } (hasSmallCells_of_isWeakEquivalence hW φ hφ)
  let t : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hF' := FurtherNotions.MappingSpectrum.isClassifiedBySpaces_comp hF (isPullback_fst C H)
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from C) (SSet.const t),
    const_comp] at hF'
  obtain ⟨-, χ, hχ⟩ := hF'
  obtain ⟨q, hq⟩ := exists_isEquivalenceOver (C := C) (x := x) (y := y)
  have hp := leftFibrations_proj (SSet.const x : C ⟶ M) (SSet.const y)
  exact ⟨F.app _ t, hp, q ≫ χ, hq.comp hχ (leftFibrations.isCoCartesianFibration hp)⟩

end ComplementaryLemmas.RelativeMappingSpace

end
