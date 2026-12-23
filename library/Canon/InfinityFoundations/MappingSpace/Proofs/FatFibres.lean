import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The fibres of the fat slices are the mapping space

A map into a fat slice over or under a vertex is determined by its projection and the family of
arrows read off from it, so the fibres of the fat slices are the mapping space.

## Main results

* `InfinityFoundations.isIso_fatSliceOverFibreToMapSpace`
* `InfinityFoundations.isIso_fatSliceUnderFibreToMapSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

namespace InfinityFoundations

variable {C Z : SSet.{u}} {t : Δ[0] ⟶ C}

/-- The prism over `Z` as a prism of the fat slice over. -/
noncomputable def prismOverMap (Z : SSet.{u}) : Δ[1] ⊗ Z ⟶ (Z ⊗ Δ[0]) ⊗ Δ[1] :=
  lift (lift (snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _)

/-- The prism over `Z` as a prism of the fat slice under. -/
noncomputable def prismUnderMap (Z : SSet.{u}) : Δ[1] ⊗ Z ⟶ (Δ[0] ⊗ Z) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)

instance isIso_prismOverMap (Z : SSet.{u}) : IsIso (prismOverMap Z) :=
  ⟨lift (snd _ _) (fst _ _ ≫ fst _ _),
    by apply CartesianMonoidalCategory.hom_ext <;> simp [prismOverMap],
    by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [prismOverMap]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [prismOverMap]⟩

instance isIso_prismUnderMap (Z : SSet.{u}) : IsIso (prismUnderMap Z) :=
  ⟨lift (snd _ _) (fst _ _ ≫ snd _ _),
    by apply CartesianMonoidalCategory.hom_ext <;> simp [prismUnderMap],
    by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [prismUnderMap]
      · simp [prismUnderMap]⟩

/-- The arrows of the map to the fat slice over given by a cylinder are that cylinder. -/
theorem lift_fatSliceOverArrow (G : (Z ⊗ Δ[0]) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : SSet.ι₀ ≫ G = fst Z Δ[0] ≫ v) (h₁ : SSet.ι₁ ≫ G = snd Z Δ[0] ≫ t) :
    InfinityCat.altSliceOver.lift G v h₀ h₁ ≫ fatSliceOverArrow t =
      curry (prismOverMap Z ≫ G) := by
  ext n z
  refine Eq.trans ?_ (congrArg ((curry (prismOverMap Z ≫ G)).app n)
    ((SSet.yonedaEquiv (n := n.unop)).apply_symm_apply z))
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_left]
  refine congrArg (fun f ↦ SSet.yonedaEquiv (curry f)) ?_
  have e : prismOver n.unop ≫ (SSet.yonedaEquiv.symm z ▷ Δ[0]) ▷ Δ[1] =
      Δ[1] ◁ SSet.yonedaEquiv.symm z ≫ prismOverMap Z := rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) e).trans (Category.assoc _ _ _))

/-- A map into the fat slice over a vertex is determined by its projection and its arrows. -/
theorem altSliceOver_hom_ext {f g : Z ⟶ InfinityCat.altSliceOver t}
    (h : f ≫ fatSliceOverArrow t = g ≫ fatSliceOverArrow t)
    (h' : f ≫ InfinityCat.altSliceOver.forget t = g ≫ InfinityCat.altSliceOver.forget t) :
    f = g := by
  ext n z
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have e := curry_injective (SSet.yonedaEquiv.injective
      (congrArg (fun φ : Z ⟶ (ihom Δ[1]).obj C ↦ φ.app n z) h))
    exact (cancel_epi (prismOverMap (SSet.stdSimplex.obj n.unop))).1 e
  · exact SSet.yonedaEquiv.injective (congrArg (fun φ : Z ⟶ C ↦ φ.app n z) h')

/-- The arrows of the map to the fat slice under given by a cylinder are that cylinder. -/
theorem lift_fatSliceUnderArrow (G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : SSet.ι₀ ≫ G = fst Δ[0] Z ≫ t) (h₁ : SSet.ι₁ ≫ G = snd Δ[0] Z ≫ v) :
    InfinityCat.altSlice.lift G v h₀ h₁ ≫ fatSliceUnderArrow t =
      curry (prismUnderMap Z ≫ G) := by
  ext n z
  refine Eq.trans ?_ (congrArg ((curry (prismUnderMap Z ≫ G)).app n)
    ((SSet.yonedaEquiv (n := n.unop)).apply_symm_apply z))
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_left]
  refine congrArg (fun f ↦ SSet.yonedaEquiv (curry f)) ?_
  have e : prismUnder n.unop ≫ (Δ[0] ◁ SSet.yonedaEquiv.symm z) ▷ Δ[1] =
      Δ[1] ◁ SSet.yonedaEquiv.symm z ≫ prismUnderMap Z := rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) e).trans (Category.assoc _ _ _))

/-- A map into the fat slice under a vertex is determined by its projection and its arrows. -/
theorem altSlice_hom_ext {f g : Z ⟶ InfinityCat.altSlice t}
    (h : f ≫ fatSliceUnderArrow t = g ≫ fatSliceUnderArrow t)
    (h' : f ≫ InfinityCat.altSlice.forget t = g ≫ InfinityCat.altSlice.forget t) :
    f = g := by
  ext n z
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have e := curry_injective (SSet.yonedaEquiv.injective
      (congrArg (fun φ : Z ⟶ (ihom Δ[1]).obj C ↦ φ.app n z) h))
    exact (cancel_epi (prismUnderMap (SSet.stdSimplex.obj n.unop))).1 e
  · exact SSet.yonedaEquiv.injective (congrArg (fun φ : Z ⟶ C ↦ φ.app n z) h')

variable (x y : C _⦋0⦌)

/-- The fibre over `x` of the fat slice over `y` is `Map(x, y)`. -/
theorem isIso_fatSliceOverFibreToMapSpace : IsIso (fatSliceOverFibreToMapSpace x y) := by
  let G : (SSet.homSpace C x y ⊗ Δ[0]) ⊗ Δ[1] ⟶ C :=
    inv (prismOverMap _) ≫ SSet.homSpaceCylinder (𝟙 _)
  have h₀ : SSet.ι₀ ≫ G = fst _ _ ≫ SSet.const x := by
    have e : SSet.ι₀ ≫ inv (prismOverMap (SSet.homSpace C x y)) =
        fst _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      rw [IsIso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [prismOverMap]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [prismOverMap, SSet.comp_const]
    simp only [G]
    rw [reassoc_of% e, SSet.lift_const_zero_homSpaceCylinder]
  have h₁ : SSet.ι₁ ≫ G = snd _ _ ≫ SSet.const y := by
    have e : SSet.ι₁ ≫ inv (prismOverMap (SSet.homSpace C x y)) =
        fst _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      rw [IsIso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [prismOverMap]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [prismOverMap, SSet.comp_const]
    simp only [G]
    rw [reassoc_of% e, SSet.lift_const_one_homSpaceCylinder, SSet.comp_const, SSet.comp_const]
  let g : SSet.mapSpace C x y ⟶ InfinityCat.altSliceOver (SSet.const y) :=
    InfinityCat.altSliceOver.lift G (SSet.const x) h₀ h₁
  have hg : g ≫ fatSliceOverArrow (SSet.const y) = pullback.fst _ _ := by
    refine (lift_fatSliceOverArrow G _ h₀ h₁).trans ?_
    rw [IsIso.hom_inv_id_assoc]
    exact (congrArg curry (congrArg uncurry (Category.id_comp _))).trans (curry_uncurry _)
  refine ⟨pullback.lift g (SSet.stdSimplex.isTerminalObj₀.from _)
    ((InfinityCat.altSliceOver.lift_forget _ _ _ _).trans (SSet.comp_const _ _).symm), ?_, ?_⟩
  · apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ (Category.id_comp _).symm))
      apply altSliceOver_hom_ext
      · rw [Category.assoc, hg]
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (InfinityCat.altSliceOver.lift_forget _ _ _ _)).trans ?_)
        exact (SSet.comp_const _ _).trans (pullback.condition.trans (SSet.comp_const _ _)).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (hg.trans (Category.id_comp _).symm))

/-- The fibre over `y` of the fat slice under `x` is `Map(x, y)`. -/
theorem isIso_fatSliceUnderFibreToMapSpace : IsIso (fatSliceUnderFibreToMapSpace x y) := by
  let G : (Δ[0] ⊗ SSet.homSpace C x y) ⊗ Δ[1] ⟶ C :=
    inv (prismUnderMap _) ≫ SSet.homSpaceCylinder (𝟙 _)
  have h₀ : SSet.ι₀ ≫ G = fst _ _ ≫ SSet.const x := by
    have e : SSet.ι₀ ≫ inv (prismUnderMap (SSet.homSpace C x y)) =
        snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      rw [IsIso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [prismUnderMap]
      · simp [prismUnderMap, SSet.comp_const]
    simp only [G]
    rw [reassoc_of% e, SSet.lift_const_zero_homSpaceCylinder, SSet.comp_const, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ G = snd _ _ ≫ SSet.const y := by
    have e : SSet.ι₁ ≫ inv (prismUnderMap (SSet.homSpace C x y)) =
        snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      rw [IsIso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [prismUnderMap]
      · simp [prismUnderMap, SSet.comp_const]
    simp only [G]
    rw [reassoc_of% e, SSet.lift_const_one_homSpaceCylinder]
  let g : SSet.mapSpace C x y ⟶ InfinityCat.altSlice (SSet.const x) :=
    InfinityCat.altSlice.lift G (SSet.const y) h₀ h₁
  have hg : g ≫ fatSliceUnderArrow (SSet.const x) = pullback.fst _ _ := by
    refine (lift_fatSliceUnderArrow G _ h₀ h₁).trans ?_
    rw [IsIso.hom_inv_id_assoc]
    exact (congrArg curry (congrArg uncurry (Category.id_comp _))).trans (curry_uncurry _)
  have hg' : g ≫ InfinityCat.altSlice.forget _ = SSet.const y := by
    ext n z
    change SSet.yonedaEquiv ((SSet.yonedaEquiv (n := n.unop)).symm z ≫ SSet.const y) = _
    exact congrArg ((SSet.const y : SSet.homSpace C x y ⟶ C).app n)
      ((SSet.yonedaEquiv (n := n.unop)).apply_symm_apply z)
  refine ⟨pullback.lift g (SSet.stdSimplex.isTerminalObj₀.from _)
    (hg'.trans (SSet.comp_const _ _).symm), ?_, ?_⟩
  · apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ (Category.id_comp _).symm))
      apply altSlice_hom_ext
      · rw [Category.assoc, hg]
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg').trans ?_)
        exact (SSet.comp_const _ _).trans (pullback.condition.trans (SSet.comp_const _ _)).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (hg.trans (Category.id_comp _).symm))

end InfinityFoundations
