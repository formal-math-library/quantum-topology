import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.UniversalPairs

/-!
# Universal maps to augmentations of split square-zero extensions

Every map `A ⟶ B` of animated algebras has a universal map to the augmentation `B' ⊕ M' ⟶ B'` of a
split square-zero extension.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_underObjects_of_comp`: universal maps in
  a full subcategory.
* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_underObjects_augmentation`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {X Z T : SSet.{u}} {j : Z ⟶ T} [Mono j]

/-- A universal map in a category gives one in a full subcategory that contains both of its ends. -/
theorem exists_isStronglyInitial_underObjects_of_comp
    (hj : ∀ {K : SSet.{u}} (f : K ⟶ T), (∀ v : K _⦋0⦌, ∃ z, j.app _ z = f.app _ v) →
      ∃ g, g ≫ j = f) (G : X ⟶ Z) (c : Z _⦋0⦌)
    (h : ∃ v : (underObjects (G ≫ j) (j.app _ c)) _⦋0⦌, IsStronglyInitial v) :
    ∃ v : (underObjects G c) _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨h₀, h₁⟩ := underObjects.homotopy_ends (𝟙 (underObjects (G ≫ j) (j.app _ c)))
  obtain ⟨H, hH⟩ := hj (underObjects.homotopy (𝟙 (underObjects (G ≫ j) (j.app _ c)))) fun v => by
    obtain ⟨x, i⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact ⟨c, (SSet.const_app_vertex _ x).symm.trans (congrArg (fun f => f.app _ x) h₀).symm⟩
    · exact ⟨_, (congrArg (fun f => f.app _ x) h₁).symm⟩
  let φ : underObjects (G ≫ j) (j.app _ c) ⟶ underObjects G c :=
    underObjects.mk (underObjects.base _ _) H
      ((cancel_mono j).1 (by rw [Category.assoc, hH, h₀, const_comp]))
      ((cancel_mono j).1 (by rw [Category.assoc, hH, h₁, Category.id_comp, Category.assoc]))
  obtain ⟨e₀, e₁⟩ := underObjects.homotopy_ends (𝟙 (underObjects G c))
  let ψ : underObjects G c ⟶ underObjects (G ≫ j) (j.app _ c) :=
    underObjects.mk (underObjects.base _ _) (underObjects.homotopy (𝟙 _) ≫ j)
      (by rw [← Category.assoc, e₀, const_comp])
      (by rw [← Category.assoc, e₁, Category.id_comp, Category.assoc])
  have : IsIso φ := ⟨ψ, by
      refine underObjects.hom_ext ?_ ?_
      · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, Category.id_comp]
      · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← Category.assoc,
          ← underObjects.homotopy_comp, Category.comp_id, underObjects.homotopy_mk, hH], by
      refine underObjects.hom_ext ?_ ((cancel_mono j).1 ?_)
      · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, Category.id_comp]
      · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, Category.assoc, hH,
          ← underObjects.homotopy_comp, Category.comp_id, underObjects.homotopy_mk]⟩
  obtain ⟨v, hv⟩ := h
  exact ⟨φ.app _ v, (isStronglyInitial_app_iff_of_isIso _ _).2 hv⟩

end

variable (k : Type u) [CommRing k]

/-- The pairs of a polynomial algebra and a free module at which an animated module has the values
of the augmentation of its split square-zero extension. -/
def augmentationPairs : (Δ[1] : SSet.{u + 1}) ⊗ opIndex (PolynomialAlgebraCat k) ⟶
    opIndex (PolynomialModuleCat k) :=
  lift (snd _ _) (fst _ _) ≫ (opIndex (PolynomialAlgebraCat k) ◁ stdSimplex.δ (0 : Fin 3)) ≫
    squareZeroHomotopy k

/-- The augmentation of a split square-zero extension is a restriction. -/
theorem restriction_augmentationPairs :
    restriction (augmentationPairs k) ≫ curryFunctors _ _ _ =
      augmentation k ≫ (ihom _).map (animatedAlgebras.ι k) := by
  have h : augmentation k ≫ (ihom _).map (animatedAlgebras.ι k) =
      squareZeroTriangle k ≫ (pre (stdSimplex.δ (0 : Fin 3))).app _ := by
    rw [augmentation, Category.assoc, ← NatTrans.naturality, ← Category.assoc,
      splitExtension_comp]
  refine uncurry_injective (uncurry_injective ?_)
  rw [uncurry_uncurry_comp_curryFunctors, h, uncurry_pre_app, uncurry_pre_app,
    uncurry_natural_left, squareZeroTriangle, uncurry_curry, uncurry_curry, ← uncurry_eq]
  simp only [← Category.assoc]
  congr 1

/-- **Every map of animated algebras has a universal map to the augmentation of a split square-zero
extension.** -/
theorem exists_isStronglyInitial_underObjects_augmentation (U : (animatedAlgebraMaps k) _⦋0⦌) :
    ∃ v : (underObjects (augmentation k) U) _⦋0⦌, IsStronglyInitial v := by
  let κ := curryFunctorsIso (Δ[1] : SSet.{u + 1}) (opIndex (PolynomialAlgebraCat k))
    SSet.infinityCategoryOfSpaces.{u}
  let i := (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  have : Mono i := inferInstance
  have hG : augmentation k ≫ i ≫ κ.inv = restriction (augmentationPairs k) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact (restriction_augmentationPairs k).symm
  refine exists_isStronglyInitial_underObjects_of_comp (j := i ≫ κ.inv) (fun {K} f hf => ?_)
    (augmentation k) U ?_
  · have hr : Subcomplex.range (uncurry (f ≫ κ.hom)) ≤
        InfinityCat.fullSubcomplex (algebraPresheaves k)
          {F | IsProductPreservingAlgebra k (homOfVertex F)} :=
      InfinityCat.range_le_fullSubcomplex _ fun v => by
        obtain ⟨a, x⟩ := v
        obtain ⟨z, hz⟩ := hf x
        have hx : (f ≫ κ.hom).app _ x = i.app _ z := by
          rw [NatTrans.comp_app_apply, ← hz, ← NatTrans.comp_app_apply, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
        rw [InfinityCat.uncurry_app_vertex, hx, ← evalAt_app_eq_homOfVertex_app,
          ← NatTrans.comp_app_apply, SSet.evalAt, ihom_map_comp_lift_const_ev, ← Category.assoc]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((SSet.evalAt _ a).app _ z).2
    refine ⟨curry (Subcomplex.lift _ hr), ?_⟩
    rw [← Category.assoc, Iso.comp_inv_eq, ← curry_natural_right]
    exact (congrArg curry (Subcomplex.lift_ι _ _)).trans (curry_uncurry _)
  · rw [hG]
    refine exists_isStronglyInitial_underObjects_restriction (fun n => ?_) _ _
    have := CoherentNerve.Subdiagram.small_opIndex (PolynomialAlgebraCat k) n
    have : Small.{u} ((Δ[1] : SSet.{u + 1}).obj n) := Countable.toSmall _
    exact small_prod (α := (Δ[1] : SSet.{u + 1}).obj n)
      (β := (opIndex (PolynomialAlgebraCat k)).obj n)

end ComplementaryLemmas.DeformationTheory

end
