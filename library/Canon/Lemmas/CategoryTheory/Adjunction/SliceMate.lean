import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates inverted by slices

Let `L ⊣ R` and `L' ⊣ R'` with a natural isomorphism `e : U ⋙ L' ≅ L ⋙ U'`. A slice consists of
functors `I` and `I'` with `U ⋙ I ≅ 𝟭` and `U' ⋙ I' ≅ 𝟭`, right adjoint to fully faithful `J` and
`J'`, with `I ⋙ L ≅ L' ⋙ I'`. If `L'` carries the values of `J` to those of `J'`, then `I` inverts
the mate `R ⋙ U ⟶ U' ⋙ R'` of `e`. No compatibility between the isomorphisms is needed: pasted
they give an automorphism of `L`, whose conjugate is invertible. This is how base change along a
projection is reduced to its sections.

## Main results

* `CategoryTheory.Adjunction.isIso_map_mate_app`
* `CategoryTheory.Adjunction.isIso_map_mate_app_of_isIso`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {A' : Type u₃}
  [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R')
  {U : A ⥤ A'} {U' : B ⥤ B'} (e : U ⋙ L' ≅ L ⋙ U')
  {I : A' ⥤ A} {I' : B' ⥤ B} (a : U ⋙ I ≅ 𝟭 A) (b : U' ⋙ I' ≅ 𝟭 B) (c : I ⋙ L ⟶ L' ⋙ I')
  {J : A ⥤ A'} (adjJ : J ⊣ I) {J' : B ⥤ B'} (adjJ' : J' ⊣ I')

/-- The mate of `c` with respect to the slices. -/
def sliceMate : L ⋙ J' ⟶ J ⋙ L' where
  app X := (adjJ'.homEquiv _ _).symm (L.map (adjJ.unit.app X) ≫ c.app (J.obj X))
  naturality X Y f := by
    dsimp
    rw [← adjJ'.homEquiv_naturality_left_symm, ← adjJ'.homEquiv_naturality_right_symm,
      ← L.map_comp_assoc, ← adjJ.unit_naturality, L.map_comp_assoc, Category.assoc]
    exact congrArg _ (congrArg (L.map (adjJ.unit.app X) ≫ ·) (c.naturality (J.map f)))

/-- The endomorphism of `L` pasted from `e` and a slice. -/
def sliceEndo : L ⟶ L :=
  L.leftUnitor.inv ≫ Functor.whiskerRight a.inv L ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft U c ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight e.hom I' ≫ (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft L b.hom ≫
    L.rightUnitor.hom

lemma sliceEndo_app (X : A) : (sliceEndo e a b c).app X =
    L.map (a.inv.app X) ≫ c.app (U.obj X) ≫ I'.map (e.hom.app X) ≫ b.hom.app (L.obj X) := by
  simp [sliceEndo]

include a b c adjJ adjJ' in
/-- On a slice the mate is the conjugate of `sliceEndo`, up to the conjugate of `sliceMate`. -/
theorem map_mate_app_comp (M : B) :
    I.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M) ≫
        (conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') (sliceMate c adjJ adjJ')).app
          (U'.obj M) =
      a.hom.app (R.obj M) ≫ (conjugateEquiv adj adj (sliceEndo e a b c)).app M ≫
        R.map (b.inv.app M) := by
  let φ := (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have hφ : L'.map (φ.app M) ≫ adj'.counit.app (U'.obj M) =
      e.hom.app (R.obj M) ≫ U'.map (adj.counit.app M) :=
    mateEquiv_counit adj adj' _ M
  let m := sliceMate c adjJ adjJ'
  let ψ := conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') m
  have hψ : ∀ N, L.map (ψ.app N) ≫ adj.counit.app (I'.obj N) =
      c.app (R'.obj N) ≫ I'.map (adj'.counit.app N) := fun N => by
    refine (adjJ'.homEquiv _ _).symm.injective ?_
    have h := conjugateEquiv_counit (adjJ.comp adj') (adj.comp adjJ') m N
    simp only [Adjunction.comp_counit_app, Functor.comp_map] at h
    rw [adjJ'.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit,
      Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    refine h.trans ?_
    have h₁ : L.map (adjJ.unit.app (I.obj (R'.obj N))) ≫ c.app (J.obj (I.obj (R'.obj N))) ≫
        I'.map (L'.map (adjJ.counit.app (R'.obj N))) = c.app (R'.obj N) := by
      erw [← c.naturality (adjJ.counit.app (R'.obj N))]
      rw [Functor.comp_map, ← L.map_comp_assoc, adjJ.right_triangle_components]
      simp
    have h₂ := congrArg (fun q => (adjJ'.homEquiv _ _).symm q) h₁
    simp only [← Category.assoc, adjJ'.homEquiv_naturality_right_symm] at h₂
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact h₂.trans (adjJ'.homEquiv_counit _ _ _)
  have hE := sliceEndo_app e a b c
  change I.map (φ.app M) ≫ ψ.app (U'.obj M) = _
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  refine Eq.trans (b := c.app (U.obj (R.obj M)) ≫
      I'.map (e.hom.app (R.obj M) ≫ U'.map (adj.counit.app M))) ?_ ?_
  · rw [← hφ, I'.map_comp, hψ]
    erw [← Category.assoc, c.naturality (φ.app M), Category.assoc]
    rfl
  · erw [adj.counit_naturality (b.inv.app M), reassoc_of% (conjugateEquiv_counit adj adj (sliceEndo e a b c) M)]
    rw [hE]
    simp only [Category.assoc]
    erw [← L.map_comp_assoc, a.hom_inv_id_app]
    erw [L.map_id, Category.id_comp]
    rw [I'.map_comp]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    erw [← reassoc_of% (b.hom.naturality (adj.counit.app M))]
    simp

include a b adjJ adjJ' in
/-- **A slice inverts the mate.** -/
theorem isIso_map_mate_app [IsIso adjJ.unit] [IsIso adjJ'.unit] (c : I ⋙ L ≅ L' ⋙ I')
    (hJ : ∀ X, J'.essImage (L'.obj (J.obj X))) (M : B) :
    IsIso (I.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M)) := by
  have : IsIso (sliceMate c.hom adjJ adjJ') := by
    have := adjJ'.fullyFaithfulLOfIsIsoUnit.full
    have := adjJ'.fullyFaithfulLOfIsIsoUnit.faithful
    have : ∀ X, IsIso ((sliceMate c.hom adjJ adjJ').app X) := fun X => by
      have : IsIso (adjJ'.counit.app ((J ⋙ L').obj X)) :=
        adjJ'.isIso_counit_app_iff_mem_essImage.2 (hJ X)
      change IsIso (J'.map (L.map (adjJ.unit.app X) ≫ c.hom.app (J.obj X)) ≫ _)
      exact IsIso.comp_isIso' inferInstance this
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (sliceEndo e a b c.hom) := by
    unfold sliceEndo
    infer_instance
  have h := map_mate_app_comp adj adj' e a b c.hom adjJ adjJ' M
  have : IsIso (I.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M) ≫
      (conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') (sliceMate c.hom adjJ adjJ')).app
        (U'.obj M)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _
    ((conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') (sliceMate c.hom adjJ adjJ')).app (U'.obj M))

include a b adjJ adjJ' in
/-- **A slice inverts every mate as soon as it inverts one.** Only an isomorphism
`L ⋙ J' ≅ J ⋙ L'` is needed, and no compatibility. -/
theorem isIso_map_mate_app_of_isIso (m : L ⋙ J' ≅ J ⋙ L') (adj₀ : L ⊣ R) (adj₀' : L' ⊣ R')
    (e₀ : U ⋙ L' ≅ L ⋙ U')
    (h₀ : IsIso (mateEquiv adj₀ adj₀' (TwoSquare.mk _ _ _ _ e₀.hom)).natTrans) (M : B) :
    IsIso (I.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M)) := by
  let c : I ⋙ L ⟶ L' ⋙ I' := (mateEquiv adjJ adjJ' (TwoSquare.mk _ _ _ _ m.hom)).natTrans
  have hm : sliceMate c adjJ adjJ' = m.hom := by
    ext X
    apply (adjJ'.homEquiv _ _).injective
    simp only [sliceMate, Equiv.apply_symm_apply]
    exact (unit_mateEquiv adjJ adjJ' (TwoSquare.mk _ _ _ _ m.hom) X).trans
      (adjJ'.homEquiv_unit _ _ _).symm
  have : IsIso (sliceMate c adjJ adjJ') := by rw [hm]; infer_instance
  have hc : IsIso (conjugateEquiv adj₀ adj₀ (sliceEndo e₀ a b c)) := by
    suffices ∀ N, IsIso ((conjugateEquiv adj₀ adj₀ (sliceEndo e₀ a b c)).app N) from
      NatIso.isIso_of_isIso_app _
    intro N
    have h := map_mate_app_comp adj₀ adj₀' e₀ a b c adjJ adjJ' N
    have : IsIso (a.hom.app (R.obj N) ≫ (conjugateEquiv adj₀ adj₀ (sliceEndo e₀ a b c)).app N ≫
        R.map (b.inv.app N)) := by
      rw [← h]; infer_instance
    have := IsIso.of_isIso_comp_left (a.hom.app (R.obj N))
      ((conjugateEquiv adj₀ adj₀ (sliceEndo e₀ a b c)).app N ≫ R.map (b.inv.app N))
    exact IsIso.of_isIso_comp_right _ (R.map (b.inv.app N))
  have : IsIso (sliceEndo e₀ a b c) := conjugateEquiv_of_iso adj₀ adj₀ _
  have : IsIso (sliceEndo e a b c) := by
    suffices ∀ X, IsIso ((sliceEndo e a b c).app X) from NatIso.isIso_of_isIso_app _
    intro X
    have h₀ : IsIso ((sliceEndo e₀ a b c).app X) := inferInstance
    rw [sliceEndo_app] at h₀
    have := IsIso.of_isIso_comp_left (L.map (a.inv.app X)) (c.app (U.obj X) ≫
      I'.map (e₀.hom.app X) ≫ b.hom.app (L.obj X))
    have := IsIso.of_isIso_comp_right (c.app (U.obj X))
      (I'.map (e₀.hom.app X) ≫ b.hom.app (L.obj X))
    rw [sliceEndo_app]
    infer_instance
  have h := map_mate_app_comp adj adj' e a b c adjJ adjJ' M
  have : IsIso (I.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M) ≫
      (conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') (sliceMate c adjJ adjJ')).app
        (U'.obj M)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _
    ((conjugateEquiv (adjJ.comp adj') (adj.comp adjJ') (sliceMate c adjJ adjJ')).app (U'.obj M))

end CategoryTheory.Adjunction
