import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Composites of families of arrows

In a quasicategory two composable families of arrows, indexed by a simplicial set, with constant
source and constant target, have a composite that is a family in the mapping space, together
with a family of 2-simplices exhibiting it.

## Main results

* `CobordismGeneral.Localisation.exists_family_composite`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace CobordismGeneral.Localisation

variable {X A : SSet.{u}}

/-- A map out of `Δ[m] ⊗ A` is a simplex of the complex of maps out of `A`, compatibly with the
faces. -/
theorem δ_yonedaEquiv_curry {m : ℕ} (i : Fin (m + 2)) (t : (Δ[m + 1] : SSet.{u}) ⊗ A ⟶ X) :
    ((ihom A).obj X).δ i (yonedaEquiv (curry ((β_ A _).hom ≫ t))) =
      yonedaEquiv (curry ((β_ A _).hom ≫ (stdSimplex.δ i ▷ A) ≫ t)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, ← Category.assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

/-- The simplices of the complex of maps out of `A` determine the maps out of `Δ[m] ⊗ A`. -/
theorem yonedaEquiv_curry_inj {m : ℕ} {t t' : (Δ[m] : SSet.{u}) ⊗ A ⟶ X} :
    yonedaEquiv (curry ((β_ A _).hom ≫ t)) = yonedaEquiv (curry ((β_ A _).hom ≫ t')) ↔ t = t' :=
  ⟨fun h => (cancel_epi _).1 (curry_injective (yonedaEquiv.injective h)), fun h => by rw [h]⟩

/-- A face of an interval times `A` precomposed with the only map to `Δ[0] ⊗ A` is the inclusion
of an end. -/
theorem lift_from_comp_δ_whiskerRight (j : Fin 2) :
    lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ (stdSimplex.δ j ▷ A) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (j.succAbove 0))) (𝟙 A) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
    fin_cases j
    · exact (congrArg _ stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
    · exact (congrArg _ stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
  · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

/-- A map out of `Δ[0] ⊗ A` is determined by its restriction to `A`. -/
theorem eq_snd_comp_lift_from_comp {t : (Δ[0] : SSet.{u}) ⊗ A ⟶ X} :
    t = snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ t := by
  rw [← Category.assoc]
  refine ((congrArg (· ≫ t) ?_).trans (Category.id_comp t)).symm
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]

/-- In a quasicategory, a family of arrows out of `x` and a family of arrows into `z` that can be
composed have a composite in the mapping space, exhibited by a family of 2-simplices. -/
theorem exists_family_composite [Quasicategory X] {x z : X _⦋0⦌} (f g : Δ[1] ⊗ A ⟶ X)
    (hf : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ f = SSet.const x)
    (hfg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ f =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ g)
    (hg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ g = SSet.const z) :
    ∃ (φ : A ⟶ X.mapSpace x z) (s : Δ[2] ⊗ A ⟶ X),
      (stdSimplex.δ 2 ▷ A) ≫ s = f ∧ (stdSimplex.δ 0 ▷ A) ≫ s = g ∧
        (stdSimplex.δ 1 ▷ A) ≫ s = mapSpace.arrows φ := by
  have end_of : ∀ (t : (Δ[1] : SSet.{u}) ⊗ A ⟶ X) (j : Fin 2),
      (stdSimplex.δ j ▷ A) ≫ t =
        snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (j.succAbove 0))) (𝟙 A) ≫ t :=
    fun t j => eq_snd_comp_lift_from_comp.trans (congrArg (snd _ _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (lift_from_comp_δ_whiskerRight j))))
  have mid : (stdSimplex.δ (1 : Fin 2) ▷ A) ≫ g = (stdSimplex.δ (0 : Fin 2) ▷ A) ≫ f := by
    rw [end_of, end_of]
    exact congrArg (snd _ _ ≫ ·) hfg.symm
  let e : Edge (X := (ihom A).obj X) _ _ :=
    Edge.mk (yonedaEquiv (curry ((β_ A Δ[1]).hom ≫ f))) (δ_yonedaEquiv_curry 1 f)
      (δ_yonedaEquiv_curry 0 f)
  let e' : Edge (X := (ihom A).obj X) _ _ :=
    Edge.mk (yonedaEquiv (curry ((β_ A Δ[1]).hom ≫ g)))
      ((δ_yonedaEquiv_curry 1 g).trans (congrArg (fun t => yonedaEquiv (curry ((β_ A _).hom ≫ t)))
        mid)) (δ_yonedaEquiv_curry 0 g)
  have := quasicategory₂_truncation (E := (ihom A).obj X)
  obtain ⟨e'', τ⟩ := (Truncated.Quasicategory₂.fill21 e.toTruncated e'.toTruncated).some
  let c := Edge.CompStruct.ofTruncated τ
  let s : (Δ[2] : SSet.{u}) ⊗ A ⟶ X := (β_ _ A).hom ≫ uncurry (yonedaEquiv.symm c.simplex)
  have hs : yonedaEquiv (curry ((β_ A Δ[2]).hom ≫ s)) = c.simplex := by
    simp [s]
  have face : ∀ (i : Fin 3) (t : (Δ[1] : SSet.{u}) ⊗ A ⟶ X),
      ((ihom A).obj X).δ i c.simplex = yonedaEquiv (curry ((β_ A Δ[1]).hom ≫ t)) →
      (stdSimplex.δ i ▷ A) ≫ s = t := fun i t h =>
    yonedaEquiv_curry_inj.1 ((δ_yonedaEquiv_curry i s).symm.trans
      ((congrArg _ hs).trans h))
  let d : (Δ[1] : SSet.{u}) ⊗ A ⟶ X := (stdSimplex.δ 1 ▷ A) ≫ s
  have hd : yonedaEquiv (curry ((β_ A Δ[1]).hom ≫ d)) = (Edge.ofTruncated e'').edge :=
    (δ_yonedaEquiv_curry 1 s).symm.trans ((congrArg _ hs).trans c.d₁)
  have hd₀ : (stdSimplex.δ (1 : Fin 2) ▷ A) ≫ d = (stdSimplex.δ (1 : Fin 2) ▷ A) ≫ f :=
    yonedaEquiv_curry_inj.1 ((δ_yonedaEquiv_curry 1 d).symm.trans
      ((congrArg _ hd).trans (Edge.ofTruncated e'').src_eq))
  have hd₁ : (stdSimplex.δ (0 : Fin 2) ▷ A) ≫ d = (stdSimplex.δ (0 : Fin 2) ▷ A) ≫ g :=
    yonedaEquiv_curry_inj.1 ((δ_yonedaEquiv_curry 0 d).symm.trans
      ((congrArg _ hd).trans (Edge.ofTruncated e'').tgt_eq))
  refine ⟨mapSpace.ofArrows d ?_ ?_, s, face 2 f c.d₂, face 0 g c.d₀,
    (mapSpace.arrows_ofArrows _ _ _).symm⟩
  · refine Eq.trans ?_ hf
    refine ((congrArg (· ≫ d) (lift_from_comp_δ_whiskerRight (1 : Fin 2)).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd₀).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_from_comp_δ_whiskerRight _))
  · refine Eq.trans ?_ hg
    refine ((congrArg (· ≫ d) (lift_from_comp_δ_whiskerRight (0 : Fin 2)).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd₁).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_from_comp_δ_whiskerRight _))

end CobordismGeneral.Localisation
