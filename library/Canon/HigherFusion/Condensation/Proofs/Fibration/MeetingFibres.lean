import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# Weak equivalences on fibres meeting every component

A map of Kan fibrations over a Kan complex is a weak equivalence when it is one on fibres over
points meeting every component of the base.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_of_fibres_meeting`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon

/-- A map of Kan fibrations over a Kan complex which is a weak equivalence on fibres over points
meeting every component of the base is a weak equivalence. -/
theorem isWeakEquivalence_of_fibres_meeting {B E E' : SSet.{u}} [SSet.KanComplex B] {p : E ⟶ B}
    {p' : E' ⟶ B} [Fibration p] [Fibration p'] {f : E ⟶ E'} (w : f ≫ p' = p)
    (h : ∀ b : B _⦋0⦌, ∃ b' : B _⦋0⦌, SSet.π₀.mk b' = SSet.π₀.mk b ∧
      IsWeakEquivalence (pullback.map p (SSet.const (X := Δ[0]) b') p' (SSet.const b') f (𝟙 _)
        (𝟙 _) (by simp [w]) (by simp))) :
    IsWeakEquivalence f := by
  have : SSet.KanComplex E := isFibrant_of_fibration p
  have : SSet.KanComplex E' := isFibrant_of_fibration p'
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  let r := d.p ≫ p'
  have hr : d.i ≫ r = p := by rw [← Category.assoc, d.fac, w]
  rw [← d.fac]
  refine (IsWeakEquivalence.of_anodyne d.hi).comp
    (IsWeakEquivalence.of_rlp (rlp_of_rlp_fibres fun t => ?_))
  obtain ⟨b', hb, hf⟩ := h (SSet.yonedaEquiv (t ≫ p'))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq hb
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom p' t 0 (SSet.yonedaEquiv.symm γ.edge) (by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg SSet.yonedaEquiv.symm γ.tgt_eq).trans (Equiv.symm_apply_apply _ _))
  refine rlp_fibre_congr hy (rlp_fibre_of_edge y ?_)
  let g : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b'
  have hg : (SSet.stdSimplex.δ (1 : Fin 2) ≫ y) ≫ p' = g := by
    rw [Category.assoc, hy', SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg SSet.yonedaEquiv.symm γ.src_eq).trans
      (SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (SSet.yonedaEquiv_const b').symm))
  have := kanComplex_point.{u}
  let φ := pullback.map p g r g d.i (𝟙 _) (𝟙 _) (by simp [hr]) (by simp)
  let ψ := pullback.map r g p' g d.p (𝟙 _) (𝟙 _) (by simp [r]) (by simp)
  have hψ : IsWeakEquivalence ψ := by
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.pullback_map_left (.of_anodyne d.hi) hr g : IsWeakEquivalence φ)).1 ?_
    have e : φ ≫ ψ = pullback.map p g p' g f (𝟙 _) (𝟙 _) (by simp [w]) (by simp) := by
      apply pullback.hom_ext <;>
        simp only [φ, ψ, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, Category.comp_id, d.fac]
    exact e ▸ hf
  have sq₁ : IsPullback (pullback.fst r g) ψ d.p (pullback.fst p' g) := by
    refine IsPullback.of_bot (h₃₁ := g) (v₂₂ := p') (v₂₁ := pullback.snd p' g) ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p' g)
    rw [pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback r g
  have : Fibration ψ := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.of_isPullback sq₁ d.hp)
  have := fibration_pullback_snd p' g
  have : SSet.KanComplex (pullback p' g) := isFibrant_of_fibration (pullback.snd p' g)
  let x : (Δ[0] : SSet.{u}) ⟶ pullback p' g :=
    pullback.lift (SSet.stdSimplex.δ (1 : Fin 2) ≫ y) (𝟙 _) (by rw [hg, Category.id_comp])
  have hx : x ≫ pullback.fst p' g = SSet.stdSimplex.δ (1 : Fin 2) ≫ y := pullback.lift_fst _ _ _
  have sq₂ := (IsPullback.of_hasPullback ψ x).paste_horiz sq₁
  rw [hx] at sq₂
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk sq₂.isoPullback (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.comp_id]
      exact sq₂.isoPullback_hom_snd))).1
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback ψ x) hψ.rlp_of_fibration)

end HigherFusion.Condensation
