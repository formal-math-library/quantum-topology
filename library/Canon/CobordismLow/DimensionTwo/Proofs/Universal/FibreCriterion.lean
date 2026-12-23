import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete

/-!
# Extension over components read on fibres

Let a diagram `B` contain `L`, which contains `O`.  Maps out of `B` and out of `L` restrict to maps
out of `O`, and restriction from the first to the second is a map of fibrations over these.  So
maps out of `L` extend over the components above a set of components of maps out of `O` as soon as
this map is a weak equivalence on the fibre over one vertex of each component of the set.

## Main results

* `CobordismLow.Local.rlp_fibre_of_component`: trivial fibres move within a component of the
  common base.
* `CobordismLow.Local.ExtendsOver.of_fibres`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.Local

/-- A fibration over a fibration has trivial fibre over a vertex as soon as it is a weak
equivalence on the fibres over one vertex in the component of its image. -/
theorem rlp_fibre_of_component {E M P : SSet.{0}} [SSet.KanComplex P] (q : E ⟶ M) (p : M ⟶ P)
    [Fibration q] [Fibration p] {o : P _⦋0⦌} {y : M _⦋0⦌}
    (h : Canon.IsWeakEquivalence (pullback.map (q ≫ p) (SSet.const (X := Δ[0]) o) p
      (SSet.const o) q (𝟙 _) (𝟙 _) (by simp) (by simp)))
    (e : SSet.π₀.mk (p.app _ y) = SSet.π₀.mk o) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.snd q (SSet.const (X := Δ[0]) y)) := by
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e.symm
  obtain ⟨z, hz, hz'⟩ := Canon.exists_lift_edge p y 0 γ.edge γ.tgt_eq
  let f := pullback.map (q ≫ p) (SSet.const (X := Δ[0]) o) p (SSet.const o) q (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  have sq : IsPullback (pullback.fst (q ≫ p) (SSet.const (X := Δ[0]) o)) f q
      (pullback.fst p (SSet.const (X := Δ[0]) o)) :=
    IsPullback.of_bot (by
      rw [pullback.lift_snd, Category.comp_id]
      exact IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p (SSet.const o))
  have : Fibration f := (SSet.modelCategoryQuillen.fibration_iff f).2
    (MorphismProperty.of_isPullback sq ((SSet.modelCategoryQuillen.fibration_iff q).1
        inferInstance))
  have := Canon.fibration_pullback_snd p (SSet.const (X := Δ[0]) o)
  have := Canon.kanComplex_point.{0}
  have : SSet.KanComplex (pullback p (SSet.const (X := Δ[0]) o)) :=
    isFibrant_of_fibration (pullback.snd p (SSet.const (X := Δ[0]) o))
  let e' : (Δ[1] : SSet.{0}) ⟶ M := SSet.yonedaEquiv.symm z
  let t : (Δ[0] : SSet.{0}) ⟶ pullback p (SSet.const (X := Δ[0]) o) :=
    pullback.lift (SSet.stdSimplex.δ (1 : Fin 2) ≫ e') (𝟙 _) (SSet.yonedaEquiv.injective (by
      rw [Category.id_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply p _ z).trans ((congrArg _ hz').trans γ.src_eq)))
  have ht : t ≫ pullback.fst _ _ = SSet.stdSimplex.δ (1 : Fin 2) ≫ e' := pullback.lift_fst _ _ _
  have sq' := (IsPullback.of_hasPullback f t).paste_horiz sq
  rw [ht] at sq'
  refine Canon.rlp_fibre_congr (SSet.yonedaEquiv.injective ?_) (Canon.rlp_fibre_of_edge e'
    (((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk sq'.isoPullback (Iso.refl _) (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact sq'.isoPullback_hom_snd))).1
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback f t) h.rlp_of_fibration)))
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hz, SSet.yonedaEquiv_const]

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {O L B : Diagram N}

/-- Restriction between the maps with given restriction to the common part. -/
noncomputable abbrev fibreRestriction (l : O ⟶ L) (b : L ⟶ B)
    (o : (mapSpace O (model C)) _⦋0⦌) :
    pullback (mapSpace.precomp b (model C) ≫ mapSpace.precomp l (model C))
        (SSet.const (X := Δ[0]) o) ⟶
      pullback (mapSpace.precomp l (model C)) (SSet.const (X := Δ[0]) o) :=
  pullback.map _ _ _ _ (mapSpace.precomp b (model C)) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- **Extension read on fibres.**  Maps out of `L` over `T₀` extend to `B` when, over one vertex of
each component in `T₀`, restriction is a weak equivalence between the fibres. -/
theorem ExtendsOver.of_fibres (hC : IsTarget C) {l : O ⟶ L} {b : L ⟶ B} [Mono l] [Mono b]
    {T₀ : Set (SSet.π₀ (mapSpace O (model C)))}
    (h : ∀ c ∈ T₀, ∃ o, SSet.π₀.mk o = c ∧ Canon.IsWeakEquivalence (fibreRestriction l b o)) :
    ExtendsOver C (classesOver l T₀) b := by
  intro A A' i _ u v e hv
  have := fibration_precomp_model (C := C) l hC
  have := fibration_precomp_model (C := C) b hC
  have := kanComplex_mapSpace_model hC O
  let q := mapSpace.precomp b (model C)
  have := Canon.fibration_pullback_snd q v
  have hq : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.snd q v) := by
    refine Canon.rlp_of_rlp_fibres fun t ↦ ?_
    obtain ⟨o, ho, hw⟩ := h _ (mk_mem_classesOver.1 (hv (SSet.yonedaEquiv t)))
    have sq := (IsPullback.of_hasPullback (pullback.snd q v) t).paste_horiz
      (IsPullback.of_hasPullback q v)
    refine ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk sq.isoPullback (Iso.refl _) (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact sq.isoPullback_hom_snd))).2 ?_
    refine Canon.rlp_fibre_congr ?_ (rlp_fibre_of_component q _ hw
      (y := v.app _ (SSet.yonedaEquiv t)) ho.symm)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have := hq i (inferInstanceAs (Mono i))
  have sq : CommSq (pullback.lift u i e) i (pullback.snd q v) (𝟙 A') :=
    ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
  refine ⟨sq.lift ≫ pullback.fst q v, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right, Category.id_comp]

end CobordismLow.Local
