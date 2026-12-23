/-
Fibres of restriction for theories that are pairs.
-/
import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Caps in the fibres of restriction

Let the maps out of `T` be the pairs of a map out of `N` and a cap in chosen components. Then
over a map out of `N` every cap in these components, with a path from its boundary to the one
prescribed by the map, comes up to a path from a point of the homotopy fibre of restriction
to `N`.

* `CobordismGeneral.Values.IsPairsForm.exists_fibre_vertex`: the lift of a cap with its path.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {Z : Local.Diagram n} {O B N T : Local.Diagram n} {v : O ⟶ N} {i : O ⟶ B}
  {a : N ⟶ T} {c : B ⟶ T}

/-- Restriction to the boundary of the pair of a map and of the map out of `N` agree. -/
theorem precomp_comp_precomp (w : v ≫ a = i ≫ c) :
    mapSpace.precomp a Z ≫ mapSpace.precomp v Z =
      mapSpace.precomp c Z ≫ mapSpace.precomp i Z := by
  rw [← Canon.mapSpace.precomp_comp, w, Canon.mapSpace.precomp_comp]

/-- **Caps lift to the fibres of restriction.** For a pairs form, a cap in the chosen components
with a path from its boundary to that of a map `b` out of `N` shares a component, in the homotopy
fibre of restriction of caps, with the cap of a point of the homotopy fibre over `b` of restriction
to `N`. -/
theorem IsPairsForm.exists_fibre_vertex (hZ : Canon.IsInjectivelyFibrant Z) [Mono i]
    {w : v ≫ a = i ≫ c} {U : Set (SSet.π₀ (mapSpace B Z))} (hP : IsPairsForm w U)
    (b : (mapSpace N Z) _⦋0⦌)
    (κ : (hoPullback (mapSpace.precomp i Z) (SSet.const ((mapSpace.precomp v Z).app (op ⦋0⦌) b) :
      Δ[0] ⟶ mapSpace O Z)) _⦋0⦌)
    (hκ : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) κ) ∈ U) :
    ∃ η : (hoPullback (mapSpace.precomp a Z) (SSet.const b : Δ[0] ⟶ mapSpace N Z)) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.map (g' := (SSet.const ((mapSpace.precomp v Z).app (op ⦋0⦌) b) :
          Δ[0] ⟶ mapSpace O Z)) (mapSpace.precomp c Z) (𝟙 _) (mapSpace.precomp v Z)
          (precomp_comp_precomp w) (by simp [SSet.const_comp])).app (op ⦋0⦌) η) =
        SSet.π₀.mk κ := by
  have hK (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z))
  let S : Set (SSet.π₀ (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) : SSet.{0})) :=
    SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U
  let P := Canon.componentsSubcomplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) S
  have : SSet.KanComplex (P : SSet.{0}) :=
    have := Canon.fibration_componentsSubcomplex_ι _ S
    isFibrant_of_fibration P.ι
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  -- the cap is one whose boundary is the prescribed one
  let r₀ : Δ[0] ⟶ mapSpace O Z := SSet.const ((mapSpace.precomp v Z).app (op ⦋0⦌) b)
  obtain ⟨q₀, hq₀⟩ := ((isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback (mapSpace.precomp i Z) r₀)).bijective_mapπ₀).2 (SSet.π₀.mk κ)
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q₀
  rw [SSet.mapπ₀_mk] at hq₀
  let y : (mapSpace B Z) _⦋0⦌ := (pullback.fst (mapSpace.precomp i Z) r₀).app (op ⦋0⦌) q
  have hy : SSet.π₀.mk y ∈ U := by
    have h := congrArg (SSet.mapπ₀ (hoPullback.fst (mapSpace.precomp i Z) r₀)) hq₀
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_fst] at h
    rw [h]
    exact hκ
  -- the point of the pairs over `b`
  let sq : Δ[0] ⟶ pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) :=
    pullback.lift (SSet.const b) (SSet.yonedaEquiv.symm q ≫ pullback.fst (mapSpace.precomp i Z) r₀)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          SSet.stdSimplex.isTerminalObj₀.hom_ext
            (SSet.yonedaEquiv.symm q ≫ pullback.snd (mapSpace.precomp i Z) r₀) (𝟙 _),
          Category.id_comp, SSet.const_comp])
  have hsnd : sq ≫ pullback.snd _ _ = SSet.const y := by
    rw [pullback.lift_snd]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_const])
  have hp : SSet.π₀.mk (SSet.yonedaEquiv sq) ∈ S := by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hsnd, SSet.yonedaEquiv_const]
    exact hy
  let p : (P : SSet.{0}) _⦋0⦌ :=
    ⟨SSet.yonedaEquiv sq, fun i ↦ by
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
      simpa [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)] using hp⟩
  have wp : (SSet.const p : Δ[0] ⟶ (P : SSet.{0})) ≫ P.ι ≫ pullback.fst _ _ =
      𝟙 Δ[0] ≫ SSet.const b := by
    rw [Category.id_comp, SSet.const_comp, ← SSet.yonedaEquiv_const b]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, NatTrans.comp_app_apply]
    show (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)).app (op ⦋0⦌)
      (SSet.yonedaEquiv sq) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  -- it lifts to the fibre of restriction
  obtain ⟨hU, hwe⟩ := hP
  let R := componentsLift S (pairsMap w Z) hU
  have e₁ : mapSpace.precomp a Z ≫ 𝟙 _ = R ≫ P.ι ≫ pullback.fst _ _ := by
    rw [Category.comp_id, ← Category.assoc, Canon.componentsLift_ι, pullback.lift_fst]
  have hR := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (g := (SSet.const b : Δ[0] ⟶ mapSpace N Z)) (g' := (SSet.const b : Δ[0] ⟶ mapSpace N Z))
    ((Bridge.isWeakEquivalence_iff _).1 hwe) (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    e₁ (by simp)
  obtain ⟨η₀, hη⟩ := hR.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift wp)))
  obtain ⟨η, rfl⟩ := SSet.π₀.mk_surjective η₀
  refine ⟨η, ?_⟩
  -- and the cap of the lift is the given one
  have e₂ : (P.ι ≫ pullback.fst _ _) ≫ mapSpace.precomp v Z =
      (P.ι ≫ pullback.snd _ _) ≫ mapSpace.precomp i Z := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  let M := hoPullback.map (g := (SSet.const b : Δ[0] ⟶ mapSpace N Z)) (g' := r₀)
    (P.ι ≫ pullback.snd _ _) (𝟙 _) (mapSpace.precomp v Z) e₂ (by simp [r₀, SSet.const_comp])
  have h := congrArg (SSet.mapπ₀ M) hη
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    hoPullback.map_comp, ← SSet.yonedaEquiv_comp, hoPullback.lift_map] at h
  refine (Eq.trans ?_ h).trans (Eq.trans ?_ hq₀)
  · refine congrArg (fun t : _ ⟶ hoPullback (mapSpace.precomp i Z) r₀ =>
      SSet.π₀.mk (t.app (op ⦋0⦌) η)) ?_
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.map_fst, hoPullback.map_fst, ← Category.assoc R, Canon.componentsLift_ι,
        pullback.lift_snd]
    · exact (hoPullback.map_snd _ _ _ _ _).trans ((congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
        (hoPullback.map_snd _ _ _ _ _).symm)
    · rw [hoPullback.map_path, hoPullback.map_path, Category.id_comp]
  · conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply q, ← SSet.yonedaEquiv_comp,
      hoPullback.comp_lift]
    refine congrArg (fun t : Δ[0] ⟶ hoPullback (mapSpace.precomp i Z) r₀ =>
      SSet.π₀.mk (SSet.yonedaEquiv t)) (hoPullback.lift_congr _ ?_ ?_)
    · rw [SSet.const_comp]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_const, NatTrans.comp_app_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      show (pullback.snd (mapSpace.precomp v Z) (mapSpace.precomp i Z)).app (op ⦋0⦌)
        (SSet.yonedaEquiv sq) = _
      rw [← SSet.yonedaEquiv_comp, hsnd, SSet.yonedaEquiv_const]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end CobordismGeneral.Values
