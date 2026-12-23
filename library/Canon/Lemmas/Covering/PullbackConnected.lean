/-
Path connectedness of the pull-back of an infinite cyclic covering.
-/
import Canon.Lemmas.Covering.QuotientPullback
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Path connectedness of the pull-back of an infinite cyclic covering

Let `p₀ : E₀ → X` be a quotient covering map for an action of the integers, with `E₀` path
connected, and let `ι : Y → X` be a continuous map from a path connected space that is
surjective on the first integral singular homology.  Then the pull-back
`{(y, e) | ι y = p₀ e}` of the covering along `ι` is path connected.

## Main results

* `joined_pullback_of_forall_eq`: a path of `Y` and a path of `E₀` over its image give a path of
  the pull-back.
* `IsAddQuotientCoveringMap.joined_pullback_vadd_of_surjective_homology`: a point of the
  pull-back is joined to each of its translates.
* `pathConnectedSpace_pullback_of_surjective_homology`: the pull-back is path connected.
-/

open unitInterval

/-- A path `γ` of `Y` and a path `Γ` of `E` with the same image in `X` form a path of the
pull-back `{(y, e) | ι y = p e}`. -/
theorem joined_pullback_of_forall_eq {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {p : E → X} {ι : Y → X} {y y' : Y} (γ : Path y y') (Γ : C(I, E))
    (hΓ : ∀ t, ι (γ t) = p (Γ t)) (z z' : {z : Y × E // ι z.1 = p z.2}) (hz : z.1 = (y, Γ 0))
    (hz' : z'.1 = (y', Γ 1)) : Joined z z' :=
  ⟨{ toFun := fun t => ⟨(γ t, Γ t), hΓ t⟩
     continuous_toFun := (γ.continuous.prodMk Γ.continuous).subtype_mk _
     source' := Subtype.ext ((congrArg (fun a => (a, Γ 0)) γ.source).trans hz.symm)
     target' := Subtype.ext ((congrArg (fun a => (a, Γ 1)) γ.target).trans hz'.symm) }⟩

namespace IsAddQuotientCoveringMap

variable {X Y E₀ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E₀]
  [AddAction ℤ E₀] {p₀ : E₀ → X}

/-- In the pull-back of a path connected infinite cyclic covering along a map from a path
connected space that is surjective on first integral homology, every point is joined to each of
its translates: the translation by `k` is the monodromy of the image of a loop of `Y`. -/
theorem joined_pullback_vadd_of_surjective_homology [PathConnectedSpace Y]
    [PathConnectedSpace E₀] (hp₀ : IsAddQuotientCoveringMap p₀ ℤ) (ι : C(Y, X))
    (hι : Function.Surjective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ι)).hom)
    (z z' : {z : Y × E₀ // ι z.1 = p₀ z.2}) (k : ℤ) (h1 : z'.1.1 = z.1.1)
    (h2 : z'.1.2 = k +ᵥ z.1.2) : Joined z z' := by
  obtain ⟨⟨y, e⟩, h⟩ := z
  obtain ⟨⟨y', e'⟩, h'⟩ := z'
  obtain rfl : y = y' := h1.symm
  obtain rfl : e' = k +ᵥ e := h2
  have cov := hp₀.isCoveringMap
  have : PathConnectedSpace X := hp₀.surjective.pathConnectedSpace hp₀.continuous
  let ψ : (ModuleCat.of ℤ ℤ : ModuleCat ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  -- an element of the fundamental group of `X` with monodromy `k`
  let ef : p₀ ⁻¹' {ι y} := ⟨e, h.symm⟩
  obtain ⟨δ, hδ⟩ := hp₀.fundamentalGroupToMulOpposite_surjective ef
    (MulOpposite.op (Multiplicative.ofAdd k))
  -- its homology class is the image of the class of a loop of `Y`
  obtain ⟨c, hc⟩ := hι (Hurewicz.loopClass ψ (ι y) (Additive.ofMul δ))
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ y c
  rw [Hurewicz.loopClass_map ψ ι y a, Hurewicz.loopClass_eq_iff] at hc
  -- the monodromy factors through the abelianisation
  have hm : hp₀.fundamentalGroupToMulOpposite ef (FundamentalGroup.map ι y a.toMul) =
      MulOpposite.op (Multiplicative.ofAdd k) := by
    have := congrArg (Abelianization.lift (hp₀.fundamentalGroupToMulOpposite ef)) hc
    rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at this
    rw [this, hδ]
  rw [hp₀.fundamentalGroupToMulOpposite_apply_eq_Iff] at hm
  -- a loop of `Y` representing the class, and the lift of its image
  induction a using Additive.rec with | ofMul α =>
  induction α using Path.Homotopic.Quotient.ind with | mk α =>
  have hα0 : (α.map ι.continuous).toContinuousMap 0 = p₀ e := (α.map ι.continuous).source.trans h
  have hend : cov.liftPath (α.map ι.continuous).toContinuousMap e hα0 1 = k +ᵥ e :=
    hm.symm
  refine joined_pullback_of_forall_eq α
    (cov.liftPath (α.map ι.continuous).toContinuousMap e hα0) (fun t => ?_) _ _ ?_ ?_
  · exact (congrFun (cov.liftPath_lifts _ _ hα0) t).symm
  · rw [cov.liftPath_zero]
  · rw [hend]

end IsAddQuotientCoveringMap

/-- **The pull-back of a path connected infinite cyclic covering along a map that is
surjective on first homology is path connected.**  Let `p₀ : E₀ → X` be a quotient covering map
for an action of the integers with `E₀` path connected, and `ι : Y → X` a continuous map from
a path connected space that is surjective on the first integral singular homology.  Then the
pull-back `{(y, e) | ι y = p₀ e}` is path connected. -/
theorem pathConnectedSpace_pullback_of_surjective_homology {X Y E₀ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E₀] [PathConnectedSpace Y] [PathConnectedSpace E₀]
    [AddAction ℤ E₀] {p₀ : E₀ → X} (hp₀ : IsAddQuotientCoveringMap p₀ ℤ) (ι : C(Y, X))
    (hι : Function.Surjective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ι)).hom) :
    PathConnectedSpace {z : Y × E₀ // ι z.1 = p₀ z.2} := by
  have cov := hp₀.isCoveringMap
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨e₀, he₀⟩ := hp₀.surjective (ι y₀)
  refine ⟨⟨⟨(y₀, e₀), he₀.symm⟩⟩, ?_⟩
  -- every point is joined to the base point
  have key : ∀ z : {z : Y × E₀ // ι z.1 = p₀ z.2},
      Joined (⟨(y₀, e₀), he₀.symm⟩ : {z : Y × E₀ // ι z.1 = p₀ z.2}) z := by
    rintro ⟨⟨y, e⟩, h⟩
    -- lift the image of a path of `Y` from the base point
    let γ : Path y₀ y := PathConnectedSpace.somePath y₀ y
    have hγ0 : (γ.map ι.continuous).toContinuousMap 0 = p₀ e₀ :=
      (γ.map ι.continuous).source.trans he₀.symm
    have hlift : ∀ t, ι (γ t) = p₀ (cov.liftPath (γ.map ι.continuous).toContinuousMap e₀ hγ0 t) :=
      fun t => (congrFun (cov.liftPath_lifts _ _ hγ0) t).symm
    have h1 : ι y = p₀ (cov.liftPath (γ.map ι.continuous).toContinuousMap e₀ hγ0 1) := by
      rw [← hlift 1, γ.target]
    have j1 : Joined (⟨(y₀, e₀), he₀.symm⟩ : {z : Y × E₀ // ι z.1 = p₀ z.2})
        ⟨(y, cov.liftPath (γ.map ι.continuous).toContinuousMap e₀ hγ0 1), h1⟩ :=
      joined_pullback_of_forall_eq γ _ hlift _ _ (by rw [cov.liftPath_zero]) rfl
    -- the end point is a translate of the given point
    obtain ⟨k, hk⟩ := hp₀.apply_eq_iff_mem_orbit.mp (h.symm.trans h1)
    exact j1.trans (hp₀.joined_pullback_vadd_of_surjective_homology ι hι _ _ k rfl hk.symm)
  exact fun z z' => (key z).symm.trans (key z')
