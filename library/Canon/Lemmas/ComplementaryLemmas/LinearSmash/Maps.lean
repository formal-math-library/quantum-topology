import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Along
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereUnital

/-!
# Maps of tested `𝕃`-spectra are maps of their points

## Main results

* `ComplementaryLemmas.LinearSmash.points_map_injective`: a map of `𝕃`-spectra is determined by its
  function on points.
* `ComplementaryLemmas.LinearSmash.exists_points_map_eq`: a map of the points of a tested `𝕃`-spectrum
  comes from a map of `𝕃`-spectra.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Identity

variable (Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U))

/-- A point of the level `1(V)` as a point of the level `V`. -/
def ofIdentity (V : Level U) (y : Y.space (mapIsometry 1 V)) : Y.space V :=
  cast (congrArg Y.space (mapIsometry_one V)) y

variable {Y} in
theorem ofIdentity_heq {V : Level U} (y : Y.space (mapIsometry 1 V)) : ofIdentity Y V y ≍ y :=
  cast_heq _ _

/-- The pull-back along the identity is the spectrum. -/
def fromIdentity : Y.pullback 1 ⟶ Y where
  map V := ⟨ofIdentity Y V, by
    have h {V W : Level U} (h : V = W) : Continuous (cast (congrArg Y.space h)) := by
      subst h
      exact continuous_id
    exact h (mapIsometry_one V)⟩
  map_base V := by
    have h {V W : Level U} (h : V = W) : Y.base V ≍ Y.base W := by rw [h]
    exact eq_of_heq ((ofIdentity_heq _).trans (h (mapIsometry_one V)))
  map_structureMap V W h p := by
    obtain ⟨y, a⟩ := p
    have h₀ {V W : Level U} (h : V = W) : Y.base V ≍ Y.base W := by rw [h]
    refine eq_of_heq ((ofIdentity_heq _).trans ?_)
    induction a using OnePoint.rec with
    | infty =>
      exact (heq_of_eq ((Y.pullback 1).structureMap_infty V W h y)).trans
        ((h₀ (mapIsometry_one W)).trans (heq_of_eq (Y.structureMap_infty V W h _).symm))
    | coe a =>
      exact FoundationalLemmas.SphereLSpectrum.structureMap_heq Y (mapIsometry_one V)
        (mapIsometry_one W) _ h (ofIdentity_heq y).symm rfl

end Identity

variable {𝕃 : LinearIsometriesMonad.{u, u} U} {M N : LSpectrum 𝕃}

theorem points_map_injective {f g : M ⟶ N} (h : (points 𝕃).map f = (points 𝕃).map g) : f = g :=
  Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun x => eq_of_heq (Sigma.ext_iff.1 (congrArg
      (fun φ : (points 𝕃).obj M ⟶ (points 𝕃).obj N => φ.toFun ⟨V, x⟩) h)).2)))

theorem exists_points_map_eq [Nontrivial U] (hM : IsTested M.A.obj)
    (φ : (points 𝕃).obj M ⟶ (points 𝕃).obj N) : ∃ f : M ⟶ N, (points 𝕃).map f = φ := by
  obtain ⟨ψ, hψ⟩ := exists_hom_pullback (Y := N.A) (i := 1) (f := φ.toFun) hM
    (fun x => (φ.level_toFun x).trans (mapIsometry_one _).symm)
    (fun W a x => (φ.toFun_push W a x).trans (by rw [mapIsometry_one]; rfl))
    fun V K _ _ _ x => φ.isFamily ⟨V, x, fun _ => rfl⟩
  let f : M.A ⟶ N.A := ObjectProperty.homMk (ψ ≫ fromIdentity N.A.obj)
  have hf (V) (x : M.A.obj.space V) : φ.toFun ⟨V, x⟩ = ⟨V, f.hom.map V x⟩ :=
    (hψ V x).trans (Sigma.ext (mapIsometry_one V) (ofIdentity_heq _).symm)
  refine ⟨⟨f, FoundationalLemmas.SphereLSpectrum.monad_hom_ext 𝕃 fun g V x => ?_⟩,
    PointSystem.Hom.ext (funext fun x => (hf x.1 x.2).symm)⟩
  have h : φ.toFun ⟨_, LSpectrum.act M g V x⟩ = actPoint N g.toLinearIsometry (φ.toFun ⟨V, x⟩) :=
    φ.toFun_act g.toLinearIsometry ⟨V, x⟩
  rw [hf, hf] at h
  exact (congrArg (N.a.hom.map _) (𝕃.map_ι f g V x)).trans (eq_of_heq (Sigma.ext_iff.1 h).2).symm

end ComplementaryLemmas.LinearSmash
