import Canon.Lemmas.DerivedGeometry.CotangentSpace.FibreProductDeformations
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.StrictSquarePoints

/-!
# Cotangent spaces along paths

Points of a prestack that are joined by a path have the same cotangent spaces: the path is a point
of the path replacement, whose two ends are equivalences of prestacks.

## Main results

* `MainEquivalence.isCotangentSpace_of_edge`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (fibreProduct IsCotangentSpace)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {V : Prestack k}
  {L : ChainComplex (ModuleCat.{u} K) ℤ}

/-- **Cotangent spaces along paths.** A path of points over `K` does not change the cotangent
spaces. -/
theorem isCotangentSpace_of_edge {σ σ' : V.points _⦋0⦌} (γ : Edge σ σ')
    (hγ : V.proj.app _ γ.edge = (animatedAlgebras k).σ 0 (pointVertex K))
    (h : IsCotangentSpace K V σ L) : IsCotangentSpace K V σ' L := by
  have hp : γ.toMap ≫ V.proj = SSet.const (pointVertex K) := by
    refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans (Eq.trans ?_
      (yonedaEquiv_const_one _).symm))
    exact (congrArg (V.proj.app _) (Equiv.apply_symm_apply _ _)).trans hγ
  have hc : (snd Δ[0] Δ[1] ≫ γ.toMap) ≫ V.proj = SSet.const (pointVertex K) :=
    (Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·) hp).trans (comp_const _ _))
  have hi {τ : V.points _⦋0⦌} (i : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) (hi : i ≫ snd _ _ ≫ γ.toMap = SSet.const τ) :
      SSet.const τ ≫ V.proj = SSet.const (X := Δ[0]) (pointVertex K) := by
    rw [← hi]
    exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hc).trans (comp_const _ _))
  obtain ⟨y, hy, hy₀, hy₁, -⟩ := pathFibreProduct.exists_lift_of_path (𝟙 V.obj) (𝟙 V.obj)
    (SSet.const σ) (SSet.const σ') (hi _ (γ.ι₀_snd_toMap _)) (hi _ (γ.ι₁_snd_toMap _))
    (snd _ _ ≫ γ.toMap) (γ.ι₀_snd_toMap _) (γ.ι₁_snd_toMap _) (hc.trans (comp_const _ _).symm)
  let P : Prestack k := fibreProduct (𝟙 V) (𝟙 V)
  let p : P.points _⦋0⦌ := SSet.yonedaEquiv y
  have ht {T : SSet.{u + 1}} {t : T _⦋0⦌} {r : P.points ⟶ T} (hr : y ≫ r = SSet.const t) :
      r.app _ p = t :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hr).trans (yonedaEquiv_const _))
  have hP : P.proj.app _ p = pointVertex K := ht hy
  -- both ends of the path replacement are equivalences
  have w : 𝟙 V.obj ≫ 𝟙 V.obj = 𝟙 V.obj ≫ 𝟙 V.obj := rfl
  have hs (s) := isWeakEquivalence_overFibreMap_of_rlp _
    (pathFibreProduct.trivialFibrations_snd_id (𝟙 V.obj) V.property) s
  have hf (s) : HigherCat.IsWeakEquivalence
      (SSet.overFibreMap (pathFibreProduct.fst (𝟙 V.obj) (𝟙 V.obj)) s) := by
    refine HigherCat.IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_overFibreMap_constantPaths (𝟙 V.obj) V.property w s) ?_
    rw [← pathFibreProduct.overFibreMap_comp_eq, show pathFibreProduct.lift (𝟙 V.obj) (𝟙 V.obj) w ≫
      pathFibreProduct.fst (𝟙 V.obj) (𝟙 V.obj) = 𝟙 _ from
        Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ w).1]
    exact isWeakEquivalence_overFibreMap_id _ s
  have hσ' : V.proj.app _ σ' = pointVertex K := proj_app_map (ht hy₁) hP
  have lP := leftFibrations_deformationsOver hP
  have lV' := leftFibrations_deformationsOver hσ'
  obtain ⟨r, hr⟩ := exists_fibrewiseInverse lP lV'
    (deformationsMap (K := K) (Y := P) (pathFibreProduct.snd (𝟙 V.obj) (𝟙 V.obj)) (ht hy₁))
    (isWeakEquivalence_deformationsMap (X := P) _ hs hP _)
  obtain ⟨hσ, hLp, hLb, e, he⟩ := h
  have hc := isEquivalenceOver_of_isWeakEquivalence_fibres lV' (leftFibrations_deformationsOver hσ)
    (r ≫ deformationsMap (K := K) (Y := P) (pathFibreProduct.fst (𝟙 V.obj) (𝟙 V.obj)) (ht hy₀))
    fun s => isWeakEquivalence_overFibreMap_comp (hr s)
      (isWeakEquivalence_deformationsMap (X := P) _ hf hP _ s)
  exact ⟨hσ', hLp, hLb, _, hc.comp he (leftFibrations.isCoCartesianFibration lV')⟩

end MainEquivalence

end
