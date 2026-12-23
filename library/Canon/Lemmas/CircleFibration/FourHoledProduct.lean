/-
A fibred and a non-fibred class on the product of the circle and the sphere minus four discs.
-/
import Canon.Lemmas.CircleFibration.HorizontalClass
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.RiemannSurface.FourHoledSphereOrientation
import Canon.Lemmas.CircleFibration.SmoothTorus
import Canon.Manifold3.SmoothlyFibred

/-!
# The product of the circle and the sphere minus four discs

On this compact oriented 3-manifold the class of the projection to the circle is smoothly fibred,
and the class that counts the turns around one hole of the surface is not: the infinite cyclic
covering it defines has first cohomology of infinite rank.  Two loops are dual to the two classes.

## Main result

* `Manifold3.exists_dual_fibred_not_fibred`: the two classes, their dual loops, and the finite
  generation of the fundamental group.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Canon.Models

namespace Manifold3

/-- The product `S¹ × Σ`, `Σ` the sphere minus four discs. -/
abbrev FourHoledProduct : Type :=
  Manifold.EuclideanProdOverHalfSpace Manifold.threeTorusCoord Manifold.threeTorusCoord_inr_zero
    (Circle × FourHoledSphere.Surface)

/-- The identity from the product, as a diffeomorphism. -/
def fourHoledOfProd :
    (Circle × FourHoledSphere.Surface) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯ FourHoledProduct :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph Manifold.threeTorusCoord
    Manifold.threeTorusCoord_inr_zero _ ∞

/-- The base point, on the circle about `-1/2`. -/
def fourHoledBase : FourHoledProduct := fourHoledOfProd (1, FourHoledSphere.circlePoint 0 1)

/-- The first real cohomology of `S¹ × Σ` has a class that is smoothly fibred and one that is
not, with loops `A`, `B` dual to them; the fundamental group is finitely generated. -/
theorem exists_dual_fibred_not_fibred :
    ∃ (ψ φ : FundamentalGroup FourHoledProduct fourHoledBase →* Multiplicative ℤ)
      (A B : FundamentalGroup FourHoledProduct fourHoledBase),
      IsSmoothlyFibred ψ ∧ ¬ IsSmoothlyFibred φ ∧
        (ψ A = Multiplicative.ofAdd 1 ∧ ψ B = 1 ∧ φ A = 1 ∧ φ B = Multiplicative.ofAdd 1) ∧
        Group.FG (FundamentalGroup FourHoledProduct fourHoledBase) := by
  have : ConnectedSpace FourHoledSphere.Surface :=
    { toNonempty := ⟨FourHoledSphere.basePoint⟩ }
  have : ConnectedSpace FourHoledProduct :=
    inferInstanceAs (ConnectedSpace (Circle × FourHoledSphere.Surface))
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) FourHoledProduct
  have : PathConnectedSpace FourHoledProduct :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨o⟩ := FourHoledSphere.nonempty_orientation
  -- the projection, and the position seen from the centre of the first hole
  let π₁ : C(FourHoledProduct, Circle) := ⟨fun p => (fourHoledOfProd.symm p).1,
    continuous_fst.comp fourHoledOfProd.symm.continuous⟩
  let ζ : C(FourHoledProduct, ℂ) :=
    ⟨fun p => 2 * FourHoledSphere.val ((fourHoledOfProd.symm p).2) + 1,
      (continuous_const.mul (FourHoledSphere.isEmbedding_val.continuous.comp
        (continuous_snd.comp fourHoledOfProd.symm.continuous))).add continuous_const⟩
  have hne : ∀ p, ζ p ≠ 0 ∧ ζ p ≠ 1 := fun p => by
    refine ⟨fun h => FourHoledSphere.ne_centre (FourHoledSphere.val_mem ((fourHoledOfProd.symm p).2)) 0 ?_,
      fun h => FourHoledSphere.ne_centre (FourHoledSphere.val_mem ((fourHoledOfProd.symm p).2)) 1 ?_⟩ <;>
    · simp only [ζ, ContinuousMap.coe_mk] at h
      simp [FourHoledSphere.centre]
      linear_combination h / 2
  obtain ⟨g, hg⟩ := Circle.exists_direction ζ fun p => (hne p).1
  -- the circle factor and the circles about the first two holes
  let a : C(Circle, FourHoledProduct) :=
    ⟨fun z => fourHoledOfProd (z, FourHoledSphere.circlePoint 0 1),
      fourHoledOfProd.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let b : Fin 4 → C(Circle, FourHoledProduct) := fun k =>
    ⟨fun z => fourHoledOfProd (1, FourHoledSphere.circlePoint k z),
      fourHoledOfProd.continuous.comp
        (continuous_const.prodMk (FourHoledSphere.continuous_circlePoint k))⟩
  have hζb : ∀ k z, ζ (b k z) =
      2 * ((FourHoledSphere.centre k : ℂ) + FourHoledSphere.radius k * z) + 1 := fun k z => rfl
  have hga : g.comp a = ContinuousMap.const Circle 1 := by
    ext z
    have h : ζ (a z) = (1 / 4 : ℂ) := by
      show (2 : ℂ) * FourHoledSphere.val (FourHoledSphere.circlePoint 0 1) + 1 = _
      rw [FourHoledSphere.val_circlePoint]
      norm_num [FourHoledSphere.centre, FourHoledSphere.radius]
    rw [ContinuousMap.comp_apply, ContinuousMap.const_apply, hg, h]
    norm_num
  have hgb : g.comp (b 0) = ContinuousMap.id Circle := by
    ext z
    have h : ζ (b 0 z) = (1 / 4 : ℂ) * z := by
      rw [hζb]
      simp [FourHoledSphere.centre, FourHoledSphere.radius]
      ring
    rw [ContinuousMap.comp_apply, hg, h, norm_mul, Circle.norm_coe, mul_one]
    norm_num
  have hw : ⇑(Circle.windingNumber 1) = ⇑(Circle.fundamentalGroupEquiv 1) :=
    funext (Circle.ofAdd_round_monodromy_exp 1)
  obtain ⟨γ, hγ⟩ : ∃ γ, Circle.windingNumber 1 γ = Multiplicative.ofAdd 1 := by
    rw [hw]
    exact (Circle.fundamentalGroupEquiv 1).surjective _
  have one : ∀ (f : C(FourHoledProduct, Circle)) (i : C(Circle, FourHoledProduct)),
      f.comp i = ContinuousMap.id Circle →
      Circle.windingNumber (f (i 1)) (FundamentalGroup.map f (i 1) (FundamentalGroup.map i 1 γ)) =
        Multiplicative.ofAdd 1 := fun f i h => by
    refine (congrArg (Circle.windingNumber (f (i 1)))
      (FundamentalGroup.map_comp_apply f i 1 γ).symm).trans ?_
    have key : ∀ k : C(Circle, Circle), k = ContinuousMap.id Circle →
        Circle.windingNumber (k 1) (FundamentalGroup.map k 1 γ) = Multiplicative.ofAdd 1 := by
      rintro k rfl
      rw [FundamentalGroup.map_id_apply]
      exact hγ
    exact key _ h
  have zero : ∀ (f : C(FourHoledProduct, Circle)) (i : C(Circle, FourHoledProduct)),
      f.comp i = ContinuousMap.const Circle 1 →
      Circle.windingNumber (f (i 1)) (FundamentalGroup.map f (i 1) (FundamentalGroup.map i 1 γ)) =
        1 := fun f i h => by
    refine (congrArg (Circle.windingNumber (f (i 1)))
      (FundamentalGroup.map_comp_apply f i 1 γ).symm).trans ?_
    have key : ∀ k : C(Circle, Circle), k = ContinuousMap.const Circle 1 →
        Circle.windingNumber (k 1) (FundamentalGroup.map k 1 γ) = 1 := by
      rintro k rfl
      have h : ∀ δ, FundamentalGroup.map (ContinuousMap.const Circle (1 : Circle)) 1 δ = 1 := by
        rintro ⟨δ⟩
        rfl
      rw [h, map_one]
    exact key _ h
  refine ⟨(Circle.windingNumber _).comp (FundamentalGroup.map π₁ fourHoledBase),
    (Circle.windingNumber _).comp (FundamentalGroup.map g fourHoledBase),
    FundamentalGroup.map a 1 γ, FundamentalGroup.map (b 0) 1 γ, ?_, fun h => ?_,
    ⟨one π₁ a rfl, zero π₁ (b 0) rfl, zero g a hga, one g (b 0) hgb⟩,
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3)
      FourHoledProduct).fundamentalGroup_fg _⟩
  · let e : Bundle.Trivialization FourHoledSphere.Surface π₁ :=
      { toOpenPartialHomeomorph := fourHoledOfProd.symm.toHomeomorph.toOpenPartialHomeomorph
        baseSet := univ
        open_baseSet := isOpen_univ
        source_eq := rfl
        target_eq := univ_prod_univ.symm
        proj_toFun := fun _ _ => rfl }
    exact ⟨π₁, fun c => ⟨FourHoledSphere.Surface, inferInstance, inferInstance, inferInstance,
      e, mem_univ c, fourHoledOfProd.symm.contMDiff.contMDiffOn,
      fourHoledOfProd.contMDiff.contMDiffOn⟩, fun _ => rfl⟩
  · obtain ⟨f, hf, hfφ⟩ := h
    obtain ⟨f', hf', hsurf, hf'φ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1
      (fibersOverCircle_of_smooth (Manifold.EuclideanProdOverHalfSpace.orientation
        Manifold.threeTorusCoord Manifold.threeTorusCoord_inr_zero
        (Surface.circleOrientation.prod o)) f hf hfφ)
    obtain ⟨c, hc⟩ := hsurf (f' fourHoledBase)
    refine Topology.CircleBundle.not_hasChiMinus_fibre_of_direction ζ (fun p => (hne p).1)
      (fun p => (hne p).2) g hg (ρ := 1 / 4) (by norm_num) (by norm_num) (b 1) (fun z => ?_)
      f' hf' fourHoledBase (fun δ => (hf'φ δ).symm) c hc
    rw [hζb]
    simp [FourHoledSphere.centre, FourHoledSphere.radius]
    ring

end Manifold3

end
