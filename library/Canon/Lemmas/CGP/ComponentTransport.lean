/-
A component of a decorated cobordism, carried along an embedding of manifolds.
-/
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.TripleValueTransport
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.OpensSummand

/-!
# Components carried along an embedding

Let `j` be an injective orientation-preserving local diffeomorphism of the manifold of a
decorated cobordism `M` into that of `X`, such that near the image of `j` the graph of `X` is the
image of the graph of `M`, and the class of `X` pulls back along `j` to the class of `M`.  Then
a value of `N` on an open piece of `M` is one on its image in `X`.

## Main results

* `CGP.DecoratedCobordism.exists_component_image`: the value is carried along.
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology RibbonGraphB BordismB
  QuantumGroup.UnrolledSl2 TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

universe u v w

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- Forgetting the subsets commutes with the maps of relative cohomology. -/
theorem relativeCohomology.forget_map_apply {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : MapsTo f S T) (c : relativeCohomology R Y A T n) :
    relativeCohomology.forget R X A S n (relativeCohomology.map R A n f hf c) =
      singularCohomologyB.map R A n f (relativeCohomology.forget R Y A T n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp only [relativeCohomology.forget, relativeCohomology.map, singularCohomologyB.map,
    Submodule.mapQ_apply]
  rfl

end AlgebraicTopology

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {E E' F F' : DecoratedSurface r}

/-- **A component is carried along an embedding.**  Let `U` be an open piece of `M` with a value
`v` of `N`, for the graph of `M` in `U` and minus the restriction of the class, and let `V` be
its image under `j`.  If `j` carries the part of the graph of `M` in `U` onto that of `X` in `V`
and pulls the class of `X` back to that of `M`, then `v` is a value of `N` on `V`. -/
theorem exists_component_image (M : DecoratedCobordism E E') (X : DecoratedCobordism F F')
    (j : M.toBordismB.carrier → X.toBordismB.carrier) (hj : Function.Injective j)
    (hjl : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x)
    (hjo : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j
      M.cohomologyClass X.cohomologyClass)
    (U : Opens M.toBordismB.carrier) (V : Opens X.toBordismB.carrier) (hUV : j '' U = V)
    (hfigj : ((M.graph.figure.part U).map j).IsSame (X.graph.figure.part V)) {v : ℂ}
    (hv : ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U) (T : InManifold (WeightModuleB r) oU)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      oU.Preserves M.toBordismB.orientation Subtype.val ∧
      (ManifoldFigure.map Subtype.val T.figure).IsSame (M.graph.figure.part U) ∧
      (∃ ι : C(↥(T.support)ᶜ, ↥(M.graph.support)ᶜ),
        (∀ y, (ι y : M.toBordismB.carrier) = ((y : U) : M.toBordismB.carrier)) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
          (relativeCohomology.forget ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            M.graph.basePoints 1 M.cohomologyClass) = -w) ∧
      IsTripleValue T w v) :
    ∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) V) (T : InManifold (WeightModuleB r) oV)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      oV.Preserves X.toBordismB.orientation Subtype.val ∧
      (ManifoldFigure.map Subtype.val T.figure).IsSame (X.graph.figure.part V) ∧
      (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
        (∀ y, (ι y : X.toBordismB.carrier) = ((y : V) : X.toBordismB.carrier)) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
          (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
      IsTripleValue T w v := by
  obtain ⟨oU, T, w, hoU, hfig, ⟨ι, hι, hw⟩, hT⟩ := hv
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (fun x _ => hjl x) hj.injOn hUV
  have hjd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j := fun x =>
    (hjl x).mdifferentiableAt (by simp)
  have hsub : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      (O : Opens Y), MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : O → Y) :=
    fun O => (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have hval : (Subtype.val : V → X.toBordismB.carrier) ∘ Φ = j ∘ (Subtype.val : U → _) := funext hΦ
  have hΦo : oU.Preserves (X.toBordismB.orientation.restrictOpens V) Φ := by
    refine Manifold.Orientation.Preserves.of_subtype_val_comp (Φ.mdifferentiable (by simp)) ?_
    rw [hval]
    exact fun u => (hjo u.1).comp (hoU u) (hjd _) (hsub U u)
  have hs : (T.mapDiffeomorph Φ hΦo).support = Φ '' T.support := T.mapDiffeomorph_support Φ hΦo
  have hm : MapsTo Φ.symm ((T.mapDiffeomorph Φ hΦo).support)ᶜ (T.support)ᶜ := by
    intro y hy hy'
    exact hy (hs ▸ ⟨_, hy', Φ.apply_symm_apply y⟩)
  let k : C(↥((T.mapDiffeomorph Φ hΦo).support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨hm.restrict Φ.symm _ _, (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ιX, hιX, hval', hpb⟩ := hclass
  refine ⟨_, T.mapDiffeomorph Φ hΦo,
    singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k w,
    X.toBordismB.orientation.restrictOpens_preserves V, ?_, ⟨ιX.comp (ι.comp k), ?_, ?_⟩, ?_⟩
  · have e : ManifoldFigure.map Subtype.val (T.mapDiffeomorph Φ hΦo).figure =
        (ManifoldFigure.map Subtype.val T.figure).map j := by
      show ManifoldFigure.map Subtype.val (ManifoldFigure.map Φ T.figure) = _
      rw [ManifoldFigure.map_map _ _ _ (fun z _ => Φ.mdifferentiable (by simp) _)
          (fun z _ => hsub V _), hval,
        ManifoldFigure.map_map _ _ _ (fun z _ => hsub U _) (fun z _ => hjd _)]
    rw [e]
    exact (hfig.map j).trans hfigj
  · intro y
    rw [ContinuousMap.comp_apply, hval', ContinuousMap.comp_apply, hι, ← hΦ]
    exact congrArg Subtype.val (Φ.apply_symm_apply y.1)
  · rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, ← relativeCohomology.forget_map_apply 1 ιX hιX, hpb, hw, map_neg]
  · refine IsTripleDiffeomorphism.isTripleValue (f := Φ) ⟨hΦo,
      InManifold.carries_mapDiffeomorph _ _ hΦo, ?_, ?_⟩ hT
    · intro y hy hy'
      rw [hs] at hy'
      obtain ⟨y', hy', e⟩ := hy'
      exact hy (Φ.injective e ▸ hy')
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show k.comp _ = ContinuousMap.id _ from ContinuousMap.ext fun x =>
          Subtype.ext (by exact Φ.symm_apply_apply x.1), singularCohomologyB.map_id,
        LinearMap.id_apply]

end DecoratedCobordism

end CGP
