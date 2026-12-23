/-
Graph knots in the product of a surface and the circle.
-/
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupAMU
import Canon.Lemmas.Links2.Proofs.Winding.LoopSign

/-!
# Graph knots in the product of a surface and the circle

A three-manifold that is the product of a surface and the circle is also that of every diffeomorphic
surface, and a graph knot of a loop in the one surface is one of the image loop in the other.  A
graph knot winds once around the circle, so its normalised trace at an odd colour is zero.

## Main results

* `Canon.IsGraphKnot.exists_map`
* `Canon.ClosedOrientedManifold.IsLinkPresentedBy.eq_zero_of_isGraphKnot`
-/

open scoped Manifold ContDiff

namespace Canon

section Surfaces

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']
  [IsManifold (𝓡 2) ∞ M'] {o : ManifoldOrientation (𝓡 2) M} {o' : ManifoldOrientation (𝓡 2) M'}

/-- Let `N` be the product of the surface `M` and the circle, with a graph knot of `γ`.  A
diffeomorphism `Ψ` of `M` and `M'` makes `N` the product of `M'` and the circle, and the same framed
knot in `N` is then a graph knot of the image of `γ`. -/
theorem IsGraphKnot.exists_map {N : ClosedOrientedManifold 3} {x₀ : M} {γ : FundamentalGroup M x₀}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (M × Circle)} (hL : IsGraphKnot x₀ γ L)
    (e : (M × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e)
    (Ψ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M') (hΨ : IsOrientationPreserving o' o Ψ.symm) {y₀ : M'} (hy : Ψ x₀ = y₀) :
    ∃ (e' : (M' × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (L' : FramedLink ((𝓡 2).prod (𝓡 1)) (M' × Circle)),
      IsOrientationPreserving (o'.prod TQFT.circleOrientation) N.orientation e' ∧
        IsGraphKnot y₀ (FundamentalGroup.mapOfEq ⟨Ψ, Ψ.continuous⟩ hy γ) L' ∧
        L'.map e'.contMDiff e'.injective
            (fun x => (e'.mfderivToContinuousLinearEquiv (by simp) x).injective) =
          L.map e.contMDiff e.injective
            fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective := by
  subst hy
  let Θ := Ψ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)
  have h (v : TangentBundle ((𝓡 2).prod (𝓡 1)) (M × Circle)) :
      tangentMap _ (𝓡 3) (Θ.symm.trans e) (tangentMap _ ((𝓡 2).prod (𝓡 1)) Θ v) =
        tangentMap _ (𝓡 3) e v := by
    rw [← tangentMap_comp_at v ((Θ.symm.trans e).mdifferentiable (by simp) _)
      (Θ.mdifferentiable (by simp) _)]
    exact congrArg (tangentMap _ (𝓡 3) · v) (funext fun x => congrArg e (Θ.symm_apply_apply x))
  obtain ⟨h1, g, p, hg, hp, rfl⟩ := hL
  refine ⟨Θ.symm.trans e, L.map Θ.contMDiff Θ.injective
    fun x => (Θ.mfderivToContinuousLinearEquiv (by simp) x).injective, ?_,
    ⟨h1, Ψ ∘ g, p.map Ψ.continuous, fun i t => congrArg Θ (hg i t), fun t => congrArg Ψ (hp t), ?_⟩,
    by simp only [FramedLink.map, h]⟩
  · exact he.comp (IsOrientationPreserving.prodMap hΨ (isOrientationPreserving_id _)
      (Ψ.symm.mdifferentiable (by simp)) mdifferentiable_id) (e.mdifferentiable (by simp))
      (Θ.symm.mdifferentiable (by simp))
  · rw [FundamentalGroup.mapOfEq_apply]
    rfl

end Surfaces

/-- The normalised trace of a graph knot at an odd colour is zero: the knot winds once around the
circle. -/
theorem ClosedOrientedManifold.IsLinkPresentedBy.eq_zero_of_isGraphKnot {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ClosedOrientedManifold 3}
    {D : LinkDiagram} {S : Finset D.Component} {x₀ : M} {γ : FundamentalGroup M x₀}
    {K : FramedLink (I.prod (𝓡 1)) (M × Circle)} (hK : IsGraphKnot x₀ γ K)
    (e : (M × Circle) ≃ₘ⟮I.prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (himm : ∀ x, Function.Injective (mfderiv (I.prod (𝓡 1)) (𝓡 3) e x))
    (h : N.IsLinkPresentedBy (K.map e.contMDiff e.injective himm) D S) {n p : ℕ} (hn : Even n)
    {a : ℂˣ} {z : ℂ} (ht : D.IsNormalisedTrace S n p a z) : z = 0 := by
  refine h.eq_zero_of_windingSign hK.1 ⟨_, continuous_snd.comp e.symm.continuous⟩ ?_ hn ht
  obtain ⟨h1, g, -, hg, -⟩ := hK
  have hs : loopSign (fun t => Circle.exp (2 * Real.pi * t)) = -1 := by
    refine (Published2.Links.Winding.loopSign_eq_sign (.id Circle)).trans ?_
    rw [Published2.CircleDegree.sign, Published2.CircleDegree.mapDegree_eq_degree,
      Circle.degree_id, Int.negOnePow_one]
  have hc (i t) : (e.symm ((K.map e.contMDiff e.injective himm).curve i t)).2 =
      Circle.exp (2 * Real.pi * t) :=
    congrArg Prod.snd ((e.symm_apply_apply _).trans (hg i t))
  refine (Finset.prod_congr rfl fun i _ => (congrArg loopSign (funext (hc i))).trans hs).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (congrArg _ h1).trans (pow_one _)

end Canon
