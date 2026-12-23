/-
Domains times the circle.
-/
import Canon.Bordism.Domain
import Canon.Lemmas.Bordism.CircleBordism

/-!
# Domains times the circle

The product with the circle of a bordism which is a domain of an oriented manifold `X` is a domain
of `X × S¹`, over the product of the domain with the circle.

## Main definitions

* `BordismB.circleInclusion V ι`: the map of `V × S¹` given by a map `ι` of `V`.

## Main results

* `BordismB.IsDomain.prodCircle`: it realises `V × S¹` as a domain when `ι` realises `V` as one.
* `BordismB.range_circleInclusion`, `BordismB.circleInclusion_inEnd`,
  `BordismB.circleInclusion_outEnd`: its image and its ends.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' : ClosedOrientedManifold (m + 1)}

/-- The map of the product `V × S¹` given by a map of the bordism `V`. -/
def circleInclusion {X : Type} (V : BordismB M N) (ι : V.carrier → X)
    (q : CircleBordism.carrier V) : X × Circle :=
  (ι (CircleBordism.toProd V q).1, (CircleBordism.toProd V q).2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X} {V : BordismB M N} {ι : V.carrier → X}
  (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
  (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
  (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle)
  (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e')

/-- **A domain times the circle** is a domain of the product with the circle. -/
theorem IsDomain.prodCircle (h : IsDomain o V ι) :
    IsDomain (I := I.prod (𝓡 1)) (o.prod Surface.circleOrientation)
      (prodCircleBordism V e he e' he') (circleInclusion V ι) := by
  obtain ⟨hi, hs, hl, ho⟩ := h
  have hmap : ContMDiff ((𝓡∂ (m + 1)).prod (𝓡 1)) (I.prod (𝓡 1)) ∞
      (Prod.map ι (id : Circle → Circle)) :=
    (hs.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨(hi.prodMap Function.injective_id).comp (CircleBordism.toProd V).injective,
    hmap.comp (CircleBordism.toProd V).contMDiff, fun J _ _ _ f x hf => ?_, fun w => ?_⟩
  · have hfst : ContMDiffAt J I ∞ (ι ∘ fun y => (CircleBordism.toProd V (f y)).1) x :=
      ContMDiffAt.fst hf
    have hsnd : ContMDiffAt J (𝓡 1) ∞ (fun y => (CircleBordism.toProd V (f y)).2) x :=
      ContMDiffAt.snd (f := fun y => Prod.map ι id (CircleBordism.toProd V (f y))) hf
    have h1 : ContMDiffAt J ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞ (CircleBordism.toProd V ∘ f) x :=
      ContMDiffAt.prodMk (f := fun y => (CircleBordism.toProd V (f y)).1)
        (g := fun y => (CircleBordism.toProd V (f y)).2) (hl J _ x hfst) hsnd
    have h2 : f = (CircleBordism.toProd V).symm ∘ (CircleBordism.toProd V ∘ f) :=
      funext fun y => ((CircleBordism.toProd V).symm_apply_apply (f y)).symm
    rw [h2]
    exact (CircleBordism.toProd V).symm.contMDiff.contMDiffAt.comp x h1
  · exact Manifold.Orientation.PreservesAt.comp (x := w)
      (Manifold.Orientation.PreservesAt.prodMap (ho _)
        (Surface.circleOrientation.preservesAt_id _) (hs.mdifferentiable (by simp) _)
        mdifferentiableAt_id)
      (CircleBordism.preserves_toProd V w) (hmap.mdifferentiable (by simp) _)
      ((CircleBordism.toProd V).mdifferentiable (by simp) w)

omit [TopologicalSpace X] in
/-- The image of the product is the product of the image. -/
theorem range_circleInclusion : range (circleInclusion V ι) = range ι ×ˢ univ :=
  ((CircleBordism.toProd V).surjective.range_comp (Prod.map ι id)).trans
    (range_prodMap.trans (by rw [range_id]))

omit [TopologicalSpace X] in
/-- The incoming end of the product in the product. -/
theorem circleInclusion_inEnd (p : S.carrier) :
    circleInclusion V ι ((prodCircleBordism V e he e' he').inEnd p) =
      (ι (V.inEnd (e p).1), (e p).2) :=
  congrArg (Prod.map ι id) (toProd_inCollar_prodCircleBordism V e he e' he' _ p)

omit [TopologicalSpace X] in
/-- The outgoing end of the product in the product. -/
theorem circleInclusion_outEnd (q : S'.carrier) :
    circleInclusion V ι ((prodCircleBordism V e he e' he').outEnd q) =
      (ι (V.outEnd (e' q).1), (e' q).2) :=
  congrArg (Prod.map ι id) (toProd_outCollar_prodCircleBordism V e he e' he' _ q)

end BordismB
