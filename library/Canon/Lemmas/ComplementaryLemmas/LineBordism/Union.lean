/-
Disjoint unions of bordisms without collars.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.Manifold.CornerInverse

/-!
# Disjoint unions of bordisms without collars

A bordism is the disjoint union of two others when they are complementary open pieces of it.  For
collared bordisms its class is then the tensor product of the classes of the two.

## Main definitions

* `ComplementaryLemmas.LineBordism.IsUnion V V' U f g`: the bordism `U` is the disjoint union of `V` and
  `V'`.

## Main results

* `ComplementaryLemmas.LineBordism.exists_diffeomorph_sum`: a manifold with two complementary pieces is
  their disjoint union.
* `ComplementaryLemmas.LineBordism.IsUnion.tensor_comp_ofDiffeo`: the class of a disjoint union.
-/

open Set Function Topology Manifold Checks CategoryTheory MonoidalCategory
open scoped ContDiff

namespace ComplementaryLemmas.LineBordism

/-- Two injective smooth orientation preserving maps of compact manifolds with complementary images
give a diffeomorphism from the disjoint union. -/
theorem exists_diffeomorph_sum {n : ℕ} {X X' Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [TopologicalSpace X'] [CompactSpace X'] [ChartedSpace (EuclideanHalfSpace (n + 1)) X']
    [IsManifold (𝓡∂ (n + 1)) ∞ X'] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) Y] [IsManifold (𝓡∂ (n + 1)) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ (n + 1)) X} {o' : Manifold.Orientation (𝓡∂ (n + 1)) X'}
    {o'' : Manifold.Orientation (𝓡∂ (n + 1)) Y} {k : X → Y} {k' : X' → Y}
    (hk : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ k) (ho : o.Preserves o'' k)
    (hk' : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ k') (ho' : o'.Preserves o'' k')
    (hi : Injective k) (hi' : Injective k') (hc : IsCompl (range k) (range k')) :
    ∃ ψ : (X ⊕ X') ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ Y,
      (o.sum o').Preserves o'' ψ ∧ ⇑ψ = Sum.elim k k' := by
  have hp : (o.sum o').Preserves o'' (Sum.elim k k') :=
    (Orientation.preserves_sum_iff _ _ _ _).2 ⟨ho, ho'⟩
  have hs := hk.sumElim hk'
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_eq_of_isClosedMap hs
    ⟨hi.sumElim hi' fun a b => hc.disjoint.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩,
      range_eq_univ.1 ((Sum.elim_range k k').trans hc.sup_eq_top)⟩ hs.continuous.isClosedMap
    fun x => by
      obtain ⟨A, hA, -⟩ := hp x
      exact (funext hA : ⇑A = _) ▸ A.bijective
  exact ⟨ψ, hψ ▸ hp, hψ⟩

variable {m : ℕ} {M N M' N' P Q : BordismB.ClosedOrientedManifold m}

/-- `U` is the disjoint union of `V` and `V'`, with its ends labelled by `f` and `g`. -/
def IsUnion (V : UncollaredBordism M N) (V' : UncollaredBordism M' N') (U : UncollaredBordism P Q)
    (f : (M.sum M').carrier → P.carrier) (g : (N.sum N').carrier → Q.carrier) : Prop :=
  ∃ (k : V.carrier → U.carrier) (k' : V'.carrier → U.carrier),
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k ∧ V.orientation.Preserves U.orientation k) ∧
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k' ∧ V'.orientation.Preserves U.orientation k') ∧
    IsOpenEmbedding k ∧ IsOpenEmbedding k' ∧ IsCompl (range k) (range k') ∧
    (∀ x, k (V.inEnd x) = U.inEnd (f (.inl x))) ∧ (∀ x, k' (V'.inEnd x) = U.inEnd (f (.inr x))) ∧
    (∀ y, k (V.outEnd y) = U.outEnd (g (.inl y))) ∧ ∀ y, k' (V'.outEnd y) = U.outEnd (g (.inr y))

/-- The class of a disjoint union is the tensor product of the classes, up to the labels. -/
theorem IsUnion.tensor_comp_ofDiffeo {W : BordismB M N} {W' : BordismB M' N'} {U : BordismB P Q}
    {f : (M.sum M').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier}
    (hf : (M.sum M').orientation.Preserves P.orientation f)
    {g : (N.sum N').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Q.carrier}
    (hg : (N.sum N').orientation.Preserves Q.orientation g)
    (h : IsUnion (.ofBordism W) (.ofBordism W') (.ofBordism U) f g) :
    ((BordismB.Hom.mk W).tensor (BordismB.Hom.mk W')).comp (BordismB.Hom.ofDiffeo g hg) =
      (BordismB.Hom.ofDiffeo f hf).comp (BordismB.Hom.mk U) := by
  refine BordismB.Hom.mk_comp_ofDiffeo_eq (W := W.sum W') (W' := U)
    (UncollaredBordism.ofBordism_equivalent_iff.1 ?_)
  obtain ⟨k, k', ⟨ck, ok⟩, ⟨ck', ok'⟩, ek, ek', hc, hi, hi', ho, ho'⟩ := h
  obtain ⟨ψ, hp, hψ⟩ := exists_diffeomorph_sum ck ok ck' ok' ek.injective ek'.injective hc
  refine ⟨ψ, hp, fun x => ?_, fun y => ?_⟩
  · rcases x with x | x
    · exact (congrFun hψ _).trans (hi x)
    · exact (congrFun hψ _).trans (hi' x)
  · obtain ⟨y | y, rfl⟩ := g.surjective y
    · refine (congrFun hψ _).trans (Eq.trans ?_ (ho y))
      exact congrArg (fun z => Sum.elim k k' ((W.sum W').outEnd z)) (g.symm_apply_apply (.inl y))
    · refine (congrFun hψ _).trans (Eq.trans ?_ (ho' y))
      exact congrArg (fun z => Sum.elim k k' ((W.sum W').outEnd z)) (g.symm_apply_apply (.inr y))

end ComplementaryLemmas.LineBordism
