import Canon.Lemmas.ComplementaryLemmas.MicroSupport.Constructible

/-!
# The micro-support of the direct image under a homeomorphism

## Main results

* `ComplementaryLemmas.eq_zero_of_mem_microSupport_pushforward`: where the cohomology is locally constant,
  the micro-support has only zero covectors.
-/

universe w u

open CategoryTheory Topology MicrolocalSheaf DerivedCategory
open TopCat.Sheaf TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let `i` be a homeomorphism from `X` to a normed space. Where the cohomology of `F` is locally
constant, the micro-support of `i_* F` has only zero covectors. -/
theorem eq_zero_of_mem_microSupport_pushforward {i : X ⟶ TopCat.of E} (hi : IsClosedEmbedding i)
    (hi' : Function.Surjective i) {F : SheafDerived k X} (hF : HasBoundedStalks F) {W : Set E}
    (hW : IsOpen W) (h : ∀ n, IsLocallyConstantOn (i ⁻¹' W) ((homologyFunctor _ n).obj F))
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) E} (hqW : q.proj ∈ W)
    (hq : q ∈ microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hi).obj F)) : q.2 = 0 := by
  obtain ⟨n, hn⟩ := exists_mem_microSupport_homology
    (HasBoundedStalks.derivedClosedPushforward hi hF) hq
  exact eq_zero_of_mem_microSupport hW (isLocallyConstantOn_of_forall_exists fun x _ => ⟨_, i,
    ⟨hi.isEmbedding, hi'.range_eq ▸ isOpen_univ⟩, hi' x, (locallyConstant _ k).prop_of_iso
      ((pullback (ModuleCat.{u} k) (subspaceInclusion _)).mapIso
        (pullbackHomologyPushforwardIso hi F n).symm) (h n)⟩) hn hqW

end ComplementaryLemmas
