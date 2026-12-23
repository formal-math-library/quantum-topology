import Canon.Lemmas.ComplementaryLemmas.SingularSupport.SupportStalk

/-!
# The micro-support and the support

## Main results

* `ComplementaryLemmas.zero_mem_microSupport_pushforward_iff`: the zero covectors in the micro-support of a
  direct image form the support.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology MicrolocalSheaf DerivedCategory
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}

section Embedding

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {i : X ⟶ TopCat.of E} (hi : IsClosedEmbedding i)

/-- The points under the covectors in the micro-support lie in the support. -/
theorem mem_closure_of_mem_microSupport_pushforward {x : X} {ξ : E →L[ℝ] ℝ}
    (hq : (⟨i x, ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, E) E) ∈
      microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hi).obj F)) :
    x ∈ closure {z | ∃ n, ¬ IsZero ((moduleStalk k z).obj ((homologyFunctor _ n).obj F))} := by
  by_contra hc
  obtain ⟨V, hV, hVW⟩ := hi.isInducing.isOpen_iff.1 isClosed_closure.isOpen_compl
  have hproj : Continuous (Bundle.TotalSpace.proj : Manifold.CotangentBundle 𝓘(ℝ, E) E → E) :=
    FiberBundle.continuous_proj _ _
  obtain ⟨y, φ, O, hφ, -, -, hyU, hnot⟩ := hq _ ((hV.preimage hproj).mem_nhds
    (show i x ∈ V from hVW.superset hc))
  by_cases hy : y ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hy
    refine hnot ((supportStalkVanishes_derivedClosedPushforward_iff hi _ z F).2
      (supportStalkVanishes_of_isZero_stalk (U := ⟨_, isClosed_closure.isOpen_compl⟩)
        (fun v hv n => ?_) (show z ∈ _ from hVW.subset hyU) _))
    by_contra h
    exact hv (subset_closure ⟨n, h⟩)
  · exact hnot (supportStalkVanishes_derivedClosedPushforward_of_notMem hi _ hy F)

/-- The zero covectors in the micro-support form the support. -/
theorem zero_mem_microSupport_pushforward_iff (x : X) :
    (⟨i x, 0⟩ : Manifold.CotangentBundle 𝓘(ℝ, E) E) ∈
        microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hi).obj F) ↔
      x ∈ closure {z | ∃ n, ¬ IsZero ((moduleStalk k z).obj ((homologyFunctor _ n).obj F))} := by
  refine ⟨mem_closure_of_mem_microSupport_pushforward hi, fun hx U hU => ?_⟩
  have hc : Continuous fun z : X => (modelCovectorHomeomorph E).symm (i z, 0) :=
    (modelCovectorHomeomorph E).symm.continuous.comp (hi.continuous.prodMk continuous_const)
  obtain ⟨z, hz, n, hn⟩ := mem_closure_iff_nhds.1 hx _ (hc.continuousAt.preimage_mem_nhds hU)
  refine ⟨i z, fun _ => 0, ⊤, contMDiffOn_const, trivial, rfl, ?_, fun h => hn ?_⟩
  · rw [mfderiv_const]
    exact hz
  · refine (supportStalkVanishes_bot_iff F z).1 ?_ n
    convert (supportStalkVanishes_derivedClosedPushforward_iff hi _ z F).1 h using 1
    exact (Opens.ext (Set.eq_empty_of_forall_notMem fun v hv => lt_irrefl (0 : ℝ) hv.2)).symm

end Embedding

end ComplementaryLemmas
