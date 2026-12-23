import Canon.Lemmas.ComplementaryLemmas.MicroSupport.Constructible
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.SingularSupport

/-!
# Singular support and closed subschemes

## Main results

* `ComplementaryLemmas.AffineScheme.singSupp_pushforward`: the singular support of a direct image from a
  closed subscheme is the inverse image of the singular support.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology MicrolocalSheaf DerivedCategory MvPolynomial
open AlgebraicGeometry (conormal EmbeddedSingularSupport)
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

section Composite

variable {k : Type u} [Field k] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The micro-support of a direct image in two steps. -/
theorem microSupport_pushforward_pushforward {i : X ⟶ Y} (hi : IsClosedEmbedding i)
    {j : Y ⟶ TopCat.of E} (hj : IsClosedEmbedding j) {l : X ⟶ TopCat.of E}
    (hl : IsClosedEmbedding l) (h : i ≫ j = l) (F : SheafDerived k X) :
    microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hj).obj
        ((derivedClosedPushforward k hi).obj F)) =
      microSupport 𝓘(ℝ, E) ((derivedClosedPushforward k hl).obj F) := by
  subst h
  have key (Ω : Opens (TopCat.of E)) (v : TopCat.of E) :
      SupportStalkVanishes Ω v ((derivedClosedPushforward k hj).obj
          ((derivedClosedPushforward k hi).obj F)) ↔
        SupportStalkVanishes Ω v ((derivedClosedPushforward k hl).obj F) := by
    by_cases hv : v ∈ Set.range (i ≫ j)
    · obtain ⟨x, rfl⟩ := hv
      rw [supportStalkVanishes_derivedClosedPushforward_iff hl Ω x F]
      exact (supportStalkVanishes_derivedClosedPushforward_iff hj Ω (i x) _).trans
        (supportStalkVanishes_derivedClosedPushforward_iff hi _ x F)
    · refine iff_of_true ?_ (supportStalkVanishes_derivedClosedPushforward_of_notMem hl Ω hv F)
      by_cases hj' : v ∈ Set.range j
      · obtain ⟨y, rfl⟩ := hj'
        exact (supportStalkVanishes_derivedClosedPushforward_iff hj Ω y _).2
          (supportStalkVanishes_derivedClosedPushforward_of_notMem hi _
            (fun ⟨x, hx⟩ => hv ⟨x, congrArg j hx⟩) F)
      · exact supportStalkVanishes_derivedClosedPushforward_of_notMem hj Ω hj' _
  exact Set.Subset.antisymm (microSupport_subset_of_imp fun Ω v => (key Ω v).2)
    (microSupport_subset_of_imp fun Ω v => (key Ω v).1)

end Composite

namespace AffineScheme

variable {σ : Type u} {I J : Ideal (MvPolynomial σ ℂ)}

/-- The complex points of a closed subscheme. -/
def pointInclusion (h : I ≤ J) : complexPoints J ⟶ complexPoints I :=
  TopCat.ofHom ⟨Set.inclusion (zeroLocus_anti_mono h), continuous_inclusion _⟩

theorem pointInclusion_comp (h : I ≤ J) :
    pointInclusion h ≫ pointMap I X = pointMap J X := rfl

/-- A closed subscheme has a closed set of complex points. -/
theorem isClosedEmbedding_pointInclusion (h : I ≤ J) : IsClosedEmbedding (pointInclusion h) :=
  (isClosed_zeroLocus I).isClosedEmbedding_subtypeVal.of_comp_iff.1
    (isClosed_zeroLocus J).isClosedEmbedding_subtypeVal

/-- The points of a closed subscheme among those of the scheme. -/
theorem mem_range_pointInclusion_iff (h : I ≤ J) (y : zeroLocus ℂ I) :
    y ∈ Set.range (pointInclusion h) ↔ y.1 ∈ zeroLocus ℂ J :=
  ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩

/-- The conormal spaces of a closed subscheme are larger. -/
theorem conormal_mono [Finite σ] (h : I ≤ J) (y : σ → ℂ) : conormal I y ≤ conormal J y :=
  Submodule.span_mono fun _ ⟨g, hg, e⟩ => ⟨g, h hg, e⟩

variable {e : Type u} [Field e]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} e) X)]

/-- The direct image of a constructible complex from a closed subscheme. -/
def pushforward (h : I ≤ J) (F : ConstructibleComplex.{w} J e) : ConstructibleComplex.{w} I e :=
  ⟨(derivedClosedPushforward e (isClosedEmbedding_pointInclusion h)).obj F.obj,
    IsAnalyticConstructible.derivedClosedPushforward (isClosedEmbedding_pointInclusion h) F.property
      (by
        rintro _ ⟨A, B, rfl⟩
        refine ⟨A ⊔ J, B, Set.ext fun y => ⟨?_, fun ⟨hy, hB⟩ => ?_⟩⟩
        · rintro ⟨z, ⟨hA, hB⟩, rfl⟩
          refine ⟨fun p hp => ?_, hB⟩
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
          rw [map_add]
          exact (congrArg₂ _ (hA a ha) (z.2 b hb)).trans (add_zero 0)
        · exact ⟨⟨y.1, zeroLocus_anti_mono le_sup_right hy⟩,
            ⟨zeroLocus_anti_mono le_sup_left hy, hB⟩, rfl⟩)
      ⟨⊥, J, Set.ext fun y => by
        rw [Set.mem_compl_iff, mem_range_pointInclusion_iff]
        exact (and_iff_right fun p hp => by rw [(Submodule.mem_bot _).1 hp, map_zero]).symm⟩⟩

variable [Finite σ]

/-- A covector of a scheme at a point of a closed subscheme lies in the singular support of a direct
image if the covector of the subscheme does. -/
theorem mkQ_mem_singSupp_pushforward_iff (h : I ≤ J) {F : ConstructibleComplex.{w} J e}
    (S : EmbeddedSingularSupport F) (S' : EmbeddedSingularSupport (pushforward h F))
    (y : zeroLocus ℂ I) (hy : y.1 ∈ zeroLocus ℂ J) (ξ : σ → ℂ) :
    (conormal I y.1).mkQ ξ ∈ S'.singSupp y ↔ (conormal J y.1).mkQ ξ ∈ S.singSupp ⟨y.1, hy⟩ := by
  have := Fintype.ofFinite σ
  refine (mkQ_mem_singSupp_iff S' y ξ).trans
    (Iff.trans ?_ (mkQ_mem_singSupp_iff S ⟨y.1, hy⟩ ξ).symm)
  rw [← microSupport_pushforward_pushforward (isClosedEmbedding_pointInclusion h)
    isAffineEmbedding_X.isClosedEmbedding _ (pointInclusion_comp h)]
  rfl

/-- The singular support of a direct image from a closed subscheme is the inverse image of the
singular support under the map on covectors. -/
theorem singSupp_pushforward (h : I ≤ J) {F : ConstructibleComplex.{w} J e}
    (S : EmbeddedSingularSupport F) (S' : EmbeddedSingularSupport (pushforward h F))
    (y : zeroLocus ℂ I) (hy : y.1 ∈ zeroLocus ℂ J) :
    S'.singSupp y = Submodule.factor (conormal_mono h y.1) ⁻¹' S.singSupp ⟨y.1, hy⟩ := by
  refine Set.ext fun η => ?_
  obtain ⟨ξ, rfl⟩ := (conormal I y.1).mkQ_surjective η
  rw [mkQ_mem_singSupp_pushforward_iff h S S' y hy, Set.mem_preimage, Submodule.factor_mk]

/-- It is empty outside of the closed subscheme. -/
theorem singSupp_pushforward_eq_empty (h : I ≤ J) {F : ConstructibleComplex.{w} J e}
    (S' : EmbeddedSingularSupport (pushforward h F)) {y : zeroLocus ℂ I}
    (hy : y.1 ∉ zeroLocus ℂ J) : S'.singSupp y = ∅ := by
  have := Fintype.ofFinite σ
  refine Set.eq_empty_of_forall_notMem fun η hη => hy ?_
  obtain ⟨ξ, rfl⟩ := (conormal I y.1).mkQ_surjective η
  rw [mkQ_mem_singSupp_iff] at hη
  have hF := microSupport_pushforward_pushforward (isClosedEmbedding_pointInclusion h)
    isAffineEmbedding_X.isClosedEmbedding isAffineEmbedding_X.isClosedEmbedding
      (pointInclusion_comp h) F.obj
  obtain ⟨z, hz⟩ := proj_mem_range_of_mem_microSupport_pushforward
    isAffineEmbedding_X.isClosedEmbedding (hF.subset hη)
  have hzy : z.1 = y.1 := by
    ext i
    simpa [pointMap] using congrFun hz i
  exact hzy ▸ z.2

end AffineScheme

end ComplementaryLemmas
