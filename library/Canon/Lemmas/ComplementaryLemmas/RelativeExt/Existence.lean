import Canon.Lemmas.ComplementaryLemmas.RelativeExt.DiscreteRep
import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.RepresentationTheory.Homological.GroupCohomology.Relative

/-!
# Relative Ext groups exist

For a topological group `G`, a normal subgroup `H` and a representation `M` of `G`, the relative Ext
groups of discrete modules are the right derived functors of `N ↦ Hom_H(M, N)`.

## Main definitions

* `ComplementaryLemmas.RelativeExt.relExt`
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.RelativeExt

/-- A sequence of representations is exact if and only if it is so on elements. -/
theorem exact_iff {k G : Type u} [CommRing k] [Group G] (S : ShortComplex (Rep.{u} k G)) :
    S.Exact ↔ Function.Exact S.f.hom S.g.hom :=
  (S.exact_map_iff_of_faithful (forget₂ (Rep.{u} k G) (ModuleCat k))).symm.trans
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A sequence of discrete modules, as a sequence in their category. -/
abbrev discreteShortComplex (S : ShortComplex (Rep.{u} k G)) (h₁ : S.X₁.IsDiscrete)
    (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) : ShortComplex (DiscreteRep k G) :=
  .mk (X₁ := ⟨S.X₁, h₁⟩) (X₂ := ⟨S.X₂, h₂⟩) (X₃ := ⟨S.X₃, h₃⟩) (ObjectProperty.homMk S.f)
    (ObjectProperty.homMk S.g) (ObjectProperty.hom_ext _ S.zero)

/-- A short exact sequence with discrete terms is exact in the category of discrete modules. -/
theorem shortExact_discreteShortComplex {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (h₁ : S.X₁.IsDiscrete) (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) :
    (discreteShortComplex S h₁ h₂ h₃).ShortExact where
  exact := (ShortComplex.exact_map_iff_of_faithful _ (discrete k G).ι).1 hS.exact
  mono_f := (discrete k G).ι.mono_of_mono_map hS.mono_f
  epi_g := (discrete k G).ι.epi_of_epi_map hS.epi_g

variable (H : Subgroup G) [H.Normal] (M : Rep.{u} k G)

instance : (Rep.smoothLinHomFunctor H M).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (Rep.smoothLinHomFunctor H M) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  let f : S.X₁.obj →ₗ[k] S.X₂.obj := S.f.hom.hom.toLinearMap
  have hf : Function.Injective f :=
    (Rep.mono_iff_injective S.f.hom).1 ((discrete k G).ι.map_mono S.f)
  refine ⟨(exact_iff _).2 <| .of_comp_of_mem_range (funext fun v ↦ congrArg (fun u ↦ u.hom v)
    (S.map (Rep.smoothLinHomFunctor H M)).zero) fun w hw ↦ ?_,
    (Rep.mono_iff_injective _).2 fun v w h ↦ ?_⟩
  · have hr (m : M) : w.1.1 m ∈ f.range :=
      ((exact_iff _).1 (hS.exact.map (discrete k G).ι) (w.1.1 m)).1
        (LinearMap.congr_fun (congrArg (fun u ↦ u.1.1) hw) m)
    let v : M →ₗ[k] S.X₁.obj :=
      (LinearEquiv.ofInjective f hf).symm ∘ₗ w.1.1.codRestrict f.range hr
    have hv (m : M) : f (v m) = w.1.1 m := LinearEquiv.ofInjective_symm_apply f (h := hf) _
    have key (g : G) (hg : (M.ρ.linHom S.X₂.obj.ρ) g w.1.1 = w.1.1) :
        (M.ρ.linHom S.X₁.obj.ρ) g v = v := LinearMap.ext fun m ↦ hf <|
      (Rep.hom_comm_apply S.f.hom g _).trans <| (congrArg (S.X₂.obj.ρ g) (hv _)).trans <|
        (LinearMap.congr_fun hg m).trans (hv m).symm
    exact ⟨⟨⟨v, fun h ↦ key h (w.1.2 h)⟩, w.2.imp fun U hU g hg ↦ key g (hU g hg)⟩,
      Subtype.ext (Subtype.ext (LinearMap.ext hv))⟩
  · exact Subtype.ext (Subtype.ext (LinearMap.ext fun m ↦
      hf (LinearMap.congr_fun (congrArg (fun u ↦ u.1.1) h) m)))

variable {H M}

/-- Relative Ext groups from a cohomological functor that vanishes on injective objects. -/
def ofCohomologicalFunctor (T : CohomologicalFunctor (DiscreteRep k G) (Rep.{u} k (G ⧸ H)))
    (hT : T.IsEffaceable) (e : T.functor 0 ≅ Rep.smoothLinHomFunctor H M) : Rep.RelExt H M where
  ext := T.functor
  iso₀ := e
  isZero_of_injective r I _ := hT r I
  δ hS h₁ h₂ h₃ r := T.δ (shortExact_discreteShortComplex hS h₁ h₂ h₃) r
  δ_naturality hS hS' u h₁ h₂ h₃ h₁' h₂' h₃' r := T.δ_naturality
    (shortExact_discreteShortComplex hS h₁ h₂ h₃) (shortExact_discreteShortComplex hS' h₁' h₂' h₃')
    { τ₁ := ObjectProperty.homMk u.τ₁
      τ₂ := ObjectProperty.homMk u.τ₂
      τ₃ := ObjectProperty.homMk u.τ₃
      comm₁₂ := ObjectProperty.hom_ext _ u.comm₁₂
      comm₂₃ := ObjectProperty.hom_ext _ u.comm₂₃ } r
  mono₀ {S} hS h₁ h₂ := (injective_iff_map_eq_zero _).1 <| (Rep.mono_iff_injective _).1 <|
    T.mono_map <| shortExact_discreteShortComplex hS h₁ h₂ <|
      have := hS.epi_g
      (discrete k G).prop_of_epi S.g h₂
  exact₂ hS h₁ h₂ h₃ r := (exact_iff _).1
    (T.exact₂ (shortExact_discreteShortComplex hS h₁ h₂ h₃) r)
  exact₃ hS h₁ h₂ h₃ r := (exact_iff _).1
    (T.exact₃ (shortExact_discreteShortComplex hS h₁ h₂ h₃) r)
  exact₁ hS h₁ h₂ h₃ r := (exact_iff _).1
    (T.exact₁ (shortExact_discreteShortComplex hS h₁ h₂ h₃) r)

variable (H M)

/-- The relative Ext groups, as right derived functors of equivariant homomorphisms. -/
def relExt : Rep.RelExt H M :=
  ofCohomologicalFunctor _ (CohomologicalFunctor.isEffaceable_rightDerived _)
    (CohomologicalFunctor.rightDerivedZeroIso (Rep.smoothLinHomFunctor H M))

end ComplementaryLemmas.RelativeExt
