/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Bordism.Basic
import Canon.KTheory.CliffordTwisting
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Manifold.SmoothFormTopology
import Mathlib.Data.Real.Basic

/-!
# Families of bordisms and their fibrewise real cohomology

A family of bordisms over a space `S`, from a bundle `Y₀` to a bundle `Y₁` of closed oriented
`m`-manifolds, is a bundle of oriented bordisms: over small open sets it is the product with a
fixed bordism, and the changes of trivialisation are orientation-preserving diffeomorphisms which
respect the two ends and depend continuously on the point of `S`, with all their derivatives.

## Main definitions

* `BordismB.EndsDiffeo W W'`: an orientation-preserving diffeomorphism of bordisms together with
  those it induces on the incoming and on the outgoing ends.
* `BordismB.BordismFamily S m`: a family of bordisms over `S`.
* `BordismB.BordismFamily.IsCohomologyFlat`: the real cohomology of the fibres forms a flat
  vector bundle of finite rank.
* `BordismB.BordismFamily.evenAtlas`, `oddAtlas`: this flat bundle, split by parity of the degree,
  for a family of surfaces.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open AlgebraicTopology

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- A diffeomorphism of bordisms with moving ends: orientation-preserving diffeomorphisms of
the two bordisms, of their incoming and of their outgoing ends, which agree on the boundary.
These are the trivialisations of a family of bordisms, whose ends move with the point of the base.
The diffeomorphisms relative to the boundary, by which two bordisms with the same ends are
identified (`BordismB.Equiv`), give the case where the maps of the ends are the identities.

See more: standard textbooks
Convention: the maps of the ends are part of the data, as in the isomorphisms of bundles of bordisms, and are not held to be identities; the collars of `BordismB` enter only by their boundary points, which identify the ends with the boundary. -/
structure EndsDiffeo (W : BordismB M N) (W' : BordismB M' N') where
  /-- The diffeomorphism of the bordisms. -/
  toDiffeo : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier
  /-- The diffeomorphism of the incoming ends. -/
  inEnd : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier
  /-- The diffeomorphism of the outgoing ends. -/
  outEnd : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier
  preserves_toDiffeo : W.orientation.Preserves W'.orientation toDiffeo
  preserves_inEnd : M.orientation.Preserves M'.orientation inEnd
  preserves_outEnd : N.orientation.Preserves N'.orientation outEnd
  map_inCollar : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 = 0 →
    toDiffeo (W.inCollar p) = W'.inCollar (p.1, inEnd p.2)
  map_outCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 = 0 →
    toDiffeo (W.outCollar p) = W'.outCollar (p.1, outEnd p.2)

/-- A **family of bordisms** over a space `S`: over every point a closed oriented `m`-manifold
`Y₀ s`, another one `Y₁ s` and a bordism `fiber s` from the first to the second; and over the
sets of an open cover trivialisations by a fixed bordism, whose changes are diffeomorphisms that
depend continuously on the point, with all their derivatives.  It restricts to the bundles `Y₀` and
`Y₁` of closed oriented manifolds over `S`, with the trivialisations of the ends.

See more: standard textbooks
Convention: a fibre bundle is given by its fibres and an atlas of trivialisations; the changes of trivialisation are continuous in the smooth topology of diffeomorphisms, which is tested on smooth functions; the collars of `BordismB` play no role beyond their boundary points; the dimension `m` of the ends is any natural number, `1` on the page. -/
structure BordismFamily (S : Type) [TopologicalSpace S] (m : ℕ) where
  /-- The incoming end over a point. -/
  Y₀ : S → ClosedOrientedManifold m
  /-- The outgoing end over a point. -/
  Y₁ : S → ClosedOrientedManifold m
  /-- The bordism over a point. -/
  fiber : ∀ s, BordismB (Y₀ s) (Y₁ s)
  /-- The indices of the local trivialisations. -/
  Chart : Type
  /-- The open set over which a chart trivialises. -/
  dom : Chart → Set S
  isOpen_dom : ∀ c, IsOpen (dom c)
  exists_mem_dom : ∀ s, ∃ c, s ∈ dom c
  /-- The incoming end of the model of a chart. -/
  modelIn : Chart → ClosedOrientedManifold m
  /-- The outgoing end of the model of a chart. -/
  modelOut : Chart → ClosedOrientedManifold m
  /-- The model bordism of a chart. -/
  model : ∀ c, BordismB (modelIn c) (modelOut c)
  /-- The trivialisation over the domain of a chart. -/
  triv : ∀ c, ∀ s ∈ dom c, EndsDiffeo (fiber s) (model c)
  continuous_transition : ∀ c c', Continuous fun p : ↥(dom c ∩ dom c') × (model c).carrier =>
    (triv c' p.1.1 p.1.2.2).toDiffeo ((triv c p.1.1 p.1.2.1).toDiffeo.symm p.2)
  /-- The change of trivialisation pulls a smooth function back to one that depends continuously on
  the point in the smooth topology. -/
  continuous_comp_transition : ∀ c c' (f : (model c').carrier → ℝ),
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
      Continuous[inferInstance, Manifold.smoothFormTopology (𝓡∂ (m + 1)) (model c).carrier ℝ 0]
        fun s : ↥(dom c ∩ dom c') => Manifold.functionForm (𝓡∂ (m + 1)) fun x =>
          f ((triv c' s.1 s.2.2).toDiffeo ((triv c s.1 s.2.1).toDiffeo.symm x))

namespace BordismFamily

variable {S : Type} [TopologicalSpace S] (F : BordismFamily S m)

/-- The change of trivialisation from `c` to `c'` at a point of both domains, as a continuous
map of the models. -/
def transition (c c' : F.Chart) (s : ↥(F.dom c ∩ F.dom c')) :
    C((F.model c).carrier, (F.model c').carrier) :=
  ⟨fun x => (F.triv c' s.1 s.2.2).toDiffeo ((F.triv c s.1 s.2.1).toDiffeo.symm x),
    (F.triv c' s.1 s.2.2).toDiffeo.continuous.comp (F.triv c s.1 s.2.1).toDiffeo.symm.continuous⟩

/-- The real cohomology of the fibres forms a flat vector bundle: it has finite rank in each
degree, and the maps on cohomology induced by the changes of trivialisation are locally constant,
so that they are locally constant changes of frames of the bundle. -/
def IsCohomologyFlat : Prop :=
  (∀ (c : F.Chart) (q : ℕ),
      Module.Finite ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ q)) ∧
    ∀ (c c' : F.Chart) (q : ℕ) (x : singularCohomologyB ℝ (F.model c').carrier ℝ q),
      IsLocallyConstant fun s : ↥(F.dom c ∩ F.dom c') =>
        singularCohomologyB.map ℝ ℝ q (F.transition c c' s) x

variable {F} in
/-- When the fibrewise cohomology is flat, each degree has finite rank. -/
theorem IsCohomologyFlat.finite (h : F.IsCohomologyFlat) (c : F.Chart) (q : ℕ) :
    Module.Finite ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ q) :=
  h.1 c q

variable {F} in
/-- When the fibrewise cohomology is flat, the changes of trivialisation act on it by locally
constant maps. -/
theorem IsCohomologyFlat.isLocallyConstant (h : F.IsCohomologyFlat) (c c' : F.Chart) (q : ℕ)
    (x : singularCohomologyB ℝ (F.model c').carrier ℝ q) :
    IsLocallyConstant fun s : ↥(F.dom c ∩ F.dom c') =>
      singularCohomologyB.map ℝ ℝ q (F.transition c c' s) x :=
  h.2 c c' q x

/-- The trivialisation of a chart, on cohomology of degree `q`. -/
def cohomologyEquiv (q : ℕ) (c : F.Chart) (s : S) (hs : s ∈ F.dom c) :
    singularCohomologyB ℝ (F.model c).carrier ℝ q ≃ₗ[ℝ]
      singularCohomologyB ℝ (F.fiber s).carrier ℝ q :=
  LinearEquiv.ofLinearMap
    (singularCohomologyB.map ℝ ℝ q
      ⟨(F.triv c s hs).toDiffeo, (F.triv c s hs).toDiffeo.continuous⟩)
    (singularCohomologyB.map ℝ ℝ q
      ⟨(F.triv c s hs).toDiffeo.symm, (F.triv c s hs).toDiffeo.symm.continuous⟩)
    (by
      rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id]
      exact congrArg _ (ContinuousMap.ext fun x => (F.triv c s hs).toDiffeo.symm_apply_apply x))
    (by
      rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id]
      exact congrArg _ (ContinuousMap.ext fun x => (F.triv c s hs).toDiffeo.apply_symm_apply x))

theorem cohomologyEquiv_symm_apply (q : ℕ) (c c' : F.Chart) (s : ↥(F.dom c ∩ F.dom c'))
    (x : singularCohomologyB ℝ (F.model c).carrier ℝ q) :
    (F.cohomologyEquiv q c' s.1 s.2.2).symm (F.cohomologyEquiv q c s.1 s.2.1 x) =
      singularCohomologyB.map ℝ ℝ q (F.transition c' c ⟨s.1, s.2.2, s.2.1⟩) x :=
  (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ q
    ⟨(F.triv c s.1 s.2.1).toDiffeo, (F.triv c s.1 s.2.1).toDiffeo.continuous⟩
    ⟨(F.triv c' s.1 s.2.2).toDiffeo.symm, (F.triv c' s.1 s.2.2).toDiffeo.symm.continuous⟩) x).symm

section Surfaces

variable (F : BordismFamily S 1)

/-- The even cohomology `H⁰ ⊕ H²` of the fibre over a point, for a family of surfaces. -/
abbrev evenCohomology (s : S) : Type :=
  singularCohomologyB ℝ (F.fiber s).carrier ℝ 0 × singularCohomologyB ℝ (F.fiber s).carrier ℝ 2

/-- The odd cohomology `H¹` of the fibre over a point, for a family of surfaces. -/
abbrev oddCohomology (s : S) : Type :=
  singularCohomologyB ℝ (F.fiber s).carrier ℝ 1

variable {F} (h : F.IsCohomologyFlat)

include h in
theorem finite_even (c : F.Chart) : Module.Finite ℝ
    (singularCohomologyB ℝ (F.model c).carrier ℝ 0 ×
      singularCohomologyB ℝ (F.model c).carrier ℝ 2) := by
  have := h.finite c 0
  have := h.finite c 2
  infer_instance

/-- The flat bundle of the even cohomology of the fibres: the frame of a chart comes from a
basis of the cohomology of its model. -/
def evenAtlas : KTheory.LinearAtlas F.evenCohomology where
  Chart := F.Chart
  dom := F.dom
  isOpen_dom := F.isOpen_dom
  exists_mem_dom := F.exists_mem_dom
  rank c := Module.finrank ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ 0 ×
    singularCohomologyB ℝ (F.model c).carrier ℝ 2)
  frame c s hs :=
    haveI := finite_even h c
    (Module.finBasis ℝ _).equivFun.symm.trans
      ((F.cohomologyEquiv 0 c s hs).prodCongr (F.cohomologyEquiv 2 c s hs))
  continuous_transition c c' v := by
    have := finite_even h c
    have := finite_even h c'
    let x := (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ 0 ×
      singularCohomologyB ℝ (F.model c).carrier ℝ 2)).equivFun.symm v
    let sw : ↥(F.dom c ∩ F.dom c') → ↥(F.dom c' ∩ F.dom c) := fun s => ⟨s.1, s.2.2, s.2.1⟩
    have hsw : Continuous sw := continuous_subtype_val.subtype_mk _
    have := (((h.isLocallyConstant c' c 0 x.1).comp_continuous hsw).prodMk
      ((h.isLocallyConstant c' c 2 x.2).comp_continuous hsw)).comp
        (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c').carrier ℝ 0 ×
          singularCohomologyB ℝ (F.model c').carrier ℝ 2)).equivFun
    refine this.continuous.congr fun s => ?_
    simp only [Function.comp_apply, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      cohomologyEquiv_symm_apply]
    rfl

/-- The flat bundle of the odd cohomology of the fibres. -/
def oddAtlas : KTheory.LinearAtlas F.oddCohomology where
  Chart := F.Chart
  dom := F.dom
  isOpen_dom := F.isOpen_dom
  exists_mem_dom := F.exists_mem_dom
  rank c := Module.finrank ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ 1)
  frame c s hs :=
    haveI := h.finite c 1
    (Module.finBasis ℝ _).equivFun.symm.trans (F.cohomologyEquiv 1 c s hs)
  continuous_transition c c' v := by
    have := h.finite c 1
    have := h.finite c' 1
    let x := (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ 1)).equivFun.symm v
    let sw : ↥(F.dom c ∩ F.dom c') → ↥(F.dom c' ∩ F.dom c) := fun s => ⟨s.1, s.2.2, s.2.1⟩
    have hsw : Continuous sw := continuous_subtype_val.subtype_mk _
    have := ((h.isLocallyConstant c' c 1 x).comp_continuous hsw).comp
      (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c').carrier ℝ 1)).equivFun
    refine this.continuous.congr fun s => ?_
    simp only [Function.comp_apply, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, cohomologyEquiv_symm_apply]
    rfl

end Surfaces

end BordismFamily

end BordismB

end
