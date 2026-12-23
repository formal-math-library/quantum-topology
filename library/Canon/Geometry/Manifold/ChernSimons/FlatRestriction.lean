import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The restriction map between moduli of flat connections

A flat connection with structure group `G` on a space `M` is recorded by its parallel transport:
every homotopy class of paths from `x` to `y` gives an element of `G`, and a path followed by
another gives the product of their transports. This is a functor from the fundamental groupoid of
`M` to the group `G`, seen as a category with one object. A gauge transformation is a function
`c : M → G`; it changes the transport along a path from `x` to `y` into its product with `c y` on
the left and `(c x)⁻¹` on the right. The moduli space of flat connections is the set of transports
up to gauge transformations, a continuous map `f : S → M` pulls a transport on `M` back to the
paths of `S`, and the restriction map of a manifold `M` with boundary is the pull-back along the
inclusion of the boundary `∂M`.

No base point is chosen and no space is asked to be connected: on a connected space with a base
point the moduli space is the set of homomorphisms from the fundamental group to `G` up to
conjugation, and the pull-back is composition with the homomorphism induced by `f`.

## Main definitions

* `ChernSimons.FlatModuli M G`: flat `G`-connections on `M` up to gauge transformations.
* `ChernSimons.FlatModuli.pullback f`: the pull-back along a continuous map `f : S → M`.
* `ChernSimons.FlatModuli.restriction I`: the restriction map from a manifold `M` with boundary,
  modelled on `I`, to its boundary.
-/

open CategoryTheory

universe u v w

namespace ChernSimons

variable (M : Type u) [TopologicalSpace M] (G : Type v) [Group G]

/-- Gauge equivalence of two parallel transports `ρ` and `σ` on `M` with values in `G`: there is a
function `c : M → G` such that the transport of `σ` along every class `γ` of paths from `x` to
`y` is `c y * ρ γ * (c x)⁻¹`. These are the natural isomorphisms between the two functors. -/
def IsGaugeEquivalent (ρ σ : FundamentalGroupoid M ⥤ SingleObj G) : Prop :=
  ∃ c : M → G, ∀ (x y : FundamentalGroupoid M) (γ : x ⟶ y),
    (σ.map γ : G) = c y.as * (ρ.map γ : G) * (c x.as)⁻¹

variable {M G} in
theorem IsGaugeEquivalent.refl (ρ : FundamentalGroupoid M ⥤ SingleObj G) :
    IsGaugeEquivalent M G ρ ρ :=
  ⟨fun _ => 1, fun _ _ γ => by rw [one_mul, inv_one, mul_one]⟩

variable {M G} in
theorem IsGaugeEquivalent.symm {ρ σ : FundamentalGroupoid M ⥤ SingleObj G}
    (h : IsGaugeEquivalent M G ρ σ) : IsGaugeEquivalent M G σ ρ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => (c x)⁻¹, fun x y γ => ?_⟩
  show (ρ.map γ : G) = (c y.as)⁻¹ * (σ.map γ : G) * (c x.as)⁻¹⁻¹
  rw [hc x y γ, inv_inv]
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

variable {M G} in
theorem IsGaugeEquivalent.trans {ρ σ τ : FundamentalGroupoid M ⥤ SingleObj G}
    (h : IsGaugeEquivalent M G ρ σ) (h' : IsGaugeEquivalent M G σ τ) :
    IsGaugeEquivalent M G ρ τ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨fun x => d x * c x, fun x y γ => ?_⟩
  show (τ.map γ : G) = d y.as * c y.as * (ρ.map γ : G) * (d x.as * c x.as)⁻¹
  rw [hd x y γ, hc x y γ, mul_inv_rev]
  simp only [mul_assoc]

variable {M G} in
/-- A gauge transformation `c` of `M` restricts along a continuous map `f : S → M` to the gauge
transformation `c ∘ f` of `S`: gauge equivalent transports have gauge equivalent restrictions. -/
theorem IsGaugeEquivalent.comp_map {S : Type w} [TopologicalSpace S] (f : C(S, M))
    {ρ σ : FundamentalGroupoid M ⥤ SingleObj G} (h : IsGaugeEquivalent M G ρ σ) :
    IsGaugeEquivalent S G (FundamentalGroupoid.map f ⋙ ρ) (FundamentalGroupoid.map f ⋙ σ) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun s => c (f s), fun _ _ γ => hc _ _ ((FundamentalGroupoid.map f).map γ)⟩

/-- Gauge equivalence of parallel transports on `M` with values in `G`, as an equivalence
relation. -/
def gaugeSetoid : Setoid (FundamentalGroupoid M ⥤ SingleObj G) where
  r := IsGaugeEquivalent M G
  iseqv := ⟨IsGaugeEquivalent.refl, IsGaugeEquivalent.symm, IsGaugeEquivalent.trans⟩

/-- The moduli space of flat `G`-connections on a space `M`: the parallel transports on `M` with
values in `G`, that is, the functors from the fundamental groupoid of `M` to the group `G` seen
as a category with one object, up to gauge equivalence. -/
def FlatModuli : Type max u v :=
  Quotient (gaugeSetoid M G)

variable {M G}

namespace FlatModuli

/-- The gauge class of a parallel transport. -/
def mk (ρ : FundamentalGroupoid M ⥤ SingleObj G) : FlatModuli M G :=
  Quotient.mk (gaugeSetoid M G) ρ

/-- The pull-back of flat `G`-connections along a continuous map `f : S → M`: the gauge class of
a parallel transport `ρ` on `M` goes to the gauge class of the transport on `S` that carries a
path of `S` by the transport of `ρ` along its image under `f`. A gauge transformation `c` of `M`
pulls back to the gauge transformation `c ∘ f` of `S`, so the class of the pull-back depends only
on the class of `ρ`. -/
noncomputable def pullback {S : Type w} [TopologicalSpace S] (f : C(S, M)) :
    FlatModuli M G → FlatModuli S G :=
  Quotient.map (fun ρ => FundamentalGroupoid.map f ⋙ ρ) fun _ _ h => h.comp_map f

/-- The **restriction map** `r : L → P` of a manifold `M` with boundary, modelled on `I`: from the
moduli space `L` of flat `G`-connections on `M` to the moduli space `P` of flat `G`-connections
on the boundary `∂M` of `M`, a subspace of `M`. The gauge class of a flat connection on `M` goes
to the gauge class of its restriction to `∂M`, the pull-back along the inclusion of the boundary:
a path of the boundary is carried by the parallel transport along it in `M`, and a gauge
transformation of `M` restricts to one of `∂M`.

The source takes for `M` a compact 3-manifold; neither the dimension nor compactness enters the
definition, which is the same for every manifold with boundary.

See more: gukov-a-polynomial p.12
See more: sikora-character-varieties p.26
Convention: a flat connection is taken through its parallel transport, a functor from the fundamental groupoid to `G` as a one-object category, so the transport along a path followed by a second path is the transport of the second times that of the first; gauge transformations are all functions to `G`. The manifold is a space with charts in the model space of any real model with corners `I`, of any dimension, compact or not, and its boundary is Mathlib's `I.boundary M`. -/
noncomputable def restriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] :
    FlatModuli M G → FlatModuli (I.boundary M) G :=
  pullback ⟨Subtype.val, continuous_subtype_val⟩

end FlatModuli

end ChernSimons
