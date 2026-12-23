/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.KTheory.TwistedPairing.MoritaEquivalence.Isomorphism
import Canon.Lemmas.KTheory.CompactThom.TwistedThom

/-!
# Push-forward along a `K`-oriented map

A `K`-orientation of an equivariant map `f : X → Y` embeds `X` over `f` in the product of `Y` with a
representation, with a `K`-oriented normal bundle.  The push-forward in twisted `K`-theory is the
Thom homomorphism of the normal bundle, followed by the extension by zero from a tubular
neighbourhood and by the inverse of the Thom isomorphism of the representation.

## Main definitions

* `KTheory.KOrientation f a b`: `K`-orientations of an equivariant map.
* `KTheory.KOrientation.pushforward`: the push-forward.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

/-- A **`K`-orientation** of an equivariant map `f : X → Y` from a compact space, for classes of
degree `-a` on `X` and of degree `-b` on `Y`.  It consists of an embedding of `X`, over `f`, in the
product of `Y × ℝᵇ` with a representation with spinors, and of a `K`-oriented vector bundle over `X`
whose sum with `ℝᵃ` is the normal bundle: its total space, times `ℝᵃ`, is embedded as an open
tubular neighbourhood.

See more: standard textbooks
Convention: a `K`-oriented normally non-singular map of Emerson and Meyer: the embedding and the tubular neighbourhood belong to the orientation; bundle and representation have even rank, the parity of the relative dimension being that of `a - b`. -/
structure KOrientation {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G X Y)
    (a b : ℕ) where
  /-- The normal bundle, without the summand `ℝᵃ`. -/
  normal : KOrientedBundle G X
  /-- The representation. -/
  Thickening : Type
  /-- Addition of vectors. -/
  [addCommGroup : AddCommGroup Thickening]
  /-- Multiplication by real numbers. -/
  [module : Module ℝ Thickening]
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace Thickening]
  /-- The topology is that of `ℝⁿ`. -/
  [t2Space : T2Space Thickening]
  /-- The action of the group. -/
  [mulAction : MulAction G Thickening]
  /-- It is continuous. -/
  [continuousSMul : ContinuousSMul G Thickening]
  /-- The square length. -/
  form : Thickening → ℝ
  /-- The spinors of the representation. -/
  spinors : SpinorModule G Thickening form
  /-- The tubular neighbourhood. -/
  tube : EquivariantMap G (Suspended G normal.Total a) (Suspended G Y b × Thickening)
  /-- It is an open embedding. -/
  isOpenEmbedding_tube : IsOpenEmbedding tube.1
  /-- On the zero section it lies over `f`. -/
  tube_zeroAt : ∀ x, (tube.1 (normal.zeroAt x, .mk 0)).1.1 = f.1 x

namespace KOrientation

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] {f : EquivariantMap G X Y}
  {a b : ℕ} (O : KOrientation f a b)

instance : AddCommGroup O.Thickening := O.addCommGroup

instance : Module ℝ O.Thickening := O.module

instance : TopologicalSpace O.Thickening := O.topologicalSpace

instance : T2Space O.Thickening := O.t2Space

instance : MulAction G O.Thickening := O.mulAction

instance : ContinuousSMul G O.Thickening := O.continuousSMul

/-- The map from the tubular neighbourhood to `Y`. -/
def tubeToBase : EquivariantMap G (Suspended G O.normal.Total a) Y :=
  ⟨⟨fun v => (O.tube.1 v).1.1, continuous_fst.comp (continuous_fst.comp O.tube.1.continuous)⟩,
    fun g v => congrArg (fun z => z.1.1) (O.tube.2 g v)⟩

variable [ContinuousSMul G Y] [T2Space Y] {H₁ P₁ H₂ P₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  (σ : CompactOperatorBundle G X H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂)

/-- The inverse of the Thom isomorphism of the representation. -/
def thomInverse : (τ.pullback (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))).twistedK →+
    τ.TwistedKDegree b :=
  (τ.thomEquiv (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
    O.spinors).symm.toAddMonoidHom

/-- The **push-forward** `f_* : K^{σ-a}(X) → K^{τ-b}(Y)` in twisted equivariant `K`-theory along a
`K`-oriented map `f : X → Y`: the Thom homomorphism of the normal bundle, followed by the extension
by zero from the tubular neighbourhood and by the inverse of the Thom isomorphism of the
representation.  The twistings `σ` of `X` and `τ` of `Y` are identified on the tubular neighbourhood
by a Morita equivalence `θ`.

See more: standard textbooks
Convention: `f` is `K`-oriented, so the twisting of the relative tangent bundle is trivial; an identification `θ` on the tubular neighbourhood is one of `σ` with the pull-back of `τ` along `f`, as `X` is a deformation retract. -/
def pushforward (θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)) :
    σ.TwistedKDegree a →+ τ.TwistedKDegree b :=
  (O.thomInverse τ).comp <|
    (τ.twistedPushOpen O.tubeToBase (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube (fun _ => rfl)
      O.isOpenEmbedding_tube).comp <|
      θ.equiv.toAddMonoidHom.comp (O.normal.thomHom a σ)

end KOrientation

end KTheory

