/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.TwistedMaps
import Canon.Lemmas.KTheory.FHT.ThomRank

/-!
# The Thom homomorphism and push-forwards along zero sections

For spinors of a representation `V` of a compact group, the exterior product with the Thom class
is a homomorphism from the twisted `K`-group of `Y` to that of `Y × V`.  Followed by the
push-forward along an open embedding `Y × V → Z` it is the push-forward along the zero section,
once the twisting of `Y` has been identified with that of `Z` along the embedding.

## Main definitions

* `KTheory.CompactOperatorBundle.thomHom`: the Thom homomorphism.
* `KTheory.CompactOperatorBundle.tubularPushforward`: the push-forward along the zero section of
  a trivialised tubular neighbourhood.
-/

noncomputable section

open Topology

namespace KTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  {q : V → ℝ}

/-- The Thom class of a representation, as an element of the group with compact supports. -/
def SpinorModule.compactThomClass (S : SpinorModule G V q) : (trivialTwisting G V ℂ).twistedK :=
  ⟨S.thomClass, S.augmentation_thomClass_eq_zero⟩

namespace CompactOperatorBundle

variable {X Y H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P)

/-- The **Thom homomorphism** `K^τ_G(Y) → K^τ_G(Y × V)` of spinors `S` of the representation `V`:
the exterior product with the Thom class of `S`, for the pull-backs of a twisting `τ` along a map
`f` from `Y`.  It is an isomorphism for every compact group and every twisting, the Thom isomorphism
(`KTheory.CompactOperatorBundle.thomHom_bijective`).

See more: standard textbooks
Convention: the Thom class is multiplied from the right, as the coordinates of `V` come last. -/
def thomHom (f : EquivariantMap G Y X) (S : SpinorModule G V q) :
    (τ.pullback f).twistedK →+ (τ.pullback (compFst (V := V) f)).twistedK :=
  ((τ.scalarPairing f).exteriorProduct IsHomeomorph.id).flip S.compactThomClass

variable {Z H' Q : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H' Q}

/-- The **push-forward along the zero section of a trivialised tubular neighbourhood**
`K^σ_G(Y) → K^τ_G(Z)`: the exterior product with the Thom class of spinors `S` of `V`, followed by
the extension by zero along the open embedding `j` of `Y × V` in `Z`.  The product is formed
through `κ`, an identification of the twisting `σ` of `Y`, pulled back to `Y × V`, with the
pull-back of `τ` along `j`.  Isotopic neighbourhoods give the same push-forward
(`KTheory.CompactOperatorBundle.tubularPushforward_eq_of_isotopy`).

See more: standard textbooks
Convention: an identification of twistings is a pairing of `σ` with the trivial twisting of `V`; it is an argument, as two of them differ by a line bundle on `Y`; the normal bundle is the product with the representation `V`. -/
def tubularPushforward (b : EquivariantMap G Z X) (j : EquivariantMap G (Y × V) Z)
    (hj : IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) : σ.twistedK →+ (τ.pullback b).twistedK :=
  (τ.twistedPushOpen _ b j (fun _ => rfl) hj).comp
    ((κ.exteriorProduct IsHomeomorph.id).flip S.compactThomClass)

end CompactOperatorBundle

end KTheory
