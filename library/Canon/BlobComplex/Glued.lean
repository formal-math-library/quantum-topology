/-
The blob complex with blobs that may be glued to themselves.
-/
import Canon.BlobComplex.BlobComplex

/-!
# The blob complex of glued blobs

Gluing a manifold to itself can glue a blob to itself.  In this complex a blob is the image of a
ball component of some stage of a gluing decomposition, remembered with its parametrisations;
otherwise it is built like the blob complex on embedded blobs, which it contains.  On a ball
its cycles of positive degree bound; on the circle two cuts of the whole circle carry a cycle that
does not, which one summand for each subset would lose.

The source takes vector spaces, so coefficients in a field.  Other commutative rings are allowed as
a default outside the source, where a diagram can have more fields than the sums of products of
local relations.

## Main definitions

* `BlobComplex.SystemOfFields.LocalRelations.gluedBlobLabels U M c B`: the fields of the diagrams
  on a configuration of glued blobs.
* `BlobComplex.SystemOfFields.LocalRelations.gluedBlobComplex U M c`: the blob complex.
-/

open Set CategoryTheory

universe w

noncomputable section

namespace BlobComplex.SystemOfFields.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The fields of the blob diagrams on the tuple `B`: spanned by the fields glued along a
decomposition compatible with `B` whose restriction to the ball of every twig is a local
relation, as on p.23.  There are none unless `B` is a configuration.

With coefficients in a field, as in the source, the fields on two disjoint balls are the sums of
products of a local relation on each ball with a field on the rest.  Over other commutative rings, a
default outside the source, there can be more: over `ℤ`, with the even combinations as relations,
two balls can carry `2`, while products are multiples of `4`. -/
def gluedBlobLabels {m : ℕ} (B : Fin m → GluedBlob M) : Submodule K (S.LinearFields K M) :=
  Submodule.span K {x | x ∈ S.withBoundary K M c ∧ Function.Injective B ∧
    ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M) (y : S.LinearFields K M₀),
      IsGluedCompatible h B ∧ (∀ a ∈ y.support, (S.glueAlong h a).isSome) ∧
        x = S.glueLinear K h y ∧
        ∀ i, IsTwigBlob (fun j => blobSupport (B j)) i →
          ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
            (e : P.sum R ≃ₜ Z) (hP : P.IsBall), IsGluedBlobAt h (B i) d₁ d₂ e ∧
              S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e}

/-- Reordering the blobs does not change the fields. -/
theorem gluedBlobLabels_comp_perm {m : ℕ} (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)) :
    U.gluedBlobLabels M c (B ∘ σ) = U.gluedBlobLabels M c B := by
  have key : ∀ (B : Fin m → GluedBlob M) (σ : Equiv.Perm (Fin m)),
      U.gluedBlobLabels M c B ≤ U.gluedBlobLabels M c (B ∘ σ) := fun B σ => by
    refine Submodule.span_mono fun x hx => ?_
    obtain ⟨hc, hB, M₀, h, y, hh, hy, hx, htwig⟩ := hx
    exact ⟨hc, hB.comp σ.injective, M₀, h, y, fun i => hh (σ i), hy, hx,
      fun i hi => htwig (σ i) fun j hj => hi (σ.symm j) (by simpa using hj)⟩
  refine le_antisymm ?_ (key B σ)
  simpa [Function.comp_assoc] using key (B ∘ σ) σ.symm

/-- Forgetting a blob keeps a field allowed, since local relations form an ideal. -/
theorem gluedBlobLabels_le {m : ℕ} (B : Fin (m + 1) → GluedBlob M) (l : Fin (m + 1)) :
    U.gluedBlobLabels M c B ≤ U.gluedBlobLabels M c (B ∘ l.succAbove) := by
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hx, htwig⟩ := hx
  refine ⟨hc, hB.comp Fin.succAbove_right_injective, M₀, h, y, fun i => hh _, hy, hx,
    fun i hi => ?_⟩
  by_cases ht : IsTwigBlob (fun j => blobSupport (B j)) (l.succAbove i)
  · exact htwig _ ht
  obtain ⟨hlt, htl⟩ := exists_forgotten_twig (M := M) blobSupport B l i hi ht
  obtain ⟨Z, P, R, d₁, d₂, e, hP, hat, hmem⟩ := htwig l htl
  obtain ⟨Z', Q, R', d₁', d₂', e', hat'⟩ := hh (l.succAbove i)
  refine ⟨Z', Q, R', d₁', d₂', e', hat'.2.1, hat', ?_⟩
  exact U.mem_restrictionMem_of_ssubset M hat.1 hat'.1 hP hat'.2.1
    (by rw [← hat.blobSupport_eq, ← hat'.blobSupport_eq]; exact hlt) hmem

/-- The **blob complex** `B_*(M; c)` with blobs that may be glued to themselves.  Degree `m` is
the sum over the configurations of `m` blobs of the fields of the blob diagrams on them, two
orders of the blobs differing by the sign of the permutation; degree `0` is the combinations of
fields with boundary value `c`.  The differential sends `(B₁, …, Bₘ; x)` to
`Σᵢ (-1)^(i+1) (B₁, …, B̂ᵢ, …, Bₘ; x)`.

In the source the coefficients `K` are a field.

See more: morrison-walker-blob-complex p.23
Convention: a blob keeps its ball up to reparametrisation, so each cut of a self-glued blob is a summand; as bare subsets cuts would merge, against p.27 on the circle. The source's coefficients form a field; other rings are a default outside the source, with more labels than sums of products of relations. Labels have all twig restrictions relations; blobs are distinct, numbered from `0`; fields have boundary value `c`. -/
def gluedBlobComplex : ChainComplex (ModuleCat.{w} K) ℕ :=
  SignedComplex.complex (fun _ B => U.gluedBlobLabels M c B)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) (fun B i => U.gluedBlobLabels_le M c B i)

end BlobComplex.SystemOfFields.LocalRelations

end
