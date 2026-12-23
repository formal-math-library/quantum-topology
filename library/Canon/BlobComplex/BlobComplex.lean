/-
The blob complex of a manifold.
-/
import Canon.BlobComplex.SignedComplex
import Canon.BlobComplex.SkeinModule
import Canon.Lemmas.BlobComplex.Stages
import Canon.Lemmas.ChainFactorization.Blob.Components

/-!
# The blob complex

In degree `m` the blob complex has configurations of `m` blobs with a combination of fields that
is splittable along a compatible decomposition and restricts to a local relation on every twig;
two orders of the blobs differ by the sign and the differential forgets one blob at a time.

## Main definitions

* `BlobComplex.SystemOfFields.LocalRelations.blobLabels U M c B`: the fields of the diagrams on
  a configuration.
* `BlobComplex.SystemOfFields.LocalRelations.blobComplex U M c`: the blob complex.
-/

open Set CategoryTheory

universe w

noncomputable section

namespace BlobComplex.SystemOfFields.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w}

section CommRing

variable [CommRing K] (U : S.LocalRelations K) (M : Manifold (n + 1))

theorem glueLinear_of_bind {X Z Z' : Manifold (n + 1)} {d₁ : GluingSequence X Z}
    {d : GluingSequence Z Z'} {d₁' : GluingSequence X Z'}
    (h : ∀ a, S.glueAlong d₁' a = (S.glueAlong d₁ a).bind (S.glueAlong d)) :
    S.glueLinear K d₁' = S.glueLinear K d ∘ₗ S.glueLinear K d₁ := by
  refine Finsupp.lhom_ext fun a b => ?_
  simp only [glueLinear, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, h]
  cases S.glueAlong d₁ a <;> simp

/-- A relation on a ball component passes to a component that is its strictly larger image, by
the ideal property. -/
theorem mem_restrictionMem_of_ssubset {M₀ Z P R Z' Q R' : Manifold (n + 1)}
    {h : GluingSequence M₀ M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M}
    {e : P.sum R ≃ₜ Z} {d₁' : GluingSequence M₀ Z'} {d₂' : GluingSequence Z' M}
    {e' : Q.sum R' ≃ₜ Z'} (hs : h.IsStage d₁ d₂) (hs' : h.IsStage d₁' d₂') (hP : P.IsBall)
    (hQ : Q.IsBall)
    (hlt : (range fun p => d₂.proj (e (Sum.inl p))) ⊂ range fun q => d₂'.proj (e' (Sum.inl q)))
    {y : S.LinearFields K M₀}
    (hy : S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e) :
    S.glueLinear K d₁' y ∈ S.restrictionMem K U.rel hQ e' := by
  rcases hs.comparable S hs' with ⟨d, hd, hd'⟩ | ⟨d, hd, hd'⟩
  · have hmap := proj_mem_component hP d d₂' e e' fun p => by
      obtain ⟨q, hq⟩ := hlt.1 (mem_range_self p)
      exact ⟨q, (hd _).symm.trans hq.symm⟩
    rw [glueLinear_of_bind hd', LinearMap.comp_apply]
    exact U.map_restrictionMem_le hP hQ e e' d hmap (Submodule.mem_map_of_mem hy)
  · -- the larger image cannot come first
    exfalso
    obtain ⟨p₀, hp₀⟩ := hP.exists_notMem_boundary
    have hint : e (Sum.inl p₀) ∉ TopManifold.boundary (n + 1) Z := fun h => hp₀
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl) p₀).1 h)
    obtain ⟨q₀, hq₀⟩ := hlt.1 (mem_range_self p₀)
    have hq₀' : d.proj (e' (Sum.inl q₀)) = e (Sum.inl p₀) :=
      (d₂.eq_of_proj_eq hint (hq₀.symm.trans (hd _))).symm
    have hclopen : IsClopen (range fun p => e (Sum.inl p)) :=
      ⟨(isCompact_range (e.continuous.comp continuous_inl)).isClosed,
        (e.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl).isOpen_range⟩
    have := hQ.preconnectedSpace
    have hall : (fun q => d.proj (e' (Sum.inl q))) ⁻¹' range (fun p => e (Sum.inl p)) = univ :=
      (hclopen.preimage (d.proj.continuous.comp (e'.continuous.comp continuous_inl))).eq_univ
        ⟨q₀, p₀, hq₀'.symm⟩
    refine hlt.2 ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hall.symm.subset (mem_univ q)
    exact ⟨p, (congrArg _ hp).trans (hd _).symm⟩

/-- When an entry is forgotten, a twig of the shorter tuple is a twig or lies strictly around the
forgotten one, which is then a twig. -/
theorem exists_forgotten_twig {m : ℕ} {β : Type*} (pts : β → Set M) (B : Fin (m + 1) → β)
    (l : Fin (m + 1)) (i : Fin m) (hi : IsTwigBlob (fun j => pts (B (l.succAbove j))) i)
    (ht : ¬IsTwigBlob (fun j => pts (B j)) (l.succAbove i)) :
    pts (B l) ⊂ pts (B (l.succAbove i)) ∧ IsTwigBlob (fun j => pts (B j)) l := by
  obtain ⟨j, hj⟩ : ∃ j, pts (B j) ⊂ pts (B (l.succAbove i)) := by simpa [IsTwigBlob] using ht
  obtain rfl : j = l := by
    by_contra hjl
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjl
    exact hi j' hj
  refine ⟨hj, fun p hp => ?_⟩
  by_cases hpj : p = j
  · exact (hpj ▸ hp).ne rfl
  · obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hpj
    exact hi p' (hp.trans hj)

end CommRing

variable [_root_.Field K] (U : S.LocalRelations K) (M : Manifold (n + 1)) (c : S.Field M.boundary)

/-- The fields of the blob diagrams on the tuple `B`: spanned by the fields glued along a
decomposition compatible with `B` that restrict to a local relation on every twig.  There are
none unless `B` is a configuration.  As the coefficients form a field, the fields on two disjoint
balls are the sums of products of a local relation on each ball with a field on the rest. -/
def blobLabels {m : ℕ} (B : Fin m → Set M) : Submodule K (S.LinearFields K M) :=
  Submodule.span K {x | x ∈ S.withBoundary K M c ∧ Function.Injective B ∧
    ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M) (y : S.LinearFields K M₀),
      IsCompatible h B ∧ (∀ a ∈ y.support, (S.glueAlong h a).isSome) ∧
        x = S.glueLinear K h y ∧
        ∀ i, IsTwigBlob B i →
          ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
            (e : P.sum R ≃ₜ Z) (hP : P.IsBall), IsBlobAt h (B i) d₁ d₂ e ∧
              S.glueLinear K d₁ y ∈ S.restrictionMem K U.rel hP e}

/-- Reordering the blobs does not change the fields. -/
theorem blobLabels_comp_perm {m : ℕ} (B : Fin m → Set M) (σ : Equiv.Perm (Fin m)) :
    U.blobLabels M c (B ∘ σ) = U.blobLabels M c B := by
  have key : ∀ (B : Fin m → Set M) (σ : Equiv.Perm (Fin m)),
      U.blobLabels M c B ≤ U.blobLabels M c (B ∘ σ) := fun B σ => by
    refine Submodule.span_mono fun x hx => ?_
    obtain ⟨hc, hB, M₀, h, y, hh, hy, hx, htwig⟩ := hx
    exact ⟨hc, hB.comp σ.injective, M₀, h, y, fun i => hh (σ i), hy, hx,
      fun i hi => htwig (σ i) fun j hj => hi (σ.symm j) (by simpa using hj)⟩
  refine le_antisymm ?_ (key B σ)
  simpa [Function.comp_assoc] using key (B ∘ σ) σ.symm

/-- Forgetting a blob keeps a field allowed, since local relations form an ideal. -/
theorem blobLabels_le {m : ℕ} (B : Fin (m + 1) → Set M) (l : Fin (m + 1)) :
    U.blobLabels M c B ≤ U.blobLabels M c (B ∘ l.succAbove) := by
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨hc, hB, M₀, h, y, hh, hy, hx, htwig⟩ := hx
  refine ⟨hc, hB.comp Fin.succAbove_right_injective, M₀, h, y, fun i => hh _, hy, hx,
    fun i hi => ?_⟩
  by_cases ht : IsTwigBlob B (l.succAbove i)
  · exact htwig _ ht
  obtain ⟨hlt, htl⟩ := exists_forgotten_twig (M := M) id B l i hi ht
  obtain ⟨Z, P, R, d₁, d₂, e, hP, ⟨hstage, -, -, hrange⟩, hmem⟩ := htwig l htl
  obtain ⟨Z', Q, R', d₁', d₂', e', hstage', hQ, hinj', hrange'⟩ := hh (l.succAbove i)
  refine ⟨Z', Q, R', d₁', d₂', e', hQ, ⟨hstage', hQ, hinj', hrange'⟩, ?_⟩
  exact U.mem_restrictionMem_of_ssubset M hstage hstage' hP hQ
    (by rw [hrange, hrange']; exact hlt) hmem

/-- The **blob complex** `B_*(M; c)` with blobs embedded closed balls, pairwise disjoint or nested,
as first defined on p.20 and used in the proposition on p.21, with coefficients in a field `K`.
Degree `m` is the sum over the configurations of `m` such blobs of the vector spaces of fields of
the blob diagrams on them, two orders of the blobs differing by the sign of the permutation; degree
`0` is the combinations of fields with boundary value `c`.  The differential sends
`(B₁, …, Bₘ; x)` to `Σᵢ (-1)^(i+1) (B₁, …, B̂ᵢ, …, Bₘ; x)`.  The configurations of p.23 also contain
balls glued to themselves: those are in `gluedBlobComplex`, of which this is the subcomplex on
embedded blobs, with the same degree `0`.

See more: morrison-walker-blob-complex p.20
See more: morrison-walker-blob-complex p.21
See more: morrison-walker-blob-complex p.23
Convention: the special setting of p.20 and p.21: each blob is an embedded closed ball, in configurations of p.23. Balls glued to themselves are in `gluedBlobComplex`, of which this is a subcomplex; as bare subsets they contradict p.27. Blobs are distinct, numbered from `0`; fields have boundary value `c`. -/
def blobComplex : ChainComplex (ModuleCat.{w} K) ℕ :=
  SignedComplex.complex (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ) (fun B i => U.blobLabels_le M c B i)

theorem blobLabels_le_withBoundary {m : ℕ} (B : Fin m → Set M) :
    U.blobLabels M c B ≤ S.withBoundary K M c :=
  Submodule.span_le.2 fun _ hx => hx.1

/-- The quotient map from degree `0` of the blob complex, the combinations of fields, onto the
skein module.

See more: morrison-walker-blob-complex p.21
Convention: a diagram without blobs is its combination of fields. -/
def toSkeinModule : (U.blobComplex M c).X 0 ⟶ ModuleCat.of K (U.SkeinModule M c) :=
  ModuleCat.ofHom (SignedComplex.chainsZeroLift (fun _ B => U.blobLabels M c B)
    (fun B σ => U.blobLabels_comp_perm M c B σ)
    fun B => U.skeinMk M c ∘ₗ Submodule.inclusion (U.blobLabels_le_withBoundary M c B))

end BlobComplex.SystemOfFields.LocalRelations

end
