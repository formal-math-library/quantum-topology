/-
Configurations of blobs in a manifold.
-/
import Canon.BlobComplex.Manifold

/-!
# Configurations of blobs

A configuration of blobs in `M` is a tuple of distinct blobs such that some gluing decomposition
of `M` has each of them as the image of a ball component of one of its stages.  A blob is either
an embedded ball, given by its points, or the image of a ball whose boundary may be glued to
itself, given by the parametrisations of that ball by the standard one.

## Main definitions

* `BlobComplex.GluingSequence.IsStage`: the stages of a gluing decomposition.
* `BlobComplex.IsBlobConfiguration B`: configurations of embedded blobs.
* `BlobComplex.IsGluedBlobConfiguration B`: configurations of blobs that may be glued to
  themselves.
-/

open Set

noncomputable section

namespace BlobComplex

namespace GluingSequence

/-- The stages of a gluing decomposition of `W` from `X`: an intermediate manifold `Z` with the
decompositions before and after it. -/
inductive IsStage : ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W →
    ∀ {Z : Manifold k}, GluingSequence X Z → GluingSequence Z W → Prop
  | here {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) :
      IsStage h (.homeo (Homeomorph.refl X)) h
  | later {k : ℕ} {X Y Z W : Manifold (k + 1)} (g : Gluing X Y) {h : GluingSequence Y W}
      {d₁ : GluingSequence Y Z} {d₂ : GluingSequence Z W} :
      IsStage h d₁ d₂ → IsStage (.glue g h) (.glue g d₁) d₂

end GluingSequence

variable {n : ℕ} {M : Manifold (n + 1)}

/-- The ball `P` is a component of the stage `Z` of the decomposition `h` and is mapped
injectively onto `B`. -/
def IsBlobAt {M₀ Z P R : Manifold (n + 1)} (h : GluingSequence M₀ M) (B : Set M)
    (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z) : Prop :=
  h.IsStage d₁ d₂ ∧ P.IsBall ∧ Function.Injective (fun p => d₂.proj (e (Sum.inl p))) ∧
    range (fun p => d₂.proj (e (Sum.inl p))) = B

/-- The decomposition `h` is compatible with the tuple `B` of blobs. -/
def IsCompatible {M₀ : Manifold (n + 1)} {m : ℕ} (h : GluingSequence M₀ M) (B : Fin m → Set M) :
    Prop :=
  ∀ i, ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
    (e : P.sum R ≃ₜ Z), IsBlobAt h (B i) d₁ d₂ e

/-- A **configuration of `m` embedded blobs**: an ordered tuple of distinct embedded balls with a
gluing decomposition of which each blob is a component of some stage.

See more: morrison-walker-blob-complex p.23
See more: morrison-walker-blob-complex p.20
Convention: blobs are closed balls embedded in `M`, as on p.20, made precise by the gluing decompositions of p.23, and distinct; a ball glued to itself is not recorded by its subset (the circle would kill p.27's positive homology) and is the subject of `IsGluedBlobConfiguration`. -/
def IsBlobConfiguration {m : ℕ} (B : Fin m → Set M) : Prop :=
  Function.Injective B ∧
    ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M), IsCompatible h B

/-- A twig: a blob with no other blob strictly inside. -/
def IsTwigBlob {m : ℕ} (B : Fin m → Set M) (i : Fin m) : Prop :=
  ∀ j, ¬B j ⊂ B i

/-- Blobs that may be glued to themselves: sets of maps of the standard ball. -/
abbrev GluedBlob (M : Manifold (n + 1)) : Type :=
  Set C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, M)

/-- The parametrisations by the standard ball of the image of `P` under `f`. -/
def parametrisations {P : Manifold (n + 1)} (f : P → M) : GluedBlob M :=
  {c | ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ P, ⇑c = f ∘ φ}

/-- The points of a blob. -/
def blobSupport (B : GluedBlob M) : Set M :=
  ⋃ c ∈ B, range c

/-- The points of the blob of a ball are the image of the ball. -/
theorem blobSupport_parametrisations {P : Manifold (n + 1)} (hP : P.IsBall) {f : P → M}
    (hf : Continuous f) : blobSupport (parametrisations f) = range f := by
  refine subset_antisymm (iUnion₂_subset ?_) ?_
  · rintro c ⟨φ, hc⟩
    rw [hc]
    exact range_comp_subset_range _ _
  · rintro _ ⟨p, rfl⟩
    obtain ⟨ψ⟩ := hP
    exact mem_iUnion₂.2 ⟨⟨f ∘ ψ.symm, hf.comp ψ.symm.continuous⟩, ⟨ψ.symm, rfl⟩, ψ p,
      congrArg f (ψ.symm_apply_apply p)⟩

/-- The ball `P` is a component of the stage `Z` of the decomposition `h` and its parametrisations,
followed to `M`, are the blob `B`. -/
def IsGluedBlobAt {M₀ Z P R : Manifold (n + 1)} (h : GluingSequence M₀ M) (B : GluedBlob M)
    (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z) : Prop :=
  h.IsStage d₁ d₂ ∧ P.IsBall ∧ B = parametrisations fun p => d₂.proj (e (Sum.inl p))

/-- The points of the blob of a ball component. -/
theorem IsGluedBlobAt.blobSupport_eq {M₀ Z P R : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {B : GluedBlob M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}
    (hB : IsGluedBlobAt h B d₁ d₂ e) :
    blobSupport B = range fun p => d₂.proj (e (Sum.inl p)) :=
  hB.2.2 ▸ blobSupport_parametrisations hB.2.1
    (d₂.proj.continuous.comp (e.continuous.comp continuous_inl))

/-- The decomposition `h` is compatible with the tuple `B` of blobs. -/
def IsGluedCompatible {M₀ : Manifold (n + 1)} {m : ℕ} (h : GluingSequence M₀ M)
    (B : Fin m → GluedBlob M) : Prop :=
  ∀ i, ∃ (Z P R : Manifold (n + 1)) (d₁ : GluingSequence M₀ Z) (d₂ : GluingSequence Z M)
    (e : P.sum R ≃ₜ Z), IsGluedBlobAt h (B i) d₁ d₂ e

/-- A **configuration of `m` blobs**: an ordered tuple of distinct blobs with a gluing
decomposition of which each blob is the image of a ball component of some stage; parts of the
boundary of that ball may have been glued together.

See more: morrison-walker-blob-complex p.22
See more: morrison-walker-blob-complex p.23
Convention: a blob is kept with the ball it is the image of, up to reparametrisation, as p.23 does for twig blobs; with subsets alone the whole circle, the image of an interval, would be a cone point of the complex of p.27 and make that page's theorem false; blobs are distinct. -/
def IsGluedBlobConfiguration {m : ℕ} (B : Fin m → GluedBlob M) : Prop :=
  Function.Injective B ∧
    ∃ (M₀ : Manifold (n + 1)) (h : GluingSequence M₀ M), IsGluedCompatible h B

end BlobComplex

end
