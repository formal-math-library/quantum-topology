import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.GeneratingSets

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable (S : StructuredManifoldSite)

/-- Good open covers of `V ∈ StCart`, read through the reduction `ℜ` (covering families are
created by `ℜ`): families of open embeddings of `StMan` whose `ℜ`-images cover `ℜ(V)` and in
which every finite intersection of `ℜ`-images is empty or diffeomorphic to some `ℝ^n` (the
image of an open embedding `ℝ^n → ℜ(V)` that is a local diffeomorphism). The reading through
`ℜ` is ours; the print names the topology of good open covers of `StCart` without spelling it.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.1.4, p. 8.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.1.5, p. 8.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def goodOpenCover : Precoverage S.StCart where
  coverings V := {R | (∀ ⦃U⦄ (f : U ⟶ V), R f → StructuredManifoldSite.IsOpenEmbedding f.hom) ∧
    (∀ x : S.reduction.obj V.obj, ∃ (U : S.StCart) (f : U ⟶ V), R f ∧
      x ∈ Set.range (S.reduction.map f.hom)) ∧
    ∀ (k : ℕ) (U : Fin (k + 1) → S.StCart) (f : ∀ i, U i ⟶ V), (∀ i, R (f i)) →
      (⋂ i, Set.range (S.reduction.map (f i).hom)) = ∅ ∨
        ∃ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → S.reduction.obj V.obj),
          Topology.IsOpenEmbedding g ∧
            _root_.IsLocalDiffeomorph (𝓡 n) (𝓡 (S.reduction.obj V.obj).dim) ∞ g ∧
            Set.range g = ⋂ i, Set.range (S.reduction.map (f i).hom)}

end StructuredManifoldSite

namespace CategoryTheory

/-- The opposite `(StCartᵒᵖ × Γᵒᵖ) × (Δ^ι)ᵒᵖ` of the site `StCart × Γ × Δ^ι`
(`Γᵒᵖ = FinPointed`, `ι = Fin d`).

See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
abbrev StructuredMultisimplicialIndex (S : StructuredManifoldSite) (ι : Type) : Type :=
  (S.StCartᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ

/-- `PSh_Δ(StCart × Γ × Δ^ι)`, simplicial presheaves on `StCart × Γ × Δ^ι`, the underlying
category of `C∞Cat⊗_{∞,d}` for `ι = Fin d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
abbrev StructuredMultisimplicialPresheaf (S : StructuredManifoldSite) (ι : Type) : Type 1 :=
  StructuredMultisimplicialIndex S ι ⥤ SSet.{0}

namespace StructuredMultisimplicialPresheaf

variable (S : StructuredManifoldSite) (ι : Type)

/-- `S_StCart = {Y_c ⊠ i_{U,V}}`, for `c ∈ Γ × Δ^ι`, `V ∈ StCart` and `U` ranging over the
good open covers of `V` (`StructuredManifoldSite.goodOpenCover`): the set
`MultisimplicialPresheaf.coverGenerators` of this notion of cover.

See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.1, p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def cartLocalizers : MorphismProperty (StructuredMultisimplicialPresheaf S ι) :=
  MultisimplicialPresheaf.coverGenerators ι (StructuredManifoldSite.goodOpenCover S)

/-- `S_StCart ∪ S_Γ ∪ S_Δ`, the set at which the multiple structure localizes; `S_Γ` and `S_Δ`
are `MultisimplicialPresheaf.gammaGenerators` and `MultisimplicialPresheaf.deltaGenerators` over
`StCart`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.2, p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def upleLocalizingSet : MorphismProperty (StructuredMultisimplicialPresheaf S ι) :=
  cartLocalizers S ι ⊔ MultisimplicialPresheaf.gammaGenerators S.StCart ι ⊔
    MultisimplicialPresheaf.deltaGenerators S.StCart ι

variable (d : ℕ)

/-- `S_StCart ∪ S_Γ ∪ S_Δ ∪ S_glob` on `StCart × Γ × Δ^{×d}`, with
`S_glob = {Y_c ⊠ ψ_m | c ∈ StCart × Γ, m ∈ Δ^{×d}}`.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.6, p. 11.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularLocalizingSet : MorphismProperty (StructuredMultisimplicialPresheaf S (Fin d)) :=
  upleLocalizingSet S (Fin d) ⊔ Multisimplex.globularGenerators (S.StCartᵒᵖ × FinPointed) d

/-- Weak equivalences of `C∞Cat⊗_{∞,d}`: the weak equivalences of the model structure localized
at `globularLocalizingSet`, i.e. the local equivalences (`Map(f, Z)` a weak
equivalence for every local, injectively fibrant `Z`); cofibrations are the monomorphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.1, p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularWeakEquivalences : MorphismProperty (StructuredMultisimplicialPresheaf S (Fin d)) :=
  SimplicialPresheaf.localWeakEquivalences (globularLocalizingSet S d)

/-- Fibrations of `C∞Cat⊗_{∞,d}`: the local fibrations for the globular localizing set
`globularLocalizingSet S d`. They are described in terms of the monomorphisms that are globular
weak equivalences.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
See more: Grady–Pavlov, Extended field theories are local, Proposition 2.2.2, p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
def globularFibrations : MorphismProperty (StructuredMultisimplicialPresheaf S (Fin d)) :=
  SimplicialPresheaf.localFibrations (globularLocalizingSet S d)

end StructuredMultisimplicialPresheaf

end CategoryTheory
