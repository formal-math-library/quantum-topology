import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The category `S∗` of pointed simplicial sets: a simplicial set `X` with a basepoint
`𝟙_ SSet ⟶ X` (a `0`-simplex; `𝟙_ SSet` is the terminal object `Δ[0]` up to unique iso), and
basepoint-preserving maps.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.1, unnumbered.
See more: Schwede, Symmetric spectra, Introduction, unnumbered (conventions on spaces).
Catalogue: ht-def-category-of-pointed-simplicial-sets. -/
abbrev PointedSSet : Type (u + 1) := Under (𝟙_ SSet.{u})

/-- The category `S^G_∗` of pointed `G`-simplicial sets for a discrete group `G`: a `G`-simplicial
set `X : Action SSet G` with a `G`-equivariant map from the terminal `G`-simplicial set, that is a
`G`-invariant basepoint, and equivariant basepoint-preserving maps.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.1, unnumbered.
Catalogue: ht-def-g-simplicial-sets. -/
abbrev PointedGSSet (G : Type u) [Group G] : Type (u + 1) := Under (𝟙_ (Action SSet.{u} G))

/-- The pointed simplicial set underlying a pointed `G`-simplicial set.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.1, unnumbered.
Catalogue: ht-def-g-simplicial-sets. -/
abbrev PointedGSSet.toPointedSSet {G : Type u} [Group G] (X : PointedGSSet G) : PointedSSet.{u} :=
  Under.mk (X.hom.hom : 𝟙_ SSet.{u} ⟶ X.right.V)

namespace PointedSSet

variable (X Y : PointedSSet.{u})

/-- The simplicial set underlying `Map_{S∗}(X, Y)`: its `n`-simplices are the maps
`f : X × Δ[n] → Y` with `f(∗, −) = ∗`, which are the pointed maps `X ∧ Δ[n]₊ → Y`; a simplicial
operator `θ : [m] → [n]` acts by precomposition with `X × θ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 6, prose.
Catalogue: ht-def-internal-hom-mapping-space-of-pointed-simplicial-sets. -/
def mappingSpaceObj : SSet.{u} :=
  ((⟨fun n => {f | X.hom ▷ SSet.stdSimplex.obj n.unop ≫ f = toUnit _ ≫ Y.hom}, fun θ f hf => by
      change X.hom ▷ _ ≫ (X.right ◁ SSet.stdSimplex.map θ.unop ≫ f) = toUnit _ ≫ Y.hom
      rw [← whisker_exchange_assoc, hf, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit _) (toUnit _)]⟩ :
    SSet.Subcomplex ((SSet.stdSimplex ⋙ tensorLeft X.right).op ⋙ yoneda.obj Y.right)) : SSet.{u})

/-- The pointed simplicial set `Map_{S∗}(X, Y) = S∗(X ∧ Δ[−]₊, Y)`, based at the constant maps
`X × Δ[n] → ∗ → Y`.
Not claimed: functoriality in `X` and `Y`; the identification of the `n`-simplices with the
pointed maps out of `PointedSSet.smash` of `X` and `Δ[n]₊`; the closedness of the smash product,
`S∗(X ∧ Y, Z) ≅ S∗(X, Map_{S∗}(Y, Z))`. The smash product is declared downstream of this module.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 6, prose.
Catalogue: ht-def-internal-hom-mapping-space-of-pointed-simplicial-sets. -/
def mappingSpace : PointedSSet.{u} :=
  Under.mk
    { app := fun _ => ↾fun _ => ⟨toUnit _ ≫ Y.hom, by
        change X.hom ▷ _ ≫ toUnit _ ≫ Y.hom = toUnit _ ≫ Y.hom
        rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]⟩
      naturality := fun _ _ θ => by
        ext x
        refine Subtype.ext ?_
        change toUnit _ ≫ Y.hom = X.right ◁ SSet.stdSimplex.map θ.unop ≫ toUnit _ ≫ Y.hom
        rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)] :
      𝟙_ SSet.{u} ⟶ mappingSpaceObj X Y }

variable {G : Type u} [Group G]

/-- For pointed `G`-simplicial sets `X, Y`, the simplicial subset
`Map_G(X, Y) = S^G_∗(X ∧ Δ[−]₊, Y)` of `Map_{S∗}(X, Y)` of the `G`-equivariant pointed maps
(`G` acting trivially on `Δ[n]`).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 6, prose.
Catalogue: ht-def-internal-hom-mapping-space-of-pointed-simplicial-sets. -/
def equivariantMappingSpace (X Y : PointedGSSet.{u} G) :
    (mappingSpaceObj X.toPointedSSet Y.toPointedSSet).Subcomplex where
  obj n := {f | ∀ g : G,
    (X.right.ρ g : X.right.V ⟶ X.right.V) ▷ SSet.stdSimplex.obj n.unop ≫
        (f.1 : X.right.V ⊗ SSet.stdSimplex.obj n.unop ⟶ Y.right.V) =
      f.1 ≫ (Y.right.ρ g : Y.right.V ⟶ Y.right.V)}
  map θ f hf g := by
    change (X.right.ρ g : X.right.V ⟶ X.right.V) ▷ _ ≫
        (X.right.V ◁ SSet.stdSimplex.map θ.unop ≫ (f.1 : X.right.V ⊗ _ ⟶ Y.right.V)) =
      (X.right.V ◁ SSet.stdSimplex.map θ.unop ≫ f.1) ≫ (Y.right.ρ g : Y.right.V ⟶ Y.right.V)
    rw [← whisker_exchange_assoc, hf g, Category.assoc]

/-- The simplicial circle `S¹ = Δ[1]/∂Δ[1]`: the pushout of `Δ[1] ← ∂Δ[1] → Δ[0]`, pointed at
the image of `∂Δ[1]`, in every universe level (`Δ[0]` is taken as `𝟙_ SSet`).
Not claimed: the lift to a functor `Δᵒᵖ ⥤ Fin∗` (Schwede's `S¹ₙ = n₊`, Groth's `φ` of (4.29)),
which is `SimplexCategory.intervalModBoundary` (`Canon.AlgebraicTopology.Theta.Basic`); that
`|S¹|` is homeomorphic to the circle.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, §1.2.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered.
See more: Groth, A short course on ∞-categories, §4.4, prose, around (4.29).
See more: Schwede, Global homotopy theory, p. 766, prose.
Catalogue: ht-def-simplicial-circle. -/
noncomputable def circle : PointedSSet.{u} :=
  Under.mk (pushout.inr (SSet.boundary.{u} 1).ι (toUnit (SSet.boundary.{u} 1 : SSet.{u})))

end PointedSSet

namespace SSet

variable {L : SSet.{u}} (K : L.Subcomplex) (v : (K : SSet.{u}) _⦋0⦌)

/-- The point of the realization `|L|` given by a `0`-simplex `v` of `K ⊆ L`.
See more: Hovey–Shipley–Smith, Symmetric spectra, proof of Lemma 5.1.7, unnumbered.
See more: Schwede, Symmetric spectra, §3, unnumbered (p. 428, in the proof of Proposition 3.5).
Catalogue: ht-not-relative-homotopy-set-of-a-pair-of-simplicial-sets. -/
noncomputable def relBasepoint : |L| :=
  (toTop.map K.ι).hom ((toTop.map (yonedaEquiv.symm v)).hom default)

/-- A map `f : Iⁿ⁺¹ → |L|` is a map of triples `(Iⁿ⁺¹, ∂Iⁿ⁺¹, Jⁿ) → (|L|, |K|, v)`, where
`Jⁿ = ∂Iⁿ × I ∪ Iⁿ × {1}` is the boundary without the face `{tₙ = 0}` (`tₙ` the last coordinate).
See more: Hovey–Shipley–Smith, Symmetric spectra, proof of Lemma 5.1.7, unnumbered.
See more: Schwede, Symmetric spectra, §3, unnumbered (p. 428, in the proof of Proposition 3.5).
Catalogue: ht-not-relative-homotopy-set-of-a-pair-of-simplicial-sets. -/
def IsRelCubeMap (n : ℕ) (f : C(Fin (n + 1) → unitInterval, |L|)) : Prop :=
  (∀ y ∈ Cube.boundary (Fin (n + 1)), f y ∈ Set.range (toTop.map K.ι).hom) ∧
    ∀ y : Fin (n + 1) → unitInterval,
      (y (Fin.last n) = 1 ∨ ∃ i ≠ Fin.last n, y i = 0 ∨ y i = 1) → f y = relBasepoint K v

/-- The relative homotopy set `π_n(L, K; v)` of a pair `K ⊆ L` of simplicial sets at a vertex
`v ∈ K₀`, as a pointed set. For `n = 0` it is `π₀ L / π₀ K` (the components meeting `K` collapsed
to the basepoint). For `n ≥ 1` it is the set of homotopy classes, through maps of triples, of maps
`(Iⁿ, ∂Iⁿ, Jⁿ⁻¹) → (|L|, |K|, v)`, based at the constant map (the null element).
Not claimed: that `K ⟶ L` is a weak equivalence iff every `π_n(L, K; v)` is a point (a theorem,
for `K` with a vertex); the group structure for `n ≥ 2`; agreement with the combinatorial
relative homotopy set of a Kan pair.
See more: Hovey–Shipley–Smith, Symmetric spectra, proof of Lemma 5.1.7, unnumbered.
See more: Schwede, Symmetric spectra, §3, unnumbered (p. 428, in the proof of Proposition 3.5).
Catalogue: ht-not-relative-homotopy-set-of-a-pair-of-simplicial-sets. -/
noncomputable def relHomotopySet (n : ℕ) : Pointed.{u} :=
  match n with
  | 0 => ⟨Quot fun a b : π₀ L => ∃ k k' : π₀ (K : SSet.{u}), mapπ₀ K.ι k = a ∧ mapπ₀ K.ι k' = b,
      Quot.mk _ (π₀.mk (K.ι.app _ v))⟩
  | n + 1 => ⟨Quot fun f g : {f : C(Fin (n + 1) → unitInterval, |L|) // IsRelCubeMap K v n f} =>
        Nonempty (ContinuousMap.HomotopyWith f.1 g.1 (IsRelCubeMap K v n)),
      Quot.mk _ ⟨ContinuousMap.const _ (relBasepoint K v), fun _ _ => ⟨_, rfl⟩, fun _ _ => rfl⟩⟩

end SSet
