/-
The closed invariants of HQFTs obtained by surgery from a crossed category.
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.DefectTQFT.HQFT.SurgeryInvariant

/-!
# Theories with the invariants of surgery

* `DefectTQFT.IsWeightedSurgeryInvariant`: the surgery invariant `τ(M, n)` of a manifold with a
  map and a weight.
* `DefectTQFT.ExtendedHQFT.HasSurgeryInvariants`: the values of an HQFT with gluing anomaly on
  closed connected manifolds are the surgery invariants with the anomaly factor of the weight.

A theory without extension data `H` has these invariants when
`(ExtendedHQFT.ofHQFT H).HasSurgeryInvariants`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The scalar `z` is the **surgery invariant `τ(M, n)` of a weighted manifold**: the closed
connected oriented 3-manifold `(M, o)` with the map `g` to `(X, x)` has a surgery invariant `τ`,
and `z` is `δⁿ τ` for the anomaly `δ = D / Δ₋` of the pair of the crossed category `S` and the
square root `D` of the dimension of its neutral component.  As `τ` exists only for a connected
manifold, a `G`-modular `S` and such a square root `D`, no scalar is an invariant otherwise; over
an algebraically closed field `D` and `Δ₋` are then not zero.

See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: turaev-virelizier-3-dimensional-homotopy p.3
Convention: connectedness, `G`-modularity and `D²` the neutral dimension are carried by the surgery invariant: without them the relation is empty; `τ(M, n)` with no graph, for a map to a pointed space; link colours lie in the degrees of the meridians; `δ = D / Δ₋`, asked for every family of degree `1`. -/
def IsWeightedSurgeryInvariant (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) {M : Type} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (g : C(M, X)) (n : ℤ) (z : k) : Prop :=
  ∃ τ : k, IsXSurgeryInvariant k S D φ o g τ ∧
    ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      z = (D / neutralGaussSum S I hI.mem false) ^ n * τ

/-- The values of the HQFT with gluing anomaly `E` on closed connected manifolds with maps and
weights are their surgery invariants `τ(M, n)`.  Nothing is asked of the spaces of surfaces, and
other closed manifolds follow by monoidality. -/
def ExtendedHQFT.HasSurgeryInvariants (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (E : ExtendedHQFT X x k) : Prop :=
  ∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
    IsWeightedSurgeryInvariant S D φ W.toXCobordism.orientation.toOrientation
      W.toXCobordism.charMap W.weight (E.value W h₀ h₁)

end DefectTQFT

end
