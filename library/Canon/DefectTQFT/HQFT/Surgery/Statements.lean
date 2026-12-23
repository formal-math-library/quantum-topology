import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Topology.EilenbergMacLane.Pointed
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The surgery HQFT of a modular crossed category

* `DefectTQFT.exists_surgeryHQFT`.
-/

universe w' v' v

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

namespace DefectTQFT

/-- **The surgery HQFT.**  A `G`-modular category over an algebraically closed field, each of
whose degrees has a simple object, and a square root `D` of the dimension of its neutral
component give, by surgery, a 3-dimensional HQFT with target a pointed `K(G, 1)` and gluing
anomaly, on extended X-surfaces and weighted X-cobordisms.  It is the surgery theory: the vectors
of the fillings with coloured graphs span its spaces, follow the cobordisms with or without
boundary and are given by the surgery formula on closed fillings.  In particular its value on a
closed connected manifold with a map and weight `n` is `(D / Δ₋)ⁿ` times the surgery invariant,
and it sends the 3-sphere with the constant map to `D⁻¹`.  If `Δ₊ = Δ₋ = D`, the extension data
can be dropped: a genuine HQFT is the surgery theory and is isomorphic to it.

First proved or stated (we believe): Turaev (2000), Homotopy field theory in dimension 3 and crossed group-categories (narrower class of modular categories); Turaev, Virelizier (2013), Surgery HQFT (class including the G-centres).
See more: ohtsuki-problems-invariants p.124
Catalogue: qt-thm-w-surgery-3-dimensional-hqft-with-target-k-g-1-fro
Convention: `C`, the category B of the text, is any `k`-linear monoidal category, a strict one or not, and `G` acts on it by monoidal `k`-linear autofunctors, strict or not; as on p.7 of Turaev–Virelizier a G-fusion category, so a G-modular one, has simple objects in every degree; the sphere has weight 0. -/
theorem exists_surgeryHQFT {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D) :
    ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv E ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
        IsWeightedSurgeryInvariant S D T.fundamentalGroupEquiv
          W.toXCobordism.orientation.toOrientation W.toXCobordism.charMap W.weight
          (E.value W h₀ h₁)) ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
        Nonempty (W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        W.weight = 0 → (∀ p, W.toXCobordism.charMap p = x) →
        E.value W h₀ h₁ = D⁻¹) ∧
      ((∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) →
        ∃ H : HQFT.{0} X x 2 k,
          IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv (ExtendedHQFT.ofHQFT H) ∧
            (ExtendedHQFT.ofHQFT H).IsIsomorphic E) :=
  sorry

end DefectTQFT
