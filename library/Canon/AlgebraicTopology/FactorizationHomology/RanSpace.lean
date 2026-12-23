import Canon.AlgebraicTopology.Quasicategory.Shape.ExitPath
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sheaves.Functors

noncomputable section

open CategoryTheory TopologicalSpace

universe u

/-- The Ran space of `M`: its points are the nonempty finite subsets `S ⊆ M`.
See more: Lurie, Higher Algebra, Definition 5.5.1.1.
Catalogue: ht-def-ran-space. -/
def RanSpace (M : Type u) : Type u := {S : Set M // S.Finite ∧ S.Nonempty}

namespace RanSpace

variable {M : Type u}

/-- `Ran({U_i}) ⊆ Ran(M)`: the finite sets `S ⊆ ⋃ U_i` meeting every `U_i` (in the source, for a
nonempty finite family of pairwise disjoint subsets).
See more: Lurie, Higher Algebra, §5.5.1, unnumbered (p. 964, prose before Definition 5.5.1.2).
See more: Lurie, Higher Algebra, §5.5.1, prose (p. 964).
Catalogue: ht-not-notation-ran-u-i-for-a-disjoint-collection-of-subsets-of-m. -/
def basicSet {ι : Type*} (U : ι → Set M) : Set (RanSpace M) :=
  {S | S.1 ⊆ ⋃ i, U i ∧ ∀ i, (S.1 ∩ U i).Nonempty}

/-- The topology of `Ran(M)`: the coarsest for which `Ran({U_i})` is open for every nonempty finite
family `{U_i}` of pairwise disjoint open subsets of `M`.
See more: Lurie, Higher Algebra, Definition 5.5.1.1.
See more: Lurie, Higher Algebra, Definition 5.5.1.2.
Catalogue: ht-def-ran-space. -/
instance instTopologicalSpace [TopologicalSpace M] : TopologicalSpace (RanSpace M) :=
  generateFrom {V | ∃ (k : ℕ) (U : Fin (k + 1) → Set M), (∀ i, IsOpen (U i)) ∧
    Pairwise (Function.onFun Disjoint U) ∧ V = basicSet U}

/-- The distance `D(S, T) = sup_{s ∈ S} inf_{t ∈ T} d(s, t) + sup_{t ∈ T} inf_{s ∈ S} d(s, t)` on
`Ran(M)` induced by a metric `d` on `M`: the sum of the two one-sided Hausdorff distances.
See more: Lurie, Higher Algebra, Remark 5.5.1.5.
Catalogue: ht-con-metric-on-the-ran-space-induced-by-a-metric-on-m-and-paracom. -/
def hausdorffSumDist [PseudoMetricSpace M] (S T : RanSpace M) : ℝ :=
  sSup ((Metric.infDist · T.1) '' S.1) + sSup ((Metric.infDist · S.1) '' T.1)

/-- `Ran(M)_S ⊆ Ran(M)`: the finite sets `T` containing `S` (in the source `S` is finite).
See more: Lurie, Higher Algebra, Notation 5.5.1.7.
Catalogue: ht-not-ran-m-s-finite-subsets-containing-a-fixed-finite-set-s. -/
def containing (S : Set M) : Set (RanSpace M) := {T | S ⊆ T.1}

/-- `Ran_{≤n}(M) ⊆ Ran(M)`: the finite sets of cardinality at most `n`.
See more: Lurie, Higher Algebra, Definition 5.5.1.9.
Catalogue: ht-def-cardinality-stratification-of-the-ran-space. -/
def cardLE (n : ℕ) : Set (RanSpace M) := {S | S.1.ncard ≤ n}

/-- `Ran_n(M) ⊆ Ran_{≤n}(M)`: the finite sets of cardinality exactly `n`.
See more: Lurie, Higher Algebra, Definition 5.5.1.9.
Catalogue: ht-def-cardinality-stratification-of-the-ran-space. -/
def cardEq (n : ℕ) : Set (RanSpace M) := {S | S.1.ncard = n}

/-- The second, finer topology on `Ran(M)`: `U` is open iff `U ∩ Ran_{≤n}(M)` is open in
`Ran_{≤n}(M)` for every `n` (the colimit topology of the `Ran_{≤n}(M)`).
See more: Lurie, Higher Algebra, Remark 5.5.1.13.
Catalogue: ht-con-finer-topology-on-the-ran-space-refining-the-cardinality-str. -/
@[instance_reducible]
def finerTopology [TopologicalSpace M] : TopologicalSpace (RanSpace M) :=
  ⨆ n : ℕ, coinduced (Subtype.val : cardLE (M := M) n → RanSpace M) inferInstance

/-- The support `Supp U = ⋃_{S ∈ U} S ⊆ M` of `U ⊆ Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.4.3.
Catalogue: ht-def-support-of-a-subset-of-the-ran-space-and-independent-subsets. -/
def support (U : Set (RanSpace M)) : Set M := ⋃ S ∈ U, S.1

/-- `U, V ⊆ Ran(M)` are independent: `Supp U ∩ Supp V = ∅`.
See more: Lurie, Higher Algebra, Definition 5.5.4.3.
Catalogue: ht-def-support-of-a-subset-of-the-ran-space-and-independent-subsets. -/
def Independent (U V : Set (RanSpace M)) : Prop := Disjoint (support U) (support V)

/-- The union `S ∪ T` of two points of `Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.4.4.
Catalogue: ht-def-the-operation-u-v-on-subsets-of-the-ran-space. -/
def union (S T : RanSpace M) : RanSpace M := ⟨S.1 ∪ T.1, S.2.1.union T.2.1, S.2.2.inl⟩

/-- `U ⋆ V = {S ∪ T : S ∈ U, T ∈ V} ⊆ Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.4.4.
Catalogue: ht-def-the-operation-u-v-on-subsets-of-the-ran-space. -/
def starProd (U V : Set (RanSpace M)) : Set (RanSpace M) := Set.image2 union U V

variable (M) [TopologicalSpace M]

/-- The inclusion `i(n) : Ran_{≤n}(M) → Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def inclLE (n : ℕ) : TopCat.of (cardLE (M := M) n) ⟶ TopCat.of (RanSpace M) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `Ran_{≤n}(M) → Ran_{≤n+1}(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def inclSucc (n : ℕ) : TopCat.of (cardLE (M := M) n) ⟶ TopCat.of (cardLE (M := M) (n + 1)) :=
  TopCat.ofHom ⟨Set.inclusion fun _ h => Nat.le_succ_of_le h, continuous_inclusion _⟩

/-- The inclusion of the open stratum `Ran_n(M) ⊆ Ran_{≤n}(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def inclStratum (n : ℕ) :
    TopCat.of (Subtype.val ⁻¹' cardEq (M := M) n : Set (cardLE (M := M) n)) ⟶
      TopCat.of (cardLE (M := M) n) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- `F ↦ i(n)_* i(n)^* F` on sheaves of sets on `Ran(M)`.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def truncation (n : ℕ) :
    (TopCat.of (RanSpace M)).Sheaf (Type u) ⥤ (TopCat.of (RanSpace M)).Sheaf (Type u) :=
  TopCat.Sheaf.pullback (Type u) (inclLE M n) ⋙ TopCat.Sheaf.pushforward (Type u) (inclLE M n)

/-- The unit `F → i(n)_* i(n)^* F`.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def truncationUnit (n : ℕ) : 𝟭 _ ⟶ truncation M n :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclLE M n)).unit

/-- The transition `i(n+1)_* i(n+1)^* F → i(n)_* i(n)^* F`: the unit of
`Ran_{≤n} ⊆ Ran_{≤n+1}`, then `j^* i(n+1)^* ≅ i(n)^*` (uniqueness of left adjoints).
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
Catalogue: ht-def-constructible-sheaf. -/
def truncationMap (n : ℕ) : truncation M (n + 1) ⟶ truncation M n :=
  Functor.whiskerLeft (TopCat.Sheaf.pullback (Type u) (inclLE M (n + 1)))
      (Functor.whiskerRight
        (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclSucc M n)).unit
        (TopCat.Sheaf.pushforward (Type u) (inclLE M (n + 1)))) ≫
    Functor.whiskerRight (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
      (inclLE M (n + 1))).comp (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
        (inclSucc M n))).leftAdjointUniq
          (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclLE M n))).hom
      (TopCat.Sheaf.pushforward (Type u) (inclLE M n))

/-- A sheaf of sets `F` on `Ran(M)` is constructible: (1) `F → lim_n i(n)_* i(n)^* F` is an
isomorphism, i.e. every family `G → i(n)_* i(n)^* F` compatible with the transitions factors
uniquely through the units; (2) for every `n` the restriction of `i(n)^* F` to the open stratum
`Ran_n(M) ⊆ Ran_{≤n}(M)` is locally constant.
See more: Lurie, Higher Algebra, Definition 5.5.1.11.
See more: Lurie, Higher Algebra, §A (introduction), unnumbered, prose.
Catalogue: ht-def-constructible-sheaf. -/
def IsConstructible (F : (TopCat.of (RanSpace M)).Sheaf (Type u)) : Prop :=
  (∀ (G : (TopCat.of (RanSpace M)).Sheaf (Type u)) (g : ∀ n, G ⟶ (truncation M n).obj F),
      (∀ n, g (n + 1) ≫ (truncationMap M n).app F = g n) →
        ∃! f : G ⟶ F, ∀ n, f ≫ (truncationUnit M n).app F = g n) ∧
    ∀ n, TopCat.Sheaf.IsLocallyConstantOfSets ((TopCat.Sheaf.pullback (Type u)
      (inclStratum M n)).obj ((TopCat.Sheaf.pullback (Type u) (inclLE M n)).obj F))

end RanSpace
