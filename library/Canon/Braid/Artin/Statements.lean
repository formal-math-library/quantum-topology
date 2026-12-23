import Canon.Braid.ArtinEndomorphism
import Canon.Braid.ErasingStrand
import Canon.Braid.PlaneBraid
import Canon.Braid.Pure
import Canon.Topology.EilenbergMacLane

/-!
# Artin's theorems on the braid groups

The geometric, topological and presented braid groups agree, the configuration spaces of the
plane are aspherical, pure braids comb into free groups, and the presented braid groups act
faithfully on free groups.
-/

open Function MulOpposite

namespace Braid

/-- **The braid group is the fundamental group of the unordered configurations of the plane.**
For `n ≥ 1` the graph of a loop of configurations at `{1, …, n}` is a geometric braid, and
sending the class of a loop to the class of its graph is an isomorphism.

Catalogue: qt-thm-w-braid-group-equals-the-fundamental-group-of-the
First proved or stated (we believe): Hurwitz (1891), Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten; Fox, Neuwirth (1962), The braid groups (later treatment). -/
theorem configBraidGroup_equiv_planeBraidGroup (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ConfigBraidGroup n ≃* PlaneBraidGroup n, ∀ γ : Path (planeBase n) (planeBase n),
      ∃ β : PlaneBraid n, β.carrier = loopGraph γ ∧
        e (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          PlaneBraidGroup.mk β :=
  sorry

/-- **Artin's presentation.** For `n ≥ 1` sending the `j`-th generator of the presented braid
group to the class of the counterclockwise half twist of the `j`-th and the next point is an
isomorphism; in particular these classes generate. For `n ≥ 3` the group is not abelian.

Catalogue: qt-thm-w-artin-presentation-of-the-braid-group
First proved or stated (we believe): Artin (1925), Theorie der Zöpfe; Magnus (1934), Über Automorphismen von Fundamentalgruppen berandeter Flächen. -/
theorem braidGroup_equiv_configBraidGroup (n : ℕ) (hn : 1 ≤ n) :
    (∃ e : BraidGroup n ≃* ConfigBraidGroup n,
      ∀ j : Fin (n - 1), e (BraidGroup.σ j) = halfTwistClass j) ∧
      Subgroup.closure (Set.range (halfTwistClass (n := n))) = ⊤ ∧
        (3 ≤ n → ∃ x y : ConfigBraidGroup n, x * y ≠ y * x) :=
  sorry

/-- **Asphericity of the unordered configurations of the plane** (Fadell–Neuwirth,
Fox–Neuwirth). For `n ≥ 1` this space is path-connected, its higher homotopy groups vanish, and
so it is a `K(π₁, 1)`.

Catalogue: qt-thm-w-asphericity-of-the-unordered-configuration-space
First proved or stated (we believe): Fadell, Neuwirth (1962), Configuration spaces; Fox, Neuwirth (1962), The braid groups. -/
theorem unorderedConfigurationSpace_isEilenbergMacLane (n : ℕ) (hn : 1 ≤ n) :
    PathConnectedSpace (UnorderedConfigurationSpace (Fin n) ℂ) ∧
      ∀ x : UnorderedConfigurationSpace (Fin n) ℂ,
        IsEilenbergMacLaneOneB (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) x)
          (UnorderedConfigurationSpace (Fin n) ℂ) :=
  sorry

open ConfigPureBraidGroup in
/-- **Combing of pure braids.** The pure braids are the kernel of the map of the braids onto the
permutations; `P_1 = 1`; for `m ≥ 1` erasing the last strand, split by adjoining a straight one,
has as kernel the free group of rank `m` of the loops of the last point in the punctured plane,
so `P_{m+1} ≅ F_m ⋊ P_m`; hence `P_n` is an iterated semidirect product of free groups, and each
of its elements is a product `β_{n-1} ⋯ β_1` in one way only.

Catalogue: qt-thm-w-combing-of-the-pure-braid-group-iterated-semidir
First proved or stated (we believe): Markov (1945), Foundations of the algebraic theory of tresses; Artin (1947), Theory of braids. -/
theorem configPureBraidGroup_combing :
    (∀ n, 1 ≤ n →
      (∃ Φ : BraidGroup n ≃* ConfigBraidGroup n,
        (∀ j : Fin (n - 1), Φ (BraidGroup.σ j) = halfTwistClass j) ∧
          Injective (toBraid n) ∧
            (toBraid n).range = (PureBraidGroup n).map Φ.toMonoidHom) ∧
        Group.IsIteratedFreeSemidirect n (ConfigPureBraidGroup n) ∧
          ∀ x : ConfigPureBraidGroup n, ∃! b : Fin n → ConfigPureBraidGroup n,
            (∀ k, b k ∈ strandSubgroup n k) ∧ ((List.ofFn b).reverse).prod = x) ∧
      Subsingleton (ConfigPureBraidGroup 1) ∧
        ∀ m, 1 ≤ m →
          (eraseStrand m).comp (adjoinStrand m) = MonoidHom.id _ ∧
            Surjective (eraseStrand m) ∧ Injective (fibreHom m) ∧
              (eraseStrand m).ker = (fibreHom m).range ∧
                Nonempty (FreeGroup (Fin m) ≃* (eraseStrand m).ker) ∧
                  ∃ (φ : ConfigPureBraidGroup m →* MulAut (FreeGroup (Fin m)))
                    (ψ : FreeGroup (Fin m) →* ConfigPureBraidGroup (m + 1)),
                    Injective ψ ∧ ψ.range = (eraseStrand m).ker ∧
                      (∀ y x, ψ (φ y x) = adjoinStrand m y * ψ x * (adjoinStrand m y)⁻¹) ∧
                        ∃ e : FreeGroup (Fin m) ⋊[φ] ConfigPureBraidGroup m ≃*
                            ConfigPureBraidGroup (m + 1),
                          ∀ x y, e ⟨x, y⟩ = ψ x * adjoinStrand m y :=
  sorry

/-- **Faithfulness of the Artin representation.** For `n ≥ 1` Artin's endomorphisms are
automorphisms, exactly one homomorphism from the braid group to the automorphisms of the free
group of rank `n` sends the generators to them, and it is injective; so the braid group is
isomorphic to a subgroup of these automorphisms.

Catalogue: qt-thm-w-faithfulness-of-the-artin-representation-of-the
First proved or stated (we believe): Artin (1925), Theorie der Zöpfe. -/
theorem artinRepresentation_faithful (n : ℕ) (hn : 1 ≤ n) :
    (∀ i : Fin (n - 1), Bijective (artinEndomorphism i)) ∧
      (∃! ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)),
        ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) ∧
        (∀ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)),
          (∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) → Injective ρ) ∧
          ∃ K : Subgroup (MulAut (FreeGroup (Fin n))), Nonempty (BraidGroup n ≃* K) :=
  sorry

end Braid
