import Canon.Braid.Artin.Statements
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.ConfigBraidGroup
import Canon.Lemmas.ConfigurationSpace.Covering

/-!
# Proofs of Artin's theorems on the braid groups

The presentation, asphericity, combing and faithfulness.
-/

open Function MulOpposite
open scoped unitInterval

namespace Braid

/-- **Artin's presentation.**

Route: the braid group of the punctured disc is the presented one
(`Braid.exists_braidGroup_hom_bijective`), and it is the fundamental group of the configurations
(`ConfigurationSpace.exists_hom_bijective_natTuple`). For `n ≥ 3` the permutations of the first
two generators do not commute (`Braid.BraidGroup.toPerm`). -/
theorem braidGroup_equiv_configBraidGroup_proved (n : ℕ) (_hn : 1 ≤ n) :
    (∃ e : BraidGroup n ≃* ConfigBraidGroup n,
      ∀ j : Fin (n - 1), e (BraidGroup.σ j) = halfTwistClass j) ∧
      Subgroup.closure (Set.range (halfTwistClass (n := n))) = ⊤ ∧
        (3 ≤ n → ∃ x y : ConfigBraidGroup n, x * y ≠ y * x) := by
  obtain ⟨Φ, hΦ, -⟩ := exists_mulEquiv_configBraidGroup n
  refine ⟨⟨Φ, hΦ⟩, eq_top_iff.2 ?_, fun h3 => ⟨Φ (BraidGroup.σ ⟨0, by omega⟩),
    Φ (BraidGroup.σ ⟨1, by omega⟩), fun h => ?_⟩⟩
  rotate_left
  · rw [← map_mul, ← map_mul] at h
    have hp := congrArg (fun b => BraidGroup.toPerm n b ⟨0, by omega⟩) (Φ.injective h)
    simp [BraidGroup.toPerm, BraidGroup.lift_σ, BraidGroup.adjSwap, Equiv.swap_apply_def,
      Fin.ext_iff] at hp
  rw [← (MonoidHom.range_eq_top.2 Φ.surjective : Φ.toMonoidHom.range = ⊤), MonoidHom.range_eq_map]
  refine ((congrArg (Subgroup.map Φ.toMonoidHom)
    (PresentedGroup.closure_range_of _).symm).trans (MonoidHom.map_closure _ _)).trans_le
      (Subgroup.closure_mono ?_)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨j, (hΦ j).symm⟩

/-- **Asphericity of the unordered configurations of the plane.**

Route: the ordered configurations are aspherical by induction along forgetting the last point
(`ConfigurationSpace.subsingleton_homotopyGroup`), with the punctured plane, the fibre, aspherical
since it has a contractible covering (`PuncturedPlane.subsingleton_homotopyGroup`); they cover the
unordered ones (`UnorderedConfigurationSpace.isCoveringMap_mk`), and a covering keeps the higher
homotopy groups (`IsCoveringMap.subsingleton_homotopyGroup_iff`). Departure: in place of the
fibration of Fadell and Neuwirth and its long exact sequence of homotopy groups, the last point
follows a given homotopy of the others (`ConfigurationSpace.exists_transport`). -/
theorem unorderedConfigurationSpace_isEilenbergMacLane_proved (n : ℕ) (_hn : 1 ≤ n) :
    PathConnectedSpace (UnorderedConfigurationSpace (Fin n) ℂ) ∧
      ∀ x : UnorderedConfigurationSpace (Fin n) ℂ,
        IsEilenbergMacLaneOneB (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) x)
          (UnorderedConfigurationSpace (Fin n) ℂ) := by
  have hp := UnorderedConfigurationSpace.pathConnectedSpace_complex n
  refine ⟨hp, fun x => ⟨hp, fun y =>
    ⟨⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _⟩, fun k hk => ?_⟩⟩⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact UnorderedConfigurationSpace.subsingleton_homotopyGroup_complex n (Fin k) y

open ConfigPureBraidGroup in
/-- **Combing of pure braids.**

Route: the kernel of erasing the last strand is the fundamental group of the fibre
(`Braid.ConfigPureBraidGroup.ker_eraseStrand`, `fibreHom_injective`), which is free
(`PuncturedPlane.exists_mulEquiv_freeGroup`); the factorisation is that of a tower of split
surjections (`MonoidHom.existsUnique_prod_of_split`). -/
theorem configPureBraidGroup_combing_proved :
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
                          ∀ x y, e ⟨x, y⟩ = ψ x * adjoinStrand m y := by
  refine ⟨fun n _ => ?_, subsingleton_one, fun m _ =>
    ⟨MonoidHom.ext (eraseStrand_adjoinStrand m),
      fun x => ⟨adjoinStrand m x, eraseStrand_adjoinStrand m x⟩, fibreHom_injective m,
      ker_eraseStrand m, nonempty_freeGroup_mulEquiv_ker m, exists_semidirect m⟩⟩
  obtain ⟨Φ, hΦ, hrange⟩ := exists_mulEquiv_configBraidGroup n
  exact ⟨⟨Φ, hΦ, op_injective.comp
    ((ConfigurationSpace.map_mk_injective (orderedBase n)).comp unop_injective), hrange⟩,
    isIteratedFreeSemidirect n, existsUnique_strand_factors n⟩

/-- **Faithfulness of the Artin representation.**

Route: as in the source. Artin's maps are automorphisms (`Braid.artinEndomorphism_bijective`) and
give a representation (`Braid.exists_artinRepresentation`). Dehornoy's theorem, part (a), is
`Braid.BraidGroup.eq_one_or_exists_pos`: a braid is trivial, or it or its inverse has a word in
which the first generator that occurs is only positive. The source's lemma, that such a word acts
nontrivially, is `Braid.BraidGroup.artinAction_mk_mk_ne_one_of_pos`. Departure: the image of this
generator is shown to end in its inverse, as in Larue's proof, where the source counts occurrences;
and the braids act on countably many letters first (`Braid.map_val_artinRepresentation`). -/
theorem artinRepresentation_faithful_proved (n : ℕ) (_hn : 1 ≤ n) :
    (∀ i : Fin (n - 1), Bijective (artinEndomorphism i)) ∧
      (∃! ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)),
        ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) ∧
        (∀ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)),
          (∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) → Injective ρ) ∧
          ∃ K : Subgroup (MulAut (FreeGroup (Fin n))), Nonempty (BraidGroup n ≃* K) := by
  obtain ⟨ρ, hρ⟩ := exists_artinRepresentation n
  exact ⟨artinEndomorphism_bijective, ⟨ρ, hρ, fun ρ' h => PresentedGroup.ext fun i =>
    MulEquiv.ext fun x => (h i x).trans (hρ i x).symm⟩,
    fun _ h => artinRepresentation_injective h,
    _, ⟨MonoidHom.ofInjective (artinRepresentation_injective hρ)⟩⟩

end Braid
