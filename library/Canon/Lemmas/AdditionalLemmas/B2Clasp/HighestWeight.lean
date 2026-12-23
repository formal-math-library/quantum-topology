import Canon.Lemmas.ComplementaryLemmas.QuantumFundamental.Uniqueness
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.FurtherNotions.B2Clasp

/-!
# The irreducible modules of `U_q(sp_4)` by their highest weights

The module `V(aλ₁ + bλ₂)` is defined as the simple quotient of a Verma module.  It is the
irreducible representation with a highest weight vector of the weight `aλ₁ + bλ₂`.

## Main results

* `AdditionalLemmas.B2Clasp.nonempty_iso_simpleRep_iff`
-/

open CategoryTheory FurtherNotions.B2Clasp QuantumGroup

namespace AdditionalLemmas.B2Clasp

variable {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **The irreducible module of highest weight `aλ₁ + bλ₂`.**  A representation is isomorphic to
`V(aλ₁ + bλ₂)` exactly when it is irreducible and has a non-zero vector that `E₁` and `E₂` kill, on
which `K₁` is `q ^ a` and `K₂` is `q ^ (2b)`. -/
theorem nonempty_iso_simpleRep_iff
    (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) (x : Fin 2 → ℕ) :
    Nonempty (M ≅ simpleRep q x) ↔ Simple M ∧ ∃ v : M.V, v ≠ 0 ∧
      (∀ i, M.ρ (Uq.E K q _ i) v = 0) ∧
      M.ρ (Uq.K K q _ (Finsupp.single 0 1)) v = ((q ^ x 0 : Kˣ) : K) • v ∧
      M.ρ (Uq.K K q _ (Finsupp.single 1 1)) v = ((q ^ (2 * x 1) : Kˣ) : K) • v := by
  constructor
  · rintro ⟨e⟩
    have hs := isSimpleModule_simpleModule (wt := CartanDatum.typeB2.weight fun i => x i)
      (Uq.serreDatum_wt_ne_one hq.out (LatticeDatum.separates_rootLattice _
        CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1))
    obtain ⟨hv, hK, hE⟩ := isHighestWeightVector_simpleVac q
      (RootDatum.rootLattice CartanDatum.typeB2) (CartanDatum.typeB2.weight fun i => x i)
    have hS : Simple (simpleRep q x) := (Hopf.FDRep.simple_iff _).2 ⟨⟨_, 0, hv⟩, fun W hW => by
      let N : Submodule (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))
          (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
            (CartanDatum.typeB2.weight fun i => x i)) :=
        { W with smul_mem' := fun a _ hw => hW a _ hw }
      exact (eq_bot_or_eq_top N).imp
        (fun h : N = ⊥ => SetLike.ext fun w => SetLike.ext_iff.1 h w)
        fun h : N = ⊤ => SetLike.ext fun w => SetLike.ext_iff.1 h w⟩
    have hρ (a) (w : (simpleRep q x).V) :
        M.ρ a (e.inv.1 w) = e.inv.1 ((simpleRep q x).ρ a w) :=
      (LinearMap.congr_fun (e.inv.2 a) w).symm
    refine ⟨Simple.of_iso e, e.inv.1 (simpleVac q _ _), fun h => hv ?_, fun i => ?_, ?_, ?_⟩
    · exact (LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) _).symm.trans
        ((congrArg e.hom.1 h).trans (map_zero _))
    · exact (hρ _ _).trans ((congrArg e.inv.1 (hE i)).trans (map_zero _))
    · refine (hρ _ _).trans ((congrArg e.inv.1 ((hK _).trans ?_)).trans (map_smul _ _ _))
      rw [CartanDatum.weight_single]
      congr 1
      simp [CartanDatum.typeB2, ← zpow_natCast]
    · refine (hρ _ _).trans ((congrArg e.inv.1 ((hK _).trans ?_)).trans (map_smul _ _ _))
      rw [CartanDatum.weight_single]
      congr 1
      simp [CartanDatum.typeB2, ← zpow_natCast]
  · rintro ⟨hM, v, hv, hE, h0, h1⟩
    obtain ⟨hn, hs⟩ := (Hopf.FDRep.simple_iff M).1 hM
    obtain ⟨e⟩ := ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 M
      (fun W hW h => (hs W h).resolve_left hW) (fun i => x i) hv hE
      (Fin.forall_fin_two.2 ⟨by simpa [CartanDatum.typeB2, ← zpow_natCast] using h0,
        by simpa [CartanDatum.typeB2, ← zpow_natCast] using h1⟩)
    exact ⟨Hopf.FDRep.isoOfLinearEquiv (M := M) (N := simpleRep q x) (e.restrictScalars K)
      fun a => LinearMap.ext fun v => e.map_smul a v⟩

end AdditionalLemmas.B2Clasp
