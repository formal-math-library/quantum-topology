import Canon.Skein.Cluster.FockGoncharov.Ensemble.OfSeed
import Canon.Lemmas.Cluster.IntegralSeeds

/-!
# The charts of the projection of a cluster ensemble

For a seed all of whose exchange numbers `ε_ab` are integers, the projection `p` of the cluster
ensemble pulls the character `X^v` of the `X`-torus of a seed `t` of the class back to the
character `A^(p_t v)` of its `A`-torus, where `p_t e_a = ∑_b ε_ab f_b`.  The file records this
chart formula, that it determines `p`, and its values for the seed of rank one (where `p` pulls
every character back to `1`) and for a seed of type `B₂` with a frozen index.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- When the exchange numbers of a seed are integers, the lattice map of its projection sends the
basis vector `e_a` to `∑_b ε_ab f_b`. -/
theorem exists_pLattice_basis_eq (s : LatticeSeed I Λ) (h : IntegralAll s) (a : I) :
    ∃ n : I → ℤ, (∀ b, (n b : ℚ) = s.toSeed.ε a b) ∧
      pLattice s (s.basis a) = ∑ b, n b • s.quasidualBasis b := by
  choose n hn using h a
  refine ⟨n, fun b => (hn b).symm, ?_⟩
  rw [pLattice_basis]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hn b, Int.floor_intCast]

/-- The projection of the cluster ensemble is the identity on the coordinate groupoid and satisfies
the chart formula at every seed of the class. -/
theorem isEnsembleMap_ensembleMap (s : LatticeSeed I Λ) (h : IntegralAll s) :
    IsEnsembleMap (ensembleMap s h) :=
  ⟨rfl, fun t v => pMap_character (seedAt t) v⟩

/-- A morphism `A_{|s|} → X_{|s|}` over the identity of the coordinate groupoid with the chart
formula is the projection of the cluster ensemble. -/
theorem isEnsembleMap_iff_eq_ensembleMap {s : LatticeSeed I Λ} (h : IntegralAll s)
    {F : (aPositiveSpace s).Hom (xPositiveSpace s)} :
    IsEnsembleMap F ↔ F = ensembleMap s h :=
  ⟨fun hF => hF.eq (isEnsembleMap_ensembleMap s h), fun hF => hF ▸ isEnsembleMap_ensembleMap s h⟩

omit [DecidableEq I] in
/-- The exchange numbers of a seed whose form vanishes are all zero. -/
theorem toSeed_ε_eq_zero_of_form_eq_zero {s : LatticeSeed I Λ} (hs : s.form = 0) (a b : I) :
    s.toSeed.ε a b = 0 := by
  show s.form (s.basis a) (s.basis b) * s.d b = 0
  rw [hs, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul]

/-- The lattice map of the projection of a seed whose form vanishes is zero. -/
theorem pLattice_eq_zero_of_form_eq_zero {s : LatticeSeed I Λ} (hs : s.form = 0) (v : Λ) :
    pLattice s v = 0 := by
  have h : pLattice s = 0 := s.basis.ext fun a => by
    rw [pLattice_basis, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [toSeed_ε_eq_zero_of_form_eq_zero hs, Int.floor_zero, zero_smul]
  rw [h, LinearMap.zero_apply]

/-- Over the class of a seed whose form vanishes, the projection of the cluster ensemble pulls
every character of an `X`-torus back to the character `A^0 = 1`. -/
theorem ensembleMap_pullback_character_of_form_eq_zero {s : LatticeSeed I Λ}
    (h : IntegralAll s) (hs : s.form = 0) (t : ClusterModularGroupoid.Component s) (v : Λ) :
    PositiveMap.pullback ((ensembleMap s h).m.app t) ((seedAt t).xPositive.character v) =
      (seedAt t).aPositive.character 0 := by
  have h0 : pLattice (seedAt t) v = 0 :=
    pLattice_eq_zero_of_form_eq_zero
      (of_mem_component (fun u => u.form = 0) form_eq_zero_iff_of_clusterStep hs t) v
  exact (pMap_character (seedAt t) v).trans (congrArg (seedAt t).aPositive.character h0)

end ClusterEnsemble.LatticeSeed

namespace ClusterEnsemble

open LatticeSeed

/-- The lattice map of the projection of `frozenB2` sends `e_0` to `2 f_1`: `ε_01 = 2`. -/
theorem pLattice_frozenB2_zero :
    pLattice frozenB2.toLatticeSeed (frozenB2.toLatticeSeed.basis 0) =
      (2 : ℤ) • frozenB2.toLatticeSeed.quasidualBasis 1 := by
  have h00 : frozenB2.toLatticeSeed.toSeed.ε 0 0 = 0 := by
    rw [toSeed_toLatticeSeed_ε]; rfl
  have h01 : frozenB2.toLatticeSeed.toSeed.ε 0 1 = 2 := by
    rw [toSeed_toLatticeSeed_ε]; rfl
  rw [pLattice_basis, Fin.sum_univ_two, h00, h01, Int.floor_zero, zero_smul, zero_add,
    show ⌊(2 : ℚ)⌋ = 2 from Int.floor_ofNat 2]

/-- The lattice map of the projection of `frozenB2` sends `e_1` to `-f_0`: `ε_10 = -1`. -/
theorem pLattice_frozenB2_one :
    pLattice frozenB2.toLatticeSeed (frozenB2.toLatticeSeed.basis 1) =
      -frozenB2.toLatticeSeed.quasidualBasis 0 := by
  have h10 : frozenB2.toLatticeSeed.toSeed.ε 1 0 = -1 := by
    rw [toSeed_toLatticeSeed_ε]; rfl
  have h11 : frozenB2.toLatticeSeed.toSeed.ε 1 1 = 0 := by
    rw [toSeed_toLatticeSeed_ε]; rfl
  rw [pLattice_basis, Fin.sum_univ_two, h10, h11, Int.floor_zero, zero_smul, add_zero,
    show ⌊(-1 : ℚ)⌋ = -1 by norm_num, neg_one_smul]

end ClusterEnsemble
