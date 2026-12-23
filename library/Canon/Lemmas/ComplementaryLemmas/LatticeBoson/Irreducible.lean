import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Algebra

/-!
# The sectors are irreducible

Each sector of a lattice of rank one is an irreducible representation of its chiral algebra, and
different sectors are not isomorphic.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable (N : ℕ) [NeZero N]

/-- A subspace which is stable under the zero mode of the current contains, with each vector, a
vector of one momentum. -/
theorem exists_single_mem {M : Submodule ℂ FockSum}
    (hM : ∀ v ∈ M, currentMode (root N) 0 v ∈ M) {v : FockSum} (hv : v ∈ M) (hv0 : v ≠ 0) :
    ∃ j ∈ v.support, ∃ f ≠ 0, Finsupp.single j f ∈ M := by
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hv0
    let w := currentMode (root N) 0 v - (j / root N : ℂ) • v
    have hw : ∀ i, w i = ((i - j) / root N : ℂ) • v i := fun i => by
      rw [Finsupp.sub_apply, currentMode_zero_apply, Finsupp.smul_apply, ← sub_smul, sub_div]
    have hwM : w ∈ M := M.sub_mem (hM v hv) (M.smul_mem _ hv)
    have hsub : w.support ⊆ v.support.erase j := fun i hi => by
      rw [Finsupp.mem_support_iff, hw] at hi
      refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (right_ne_zero_of_smul hi)⟩
      rintro rfl
      exact hi (by rw [sub_self, zero_div, zero_smul])
    by_cases hw0 : w = 0
    · refine ⟨j, hj, v j, Finsupp.mem_support_iff.1 hj, ?_⟩
      rwa [← show v = Finsupp.single j (v j) from Finsupp.ext fun i => ?_]
      rcases eq_or_ne i j with rfl | hij
      · rw [Finsupp.single_eq_same]
      · have h := hw i
        rw [hw0, Finsupp.zero_apply, eq_comm] at h
        rw [Finsupp.single_eq_of_ne hij]
        refine (smul_eq_zero.1 h).resolve_left (div_ne_zero ?_ (root_ne_zero N))
        exact sub_ne_zero.2 (Int.cast_injective.ne hij)
    · obtain ⟨i, hi, f, hf⟩ := ih _ (hn ▸ (Finset.card_le_card hsub).trans_lt
        (Finset.card_erase_lt_of_mem hj)) hwM hw0 rfl
      exact ⟨i, Finset.mem_of_mem_erase (hsub hi), f, hf⟩

/-- A nonzero subspace of a sector which is stable under the current and the vertex operators is the
whole sector. -/
theorem sector_le_of_mem {M : Submodule ℂ FockSum} (hM : ∀ n, ∀ v ∈ M, currentMode (root N) n v ∈ M)
    (hM' : ∀ i n : ℤ, ∀ v ∈ M, vertexMode (root N) (2 * N) (2 * N * i) n v ∈ M) {k : ZMod (2 * N)}
    {v : FockSum} (hv : v ∈ M) (hvk : v ∈ sector N k) (hv0 : v ≠ 0) : sector N k ≤ M := by
  obtain ⟨j, hj, f, hf0, hf⟩ := exists_single_mem N (hM 0) hv hv0
  have h : ∀ (j : ℤ) n, ∀ g ∈ M.comap (Finsupp.lsingle j), mode (j / root N) n g ∈
      M.comap (Finsupp.lsingle j) := fun j n g hg => by
    rw [Submodule.mem_comap, Finsupp.lsingle_apply, ← currentMode_single]
    exact hM n _ hg
  have h1 : Finsupp.single j 1 ∈ M := one_mem_of_mode_mem (j / root N) (h j) hf hf0
  refine sector_le N fun i hi g => ?_
  obtain ⟨l, hl⟩ : ((2 * N : ℕ) : ℤ) ∣ i - j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hi,
      show (j : ZMod (2 * N)) = k from hvk hj, sub_self]
  have h2 := hM' l (-1 - l * j) _ h1
  have hN := two_mul_ne_zero' N
  rw [vertexMode_single, cocycle, if_pos (dvd_mul_right _ _), one_smul, mul_assoc _ l j,
    Int.mul_ediv_cancel_left _ hN, show -(-1 - l * j) - 1 - l * j = (0 : ℕ) by push_cast; ring,
    expMode_one, creation_zero, show j + 2 * N * l = i by push_cast at hl; linarith] at h2
  have h3 := eq_top_of_mode_mem (i / root N) (W := M.comap (Finsupp.lsingle i)) h2 (h i)
  have h4 : g ∈ M.comap (Finsupp.lsingle i) := h3 ▸ Submodule.mem_top
  exact h4

/-- The state of the current. -/
def currentState : sector N 0 := ⟨Finsupp.single 0 (X 0), by
  have h := single_mem_sector N 0 (X 0)
  rwa [Int.cast_zero] at h⟩

/-- The state of a vertex operator whose charge lies in the lattice. -/
def vertexState (i : ℤ) : sector N 0 := ⟨Finsupp.single (2 * N * i) 1, by
  have h := single_mem_sector N (2 * N * i) 1
  rwa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨i, by push_cast; rfl⟩] at h⟩

theorem coe_ncoeff_action_currentState (k : ZMod (2 * N)) (n : ℤ) (v : sector N k) :
    (ncoeff (action N k (currentState N)) n v : FockSum) = currentMode (root N) n v := by
  rw [coe_ncoeff_action, currentState, stateField_current, ncoeff_currentField]

theorem coe_ncoeff_action_vertexState (k : ZMod (2 * N)) (i n : ℤ) (v : sector N k) :
    (ncoeff (action N k (vertexState N i)) n v : FockSum) =
      vertexMode (root N) (2 * N) (2 * N * i) n v := by
  rw [coe_ncoeff_action, vertexState, stateField_single_one, ncoeff_vertexField]

theorem isRepresentation_action (k : ZMod (2 * N)) :
    (latticeAlgebra N).IsRepresentation (action N k) := by
  refine ⟨fun n => LinearMap.ext fun v => Subtype.ext ?_, borcherdsIdentity_action N k⟩
  rw [coe_ncoeff_action, latticeAlgebra, stateField_vacuum, ncoeff_identity]
  split_ifs <;> rfl

instance (k : ZMod (2 * N)) : Nontrivial (sector N k) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  exact ⟨⟨_, single_mem_sector N j 1⟩, 0, fun h =>
    one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Subtype.val h))⟩

theorem isIrreducible_action (k : ZMod (2 * N)) : ChiralAlgebra.IsIrreducible (action N k) := by
  refine ⟨inferInstance, fun M hM => or_iff_not_imp_left.2 fun h0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := M.ne_bot_iff.1 h0
  have h := sector_le_of_mem N (M := M.map (sector N k).subtype) (v := v) (k := k) ?_ ?_
    (Submodule.mem_map_of_mem hv) v.2 (by simpa using hv0)
  · refine (Submodule.eq_top_iff').2 fun w => ?_
    obtain ⟨w', hw', h'⟩ := Submodule.mem_map.1 (h w.2)
    rwa [← Subtype.ext h']
  · rintro n _ ⟨w, hw, rfl⟩
    exact ⟨_, hM (currentState N) n w hw, coe_ncoeff_action_currentState N k n w⟩
  · rintro i n _ ⟨w, hw, rfl⟩
    exact ⟨_, hM (vertexState N i) n w hw, coe_ncoeff_action_vertexState N k i n w⟩

theorem coe_ncoeff_action_conformalVector (k : ZMod (2 * N)) (n : ℤ) (v : sector N k) :
    (ncoeff (action N k (latticeAlgebra N).conformalVector) n v : FockSum) =
      ncoeff (stateField N conformal) n v :=
  coe_ncoeff_action N k _ n v

theorem finiteDimensional_eigenspace_action (k : ZMod (2 * N)) (μ : ℂ) : FiniteDimensional ℂ
    (Module.End.eigenspace (ncoeff (action N k (latticeAlgebra N).conformalVector) 1) μ) := by
  have := finiteDimensional_eigenspace N μ
  refine Module.Finite.of_injective (LinearMap.codRestrict
    (Module.End.eigenspace (ncoeff (stateField N conformal) 1) μ)
    ((sector N k).subtype ∘ₗ Submodule.subtype _) fun v => ?_) fun v w h => ?_
  · rw [Module.End.mem_eigenspace_iff]
    have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 v.2)
    rwa [coe_ncoeff_action_conformalVector] at h
  · have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')

/-- A mode of a state of weight `h` changes the weight. -/
theorem ncoeff_conformal_one_stateField {a : FockSum} {h : ℂ}
    (ha : ncoeff (stateField N conformal) 1 a = h • a) (m : ℤ) (v : FockSum) :
    ncoeff (stateField N conformal) 1 (ncoeff (stateField N a) m v) =
      ncoeff (stateField N a) m (ncoeff (stateField N conformal) 1 v) +
        (h - m - 1) • ncoeff (stateField N a) m v := by
  have hb := (isLocal_stateField N conformal a).borcherds 1 m 0 v
  simp only [← stateField_ncoeff, zero_add, commutatorExpansion_zero] at hb
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_] at hb
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, sub_zero,
      Ring.choose_zero_right, Ring.choose_one_right, one_smul, one_smul, ncoeff_conformal_zero,
      ncoeff_stateField_translationSum, ha, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply] at hb
    rw [← sub_eq_iff_eq_add', ← hb, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, add_sub_cancel_left, ← Int.cast_smul_eq_zsmul ℂ, ← add_smul]
    congr 1
    push_cast
    ring
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hj2
    refine hj ?_
    dsimp only
    rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      zero_smul]

/-- Each sector has a highest weight vector. -/
theorem exists_isHighestWeightVector_action (k : ZMod (2 * N)) :
    ∃ v h, (latticeAlgebra N).IsHighestWeightVector (action N k) v h := by
  obtain ⟨j, hj, hmin⟩ := (InvImage.wf Int.natAbs wellFounded_lt).has_min
    {j : ℤ | (j : ZMod (2 * N)) = k} (ZMod.intCast_surjective k)
  rw [Set.mem_ofPred_eq] at hj
  subst hj
  have hv : ncoeff (stateField N conformal) 1 (Finsupp.single j 1) =
      (weight N j 0 : ℂ) • Finsupp.single j 1 := by
    have h := ncoeff_conformal_one_monomial N j 0
    rwa [monomial_zero', C_1] at h
  refine ⟨⟨_, single_mem_sector N j 1⟩, weight N j 0, fun h => ?_, Subtype.ext ?_,
    fun a ha haω n hn => Subtype.ext ?_⟩
  · exact one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Subtype.val h))
  · rw [coe_ncoeff_action_conformalVector, hv]
    rfl
  · have haω' := congrArg Subtype.val haω
    rw [latticeAlgebra, coe_ncoeff_action] at haω'
    have h := ncoeff_conformal_one_stateField N haω' (n + ha - 1) (Finsupp.single j 1)
    rw [hv, map_smul, ← add_smul] at h
    rw [Submodule.coe_zero, coe_ncoeff_action]
    refine Finsupp.ext fun i => MvPolynomial.ext _ _ fun s => ?_
    by_cases hi : (i : ZMod (2 * N)) = j
    · refine coeff_eq_zero_of_ncoeff_conformal_one N h fun h' => ?_
      have h1 : weight N i s = weight N j 0 - n := by
        have h2 : (weight N i s : ℂ) = ((weight N j 0 - n : ℚ) : ℂ) := by
          rw [h']
          push_cast
          ring
        exact_mod_cast h2
      have h2 : (j : ℚ) ^ 2 ≤ i ^ 2 := by
        have h3 : j ^ 2 ≤ i ^ 2 := sq_le_sq.2 (by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
          exact_mod_cast not_lt.1 (hmin i hi))
        exact_mod_cast h3
      have h3 : (j : ℚ) ^ 2 / (4 * N) ≤ i ^ 2 / (4 * N) := by gcongr
      have h4 : (0 : ℚ) < n := Int.cast_pos.2 hn
      have h5 : (0 : ℚ) ≤ level s := Nat.cast_nonneg _
      rw [weight, weight, map_zero, Nat.cast_zero] at h1
      linarith
    · have h1 := (Finsupp.mem_supported' ℂ _).1 (ncoeff_stateField_mem_of_mem_zero N a.2
        (n + ha - 1) _ (single_mem_sector N j 1)) i hi
      rw [h1]
      rfl

/-- Different sectors are not isomorphic. -/
theorem eq_of_intertwining {k l : ZMod (2 * N)} (f : sector N k ≃ₗ[ℂ] sector N l)
    (hf : ∀ a n, f.toLinearMap ∘ₗ ncoeff (action N k a) n = ncoeff (action N l a) n ∘ₗ f) :
    k = l := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  let v : sector N j := ⟨_, single_mem_sector N j 1⟩
  have hv : (f v : FockSum) ≠ 0 := fun h => one_ne_zero (Finsupp.single_eq_zero.1
    (congrArg Subtype.val ((map_eq_zero_iff f f.injective).1 (Subtype.ext h) : v = 0)))
  have h : currentMode (root N) 0 (f v) = (j / root N : ℂ) • (f v : FockSum) := by
    have h1 := LinearMap.congr_fun (hf (currentState N) 0) v
    have h2 : ncoeff (action N j (currentState N)) 0 v = (j / root N : ℂ) • v := Subtype.ext (by
      rw [coe_ncoeff_action_currentState, currentMode_single, mode_zero, ← Finsupp.smul_single]
      rfl)
    rw [LinearMap.comp_apply, h2, map_smul, LinearMap.comp_apply] at h1
    rw [← coe_ncoeff_action_currentState]
    exact (congrArg Subtype.val h1).symm
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hv
  have h1 := DFunLike.congr_fun h i
  rw [currentMode_zero_apply, Finsupp.smul_apply, ← sub_eq_zero, ← sub_smul, ← sub_div] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_right hi
  have h3 := (div_eq_zero_iff.1 h2).resolve_right (root_ne_zero N)
  rw [← Int.cast_injective (sub_eq_zero.1 h3)]
  exact (f v).2 (Finsupp.mem_support_iff.2 hi)

end ComplementaryLemmas.LatticeBoson
