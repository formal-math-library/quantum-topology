import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Virasoro
import Mathlib.Data.ZMod.Basic

/-!
# The sectors of a lattice of rank one

The momenta of the sum of the Fock spaces that are congruent to `k` modulo the lattice `√(2N) ℤ`
span a sector. The fields of the vectors of the lattice act on each sector.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

section Restrict

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The field on a subspace which is stable under its modes. -/
def restrict (A : VertexOperator ℂ W) (M : Submodule ℂ W)
    (h : ∀ n, ∀ v ∈ M, ncoeff A n v ∈ M) : VertexOperator ℂ M :=
  VertexOperator.of_coeff (fun k => (ncoeff A (-k - 1)).restrict (h _)) fun v => by
    obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero A v
    refine ⟨-N - 1, fun k hk => ?_⟩
    by_contra hlt
    exact hk (Subtype.ext (hN _ (by omega)))

theorem coe_ncoeff_restrict (A : VertexOperator ℂ W) (M : Submodule ℂ W)
    (h : ∀ n, ∀ v ∈ M, ncoeff A n v ∈ M) (n : ℤ) (v : M) :
    (ncoeff (restrict A M h) n v : W) = ncoeff A n v := by
  rw [restrict, ncoeff_of_coeff, LinearMap.coe_restrict_apply, neg_sub, sub_neg_eq_add,
    add_sub_cancel_left]

end Restrict

variable (N : ℕ)

theorem currentMode_zero_apply (v : FockSum) (j : ℤ) :
    currentMode (root N) 0 v j = (j / root N : ℂ) • v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, smul_add]
  | single i f =>
    rw [currentMode_single, mode_zero]
    rcases eq_or_ne i j with rfl | h
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h.symm, Finsupp.single_eq_of_ne h.symm, smul_zero]

/-- The vectors whose momenta are congruent to `k` modulo the lattice. -/
def sector (k : ZMod (2 * N)) : Submodule ℂ FockSum :=
  Finsupp.supported Fock ℂ {j : ℤ | (j : ZMod (2 * N)) = k}

instance (k : ZMod (2 * N)) : AddCommGroup (sector N k) := Submodule.addCommGroup _

theorem exists_eq_of_cast_eq_zero {j : ℤ} (hj : (j : ZMod (2 * N)) = 0) :
    ∃ i : ℤ, j = 2 * N * i := by
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j (2 * N)).1 hj
  exact ⟨i, by rw [hi]; push_cast; rfl⟩

theorem single_mem_sector (j : ℤ) (f : Fock) : Finsupp.single j f ∈ sector N j :=
  Finsupp.single_mem_supported ℂ f rfl

/-- A subspace which contains the vectors of one momentum contains the sector. -/
theorem sector_le {k : ZMod (2 * N)} {U : Submodule ℂ FockSum}
    (h : ∀ j : ℤ, (j : ZMod (2 * N)) = k → ∀ f, Finsupp.single j f ∈ U) : sector N k ≤ U :=
  fun v hv => by
    rw [← v.sum_single]
    exact U.sum_mem fun j hj => h j (hv hj) _

variable [NeZero N]

/-- The zero mode of a current on the vector of a state. -/
theorem currentMode_zero_stateField (a v : FockSum) (n : ℤ) :
    currentMode (root N) 0 (ncoeff (stateField N a) n v) =
      ncoeff (stateField N a) n (currentMode (root N) 0 v) +
        ncoeff (stateField N (currentMode (root N) 0 a)) n v := by
  have h := (isLocal_stateField N (Finsupp.single 0 (X 0)) a).borcherds 0 n 0 v
  simp only [← stateField_ncoeff, zero_add, commutatorExpansion_zero] at h
  rw [stateField_current] at h
  simp only [ncoeff_currentField] at h
  rw [finsum_eq_single _ 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul],
    Ring.choose_zero_right, one_smul, Nat.cast_zero, sub_zero, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h
  rw [h, add_sub_cancel]

/-- The momenta add up. -/
theorem ncoeff_stateField_single_apply (i j k : ℤ) (f g : Fock) (n : ℤ) (hk : k ≠ i + j) :
    ncoeff (stateField N (Finsupp.single i f)) n (Finsupp.single j g) k = 0 := by
  have h := DFunLike.congr_fun
    (currentMode_zero_stateField N (Finsupp.single i f) (Finsupp.single j g) n) k
  rw [currentMode_zero_apply, currentMode_single, currentMode_single, mode_zero, mode_zero,
    ← Finsupp.smul_single, ← Finsupp.smul_single, map_smul, map_smul, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, ← add_smul,
    ← sub_eq_zero, ← sub_smul] at h
  refine (smul_eq_zero.1 h).resolve_left ?_
  rw [← add_div, ← sub_div]
  refine div_ne_zero ?_ (root_ne_zero N)
  norm_cast
  omega

theorem ncoeff_stateField_mem_sector {k l : ZMod (2 * N)} {a v : FockSum} (ha : a ∈ sector N k)
    (hv : v ∈ sector N l) (n : ℤ) : ncoeff (stateField N a) n v ∈ sector N (k + l) := by
  have h : sector N k ≤ Submodule.comap ((LinearMap.proj n ∘ₗ ncoeff ∘ₗ stateField N).flip v)
      (sector N (k + l)) := sector_le N fun i hi f => by
    have h' : sector N l ≤ Submodule.comap (ncoeff (stateField N (Finsupp.single i f)) n)
        (sector N (k + l)) := sector_le N fun j hj g => by
      refine (Finsupp.mem_supported' ℂ _).2 fun m hm => ?_
      refine ncoeff_stateField_single_apply N i j m f g n fun h => hm ?_
      rw [Set.mem_ofPred_eq, h, Int.cast_add, hi, hj]
    exact h' hv
  exact h ha

theorem ncoeff_stateField_mem_of_mem_zero {k : ZMod (2 * N)} {a : FockSum} (ha : a ∈ sector N 0)
    (n : ℤ) (v : FockSum) (hv : v ∈ sector N k) : ncoeff (stateField N a) n v ∈ sector N k := by
  have h := ncoeff_stateField_mem_sector N ha hv n
  rwa [zero_add] at h

/-- The fields of the vectors of the lattice on a sector. -/
def action (k : ZMod (2 * N)) : sector N 0 →ₗ[ℂ] VertexOperator ℂ (sector N k) where
  toFun a := restrict (stateField N a) (sector N k) (ncoeff_stateField_mem_of_mem_zero N a.2)
  map_add' a b := by
    refine HVertexOperator.coeff_inj (funext fun n => LinearMap.ext fun v => Subtype.ext ?_)
    rw [coeff_eq_ncoeff, coeff_eq_ncoeff, coe_ncoeff_restrict, map_add, Pi.add_apply,
      LinearMap.add_apply, Submodule.coe_add, Submodule.coe_add, coe_ncoeff_restrict,
      coe_ncoeff_restrict, map_add, map_add, Pi.add_apply, LinearMap.add_apply]
  map_smul' c a := by
    refine HVertexOperator.coeff_inj (funext fun n => LinearMap.ext fun v => Subtype.ext ?_)
    rw [coeff_eq_ncoeff, coeff_eq_ncoeff, coe_ncoeff_restrict, map_smul, Pi.smul_apply,
      LinearMap.smul_apply, Submodule.coe_smul, Submodule.coe_smul, coe_ncoeff_restrict, map_smul,
      map_smul, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]

theorem coe_ncoeff_action (k : ZMod (2 * N)) (a : sector N 0) (n : ℤ) (v : sector N k) :
    (ncoeff (action N k a) n v : FockSum) = ncoeff (stateField N a) n v :=
  coe_ncoeff_restrict _ _ (ncoeff_stateField_mem_of_mem_zero N a.2) n v

/-- Each sector is a representation of the vectors of the lattice. -/
theorem borcherdsIdentity_action (k : ZMod (2 * N)) :
    BorcherdsIdentity (action N 0) (action N k) := fun a b v m n r => by
  have h := borcherdsIdentity_stateField N a b v m n r
  have hf : Function.Injective (sector N k).subtype.toAddMonoidHom := Subtype.val_injective
  refine hf ?_
  rw [AddMonoidHom.map_finsum_of_injective _ hf, AddMonoidHom.map_finsum_of_injective _ hf]
  simpa [coe_ncoeff_action] using h

end ComplementaryLemmas.LatticeBoson
