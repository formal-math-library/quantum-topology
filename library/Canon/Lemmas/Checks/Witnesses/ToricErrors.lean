import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.Lemmas.ToricCode.Operators
import Canon.ToricCode.RandomBond

/-!
# Errors and their recovery on the encoded states of the toric code

Dennis, Kitaev, Landahl and Preskill (*Topological quantum memory*, Section 2) say what errors and
recovery do to an encoded state: a logical error preserves the code subspace and acts nontrivially
on it; recovery from a syndrome returns the damaged state to the code subspace; and the encoded
state is undamaged when error and correction differ by a boundary. The library defines logical
errors, decoders and their failure by the stabilizer group and by homology. Here each of these
definitions is shown to be the corresponding statement about encoded states.

* `Checks.ToricErrors.isLogicalError_iff`: logical errors.
* `Checks.ToricErrors.isPerfectSyndromeDecoder_iff`: decoders for perfect syndromes.
* `Checks.ToricErrors.memoryFailureProbability_eq`,
  `Checks.ToricErrors.perfectSyndromeFailureProbability_eq`: recovery fails when the encoded states
  are not restored.
-/

namespace Checks.ToricErrors

open Quantum CombinatorialMapB ToricCode

/-! ### Chains -/

/-- A chain outside a space of chains meets some chain oddly that all members of the space meet
evenly. -/
theorem exists_dotProduct_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι → ZMod 2} (hx : x ∉ S) :
    ∃ z : ι → ZMod 2, (∀ y ∈ S, y ⬝ᵥ z = 0) ∧ x ⬝ᵥ z = 1 := by
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have h (y : ι → ZMod 2) : y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y :=
    (f.pi_apply_eq_sum_univ y).symm
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun y hy => ?_, ?_⟩
  · rw [h]
    exact (Submodule.mem_bot (ZMod 2)).1 (hS ▸ Submodule.mem_map_of_mem hy)
  · rw [h]
    exact (bit_eq_zero_or_one (f x)).resolve_left hf

variable (L : ℕ) [NeZero L]

/-- The boundary of a chain at a site counts the links of the chain at the site. -/
theorem boundary_squareTorus (z : EdgeChain L) (s : ZMod L × ZMod L) :
    (squareTorus L).boundary z s = starVec L s ⬝ᵥ z := by
  rw [boundary, Matrix.mulVecLin_apply]
  exact congrArg (· ⬝ᵥ z) (squareTorus_star L s)

/-- The coboundary of a chain at a plaquette counts the links of the chain around it. -/
theorem dual_boundary_squareTorus (x : EdgeChain L) (p : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary x p = faceVec L p ⬝ᵥ x := by
  rw [boundary, Matrix.mulVecLin_apply]
  exact congrArg (· ⬝ᵥ x) (squareTorus_dual_star L p)

/-- The chains that bound are the sums of boundaries of plaquettes. -/
theorem boundaries_squareTorus :
    (squareTorus L).boundaries = Submodule.span (ZMod 2) (Set.range (faceVec L)) := by
  rw [boundaries]
  exact congrArg (fun f => Submodule.span (ZMod 2) (Set.range f))
    (funext (squareTorus_dual_star L))

/-- The chains that bound in the dual lattice are the sums of stars of sites. -/
theorem dual_boundaries_squareTorus :
    (squareTorus L).dual.boundaries = Submodule.span (ZMod 2) (Set.range (starVec L)) := by
  rw [boundaries]
  exact congrArg (fun f => Submodule.span (ZMod 2) (Set.range f)) (funext fun s =>
    ((squareTorus L).dual_dual_star s).trans (squareTorus_star L s))

/-! ### Errors on encoded states -/

/-- The states of the qubits on the links of the lattice. -/
abbrev State : Type := QubitSpace (ZMod L × ZMod L × Fin 2)

/-- The operators on the states of the qubits. -/
abbrev Operator : Type := State L →L[ℂ] State L

/-- The Pauli operator of a pair of chains: the flips of the first after the signs of the
second. -/
noncomputable def errorOp (P : PauliError L) : Operator L :=
  pauliXString P.1 * pauliZString P.2

/-- The check operators: the star operators and the plaquette operators. -/
noncomputable def checkOp : Check L → Operator L :=
  Sum.elim (vertexOp L) (plaquetteOp L)

variable {L}

/-- The code space is the joint eigenspace of the checks with eigenvalue one. -/
theorem mem_codeSpace_iff {ψ : State L} : ψ ∈ codeSpace L ↔ ∀ c, checkOp L c ψ = ψ :=
  (Sum.forall (p := fun c => checkOp L c ψ = ψ)).symm

/-- A damaged encoded state is an eigenvector of every check. The eigenvalue is `-1` at the checks
that the syndrome lists. -/
theorem checkOp_errorOp (P : PauliError L) {ψ : State L} (hψ : ψ ∈ codeSpace L) (c : Check L) :
    checkOp L c (errorOp L P ψ) = bitSign (syndrome L P c) • errorOp L P ψ := by
  have key (x z : EdgeChain L) (h : pauliString x z ψ = ψ) :
      pauliString x z (pauliString P.1 P.2 ψ) =
        bitSign (z ⬝ᵥ P.1 + P.2 ⬝ᵥ x) • pauliString P.1 P.2 ψ := by
    rw [← mul_apply_eq_comp, pauliString_mul_comm, smul_apply, mul_apply_eq_comp, h]
  rcases c with s | p
  · have h := key (starVec L s) 0 (by
      rw [pauliString, pauliZString_zero, mul_one, ← vertexOp_eq_pauliXString]
      exact hψ.1 s)
    rw [zero_dotProduct, zero_add, dotProduct_comm, ← boundary_squareTorus, pauliString,
      pauliZString_zero, mul_one, ← vertexOp_eq_pauliXString] at h
    exact h
  · have h := key 0 (faceVec L p) (by
      rw [pauliString, pauliXString_zero, one_mul, ← plaquetteOp_eq_pauliZString]
      exact hψ.2 p)
    rw [dotProduct_zero, add_zero, ← dual_boundary_squareTorus, pauliString,
      pauliXString_zero, one_mul, ← plaquetteOp_eq_pauliZString] at h
    exact h

variable (L) in
/-- There are encoded states. -/
theorem exists_mem_codeSpace : ∃ ψ ∈ codeSpace L, ψ ≠ 0 := by
  obtain ⟨ψ, h, hx, hz⟩ := exists_ne_zero_fixed L
  exact ⟨ψ, ⟨fun s => by rw [vertexOp_eq_pauliXString, hx],
    fun p => by rw [plaquetteOp_eq_pauliZString, hz]⟩, h⟩

/-- No error destroys a state. -/
theorem errorOp_ne_zero (P : PauliError L) {ψ : State L} (h : ψ ≠ 0) :
    errorOp L P ψ ≠ 0 := fun h0 => by
  have h1 := congrArg (errorOp L P) h0
  have h2 : errorOp L P * errorOp L P = bitSign (P.2 ⬝ᵥ P.1) • 1 := pauliString_mul_self _ _
  rw [map_zero, ← mul_apply_eq_comp, h2, smul_apply, one_apply_eq_self] at h1
  exact h ((smul_eq_zero.1 h1).resolve_left (bitSign_ne_zero _))

/-- An error has no syndrome exactly when it preserves the code space. -/
theorem syndrome_eq_zero_iff (P : PauliError L) :
    syndrome L P = 0 ↔ ∀ ψ ∈ codeSpace L, errorOp L P ψ ∈ codeSpace L := by
  constructor
  · refine fun h ψ hψ => mem_codeSpace_iff.2 fun c => ?_
    rw [checkOp_errorOp P hψ, h, Pi.zero_apply, bitSign_zero, one_smul]
  · refine fun h => funext fun c => eq_zero_of_bitSign_eq_one ?_
    obtain ⟨ψ, hψ, h0⟩ := exists_mem_codeSpace L
    have h1 := mem_codeSpace_iff.1 (h ψ hψ) c
    rw [checkOp_errorOp P hψ] at h1
    exact smul_left_injective ℂ (errorOp_ne_zero P h0) (h1.trans (one_smul ℂ _).symm)

/-- The stabilizer group leaves every encoded state as it is. -/
theorem apply_of_mem_stabilizerGroup {g : unitary (Operator L)} (hg : g ∈ stabilizerGroup L)
    {ψ : State L} (hψ : ψ ∈ codeSpace L) : (g : Operator L) ψ = ψ := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨s, hs⟩ | ⟨p, hp⟩
    · rw [hs, hψ.1 s]
    · rw [hp, hψ.2 p]
  | one => rfl
  | mul a b _ _ ha hb => rw [Submonoid.coe_mul, mul_apply_eq_comp, hb, ha]
  | inv a _ ha =>
    conv_lhs => rw [← ha]
    rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, inv_mul_cancel]
    rfl

/-- The check operators belong to the stabilizer group. -/
theorem exists_eq_checkOp (c : Check L) :
    ∃ g ∈ stabilizerGroup L, (g : Operator L) = checkOp L c := by
  rcases c with s | p
  · have := pauliXString_mul_pauliZString_mem_unitary (starVec L s) 0
    rw [pauliZString_zero, mul_one, ← vertexOp_eq_pauliXString] at this
    exact ⟨⟨_, this⟩, Subgroup.subset_closure (Or.inl ⟨s, rfl⟩), rfl⟩
  · have := pauliXString_mul_pauliZString_mem_unitary 0 (faceVec L p)
    rw [pauliXString_zero, one_mul, ← plaquetteOp_eq_pauliZString] at this
    exact ⟨⟨_, this⟩, Subgroup.subset_closure (Or.inr ⟨p, rfl⟩), rfl⟩

/-- A family of operators that turns sums of chains into products has values in the stabilizer
group on the whole span of a set of chains, if it does on the set. -/
theorem exists_eq_of_mem_span {F : EdgeChain L → Operator L} (h0 : F 0 = 1)
    (hF : ∀ a b, F a * F b = F (a + b)) {G : Set (EdgeChain L)}
    (hG : ∀ a ∈ G, ∃ g ∈ stabilizerGroup L, (g : Operator L) = F a) {x : EdgeChain L}
    (hx : x ∈ Submodule.span (ZMod 2) G) :
    ∃ g ∈ stabilizerGroup L, (g : Operator L) = F x := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact hG a ha
  | zero => exact ⟨1, one_mem _, h0.symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, hg'⟩ := ha
    obtain ⟨k, hk, hk'⟩ := hb
    exact ⟨g * k, mul_mem hg hk, by rw [Submonoid.coe_mul, hg', hk', hF]⟩
  | smul c a _ ha =>
    rcases bit_eq_zero_or_one c with rfl | rfl
    · exact ⟨1, one_mem _, by rw [zero_smul, h0]; rfl⟩
    · rwa [one_smul]

/-- The product of the signs of a chain that bounds and of the flips of a chain that bounds in the
dual lattice is a product of check operators. -/
theorem exists_mem_stabilizerGroup {x z : EdgeChain L}
    (hx : x ∈ (squareTorus L).dual.boundaries) (hz : z ∈ (squareTorus L).boundaries) :
    ∃ g ∈ stabilizerGroup L, (g : Operator L) = errorOp L (x, z) := by
  rw [dual_boundaries_squareTorus] at hx
  rw [boundaries_squareTorus] at hz
  obtain ⟨g, hg, hg'⟩ := exists_eq_of_mem_span pauliXString_zero pauliXString_mul
    (by
      rintro _ ⟨s, rfl⟩
      rw [← vertexOp_eq_pauliXString]
      exact exists_eq_checkOp (Sum.inl s)) hx
  obtain ⟨k, hk, hk'⟩ := exists_eq_of_mem_span pauliZString_zero pauliZString_mul
    (by
      rintro _ ⟨p, rfl⟩
      rw [← plaquetteOp_eq_pauliZString]
      exact exists_eq_checkOp (Sum.inr p)) hz
  exact ⟨g * k, mul_mem hg hk, by rw [Submonoid.coe_mul, hg', hk']; rfl⟩

/-- An error that multiplies all encoded states by one number commutes with every error that
preserves the code space. -/
theorem dotProduct_add_eq_zero {P Q : PauliError L} {c : ℂ}
    (hP : ∀ ψ ∈ codeSpace L, errorOp L P ψ = c • ψ) (hQ : syndrome L Q = 0) :
    P.2 ⬝ᵥ Q.1 + Q.2 ⬝ᵥ P.1 = 0 := by
  obtain ⟨ψ, hψ, h0⟩ := exists_mem_codeSpace L
  have h1 : errorOp L P (errorOp L Q ψ) =
      bitSign (P.2 ⬝ᵥ Q.1 + Q.2 ⬝ᵥ P.1) • errorOp L Q (errorOp L P ψ) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← smul_apply]
    exact congrArg (· ψ) (pauliString_mul_comm _ _ _ _)
  rw [hP _ ((syndrome_eq_zero_iff Q).1 hQ ψ hψ), hP ψ hψ, map_smul, smul_smul] at h1
  have hc : c ≠ 0 := fun hc => errorOp_ne_zero P h0 (by rw [hP ψ hψ, hc, zero_smul])
  have h2 := smul_left_injective ℂ (errorOp_ne_zero Q h0) h1
  exact eq_zero_of_bitSign_eq_one (mul_right_cancel₀ hc (h2.symm.trans (one_mul c).symm))

/-- The encoded states are undamaged, up to a common phase, exactly when the signs of the error
bound on the lattice and its flips bound on the dual lattice. -/
theorem exists_smul_iff (P : PauliError L) :
    (∃ c : ℂ, ∀ ψ ∈ codeSpace L, errorOp L P ψ = c • ψ) ↔
      P.1 ∈ (squareTorus L).dual.boundaries ∧ P.2 ∈ (squareTorus L).boundaries := by
  constructor
  · rintro ⟨c, hc⟩
    constructor
    · by_contra hx
      obtain ⟨z, hz, h1⟩ := exists_dotProduct_ne_zero hx
      have hs : syndrome L (0, z) = 0 := by
        refine funext fun c => ?_
        rcases c with s | p
        · change (squareTorus L).boundary z s = 0
          rw [boundary_squareTorus]
          exact hz _ (dual_boundaries_squareTorus L ▸ Submodule.subset_span ⟨s, rfl⟩)
        · change (squareTorus L).dual.boundary 0 p = 0
          rw [map_zero, Pi.zero_apply]
      have h2 := dotProduct_add_eq_zero hc hs
      rw [dotProduct_zero, zero_add, dotProduct_comm, h1] at h2
      exact one_ne_zero h2
    · by_contra hz
      obtain ⟨x, hx, h1⟩ := exists_dotProduct_ne_zero hz
      have hs : syndrome L (x, 0) = 0 := by
        refine funext fun c => ?_
        rcases c with s | p
        · change (squareTorus L).boundary 0 s = 0
          rw [map_zero, Pi.zero_apply]
        · change (squareTorus L).dual.boundary x p = 0
          rw [dual_boundary_squareTorus]
          exact hx _ (boundaries_squareTorus L ▸ Submodule.subset_span ⟨p, rfl⟩)
      have h2 := dotProduct_add_eq_zero hc hs
      rw [zero_dotProduct, add_zero, h1] at h2
      exact one_ne_zero h2
  · rintro ⟨hx, hz⟩
    obtain ⟨g, hg, h⟩ := exists_mem_stabilizerGroup hx hz
    exact ⟨1, fun ψ hψ => by rw [← h, apply_of_mem_stabilizerGroup hg hψ, one_smul]⟩

/-- An error without syndrome commutes with the stabilizer group. -/
theorem commute_of_syndrome_eq_zero {P : PauliError L} (hP : syndrome L P = 0)
    {u g : unitary (Operator L)} (hu : (u : Operator L) = errorOp L P)
    (hg : g ∈ stabilizerGroup L) : Commute u g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hu]
    rcases hg with ⟨s, hs⟩ | ⟨p, hp⟩
    · have h : starVec L s ⬝ᵥ P.2 = 0 := by
        rw [← boundary_squareTorus]
        exact congrFun hP (Sum.inl s)
      have := pauliString_mul_comm P.1 P.2 (starVec L s) 0
      rw [zero_dotProduct, add_zero, dotProduct_comm, h, bitSign_zero, one_smul] at this
      rw [hs, vertexOp_eq_pauliXString]
      simpa [pauliString, pauliZString_zero, errorOp] using this
    · have h : faceVec L p ⬝ᵥ P.1 = 0 := by
        rw [← dual_boundary_squareTorus]
        exact congrFun hP (Sum.inr p)
      have := pauliString_mul_comm P.1 P.2 0 (faceVec L p)
      rw [dotProduct_zero, zero_add, h, bitSign_zero, one_smul] at this
      rw [hp, plaquetteOp_eq_pauliZString]
      simpa [pauliString, pauliXString_zero, errorOp] using this
  | one => exact Commute.one_right _
  | mul a b _ _ ha hb => exact ha.mul_right hb
  | inv a _ ha => exact ha.inv_right

/-- The logical errors are the errors that preserve the code space and act nontrivially on it. -/
theorem isLogicalError_iff (P : PauliError L) :
    IsLogicalError L P ↔ (∀ ψ ∈ codeSpace L, errorOp L P ψ ∈ codeSpace L) ∧
      ¬∃ c : ℂ, ∀ ψ ∈ codeSpace L, errorOp L P ψ = c • ψ := by
  constructor
  · rintro ⟨u, hu, -, hcomm, hnot⟩
    refine ⟨fun ψ hψ => mem_codeSpace_iff.2 fun c => ?_, fun h => ?_⟩
    · obtain ⟨g, hg, hc⟩ := exists_eq_checkOp c
      have := congrArg (fun v : unitary (Operator L) => (v : Operator L) ψ) (hcomm g hg).eq
      rw [← hc]
      simp only [Submonoid.coe_mul, mul_apply_eq_comp, hu,
        apply_of_mem_stabilizerGroup hg hψ] at this
      exact this.symm
    · obtain ⟨g, hg, h'⟩ := exists_mem_stabilizerGroup ((exists_smul_iff P).1 h).1
        ((exists_smul_iff P).1 h).2
      exact hnot ⟨0, g, hg, by rw [pow_zero, one_smul, hu, h']; rfl⟩
  · rintro ⟨hP, hnot⟩
    refine ⟨⟨errorOp L P, pauliXString_mul_pauliZString_mem_unitary _ _⟩, rfl,
      ⟨0, P.1, P.2, by rw [pow_zero, one_smul]; rfl⟩, fun g hg =>
        commute_of_syndrome_eq_zero ((syndrome_eq_zero_iff P).2 hP) rfl hg, ?_⟩
    rintro ⟨a, g, hg, h⟩
    refine hnot ⟨Complex.I ^ a, fun ψ hψ => ?_⟩
    have := congrArg (· ψ) h
    exact this.trans (by rw [smul_apply, apply_of_mem_stabilizerGroup hg hψ])

/-! ### Recovery -/

/-- A correction after an error acts as their product, up to a sign. -/
theorem errorOp_errorOp (P Q : PauliError L) (ψ : State L) :
    errorOp L Q (errorOp L P ψ) = bitSign (Q.2 ⬝ᵥ P.1) • errorOp L (P + Q) ψ := by
  rw [← mul_apply_eq_comp, ← smul_apply, add_comm]
  exact congrArg (· ψ) (pauliString_mul _ _ _ _)

/-- A correction restores the encoded states exactly when its product with the error does not damage
them. -/
theorem exists_smul_errorOp_iff (P Q : PauliError L) :
    (∃ c : ℂ, ∀ ψ ∈ codeSpace L, errorOp L Q (errorOp L P ψ) = c • ψ) ↔
      ∃ c : ℂ, ∀ ψ ∈ codeSpace L, errorOp L (P + Q) ψ = c • ψ := by
  refine ⟨fun ⟨c, hc⟩ => ⟨bitSign (Q.2 ⬝ᵥ P.1) * c, fun ψ hψ => ?_⟩,
    fun ⟨c, hc⟩ => ⟨bitSign (Q.2 ⬝ᵥ P.1) * c, fun ψ hψ => ?_⟩⟩
  · rw [mul_smul, ← hc ψ hψ, errorOp_errorOp, smul_smul, bitSign_mul_self, one_smul]
  · rw [errorOp_errorOp, hc ψ hψ, smul_smul]

/-- A correction fails, in that the product with the error has a syndrome or is a logical error,
exactly when the encoded states are not restored. -/
theorem syndrome_ne_zero_or_isLogicalError_iff (P Q : PauliError L) :
    syndrome L (P + Q) ≠ 0 ∨ IsLogicalError L (P + Q) ↔
      ¬∃ c : ℂ, ∀ ψ ∈ codeSpace L, errorOp L Q (errorOp L P ψ) = c • ψ := by
  rw [exists_smul_errorOp_iff, isLogicalError_iff, ← syndrome_eq_zero_iff]
  refine ⟨fun h' ⟨c, hc⟩ => h'.elim (fun h' => h' ((syndrome_eq_zero_iff _).2 fun ψ hψ => ?_))
    fun h' => h'.2 ⟨c, hc⟩, fun h' => or_iff_not_imp_left.2 fun h'' => ⟨not_not.1 h'', h'⟩⟩
  rw [hc ψ hψ]
  exact Submodule.smul_mem _ _ hψ

/-- Decoders for perfect syndromes are the pairs of recovery maps that return every damaged state
to the code space, given the sites and the plaquettes with a defect. -/
theorem isPerfectSyndromeDecoder_iff (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    IsPerfectSyndromeDecoder L DX DZ ↔ ∀ P : PauliError L, ∀ ψ ∈ codeSpace L,
      errorOp L (DZ (syndrome L P ∘ Sum.inr), DX (syndrome L P ∘ Sum.inl)) (errorOp L P ψ) ∈
        codeSpace L := by
  have h (P Q : PauliError L) : (∀ ψ ∈ codeSpace L, errorOp L Q (errorOp L P ψ) ∈ codeSpace L) ↔
      (squareTorus L).dual.boundary Q.1 = (squareTorus L).dual.boundary P.1 ∧
        (squareTorus L).boundary Q.2 = (squareTorus L).boundary P.2 := by
    simp only [errorOp_errorOp, Submodule.smul_mem_iff _ (bitSign_ne_zero _)]
    rw [← syndrome_eq_zero_iff, funext_iff, Sum.forall, and_comm]
    refine and_congr (Iff.trans ?_ funext_iff.symm) (Iff.trans ?_ funext_iff.symm)
    · refine forall_congr' fun p => ?_
      change (squareTorus L).dual.boundary (P.1 + Q.1) p = 0 ↔ _
      rw [map_add, Pi.add_apply, CharTwo.add_eq_zero, eq_comm]
    · refine forall_congr' fun s => ?_
      change (squareTorus L).boundary (P.2 + Q.2) s = 0 ↔ _
      rw [map_add, Pi.add_apply, CharTwo.add_eq_zero, eq_comm]
  simp only [h]
  exact ⟨fun hD P => ⟨hD.2 P.1, hD.1 P.2⟩,
    fun hD => ⟨fun z => (hD (0, z)).2, fun x => (hD (x, 0)).1⟩⟩

open scoped Classical in
/-- A decoder of the noisy memory fails with the probability that the encoded states are not
restored after the last round. -/
theorem memoryFailureProbability_eq {T : ℕ} (p q : ℝ) (D : SyndromeRecord L T → PauliError L) :
    memoryFailureProbability L p q D =
      ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2
        with ¬∃ c : ℂ, ∀ ψ ∈ codeSpace L,
          errorOp L (D (syndromeHistory L (e, f))) (errorOp L (∑ t, e t) ψ) = c • ψ,
        noiseWeight L p q (e, f) := by
  simp only [memoryFailureProbability, syndrome_ne_zero_or_isLogicalError_iff]

open scoped Classical in
/-- A decoder for perfect syndromes fails with the probability that the encoded states are not
restored: the errors are signs on a chain `E.1` and flips on a chain `E.2`. -/
theorem perfectSyndromeFailureProbability_eq (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L p DX DZ =
      ∑ E : EdgeChain L × EdgeChain L
        with ¬∃ c : ℂ, ∀ ψ ∈ codeSpace L,
          errorOp L (DZ (syndrome L E.swap ∘ Sum.inr), DX (syndrome L E.swap ∘ Sum.inl))
            (errorOp L E.swap ψ) = c • ψ,
        bernoulliWeight p E.1 * bernoulliWeight p E.2 := by
  rw [perfectSyndromeFailureProbability]
  refine Finset.sum_congr (Finset.filter_congr fun E _ => not_congr ?_) fun _ _ => rfl
  rw [exists_smul_errorOp_iff, exists_smul_iff, and_comm]
  rfl

end Checks.ToricErrors
