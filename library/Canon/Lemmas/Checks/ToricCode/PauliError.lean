import Canon.Lemmas.Quantum.PauliProduct
import Canon.Lemmas.ToricCode.Operators
import Canon.ToricCode.NoisyMemory

/-!
# The Pauli operators of the toric code, up to phase

`ToricCode.PauliError L` is the group of pairs `(x, z)` of chains of edges modulo 2. The source
(Dennis, Kitaev, Landahl and Preskill, *Topological quantum memory*, Section 2) writes a Pauli
operator as a product of operators `X` times a product of operators `Z`, and reads off that it
commutes with the site operators when `z` is a cycle of the lattice and with the plaquette
operators when `x` is a cycle of the dual lattice. Here this is proved for the Pauli group of
unitary operators, `Quantum.pauliGroup`.

* `Checks.PauliErrors.exists_hom_pauliError`: the Pauli group modulo the phases is the group of
  pairs.
* `Checks.PauliErrors.forall_commute_vertexOp_iff`,
  `Checks.PauliErrors.forall_commute_plaquetteOp_iff`: the operators that commute with the checks.
-/

namespace Checks.PauliErrors

open Quantum CombinatorialMapB

section PauliGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chains of flips and of signs of a Pauli string do not change when it is multiplied by a
nonzero scalar. -/
theorem eq_and_eq_of_smul_eq_smul {a b : ℂ} (ha : a ≠ 0) {x z x' z' : ι → ZMod 2}
    (h : a • (pauliXString x * pauliZString z) = b • (pauliXString x' * pauliZString z')) :
    x = x' ∧ z = z' := by
  have key (s : ι → ZMod 2) : EuclideanSpace.single (s + x) (a * bitSign (z ⬝ᵥ s)) =
      EuclideanSpace.single (s + x') (b * bitSign (z' ⬝ᵥ s)) := by
    have := DFunLike.congr_fun h (EuclideanSpace.single s (1 : ℂ))
    change a • pauliString x z (EuclideanSpace.single s 1) =
      b • pauliString x' z' (EuclideanSpace.single s 1) at this
    rwa [pauliString_single, pauliString_single, smul_single, smul_single, mul_one, mul_one] at this
  have hx : x = x' := by
    by_contra hne
    have := congrArg (fun v => v x) (key 0)
    simp [hne, ha] at this
  subst hx
  have hab : a = b := by
    have := congrArg (fun v => v x) (key 0)
    simpa using this
  subst hab
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrArg (fun v => v (Pi.single i 1 + x)) (key (Pi.single i 1))
  have h2 : bitSign (z i) = bitSign (z' i) := by simpa [ha] using this
  rcases bit_eq_zero_or_one (z i) with h | h <;> rcases bit_eq_zero_or_one (z' i) with h' | h' <;>
    rw [h, h'] at h2 ⊢ <;> norm_num [bitSign] at h2

/-- Every Pauli operator is a phase times the Pauli string of exactly one pair of chains. -/
theorem existsUnique_pair {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι) :
    ∃! e : (ι → ZMod 2) × (ι → ZMod 2), ∃ a : ℕ,
      (P : QubitSpace ι →L[ℂ] QubitSpace ι) =
        Complex.I ^ a • (pauliXString e.1 * pauliZString e.2) := by
  obtain ⟨a, x, z, h⟩ := hP
  refine ⟨(x, z), ⟨a, h⟩, ?_⟩
  rintro ⟨x', z'⟩ ⟨b, h'⟩
  obtain ⟨h₁, h₂⟩ := eq_and_eq_of_smul_eq_smul (pow_ne_zero b Complex.I_ne_zero) (h'.symm.trans h)
  exact Prod.ext h₁ h₂

/-- The pair of chains of a Pauli operator is a homomorphism from the Pauli group to the group of
pairs. It is surjective, and its kernel consists of the phases. -/
theorem exists_hom_pairs :
    ∃ f : pauliGroup ι →* Multiplicative ((ι → ZMod 2) × (ι → ZMod 2)), Function.Surjective f ∧
      ∀ P e, f P = Multiplicative.ofAdd e ↔ ∃ a : ℕ,
        (P.1 : QubitSpace ι →L[ℂ] QubitSpace ι) =
          Complex.I ^ a • (pauliXString e.1 * pauliZString e.2) := by
  choose g hg hu using fun P : pauliGroup ι => existsUnique_pair P.2
  have key (P : pauliGroup ι) (e : (ι → ZMod 2) × (ι → ZMod 2)) : g P = e ↔ ∃ a : ℕ,
      (P.1 : QubitSpace ι →L[ℂ] QubitSpace ι) =
        Complex.I ^ a • (pauliXString e.1 * pauliZString e.2) :=
    ⟨fun h => h ▸ hg P, fun h => (hu P e h).symm⟩
  refine ⟨MonoidHom.mk' (fun P => Multiplicative.ofAdd (g P)) fun P Q => ?_, fun e => ?_, key⟩
  · refine congrArg Multiplicative.ofAdd ((key _ _).2 ?_)
    obtain ⟨a, ha⟩ := hg P
    obtain ⟨b, hb⟩ := hg Q
    obtain ⟨c, hc⟩ := exists_I_pow_smul_pauliString_mul a b (g P).1 (g P).2 (g Q).1 (g Q).2
    exact ⟨c, by rw [Subgroup.coe_mul, Submonoid.coe_mul, ha, hb, hc]; rfl⟩
  · refine ⟨⟨⟨_, pauliXString_mul_pauliZString_mem_unitary e.toAdd.1 e.toAdd.2⟩,
      0, e.toAdd.1, e.toAdd.2, (one_smul _ _).symm⟩, (key _ _).2 ⟨0, (one_smul _ _).symm⟩⟩

/-- A multiple of a Pauli string commutes with another Pauli string exactly when the signs of each
and the flips of the other meet an even number of times in total. -/
theorem commute_smul_pauliString_iff {c : ℂ} (hc : c ≠ 0) (x z x' z' : ι → ZMod 2) :
    Commute (c • pauliString x z) (pauliString x' z') ↔ z ⬝ᵥ x' + z' ⬝ᵥ x = 0 := by
  rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm]
  refine (smul_right_inj (M := QubitSpace ι →L[ℂ] QubitSpace ι) hc).trans ?_
  rw [pauliString_mul_comm]
  refine ⟨fun h => ?_, fun h => by rw [h, bitSign_zero, one_smul]⟩
  by_contra hne
  rw [(bit_eq_zero_or_one _).resolve_left hne, bitSign_one, pauliString_mul] at h
  have h0 : bitSign (z' ⬝ᵥ x) ≠ 0 := fun h0 => by simpa [h0] using bitSign_mul_self (z' ⬝ᵥ x)
  have key := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι =>
    A (EuclideanSpace.single 0 1) (x' + x)) h
  change -1 * (bitSign (z' ⬝ᵥ x) * pauliString (x' + x) (z' + z) (EuclideanSpace.single 0 1)
    (x' + x)) = bitSign (z' ⬝ᵥ x) * pauliString (x' + x) (z' + z) (EuclideanSpace.single 0 1)
    (x' + x) at key
  simp [pauliString_single, neg_eq_self, h0] at key

end PauliGroup

section Chains

/-- The boundary of a chain of edges at a vertex is its sum over the ends of edges at the
vertex. -/
theorem boundary_apply {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) (v : V) :
    M.boundary z v = ∑ d with M.vert d = v, z (M.edge d) := by
  change ∑ e, M.star v e * z e = _
  simp only [CombinatorialMapB.star, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : M.vert d = v <;> simp [h]

variable (L : ℕ) [NeZero L]

/-- The boundary of a chain of edges of the square lattice, at a vertex. -/
theorem boundary_squareTorus (z : ToricCode.EdgeChain L) (s : ZMod L × ZMod L) :
    (squareTorus L).boundary z s = z ⬝ᵥ ToricCode.starVec L s := by
  have h : (Finset.univ.filter fun d => (squareTorus L).vert d = s) =
      Finset.univ.image fun k : Fin 4 => (s.1, s.2, k) := by
    ext ⟨x, y, k⟩
    change _ ∈ Finset.univ.filter (fun d : ZMod L × ZMod L × Fin 4 => (d.1, d.2.1) = s) ↔ _
    simp [Prod.ext_iff, eq_comm]
  rw [boundary_apply, h, Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.1
    (Prod.ext_iff.1 hab).2).2, Fin.sum_univ_four]
  change z (s.1, s.2, 0) + z (s.1, s.2, 1) + z (s.1 - 1, s.2, 0) + z (s.1, s.2 - 1, 1) = _
  simp only [ToricCode.starVec, dotProduct_add, dotProduct_single_one]
  ring

/-- The boundary of a chain of edges of the square lattice in the dual lattice, at a face. -/
theorem boundary_dual_squareTorus (x : ToricCode.EdgeChain L) (p : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary x p = x ⬝ᵥ ToricCode.faceVec L p := by
  have h : (Finset.univ.filter fun d => (squareTorus L).dual.vert d = p) =
      Finset.univ.image (squareTorusCorner L p) := by
    ext d
    change _ ∈ Finset.univ.filter (fun d => squareTorusFace L d = p) ↔ _
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨d.2.2, Finset.mem_univ _, squareTorusCorner_face L d⟩
    · rintro ⟨j, -, rfl⟩
      exact ⟨Finset.mem_univ _, squareTorusFace_corner L p j⟩
  have hinj : Function.Injective (squareTorusCorner L p) := fun a b hab => by
    rw [← squareTorusCorner_snd_snd L p a, hab, squareTorusCorner_snd_snd]
  rw [boundary_apply, h, Finset.sum_image hinj.injOn, Fin.sum_univ_four]
  change x (squareTorusEdge L (squareTorusCorner L p 0)) +
    x (squareTorusEdge L (squareTorusCorner L p 1)) +
    x (squareTorusEdge L (squareTorusCorner L p 2)) +
    x (squareTorusEdge L (squareTorusCorner L p 3)) = _
  simp only [ToricCode.faceVec, dotProduct_add, dotProduct_single_one, squareTorusCorner,
    squareTorusFace, squareTorusEdge]
  ring_nf

/-- The Pauli operators of the toric code up to phase are the elements of
`ToricCode.PauliError L`: the chains of the factors `σˣ` and of the factors `σᶻ` give a surjective
homomorphism from the Pauli group of the qubits to this group, which sends the phase multiples of
`X(x) Z(z)`, and nothing else, to `(x, z)`. Its kernel is the group of the phases. -/
theorem exists_hom_pauliError :
    ∃ f : pauliGroup (ZMod L × ZMod L × Fin 2) →* Multiplicative (ToricCode.PauliError L),
      Function.Surjective f ∧ ∀ P e, f P = Multiplicative.ofAdd e ↔ ∃ a : ℕ,
        (P.1 : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) =
          Complex.I ^ a • (pauliXString e.1 * pauliZString e.2) :=
  exists_hom_pairs

/-- A phase times the Pauli operator of a pair of chains commutes with every site operator exactly
when the chain of its factors `σᶻ` is a cycle of the lattice. -/
theorem forall_commute_vertexOp_iff (a : ℕ) (e : ToricCode.PauliError L) :
    (∀ s, Commute (Complex.I ^ a • (pauliXString e.1 * pauliZString e.2))
      (ToricCode.vertexOp L s)) ↔ (squareTorus L).boundary e.2 = 0 := by
  rw [funext_iff]
  refine forall_congr' fun s => ?_
  rw [boundary_squareTorus, ToricCode.vertexOp_eq_pauliXString,
    show pauliXString (ToricCode.starVec L s) = pauliString (ToricCode.starVec L s) 0 by
      rw [pauliString, pauliZString_zero, mul_one]]
  exact (commute_smul_pauliString_iff (pow_ne_zero a Complex.I_ne_zero) _ _ _ _).trans
    (by rw [zero_dotProduct, add_zero]; rfl)

/-- A phase times the Pauli operator of a pair of chains commutes with every plaquette operator
exactly when the chain of its factors `σˣ` is a cycle of the dual lattice. -/
theorem forall_commute_plaquetteOp_iff (a : ℕ) (e : ToricCode.PauliError L) :
    (∀ p, Commute (Complex.I ^ a • (pauliXString e.1 * pauliZString e.2))
      (ToricCode.plaquetteOp L p)) ↔ (squareTorus L).dual.boundary e.1 = 0 := by
  rw [funext_iff]
  refine forall_congr' fun p => ?_
  rw [boundary_dual_squareTorus, ToricCode.plaquetteOp_eq_pauliZString,
    show pauliZString (ToricCode.faceVec L p) = pauliString 0 (ToricCode.faceVec L p) by
      rw [pauliString, pauliXString_zero, one_mul]]
  exact (commute_smul_pauliString_iff (pow_ne_zero a Complex.I_ne_zero) _ _ _ _).trans
    (by rw [dotProduct_zero, zero_add, dotProduct_comm]; rfl)

end Chains

end Checks.PauliErrors
