/-
The classes of a deformation of a bundle of Lie algebras and its sections.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.GenericBundle
import Mathlib.RingTheory.Derivation.Basic

/-!
# Deformations of bundles of Lie algebras

A first-order deformation of a bundle of Lie algebras on a curve is an adele: the difference of a
derivation of the generic fibre and of derivations of the lattices. Sections that extend over the
deformation have principal brackets with it, and nilpotent ones principal traces. So the generic
member of a versal family of flat bundles has no sections in genus at least two.

## Main definition

* `CurveField.IsDeformation`.

## Main results

* `CurveField.exists_derivation_keeps_ker`: derivations that keep a lattice and a nilpotent flag.
* `CurveField.exists_forall_trace_sub_eq`, `CurveField.exists_forall_trace_sub_mem`: the trace of a
  nilpotent operator with a deformation.
* `CurveField.H0_eq_bot_of_isDeformation`.
-/

open AlgebraicSet LieAlgebra Module

universe u

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Derivation ℤ K K}

/-- **A derivation that keeps a lattice and the kernels of the powers of a nilpotent operator.** -/
theorem exists_derivation_keeps_ker {x : Place k K} (hD : ∀ f ∈ x.ring, D f ∈ x.ring) (n : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {ι : Type}
      [Finite ι] (b : Basis ι K V) (N : End K V), N ^ n = 0 → ∃ δ : V →+ V,
        (∀ (f : K) v, δ (f • v) = D f • v + f • δ v) ∧
        (∀ v ∈ basisLattice b x, δ v ∈ basisLattice b x) ∧
        ∀ m v, (N ^ m) v = 0 → (N ^ m) (δ v) = 0 := by
  induction n with
  | zero =>
    intro V _ _ _ _ ι _ b N hN
    have : Subsingleton V := ⟨fun v w => by
      rw [← End.one_apply (R := K) v, ← End.one_apply (R := K) w, ← pow_zero N, hN]; rfl⟩
    exact ⟨0, fun f v => Subsingleton.elim _ _, fun v _ => zero_mem _, fun m v _ => map_zero _⟩
  | succ n ih =>
    intro V _ _ _ _ ι _ b N hN
    have := Module.Finite.of_basis b
    set W := LinearMap.ker N with hW
    obtain ⟨b', h, hb⟩ := exists_isAdapted W b x
    let N' : End K (V ⧸ W) := W.mapQ W N fun v hv => by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hv]
      exact zero_mem _
    have hN' (m : ℕ) (v : V) : (N' ^ m) (W.mkQ v) = 0 ↔ (N ^ (m + 1)) v = 0 := by
      have h1 (m : ℕ) : (N' ^ m) (W.mkQ v) = W.mkQ ((N ^ m) v) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', End.mul_apply, ih, pow_succ', End.mul_apply]; rfl
      rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hW, LinearMap.mem_ker, pow_succ',
        End.mul_apply]
    obtain ⟨δ', h1, h2, h3⟩ := ih h.quotBasis N' (LinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := W.mkQ_surjective v
      exact (hN' n v).2 (by rw [hN]; rfl))
    have h4 (j) : ∃ v ∈ basisLattice b' x, W.mkQ v = δ' (h.quotBasis j) := by
      have h5 := h2 _ (self_mem_basisLattice h.quotBasis x j)
      rwa [← h.map_basisLattice] at h5
    choose m hm hm' using h4
    let δ : V →+ V :=
      { toFun v := ∑ i, D (b'.repr v i) • b' i + ∑ j, b'.repr v (Sum.inr j) • m j
        map_zero' := by simp
        map_add' v w := by
          simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
          abel }
    have hδ (v) : W.mkQ (δ v) = δ' (W.mkQ v) := by
      have h5 (i) : W.mkQ (b' (Sum.inl i)) = 0 := (Submodule.Quotient.mk_eq_zero W).2 (h.inl_mem i)
      rw [← h.quotBasis.sum_repr (W.mkQ v), map_sum]
      simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sum, map_smul,
        Fintype.sum_sum_type, h5, smul_zero, Finset.sum_const_zero, zero_add, hm', h1,
        Finset.sum_add_distrib, ← h.quotBasis_apply]
      rfl
    refine ⟨δ, fun f v => ?_, fun v hv => ?_, fun m v hv => ?_⟩
    · have h5 : D f • v = ∑ i, (b'.repr v i * D f) • b' i := by
        simp only [mul_comm _ (D f), mul_smul, ← Finset.smul_sum, b'.sum_repr]
      simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, Finsupp.smul_apply, smul_eq_mul,
        D.leibniz, add_smul, Finset.sum_add_distrib, ← h5, smul_add, Finset.smul_sum, smul_smul]
      abel
    · rw [hb] at hv ⊢
      exact add_mem (sum_mem fun i _ => smul_mem_basisLattice b' (hD _ (hv i))
        (self_mem_basisLattice b' x i)) (sum_mem fun j _ => smul_mem_basisLattice b' (hv _) (hm j))
    · cases m with
      | zero => rw [show v = 0 from hv, map_zero, map_zero]
      | succ m => rw [← hN', hδ, h3 m _ ((hN' m v).2 hv)]

section Lattice

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- Two derivations over one derivation of the field differ by a linear map. -/
theorem exists_eq_sub_of_derivation {δ δ' : V →+ V}
    (h : ∀ (f : K) v, δ (f • v) = D f • v + f • δ v)
    (h' : ∀ (f : K) v, δ' (f • v) = D f • v + f • δ' v) : ∃ A : End K V, ∀ v, A v = δ v - δ' v :=
  ⟨{ toFun v := δ v - δ' v
     map_add' v w := by rw [map_add, map_add]; abel
     map_smul' f v := by rw [h, h', RingHom.id_apply, smul_sub]; abel }, fun _ => rfl⟩

/-- An operator that keeps the kernels of the powers of a nilpotent one has trace zero with it. -/
theorem trace_mul_eq_zero_of_keeps_ker {N A : End K V} (hN : IsNilpotent N)
    (hA : ∀ m v, (N ^ m) v = 0 → (N ^ m) (A v) = 0) : LinearMap.trace K V (N * A) = 0 := by
  obtain ⟨n, hn⟩ := hN
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, LinearMap.ext fun v => ?_⟩).eq_zero
  have h1 (m) : ∀ v, (N ^ m) v = 0 → ((N * A) ^ m) v = 0 := by
    induction m with
    | zero => exact fun v hv => hv
    | succ m ih =>
      intro v hv
      rw [pow_succ, End.mul_apply]
      refine ih _ ?_
      rw [End.mul_apply, ← End.mul_apply, ← pow_succ]
      exact hA _ _ hv
  exact h1 n v (by rw [hn]; rfl)

variable [Module k V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- The trace of an operator that keeps a lattice is regular. -/
theorem trace_mem_ring {ι : Type*} [Finite ι] (b : Basis ι K V) {x : Place k K} {T : End K V}
    (hT : ∀ v ∈ basisLattice b x, T v ∈ basisLattice b x) : LinearMap.trace K V T ∈ x.ring := by
  classical
  have := Fintype.ofFinite ι
  rw [LinearMap.trace_eq_matrix_trace K b]
  refine sum_mem fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact hT _ (self_mem_basisLattice b x i) i

/-- The trace of a nilpotent operator with a deformation is, up to a constant, its trace with
operators that keep the lattices. -/
theorem exists_forall_trace_sub_eq (hD : ∀ x : Place k K, ∀ f ∈ x.ring, D f ∈ x.ring)
    (hL : IsLatticeFamily L) {N : End K V} (hN : IsNilpotent N)
    {δ : V →+ V} (hδ : ∀ (f : K) v, δ (f • v) = D f • v + f • δ v) {δ' : Place k K → V →+ V}
    (hδ' : ∀ x (f : K) v, δ' x (f • v) = D f • v + f • δ' x v)
    (hδL : ∀ x, ∀ v ∈ L x, δ' x v ∈ L x) {A : Place k K → End K V}
    (hA : ∀ x v, A x v = δ v - δ' x v) :
    ∃ c : K, ∀ x, ∃ C : End K V, (∀ v ∈ L x, C v ∈ L x) ∧
      LinearMap.trace K V (N * A x) - c = LinearMap.trace K V (N * C) := by
  obtain ⟨n, hn⟩ := hN
  choose b hb using hL.exists_basis
  choose ε h1 h2 h3 using fun x => exists_derivation_keeps_ker (hD x) n (b x) N hn
  rcases isEmpty_or_nonempty (Place k K) with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  obtain ⟨A₀, hA₀⟩ := exists_eq_sub_of_derivation hδ (h1 x₀)
  refine ⟨LinearMap.trace K V (N * A₀), fun x => ?_⟩
  obtain ⟨B, hB⟩ := exists_eq_sub_of_derivation (h1 x₀) (h1 x)
  obtain ⟨C, hC⟩ := exists_eq_sub_of_derivation (h1 x) (hδ' x)
  refine ⟨C, fun v hv => hC v ▸ sub_mem (hb x ▸ h2 x v (hb x ▸ hv)) (hδL x v hv), ?_⟩
  have h4 : A x = A₀ + B + C := LinearMap.ext fun v => by simp [hA, hA₀, hB, hC]
  have h5 : LinearMap.trace K V (N * B) = 0 :=
    trace_mul_eq_zero_of_keeps_ker ⟨n, hn⟩ fun m v hv => by
      rw [hB, map_sub, h3 x₀ m v hv, h3 x m v hv, sub_zero]
  rw [h4, mul_add, mul_add, map_add, map_add, h5, add_zero, add_sub_cancel_left]

/-- **The trace of a nilpotent operator with a deformation is principal.** -/
theorem exists_forall_trace_sub_mem (hD : ∀ x : Place k K, ∀ f ∈ x.ring, D f ∈ x.ring)
    (hL : IsLatticeFamily L) {N : End K V} (hN : IsNilpotent N) (hNL : ∀ x, ∀ v ∈ L x, N v ∈ L x)
    {δ : V →+ V} (hδ : ∀ (f : K) v, δ (f • v) = D f • v + f • δ v) {δ' : Place k K → V →+ V}
    (hδ' : ∀ x (f : K) v, δ' x (f • v) = D f • v + f • δ' x v)
    (hδL : ∀ x, ∀ v ∈ L x, δ' x v ∈ L x) {A : Place k K → End K V}
    (hA : ∀ x v, A x v = δ v - δ' x v) :
    ∃ c : K, ∀ x, LinearMap.trace K V (N * A x) - c ∈ x.ring := by
  obtain ⟨c, hc⟩ := exists_forall_trace_sub_eq hD hL hN hδ hδ' hδL hA
  refine ⟨c, fun x => ?_⟩
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨C, hC, h⟩ := hc x
  rw [h]
  exact trace_mem_ring b fun v hv => hb ▸ hNL x _ (hC v (hb ▸ hv))

end Lattice

variable {V : Type u} [LieRing V] [LieAlgebra K V] [Module k V] {L : Place k K → Submodule k V}

/-- A deformation of a bundle of Lie algebras: the difference of a derivation of the generic fibre
and of derivations of the lattices, over one derivation of the field which keeps all places. -/
structure IsDeformation (L : Place k K → Submodule k V) (D : Derivation ℤ K K) (δ : V →+ V)
    (δ' : Place k K → V →+ V) (a : Place k K → V) : Prop where
  /-- The derivation of the field keeps all places. -/
  ring_mem : ∀ x : Place k K, ∀ f ∈ x.ring, D f ∈ x.ring
  /-- The derivation of the generic fibre is one over that of the field. -/
  leibniz : ∀ (f : K) v, δ (f • v) = D f • v + f • δ v
  /-- The local derivations are ones over that of the field. -/
  leibniz' : ∀ x (f : K) v, δ' x (f • v) = D f • v + f • δ' x v
  /-- The local derivations keep the lattices. -/
  mem : ∀ x, ∀ v ∈ L x, δ' x v ∈ L x
  /-- The difference of the derivations is the bracket with the adele. -/
  lie_eq : ∀ x v, ⁅a x, v⁆ = δ v - δ' x v

variable [IsAlgClosed k] [CharZero k] [IsCurveField k K] [FiniteDimensional K V] [IsKilling K V]
  [IsScalarTower k K V]

/-- **A bundle of Lie algebras with a versal family of deformations has no sections.** -/
theorem H0_eq_bot_of_isDeformation (hg : 2 ≤ genus k K) (hL : IsLatticeFamily L)
    (hb : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x)
    (hd : ∀ x v, v ∈ L x ↔ ∀ u ∈ L x, killingForm K V v u ∈ x.ring) {S : Set (adeles L)}
    (hS : finrank k (H1 L ⧸ Submodule.span k (Submodule.mkQ _ '' S)) ≤ finrank k (H0 L))
    (h : ∀ a ∈ S, ∃ D δ δ', IsDeformation L D δ δ' a) : H0 L = ⊥ := by
  refine H0_eq_bot_of_finrank_quotient_le hg hL hb hd hS (fun a ha s hs => ?_)
    fun a ha s hs hs' => ?_
  · obtain ⟨D, δ, δ', h⟩ := h a ha
    refine Submodule.mem_sup.2 ⟨fun x => δ' x s, mem_boundedAdeles.2 fun x =>
      h.mem x s (mem_H0.1 hs x), _, ⟨-δ s, rfl⟩, funext fun x => ?_⟩
    rw [Pi.add_apply, diag_apply, ← lie_skew, h.lie_eq, neg_sub, sub_eq_add_neg]
  · obtain ⟨D, δ, δ', h⟩ := h a ha
    obtain ⟨c, hc⟩ := exists_forall_trace_sub_mem h.ring_mem hL hs'
      (fun x v hv => hb x s (mem_H0.1 hs x) v hv) h.leibniz h.leibniz' h.mem
      (A := fun x => ad K V (a.1 x)) h.lie_eq
    refine Submodule.mem_sup.2 ⟨_, mem_boundedAdeles.2 hc, _, ⟨c, rfl⟩, funext fun x => ?_⟩
    rw [Pi.add_apply, diag_apply, sub_add_cancel, killingForm_apply_apply]
    rfl

end CurveField
