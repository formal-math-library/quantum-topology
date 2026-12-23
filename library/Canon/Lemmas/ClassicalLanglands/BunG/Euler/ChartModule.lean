/-
Modules with a volume form on the affine part of a curve where a function is finite.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TrivialDeterminant
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation

/-!
# Unimodular modules on a chart

Let `t` be an element of a curve field and `M` a submodule of a vector space with a volume form
`ω`, stable under the elements regular where `t` is finite, on whose tuples `ω` takes regular
values generating the unit ideal. At every place where `t` is finite some tuple of `M` is a basis
of unit volume; its lattice does not depend on the tuple, and `M` is the intersection of these
lattices.

## Main definitions

* `CurveField.IsRegularAway`, `CurveField.IsUnimodular`.

## Main results

* `CurveField.IsUnimodular.exists_basis`, `CurveField.IsUnimodular.mem_basisLattice`,
  `CurveField.IsUnimodular.mem_of_forall`.
* `CurveField.exists_forall_sub_mem_lattice`: strong approximation in a lattice family.
-/

open Module AlgebraicSet Function

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- An element is regular away from the poles of `t` if it is regular wherever `t` is. -/
def IsRegularAway (t f : K) : Prop :=
  ∀ x : Place k K, t ∈ x.ring → f ∈ x.ring

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] {n : ℕ}

/-- A module regular away from the poles of `t` whose top exterior power is trivialised by `ω`. -/
structure IsUnimodular (t : K) (ω : V [⋀^Fin n]→ₗ[K] K) (M : Submodule k V) : Prop where
  /-- Regular elements act on the module. -/
  smul_mem : ∀ f, IsRegularAway k t f → ∀ w ∈ M, f • w ∈ M
  /-- The volumes are regular. -/
  volume_mem : ∀ v : Fin n → V, (∀ i, v i ∈ M) → IsRegularAway k t (ω v)
  /-- The volumes generate the unit ideal. -/
  exists_sum : ∃ (m : ℕ) (c : Fin m → K) (v : Fin m → Fin n → V),
    (∀ j, IsRegularAway k t (c j)) ∧ (∀ j i, v j i ∈ M) ∧ ∑ j, c j * ω (v j) = 1

/-- The coordinates of a vector in a basis are ratios of volumes. -/
theorem repr_mul_volume (ω : V [⋀^Fin n]→ₗ[K] K) (b : Basis (Fin n) K V) (w : V) (i : Fin n) :
    b.repr w i * ω b = ω (update b i w) := by
  conv_rhs => rw [← b.sum_repr w, ω.map_update_sum]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), ω.map_update_smul, update_eq_self,
    smul_eq_mul]
  rw [ω.map_update_smul, ω.map_eq_zero_of_eq (i := i) (j := j) (update b i (b j))
    (by simp [hj]) (Ne.symm hj), smul_zero]

/-- A tuple of non-zero volume in a space of the same dimension is a basis. -/
theorem exists_basis_of_volume_ne_zero [FiniteDimensional K V] (hn : finrank K V = n)
    (ω : V [⋀^Fin n]→ₗ[K] K) {v : Fin n → V} (hv : ω v ≠ 0) :
    ∃ b : Basis (Fin n) K V, ⇑b = v := by
  have hli : LinearIndependent K v := by_contra fun h => hv (ω.map_linearDependent v h)
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)).ge,
    Basis.coe_mk _ _⟩

variable [IsScalarTower k K V]

/-- The volume of vectors in the lattice of a basis is a regular multiple of that of the basis. -/
theorem volume_mem_ring (ω : V [⋀^Fin n]→ₗ[K] K) (b : Basis (Fin n) K V) {x : Place k K}
    (hb : ω b ∈ x.ring) {v : Fin n → V} (hv : ∀ i, v i ∈ basisLattice b x) : ω v ∈ x.ring := by
  have h : ω v = ω b * b.det v := by
    conv_lhs => rw [ω.eq_smul_basis_det b]
    rfl
  rw [h, b.det_apply, Matrix.det_apply]
  refine mul_mem hb (sum_mem fun σ _ => ?_)
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hv i (σ i)) _

namespace IsUnimodular

variable [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] {t : K}
  {ω : V [⋀^Fin n]→ₗ[K] K} {M : Submodule k V} (h : IsUnimodular t ω M)
  (hn : finrank K V = n)

include h hn

omit [IsAlgClosed k] [IsCurveField k K] [IsScalarTower k K V] in
/-- At a place where `t` is finite a tuple of the module is a basis of unit volume. -/
theorem exists_basis (x : Place k K) (hx : t ∈ x.ring) :
    ∃ b : Basis (Fin n) K V, (∀ i, b i ∈ M) ∧ ω b ≠ 0 ∧ ω b ∈ x.ring ∧ (ω b)⁻¹ ∈ x.ring := by
  obtain ⟨m, c, v, hc, hv, hsum⟩ := h.exists_sum
  let p : Fin m → x.ring := fun j => ⟨ω (v j), h.volume_mem _ (hv j) x hx⟩
  let q : Fin m → x.ring := fun j => ⟨c j, hc j x hx⟩
  have hone : ∑ j, q j * p j = 1 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum)
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (p j) := by
    by_contra! hne
    refine (IsLocalRing.maximalIdeal x.ring).ne_top_iff_one.1
      (IsLocalRing.maximalIdeal.isMaximal x.ring).ne_top (hone ▸ ?_)
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hne j)
  obtain ⟨u, hu⟩ := hj
  have hne : ω (v j) ≠ 0 := fun h0 => u.ne_zero (hu.trans (Subtype.ext h0))
  obtain ⟨b, hb⟩ := exists_basis_of_volume_ne_zero hn ω hne
  refine ⟨b, fun i => hb ▸ hv j i, hb ▸ hne, hb ▸ (p j).2, ?_⟩
  have hinv : ((↑u⁻¹ : x.ring) : K) * ω (v j) = 1 := by
    have := congrArg Subtype.val u.inv_mul
    rwa [hu] at this
  rw [hb, ← eq_inv_of_mul_eq_one_left hinv]
  exact (↑u⁻¹ : x.ring).2

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] hn in
/-- The module lies in the lattice of a basis of unit volume. -/
theorem mem_basisLattice {b : Basis (Fin n) K V} (hb : ∀ i, b i ∈ M) {x : Place k K}
    (hx : t ∈ x.ring) (hb0 : ω b ≠ 0) (hbinv : (ω b)⁻¹ ∈ x.ring) {w : V} (hw : w ∈ M) :
    w ∈ basisLattice b x := fun i => by
  rw [eq_div_of_mul_eq hb0 (repr_mul_volume ω b w i), div_eq_mul_inv]
  refine mul_mem (h.volume_mem _ (fun j => ?_) x hx) hbinv
  rcases eq_or_ne j i with rfl | hj
  · simpa using hw
  · simpa [hj] using hb j

omit [IsAlgClosed k] [IsCurveField k K] in
/-- A vector in all lattices of bases of unit volume lies in the module. -/
theorem mem_of_forall {w : V}
    (hw : ∀ x : Place k K, t ∈ x.ring → ∀ b : Basis (Fin n) K V, (∀ i, b i ∈ M) → ω b ≠ 0 →
      ω b ∈ x.ring → (ω b)⁻¹ ∈ x.ring → w ∈ basisLattice b x) : w ∈ M := by
  obtain ⟨m, c, v, hc, hv, hsum⟩ := h.exists_sum
  rw [← one_smul K w, ← hsum, Finset.sum_smul]
  refine M.sum_mem fun j _ => ?_
  rw [mul_smul]
  refine h.smul_mem _ (hc j) _ ?_
  rcases eq_or_ne (ω (v j)) 0 with h0 | h0
  · rw [h0, zero_smul]
    exact M.zero_mem
  obtain ⟨b, hb⟩ := exists_basis_of_volume_ne_zero hn ω h0
  rw [← hb, ← b.sum_repr w, Finset.smul_sum]
  refine M.sum_mem fun i _ => ?_
  rw [smul_smul, mul_comm]
  refine h.smul_mem _ (fun x hx => ?_) _ (hb ▸ hv j i)
  obtain ⟨b', hb', hb'0, hb'1, hb'2⟩ := h.exists_basis hn x hx
  rw [repr_mul_volume]
  refine volume_mem_ring ω b' hb'1 fun l => ?_
  rcases eq_or_ne l i with rfl | hl
  · simpa using hw x hx b' hb' hb'0 hb'1 hb'2
  · simpa [hl, hb] using h.mem_basisLattice hb' hx hb'0 hb'2 (hv j l)

end IsUnimodular

/-- **Strong approximation in a lattice family**: vectors at the places where `t` is finite,
almost all in the lattices, are met by one vector. -/
theorem exists_forall_sub_mem_lattice [IsAlgClosed k] [IsCurveField k K]
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) {t : K} (ht : Transcendental k t)
    {a : Place k K → V} (ha : a ∈ adeles L) :
    ∃ v : V, ∀ x : Place k K, t ∈ x.ring → v - a x ∈ L x := by
  classical
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose bx hbx using hL.exists_basis
  let S : Finset (Place k K) :=
    ((hb.union (mem_adeles.1 ha)).toFinset).filter fun x => t ∈ x.ring
  have hS : ∀ x ∈ S, t ∈ x.ring := fun x hx => (Finset.mem_filter.1 hx).2
  have hout : ∀ x, t ∈ x.ring → x ∉ S → L x = basisLattice b x ∧ a x ∈ L x := fun x htx hx => by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq,
      htx, and_true, not_or, not_not] at hx
    exact hx
  let N : ℕ := ∑ x ∈ S, ∑ i, ∑ j, (ord x ((bx x).repr (b i) j)).natAbs
  obtain ⟨p, hp0, -, hp⟩ := exists_aeval_mul_mem ht S hS 1 N
  set q := Polynomial.aeval t p
  have hq : q ≠ 0 := transcendental_iff.1 ht p |>.mt hp0
  have hqb : ∀ i x, t ∈ x.ring → q • b i ∈ L x := fun i x htx => by
    by_cases hx : x ∈ S
    · rw [hbx x, mem_basisLattice]
      intro j
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      refine mul_mem_ring_of_le x (N := N) ?_ (Or.inr (by simpa using (hp x hx).2 one_ne_zero))
      have h₁ := Finset.single_le_sum (f := fun j => (ord x ((bx x).repr (b i) j)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h₂ := Finset.single_le_sum (f := fun i => ∑ j, (ord x ((bx x).repr (b i) j)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h₃ := Finset.single_le_sum
        (f := fun x => ∑ i, ∑ j, (ord x ((bx x).repr (b i) j)).natAbs)
        (fun _ _ => Nat.zero_le _) hx
      omega
    · rw [(hout x htx hx).1]
      exact smul_mem_basisLattice b (aeval_mem_ring x htx p) (self_mem_basisLattice b x i)
  have hsmul : ∀ x, ∀ f ∈ x.ring, ∀ w ∈ L x, f • w ∈ L x := fun x f hf w hw => by
    rw [hbx x] at hw ⊢
    exact smul_mem_basisLattice _ hf hw
  choose f hf₁ hf₂ using fun i => exists_strong_approximation ht S hS fun x => b.repr (a x) i / q
  refine ⟨∑ i, f i • q • b i, fun x htx => ?_⟩
  by_cases hx : x ∈ S
  · have hax : ∑ i, (b.repr (a x) i / q) • q • b i = a x := by
      simp_rw [smul_smul, div_mul_cancel₀ _ hq]
      exact b.sum_repr _
    have h : ∑ i, f i • q • b i - a x = ∑ i, (f i - b.repr (a x) i / q) • q • b i := by
      rw [Finset.sum_congr rfl fun i _ => sub_smul (f i) _ (q • b i), Finset.sum_sub_distrib, hax]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => hsmul x _ (hf₁ i x hx) _ (hqb i x htx)
  · exact sub_mem (Submodule.sum_mem _ fun i _ => hsmul x _ (hf₂ i x htx hx) _ (hqb i x htx))
      (hout x htx hx).2

end CurveField
