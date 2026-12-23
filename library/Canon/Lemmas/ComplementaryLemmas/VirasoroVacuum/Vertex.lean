import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Algebra
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Form

/-!
# The three-point vertex of a vacuum representation

The matrix elements of the fields at the point `1` form a trilinear map. Its behaviour under the
modes of the fields follows from the Borcherds identity.
-/

open VertexOperator VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}

namespace IsVacuum

variable (H : IsVacuum L c Ω)

include H in
/-- Every vector is a sum of eigenvectors of `L 0`. -/
theorem induction {P : V → Prop} (h : ∀ (k : ℕ) (v : V), L 0 v = (k : ℂ) • v → P v)
    (hadd : ∀ v w, P v → P w → P (v + w)) (v : V) : P v := by
  have hv : v ∈ ⨆ k : ℕ, Module.End.eigenspace (L 0) (k : ℂ) :=
    H.iSup_eigenspace ▸ Submodule.mem_top
  exact Submodule.iSup_induction (motive := P) _ hv
    (fun k v hv => h k v (Module.End.mem_eigenspace_iff.1 hv))
    (h 0 0 (by rw [map_zero, smul_zero])) hadd

/-- The commutator of a mode of the energy-momentum tensor with a mode of a field. -/
theorem apply_ncoeff (m n : ℤ) (a v : V) : L (m - 1) (ncoeff (H.stateField a) n v) =
    ncoeff (H.stateField a) n (L (m - 1) v) + ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j •
      ncoeff (H.stateField (L (j - 1) a)) (m + n - j) v := by
  have h := ncoeff_ncoeff H.chiralAlgebra.borcherds (L (-2) Ω) a m n v
  simp only [← ncoeff_stateField_conformal H]
  exact h

theorem apply_zero_ncoeff {a b : V} {μ ν : ℂ} (ha : L 0 a = μ • a) (hb : L 0 b = ν • b) (n : ℤ) :
    L 0 (ncoeff (H.stateField a) n b) = (μ + ν - n - 1) • ncoeff (H.stateField a) n b := by
  have h := H.apply_ncoeff 1 n a b
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hj2
    refine hj ?_
    dsimp only
    rw [Int.cast_one, ← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_smul], Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [hb, ha, H.ncoeff_stateField_translation] at h
  rw [h]
  module

variable {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B)

omit H in
theorem _root_.ComplementaryLemmas.VirasoroVacuum.IsContravariant.apply_eq_zero {u v : V} {μ ν : ℂ}
    (hB : IsContravariant L Ω B) (hu : L 0 u = μ • u) (hv : L 0 v = ν • v) (h : μ ≠ ν) :
    B u v = 0 := by
  have h' := hB.adjoint 0 u v
  rw [neg_zero, hu, hv, map_smul, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul] at h'
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h)

include hB in
/-- Almost all matrix elements of the modes of a field are zero. -/
theorem finite_support (u a v : V) :
    (Function.support fun n : ℤ => B u (ncoeff (H.stateField a) n v)).Finite := by
  induction u using H.induction with
  | hadd u u' h h' =>
    simp only [map_add, LinearMap.add_apply]
    exact (h.union h').subset (Function.support_add _ _)
  | h i u hu =>
    induction a using H.induction with
    | hadd a a' h h' =>
      simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      exact (h.union h').subset (Function.support_add _ _)
    | h j a ha =>
      induction v using H.induction with
      | hadd v v' h h' =>
        simp only [map_add]
        exact (h.union h').subset (Function.support_add _ _)
      | h k v hv =>
        refine (Set.finite_singleton ((j : ℤ) + k - i - 1)).subset fun n hn => ?_
        by_contra hn'
        refine hn (hB.apply_eq_zero hu (H.apply_zero_ncoeff ha hv n) fun h => hn' ?_)
        have h' : (i : ℤ) = j + k - n - 1 := by exact_mod_cast h
        rw [Set.mem_singleton_iff]
        omega

include hB in
theorem finite_support_add (k : ℤ) (u a v : V) : Function.HasFiniteSupport fun n : ℤ =>
    B u (ncoeff (H.stateField a) (n + k) v) :=
  Function.HasFiniteSupport.fun_comp_of_injective
    (f := fun n => B u (ncoeff (H.stateField a) n v)) (add_left_injective k)
    (H.finite_support hB u a v)

/-- The matrix elements of the fields at the point `1`. -/
def vertex : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u a =>
    { toFun := fun v => ∑ᶠ n : ℤ, B u (ncoeff (H.stateField a) n v)
      map_add' := fun v v' => by
        rw [← finsum_add_distrib (H.finite_support hB u a v) (H.finite_support hB u a v')]
        simp only [map_add]
      map_smul' := fun r v => by
        simp only [map_smul, RingHom.id_apply, smul_finsum] })
    (fun u u' a => LinearMap.ext fun v => by
      refine Eq.trans ?_
        (finsum_add_distrib (H.finite_support hB u a v) (H.finite_support hB u' a v))
      simp)
    (fun r u a => LinearMap.ext fun v => by
      refine Eq.trans ?_ (smul_finsum r _).symm
      simp)
    (fun u a a' => LinearMap.ext fun v => by
      refine Eq.trans ?_
        (finsum_add_distrib (H.finite_support hB u a v) (H.finite_support hB u a' v))
      simp)
    fun r u a => LinearMap.ext fun v => by
      refine Eq.trans ?_ (smul_finsum r _).symm
      simp

theorem vertex_apply (u a v : V) :
    H.vertex hB u a v = ∑ᶠ n : ℤ, B u (ncoeff (H.stateField a) n v) := rfl

theorem vertex_vacuum (u v : V) : H.vertex hB u Ω v = B u v := by
  rw [vertex_apply, stateField_vacuum, finsum_eq_single _ (-1) fun n hn => by
    rw [ncoeff_identity, if_neg hn, LinearMap.zero_apply, map_zero], ncoeff_identity, if_pos rfl,
    Module.End.one_apply]

/-- A field creates its state from the vacuum, up to descendants. -/
theorem vertex_vacuum_right {u : V} (hu : L 1 u = 0) (a : V) : H.vertex hB u a Ω = B u a := by
  rw [vertex_apply, finsum_eq_single _ (-1) fun n hn => ?_, ncoeff_stateField_neg_one_vacuum]
  have h := (H.stateField_mem_localFields a).2.1 (n + 1) Ω
  rw [H.apply_vacuum _ le_rfl, map_zero, zero_sub, add_sub_cancel_right] at h
  have h' := hB.adjoint 1 u (ncoeff (H.stateField a) (n + 1) Ω)
  rw [hu, map_zero, LinearMap.zero_apply, h, map_neg, map_zsmul, eq_comm, neg_eq_zero,
    smul_eq_zero] at h'
  exact h'.resolve_left (by omega)

theorem vertex_apply_add (k : ℤ) (u a v : V) :
    ∑ᶠ n : ℤ, B u (ncoeff (H.stateField a) (n + k) v) = H.vertex hB u a v :=
  finsum_comp_equiv (Equiv.addRight k) (f := fun n => B u (ncoeff (H.stateField a) n v))

/-- A mode of a field under the vertex. -/
theorem finsum_ncoeff_ncoeff (m : ℤ) (u b a v : V) :
    ∑ᶠ n : ℤ, B u (ncoeff (H.stateField b) m (ncoeff (H.stateField a) n v)) =
      H.vertex hB u a (ncoeff (H.stateField b) m v) +
        ∑ᶠ i : ℕ, Ring.choose (m : ℂ) i * H.vertex hB u (ncoeff (H.stateField b) i a) v := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero (H.stateField b) a
  have hK' (i : ℕ) (hi : K.toNat ≤ i) : ncoeff (H.stateField b) i a = 0 := hK i (by omega)
  have h (n : ℤ) : B u (ncoeff (H.stateField b) m (ncoeff (H.stateField a) n v)) =
      B u (ncoeff (H.stateField a) n (ncoeff (H.stateField b) m v)) +
        ∑ i ∈ Finset.range K.toNat, Ring.choose (m : ℂ) i *
          B u (ncoeff (H.stateField (ncoeff (H.stateField b) i a)) (n + (m - i)) v) := by
    have h' := ncoeff_ncoeff H.chiralAlgebra.borcherds b a m n v
    change ncoeff (H.stateField b) m (ncoeff (H.stateField a) n v) =
      ncoeff (H.stateField a) n (ncoeff (H.stateField b) m v) + ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j •
        ncoeff (H.stateField (ncoeff (H.stateField b) j a)) (m + n - j) v at h'
    rw [h', finsum_eq_sum_range fun i hi => by
      rw [hK' i hi, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero], map_add,
      map_sum]
    simp only [map_smul, smul_eq_mul, add_comm m n, add_sub_assoc]
  have hfin (i : ℕ) : Function.HasFiniteSupport fun n : ℤ => Ring.choose (m : ℂ) i *
      B u (ncoeff (H.stateField (ncoeff (H.stateField b) i a)) (n + (m - i)) v) :=
    (H.finite_support_add hB _ u _ v).fun_mul_right _
  simp only [h]
  rw [finsum_add_distrib (H.finite_support hB u a _) (by fun_prop (disch := assumption)),
    finsum_sum_comm _ _ fun i _ => hfin i, finsum_eq_sum_range fun i hi => by
      rw [hK' i hi, map_zero, LinearMap.zero_apply, mul_zero] ]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_finsum, vertex_apply_add]

/-- A Virasoro mode under the vertex. -/
theorem vertex_apply_left (m : ℤ) (u a v : V) : H.vertex hB (L (1 - m) u) a v =
    H.vertex hB u a (L (m - 1) v) +
      ∑ᶠ i : ℕ, Ring.choose (m : ℂ) i * H.vertex hB u (L (i - 1) a) v := by
  have h := H.finsum_ncoeff_ncoeff hB m u (L (-2) Ω) a v
  simp only [ncoeff_stateField_conformal] at h
  rw [← h, vertex_apply]
  refine finsum_congr fun n => ?_
  rw [hB.adjoint, neg_sub]

theorem vertex_one_left (u a v : V) : H.vertex hB (L 1 u) a v =
    H.vertex hB u a (L (-1) v) + H.vertex hB u (L (-1) a) v := by
  have h := H.vertex_apply_left hB 0 u a v
  rw [finsum_eq_single _ 0 fun i hi => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hi), zero_mul] ] at h
  simpa using h

theorem vertex_zero_left (u a v : V) : H.vertex hB (L 0 u) a v =
    H.vertex hB u a (L 0 v) + H.vertex hB u (L (-1) a + L 0 a) v := by
  have h := H.vertex_apply_left hB 1 u a v
  rw [finsum_eq_sum_range (L := 2) fun i hi => by
    rw [Int.cast_one, ← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_mul] ] at h
  simpa [Finset.sum_range_succ] using h

theorem vertex_neg_one_left (u a v : V) : H.vertex hB (L (-1) u) a v =
    H.vertex hB u a (L 1 v) + H.vertex hB u (L (-1) a + (2 : ℂ) • L 0 a + L 1 a) v := by
  have h := H.vertex_apply_left hB 2 u a v
  rw [finsum_eq_sum_range (L := 3) fun i hi => by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_mul] ] at h
  have h2 : Ring.choose (2 : ℂ) 2 = 1 := by
    rw [← Nat.cast_ofNat, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  simpa [Finset.sum_range_succ, h2] using h

/-- The recursion for a product with the energy-momentum tensor. -/
theorem vertex_conformal (u a v : V) {M : ℕ} (hu : ∀ i : ℕ, M ≤ i → L (i + 2) u = 0)
    (hv : ∀ i : ℕ, M ≤ i → L (i - 1) v = 0) : H.vertex hB u (L (-2) a) v =
      ∑ i ∈ Finset.range M, H.vertex hB (L (i + 2) u) a v +
        ∑ i ∈ Finset.range M, H.vertex hB u a (L (i - 1) v) := by
  have hY : H.stateField (L (-2) a) = product (H.stateField (L (-2) Ω)) (H.stateField a) (-1) := by
    rw [← stateField_ncoeff, ncoeff_stateField_conformal]
    rfl
  have h (n : ℤ) : B u (ncoeff (H.stateField (L (-2) a)) n v) =
      ∑ i ∈ Finset.range M, B (L (i + 2) u) (ncoeff (H.stateField a) (n + i) v) +
        ∑ i ∈ Finset.range M, B u (ncoeff (H.stateField a) (n + (-1 - i)) (L (i - 1) v)) := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (eventually_ncoeff_eq_zero (H.stateField a) n v)
    have h1 (i : ℕ) : B u (L (-1 - i - 1) (ncoeff (H.stateField a) (n + i) v)) =
        B (L (i + 2) u) (ncoeff (H.stateField a) (n + i) v) := by
      rw [hB.adjoint]
      congr 3
      ring
    rw [hY, ncoeff_product_neg_one]
    simp only [ncoeff_stateField_conformal]
    rw [finsum_eq_sum_range fun i hi => by rw [hK i hi, map_zero],
      finsum_eq_sum_range fun i hi => by rw [hv i hi, map_zero], map_add, map_sum, map_sum]
    simp only [h1]
    rw [← finsum_eq_sum_range fun i hi => by rw [hK i hi, map_zero],
      finsum_eq_sum_range fun i hi => by rw [hu i hi, map_zero, LinearMap.zero_apply] ]
    simp only [sub_eq_add_neg, add_assoc]
  rw [vertex_apply, finsum_congr h,
    finsum_add_distrib (.sum (fun i : ℕ => H.finite_support_add hB i (L (i + 2) u) a v) _)
      (.sum (fun i : ℕ => H.finite_support_add hB (-1 - i) u a (L (i - 1) v)) _),
    finsum_sum_comm _ _ fun i _ => H.finite_support_add hB _ _ _ _,
    finsum_sum_comm _ _ fun i _ => H.finite_support_add hB _ _ _ _]
  simp only [H.vertex_apply_add hB]

end IsVacuum

end ComplementaryLemmas.VirasoroVacuum
