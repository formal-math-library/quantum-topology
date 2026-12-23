import Canon.RepresentationTheory.Endoscopy.SatakeDatum
import Mathlib.GroupTheory.Commensurable
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The Satake transform is multiplicative
-/

noncomputable section

namespace ComplementaryLemmas

/-- The ratio of the volumes of commensurable subgroups is multiplicative. -/
theorem relIndex_ratio_mul {G : Type*} [Group G] {U V W : Subgroup G} (hUV : U.Commensurable V)
    (hVW : V.Commensurable W) :
    (U.relIndex V / V.relIndex U : ℝ) * (V.relIndex W / W.relIndex V) =
      U.relIndex W / W.relIndex U := by
  set Z := U ⊓ V ⊓ W
  have hV : Z.relIndex V ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hUV.1
      (by rw [Subgroup.relIndex_self]; exact one_ne_zero)) hVW.2
  have ne_zero : ∀ A B : Subgroup G, Z.relIndex A ≠ 0 → Z.relIndex (A ⊓ B) ≠ 0 := fun A B h h' =>
    h (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h')
  have hU : Z.relIndex U ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero
      (by rw [Subgroup.relIndex_self]; exact one_ne_zero) hUV.2) (hUV.trans hVW).2
  have key : ∀ A B : Subgroup G, Z ≤ A ⊓ B → Z.relIndex (A ⊓ B) ≠ 0 →
      (A.relIndex B / B.relIndex A : ℝ) = Z.relIndex B / Z.relIndex A := fun A B hle hne => by
    have e1 : (Z.relIndex (A ⊓ B) : ℝ) * A.relIndex B = Z.relIndex B := by
      rw [← Subgroup.inf_relIndex_right A B, ← Nat.cast_mul,
        Subgroup.relIndex_mul_relIndex _ _ _ hle inf_le_right]
    have e2 : (Z.relIndex (A ⊓ B) : ℝ) * B.relIndex A = Z.relIndex A := by
      rw [← Subgroup.inf_relIndex_left A B, ← Nat.cast_mul,
        Subgroup.relIndex_mul_relIndex _ _ _ hle inf_le_left]
    rw [← e1, ← e2, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hne)]
  rw [key U V inf_le_left (ne_zero U V hU),
    key V W (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (ne_zero V W hV),
    key U W (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (ne_zero U W hU),
    div_mul_div_comm, mul_comm, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hV)]

section Cosets

variable {G : Type*} [Group G] {K : Subgroup G}

/-- A sum over the cosets of `K` is invariant under left translation. -/
theorem finsum_coset_mul_left {F : G → ℂ} (hF : ∀ k ∈ K, ∀ g, F (g * k) = F g) (g : G) :
    ∑ᶠ y : G ⧸ K, F (g * y.out) = ∑ᶠ y : G ⧸ K, F y.out := by
  rw [← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (G ⧸ K)) (f := fun y => F y.out)]
  refine finsum_congr fun y => ?_
  have h : ((g • y : G ⧸ K).out)⁻¹ * (g * y.out) ∈ K := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
      QuotientGroup.out_eq']
  have e : g * y.out = (g • y : G ⧸ K).out * ((g • y : G ⧸ K).out⁻¹ * (g * y.out)) :=
    (mul_inv_cancel_left _ _).symm
  rw [e, hF _ h]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A spherical function is supported on finitely many cosets. -/
theorem finite_support_out (hK : IsOpen (K : Set G)) {f : G → ℂ} (hf : HasCompactSupport f) :
    (Function.support fun y : G ⧸ K => f y.out).Finite := by
  have := QuotientGroup.discreteTopology hK
  refine ((hf.isCompact.image (QuotientGroup.continuous_mk (N := K))).finite_of_discrete).subset
    fun y hy => ⟨y.out, subset_tsupport _ hy, QuotientGroup.out_eq' y⟩

/-- Two compact open subgroups are commensurable. -/
theorem relIndex_ne_zero_of_isCompact {K' : Subgroup G} (hK : IsOpen (K : Set G))
    (hK' : IsCompact (K' : Set G)) : K.relIndex K' ≠ 0 := by
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  have := (K.subgroupOf K').quotient_finite_of_isOpen (hK.preimage continuous_subtype_val)
  exact Subgroup.index_ne_zero_of_finite

end Cosets

namespace SatakeDatum

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {Ghat : Type*} [Group Ghat]
  {θ : MulAut Ghat} (D : SatakeDatum K θ)

/-- Left translation by the unipotent radical does not change the position. -/
theorem position_mul_left {n : G} (hn : n ∈ D.N) (g : G) : D.position (n * g) = D.position g := by
  obtain ⟨n', hn', k, hk, e⟩ := D.exists_eq_mul g
  conv_lhs => rw [e, ← mul_assoc, ← mul_assoc]
  exact D.position_mul _ _ (D.N.mul_mem hn hn') _ hk

/-- Right translation by `K` does not change the position. -/
theorem position_mul_right (g : G) {k : G} (hk : k ∈ K) : D.position (g * k) = D.position g := by
  obtain ⟨n', hn', k', hk', e⟩ := D.exists_eq_mul g
  conv_lhs => rw [e, mul_assoc]
  exact D.position_mul _ _ hn' _ (K.mul_mem hk' hk)

/-- Left translation by `μ(ϖ)` adds `μ` to the position. -/
theorem position_value_mul (μ : Multiplicative D.A) (g : G) :
    D.position (D.value μ * g) = μ * D.position g := by
  obtain ⟨n', hn', k, hk, e⟩ := D.exists_eq_mul g
  have h : D.value μ * g =
      D.value μ * n' * (D.value μ)⁻¹ * D.value (μ * D.position g) * k := by
    conv_lhs => rw [e]
    rw [map_mul]
    group
  rw [h]
  exact D.position_mul _ _ (D.conj_mem μ n' hn') _ hk

/-- The position of `1`. -/
theorem position_one : D.position 1 = 1 := by
  have h := D.position_mul 1 1 D.N.one_mem 1 K.one_mem
  rwa [map_one, mul_one, mul_one] at h

/-- Conjugation by `μ(ϖ)` preserves the unipotent radical. -/
theorem map_conj_N (μ : Multiplicative D.A) :
    D.N.map (MulAut.conj (D.value μ)).toMonoidHom = D.N := by
  refine le_antisymm ?_ fun n hn => ⟨(D.value μ)⁻¹ * n * D.value μ, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact D.conj_mem μ n hn
  · have h := D.conj_mem μ⁻¹ n hn
    rwa [map_inv, inv_inv] at h
  · show D.value μ * ((D.value μ)⁻¹ * n * D.value μ) * (D.value μ)⁻¹ = n
    group

variable [IsTopologicalGroup G]

/-- `N(F) ∩ K` is commensurable with its conjugate under `μ(ϖ)`. -/
theorem commensurable (μ : Multiplicative D.A) :
    (K ⊓ D.N).Commensurable ((K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom) := by
  set c := (MulAut.conj (D.value μ)).toMonoidHom
  have hc : Function.Injective c := (MulAut.conj (D.value μ)).injective
  have hcont : Continuous c := by
    show Continuous fun x => D.value μ * x * (D.value μ)⁻¹
    fun_prop
  have hcomp : IsCompact ((K.map c : Subgroup G) : Set G) := D.isCompact_K.image hcont
  have hopen : IsOpen ((K.map c : Subgroup G) : Set G) := by
    have e : ((K.map c : Subgroup G) : Set G) =
        (fun x => (D.value μ)⁻¹ * x * D.value μ) ⁻¹' (K : Set G) := by
      ext x
      refine ⟨?_, fun hx => ⟨_, hx, ?_⟩⟩
      · rintro ⟨k, hk, rfl⟩
        show (D.value μ)⁻¹ * (D.value μ * k * (D.value μ)⁻¹) * D.value μ ∈ K
        have : (D.value μ)⁻¹ * (D.value μ * k * (D.value μ)⁻¹) * D.value μ = k := by group
        rwa [this]
      · show D.value μ * ((D.value μ)⁻¹ * x * D.value μ) * (D.value μ)⁻¹ = x
        group
    rw [e]
    exact D.isOpen_K.preimage (by fun_prop)
  rw [Subgroup.map_inf _ _ _ hc, D.map_conj_N]
  have key : ∀ A B : Subgroup G, A.relIndex B ≠ 0 → (A ⊓ D.N).relIndex (B ⊓ D.N) ≠ 0 :=
    fun A B h => Subgroup.relIndex_inter_ne_zero h D.N
  exact ⟨key _ _ (relIndex_ne_zero_of_isCompact D.isOpen_K hcomp),
    key _ _ (relIndex_ne_zero_of_isCompact hopen D.isCompact_K)⟩

/-- The modulus is multiplicative. -/
theorem modulus_mul (μ ν : Multiplicative D.A) :
    D.modulus (μ * ν) = D.modulus μ * D.modulus ν := by
  have hμ : Function.Injective (MulAut.conj (D.value μ)).toMonoidHom :=
    (MulAut.conj (D.value μ)).injective
  have e : (K ⊓ D.N).map (MulAut.conj (D.value (μ * ν))).toMonoidHom =
      ((K ⊓ D.N).map (MulAut.conj (D.value ν)).toMonoidHom).map
        (MulAut.conj (D.value μ)).toMonoidHom := by
    rw [Subgroup.map_map, map_mul, map_mul]
    rfl
  have h := D.commensurable ν
  have h' : ((K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom).Commensurable
      ((K ⊓ D.N).map (MulAut.conj (D.value (μ * ν))).toMonoidHom) := by
    rw [e]
    exact ⟨by rw [Subgroup.relIndex_map_map_of_injective _ _ hμ]; exact h.1,
      by rw [Subgroup.relIndex_map_map_of_injective _ _ hμ]; exact h.2⟩
  simp only [modulus]
  rw [← relIndex_ratio_mul (D.commensurable μ) h']
  congr 1
  rw [e, Subgroup.relIndex_map_map_of_injective _ _ hμ,
    Subgroup.relIndex_map_map_of_injective _ _ hμ]

/-- The modulus is positive. -/
theorem modulus_pos (μ : Multiplicative D.A) : 0 < D.modulus μ :=
  div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (D.commensurable μ).1))
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (D.commensurable μ).2))

/-- The modulus of `1`. -/
theorem modulus_one : D.modulus 1 = 1 := by
  have h := D.modulus_mul 1 1
  rw [mul_one] at h
  exact (mul_eq_left₀ (D.modulus_pos 1).ne').1 h.symm

section SphericalVector

variable (t : Multiplicative D.X →* ℂˣ)

omit [IsTopologicalGroup G] in
/-- The spherical vector is invariant under `K`. -/
theorem sphericalVector_mul_right (g : G) {k : G} (hk : k ∈ K) :
    D.sphericalVector t (g * k) = D.sphericalVector t g := by
  simp only [sphericalVector, D.position_mul_right g hk]

/-- The spherical vector is `1` at `1`. -/
theorem sphericalVector_one : D.sphericalVector t 1 = 1 := by
  simp only [sphericalVector, D.position_one, D.modulus_one, Real.sqrt_one, Complex.ofReal_one,
    toAdd_one, ZeroMemClass.coe_zero, ofAdd_zero, map_one, Units.val_one, mul_one]

/-- Left translation by `n μ(ϖ)` multiplies the spherical vector by its value there. -/
theorem sphericalVector_value_mul {n : G} (hn : n ∈ D.N) (μ : Multiplicative D.A) (g : G) :
    D.sphericalVector t (n * D.value μ * g) =
      D.sphericalVector t (n * D.value μ) * D.sphericalVector t g := by
  have h : D.position (n * D.value μ) = μ := by
    have := D.position_mul μ n hn 1 K.one_mem
    rwa [mul_one] at this
  simp only [sphericalVector, h]
  rw [mul_assoc n, D.position_mul_left hn, D.position_value_mul, D.modulus_mul,
    Real.sqrt_mul (D.modulus_pos μ).le, toAdd_mul, AddSubgroup.coe_add, ofAdd_add, map_mul,
    Units.val_mul]
  push_cast
  ring

end SphericalVector

variable {f g : G → ℂ} (t : Multiplicative D.X →* ℂˣ)

/-- A spherical function acts on the spherical vector by its Satake transform. -/
theorem finsum_mul_sphericalVector (hf : f ∈ K.sphericalHeckeAlgebra ℂ) (x : G) :
    ∑ᶠ y : G ⧸ K, f y.out * D.sphericalVector t (x * y.out) =
      D.sphericalVector t x * D.satake f t := by
  obtain ⟨n, hn, k, hk, e⟩ := D.exists_eq_mul x
  have hx : D.sphericalVector t x = D.sphericalVector t (n * D.value (D.position x)) := by
    conv_lhs => rw [e]
    exact D.sphericalVector_mul_right t _ hk
  have h : ∀ y : G, f y * D.sphericalVector t (x * y) =
      D.sphericalVector t x * (f (k * y) * D.sphericalVector t (k * y)) := fun y => by
    rw [hx, hf.2.1 k hk y, e, mul_assoc _ k, D.sphericalVector_value_mul t hn,
      ← e]
    ring
  simp only [h]
  rw [← mul_finsum, finsum_coset_mul_left (K := K)
    (F := fun y => f y * D.sphericalVector t y) fun k hk y => by
      show f (y * k) * D.sphericalVector t (y * k) = _
      rw [hf.2.2 k hk, D.sphericalVector_mul_right t y hk]]
  rfl

/-- The summands of the Satake transform vanish outside finitely many cosets. -/
theorem finite_support_satake (hf : f ∈ K.sphericalHeckeAlgebra ℂ) :
    (Function.support fun y : G ⧸ K => f y.out * D.sphericalVector t y.out).Finite :=
  (finite_support_out D.isOpen_K hf.1.1).subset fun _ hy => left_ne_zero_of_mul hy

/-- The Satake transform is additive. -/
theorem satake_sub (hf : f ∈ K.sphericalHeckeAlgebra ℂ) (hg : g ∈ K.sphericalHeckeAlgebra ℂ) :
    D.satake (f - g) t = D.satake f t - D.satake g t := by
  rw [satake, satake, satake, ← finsum_sub_distrib (D.finite_support_satake t hf)
    (D.finite_support_satake t hg)]
  exact finsum_congr fun y => sub_mul _ _ _

/-- The unit of the spherical Hecke algebra has the Satake transform `1`. -/
theorem satake_indicator : D.satake ((K : Set G).indicator 1) t = 1 := by
  rw [satake, finsum_eq_single _ (QuotientGroup.mk 1) fun y hy => ?_]
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
    rw [hk, one_mul, Set.indicator_of_mem k.2, Pi.one_apply, one_mul, ← one_mul k.1,
      D.sphericalVector_mul_right t 1 k.2, D.sphericalVector_one]
  · rw [Set.indicator_of_notMem (fun h => hy ?_), zero_mul]
    rw [← QuotientGroup.out_eq' y, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact h

/-- The Satake transform is multiplicative. -/
theorem satake_sphericalConvolution (hf : f ∈ K.sphericalHeckeAlgebra ℂ)
    (hg : g ∈ K.sphericalHeckeAlgebra ℂ) :
    D.satake (K.sphericalConvolution f g) t = D.satake f t * D.satake g t := by
  have hA := finite_support_out D.isOpen_K hf.1.1
  have hconv : ∀ x : G, K.sphericalConvolution f g x =
      ∑ y ∈ hA.toFinset, f y.out * g (y.out⁻¹ * x) := fun x =>
    finsum_eq_sum_of_support_subset _ fun y hy => by
      rw [Set.Finite.coe_toFinset]
      exact left_ne_zero_of_mul hy
  have hinner : ∀ y : G, ∑ᶠ x : G ⧸ K, g (y⁻¹ * x.out) * D.sphericalVector t x.out =
      D.sphericalVector t y * D.satake g t := fun y => by
    rw [← D.finsum_mul_sphericalVector t hg y, ← finsum_coset_mul_left (K := K)
      (F := fun x => g (y⁻¹ * x) * D.sphericalVector t x) (fun k hk x => by
        show g (y⁻¹ * (x * k)) * D.sphericalVector t (x * k) = _
        rw [← mul_assoc, hg.2.2 k hk, D.sphericalVector_mul_right t x hk]) y]
    exact finsum_congr fun x => by rw [inv_mul_cancel_left]
  have hsupp : ∀ y : G, (Function.support fun x : G ⧸ K =>
      g (y⁻¹ * x.out) * D.sphericalVector t x.out).Finite := fun y => by
    refine (finite_support_out (K := K) D.isOpen_K (f := fun x => g (y⁻¹ * x)) ?_).subset
      fun x hx => left_ne_zero_of_mul hx
    exact hg.1.1.comp_homeomorph (Homeomorph.mulLeft y⁻¹)
  have hcomm := finsum_sum_comm hA.toFinset (fun x y : G ⧸ K =>
    f y.out * (g (y.out⁻¹ * x.out) * D.sphericalVector t x.out)) fun y _ =>
      (hsupp y.out).subset fun x hx => right_ne_zero_of_mul hx
  simp only [← mul_finsum, hinner] at hcomm
  have hsat : D.satake f t = ∑ y ∈ hA.toFinset, f y.out * D.sphericalVector t y.out :=
    finsum_eq_sum_of_support_subset _ fun y hy => by
      rw [Set.Finite.coe_toFinset]
      exact left_ne_zero_of_mul hy
  rw [satake, finsum_congr fun x => by rw [hconv, Finset.sum_mul,
    Finset.sum_congr rfl fun y _ => mul_assoc _ _ _], hcomm, hsat, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

end SatakeDatum

end ComplementaryLemmas
