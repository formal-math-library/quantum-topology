import Canon.GroupTheory.Nilpotent.Filtration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section

open DualNumber

namespace NilpotentFiltrationSanity

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The cyclic group of order three, written multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

private theorem c2_mul_self (g : C2) : g * g = 1 := by
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key (Multiplicative.toAdd g)

private theorem two_zsmul_abelianization_c2 (a : Additive (Abelianization C2)) :
    (2 : ℤ) • a = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, Additive.ofMul b = a := ⟨a.toMul, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g, Abelianization.of g = b := QuotientGroup.mk_surjective b
  rw [← ofMul_zpow, ← map_zpow, zpow_two, c2_mul_self, map_one, ofMul_one]

/-- Degenerate: `H₁(ℤ/2; ℚ) = H₁(ℤ/2) ⊗ ℚ = 0`. -/
theorem baseChange_rat_c2_subsingleton : Subsingleton (Abelianization.BaseChange ℚ C2) := by
  suffices h : ∀ z : Abelianization.BaseChange ℚ C2, z = 0 from ⟨fun x y => by rw [h x, h y]⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul q a =>
    rw [show q = (2 : ℤ) • (q / 2) by rw [zsmul_eq_mul]; push_cast; ring,
      TensorProduct.smul_tmul, two_zsmul_abelianization_c2, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Agreement: `H₁(ℤ; ℚ) = ℚ ⊗ ℤ ≅ ℚ`, in particular nonzero. -/
theorem baseChange_rat_int_nontrivial :
    Nontrivial (Abelianization.BaseChange ℚ (Multiplicative ℤ)) := by
  let e₁ : Additive (Abelianization (Multiplicative ℤ)) ≃+ ℤ :=
    (MulEquiv.toAdditive (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm).trans
      (AddEquiv.additiveMultiplicative ℤ)
  let e : Abelianization.BaseChange ℚ (Multiplicative ℤ) ≃ₗ[ℤ] ℚ :=
    (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) e₁.toIntLinearEquiv).trans (TensorProduct.rid ℤ ℚ)
  exact e.toEquiv.nontrivial

/-- A nontrivial abelian group has nilpotency class `1`. -/
theorem nilpotencyClass_of_comm (G : Type*) [CommGroup G] [Nontrivial G] :
    Group.nilpotencyClass G = 1 :=
  le_antisymm CommGroup.nilpotencyClass_le_one (Nat.one_le_iff_ne_zero.2 fun h =>
    not_subsingleton G (Group.nilpotencyClass_zero_iff_subsingleton.1 h))

/-- Degenerate: the trivial group has nilpotency class `0` (the convention of the notes). -/
theorem nilpotencyClass_unit : Group.nilpotencyClass Unit = 0 :=
  Group.nilpotencyClass_zero_iff_subsingleton.2 inferInstance

open scoped commutatorElement in
private theorem q8_commutator_mem_center (g h : QuaternionGroup 2) :
    ⁅g, h⁆ ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  revert g h
  decide

private theorem q8_lowerCentralSeries_two :
    (⊤ : Subgroup (QuaternionGroup 2)).lowerCentralSeries 2 = ⊥ :=
  Subgroup.lowerCentralSeries_succ_eq_bot _ <| by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le.2 fun g _ h _ => q8_commutator_mem_center g h

open scoped commutatorElement in
/-- Agreement (class `2`): the quaternion group `Q₈` has nilpotency class `2`, i.e.
`γ₂(Q₈) ≠ 1 = γ₃(Q₈)`; the upper central series definition and the source's definition of the
nilpotency class agree above class `1`. -/
theorem nilpotencyClass_quaternionGroup_two : Group.nilpotencyClass (QuaternionGroup 2) = 2 := by
  have : Group.IsNilpotent (QuaternionGroup 2) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨2, q8_lowerCentralSeries_two⟩
  refine le_antisymm
    (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 q8_lowerCentralSeries_two) ?_
  by_contra h
  have h1 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2
    (Nat.lt_succ_iff.1 (not_le.1 h))
  rw [Subgroup.top_lowerCentralSeries_one] at h1
  have hm : ⁅QuaternionGroup.a 1, QuaternionGroup.xa 0⁆ ∈ commutator (QuaternionGroup 2) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [h1, Subgroup.mem_bot] at hm
  exact absurd hm (by decide)

/-- Characterisation: every nilpotent group is residually nilpotent. -/
theorem isResiduallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    Group.IsResiduallyNilpotent G := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries (G := G) |>.1 inferInstance
  exact eq_bot_iff.2 (iInf_le_of_le n hn.le)

/-- The alternating group `A₅`. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

/-- The `3`-cycle `(0 1)(1 2)` of `A₅`. -/
def a5x : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
  by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩

/-- The `3`-cycle `(1 2)(2 3)` of `A₅`. -/
def a5y : A5 := ⟨Equiv.swap 1 2 * Equiv.swap 2 3,
  by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap']⟩

private theorem a5_noncomm : a5x * a5y ≠ a5y * a5x := fun h =>
  absurd (congrArg (fun σ : A5 => (σ : Equiv.Perm (Fin 5)) 0) h) (by decide)

private theorem a5_commutator_eq_top : commutator A5 = ⊤ := by
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left fun h => ?_
  have hc := Subgroup.commutator_mem_commutator (Subgroup.mem_top a5x) (Subgroup.mem_top a5y)
  rw [show ⁅(⊤ : Subgroup A5), ⊤⁆ = ⊥ from h, Subgroup.mem_bot,
    commutatorElement_eq_one_iff_mul_comm] at hc
  exact a5_noncomm hc

/-- Non-instance: `A₅` is not residually nilpotent (it is perfect, so `γₙ(A₅) = A₅`). -/
theorem a5_not_isResiduallyNilpotent : ¬ Group.IsResiduallyNilpotent A5 := by
  have hγ : ∀ n, (⊤ : Subgroup A5).lowerCentralSeries n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Subgroup.lowerCentralSeries_succ, ih]; exact a5_commutator_eq_top
  intro h
  unfold Group.IsResiduallyNilpotent at h
  simp only [hγ, iInf_const] at h
  have hx : a5x = 1 := Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top a5x)
  exact a5_noncomm (by rw [hx, one_mul, mul_one])

/-- A direct product (trivial action) is almost direct. -/
theorem isAlmostDirect_one (N G : Type*) [Group N] [Group G] :
    SemidirectProduct.IsAlmostDirect (1 : G →* MulAut N) := by
  intro g n; simp

/-- Characterisation: the conjugation action of a group on itself is almost direct (though it is
not trivial on a nonabelian group). -/
theorem isAlmostDirect_conj (N : Type*) [Group N] :
    SemidirectProduct.IsAlmostDirect (MulAut.conj : N →* MulAut N) := by
  intro g n
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- Inversion on `ℤ/3`. -/
def invAut : MulAut C3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

/-- Non-instance: `ℤ/3 ⋊ Aut(ℤ/3)` (the tautological action, i.e. `S₃`) is not almost direct. -/
theorem not_isAlmostDirect_aut_c3 :
    ¬ SemidirectProduct.IsAlmostDirect (MonoidHom.id (MulAut C3)) := by
  intro h
  have h' := h invAut (Multiplicative.ofAdd 1)
  rw [← Abelianization.equivOfComm_apply, ← Abelianization.equivOfComm_apply] at h'
  have h2 : ((Multiplicative.ofAdd (1 : ZMod 3))⁻¹ : C3) ≠ Multiplicative.ofAdd 1 := by decide
  exact h2 (Abelianization.equivOfComm.injective h')

/-- Forgetting the last coordinate of `Hⁿ⁺¹`. -/
def restrictHom (H : Type*) [Group H] (n : ℕ) : (Fin (n + 1) → H) →* (Fin n → H) where
  toFun := Fin.init
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Extending by `1` in the last coordinate. -/
def extendHom (H : Type*) [Group H] (n : ℕ) : (Fin n → H) →* (Fin (n + 1) → H) where
  toFun x := Fin.snoc (α := fun _ => H) x 1
  map_one' := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_mul' x y := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]

/-- The tower `⋯ → H² → H¹ → H⁰` of forgetting the last coordinate is combed. -/
theorem combing_restrict (H : Type*) [Group H] :
    Nonempty (Combing (M := fun n => Fin n → H) (restrictHom H)) :=
  ⟨⟨extendHom H, fun n => MonoidHom.ext fun x => funext fun i => by
    show Fin.snoc (α := fun _ => H) x 1 (Fin.castSucc i) = x i
    simp⟩⟩

/-- Reduction `ℤ/2ⁿ⁺² → ℤ/2ⁿ⁺¹`. -/
def reduceHom (n : ℕ) :
    Multiplicative (ZMod (2 ^ (n + 1 + 1))) →* Multiplicative (ZMod (2 ^ (n + 1))) :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ _)) (ZMod (2 ^ (n + 1)))).toAddMonoidHom

/-- Non-instance: the reduction tower `⋯ → ℤ/8 → ℤ/4 → ℤ/2` cannot be combed (`ℤ/4 → ℤ/2` does
not split). -/
theorem reduce_not_combing :
    IsEmpty (Combing (M := fun n => Multiplicative (ZMod (2 ^ (n + 1)))) reduceHom) := by
  refine ⟨fun c => ?_⟩
  have h1 := DFunLike.congr_fun (c.erase_comp_sect 0) (Multiplicative.ofAdd 1)
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1
  have h2 : c.sect 0 (Multiplicative.ofAdd 1) * c.sect 0 (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :
      Multiplicative (ZMod (2 ^ (0 + 1)))) = 1 from rfl, map_one]
  have key : ∀ a : ZMod 4, (ZMod.cast a : ZMod 2) = 1 → a + a = 0 → False := by decide
  exact key (Multiplicative.toAdd (c.sect 0 (Multiplicative.ofAdd 1))) h1 h2

/-- Characterisation: a combing of a group tower splits off the kernel: `x · s(e(x))⁻¹` lies in
the kernel of the erasing map. -/
theorem combing_erase_mul_inv_sect {M : ℕ → Type*} [∀ n, Group (M n)]
    {erase : ∀ n, M (n + 1) →* M n} (c : Combing erase) (n : ℕ) (x : M (n + 1)) :
    erase n (x * (c.sect n (erase n x))⁻¹) = 1 := by
  have h := DFunLike.congr_fun (c.erase_comp_sect n) (erase n x)
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- Degenerate: a nontrivial group has no combing by zero free factors. -/
theorem freeCombing_zero_isEmpty (Φ : Type*) [Group Φ] [Nontrivial Φ] :
    IsEmpty (FreeCombing Φ 0) := by
  refine ⟨fun c => ?_⟩
  have h := c.iSup_eq_top
  rw [iSup_of_empty] at h
  obtain ⟨x, hx⟩ := exists_ne (1 : Φ)
  exact hx (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top x))

/-- A free group is combed by the single factor `⊤`. -/
theorem freeCombing_freeGroup (α : Type*) : Nonempty (FreeCombing (FreeGroup α) 1) :=
  ⟨{ factor := fun _ => ⊤
     isFreeGroup := fun _ => IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm
     iSup_eq_top := iSup_const
     conj_mem := fun i j h => absurd h (by simp [Subsingleton.elim i j])
     inf_iSup_eq_bot := fun i => by
       rw [top_inf_eq]
       exact iSup₂_eq_bot.2 fun j h => absurd h (by simp [Subsingleton.elim i j])
     almostDirect := fun i j h => absurd h (by simp [Subsingleton.elim i j]) }⟩

/-- Non-instance: `ℤ = F(1)` is not combed by two copies of itself (the factors must meet
trivially). -/
theorem freeCombing_factor_ne_top (c : FreeCombing (FreeGroup Unit) 2) :
    c.factor ≠ fun _ => ⊤ := by
  intro h
  have hb := c.inf_iSup_eq_bot 0
  rw [h] at hb
  have hm : FreeGroup.of () ∈ (⊥ : Subgroup (FreeGroup Unit)) := by
    rw [← hb]
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_top _, Subgroup.mem_iSup_of_mem 1
      (Subgroup.mem_iSup_of_mem (by decide) (Subgroup.mem_top _))⟩
  exact FreeGroup.of_ne_one () (Subgroup.mem_bot.1 hm)

/-- `G₀ = G₁ = G`, `Gₖ = 1` for `k ≥ 2`, an N-series of an abelian group. -/
def abelianNSeries (G : Type*) [CommGroup G] : NSeries G where
  series k := if k ≤ 1 then ⊤ else ⊥
  one_eq_top := if_pos le_rfl
  antitone a b hab := by
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | (exfalso; omega)
  commutator_le p q := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_eq_one_iff_mul_comm.2 (mul_comm a b)]
    exact one_mem _

/-- Agreement: an abelian group has an N-series with `G₂ = 1`. -/
theorem exists_nSeries_two_eq_bot_of_comm (G : Type*) [CommGroup G] :
    ∃ N : NSeries G, N.series 2 = ⊥ :=
  ⟨abelianNSeries G, show (if 2 ≤ 1 then (⊤ : Subgroup G) else ⊥) = ⊥ from if_neg (by omega)⟩

/-- Non-instance: `S₃` has no N-series with `G₂ = 1`, since `[G₁, G₁] = [S₃, S₃] ≠ 1`. -/
theorem not_exists_nSeries_two_eq_bot_perm3 :
    ¬ ∃ N : NSeries (Equiv.Perm (Fin 3)), N.series 2 = ⊥ := by
  rintro ⟨N, hN⟩
  have h : ⁅N.series 1, N.series 1⁆ ≤ N.series 2 := N.commutator_le 1 1
  rw [N.one_eq_top, hN] at h
  have hc := h (Subgroup.commutator_mem_commutator (Subgroup.mem_top (Equiv.swap (0 : Fin 3) 1))
    (Subgroup.mem_top (Equiv.swap (1 : Fin 3) 2)))
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hc) (by decide)

/-- Characterisation: if `x ∈ G_k` then `x - 1 ∈ E_k(G)` (weights, not the number of factors). -/
theorem sub_one_mem_filtration {G : Type*} [Group G] (R : Type*) [CommRing R] (N : NSeries G)
    {k : ℕ} {x : G} (hx : x ∈ N.series k) : MonoidAlgebra.of R G x - 1 ∈ N.filtration R k :=
  Ideal.subset_span ⟨1, fun _ => x, by
    rw [Fin.sum_univ_one]
    exact le_iSup₂_of_le (f := fun k (_ : x ∈ N.series k) => (k : ℕ∞)) k hx le_rfl,
    by simp [List.ofFn_succ]⟩

/-- Degenerate: `E₀(G) = R[G]` (the empty product `1` has weight `0`). -/
theorem filtration_zero {G : Type*} [Group G] (R : Type*) [CommRing R] (N : NSeries G) :
    N.filtration R 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, Fin.elim0, by simp, by simp⟩)

/-- Characterisation: `E_n(G) ⊆ J(G)` for `n ≥ 1`. -/
theorem filtration_le_augmentationIdeal {G : Type*} [Group G] (R : Type*) [CommRing R]
    (N : NSeries G) {n : ℕ} (hn : 1 ≤ n) :
    N.filtration R n ≤ MonoidAlgebra.augmentationIdeal R G := by
  refine Ideal.span_le.2 ?_
  rintro a ⟨s, x, hs, rfl⟩
  cases s with
  | zero => simp at hs; omega
  | succ s =>
    rw [List.ofFn_succ, List.prod_cons]
    exact Ideal.mul_mem_right _ _ (by rw [RingHom.mem_ker]; simp)

/-- Characterisation: `x ∈ G_k ↔ k ≤ μ(x)`, so `μ(x)` is exactly the largest `k` with
`x ∈ G_k` (bounds the weight from above as well as below). -/
theorem mem_series_iff_le_weight {G : Type*} [Group G] (N : NSeries G) (k : ℕ) (x : G) :
    x ∈ N.series k ↔ (k : ℕ∞) ≤ N.weight x := by
  constructor
  · intro hx
    unfold NSeries.weight
    exact le_iSup₂_of_le (f := fun k (_ : x ∈ N.series k) => (k : ℕ∞)) k hx le_rfl
  · intro hk
    by_contra hx
    have h0 : k ≠ 0 := by
      rintro rfl
      refine hx (N.antitone (Nat.zero_le 1) ?_)
      rw [N.one_eq_top]
      exact Subgroup.mem_top x
    have hle : N.weight x ≤ ((k - 1 : ℕ) : ℕ∞) := by
      unfold NSeries.weight
      refine iSup₂_le fun j hj => ?_
      have : j < k := by
        by_contra hjk
        exact hx (N.antitone (not_lt.1 hjk) hj)
      exact_mod_cast (by omega : j ≤ k - 1)
    have := hk.trans hle
    norm_cast at this
    omega

/-- For the N-series `G, G, 1, 1, …` of `ℤ/2`, the generator has weight exactly `1`. -/
theorem weight_abelianNSeries_c2_generator :
    (abelianNSeries C2).weight (Multiplicative.ofAdd 1) = 1 := by
  have hs : ∀ k, (abelianNSeries C2).series k = if k ≤ 1 then ⊤ else ⊥ := fun _ => rfl
  apply le_antisymm
  · unfold NSeries.weight
    refine iSup₂_le fun j hj => ?_
    by_cases h : j ≤ 1
    · exact_mod_cast h
    · simp [hs, h] at hj
  · exact (mem_series_iff_le_weight _ 1 _).1 (by simp [hs])

/-- The character `t ↦ 1 + ε` of `ℤ/2` into `𝔽₂[ε]`. -/
private def dualChar2 : C2 →* DualNumber (ZMod 2) where
  toFun n := 1 + (Multiplicative.toAdd n) • ε
  map_one' := by simp
  map_mul' a b := by ext <;> simp [add_comm]

/-- Its linear extension to `ℤ[ℤ/2]`. -/
private def dualHom2 : MonoidAlgebra ℤ C2 →ₐ[ℤ] DualNumber (ZMod 2) :=
  MonoidAlgebra.lift ℤ _ _ dualChar2

private theorem fst_dualHom2 (p : MonoidAlgebra ℤ C2) :
    (dualHom2 p).fst = ((MonoidAlgebra.lift ℤ ℤ C2 1 p : ℤ) : ZMod 2) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r => simp [dualHom2, dualChar2]

private theorem dualHom2_sq {p : MonoidAlgebra ℤ C2}
    (hp : p ∈ MonoidAlgebra.augmentationIdeal ℤ C2 ^ 2) : dualHom2 p = 0 := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one] at hp
  refine RingHom.mem_ker.1 (Ideal.mul_le.2 (fun a ha b hb => ?_) hp)
  have ha' : (dualHom2 a).fst = 0 := by rw [fst_dualHom2, RingHom.mem_ker.1 ha, Int.cast_zero]
  have hb' : (dualHom2 b).fst = 0 := by rw [fst_dualHom2, RingHom.mem_ker.1 hb, Int.cast_zero]
  rw [RingHom.mem_ker, map_mul]
  ext <;> simp [ha', hb']

private theorem dualHom2_of_sub_one (x : C2) :
    dualHom2 (MonoidAlgebra.of ℤ C2 x - 1) = (Multiplicative.toAdd x) • ε := by
  simp [dualHom2, dualChar2]

/-- Non-instance (index test): for the N-series `G, G, 1, …` of `ℤ/2` over `ℤ`, `E₂ ≠ E₁`,
since `t - 1 ∈ E₁` but the character `t ↦ 1 + ε` into `𝔽₂[ε]` kills `E₂` and not `t - 1`
(so `E_n` depends on `n` above `n = 1`, through `Σ μ(xᵢ) ≥ n`). -/
theorem filtration_two_ne_one_abelianNSeries_c2 :
    (abelianNSeries C2).filtration ℤ 2 ≠ (abelianNSeries C2).filtration ℤ 1 := by
  intro h
  have hm := sub_one_mem_filtration ℤ (abelianNSeries C2) (k := 1)
    (x := Multiplicative.ofAdd 1) (by simp [abelianNSeries])
  rw [← h] at hm
  have hker : (abelianNSeries C2).filtration ℤ 2 ≤ RingHom.ker dualHom2 := by
    refine Ideal.span_le.2 ?_
    rintro a ⟨s, x, hs, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    match s, x, hs with
    | 0, x, hs => simp at hs
    | 1, x, hs =>
      have hx : x 0 ∈ (abelianNSeries C2).series 2 := by
        rw [mem_series_iff_le_weight]; simpa using hs
      have h1 : x 0 = 1 := by
        simpa [abelianNSeries] using hx
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, h1, map_one,
        sub_self, map_zero]
    | s + 2, x, _ =>
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      simp only [map_mul, dualHom2_of_sub_one]
      rw [← mul_assoc, smul_mul_smul_comm, eps_mul_eps, smul_zero, zero_mul]
  have h0 : dualHom2 (MonoidAlgebra.of ℤ C2 (Multiplicative.ofAdd 1) - 1) = 0 :=
    RingHom.mem_ker.1 (hker hm)
  rw [dualHom2_of_sub_one] at h0
  have := congrArg TrivSqZeroExt.snd h0
  simp at this

/-- Test (abelian case): `ℤ/2` has the dimension subgroup property: `γ₁ = D₁ = ℤ/2` and
`γ_k = D_k = 1` for `k ≥ 2` (`t - 1 ∉ J²`, though `(t - 1)² = -2 (t - 1)`). -/
theorem hasDimensionSubgroupProperty_c2 : Group.HasDimensionSubgroupProperty C2 := by
  have hD1 : dimensionSeries C2 1 = ⊤ := eq_top_iff.2 fun g _ => by
    rw [dimensionSeries, mem_dimensionSubgroup, Submodule.pow_one, RingHom.mem_ker]; simp
  have ht : (Multiplicative.ofAdd 1 : C2) ∉ dimensionSeries C2 2 := fun h => by
    rw [dimensionSeries, mem_dimensionSubgroup] at h
    have := congrArg TrivSqZeroExt.snd (dualHom2_sq h)
    simp [dualHom2, dualChar2] at this
  intro k
  cases k with
  | zero => exact hD1.symm
  | succ k =>
    have hγ : (⊤ : Subgroup C2).lowerCentralSeries (k + 1) = ⊥ := by
      rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm a b
    rw [hγ, eq_comm, eq_bot_iff]
    intro g hg
    have hg2 : g ∈ dimensionSeries C2 2 := by
      rw [dimensionSeries, mem_dimensionSubgroup] at hg ⊢
      exact Ideal.pow_le_pow_right (by omega) hg
    have key : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rw [Subgroup.mem_bot, ← ofAdd_toAdd g]
    rcases key (Multiplicative.toAdd g) with h | h
    · rw [h, ofAdd_zero]
    · rw [← ofAdd_toAdd g, h] at hg2
      exact absurd hg2 ht

/-- Degenerate: the trivial group has the dimension subgroup property. -/
theorem hasDimensionSubgroupProperty_unit : Group.HasDimensionSubgroupProperty Unit :=
  fun _ => Subgroup.ext fun x => by
    rw [Subsingleton.elim x 1]; exact iff_of_true (one_mem _) (one_mem _)

/-- The factor `F(α) × 1` is free. -/
def prepProdTopBotEquiv (α β : Type*) :
    FreeGroup α ≃* ((⊤ : Subgroup (FreeGroup α)).prod (⊥ : Subgroup (FreeGroup β))) where
  toFun x := ⟨(x, 1), Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, one_mem _⟩⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl
    (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 p.2).2).symm
  map_mul' _ _ := Subtype.ext <| Prod.ext rfl (mul_one 1).symm

/-- The factor `1 × F(β)` is free. -/
def prepProdBotTopEquiv (α β : Type*) :
    FreeGroup β ≃* ((⊥ : Subgroup (FreeGroup α)).prod (⊤ : Subgroup (FreeGroup β))) where
  toFun x := ⟨(1, x), Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 p.2).1).symm rfl
  map_mul' _ _ := Subtype.ext <| Prod.ext (mul_one 1).symm rfl

/-- The two factors `F(α) × 1` (normal) and `1 × F(β)`. -/
def prepProdFactor (α β : Type*) : Fin 2 → Subgroup (FreeGroup α × FreeGroup β) :=
  ![(⊤ : Subgroup (FreeGroup α)).prod ⊥, (⊥ : Subgroup (FreeGroup α)).prod ⊤]

/-- An element of `Fin 2` is `0` or `1`. -/
theorem prep_fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Membership in the first factor. -/
theorem mem_prepProdFactor_zero {α β : Type*} {x : FreeGroup α × FreeGroup β} :
    x ∈ prepProdFactor α β 0 ↔ x.2 = 1 := by
  simp [prepProdFactor, Subgroup.mem_prod]

/-- Membership in the second factor. -/
theorem mem_prepProdFactor_one {α β : Type*} {x : FreeGroup α × FreeGroup β} :
    x ∈ prepProdFactor α β 1 ↔ x.1 = 1 := by
  simp [prepProdFactor, Subgroup.mem_prod]

/-- `F(α) × F(β)` as the almost-direct product of its free factors `F(α) × 1` and `1 × F(β)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.7.2, p. 380. -/
def prodFreeCombing_prep (α β : Type*) : FreeCombing (FreeGroup α × FreeGroup β) 2 where
  factor := prepProdFactor α β
  isFreeGroup i := by
    fin_cases i
    · exact IsFreeGroup.ofMulEquiv (prepProdTopBotEquiv α β)
    · exact IsFreeGroup.ofMulEquiv (prepProdBotTopEquiv α β)
  iSup_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = (x.1, 1) * (1, x.2) := by simp
    rw [hx]
    exact mul_mem (Subgroup.mem_iSup_of_mem 0 (mem_prepProdFactor_zero.2 rfl))
      (Subgroup.mem_iSup_of_mem 1 (mem_prepProdFactor_one.2 rfl))
  conj_mem i j h g hg x hx := by
    rcases prep_fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases prep_fin_two_eq_zero_or_one j with rfl | rfl <;> simp at h
    rw [mem_prepProdFactor_zero] at hx ⊢
    simp [hx]
  inf_iSup_eq_bot i := by
    rcases prep_fin_two_eq_zero_or_one i with rfl | rfl
    · refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨h0, h1⟩ := Subgroup.mem_inf.1 hx
      have hle : ⨆ (j : Fin 2) (_ : (0 : Fin 2) < j), prepProdFactor α β j ≤
          prepProdFactor α β 1 :=
        iSup₂_le fun j hj => by
          rcases prep_fin_two_eq_zero_or_one j with rfl | rfl <;> simp at hj ⊢
      have h1' := mem_prepProdFactor_one.1 (hle h1)
      rw [mem_prepProdFactor_zero] at h0
      exact Subgroup.mem_bot.2 (Prod.ext h1' h0)
    · refine eq_bot_iff.2 (inf_le_right.trans (iSup₂_le fun j hj => ?_))
      rcases prep_fin_two_eq_zero_or_one j with rfl | rfl <;> simp at hj
  almostDirect i j h g hg x hx := by
    rcases prep_fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases prep_fin_two_eq_zero_or_one j with rfl | rfl <;> simp at h
    rw [mem_prepProdFactor_one] at hg
    rw [mem_prepProdFactor_zero] at hx
    have : g * x * g⁻¹ * x⁻¹ = 1 := Prod.ext (by simp [hg]) (by simp [hx])
    rw [this]
    exact one_mem _

/-- Witness: `F₂ × ℤ = F(Fin 2) × F(Unit)` combed by its two free factors `F₂ × 1` and `1 × ℤ`
(two nontrivial factors, the first nonabelian).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.7.2, p. 380.
Catalogue: infrastructure (auxiliary structure for qt-def-the-free-groups-g-i-combing). -/
def combF2xZ_prepWitness : FreeCombing (FreeGroup (Fin 2) × FreeGroup Unit) 2 :=
  prodFreeCombing_prep (Fin 2) Unit

/-- Agreement: for a nontrivial nilpotent group `G`, Mathlib's `Group.nilpotencyClass G` is the
source's nilpotency class, the largest `n ≥ 1` with `γₙ(G) ≠ 1`, where the source's
`γₙ(G)` is `lowerCentralSeries ⊤ (n - 1)` (`γ₁ = G`).
Catalogue: qt-def-nilpotency-class. -/
theorem nilpotencyClass_isGreatest_agreement (G : Type*) [Group G] [Group.IsNilpotent G]
    [Nontrivial G] :
    IsGreatest {n : ℕ | 1 ≤ n ∧ (⊤ : Subgroup G).lowerCentralSeries (n - 1) ≠ ⊥}
      (Group.nilpotencyClass G) := by
  have hc : 1 ≤ Group.nilpotencyClass G := Nat.one_le_iff_ne_zero.2 fun h =>
    not_subsingleton G (Group.nilpotencyClass_zero_iff_subsingleton.1 h)
  refine ⟨⟨hc, fun h => ?_⟩, fun n ⟨hn, hne⟩ => ?_⟩
  · have := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h
    omega
  · by_contra hlt
    exact hne (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega))

end NilpotentFiltrationSanity

namespace NilpotentFiltrationSanity

/-- Moving a group element across a product of `x - 1` factors conjugates each factor:
`(∏ (xᵢ - 1)) · g = g · ∏ (g⁻¹ xᵢ g - 1)` in `R[G]`. -/
theorem prod_map_sub_one_mul_of {G : Type*} [Group G] (R : Type*) [CommRing R] (l : List G)
    (g : G) :
    (l.map fun x => MonoidAlgebra.of R G x - 1).prod * MonoidAlgebra.of R G g =
      MonoidAlgebra.of R G g *
        (l.map fun x => MonoidAlgebra.of R G (g⁻¹ * x * g⁻¹⁻¹) - 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have key : (MonoidAlgebra.of R G x - 1) * MonoidAlgebra.of R G g =
        MonoidAlgebra.of R G g * (MonoidAlgebra.of R G (g⁻¹ * x * g⁻¹⁻¹) - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, ← map_mul, ← map_mul,
        show g * (g⁻¹ * x * g⁻¹⁻¹) = x * g by group]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, ← mul_assoc, key]

/-- Every term of an N-series is normal (`[G₁, G_k] ⊆ G_{k+1} ⊆ G_k` with `G₁ = G`). -/
theorem conj_mem_series {G : Type*} [Group G] (N : NSeries G) {k : ℕ} {x : G}
    (hx : x ∈ N.series k) (g : G) : g * x * g⁻¹ ∈ N.series k := by
  have h1 : ⁅N.series 1, N.series k⁆ ≤ N.series (1 + k) := N.commutator_le 1 k
  rw [N.one_eq_top] at h1
  have hc := h1 (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx)
  rw [commutatorElement_def] at hc
  have hc' : g * x * g⁻¹ * x⁻¹ ∈ N.series k := N.antitone (by omega) hc
  have := mul_mem hc' hx
  rwa [inv_mul_cancel_right] at this

/-- Conjugation does not lower the weight `μ`. -/
theorem weight_le_weight_conj {G : Type*} [Group G] (N : NSeries G) (x g : G) :
    N.weight x ≤ N.weight (g * x * g⁻¹) := by
  unfold NSeries.weight
  exact iSup₂_le fun k hk =>
    le_iSup₂_of_le (f := fun k (_ : g * x * g⁻¹ ∈ N.series k) => (k : ℕ∞)) k
      (conj_mem_series N hk g) le_rfl

/-- Agreement: `E_n(G)` is Mathlib's `Ideal.span` of the source's generators, the products
`(x₁ - 1) ⋯ (x_s - 1)` over finite lists of elements with `μ(x₁) + ⋯ + μ(x_s) ≥ n`; and this
(left) span is already closed under right multiplication, so Mathlib's left-ideal `Ideal.span`
is the source's two-sided ⸢ideal spanned by⸣ (uses `G₁ = G`).
Catalogue: qt-con-canonical-filtration-induced-by-a-subgroup-series. -/
theorem filtration_eq_span_agreement {G : Type*} [Group G] (R : Type*) [CommRing R]
    (N : NSeries G) (n : ℕ) :
    N.filtration R n = Ideal.span {a | ∃ l : List G, (n : ℕ∞) ≤ (l.map N.weight).sum ∧
        a = (l.map fun x => MonoidAlgebra.of R G x - 1).prod} ∧
      ∀ a ∈ N.filtration R n, ∀ b : MonoidAlgebra R G, a * b ∈ N.filtration R n := by
  have h1 : N.filtration R n = Ideal.span {a | ∃ l : List G, (n : ℕ∞) ≤ (l.map N.weight).sum ∧
      a = (l.map fun x => MonoidAlgebra.of R G x - 1).prod} := by
    unfold NSeries.filtration
    congr 1
    ext a
    constructor
    · rintro ⟨s, x, hs, rfl⟩
      refine ⟨List.ofFn x, ?_, ?_⟩
      · rw [List.map_ofFn, List.sum_ofFn]
        exact hs
      · rw [List.map_ofFn]
        rfl
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l.length, l.get, ?_, ?_⟩
      · rw [show (∑ i, N.weight (l.get i)) = ((List.ofFn l.get).map N.weight).sum by
          rw [List.map_ofFn, List.sum_ofFn]; rfl, List.ofFn_get]
        exact hl
      · rw [show (List.ofFn fun i => MonoidAlgebra.of R G (l.get i) - 1) =
          (List.ofFn l.get).map (fun x => MonoidAlgebra.of R G x - 1) by
          rw [List.map_ofFn]; rfl, List.ofFn_get]
  refine ⟨h1, fun a ha b => ?_⟩
  rw [h1] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero]; exact zero_mem _
    | add b₁ b₂ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | single g r =>
      have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.of R G g := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
      rw [hs, mul_smul_comm, prod_map_sub_one_mul_of]
      refine Submodule.smul_of_tower_mem _ r (Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨l.map fun x => g⁻¹ * x * g⁻¹⁻¹, ?_, by rw [List.map_map]; rfl⟩))
      rw [List.map_map]
      exact hl.trans (List.sum_le_sum fun x _ => weight_le_weight_conj N x g⁻¹)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx

end NilpotentFiltrationSanity
