import Mathlib.GroupTheory.DoubleCoset
import Mathlib.RepresentationTheory.Invariants

/-!
# Double coset operators on the invariants of a representation

For a subgroup `K` of a group `G` whose double cosets `KgK` are finite unions of left cosets `uK`,
and a representation `ρ` of `G`, the operators `m ↦ ∑ ρ(u) m` (the sum over the left cosets
`uK ⊆ KgK`) act on the `K`-invariants. They multiply as double cosets do:
`T_g ∘ T_h = ∑_x c(g, h; x) T_x`, where `c(g, h; x)` is the number of left cosets `uK ⊆ KgK` with
`u⁻¹x ∈ KhK`.
-/

noncomputable section

namespace ComplementaryLemmas.Hecke

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The left cosets `uK` contained in the double coset `KgK`. -/
def leftCosets (g : G) : Set (G ⧸ K) :=
  MulAction.orbit K (g : G ⧸ K)

/-- The structure constant `c(g, h; x)` of double cosets: the number of left cosets `uK ⊆ KgK`
with `u⁻¹x ∈ KhK` (`0` if there are infinitely many). -/
def mulConst (g h x : G) : ℕ :=
  Nat.card {c : G ⧸ K // c ∈ leftCosets K g ∧ c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h}

variable {K}

/-- `uK ⊆ KgK` if and only if `u = k g k'` with `k, k' ∈ K`. -/
theorem mk_mem_leftCosets_iff {g u : G} :
    (u : G ⧸ K) ∈ leftCosets K g ↔ ∃ k ∈ K, ∃ k' ∈ K, u = k * g * k' := by
  constructor
  · rintro ⟨k, hk⟩
    have h : ((k * g : G) : G ⧸ K) = u := hk
    exact ⟨k, k.2, (k * g : G)⁻¹ * u, QuotientGroup.eq.1 h, by group⟩
  · rintro ⟨k, hk, k', hk', rfl⟩
    exact ⟨⟨k, hk⟩, (QuotientGroup.eq.2 (by simpa [mul_assoc] using hk') :
      ((k * g : G) : G ⧸ K) = (k * g * k' : G))⟩

/-- The set of left cosets in `KgK` depends only on the double coset. -/
theorem leftCosets_congr {g : G} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) :
    leftCosets K (k * g * k') = leftCosets K g :=
  MulAction.orbit_eq_iff.2 (mk_mem_leftCosets_iff.2 ⟨k, hk, k', hk', rfl⟩)

/-- `K` permutes the left cosets in `KgK`. -/
theorem smul_mem_leftCosets_iff {g k : G} (hk : k ∈ K) {c : G ⧸ K} :
    k • c ∈ leftCosets K g ↔ c ∈ leftCosets K g := by
  have h : (⟨k, hk⟩ : K) • c ∈ MulAction.orbit K (g : G ⧸ K) ↔
      c ∈ MulAction.orbit K (g : G ⧸ K) := by
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  exact h

/-- The chosen representative of `k • c` is `k * c.out * k'` with `k' ∈ K`. -/
theorem out_smul (k : G) (c : G ⧸ K) : ∃ k' ∈ K, (k • c).out = k * c.out * k' := by
  have h : k • c = ((k * c.out : G) : G ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul K (k * c.out)
  exact ⟨k', k'.2, h ▸ hk'⟩

/-- `c(g, h; x)` depends only on the double coset `KxK`. -/
theorem mulConst_congr (g h x : G) {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) :
    mulConst K g h (k * x * k') = mulConst K g h x := by
  have hx : ((k * x * k' : G) : G ⧸ K) = k • (x : G ⧸ K) :=
    (QuotientGroup.eq.2 (by simpa [mul_assoc] using hk') :
      ((k * x : G) : G ⧸ K) = (k * x * k' : G)).symm
  refine Nat.card_congr ((MulAction.toPerm (k⁻¹ : G)).subtypeEquiv fun c => ?_)
  rw [MulAction.toPerm_apply, smul_mem_leftCosets_iff (K.inv_mem hk), hx]
  refine and_congr_right fun _ => ?_
  obtain ⟨l, hl, e⟩ := out_smul k⁻¹ c
  rw [e, show (k⁻¹ * c.out * l)⁻¹ • (x : G ⧸ K) = l⁻¹ • c.out⁻¹ • k • (x : G ⧸ K) by
    simp only [← mul_smul]; congr 1; group, smul_mem_leftCosets_iff (K.inv_mem hl)]

/-- The double coset of a left coset. -/
def toDoubleCoset (c : G ⧸ K) : DoubleCoset.Quotient (K : Set G) K :=
  DoubleCoset.mk K K c.out

/-- The left cosets in the double coset `D`. -/
theorem mem_leftCosets_out_iff {D : DoubleCoset.Quotient (K : Set G) K} {c : G ⧸ K} :
    c ∈ leftCosets K D.out ↔ toDoubleCoset c = D := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rw [mk_mem_leftCosets_iff, toDoubleCoset]
  conv_rhs => rw [← DoubleCoset.out_eq' K K D, eq_comm, DoubleCoset.eq]

/-- `c(g, h; x)` for the chosen representative of the double coset of a left coset. -/
theorem mulConst_toDoubleCoset (g h : G) (w : G ⧸ K) :
    mulConst K g h (toDoubleCoset w).out = mulConst K g h w.out := by
  obtain ⟨k, k', hk, hk', e⟩ := DoubleCoset.mk_out_eq_mul K K w.out
  rw [toDoubleCoset, e, mulConst_congr g h _ hk hk']

section Finite

variable (hK : ∀ g, (leftCosets K g).Finite)

open Classical in
/-- The number of pairs of cosets `uK ⊆ KgK`, `vK ⊆ KhK` with `uvK = w`. -/
theorem card_filter_eq_mulConst (g h : G) (w : G ⧸ K) :
    (((hK g).toFinset ×ˢ (hK h).toFinset).filter fun p => p.1.out • p.2 = w).card =
      mulConst K g h w.out := by
  rw [mulConst, Nat.subtype_card ((hK g).toFinset.filter fun c => c.out⁻¹ • w ∈ leftCosets K h)
    fun c => by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, QuotientGroup.out_eq']]
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq e => ?_) fun c hc => ?_
  · rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hp
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, ← hp.2, inv_smul_smul]
    exact hp.1
  · have hp := (Finset.mem_filter.1 hp).2
    rw [← (Finset.mem_filter.1 hq).2, ← e, smul_left_cancel_iff] at hp
    exact Prod.ext e hp
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    refine ⟨(c, c.out⁻¹ • w), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      smul_inv_smul]
    exact ⟨hc, rfl⟩

include hK in
/-- `c(g, h; w) ≠ 0` exactly when `w = uvK` for left cosets `uK ⊆ KgK` and `vK ⊆ KhK`. -/
theorem mulConst_ne_zero_iff (g h : G) (w : G ⧸ K) :
    mulConst K g h w.out ≠ 0 ↔
      ∃ c ∈ leftCosets K g, ∃ d ∈ leftCosets K h, c.out • d = w := by
  classical
  rw [← card_filter_eq_mulConst hK, Finset.card_ne_zero]
  constructor
  · rintro ⟨p, hp⟩
    rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩
  · rintro ⟨c, hc, d, hd, e⟩
    refine ⟨(c, d), ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact ⟨⟨hc, hd⟩, e⟩

include hK in
/-- Only finitely many double cosets occur in the product of `KgK` and `KhK`. -/
theorem finite_mulConst_ne_zero (g h : G) :
    {D : DoubleCoset.Quotient (K : Set G) K | mulConst K g h D.out ≠ 0}.Finite := by
  classical
  refine (((hK g).toFinset ×ˢ (hK h).toFinset).image
    fun p : (G ⧸ K) × (G ⧸ K) => toDoubleCoset (p.1.out • p.2)).finite_toSet.subset fun D hD => ?_
  have e : toDoubleCoset (D.out : G ⧸ K) = D :=
    mem_leftCosets_out_iff.1 (MulAction.mem_orbit_self _)
  have hc : mulConst K g h (D.out : G ⧸ K).out ≠ 0 := by
    rw [← mulConst_toDoubleCoset, e]
    exact hD
  obtain ⟨c, hc, d, hd, e'⟩ := (mulConst_ne_zero_iff hK g h _).1 hc
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(c, d), ?_, e' ▸ e⟩
  rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact ⟨hc, hd⟩

end Finite

section Representation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R G M)
  (hK : ∀ g, (leftCosets K g).Finite)

/-- A `K`-invariant vector is moved by `u` to a vector that depends only on `uK`. -/
theorem apply_smul_out (m : Representation.invariants (ρ.comp K.subtype)) (u : G) (c : G ⧸ K) :
    ρ (u • c).out m = ρ u (ρ c.out m) := by
  obtain ⟨k, hk, e⟩ := out_smul u c
  rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact congrArg _ (congrArg _ (m.2 ⟨k, hk⟩))

/-- The operator `T_g : m ↦ ∑ ρ(u) m` on the `K`-invariants, the sum over the left cosets
`uK ⊆ KgK`. -/
def doubleCosetOp (g : G) : Module.End R (Representation.invariants (ρ.comp K.subtype)) where
  toFun m := ⟨∑ c ∈ (hK g).toFinset, ρ c.out m, fun k => by
    change ρ k (∑ c ∈ (hK g).toFinset, ρ c.out m) = _
    simp only [map_sum, ← apply_smul_out]
    refine Finset.sum_equiv (MulAction.toPerm (k : G)) (fun c => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply, smul_mem_leftCosets_iff k.2]⟩
  map_add' m m' := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' r m := Subtype.ext (by simp [Finset.smul_sum])

/-- `T_g m = ∑ ρ(u) m` over the left cosets in `KgK`. -/
theorem coe_doubleCosetOp_apply (g : G) (m : Representation.invariants (ρ.comp K.subtype)) :
    (doubleCosetOp ρ hK g m : M) = ∑ c ∈ (hK g).toFinset, ρ c.out m :=
  rfl

/-- `T_g` depends only on the double coset of `g`. -/
theorem doubleCosetOp_congr {g k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) :
    doubleCosetOp ρ hK (k * g * k') = doubleCosetOp ρ hK g := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  rw [coe_doubleCosetOp_apply, coe_doubleCosetOp_apply]
  exact Finset.sum_congr (Set.Finite.toFinset_inj.2 (leftCosets_congr hk hk')) fun _ _ => rfl

/-- `T_1` is the identity. -/
theorem doubleCosetOp_one : doubleCosetOp ρ hK 1 = 1 := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  have h : (hK 1).toFinset = {((1 : G) : G ⧸ K)} := by
    ext c
    induction c using QuotientGroup.induction_on with | H u => ?_
    rw [Set.Finite.mem_toFinset, mk_mem_leftCosets_iff, Finset.mem_singleton, QuotientGroup.eq]
    constructor
    · rintro ⟨k, hk, k', hk', rfl⟩
      simpa using K.inv_mem (K.mul_mem hk hk')
    · intro hu
      exact ⟨u, by simpa using hu, 1, K.one_mem, by group⟩
  rw [coe_doubleCosetOp_apply, h, Finset.sum_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K 1
  rw [hk, one_mul]
  exact m.2 k

/-- The multiplication law `T_g T_h = ∑ c(g, h; x) T_x`, the sum over the double cosets `KxK`. -/
theorem doubleCosetOp_mul (g h : G) :
    doubleCosetOp ρ hK g * doubleCosetOp ρ hK h =
      ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K,
        mulConst K g h D.out • doubleCosetOp ρ hK D.out := by
  classical
  have hfin := finite_mulConst_ne_zero hK g h
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun D hD => by
    rw [Set.Finite.coe_toFinset]
    intro h0
    refine hD ?_
    beta_reduce
    rw [h0, zero_smul]]
  refine LinearMap.ext fun m => Subtype.ext ?_
  have hn : ∀ D ∈ hfin.toFinset, ∑ w ∈ (hK D.out).toFinset, mulConst K g h D.out • ρ w.out m =
      ∑ w ∈ (hK D.out).toFinset, mulConst K g h w.out • ρ w.out (m : M) := fun D _ =>
    Finset.sum_congr rfl fun w hw => by
      rw [Set.Finite.mem_toFinset, mem_leftCosets_out_iff] at hw
      rw [← mulConst_toDoubleCoset, hw]
  rw [Module.End.mul_apply, coe_doubleCosetOp_apply]
  simp only [coe_doubleCosetOp_apply, map_sum, ← apply_smul_out, LinearMap.sum_apply,
    LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  rw [← Finset.sum_product', Finset.sum_comp (fun w : G ⧸ K => ρ w.out (m : M))
    fun p : (G ⧸ K) × (G ⧸ K) => p.1.out • p.2]
  simp only [card_filter_eq_mulConst, Finset.smul_sum]
  rw [Finset.sum_congr rfl hn, ← Finset.sum_biUnion fun D _ D' _ hne => ?_]
  · refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    have h1 := mulConst_ne_zero_iff hK g h w
    rw [← mulConst_toDoubleCoset] at h1
    simp only [Finset.mem_image, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_biUnion,
      mem_leftCosets_out_iff, exists_eq_right', Set.mem_ofPred_eq, h1, Prod.exists]
    exact ⟨fun ⟨c, d, ⟨hc, hd⟩, e⟩ => ⟨c, hc, d, hd, e⟩,
      fun ⟨c, hc, d, hd, e⟩ => ⟨c, d, ⟨hc, hd⟩, e⟩⟩
  · refine Finset.disjoint_left.2 fun w hw hw' => hne ?_
    rw [Set.Finite.mem_toFinset, mem_leftCosets_out_iff] at hw hw'
    rw [← hw, hw']

end Representation

end ComplementaryLemmas.Hecke
