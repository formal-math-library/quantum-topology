import Canon.Lemmas.ComplementaryLemmas.Hecke.Invariants
import Canon.RepresentationTheory.Smooth.SphericalHecke.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Hecke pairs

Mathlib's `IsHeckeTriple ⊤ K K` says that `(K, G)` is a Hecke pair: `K` is commensurable with its
conjugates. Then every double coset `KgK` is a finite union of cosets of `K`, and the structure
constants of the double cosets are the values of the convolution `Subgroup.heckeConv` of their
indicator functions. Normal subgroups and compact open subgroups give Hecke pairs.
-/

open scoped Pointwise

namespace ComplementaryLemmas.Hecke

variable {G : Type*} [Group G] (K : Subgroup G)

/-- For a Hecke pair every double coset `KgK` is a finite union of cosets `uK`. -/
theorem finite_leftCosets [IsHeckeTriple (⊤ : Submonoid G) K K] (g : G) :
    (leftCosets K g).Finite := by
  have hc : (ConjAct.toConjAct g • K).relIndex K ≠ 0 :=
    (IsHeckeTriple.mem_commensurator_right (H₂ := K) K (⟨g, trivial⟩ : (⊤ : Submonoid G))).1
  have hs : MulAction.stabilizer K (g : G ⧸ K) = (ConjAct.toConjAct g • K).subgroupOf K := by
    ext k
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul, inv_inv]
    change ((k * g : G) : G ⧸ K) = g ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  have : Finite (K ⧸ MulAction.stabilizer K (g : G ⧸ K)) := by
    rw [hs]
    exact Nat.finite_of_card_ne_zero hc
  exact Set.finite_coe_iff.1
    ((MulAction.orbitEquivQuotientStabilizer K (g : G ⧸ K)).finite_iff.2 this)

variable {K} in
/-- Membership in the double coset `KgK`. -/
theorem mem_doubleCoset_iff {g u : G} :
    u ∈ DoubleCoset.doubleCoset g (K : Set G) K ↔ (u : G ⧸ K) ∈ leftCosets K g := by
  rw [DoubleCoset.mem_doubleCoset, mk_mem_leftCosets_iff]
  rfl

/-- The convolution of the indicator functions of `KgK` and `KhK` has the value `c(g, h; x)` at
`x`. -/
theorem heckeConv_indicator (g h x : G) :
    K.heckeConv ℤ ((DoubleCoset.doubleCoset g K K).indicator 1)
      ((DoubleCoset.doubleCoset h K K).indicator 1) x = mulConst K g h x := by
  classical
  have e : ∀ c : G ⧸ K, (DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → ℤ) c.out *
      (DoubleCoset.doubleCoset h (K : Set G) K).indicator 1 (c.out⁻¹ * x) =
        {c : G ⧸ K | c ∈ leftCosets K g ∧ c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h}.indicator
          1 c := fun c => by
    have h1 : (c.out ∈ DoubleCoset.doubleCoset g (K : Set G) K) ↔ c ∈ leftCosets K g := by
      rw [mem_doubleCoset_iff, QuotientGroup.out_eq']
    have h2 : (c.out⁻¹ * x ∈ DoubleCoset.doubleCoset h (K : Set G) K) ↔
        c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h := mem_doubleCoset_iff
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1, h2, ite_and, Pi.one_apply, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> rfl
  have hn : mulConst K g h x = {c : G ⧸ K | c ∈ leftCosets K g ∧
      c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h}.ncard := Nat.card_coe_set_eq _
  rw [Subgroup.heckeConv, finsum_congr e, ← finsum_mem_def, hn]
  generalize {c : G ⧸ K | c ∈ leftCosets K g ∧ c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h} = s
  obtain hs | hs := s.finite_or_infinite
  · simp [finsum_mem_eq_finite_toFinset_sum _ hs, Set.ncard_eq_toFinset_card s hs]
  · rw [hs.ncard, finsum_mem_eq_zero_of_infinite (by simpa [Function.support_one] using hs),
      Nat.cast_zero]

variable {K} in
/-- If `g` normalises `K`, then `KgK` is the one coset `gK`. -/
theorem leftCosets_of_mem_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    leftCosets K g = {(g : G ⧸ K)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine (QuotientGroup.eq.2 ?_ : (g : G ⧸ K) = ((k * g : G) : G ⧸ K)).symm
  rw [← mul_assoc]
  exact (Subgroup.mem_normalizer_iff''.1 hg k).1 k.2

variable {K} in
/-- If `g` normalises `K`, then the product of `KgK` and `KhK` is the double coset of `gh`. -/
theorem finsum_mulConst_smul {A : Type*} [AddCommMonoid A] (f : G → A)
    (hf : ∀ g, ∀ k ∈ K, ∀ k' ∈ K, f (k * g * k') = f g) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) (h : G) :
    ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K, mulConst K g h D.out • f D.out = f (g * h) := by
  classical
  have key : ∀ x : G, g⁻¹ • (x : G ⧸ K) ∈ leftCosets K h ↔ (x : G ⧸ K) ∈ leftCosets K (g * h) := by
    intro x
    rw [mk_mem_leftCosets_iff]
    refine (mk_mem_leftCosets_iff (u := g⁻¹ * x)).trans ⟨?_, ?_⟩
    · rintro ⟨k, hk, k', hk', e⟩
      refine ⟨g * k * g⁻¹, (Subgroup.mem_normalizer_iff.1 hg k).1 hk, k', hk', ?_⟩
      rw [inv_mul_eq_iff_eq_mul.1 e]
      group
    · rintro ⟨k, hk, k', hk', rfl⟩
      exact ⟨g⁻¹ * k * g, (Subgroup.mem_normalizer_iff''.1 hg k).1 hk, k', hk', by group⟩
  have hc : ∀ x, mulConst K g h x = if (x : G ⧸ K) ∈ leftCosets K (g * h) then 1 else 0 := by
    intro x
    have e : {c : G ⧸ K | c ∈ leftCosets K g ∧ c.out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h} =
        if (x : G ⧸ K) ∈ leftCosets K (g * h) then {(g : G ⧸ K)} else ∅ := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
      have h' : (g : G ⧸ K).out⁻¹ • (x : G ⧸ K) ∈ leftCosets K h ↔
          (x : G ⧸ K) ∈ leftCosets K (g * h) := by
        rw [hk, mul_inv_rev, mul_smul, smul_mem_leftCosets_iff (K.inv_mem k.2), key]
      ext c
      rw [leftCosets_of_mem_normalizer hg]
      split_ifs with hx
      · exact ⟨fun h => h.1, fun h => ⟨h, by rw [Set.mem_singleton_iff.1 h, h']; exact hx⟩⟩
      · refine ⟨fun h => hx ?_, fun h => h.elim⟩
        rw [← h', ← Set.mem_singleton_iff.1 h.1]
        exact h.2
    refine (Nat.card_coe_set_eq _).trans ((congrArg Set.ncard e).trans ?_)
    split_ifs
    · exact Set.ncard_singleton _
    · exact Set.ncard_empty _
  rw [finsum_eq_single _ (DoubleCoset.mk K K (g * h)), hc, if_pos, one_smul]
  · obtain ⟨k, k', hk, hk', e⟩ := DoubleCoset.mk_out_eq_mul K K (g * h)
    rw [e, hf _ k hk k' hk']
  · obtain ⟨k, k', hk, hk', e⟩ := DoubleCoset.mk_out_eq_mul K K (g * h)
    exact mk_mem_leftCosets_iff.2 ⟨k, hk, k', hk', e⟩
  · intro D hD
    rw [hc, if_neg, zero_smul]
    intro hD'
    obtain ⟨k, hk, k', hk', e⟩ := mk_mem_leftCosets_iff.1 hD'
    refine hD ?_
    rw [← DoubleCoset.out_eq' K K D, eq_comm, DoubleCoset.eq]
    exact ⟨k, hk, k', hk', e⟩

/-- A normal subgroup gives a Hecke pair. -/
theorem isHeckeTriple_of_normal [K.Normal] : IsHeckeTriple (⊤ : Submonoid G) K K :=
  .of_diagonal le_top fun g _ => by
    change (ConjAct.toConjAct g • K).Commensurable K
    rw [Subgroup.Normal.conjAct inferInstance]

/-- A compact open subgroup gives a Hecke pair. -/
theorem isHeckeTriple_of_isCompact_isOpen [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    IsHeckeTriple (⊤ : Submonoid G) K K := by
  have key : ∀ L M : Subgroup G, IsOpen (L : Set G) → IsCompact (M : Set G) →
      L.relIndex M ≠ 0 := fun L M hL hM => by
    have : CompactSpace M := isCompact_iff_compactSpace.1 hM
    have : Finite (M ⧸ L.subgroupOf M) :=
      Subgroup.quotient_finite_of_isOpen _ (hL.preimage continuous_subtype_val)
    exact Nat.card_pos.ne'
  refine .of_diagonal le_top fun g _ => ⟨key _ _ ?_ hc, key _ _ ho ?_⟩
  · have e : ((ConjAct.toConjAct g • K : Subgroup G) : Set G) =
        (fun x => g⁻¹ * x * g) ⁻¹' (K : Set G) := Set.ext fun x => by
      rw [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        ConjAct.toConjAct_smul, inv_inv]
      rfl
    change IsOpen ((ConjAct.toConjAct g • K : Subgroup G) : Set G)
    rw [e]
    exact ho.preimage (by fun_prop)
  · exact hc.image (f := fun x => g * x * g⁻¹) (by fun_prop)

end ComplementaryLemmas.Hecke
