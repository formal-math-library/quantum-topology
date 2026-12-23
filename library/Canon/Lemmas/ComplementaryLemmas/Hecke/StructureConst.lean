import Canon.Lemmas.ComplementaryLemmas.Hecke.Invariants
import Canon.NumberTheory.ModularForms.Hecke.DoubleCoset

/-!
# The two ways of counting in the product of double cosets

`HeckeCoset.structureConst` counts right cosets `Kv ⊆ KhK` with `xv⁻¹ ∈ KgK`, while
`ComplementaryLemmas.Hecke.mulConst` counts left cosets `uK ⊆ KgK` with `u⁻¹x ∈ KhK`. Both count the pairs
`(u, v)` with `uv = x` up to `(u, v) ~ (uk, k⁻¹v)`, so they agree, and the double coset operators on
the invariants of a representation obey the multiplication law of `HeckeCoset.mul`.
-/

noncomputable section

namespace ComplementaryLemmas.Hecke

variable {G : Type*} [Group G] {K : Subgroup G}

/-- Two elements have the same double coset when `b = k a k'` with `k, k' ∈ K`. -/
theorem mk_eq_mk_iff {a b : (⊤ : Submonoid G)} :
    HeckeCoset.mk K K a = HeckeCoset.mk K K b ↔ ∃ k ∈ K, ∃ k' ∈ K, (b : G) = k * a * k' :=
  Quotient.eq.trans DoubleCoset.rel_iff

/-- Membership in the double coset of `g`, all of `G` being allowed. -/
theorem mem_carrier_mk_iff {g u : G} :
    u ∈ (HeckeCoset.mk K K (⟨g, trivial⟩ : (⊤ : Submonoid G))).carrier ↔
      (u : G ⧸ K) ∈ leftCosets K g := by
  rw [mk_mem_leftCosets_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact mk_eq_mk_iff.1 hδ.symm
  · exact fun h => ⟨⟨u, trivial⟩, (mk_eq_mk_iff.2 h).symm, rfl⟩

/-- The structure constants of left cosets are those of right cosets. -/
theorem mulConst_eq_structureConst (g h : G) (D : HeckeCoset (⊤ : Submonoid G) K K) :
    mulConst K g h (Quotient.out D : (⊤ : Submonoid G)) = HeckeCoset.structureConst
      (HeckeCoset.mk K K (⟨g, trivial⟩ : (⊤ : Submonoid G)))
      (HeckeCoset.mk K K (⟨h, trivial⟩ : (⊤ : Submonoid G))) D := by
  set x : G := ((Quotient.out D : (⊤ : Submonoid G)) : G) with hx
  refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨Quotient.mk _ (c.1.out⁻¹ * x), c.1.out⁻¹ * x,
    ⟨?_, ?_⟩, rfl⟩) ⟨fun c d e => ?_, ?_⟩)
  · exact mem_carrier_mk_iff.2 c.2.2
  · rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, mem_carrier_mk_iff, QuotientGroup.out_eq']
    exact c.2.1
  · have h := QuotientGroup.rightRel_apply.1 (Quotient.exact (congrArg Subtype.val e))
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
    refine Subtype.ext ?_
    rw [← QuotientGroup.out_eq' c.1, ← QuotientGroup.out_eq' d.1, eq_comm, QuotientGroup.eq]
    exact h
  · rintro ⟨_, b, ⟨hb, hb'⟩, rfl⟩
    rw [mem_carrier_mk_iff] at hb hb'
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (x * b⁻¹)
    have e : (x * b⁻¹ : G ⧸ K).out⁻¹ * x = (k : G)⁻¹ * b := by rw [hk]; group
    refine ⟨⟨(x * b⁻¹ : G), hb', ?_⟩, ?_⟩
    · have h1 : (x * b⁻¹ : G ⧸ K).out⁻¹ • (x : G ⧸ K) = (((k : G)⁻¹ * b : G) : G ⧸ K) :=
        congrArg (QuotientGroup.mk (s := K)) e
      rw [h1]
      exact (smul_mem_leftCosets_iff (K.inv_mem k.2)).2 hb
    · refine Subtype.ext (Quotient.sound (QuotientGroup.rightRel_apply.2 ?_))
      change b * ((x * b⁻¹ : G ⧸ K).out⁻¹ * x)⁻¹ ∈ K
      rw [e]
      simp

/-- Double cosets in all of `G` are the double cosets of `G`. -/
def topEquiv : HeckeCoset (⊤ : Submonoid G) K K ≃ DoubleCoset.Quotient (K : Set G) K :=
  Quotient.congr Submonoid.topEquiv.toEquiv fun _ _ => Iff.rfl

/-- The double coset operators multiply as double cosets do in the library's Hecke ring. -/
theorem doubleCosetOp_mul_structureConst {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (hK : ∀ g, (leftCosets K g).Finite) (g h : G) :
    doubleCosetOp ρ hK g * doubleCosetOp ρ hK h =
      ∑ᶠ D : HeckeCoset (⊤ : Submonoid G) K K, HeckeCoset.structureConst
        (HeckeCoset.mk K K (⟨g, trivial⟩ : (⊤ : Submonoid G)))
        (HeckeCoset.mk K K (⟨h, trivial⟩ : (⊤ : Submonoid G))) D •
          doubleCosetOp ρ hK (Quotient.out D : (⊤ : Submonoid G)) := by
  rw [doubleCosetOp_mul, ← finsum_comp_equiv topEquiv]
  refine finsum_congr fun D => ?_
  have h1 : DoubleCoset.mk K K ((Quotient.out D : (⊤ : Submonoid G)) : G) = topEquiv D := by
    conv_rhs => rw [← Quotient.out_eq D]
    rfl
  obtain ⟨k, k', hk, hk', e⟩ :=
    DoubleCoset.mk_out_eq_mul K K ((Quotient.out D : (⊤ : Submonoid G)) : G)
  rw [← h1, e, mulConst_congr _ _ _ hk hk', doubleCosetOp_congr ρ hK hk hk',
    mulConst_eq_structureConst]

end ComplementaryLemmas.Hecke
