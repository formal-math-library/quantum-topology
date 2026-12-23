import Canon.AlgebraicGeometry.FlagVariety.RelativePosition
import Mathlib.Tactic.Group

open Module

namespace LieAlgebra

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]

/-- A Borel subalgebra containing a Cartan subalgebra is in relative position `e` with
respect to itself. Catalogue: rt-def-relative-position-borel-subgroups. -/
theorem isRelativePosition_self (b : borelSubalgebras K L) (c : LieSubalgebra K L)
    [hc : c.IsCartanSubalgebra] (hcb : c ≤ b.1) : IsRelativePosition b b 1 :=
  ⟨c, hc, hcb, hcb, fun _ _ => Iff.rfl⟩

/-- If `b'` is in relative position `w` with respect to `b`, then `b` is in relative position `w⁻¹`
with respect to `b'`. Catalogue: rt-def-relative-position-borel-subgroups. -/
theorem IsRelativePosition.symm {b b' : borelSubalgebras K L} {w : abstractWeylGroup K L}
    (h : IsRelativePosition b b' w) : IsRelativePosition b' b w⁻¹ := by
  obtain ⟨c, hc, hb, hb', H⟩ := h
  refine ⟨c, hc, hb', hb, fun l α => ?_⟩
  have e : w.1 ((w⁻¹ : abstractWeylGroup K L).1 l) = l :=
    congrArg (fun u : abstractWeylGroup K L => u.1 l) (mul_inv_cancel w)
  have H' := H ((w⁻¹ : abstractWeylGroup K L).1 l) α
  rw [e] at H'
  exact H'.symm

/-- Composition at a common Cartan subalgebra `c`: if `s_{b'} = s_b ∘ w` and `s_{b''} = s_{b'} ∘ v`
then `b''` is in relative position `w v` (not `v w`) with respect to `b`.
Catalogue: rt-def-relative-position-borel-subgroups. -/
theorem isRelativePosition_mul {b b' b'' : borelSubalgebras K L} {w v : abstractWeylGroup K L}
    (c : LieSubalgebra K L) [hc : c.IsCartanSubalgebra] (hb : c ≤ b.1) (hb'' : c ≤ b''.1)
    (h₁ : ∀ l α, IsSpecialization b' c l α ↔ IsSpecialization b c (w.1 l) α)
    (h₂ : ∀ l α, IsSpecialization b'' c l α ↔ IsSpecialization b' c (v.1 l) α) :
    IsRelativePosition b b'' (w * v) :=
  ⟨c, hc, hb, hb'', fun l α => (h₂ l α).trans (h₁ (v.1 l) α)⟩

/-- Test (half of `Z_e = Δ_X`): a Borel subalgebra containing a Cartan subalgebra gives a point
`(b, b)` of `Z_e`. Catalogue: rt-con-bruhat-decomposition-flag-variety. -/
theorem self_mem_bruhatLocus_one (b : borelSubalgebras K L) (c : LieSubalgebra K L)
    [c.IsCartanSubalgebra] (hcb : c ≤ b.1) : (b, b) ∈ bruhatLocus (1 : abstractWeylGroup K L) :=
  isRelativePosition_self b c hcb

/-- `(x, x') ∈ Z_w` and `(x', x'') ∈ Z_v` at a common Cartan subalgebra give `(x, x'') ∈ Z_{wv}`: the
second coordinate is the one in position `w` relative to the first.
Catalogue: rt-con-bruhat-decomposition-flag-variety. -/
theorem mem_bruhatLocus_mul {b b' b'' : borelSubalgebras K L} {w v : abstractWeylGroup K L}
    (c : LieSubalgebra K L) [c.IsCartanSubalgebra] (hb : c ≤ b.1) (hb'' : c ≤ b''.1)
    (h₁ : ∀ l α, IsSpecialization b' c l α ↔ IsSpecialization b c (w.1 l) α)
    (h₂ : ∀ l α, IsSpecialization b'' c l α ↔ IsSpecialization b' c (v.1 l) α) :
    (b, b'') ∈ bruhatLocus (w * v) :=
  isRelativePosition_mul c hb hb'' h₁ h₂

/-- Swapping the factors carries `Z_w` into `Z_{w⁻¹}`.
Catalogue: rt-con-bruhat-decomposition-flag-variety. -/
theorem swap_mem_bruhatLocus_inv {p : borelSubalgebras K L × borelSubalgebras K L}
    {w : abstractWeylGroup K L} (h : p ∈ bruhatLocus w) : p.swap ∈ bruhatLocus w⁻¹ :=
  IsRelativePosition.symm h

end LieAlgebra

namespace FlagVariety

variable {G : Type*} [Group G] {B N : Subgroup G}

/-- The relative position of `gB, hB` is `B g⁻¹h B` (independent of representatives). -/
private theorem relPos_mk (g h : G) :
    relativePosition (g : FlagVariety B) (h : FlagVariety B) = DoubleCoset.mk B B (g⁻¹ * h) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul B g
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B h
  rw [relativePosition, ha, hb, DoubleCoset.eq]
  exact ⟨(a : G), a.2, (b : G)⁻¹, inv_mem b.2, by group⟩

/-- `ι : B̃ → B̃ × B̃`, `x ↦ (e, x)`, is injective.
Catalogue: rt-con-diagonal-identity-embedding-enhanced-flag-variety-exceptiona. -/
theorem enhancedBaseEmbedding_injective (N : Subgroup G) :
    Function.Injective (enhancedBaseEmbedding N) :=
  fun _ _ e => congrArg Prod.snd e

/-- The image of `ι` is the fibre `{e} × B̃` of the first projection over the base point (not the
diagonal, not `B̃ × {e}`).
Catalogue: rt-con-diagonal-identity-embedding-enhanced-flag-variety-exceptiona. -/
theorem range_enhancedBaseEmbedding (N : Subgroup G) :
    Set.range (enhancedBaseEmbedding N) = {p | p.1 = ((1 : G) : G ⧸ N)} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    exact ⟨p.2, Prod.ext hp.symm rfl⟩

/-- Degenerate case `w = 1`: `Õ_1` is the preimage of the diagonal of `B × B`.
Catalogue: rt-con-preimage-enhanced-flag-variety-g-orbit-b-x-b. -/
theorem mem_enhancedBruhatOrbit_one (h : N ≤ B) (p : (G ⧸ N) × (G ⧸ N)) :
    p ∈ enhancedBruhatOrbit h 1 ↔
      Subgroup.quotientMapOfLE h p.1 = Subgroup.quotientMapOfLE h p.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
  change relativePosition (g : FlagVariety B) (k : FlagVariety B) = DoubleCoset.mk B B 1 ↔
    (g : FlagVariety B) = (k : FlagVariety B)
  rw [relPos_mk, DoubleCoset.eq, QuotientGroup.eq]
  constructor
  · rintro ⟨a, ha, m, hm, e⟩
    have e' : g⁻¹ * k = a⁻¹ * (a * (g⁻¹ * k) * m) * m⁻¹ := by group
    rw [← e] at e'
    rw [e']
    exact mul_mem (mul_mem (inv_mem ha) (one_mem _)) (inv_mem hm)
  · intro hgk
    exact ⟨(g⁻¹ * k)⁻¹, inv_mem hgk, 1, one_mem _, by group⟩

/-- `Õ_w` is stable under the diagonal action of `G` on `B̃ × B̃`.
Catalogue: rt-con-preimage-enhanced-flag-variety-g-orbit-b-x-b. -/
theorem smul_mem_enhancedBruhatOrbit (h : N ≤ B) (w g : G) {p : (G ⧸ N) × (G ⧸ N)}
    (hp : p ∈ enhancedBruhatOrbit h w) : (g • p.1, g • p.2) ∈ enhancedBruhatOrbit h w := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
  change relativePosition (a : FlagVariety B) (k : FlagVariety B) = DoubleCoset.mk B B w at hp
  change relativePosition ((g * a : G) : FlagVariety B) ((g * k : G) : FlagVariety B) =
    DoubleCoset.mk B B w
  rw [relPos_mk] at hp ⊢
  have e : (g * a)⁻¹ * (g * k) = a⁻¹ * k := by group
  rw [e]
  exact hp

/-- The fibre of `Õ_w` over the base point is `B̃_w`: `ι⁻¹(Õ_w) = B̃_w`.
Catalogue: rt-con-preimage-enhanced-flag-variety-g-orbit-b-x-b. -/
theorem enhancedBaseEmbedding_preimage_enhancedBruhatOrbit (h : N ≤ B) (w : G) :
    enhancedBaseEmbedding N ⁻¹' enhancedBruhatOrbit h w = enhancedBruhatCell h w := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change relativePosition ((1 : G) : FlagVariety B) (g : FlagVariety B) = DoubleCoset.mk B B w ↔
    (g : FlagVariety B) ∈ MulAction.orbit B ((w : G) : FlagVariety B)
  rw [relPos_mk, inv_one, one_mul, DoubleCoset.eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, ha, m, hm, e⟩
    refine ⟨⟨a⁻¹, inv_mem ha⟩, ?_⟩
    change ((a⁻¹ * w : G) : FlagVariety B) = (g : FlagVariety B)
    rw [QuotientGroup.eq, e]
    have e' : (a⁻¹ * (a * g * m))⁻¹ * g = m⁻¹ := by group
    rw [e']
    exact inv_mem hm
  · rintro ⟨⟨a, ha⟩, e⟩
    have e' : ((a * w : G) : FlagVariety B) = (g : FlagVariety B) := e
    exact ⟨a⁻¹, inv_mem ha, ((a * w)⁻¹ * g)⁻¹, inv_mem (QuotientGroup.eq.mp e'), by group⟩

/-- Degenerate case `w = 1`: `B̃_1` is the fibre of the cover over the base point.
Catalogue: rt-con-preimage-enhanced-flag-variety-g-orbit-b-x-b. -/
theorem mem_enhancedBruhatCell_one (h : N ≤ B) (x : G ⧸ N) :
    x ∈ enhancedBruhatCell h 1 ↔ Subgroup.quotientMapOfLE h x = ((1 : G) : FlagVariety B) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change (g : FlagVariety B) ∈ MulAction.orbit B ((1 : G) : FlagVariety B) ↔
    (g : FlagVariety B) = ((1 : G) : FlagVariety B)
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, e⟩
    have e' : ((b * 1 : G) : FlagVariety B) = (g : FlagVariety B) := e
    rw [← e', mul_one, QuotientGroup.eq, mul_one]
    exact inv_mem hb
  · intro e
    exact ⟨1, by rw [one_smul, e]⟩

end FlagVariety
