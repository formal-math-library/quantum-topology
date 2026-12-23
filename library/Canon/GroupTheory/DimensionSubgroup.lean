import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

open scoped DirectSum

noncomputable section

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

abbrev MonoidAlgebra.augmentationIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (MonoidAlgebra.lift R R G 1)

local notation "𝔬" => MonoidAlgebra.of R G
local notation "𝔍" => MonoidAlgebra.augmentationIdeal R G

def dimensionSubgroup (k : ℕ) : Subgroup G where
  carrier := {g | 𝔬 g - 1 ∈ 𝔍 ^ k}
  one_mem' := by rw [Set.mem_ofPred_eq, map_one, sub_self]; exact zero_mem _
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, map_mul,
      show 𝔬 g * 𝔬 h - 1 = (𝔬 g - 1) * 𝔬 h + (𝔬 h - 1) by noncomm_ring]
    exact add_mem (Ideal.mul_mem_right _ _ hg) hh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, show 𝔬 g⁻¹ - 1 = -(𝔬 g⁻¹ * (𝔬 g - 1)) by
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]]
    exact neg_mem (Ideal.mul_mem_left _ _ hg)

def dimensionSeries (k : ℕ) : Subgroup G := dimensionSubgroup ℤ G k

@[simp] theorem mem_dimensionSubgroup {k : ℕ} {g : G} :
    g ∈ dimensionSubgroup R G k ↔ 𝔬 g - 1 ∈ 𝔍 ^ k := Iff.rfl

instance dimensionSubgroup.normal (k : ℕ) : (dimensionSubgroup R G k).Normal where
  conj_mem n hn g := by
    rw [mem_dimensionSubgroup, show 𝔬 (g * n * g⁻¹) - 1 = 𝔬 g * (𝔬 n - 1) * 𝔬 g⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel,
        map_one]]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hn)

abbrev DimensionQuotient (k : ℕ) : Type _ :=
  dimensionSubgroup R G k ⧸ (dimensionSubgroup R G (k + 1)).subgroupOf (dimensionSubgroup R G k)

instance DimensionQuotient.instCommGroup (n : ℕ) [NeZero n] :
    CommGroup (DimensionQuotient R G n) where
  mul_comm a b := by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mem_dimensionSubgroup] at hx hy ⊢
    have h1 : 𝔬 (x * y)⁻¹ * (𝔬 x * 𝔬 y) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one]
    have hle : 𝔍 ^ n * 𝔍 ^ n ≤ 𝔍 ^ (n + 1) :=
      (Ideal.IsTwoSided.pow_add _ _).symm.le.trans
        (Ideal.pow_le_pow_right (by have := NeZero.ne n; omega))
    rw [map_mul, map_mul, ← h1, show 𝔬 (x * y)⁻¹ * (𝔬 y * 𝔬 x) - 𝔬 (x * y)⁻¹ * (𝔬 x * 𝔬 y) =
      𝔬 (x * y)⁻¹ * ((𝔬 y - 1) * (𝔬 x - 1) - (𝔬 x - 1) * (𝔬 y - 1)) by noncomm_ring]
    exact Ideal.mul_mem_left _ _
      (sub_mem (hle (Ideal.mul_mem_mul hy hx)) (hle (Ideal.mul_mem_mul hx hy)))

def DimensionQuotient.bracket (p q : ℕ+) :
    Additive (DimensionQuotient R G p) →+ Additive (DimensionQuotient R G q) →+
      Additive (DimensionQuotient R G (p + q : ℕ+)) :=
  have hp : 0 < (p : ℕ) := p.pos
  have hq : 0 < (q : ℕ) := q.pos
  have hmul {a b c : ℕ} {x y : MonoidAlgebra R G} (hx : x ∈ 𝔍 ^ a) (hy : y ∈ 𝔍 ^ b)
      (h : c ≤ a + b) : x * y ∈ 𝔍 ^ c :=
    Ideal.pow_le_pow_right h (Ideal.IsTwoSided.pow_add (I := 𝔍) a b ▸ Ideal.mul_mem_mul hx hy)
  have hcomm {a b : ℕ} {g h : G} (hg : 𝔬 g - 1 ∈ 𝔍 ^ a) (hh : 𝔬 h - 1 ∈ 𝔍 ^ b)
      (ha : 1 ≤ a := by omega) (hb : 1 ≤ b := by omega) :
      𝔬 (g * h * g⁻¹ * h⁻¹) - 1 ∈ 𝔍 ^ (a + b) ∧ 𝔬 (g * h * g⁻¹ * h⁻¹) - 1 -
        ((𝔬 g - 1) * (𝔬 h - 1) - (𝔬 h - 1) * (𝔬 g - 1)) ∈ 𝔍 ^ (a + b + 1) := by
    have e2 : 𝔬 (g * h * g⁻¹ * h⁻¹) - 1 =
        ((𝔬 g - 1) * (𝔬 h - 1) - (𝔬 h - 1) * (𝔬 g - 1)) * 𝔬 (g⁻¹ * h⁻¹) := by
      rw [show 𝔬 (g * h * g⁻¹ * h⁻¹) - 1 = 𝔬 g * 𝔬 h * 𝔬 (g⁻¹ * h⁻¹) - 𝔬 h * 𝔬 g * 𝔬 (g⁻¹ * h⁻¹)
        by simp only [← map_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one]]
      noncomm_ring
    have hE : (𝔬 g - 1) * (𝔬 h - 1) - (𝔬 h - 1) * (𝔬 g - 1) ∈ 𝔍 ^ (a + b) :=
      sub_mem (hmul hg hh le_rfl) (hmul hh hg (by omega))
    refine ⟨e2 ▸ Ideal.mul_mem_right _ _ hE, ?_⟩
    have hW : 𝔬 (g⁻¹ * h⁻¹) - 1 ∈ 𝔍 ^ 1 := by
      have e3 : 𝔬 (g⁻¹ * h⁻¹) * 𝔬 h * 𝔬 g = 1 := by
        rw [← map_mul, ← map_mul, show g⁻¹ * h⁻¹ * h * g = 1 by group, map_one]
      rw [show 𝔬 (g⁻¹ * h⁻¹) - 1 = 𝔬 (g⁻¹ * h⁻¹) - 𝔬 (g⁻¹ * h⁻¹) * 𝔬 h * 𝔬 g by rw [e3],
        show ∀ w x y : MonoidAlgebra R G, w - w * x * y = -(w * ((x - 1) * (y - 1) + (x - 1) +
          (y - 1))) by intros; noncomm_ring]
      exact neg_mem (Ideal.mul_mem_left _ _ (add_mem (add_mem (hmul hh hg (by omega))
        (Ideal.pow_le_pow_right hb hh)) (Ideal.pow_le_pow_right ha hg)))
    rw [e2, show ∀ e w : MonoidAlgebra R G, e * w - e = e * (w - 1) by intros; noncomm_ring]
    exact hmul hE hW le_rfl
  have hmk {n : ℕ} {x y : G} (hx : x ∈ dimensionSubgroup R G n)
      (hy : y ∈ dimensionSubgroup R G n) (h : 𝔬 x - 𝔬 y ∈ 𝔍 ^ (n + 1)) :
      (QuotientGroup.mk ⟨x, hx⟩ : DimensionQuotient R G n) = QuotientGroup.mk ⟨y, hy⟩ := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_dimensionSubgroup]
    show 𝔬 (x⁻¹ * y) - 1 ∈ _
    rw [show 𝔬 (x⁻¹ * y) - 1 = -(𝔬 x⁻¹ * (𝔬 x - 𝔬 y)) by
      rw [mul_sub, ← map_mul 𝔬 x⁻¹ x, ← map_mul 𝔬 x⁻¹ y, inv_mul_cancel, map_one, neg_sub]]
    exact neg_mem (Ideal.mul_mem_left _ _ h)
  have hsum {m : ℕ} (hm : 0 < m) {x a b : G} {e e₁ e₂ : MonoidAlgebra R G}
      (ha : 𝔬 a - 1 ∈ 𝔍 ^ m) (hb : 𝔬 b - 1 ∈ 𝔍 ^ m) (hx' : 𝔬 x - 1 - e ∈ 𝔍 ^ (m + 1))
      (ha' : 𝔬 a - 1 - e₁ ∈ 𝔍 ^ (m + 1)) (hb' : 𝔬 b - 1 - e₂ ∈ 𝔍 ^ (m + 1))
      (he : e - e₁ - e₂ ∈ 𝔍 ^ (m + 1)) : 𝔬 x - 𝔬 (a * b) ∈ 𝔍 ^ (m + 1) := by
    rw [map_mul, show 𝔬 x - 𝔬 a * 𝔬 b = 𝔬 x - 1 - e - (𝔬 a - 1 - e₁) - (𝔬 b - 1 - e₂) +
      (e - e₁ - e₂) - (𝔬 a - 1) * (𝔬 b - 1) by noncomm_ring]
    exact sub_mem (add_mem (sub_mem (sub_mem hx' ha') hb') he) (hmul ha hb (by omega))
  let c (g : dimensionSubgroup R G p) (h : dimensionSubgroup R G q) :
      DimensionQuotient R G (p + q : ℕ+) :=
    QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, (hcomm g.2 h.2).1⟩
  let inner (g : dimensionSubgroup R G p) : DimensionQuotient R G q →* _ :=
    QuotientGroup.lift _ (MonoidHom.mk' (c g) fun h h' => by
      rw [← QuotientGroup.mk_mul]
      refine hmk _ _ (hsum (m := p + q) (by omega) (hcomm g.2 h.2).1 (hcomm g.2 h'.2).1
        (hcomm g.2 (h * h').2).2 (hcomm g.2 h.2).2 (hcomm g.2 h'.2).2 ?_)
      rw [Subgroup.coe_mul, map_mul, show ∀ u a b : MonoidAlgebra R G,
        u * (a * b - 1) - (a * b - 1) * u - (u * (a - 1) - (a - 1) * u) -
          (u * (b - 1) - (b - 1) * u) = u * ((a - 1) * (b - 1)) - (a - 1) * (b - 1) * u by
        intros; noncomm_ring]
      exact sub_mem (hmul g.2 (hmul h.2 h'.2 le_rfl) (by omega))
        (hmul (hmul h.2 h'.2 le_rfl) g.2 (by omega))) fun h hh => by
      rw [MonoidHom.mem_ker, MonoidHom.mk'_apply, ← QuotientGroup.mk_one]
      refine hmk _ (one_mem _) ?_
      rw [map_one]
      exact Ideal.pow_le_pow_right (by omega) (hcomm (b := q + 1) g.2 hh).1
  let outer : DimensionQuotient R G p →* DimensionQuotient R G q →* _ :=
    QuotientGroup.lift _ (MonoidHom.mk' inner fun g g' => QuotientGroup.monoidHom_ext _ <|
      MonoidHom.ext fun h => by
        show c (g * g') h = c g h * c g' h
        rw [← QuotientGroup.mk_mul]
        refine hmk _ _ (hsum (m := p + q) (by omega) (hcomm g.2 h.2).1 (hcomm g'.2 h.2).1
          (hcomm (g * g').2 h.2).2 (hcomm g.2 h.2).2 (hcomm g'.2 h.2).2 ?_)
        rw [Subgroup.coe_mul, map_mul, show ∀ a b v : MonoidAlgebra R G,
          (a * b - 1) * v - v * (a * b - 1) - ((a - 1) * v - v * (a - 1)) -
            ((b - 1) * v - v * (b - 1)) = (a - 1) * (b - 1) * v - v * ((a - 1) * (b - 1)) by
          intros; noncomm_ring]
        exact sub_mem (hmul (hmul g.2 g'.2 le_rfl) h.2 (by omega))
          (hmul h.2 (hmul g.2 g'.2 le_rfl) (by omega))) fun g hg =>
      QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun h => by
        show c g h = 1
        rw [← QuotientGroup.mk_one]
        refine hmk _ (one_mem _) ?_
        rw [map_one]
        exact Ideal.pow_le_pow_right (by omega) (hcomm (a := p + 1) hg h.2).1
  AddMonoidHom.mk' (fun a => MonoidHom.toAdditive (outer a.toMul)) fun a b =>
    AddMonoidHom.ext fun h => congrArg Additive.ofMul (by rw [toMul_add, map_mul]; rfl)

abbrev DimensionGraded : Type _ := ⨁ n : ℕ+, Additive (DimensionQuotient R G n)

def DimensionGraded.bracket : DimensionGraded R G →+ DimensionGraded R G →+ DimensionGraded R G :=
  DirectSum.toAddMonoid fun p => AddMonoidHom.flip <| DirectSum.toAddMonoid fun q =>
    AddMonoidHom.flip <| (AddMonoidHom.compHom
      (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q))).comp
        (DimensionQuotient.bracket R G p q)

instance DimensionGraded.instBracket : Bracket (DimensionGraded R G) (DimensionGraded R G) :=
  ⟨fun a b => DimensionGraded.bracket R G a b⟩

end
