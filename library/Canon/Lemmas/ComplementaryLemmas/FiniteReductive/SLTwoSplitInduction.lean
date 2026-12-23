import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.PermutationInduction
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoProjectiveLine

/-!
# Deligne–Lusztig induction from the split tori of `SL₂`

The function induced from the trivial character of a split torus counts the fixed points on the
projective line over the field with `q` elements.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix MulAction

namespace ComplementaryLemmas.SLTwoFrobenius

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p]

omit [IsAlgClosed k] in
/-- The elements of `SL₂(q)` that fix the point at infinity. -/
theorem smul_infty_eq_iff (g : finiteGroup k p f) :
    g • FiniteLine.infty k p f = .infty k p f ↔ ((pointsEquiv k k).symm g).1 1 0 = 0 := by
  classical
  exact Subtype.ext_iff.trans OnePoint.smul_infty_eq_self_iff

/-- The function induced from the trivial character of a split torus counts the fixed points on the
projective line. -/
theorem induction_one_of_map_eq (hf : 1 ≤ f) (K : Type*) [Field K] [CharZero K]
    [Finite (finiteGroup k p f)] (T : FrobeniusTorus (frobenius k p f)) {h : SL(2, k)}
    (hh : SpecialLinearGroup.map (iterateFrobenius k p f) h = h)
    (hT : T.torus =
      (diagHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom)
    (hU : T.radical =
      (upperHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom)
    (g : finiteGroup k p f) :
    T.induction K (fun _ => 1) g = Nat.card (fixedBy (FiniteLine k p f) g) := by
  let _ := Fintype.ofFinite (finiteGroup k p f)
  have := finite_finiteLine k p f hf
  let x : Multiplicative k →* Points k (Coord k) k :=
    (pointsEquiv k k).toMonoidHom.comp ((MulAut.conj h).toMonoidHom.comp upperHom)
  have hx : T.radical = x.range := by
    rw [hU, Subgroup.map_map, MonoidHom.range_eq_map, Subgroup.map_map, MonoidHom.range_eq_map]
    rfl
  have hxb : ∀ b, x b = pointsEquiv k k (h * upperHom b * h⁻¹) := fun b => rfl
  have hmem : ∀ l ∈ T.torus, ∃ a : kˣ, pointsEquiv k k (h * diagHom a * h⁻¹) = l := fun l hl => by
    rw [hT] at hl
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩ := hl
    exact ⟨a, rfl⟩
  have key := deligneLusztigInduction_root_eq_harishChandraInduction K
    (F := pointsEnd (frobenius k p f) k) (q := p ^ f) (x := x) (L := T.torus)
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    (by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)])
    (fun b c hbc => by
      rw [hxb, hxb, EmbeddingLike.apply_eq_iff_eq, mul_left_inj, mul_right_inj] at hbc
      exact congrFun (congrFun (congrArg Subtype.val hbc) 0) 1)
    (fun b => by
      have h1 : SpecialLinearGroup.map (iterateFrobenius k p f) (h * upperHom (.ofAdd b) * h⁻¹) =
          h * upperHom (.ofAdd (b ^ p ^ f)) * h⁻¹ := by
        rw [map_mul, map_mul, map_inv, hh, map_upperHom fun x => iterateFrobenius_def p f x]
      rw [hxb, hxb, pointsEnd_pointsEquiv, h1])
    (fun l hl => by
      obtain ⟨a, rfl⟩ := hmem l hl
      refine ⟨((a⁻¹ : kˣ) : k) ^ 2, pow_ne_zero 2 a⁻¹.ne_zero, fun b => ?_⟩
      rw [hxb, hxb, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      have h1 := diagHom_mul_upperHom a⁻¹ b
      rw [← mul_inv_eq_iff_eq_mul, ← map_inv, inv_inv] at h1
      rw [← h1, map_inv]
      group)
  rw [FrobeniusTorus.induction, hx, key]
  have hstab : ∀ g : finiteGroup k p f, g ∈ stabilizer (finiteGroup k p f)
      (ofMatrix h hh • FiniteLine.infty k p f) ↔ (h⁻¹ * (pointsEquiv k k).symm g * h).1 1 0 = 0 :=
    fun g => by
      rw [mem_stabilizer_iff, ← mul_smul, ← inv_smul_eq_iff, ← mul_smul, smul_infty_eq_iff]
      have h1 : (pointsEquiv k k).symm (ofMatrix h hh : finiteGroup k p f) = h :=
        (pointsEquiv k k).symm_apply_apply h
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, map_mul, map_inv, map_mul, h1,
        mul_assoc]
  have hconj : ∀ y : SL(2, k),
      h⁻¹ * (pointsEquiv k k).symm (pointsEquiv k k (h * y * h⁻¹)) * h = y := fun y => by
    rw [MulEquiv.symm_apply_apply]
    group
  refine harishChandraInduction_one (ofMatrix h hh • FiniteLine.infty k p f) K ?_ ?_ ?_ g
  · rintro u ⟨b, hb⟩
    rw [hstab, ← show x b = u from hb, hxb, hconj]
    rfl
  · intro l hl
    obtain ⟨a, ha⟩ := hmem l hl
    rw [hstab, ← ha, hconj]
    rfl
  · intro s hs
    rw [hstab] at hs
    have hs' : (pointsEquiv k k).symm s = h * (h⁻¹ * (pointsEquiv k k).symm s * h) * h⁻¹ := by group
    have hm : SpecialLinearGroup.map (iterateFrobenius k p f) (h⁻¹ * (pointsEquiv k k).symm s * h) =
        h⁻¹ * (pointsEquiv k k).symm s * h := by
      rw [map_mul, map_mul, map_inv, hh, map_symm_coe]
    generalize h⁻¹ * (pointsEquiv k k).symm s * h = m at hs hs' hm
    have hdet := m.2
    rw [det_fin_two, hs, mul_zero, sub_zero] at hdet
    let a : kˣ := ⟨m.1 0 0, m.1 1 1, hdet, (mul_comm _ _).trans hdet⟩
    have ha : SpecialLinearGroup.map (iterateFrobenius k p f) (h * diagHom a * h⁻¹) =
        h * diagHom a * h⁻¹ := by
      have h1 : a ^ p ^ f = a := Units.ext ((iterateFrobenius_def p f _).symm.trans
        (congrFun (congrFun (congrArg Subtype.val hm) 0) 0))
      rw [map_mul, map_mul, map_inv, hh, map_diagHom fun x => iterateFrobenius_def p f x, h1]
    have hmem' : ∀ c : kˣ, pointsEquiv k k (h * diagHom c * h⁻¹) ∈ T.torus := fun c => by
      rw [hT]
      exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
    have hU' : ∀ c : kˣ, (s : Points k (Coord k) k) * (pointsEquiv k k (h * diagHom c * h⁻¹))⁻¹ ∈
        x.range ↔ c = a := fun c => by
      have h1 : (s : Points k (Coord k) k) * (pointsEquiv k k (h * diagHom c * h⁻¹))⁻¹ ∈ x.range ↔
          ∃ b, upperHom b = m * diagHom c⁻¹ := by
        refine exists_congr fun b => ?_
        have h2 : h * upperHom b * h⁻¹ * (h * diagHom c * h⁻¹) =
            h * (upperHom b * diagHom c) * h⁻¹ := by group
        rw [hxb, eq_mul_inv_iff_mul_eq, ← map_mul, ← (pointsEquiv k k).apply_symm_apply s, hs',
          EmbeddingLike.apply_eq_iff_eq, h2, mul_left_inj, mul_right_inj, map_inv,
          eq_mul_inv_iff_mul_eq]
      have h2 : (m * diagHom c⁻¹).1 = !![m.1 0 0 * (c⁻¹ : kˣ), m.1 0 1 * c; 0, m.1 1 1 * c] := by
        refine (congrArg (· * (diagHom c⁻¹).1) (Matrix.eta_fin_two m.1)).trans ?_
        rw [coe_diagHom, inv_inv, hs, Matrix.mul_fin_two]
        simp
      rw [h1, exists_upperHom_eq_iff, h2]
      constructor
      · rintro ⟨h00, -, -⟩
        exact Units.ext (Units.mul_inv_eq_one.1 h00).symm
      · rintro rfl
        exact ⟨hdet, rfl, (mul_comm _ _).trans hdet⟩
    refine ⟨⟨ofMatrix _ ha, hmem' a⟩, (hU' a).2 rfl, fun l hl => ?_⟩
    obtain ⟨c, hc⟩ := hmem l l.2
    have hl' : (s : Points k (Coord k) k) * ((l : finiteGroup k p f) : Points k (Coord k) k)⁻¹ ∈
        x.range := hl
    rw [← hc, hU'] at hl'
    refine Subtype.ext (Subtype.ext (hc.symm.trans ?_))
    rw [hl']
    rfl

end ComplementaryLemmas.SLTwoFrobenius
