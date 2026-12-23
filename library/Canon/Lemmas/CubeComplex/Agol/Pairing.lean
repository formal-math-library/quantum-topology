/-
Equivariant bijections between finite fibres with equal stabilisers.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pairing facets

In Agol's gluing the facets of one type are matched with those of the opposite type. Such a
matching commutes with the group as soon as the finite fibres over a type and its opposite have
the same size and all their points have the same stabiliser, which covers arrange.
-/

open MulAction

namespace CubeComplex.Agol

/-- Finite sets of equal size in which all stabilisers are one and the same subgroup are
equivariantly isomorphic. -/
theorem exists_equivariant_equiv {H A B : Type*} [Group H] [MulAction H A] [MulAction H B]
    [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B)
    (hA : ∀ a a' : A, stabilizer H a = stabilizer H a')
    (hAB : ∀ (a : A) (b : B), stabilizer H a = stabilizer H b) :
    ∃ e : A ≃ B, ∀ (h : H) (a : A), e (h • a) = h • e a := by
  classical
  rcases isEmpty_or_nonempty A with hempty | ⟨⟨a₀⟩⟩
  · have : IsEmpty B := Finite.card_eq_zero_iff.1 (hcard ▸ Finite.card_eq_zero_iff.2 hempty)
    exact ⟨Equiv.equivOfIsEmpty A B, fun _ a => isEmptyElim a⟩
  have hB : ∀ b : B, stabilizer H b = stabilizer H a₀ := fun b => (hAB a₀ b).symm
  let qA : A → orbitRel.Quotient H A := Quotient.mk''
  let qB : B → orbitRel.Quotient H B := Quotient.mk''
  let eA := (selfEquivSigmaOrbitsQuotientStabilizer H A).trans
    (Equiv.sigmaCongrRight fun ω => Subgroup.quotientEquivOfEq (hA _ a₀))
  let eB := (selfEquivSigmaOrbitsQuotientStabilizer H B).trans
    (Equiv.sigmaCongrRight fun ω => Subgroup.quotientEquivOfEq (hB _))
  let eA' := eA.trans (Equiv.sigmaEquivProd _ _)
  let eB' := eB.trans (Equiv.sigmaEquivProd _ _)
  have hk : Nat.card (H ⧸ stabilizer H a₀) ≠ 0 := by
    have : Finite (H ⧸ stabilizer H a₀) :=
      Finite.of_equiv _ (orbitEquivQuotientStabilizer H a₀)
    exact Nat.card_pos.ne'
  have horb : Nat.card (orbitRel.Quotient H A) = Nat.card (orbitRel.Quotient H B) := by
    have h := (Nat.card_congr eA').symm.trans (hcard.trans (Nat.card_congr eB'))
    rw [Nat.card_prod, Nat.card_prod] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
  have : Finite (orbitRel.Quotient H A) := Finite.of_surjective qA Quotient.mk''_surjective
  have : Finite (orbitRel.Quotient H B) := Finite.of_surjective qB Quotient.mk''_surjective
  have ω := (Finite.card_eq.1 horb).some
  have hrep : ∀ a : A, ∃ h : H, h • (qA a).out = a := fun a =>
    Quotient.mk_out' (s₁ := orbitRel H A) a |>.elim fun g hg =>
      ⟨g⁻¹, by simp only at hg; simp [← hg, qA]⟩
  choose k hk using hrep
  let f : A → B := fun a => k a • (ω (qA a)).out
  have hsame : ∀ (g g' : H) (a : A) (b : B), g • a = g' • a → g • b = g' • b := by
    intro g g' a b h
    have : g'⁻¹ * g ∈ stabilizer H b := by
      rw [← hAB a b]
      simp [mem_stabilizer_iff, mul_smul, h]
    simpa [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] using this
  have hf : ∀ (h : H) (a : A), f (h • a) = h • f a := by
    intro h a
    have hq : qA (h • a) = qA a := Quotient.sound' ⟨h, rfl⟩
    simp only [f, hq, ← mul_smul]
    refine hsame _ _ (qA a).out _ ?_
    rw [mul_smul, hk, ← hq, hk]
  have hinj : Function.Injective f := by
    intro a a' haa'
    have hq : ω (qA a) = ω (qA a') := by
      rw [← Quotient.out_eq' (ω (qA a)), ← Quotient.out_eq' (ω (qA a'))]
      refine Quotient.sound' ⟨(k a)⁻¹ * k a', ?_⟩
      simp only [f] at haa'
      simp [mul_smul, ← haa']
    have hqq := ω.injective hq
    rw [← hk a, ← hk a', hqq]
    simp only [f, hqq] at haa'
    have hinv : ((k a')⁻¹ * k a) • (ω (qA a')).out = (ω (qA a')).out := by
      simp [mul_smul, haa']
    have : (k a')⁻¹ * k a ∈ stabilizer H (qA a').out := (hAB _ _).symm ▸ hinv
    simpa [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] using this
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩), hf⟩

/-- A bijection of a set that commutes with the group and lies over a given involution of the
types, when opposite fibres have the same size and their points a common stabiliser. -/
theorem exists_equivariant_pairing {G Φ T : Type*} [Group G] [MulAction G Φ] [MulAction G T]
    (τ : Φ → T) (hτ : ∀ (g : G) (x : Φ), τ (g • x) = g • τ x) (flip : T → T)
    (hflip : Function.Involutive flip) (hflipG : ∀ (g : G) (t : T), flip (g • t) = g • flip t)
    (hfin : ∀ t, {x | τ x = t}.Finite)
    (hcard : ∀ t, Nat.card {x // τ x = t} = Nat.card {x // τ x = flip t})
    (hstab : ∀ x y, τ y = τ x ∨ τ y = flip (τ x) → stabilizer G x = stabilizer G y) :
    ∃ F : Φ ≃ Φ, (∀ (g : G) (x : Φ), F (g • x) = g • F x) ∧ ∀ x, τ (F x) = flip (τ x) := by
  classical
  -- the bijection over one type, commuting with its stabiliser
  have hlocal : ∀ t : T, ∃ f : {x // τ x = t} ≃ {x // τ x = flip t},
      ∀ g : G, g • t = t → ∀ x y : {x // τ x = t}, g • x.1 = y.1 →
        g • (f x).1 = (f y).1 := by
    intro t
    let H := stabilizer G t
    let _ : MulAction H {x // τ x = t} :=
      { smul := fun h x => ⟨h.1 • x.1, by rw [hτ, x.2, h.2]⟩
        one_smul := fun x => Subtype.ext (one_smul G x.1)
        mul_smul := fun g h x => Subtype.ext (mul_smul g.1 h.1 x.1) }
    let _ : MulAction H {x // τ x = flip t} :=
      { smul := fun h x => ⟨h.1 • x.1, by rw [hτ, x.2, ← hflipG, h.2]⟩
        one_smul := fun x => Subtype.ext (one_smul G x.1)
        mul_smul := fun g h x => Subtype.ext (mul_smul g.1 h.1 x.1) }
    have : Finite {x // τ x = t} := (hfin t).to_subtype
    have : Finite {x // τ x = flip t} := (hfin _).to_subtype
    have hiff : ∀ (x y : Φ), τ y = τ x ∨ τ y = flip (τ x) →
        ∀ h : H, h.1 • x = x ↔ h.1 • y = y := fun x y hxy h => by
      have := SetLike.ext_iff.1 (hstab x y hxy) h.1
      simpa [mem_stabilizer_iff] using this
    obtain ⟨f, hf⟩ := exists_equivariant_equiv (H := H) (hcard t)
      (fun a a' => Subgroup.ext fun h => (Subtype.ext_iff (a1 := h • a) (a2 := a)).trans
        ((hiff a.1 a'.1 (Or.inl (a'.2.trans a.2.symm)) h).trans
          (Subtype.ext_iff (a1 := h • a') (a2 := a')).symm))
      (fun a b => Subgroup.ext fun h => (Subtype.ext_iff (a1 := h • a) (a2 := a)).trans
        ((hiff a.1 b.1 (Or.inr (by rw [b.2, a.2])) h).trans
          (Subtype.ext_iff (a1 := h • b) (a2 := b)).symm))
    refine ⟨f, fun g hg x y hxy => ?_⟩
    have hy : y = (⟨g, hg⟩ : H) • x := Subtype.ext hxy.symm
    rw [hy, hf]
    rfl
  choose f hf using hlocal
  have hrep : ∀ t : T, ∃ g : G, g • (Quotient.mk'' t : orbitRel.Quotient G T).out = t := fun t =>
    (Quotient.mk_out' (s₁ := orbitRel G T) t).elim fun g hg => ⟨g⁻¹, by simp [← hg]⟩
  choose k hk using hrep
  let r : T → T := fun t => (Quotient.mk'' t : orbitRel.Quotient G T).out
  have hback : ∀ x : Φ, τ ((k (τ x))⁻¹ • x) = r (τ x) := fun x => by
    rw [hτ, inv_smul_eq_iff]; exact (hk _).symm
  let F : Φ → Φ := fun x => k (τ x) • (f (r (τ x)) ⟨(k (τ x))⁻¹ • x, hback x⟩).1
  have hFτ : ∀ x, τ (F x) = flip (τ x) := fun x => by
    simp only [F]
    rw [hτ, (f _ _).2, ← hflipG, hk]
  have hFg : ∀ (g : G) (x : Φ), F (g • x) = g • F x := by
    intro g x
    have hr : r (τ (g • x)) = r (τ x) := by
      simp only [r, hτ]
      exact congrArg Quotient.out (Quotient.sound' (s₁ := orbitRel G T) ⟨g, rfl⟩)
    have key : ∀ (t : T) (ht : t = r (τ x)) (h : τ ((k (τ (g • x)))⁻¹ • g • x) = t),
        k (τ (g • x)) • (f t ⟨(k (τ (g • x)))⁻¹ • g • x, h⟩).1 = g • F x := by
      rintro t rfl h
      let d : G := (k (τ (g • x)))⁻¹ * g * k (τ x)
      have hd : d • r (τ x) = r (τ x) := by
        simp only [d, mul_smul, r, hk, inv_smul_eq_iff]
        rw [← hτ, show (Quotient.mk'' (τ x) : orbitRel.Quotient G T).out = r (τ (g • x)) from
          hr.symm]
        exact (hk _).symm
      rw [← hf _ d hd ⟨(k (τ x))⁻¹ • x, hback x⟩ _ (by simp [d, mul_smul])]
      simp [F, d, mul_smul]
    exact key _ hr (hback _)
  refine ⟨Equiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ?_⟩, hFg, hFτ⟩
  · have hτxy : τ x = τ y := hflip.injective (by rw [← hFτ, ← hFτ, hxy])
    have key : ∀ (t : T) (ht : t = τ y) (h : τ ((k t)⁻¹ • x) = r t),
        k t • (f (r t) ⟨(k t)⁻¹ • x, h⟩).1 = F y → x = y := by
      rintro t rfl h he
      simpa using (f _).injective (Subtype.ext (smul_left_cancel _ he))
    exact key _ hτxy (hback x) hxy
  · let t := flip (τ y)
    have hy : τ ((k t)⁻¹ • y) = flip (r t) := by
      rw [hτ, inv_smul_eq_iff, ← hflipG, hk]
      exact (hflip _).symm
    let z := (f (r t)).symm ⟨(k t)⁻¹ • y, hy⟩
    refine ⟨k t • z.1, ?_⟩
    have hz : τ (k t • z.1) = t := by rw [hτ, z.2]; exact hk t
    have key : ∀ (t' : T) (ht : t' = t) (h : τ ((k t')⁻¹ • k t • z.1) = r t'),
        k t' • (f (r t') ⟨(k t')⁻¹ • k t • z.1, h⟩).1 = y := by
      rintro t' rfl h
      simp [inv_smul_smul, z]
    exact key _ hz (hback _)

end CubeComplex.Agol
