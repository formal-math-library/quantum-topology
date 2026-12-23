/-
Tests for the line bundles of successive quotients.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.LineBundles
import Canon.AlgebraicGeometry.CautisKamnitzer.Loci
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LociExamples

/-!
# Tests for the line bundles `E_k`

They are invertible; on the flag `⟨e₁⟩ ⊂ ⟨e₁, e₂⟩` the classes of `e₁` and `e₂` are bases and are
moved with their weights; the quotients commute with change of the base; the equivariant
structure composes; `z` identifies the bundles above a
cap with those two steps lower, multiplying by the character of `z`.
-/

noncomputable section

namespace CautisKamnitzer.LineBundlesSanity

open Submodule Chain

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The quotients are invertible modules. -/
theorem lineQuotient_invertible (L : Chain A N n) (i : Fin n) :
    Module.Finite A (L.lineQuotient i) ∧ Module.Projective A (L.lineQuotient i) ∧
      ∀ q : PrimeSpectrum A, Module.rankAtStalk (L.lineQuotient i) q = 1 := by
  have := L.projective_member i
  have := L.projective_member (i + 1)
  obtain ⟨hf, hp, hr⟩ :=
    Submodule.projective_subquotient (L.member_mono (Nat.le_succ (i : ℕ)))
  refine ⟨hf, hp, fun q => ?_⟩
  have h0 : Module.rankAtStalk (L.lineQuotient i) q +
      Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.member (i + 1)) q =
        Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.member i) q := hr q
  have h1 := L.rankAtStalk_member (k := i) i.2.le q
  have h2 := L.rankAtStalk_member (k := i + 1) i.2 q
  omega

/-- Over `ℂ` no quotient vanishes. -/
theorem lineQuotient_nontrivial (L : Chain ℂ N n) (i : Fin n) : Nontrivial (L.lineQuotient i) := by
  obtain ⟨_, _, h⟩ := lineQuotient_invertible L i
  have h1 := h ⟨⊥, Ideal.isPrime_bot⟩
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  simp [Module.rankAtStalk_eq_zero_of_subsingleton] at h1

/-- The bundle commutes with change of the base: a map of rings sends the vectors of a member to
vectors of that member of the pulled back chain, and their classes span the quotient there. -/
theorem lineQuotient_map {B : Type} [CommRing B] (f : A →+* B) (L : Chain A N n) (i : Fin n) :
    (∀ v ∈ L.member (i + 1), f ∘ v ∈ (L.map f).member (i + 1)) ∧
      span B {c : (L.map f).lineQuotient i | ∃ v ∈ L.member (i + 1),
        ∃ h : f ∘ v ∈ (L.map f).member (i + 1), c = Submodule.Quotient.mk ⟨f ∘ v, h⟩} = ⊤ := by
  have hmem : ∀ v ∈ L.member (i + 1), f ∘ v ∈ (L.map f).member (i + 1) := fun v hv => by
    rw [member_map]
    exact comp_mem_coordMap hv
  refine ⟨hmem, eq_top_iff.2 fun c _ => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hx' := hx
  rw [member_map] at hx'
  induction hx' using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨v, hv, rfl⟩ := hx'
    exact subset_span ⟨v, hv, hx, rfl⟩
  | zero => exact zero_mem _
  | add x y hx₁ hy₁ ihx ihy =>
    exact add_mem (ihx ((member_map f L _).symm ▸ hx₁) mem_top)
      (ihy ((member_map f L _).symm ▸ hy₁) mem_top)
  | smul r x hx₁ ihx =>
    exact smul_mem _ r (ihx ((member_map f L _).symm ▸ hx₁) mem_top)

/-- The structure sends the class of a vector to that of its image. -/
theorem torusLineQuotientEquiv_mk (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (L : Chain A N n) (i : Fin n)
    (x : L.member (i + 1)) (y : (L.torusSMul d w t).member (i + 1))
    (h : (y : Fin 2 × Fin N → A) = fun p => ((t ^ torusWeight d w p : Aˣ) : A) * x.1 p) :
    torusLineQuotientEquiv d w t L i (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  refine (Submodule.Quotient.eq _).2 ?_
  show _ ∈ Submodule.comap _ _
  rw [mem_comap, map_sub]
  convert zero_mem ((L.torusSMul d w t).member i)
  rw [sub_eq_zero]
  exact h.symm

/-- A vector with one coordinate is multiplied by the power of that weight. -/
theorem torusLineQuotientEquiv_single (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (L : Chain A N n)
    (i : Fin n) (p : Fin 2 × Fin N) (hp : Pi.single p 1 ∈ L.member (i + 1))
    (hp' : Pi.single p 1 ∈ (L.torusSMul d w t).member (i + 1)) :
    torusLineQuotientEquiv d w t L i (Submodule.Quotient.mk ⟨Pi.single p 1, hp⟩) =
      ((t ^ torusWeight d w p : Aˣ) : A) • Submodule.Quotient.mk ⟨Pi.single p 1, hp'⟩ := by
  rw [← Submodule.Quotient.mk_smul]
  refine torusLineQuotientEquiv_mk d w t L i _ _ (funext fun q => ?_)
  show ((t ^ torusWeight d w p : Aˣ) : A) * (Pi.single p 1 : _ → A) q = _
  rcases eq_or_ne q p with rfl | h
  · rfl
  · simp [h]

/-- On the flag `⟨e₁⟩ ⊂ ⟨e₁, e₂⟩` the classes of `e₁` and `e₂` do not vanish. -/
theorem exists_flag_classes :
    ∃ (L : Chain ℂ 2 2) (h1 : Pi.single (0, 0) 1 ∈ L.member 1)
      (h2 : Pi.single (0, 1) 1 ∈ L.member 2),
      (Submodule.Quotient.mk ⟨_, h1⟩ : L.lineQuotient 0) ≠ 0 ∧
        (Submodule.Quotient.mk ⟨_, h2⟩ : L.lineQuotient 1) ≠ 0 := by
  obtain ⟨L, h1, h2⟩ := exists_chain_pair (u := Pi.single (0, 0) 1) (v := Pi.single (0, 1) 1)
    (linearIndependent_pair_of_coord (p := (0, 0)) (q := (0, 1)) (by simp) (by simp) (by simp))
    (shift_two_single_zero _) (by rw [shift_two_single_one]; exact subset_span rfl)
  refine ⟨L, h1.symm ▸ subset_span rfl, h2.symm ▸ subset_span (by simp), ?_, ?_⟩
  · rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    show ¬ (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) ∈ L.member 0
    rw [member_zero, mem_bot]
    simp
  · rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    show ¬ (Pi.single (0, 1) 1 : Fin 2 × Fin 2 → ℂ) ∈ L.member 1
    rw [h1, mem_span_singleton]
    rintro ⟨a, ha⟩
    simpa using congrFun ha (0, 1)

/-- The structure composes. -/
theorem torusLineQuotientEquiv_mul (d : ℤ) (w : Fin 2 → ℤ) (s t : Aˣ) (L : Chain A N n)
    (i : Fin n) (x : L.member (i + 1)) (y : ((L.torusSMul d w t).torusSMul d w s).member (i + 1))
    (h : (y : Fin 2 × Fin N → A) =
      fun p => (((s * t) ^ torusWeight d w p : Aˣ) : A) * x.1 p) :
    torusLineQuotientEquiv d w s (L.torusSMul d w t) i
        (torusLineQuotientEquiv d w t L i (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk y := by
  refine torusLineQuotientEquiv_mk d w s _ i ⟨_, mem_map_of_mem x.2⟩ _ (h.trans (funext fun p => ?_))
  show _ = ((s ^ torusWeight d w p : Aˣ) : A) *
    (((t ^ torusWeight d w p : Aˣ) : A) * (x : Fin 2 × Fin N → A) p)
  rw [mul_zpow, Units.val_mul, mul_assoc]

/-- Above a cap `z` is an isomorphism to the bundle two steps lower, of weight `d`. -/
theorem quotientEquiv_torusLineQuotientEquiv (d : ℤ) (w : Fin 2 → ℤ) (t : Aˣ) (i : Fin (n + 1))
    {M : Chain A N n} {L : Chain A N (n + 2)} (h : InCapCorrespondence i M L)
    (h' : InCapCorrespondence i (M.torusSMul d w t) (L.torusSMul d w t))
    (hN : n + 2 ≤ N) (k : Fin n) (hk : (i : ℕ) ≤ k) (x : L.lineQuotient ⟨k + 2, by omega⟩) :
    CapRel.quotientEquiv h' hN hk k.2
        (torusLineQuotientEquiv d w t L ⟨k + 2, by omega⟩ x) =
      ((t ^ d : Aˣ) : A) • torusLineQuotientEquiv d w t M k
        (CapRel.quotientEquiv h hN hk k.2 x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.eq _).2 ?_
  show _ ∈ Submodule.comap _ _
  rw [mem_comap, map_sub]
  convert zero_mem ((M.torusSMul d w t).member k)
  rw [sub_eq_zero]
  exact shift_scaleEquiv (isShiftCompatible_torusWeight d w t) v.1

end CautisKamnitzer.LineBundlesSanity

end
