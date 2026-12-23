import Canon.CharacterVariety.PSL2Variety
import Canon.CharacterVariety.Variety
import Canon.CharacterVariety.SignTwist.Sanity
import Canon.CharacterVariety.InvariantRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.AlgebraicGeometry.SpecOverPoints
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Lemmas.CharacterVariety.FreeCyclic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests for the `PSL₂(ℂ)`-character variety of a free group

The functions on the variety are the functions of the coordinate ring, and these are the regular
functions on the representations in `SL₂(ℂ)` that come from a function on the homomorphisms to
`PSL₂(ℂ)` invariant under conjugation by `PSL₂(ℂ)`: a representation and its sign twists have
the same image in `PSL₂(ℂ)`, two representations with the same image differ by a sign twist, and
for a free group every homomorphism to `PSL₂(ℂ)` lifts.  So a function on the variety has a
well-defined value at every homomorphism to `PSL₂(ℂ)`, the same at conjugate homomorphisms.  The
square of a trace and the product of the traces of `g`, `h` and `g * h` are functions on the
variety; the trace of a generator is not (the sign twists change it), nor the square of a matrix
entry (conjugation changes it), nor the complex conjugate of the square of a trace (it is not
regular).  The variety is affine and reduced, it receives the quotient map from the
`SL₂(ℂ)`-character variety, and a representation gives a `ℂ`-point that depends only on its
image in `PSL₂(ℂ)` up to conjugation.  Value: for the infinite cyclic group the variety is the
affine line, with coordinate the square of the trace of the image of the generator.
-/

namespace CharacterVariety.Psl2CharacterVarietySanity

open Matrix CharacterVariety.SignTwistSanity AlgebraicGeometry CategoryTheory
open signTwistAction (twist)

/-! ### Homomorphisms to `PSL₂(ℂ)` and their lifts, and the coordinate ring -/

/-- The matrix `-1` is central in `SL₂(ℂ)`. -/
theorem neg_one_mem_center :
    (-1 : SpecialLinearGroup (Fin 2) ℂ) ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  rw [mul_neg, neg_mul, mul_one, one_mul]

/-- A central element of `SL₂(ℂ)` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_center {z : SpecialLinearGroup (Fin 2) ℂ}
    (hz : z ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) : z = 1 ∨ z = -1 := by
  obtain ⟨r, hr, hrz⟩ := SpecialLinearGroup.mem_center_iff.1 hz
  rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
  rcases hr with rfl | rfl
  · left
    apply Subtype.ext
    rw [← hrz]
    simp
  · right
    apply Subtype.ext
    rw [← hrz]
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- No matrix of `SL₂(ℂ)` is its own opposite. -/
theorem neg_ne_self (A : SpecialLinearGroup (Fin 2) ℂ) : -A ≠ A := by
  intro h
  have h1 : (-A).1 = A.1 := congrArg Subtype.val h
  rw [SpecialLinearGroup.coe_neg] at h1
  have h2 : A.1 = 0 := by
    have h3 : A.1 + A.1 = 0 := by
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    have h4 : (2 : ℂ) • A.1 = 0 := by rw [two_smul]; exact h3
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h5 := A.2
  rw [h2, Matrix.det_zero] at h5
  exact zero_ne_one h5

/-- A representation and its sign twists have the same image in `PSL₂(ℂ)`. -/
theorem mk_comp_signTwist {π : Type*} [Group π] (u : π →* ℤˣ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp (twist u ρ) =
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ := by
  refine MonoidHom.ext fun g => ?_
  show (QuotientGroup.mk (twist u ρ g) :
    SpecialLinearGroup (Fin 2) ℂ ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) =
      QuotientGroup.mk (ρ g)
  rw [QuotientGroup.eq]
  rcases Int.units_eq_one_or (u g) with h | h
  · rw [signTwist_apply_of_eq_one u ρ h, inv_mul_cancel]
    exact Subgroup.one_mem _
  · rw [signTwist_apply_of_eq_neg_one u ρ h, inv_neg, neg_mul, inv_mul_cancel]
    exact neg_one_mem_center

/-- Two representations with the same image in `PSL₂(ℂ)` differ by a sign twist. -/
theorem exists_eq_signTwist_of_mk_comp_eq {π : Type*} [Group π]
    {ρ ρ' : π →* SpecialLinearGroup (Fin 2) ℂ}
    (h : (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ' =
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) :
    ∃ u : π →* ℤˣ, ρ' = twist u ρ := by
  classical
  have key : ∀ g, ρ' g = ρ g ∨ ρ' g = -ρ g := by
    intro g
    have h1 : (QuotientGroup.mk (ρ g) :
        SpecialLinearGroup (Fin 2) ℂ ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) =
          QuotientGroup.mk (ρ' g) := (DFunLike.congr_fun h g).symm
    rw [QuotientGroup.eq] at h1
    rcases eq_one_or_eq_neg_one_of_mem_center h1 with h2 | h2
    · left
      rw [inv_mul_eq_iff_eq_mul, mul_one] at h2
      exact h2
    · right
      rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at h2
      exact h2
  have hne : ∀ g, ρ' g = -ρ g → ¬ ρ' g = ρ g := fun g hg => by
    rw [hg]
    exact neg_ne_self _
  let u : π →* ℤˣ := MonoidHom.mk' (fun g => if ρ' g = ρ g then 1 else -1) (by
    intro g k
    rcases key g with hg | hg <;> rcases key k with hk | hk
    · rw [if_pos hg, if_pos hk, if_pos (show ρ' (g * k) = ρ (g * k) by
        rw [map_mul, map_mul, hg, hk]), mul_one]
    · rw [if_pos hg, if_neg (hne k hk), if_neg (hne (g * k) (by
        rw [map_mul, map_mul, hg, hk, mul_neg])), one_mul]
    · rw [if_neg (hne g hg), if_pos hk, if_neg (hne (g * k) (by
        rw [map_mul, map_mul, hg, hk, neg_mul])), mul_one]
    · rw [if_neg (hne g hg), if_neg (hne k hk), if_pos (show ρ' (g * k) = ρ (g * k) by
        rw [map_mul, map_mul, hg, hk, neg_mul_neg])]
      decide)
  refine ⟨u, MonoidHom.ext fun g => ?_⟩
  rcases key g with hg | hg
  · rw [signTwist_apply_of_eq_one u ρ (show u g = 1 from if_pos hg), hg]
  · rw [signTwist_apply_of_eq_neg_one u ρ (show u g = -1 from if_neg (hne g hg)), hg]

/-- As the group is free, every homomorphism to `PSL₂(ℂ)` lifts to `SL₂(ℂ)`. -/
theorem exists_mk_comp_eq {π : Type*} [Group π] [IsFreeGroup π]
    (r : π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ∃ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ = r := by
  have hs := QuotientGroup.mk'_surjective (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))
  refine ⟨IsFreeGroup.lift fun a => (hs (r (IsFreeGroup.of a))).choose, ?_⟩
  refine IsFreeGroup.ext_hom fun a => ?_
  rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
  exact (hs (r (IsFreeGroup.of a))).choose_spec

/-- The image in `PSL₂(ℂ)` of a conjugate of a representation is the conjugate of its image. -/
theorem mk_comp_conjRep {π : Type*} [Group π] (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp (conjRep A ρ) =
      (MulAut.conj (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) A)).toMonoidHom.comp
        ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) := by
  refine MonoidHom.ext fun g => ?_
  simp [conjRep_apply, MulAut.conj_apply]

/-- The link with the homomorphisms to `PSL₂(ℂ)`: the functions of the coordinate ring are the
regular functions on the representations in `SL₂(ℂ)` that are pulled back from a function on the
homomorphisms to `PSL₂(ℂ)` invariant under conjugation by `PSL₂(ℂ)`. -/
theorem mem_psl2InvariantRing_iff {π : Type*} [Group π] [IsFreeGroup π]
    (f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    f ∈ psl2InvariantRing π ↔ f ∈ coordinateRing π ∧
      ∃ F : (π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) → ℂ,
        (∀ (B : ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (r : π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ),
            F ((MulAut.conj B).toMonoidHom.comp r) = F r) ∧
        ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
          F ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) =
            f ρ := by
  constructor
  · intro hf
    have hF : ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
        f (exists_mk_comp_eq
          ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ)).choose =
          f ρ := by
      intro ρ
      obtain ⟨u, hu⟩ := exists_eq_signTwist_of_mk_comp_eq (exists_mk_comp_eq
        ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ)).choose_spec
      rw [hu, hf.2 u ρ]
    refine ⟨hf.1.1, fun r => f (exists_mk_comp_eq r).choose, fun B r => ?_, hF⟩
    obtain ⟨ρ, rfl⟩ := exists_mk_comp_eq r
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) B
    show f _ = f _
    rw [← mk_comp_conjRep, hF, hF, hf.1.2 A ρ]
  · rintro ⟨hreg, F, hF, hFf⟩
    refine ⟨⟨hreg, fun A ρ => ?_⟩, fun u ρ => ?_⟩
    · rw [← hFf, ← hFf, mk_comp_conjRep, hF]
    · rw [← hFf, ← hFf, mk_comp_signTwist]

/-! ### Functions in the coordinate ring and functions outside it -/

/-- The square of the trace of the image of an element is a function of the coordinate ring. -/
theorem trace_sq_mem_psl2InvariantRing {π : Type*} [Group π] (g : π) :
    (fun ρ : π →* SpecialLinearGroup (Fin 2) ℂ => Matrix.trace (ρ g).1 ^ 2) ∈
      psl2InvariantRing π := by
  refine ⟨pow_mem (trace_mem_invariantRing g) 2, fun u ρ => ?_⟩
  have h := character_signTwist u ρ g
  simp only [character] at h
  show Matrix.trace (twist u ρ g).1 ^ 2 = Matrix.trace (ρ g).1 ^ 2
  rw [h, mul_pow]
  rcases Int.units_eq_one_or (u g) with h1 | h1 <;> simp [h1]

/-- The product of the traces of the images of `g`, of `h` and of `g * h` is a function of the
coordinate ring, although none of the three factors is one in general. -/
theorem trace_mul_trace_mul_trace_mem_psl2InvariantRing {π : Type*} [Group π] (g h : π) :
    (fun ρ : π →* SpecialLinearGroup (Fin 2) ℂ =>
      Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1 * Matrix.trace (ρ (g * h)).1) ∈
        psl2InvariantRing π := by
  refine ⟨mul_mem (mul_mem (trace_mem_invariantRing g) (trace_mem_invariantRing h))
    (trace_mem_invariantRing (g * h)), fun u ρ => ?_⟩
  have h1 := character_signTwist u ρ g
  have h2 := character_signTwist u ρ h
  have h3 := character_signTwist u ρ (g * h)
  simp only [character] at h1 h2 h3
  show Matrix.trace (twist u ρ g).1 * Matrix.trace (twist u ρ h).1 *
    Matrix.trace (twist u ρ (g * h)).1 =
      Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1 * Matrix.trace (ρ (g * h)).1
  rw [h1, h2, h3, map_mul]
  rcases Int.units_eq_one_or (u g) with hg | hg <;>
    rcases Int.units_eq_one_or (u h) with hh | hh <;> simp [hg, hh]

/-- The trace of the image of the generator of the free group on one generator is not a function
of the coordinate ring: the sign twist by the homomorphism of sign `-1` at the generator changes
its value at the trivial representation from `2` to `-2`. -/
theorem trace_notMem_psl2InvariantRing :
    (fun ρ : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ =>
      Matrix.trace (ρ (FreeGroup.of ())).1) ∉ psl2InvariantRing (FreeGroup Unit) := by
  intro hf
  have h : Matrix.trace (twist (FreeGroup.lift fun _ : Unit => (-1 : ℤˣ))
      (1 : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ) (FreeGroup.of ())).1 =
      Matrix.trace ((1 : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ) (FreeGroup.of ())).1 :=
    hf.2 (FreeGroup.lift fun _ => (-1 : ℤˣ)) 1
  have h1 := character_signTwist (FreeGroup.lift fun _ : Unit => (-1 : ℤˣ))
    (1 : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ) (FreeGroup.of ())
  simp only [character] at h1
  rw [h1, FreeGroup.lift_apply_of] at h
  simp at h
  norm_num at h

/-- The square of the upper right entry of the image of the generator of the free group on one
generator is regular and unchanged by the sign twists, but it is not a function of the coordinate
ring: it takes the values `1` and `16` on two conjugate representations. -/
theorem entry_sq_notMem_psl2InvariantRing :
    (fun ρ : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ =>
      (ρ (FreeGroup.of ())).1 0 1 ^ 2) ∉ psl2InvariantRing (FreeGroup Unit) := by
  intro hf
  have h : ((conjRep (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))
      (FreeGroup.lift fun _ : Unit => sl2Upper (1 : ℂ))) (FreeGroup.of ())).1 0 1 ^ 2 =
      ((FreeGroup.lift fun _ : Unit => sl2Upper (1 : ℂ)) (FreeGroup.of ())).1 0 1 ^ 2 :=
    hf.1.2 (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num)) (FreeGroup.lift fun _ => sl2Upper 1)
  rw [conjRep_apply, FreeGroup.lift_apply_of, sl2Diag_mul_sl2Upper_mul_inv, coe_sl2Upper,
    coe_sl2Upper] at h
  simp at h
  norm_num at h

/-! ### The infinite cyclic group: the coordinate ring -/

open Polynomial in
/-- The coordinate ring for the infinite cyclic group is the polynomial ring in one variable,
the square of the trace of the image of the generator. -/
theorem exists_algEquiv_polynomial_int :
    ∃ e : Polynomial ℂ ≃ₐ[ℂ] psl2InvariantRing (Multiplicative ℤ),
      ∀ (p : Polynomial ℂ) (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ),
        (e p : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
          p.eval (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2) := by
  let t2 : psl2InvariantRing (Multiplicative ℤ) :=
    ⟨_, trace_sq_mem_psl2InvariantRing (Multiplicative.ofAdd (1 : ℤ))⟩
  have hφ : ∀ (p : Polynomial ℂ) (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ),
      (aeval t2 p : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        p.eval (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2) := by
    intro p ρ
    have h := aeval_algHom_apply
      ((Pi.evalAlgHom ℂ (fun _ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
        (psl2InvariantRing (Multiplicative ℤ)).val) t2 p
    rw [coe_aeval_eq_eval] at h
    exact h.symm
  have hrep : ∀ c : ℂ, ∃ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 = c := fun c =>
    ⟨zpowersHom _ (sl2Companion c), by
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, trace_sl2Companion]⟩
  have hinj : Function.Injective (aeval t2 : Polynomial ℂ →ₐ[ℂ] _) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    refine Polynomial.funext fun z => ?_
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by norm_num)
    obtain ⟨ρ, hρ⟩ := hrep c
    have h := hφ p ρ
    rw [hp, hρ, hc] at h
    rw [eval_zero, ← h]
    rfl
  have hsurj : Function.Surjective (aeval t2 : Polynomial ℂ →ₐ[ℂ] _) := by
    intro f
    obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ,
        ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
          (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
            q.eval (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1) := by
      refine ⟨Cyclic.polyEquiv.symm
        (characterCoordinateRingEquivInvariantRing.symm ⟨f.1, f.2.1⟩), fun ρ => ?_⟩
      have h1 := characterCoordinateRingEquivInvariantRing_apply
        (characterCoordinateRingEquivInvariantRing.symm ⟨f.1, f.2.1⟩) ρ
      rw [AlgEquiv.apply_symm_apply] at h1
      have h2 := Cyclic.polyEquiv_apply (Cyclic.polyEquiv.symm
        (characterCoordinateRingEquivInvariantRing.symm ⟨f.1, f.2.1⟩)) (characterMapB ρ)
      rw [AlgEquiv.apply_symm_apply] at h2
      exact h1.trans h2
    have heven : ∀ c : ℂ, q.eval (-c) = q.eval c := by
      intro c
      obtain ⟨ρ, hρ⟩ := hrep c
      have h := f.2.2 parity ρ
      have h1 := character_signTwist parity ρ (Multiplicative.ofAdd 1)
      simp only [character] at h1
      rw [parity_ofAdd_one] at h1
      rw [hq, hq, h1, hρ] at h
      simpa using h
    have hodd : ∀ n : ℕ, ¬ 2 ∣ n → q.coeff n = 0 := by
      intro n hn
      have hcomp : q.comp (C (-1) * X) = q := Polynomial.funext fun c => by
        rw [eval_comp, eval_mul, eval_C, eval_X, neg_one_mul, heven]
      have h := congrArg (fun r : Polynomial ℂ => r.coeff n) hcomp
      simp only [comp_C_mul_X_coeff] at h
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hn))] at h
      have h2 : (2 : ℂ) * q.coeff n = 0 := by linear_combination -h
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    have hexp : expand ℂ 2 (contract 2 q) = q := by
      ext n
      rw [coeff_expand (by norm_num), coeff_contract (by norm_num)]
      split_ifs with h
      · rw [Nat.div_mul_cancel h]
      · exact (hodd n h).symm
    refine ⟨contract 2 q, Subtype.ext (funext fun ρ => ?_)⟩
    rw [hφ, ← expand_eval, hexp, hq]
  exact ⟨AlgEquiv.ofBijective (aeval t2) ⟨hinj, hsurj⟩, hφ⟩

/-- The complex conjugate of the square of the trace of the image of the generator of the
infinite cyclic group is unchanged by conjugation and by the sign twists, but it is not regular:
it is not a function of the coordinate ring. -/
theorem conj_trace_sq_notMem_psl2InvariantRing :
    (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ =>
      (starRingEnd ℂ) (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2)) ∉
        psl2InvariantRing (Multiplicative ℤ) := by
  intro hf
  obtain ⟨e, he⟩ := exists_algEquiv_polynomial_int
  obtain ⟨p, hp⟩ := e.surjective ⟨_, hf⟩
  refine Polynomial.not_exists_eval_eq_conj ⟨p, fun z => ?_⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by norm_num)
  have h := he p (zpowersHom _ (sl2Companion c))
  rw [hp, zpowersHom_apply, toAdd_ofAdd, zpow_one, trace_sl2Companion, hc] at h
  rw [← h]
  show (starRingEnd ℂ) (Matrix.trace ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
    (sl2Companion c)) (Multiplicative.ofAdd 1)).1 ^ 2) = (starRingEnd ℂ) z
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, trace_sl2Companion, hc]

/-- The coordinate ring is a subring of the ring of the invariant regular functions, the
coordinate ring of the `SL₂(ℂ)`-character variety. -/
theorem psl2InvariantRing_le_invariantRing (π : Type*) [Group π] :
    psl2InvariantRing π ≤ invariantRing π :=
  fun _ hf => hf.1

/-! ### The variety and the functions on it -/

/-- The variety is an affine scheme. -/
theorem isAffine_left (π : Type) [Group π] [IsFreeGroup π] :
    IsAffine (psl2CharacterVariety π).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (psl2InvariantRing π))))

/-- The coordinate ring: the ring of functions on the whole variety is the ring of the
conjugation-invariant regular functions on the representations in `SL₂(ℂ)` that no sign twist
changes, and under this identification the functions pulled back from `Spec ℂ` are the
constants. -/
theorem exists_iso_global_sections (π : Type) [Group π] [IsFreeGroup π] :
    ∃ e : Γ((psl2CharacterVariety π).left, ⊤) ≅ CommRingCat.of (psl2InvariantRing π),
      (psl2CharacterVariety π).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (psl2InvariantRing π)) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- The variety is reduced. -/
theorem isReduced_left (π : Type) [Group π] [IsFreeGroup π] :
    IsReduced (psl2CharacterVariety π).left := by
  have : _root_.IsReduced (CommRingCat.of (psl2InvariantRing π)) :=
    isReduced_of_injective (psl2InvariantRing π).val Subtype.val_injective
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (psl2InvariantRing π))))

/-- The function on the variety given by a function of the coordinate ring takes the same
values. -/
theorem eval_inv {π : Type} [Group π] [IsFreeGroup π] (f : psl2InvariantRing π)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    psl2CharacterVariety.eval
      ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).inv f) ρ = f.1 ρ := by
  show ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).inv f)).1 ρ = f.1 ρ
  rw [Iso.inv_hom_id_apply]

/-- The functions on the variety, as functions on the representations in `SL₂(ℂ)`, are the
functions of the coordinate ring: the conjugation-invariant regular functions that no sign twist
changes. -/
theorem exists_eval_eq_iff {π : Type} [Group π] [IsFreeGroup π]
    (f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    (∃ s : Γ((psl2CharacterVariety π).left, ⊤), ∀ ρ, psl2CharacterVariety.eval s ρ = f ρ) ↔
      f ∈ psl2InvariantRing π := by
  constructor
  · rintro ⟨s, hs⟩
    have h : f = ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s).1 :=
      funext fun ρ => (hs ρ).symm
    rw [h]
    exact ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s).2
  · intro hf
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).inv ⟨f, hf⟩,
      fun ρ => eval_inv ⟨f, hf⟩ ρ⟩

/-- The link with the quotient of the homomorphisms to `PSL₂(ℂ)` by conjugation: the functions
on the variety are the regular functions on the representations in `SL₂(ℂ)` that are pulled back
from a function on the homomorphisms to `PSL₂(ℂ)` invariant under conjugation by `PSL₂(ℂ)`. -/
theorem exists_eval_eq_iff_exists_factor {π : Type} [Group π] [IsFreeGroup π]
    (f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    (∃ s : Γ((psl2CharacterVariety π).left, ⊤), ∀ ρ, psl2CharacterVariety.eval s ρ = f ρ) ↔
      f ∈ coordinateRing π ∧
        ∃ F : (π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) → ℂ,
          (∀ (B : ProjectiveSpecialLinearGroup (Fin 2) ℂ)
            (r : π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ),
              F ((MulAut.conj B).toMonoidHom.comp r) = F r) ∧
          ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
            F ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) =
              f ρ :=
  (exists_eval_eq_iff f).trans (mem_psl2InvariantRing_iff f)

/-- A function on the variety takes the same value at a representation and at its sign
twists. -/
theorem eval_signTwist {π : Type} [Group π] [IsFreeGroup π]
    (s : Γ((psl2CharacterVariety π).left, ⊤)) (u : π →* ℤˣ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    psl2CharacterVariety.eval s (twist u ρ) = psl2CharacterVariety.eval s ρ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s).2.2 u ρ

/-- A function on the variety takes the same value at conjugate representations. -/
theorem eval_conjRep {π : Type} [Group π] [IsFreeGroup π]
    (s : Γ((psl2CharacterVariety π).left, ⊤)) (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    psl2CharacterVariety.eval s (conjRep A ρ) = psl2CharacterVariety.eval s ρ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s).2.1.2 A ρ

/-- As the group is free, every homomorphism to `PSL₂(ℂ)` lifts to `SL₂(ℂ)`, and a function on
the variety takes the same value at all the lifts: it has a well-defined value at every
homomorphism to `PSL₂(ℂ)`. -/
theorem existsUnique_eval_factor {π : Type} [Group π] [IsFreeGroup π]
    (s : Γ((psl2CharacterVariety π).left, ⊤)) :
    ∃! F : (π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) → ℂ,
      ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
        F ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) =
          psl2CharacterVariety.eval s ρ := by
  obtain ⟨-, F, -, hF⟩ := (exists_eval_eq_iff_exists_factor
    (fun ρ => psl2CharacterVariety.eval s ρ)).1 ⟨s, fun _ => rfl⟩
  refine ⟨F, hF, fun F' hF' => funext fun r => ?_⟩
  obtain ⟨ρ, rfl⟩ := exists_mk_comp_eq r
  rw [hF, hF']

/-- The values of a function on the variety at the homomorphisms to `PSL₂(ℂ)` are the same at
conjugate homomorphisms. -/
theorem eval_factor_conj {π : Type} [Group π] [IsFreeGroup π]
    (s : Γ((psl2CharacterVariety π).left, ⊤))
    {F : (π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hF : ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
      F ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) =
        psl2CharacterVariety.eval s ρ)
    (B : ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (r : π →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    F ((MulAut.conj B).toMonoidHom.comp r) = F r := by
  obtain ⟨ρ, rfl⟩ := exists_mk_comp_eq r
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)) B
  rw [← mk_comp_conjRep, hF, hF, eval_conjRep]

/-- Example: the square of the trace of the image of an element is a function on the
variety. -/
theorem exists_eval_eq_trace_sq {π : Type} [Group π] [IsFreeGroup π] (g : π) :
    ∃ s : Γ((psl2CharacterVariety π).left, ⊤), ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
      psl2CharacterVariety.eval s ρ = Matrix.trace (ρ g).1 ^ 2 :=
  (exists_eval_eq_iff _).2 (trace_sq_mem_psl2InvariantRing g)

/-- Example: the product of the traces of the images of `g`, of `h` and of `g * h` is a function
on the variety. -/
theorem exists_eval_eq_trace_mul_trace_mul_trace {π : Type} [Group π] [IsFreeGroup π]
    (g h : π) :
    ∃ s : Γ((psl2CharacterVariety π).left, ⊤), ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
      psl2CharacterVariety.eval s ρ =
        Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1 * Matrix.trace (ρ (g * h)).1 :=
  (exists_eval_eq_iff _).2 (trace_mul_trace_mul_trace_mem_psl2InvariantRing g h)

/-- Non-example: for the free group on one generator, the trace of the image of the generator,
a function on the `SL₂(ℂ)`-character variety, is not a function on the `PSL₂(ℂ)`-character
variety: the sign twist by the homomorphism of sign `-1` at the generator changes its value at
the trivial representation from `2` to `-2`. -/
theorem not_exists_eval_eq_trace :
    ¬ ∃ s : Γ((psl2CharacterVariety (FreeGroup Unit)).left, ⊤),
      ∀ ρ : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ,
        psl2CharacterVariety.eval s ρ = Matrix.trace (ρ (FreeGroup.of ())).1 :=
  fun h => trace_notMem_psl2InvariantRing ((exists_eval_eq_iff _).1 h)

/-- Non-example: for the free group on one generator, the square of the upper right entry of the
image of the generator, a regular function on the homomorphisms to `PSL₂(ℂ)`, is not a function
on the variety: it takes the values `1` and `16` at two conjugate representations. -/
theorem not_exists_eval_eq_entry_sq :
    ¬ ∃ s : Γ((psl2CharacterVariety (FreeGroup Unit)).left, ⊤),
      ∀ ρ : FreeGroup Unit →* SpecialLinearGroup (Fin 2) ℂ,
        psl2CharacterVariety.eval s ρ = (ρ (FreeGroup.of ())).1 0 1 ^ 2 :=
  fun h => entry_sq_notMem_psl2InvariantRing ((exists_eval_eq_iff _).1 h)

attribute [local instance] isFreeGroup_multiplicative_int

/-- Non-example: for the infinite cyclic group, the complex conjugate of the square of the trace
of the image of the generator is unchanged by conjugation and by the sign twists, but it is not
regular, and it is not a function on the variety. -/
theorem not_exists_eval_eq_conj_trace_sq :
    ¬ ∃ s : Γ((psl2CharacterVariety (Multiplicative ℤ)).left, ⊤),
      ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
        psl2CharacterVariety.eval s ρ =
          (starRingEnd ℂ) (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2) :=
  fun h => conj_trace_sq_notMem_psl2InvariantRing ((exists_eval_eq_iff _).1 h)

/-! ### Points -/

/-- The `ℂ`-point of the variety given by a representation in `SL₂(ℂ)`: the section of the
structure morphism that evaluates the functions of the coordinate ring at it. -/
noncomputable def point {π : Type} [Group π] [IsFreeGroup π]
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ psl2CharacterVariety π :=
  SpecOver.sectionEquiv.symm
    ((Pi.evalAlgHom ℂ (fun _ : π →* SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
      (psl2InvariantRing π).val)

/-- Two representations give the same point exactly when no function on the variety separates
them. -/
theorem point_eq_iff {π : Type} [Group π] [IsFreeGroup π]
    (ρ η : π →* SpecialLinearGroup (Fin 2) ℂ) :
    point ρ = point η ↔ ∀ s : Γ((psl2CharacterVariety π).left, ⊤),
      psl2CharacterVariety.eval s ρ = psl2CharacterVariety.eval s η := by
  refine (SpecOver.sectionEquiv.symm.apply_eq_iff_eq (x := _) (y := _)).trans ⟨fun h s => ?_,
    fun h => AlgHom.ext fun f => ?_⟩
  · exact DFunLike.congr_fun h ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s)
  · have h1 := h ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).inv f)
    rw [eval_inv, eval_inv] at h1
    exact h1

/-- A sign twist of a representation gives the same point. -/
theorem point_signTwist {π : Type} [Group π] [IsFreeGroup π] (u : π →* ℤˣ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) : point (twist u ρ) = point ρ :=
  (point_eq_iff _ _).2 fun s => eval_signTwist s u ρ

/-- A conjugate of a representation gives the same point. -/
theorem point_conjRep {π : Type} [Group π] [IsFreeGroup π] (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) : point (conjRep A ρ) = point ρ :=
  (point_eq_iff _ _).2 fun s => eval_conjRep s A ρ

/-- The point of a representation depends only on its image in `PSL₂(ℂ)`: the points of the
variety are attached to the homomorphisms to `PSL₂(ℂ)`. -/
theorem point_eq_of_mk_comp_eq {π : Type} [Group π] [IsFreeGroup π]
    {ρ η : π →* SpecialLinearGroup (Fin 2) ℂ}
    (h : (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ =
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp η) :
    point ρ = point η := by
  obtain ⟨u, rfl⟩ := exists_eq_signTwist_of_mk_comp_eq h
  exact point_signTwist u η

/-- Two representations whose traces at some element have different squares give different
points. -/
theorem point_ne_of_trace_sq_ne {π : Type} [Group π] [IsFreeGroup π]
    {ρ η : π →* SpecialLinearGroup (Fin 2) ℂ} (g : π)
    (h : Matrix.trace (ρ g).1 ^ 2 ≠ Matrix.trace (η g).1 ^ 2) : point ρ ≠ point η := by
  intro h1
  obtain ⟨s, hs⟩ := exists_eval_eq_trace_sq g
  exact h (by rw [← hs, ← hs, (point_eq_iff ρ η).1 h1 s])

/-- The quotient map: the inclusion of the coordinate rings gives a morphism over `ℂ` from the
`SL₂(ℂ)`-character variety to the `PSL₂(ℂ)`-character variety, which sends the point of the
former given by a representation to the point of the latter given by it. -/
theorem exists_hom_sl2CharacterVariety_comp_eq_point (π : Type) [Group π] [IsFreeGroup π] :
    ∃ f : sl2CharacterVariety π ⟶ psl2CharacterVariety π,
      ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
        SpecOver.sectionEquiv.symm
          ((Pi.evalAlgHom ℂ (fun _ : π →* SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
            (invariantRing π).val) ≫ f = point ρ :=
  ⟨SpecOver.homOfAlgHom (Subalgebra.inclusion (psl2InvariantRing_le_invariantRing π)),
    fun _ => SpecOver.sectionEquiv_symm_comp_homOfAlgHom _ _⟩

/-! ### The infinite cyclic group: the affine line -/

/-- Value: for the infinite cyclic group, every function on the variety is a polynomial in the
square of the trace of the image of the generator, for exactly one polynomial. -/
theorem existsUnique_polynomial_eval_int
    (s : Γ((psl2CharacterVariety (Multiplicative ℤ)).left, ⊤)) :
    ∃! p : Polynomial ℂ, ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      psl2CharacterVariety.eval s ρ =
        p.eval (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2) := by
  obtain ⟨e, he⟩ := exists_algEquiv_polynomial_int
  refine ⟨e.symm ((Scheme.ΓSpecIso
    (CommRingCat.of (psl2InvariantRing (Multiplicative ℤ)))).hom s), fun ρ => ?_, fun p hp => ?_⟩
  · rw [← he, AlgEquiv.apply_symm_apply]
    rfl
  · rw [AlgEquiv.eq_symm_apply]
    exact Subtype.ext (funext fun ρ => (he p ρ).trans (hp ρ).symm)

/-- Value: for the infinite cyclic group, every polynomial in the square of the trace of the
image of the generator is a function on the variety. -/
theorem exists_eval_eq_polynomial_int (p : Polynomial ℂ) :
    ∃ s : Γ((psl2CharacterVariety (Multiplicative ℤ)).left, ⊤),
      ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
        psl2CharacterVariety.eval s ρ =
          p.eval (Matrix.trace (ρ (Multiplicative.ofAdd 1)).1 ^ 2) := by
  obtain ⟨e, he⟩ := exists_algEquiv_polynomial_int
  exact ⟨(Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing (Multiplicative ℤ)))).inv (e p),
    fun ρ => (eval_inv (e p) ρ).trans (he p ρ)⟩

/-- The `PSL₂(ℂ)`-character variety of the infinite cyclic group is the affine line over `ℂ`,
with coordinate the square of the trace of the image of a generator. -/
theorem nonempty_iso_affineLine_int :
    Nonempty (psl2CharacterVariety (Multiplicative ℤ) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) := by
  obtain ⟨e, -⟩ := exists_algEquiv_polynomial_int
  exact ⟨SpecOver.isoOfAlgEquiv e.symm⟩

end CharacterVariety.Psl2CharacterVarietySanity
