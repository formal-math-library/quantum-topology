/-
Signatures on eigenspaces from rational weights.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenIdempotent
import Canon.Lemmas.CassonGordon.Signature.Weighted
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Signatures on eigenspaces from rational weights

Let a finite group embedded in the circle act by isometries of a real symmetric form `B`.  For
each power of the embedding there is a rational even unit weight which is negative on the
idempotent of that power and positive on the others.  So a relation between the signatures of
forms with all rational even unit weights holds on every eigenspace.

## Main definitions

* `LinearMap.BilinForm.eigenPart ρ χ j`: the real eigenspace of `χ ^ j` and `χ ^ (-j)`.

## Main results

* `LinearMap.BilinForm.exists_weight_eigenPart`: the rational weight of a power, with its
  circulant signature.
-/

open Finset Module MonoidAlgebra QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G]

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {ρ : Representation ℝ G V}

/-- An even weight is self-adjoint. -/
theorem apply_asAlgebraHom_real (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℝ[G]}
    (hw : w.mapDomain (·⁻¹) = w) (x y : V) :
    B x (ρ.asAlgebraHom w y) = B (ρ.asAlgebraHom w x) y := by
  suffices h : ∀ v : ℝ[G],
      B x (ρ.asAlgebraHom v y) = B (ρ.asAlgebraHom (v.mapDomain (·⁻¹)) x) y by rw [h w, hw]
  intro v
  induction v using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ρ.asAlgebraHom_single_one,
      ρ.asAlgebraHom_single_one, ← hρ g⁻¹ x (ρ g y), ρ.inv_self_apply]
  | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
  | smul r a ha => simp [MonoidAlgebra.mapDomain_smul, ha]

/-- A positive or negative multiple of a form keeps or reverses the signature. -/
theorem signatureOn_eq_sign_mul [FiniteDimensional ℝ V] {B' : LinearMap.BilinForm ℝ V}
    {A : Submodule ℝ V} {c : ℝ} (hc : c ≠ 0) (h : ∀ x ∈ A, B' x x = c * B x x) :
    B'.signatureOn A = ((SignType.sign c : SignType) : ℤ) * B.signatureOn A := by
  have key : ∀ (B₀ : LinearMap.BilinForm ℝ V) (d : ℝ), 0 < d →
      (∀ x ∈ A, B' x x = d * B₀ x x) → B'.signatureOn A = B₀.signatureOn A := by
    intro B₀ d hd hd'
    have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    refine signatureOn_eq_of_pullback B' B₀ (p := A.subtype)
      (p' := Real.sqrt d • A.subtype) A.range_subtype ?_ fun x => ?_
    · rw [LinearMap.range_smul _ _ hs, A.range_subtype]
    · simp only [LinearMap.smul_apply, Submodule.coe_subtype, map_smul, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt hd.le, hd' x x.2]
  rcases hc.lt_or_gt with hneg | hpos
  · rw [key (-B) (-c) (neg_pos.2 hneg) fun x hx => by simpa using h x hx, signatureOn_neg,
      sign_neg hneg]
    simp
  · rw [key B c hpos h, sign_pos hpos]
    simp

/-- A positive definite form has the dimension as its signature. -/
theorem signatureOn_eq_finrank [FiniteDimensional ℝ V] (hB : B.IsSymm) {A : Submodule ℝ V}
    (h : ∀ x ∈ A, x ≠ 0 → 0 < B x x) : B.signatureOn A = (finrank ℝ A : ℤ) := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 (⟨fun x y => hB.eq (x : V) y⟩ : (B.restrict A).IsSymm))
  rw [signatureOn_eq_sum_sign B hB e (fun i j hij => he hij) fun x => ⟨e.repr x, e.sum_repr x⟩]
  have hone : ∀ i, ((SignType.sign (B (e i : V) (e i)) : SignType) : ℤ) = 1 := fun i => by
    rw [sign_pos (h _ (e i).2 fun h0 => e.ne_zero i (Subtype.ext h0))]
    rfl
  simp [hone]

variable [Fintype G] (χ : G →* Circle)

/-- The real eigenspace of the characters `χ ^ j` and `χ ^ (-j)`. -/
def eigenPart (ρ : Representation ℝ G V) (j : ℕ) : Submodule ℝ V :=
  LinearMap.range (ρ.asAlgebraHom (eigenIdempotent χ j))

/-- The idempotents of all powers of the embedding, without repetition. -/
def eigenIdempotents : Finset ℝ[G] :=
  ((Set.finite_Iio (Fintype.card G)).image (eigenIdempotent χ)).toFinset

/-- A member of the idempotents is that of some power. -/
theorem exists_eigenIdempotent_eq {P : ℝ[G]} (hP : P ∈ eigenIdempotents χ) :
    ∃ i, i < Fintype.card G ∧ eigenIdempotent χ i = P := by
  obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hP
  exact ⟨i, hi, rfl⟩

/-- The idempotent of a power below the order is a member. -/
theorem eigenIdempotent_mem {j : ℕ} (hj : j < Fintype.card G) :
    eigenIdempotent χ j ∈ eigenIdempotents χ :=
  (Set.Finite.mem_toFinset _).2 (Set.mem_image_of_mem (eigenIdempotent χ) (Set.mem_Iio.2 hj))

/-- The multiplicity depends only on the idempotent. -/
theorem eigenMultiplicity_congr {i j : ℕ} (h : eigenIdempotent χ i = eigenIdempotent χ j) :
    eigenMultiplicity χ i = eigenMultiplicity χ j := by
  have h1 := congrArg (fun w : ℝ[G] => w.coeff 1) h
  simpa [coeff_eigenIdempotent, Fintype.card_ne_zero] using h1

/-- The Fourier value depends only on the idempotent. -/
theorem fourierValue_congr {w : ℝ[G]} (hw : w.mapDomain (·⁻¹) = w) {i j : ℕ}
    (h : eigenIdempotent χ i = eigenIdempotent χ j) : fourierValue χ w i = fourierValue χ w j := by
  refine smul_left_injective ℝ (eigenIdempotent_ne_zero χ j) ?_
  show fourierValue χ w i • eigenIdempotent χ j = fourierValue χ w j • eigenIdempotent χ j
  rw [← mul_eigenIdempotent χ hw j, ← h, mul_eigenIdempotent χ hw i]

/-- The signature of a weighted form is the sum over the idempotents of the signatures on their
eigenspaces, each with the sign of the Fourier value. -/
theorem signatureOn_weighted_eq_sum [FiniteDimensional ℝ V] (hχ : Function.Injective χ)
    (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℝ[G]}
    (hw : w.mapDomain (·⁻¹) = w) (s : ℝ[G] → ℤ)
    (hs : ∀ i, s (eigenIdempotent χ i) = ((SignType.sign (fourierValue χ w i) : SignType) : ℤ)) :
    signatureOn (B.compl₂ (ρ.asAlgebraHom w)) ⊤ =
      ∑ P ∈ eigenIdempotents χ, s P * B.signatureOn (LinearMap.range (ρ.asAlgebraHom P)) := by
  classical
  set S := eigenIdempotents χ
  have hS : ∀ P ∈ S, ∃ i, eigenIdempotent χ i = P := fun P hP => by
    obtain ⟨i, -, rfl⟩ := exists_eigenIdempotent_eq χ hP
    exact ⟨i, rfl⟩
  set Bw : LinearMap.BilinForm ℝ V := B.compl₂ (ρ.asAlgebraHom w)
  have hBw : Bw.IsSymm := ⟨fun x y => by
    show B x (ρ.asAlgebraHom w y) = B y (ρ.asAlgebraHom w x)
    rw [apply_asAlgebraHom_real hρ hw, hB.eq]⟩
  -- the decomposition of a form which commutes with the group
  have split : ∀ T ⊆ S, Bw.signatureOn (T.sup fun P => LinearMap.range (ρ.asAlgebraHom P)) =
      ∑ P ∈ T, Bw.signatureOn (LinearMap.range (ρ.asAlgebraHom P)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => rw [Finset.sup_empty, sum_empty, signatureOn_bot]
    | insert P T hP ih =>
      rw [Finset.sup_insert, sum_insert hP, ← ih ((subset_insert P T).trans hT),
        signatureOn_sup hBw]
      rintro _ ⟨x, rfl⟩ y hy
      obtain ⟨i, rfl⟩ := hS P (hT (mem_insert_self P T))
      suffices hle : (T.sup fun P => LinearMap.range (ρ.asAlgebraHom P)) ≤
          LinearMap.ker (Bw (ρ.asAlgebraHom (eigenIdempotent χ i) x)) from hle hy
      refine Finset.sup_le fun Q hQ => ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨k, rfl⟩ := hS Q (hT (mem_insert_of_mem hQ))
      show B (ρ.asAlgebraHom (eigenIdempotent χ i) x)
        (ρ.asAlgebraHom w (ρ.asAlgebraHom (eigenIdempotent χ k) z)) = 0
      rw [← apply_asAlgebraHom_real hρ (mapDomain_inv_eigenIdempotent χ i),
        ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        show eigenIdempotent χ i * w * eigenIdempotent χ k =
          w * (eigenIdempotent χ i * eigenIdempotent χ k) by ring,
        eigenIdempotent_mul_of_ne χ (fun e => hP (e.symm ▸ hQ)), mul_zero, map_zero,
        LinearMap.zero_apply, map_zero]
  have htop : (S.sup fun P => LinearMap.range (ρ.asAlgebraHom P)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = ∑ P ∈ S, ρ.asAlgebraHom P x := by
      rw [← LinearMap.sum_apply, ← map_sum, show ∑ P ∈ S, P = 1 from
        sum_image_eigenIdempotent χ hχ, map_one, Module.End.one_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun P hP =>
      Finset.le_sup (f := fun P => LinearMap.range (ρ.asAlgebraHom P)) hP ⟨x, rfl⟩
  rw [← htop, split S subset_rfl]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨i, rfl⟩ := hS P hP
  have hval : ∀ x ∈ LinearMap.range (ρ.asAlgebraHom (eigenIdempotent χ i)),
      Bw x x = fourierValue χ w i * B x x := by
    rintro _ ⟨z, rfl⟩
    show B _ (ρ.asAlgebraHom w (ρ.asAlgebraHom (eigenIdempotent χ i) z)) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_eigenIdempotent χ hw, map_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [hs]
  by_cases hc : fourierValue χ w i = 0
  · simp only [hc, zero_mul] at hval
    rw [hc, sign_zero, SignType.coe_zero, zero_mul]
    refine (signatureOn_eq_of_pullback Bw (0 : LinearMap.BilinForm ℝ V)
      (p := (LinearMap.range (ρ.asAlgebraHom (eigenIdempotent χ i))).subtype) (p' := 0)
      (Submodule.range_subtype _) LinearMap.range_zero fun x => ?_).trans (signatureOn_bot _)
    simpa using hval x x.2
  · exact signatureOn_eq_sign_mul (B := B) hc hval

/-- A weight which is negative on one idempotent and positive on the others subtracts twice the
signature on that eigenspace. -/
theorem signatureOn_weighted_eq_sub [FiniteDimensional ℝ V] (hχ : Function.Injective χ)
    (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {w : ℝ[G]}
    (hw : w.mapDomain (·⁻¹) = w) {j : ℕ} (hj : j < Fintype.card G)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j → fourierValue χ w i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j → 0 < fourierValue χ w i) :
    signatureOn (B.compl₂ (ρ.asAlgebraHom w)) ⊤ =
      B.signatureOn ⊤ - 2 * B.signatureOn (eigenPart χ ρ j) := by
  classical
  have hjS := eigenIdempotent_mem χ hj
  have hone : B.compl₂ (ρ.asAlgebraHom 1) = B := by
    ext x y
    simp
  have h1 := signatureOn_weighted_eq_sum χ hχ hB hρ (w := 1) (by simp [MonoidAlgebra.one_def])
    (fun _ => 1) fun i => by
      have hval : fourierValue χ (1 : ℝ[G]) i = 1 := by
        refine smul_left_injective ℝ (eigenIdempotent_ne_zero χ i) ?_
        show fourierValue χ (1 : ℝ[G]) i • eigenIdempotent χ i = (1 : ℝ) • eigenIdempotent χ i
        rw [← mul_eigenIdempotent χ (by simp [MonoidAlgebra.one_def]), one_mul, one_smul]
      rw [hval, sign_one]
      rfl
  rw [hone] at h1
  rw [signatureOn_weighted_eq_sum χ hχ hB hρ hw
      (fun P => if P = eigenIdempotent χ j then -1 else 1) fun i => ?_, h1,
    ← Finset.add_sum_erase _ _ hjS, ← Finset.add_sum_erase _ (fun P => (1 : ℤ) *
      B.signatureOn (LinearMap.range (ρ.asAlgebraHom P))) hjS,
    if_pos rfl, Finset.sum_congr rfl fun P hP => by rw [if_neg (Finset.ne_of_mem_erase hP)],
    eigenPart]
  · ring
  · split_ifs with he
    · rw [sign_neg (hneg i he)]; rfl
    · rw [sign_pos (hpos i he)]; rfl

/-- A rational weight with the signs of one reflection. -/
theorem exists_rat_weight (hχ : Function.Injective χ) {j : ℕ} :
    ∃ q : ℚ[G], IsUnit q ∧ q.mapDomain (·⁻¹) = q ∧
      (∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
        fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q) i < 0) ∧
      ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
        0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q) i := by
  classical
  set w₀ : ℝ[G] := 1 - (2 : ℝ) • eigenIdempotent χ j
  set ε : ℝ := 1 / (2 * Fintype.card G)
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hε : 0 < ε := by positivity
  choose r hr1 hr2 using fun g => exists_rat_btwn (sub_lt_self (w₀.coeff g) hε)
  set q : ℚ[G] := ∑ g, MonoidAlgebra.single g ((r g + r g⁻¹) / 2)
  have hq : ∀ g, q.coeff g = (r g + r g⁻¹) / 2 := fun g => by
    simp [q, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hqe : q.mapDomain (·⁻¹) = q := by
    ext g
    show Finsupp.mapDomain (·⁻¹) q.coeff g = _
    conv_lhs => rw [← inv_inv g]
    rw [Finsupp.mapDomain_apply inv_injective, hq, hq, inv_inv, add_comm]
  set qR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q
  have hqR : ∀ g, qR.coeff g = ((r g : ℝ) + r g⁻¹) / 2 := fun g => by
    simp [qR, hq]
  have hqRe : qR.mapDomain (·⁻¹) = qR := by
    ext g
    show Finsupp.mapDomain (·⁻¹) qR.coeff g = _
    conv_lhs => rw [← inv_inv g]
    rw [Finsupp.mapDomain_apply inv_injective, hqR, hqR, inv_inv, add_comm]
  have heven : ∀ g, w₀.coeff g⁻¹ = w₀.coeff g := fun g => by
    have h1 : (eigenIdempotent χ j).coeff g⁻¹ = (eigenIdempotent χ j).coeff g := by
      rw [coeff_eigenIdempotent, coeff_eigenIdempotent, pow_inv_eq_conj, Complex.conj_re]
    simp [w₀, h1, MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm (a := (1 : G))]
  have hclose : ∀ i, |fourierValue χ qR i - fourierValue χ w₀ i| ≤ 1 / 2 := fun i => by
    rw [fourierValue, fourierValue, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ ε fun g _ => ?_).trans ?_)
    · rw [← sub_mul, abs_mul]
      refine (mul_le_mul ?_ ?_ (abs_nonneg _) hε.le).trans (mul_one ε).le
      · have h1 := hr1 g
        have h2 := hr2 g
        have h3 := hr1 g⁻¹
        have h4 := hr2 g⁻¹
        rw [heven] at h3 h4
        rw [hqR, abs_le]
        constructor <;> linarith
      · refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_pow, Circle.norm_coe, one_pow]
    · rw [card_univ, nsmul_eq_mul]
      simp only [ε]
      field_simp
      exact le_rfl
  have hval : ∀ i, fourierValue χ w₀ i =
      if eigenIdempotent χ i = eigenIdempotent χ j then -1 else 1 := fun i => by
    have hev : w₀.mapDomain (·⁻¹) = w₀ := by
      ext g
      show Finsupp.mapDomain (·⁻¹) w₀.coeff g = _
      conv_lhs => rw [← inv_inv g]
      rw [Finsupp.mapDomain_apply inv_injective, heven]
    have h := mul_eigenIdempotent χ hev i
    refine smul_left_injective ℝ (eigenIdempotent_ne_zero χ i) (h.symm.trans ?_)
    simp only [w₀, sub_mul, one_mul, smul_mul_assoc]
    split_ifs with he
    · rw [← he, eigenIdempotent_mul_self]
      module
    · rw [eigenIdempotent_mul_of_ne χ (Ne.symm he), smul_zero, sub_zero, one_smul]
  have hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j → fourierValue χ qR i < 0 :=
    fun i he => by
      have h := abs_le.1 (hclose i)
      rw [hval, if_pos he] at h
      linarith
  have hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j → 0 < fourierValue χ qR i :=
    fun i he => by
      have h := abs_le.1 (hclose i)
      rw [hval, if_neg he] at h
      linarith
  refine ⟨q, ?_, hqe, hneg, hpos⟩
  -- multiplication by `q` is injective, so bijective
  have hinj : Function.Injective (LinearMap.mulLeft ℚ q) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : qR * MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) x = 0 := by
      rw [← map_mul, show q * x = 0 from hx, map_zero]
    have h0 : MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) x = 0 := by
      rw [← one_mul (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) x),
        ← sum_image_eigenIdempotent χ hχ, sum_mul]
      refine sum_eq_zero fun P hP => ?_
      obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hP
      have hne : fourierValue χ qR i ≠ 0 := by
        by_cases he : eigenIdempotent χ i = eigenIdempotent χ j
        · exact (hneg i he).ne
        · exact (hpos i he).ne'
      have h := congrArg (eigenIdempotent χ i * ·) hx'
      simp only [mul_zero, ← mul_assoc, mul_comm (eigenIdempotent χ i) qR,
        mul_eigenIdempotent χ hqRe, smul_mul_assoc] at h
      exact (smul_eq_zero.1 h).resolve_left hne
    ext g
    have := congrArg (fun y : ℝ[G] => y.coeff g) h0
    simpa using this
  have : Module.Finite ℚ ℚ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℚ)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj 1
  exact IsUnit.of_mul_eq_one y hy

/-- The signature of a rational circulant form is the sum over the idempotents of their
multiplicities, each with the sign of the Fourier value. -/
theorem signatureOn_circulantForm_eq_sum (hχ : Function.Injective χ) {q : ℚ[G]}
    (hq : q.mapDomain (·⁻¹) = q) (s : ℝ[G] → ℤ)
    (hs : ∀ i, s (eigenIdempotent χ i) = ((SignType.sign
      (fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q) i) : SignType) : ℤ))
    (mult : ℝ[G] → ℕ) (hmult : ∀ i, mult (eigenIdempotent χ i) = eigenMultiplicity χ i) :
    (circulantForm q).signatureOn ⊤ = ∑ P ∈ eigenIdempotents χ, s P * mult P := by
  classical
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  set qR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q
  have hqe : ∀ g, q.coeff g⁻¹ = q.coeff g := fun g => by
    conv_lhs => rw [← hq]
    exact Finsupp.mapDomain_apply inv_injective q.coeff g
  have hqRe : qR.mapDomain (·⁻¹) = qR := by
    ext g
    show Finsupp.mapDomain (·⁻¹) qR.coeff g = _
    conv_lhs => rw [← inv_inv g]
    rw [Finsupp.mapDomain_apply inv_injective]
    simp [qR, hqe]
  -- the regular representation on the real group algebra
  let β := MonoidAlgebra.basis G ℝ
  have : Module.Finite ℝ ℝ[G] := Module.Finite.of_basis β
  let ρ₀ : Representation ℝ G ℝ[G] :=
    (Algebra.lmul ℝ ℝ[G]).toRingHom.toMonoidHom.comp (MonoidAlgebra.of ℝ G)
  have hρ₀ : ∀ (u x : ℝ[G]), ρ₀.asAlgebraHom u x = u * x := by
    intro u x
    induction u using MonoidAlgebra.induction_on with
    | of g => rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]; rfl
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_mul]
    | smul r a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc]
  let l : G → ℝ[G] →ₗ[ℝ] ℝ := fun g => β.coord g
  have hl : ∀ g x, l g x = x.coeff g := fun g x => rfl
  let B₀ : LinearMap.BilinForm ℝ ℝ[G] := ∑ g, (l g).smulRight (l g)
  have hB₀ : ∀ x y, B₀ x y = ∑ g, x.coeff g * y.coeff g := fun x y => by
    simp [B₀, hl]
  have hB₀s : B₀.IsSymm := ⟨fun x y => by simp [hB₀, mul_comm]⟩
  have hB₀i : ∀ g x y, B₀ (ρ₀ g x) (ρ₀ g y) = B₀ x y := fun g x y => by
    rw [← ρ₀.asAlgebraHom_single_one g, hρ₀, hρ₀, hB₀, hB₀]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_
    simp [Equiv.coe_mulLeft]
  have hB₀pos : ∀ x : ℝ[G], x ≠ 0 → 0 < B₀ x x := fun x hx => by
    obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
      by_contra h
      exact hx (MonoidAlgebra.ext (Finsupp.ext fun g => not_not.1 fun hg => h ⟨g, hg⟩))
    rw [hB₀]
    exact sum_pos' (fun h _ => mul_self_nonneg _) ⟨g, mem_univ _, mul_self_pos.2 hg⟩
  have hdim : ∀ j, finrank ℝ (eigenPart χ ρ₀ j) = eigenMultiplicity χ j := fun j => by
    have hp : LinearMap.IsProj (eigenPart χ ρ₀ j) (ρ₀.asAlgebraHom (eigenIdempotent χ j)) :=
      ⟨fun x => ⟨x, rfl⟩, by
        rintro _ ⟨z, rfl⟩
        rw [← Module.End.mul_apply, ← map_mul, eigenIdempotent_mul_self]⟩
    have h := hp.trace
    rw [LinearMap.trace_eq_matrix_trace ℝ β, Matrix.trace] at h
    have h1 : ∀ g, Matrix.diag (LinearMap.toMatrix β β (ρ₀.asAlgebraHom (eigenIdempotent χ j))) g =
        (eigenMultiplicity χ j : ℝ) / Fintype.card G := fun g => by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hρ₀, show β g = MonoidAlgebra.single g 1 from
        MonoidAlgebra.basis_apply ℝ g]
      show (eigenIdempotent χ j * MonoidAlgebra.single g 1).coeff g = _
      rw [coeff_mul_eq_sum, Finset.sum_eq_single 1]
      · simp [coeff_eigenIdempotent, div_eq_mul_inv]
      · intro b _ hb
        simp [hb]
      · simp
    rw [Finset.sum_congr rfl fun g _ => h1 g, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h
    exact_mod_cast h.symm
  -- an orthogonal basis of the rational form
  have hCs : (circulantForm q).IsSymm := ⟨fun x y => by
    rw [circulantForm_apply, circulantForm_apply, Finset.sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by
      rw [← hqe (h⁻¹ * g), mul_inv_rev, inv_inv]
      ring⟩
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hCs)
  let up : (G → ℚ) → ℝ[G] := fun x => ∑ g, MonoidAlgebra.single g (x g : ℝ)
  have hup : ∀ x g, (up x).coeff g = (x g : ℝ) := fun x g => by
    simp [up, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  set Bq : LinearMap.BilinForm ℝ ℝ[G] := B₀.compl₂ (ρ₀.asAlgebraHom qR)
  have hBq : ∀ x y, Bq (up x) (up y) = (circulantForm q x y : ℝ) := fun x y => by
    show B₀ (up x) (ρ₀.asAlgebraHom qR (up y)) = _
    rw [hρ₀, hB₀, circulantForm_apply]
    push_cast
    refine sum_congr rfl fun g _ => ?_
    rw [mul_comm qR, coeff_mul_eq_sum, Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [hup, hup, show qR.coeff (h⁻¹ * g) = (q.coeff (g⁻¹ * h) : ℝ) by
      rw [← hqe (g⁻¹ * h), mul_inv_rev, inv_inv]
      simp [qR]]
    ring
  have hBqs : Bq.IsSymm := ⟨fun x y => by
    show B₀ x (ρ₀.asAlgebraHom qR y) = B₀ y (ρ₀.asAlgebraHom qR x)
    rw [apply_asAlgebraHom_real hB₀i hqRe, hB₀s.eq]⟩
  have hsig : (circulantForm q).signatureOn ⊤ = Bq.signatureOn ⊤ := by
    rw [signatureOn_eq_sum_sign _ hCs (fun i => ⟨v i, Submodule.mem_top⟩)
      (fun i k hik => hv hik) (fun x => ⟨v.repr x.1, Subtype.ext (by simp [v.sum_repr])⟩),
      signatureOn_eq_sum_sign Bq hBqs (fun i => ⟨up (v i), Submodule.mem_top⟩)
        (fun i k hik => by
          show Bq (up (v i)) (up (v k)) = 0
          rw [hBq, show circulantForm q (v i) (v k) = 0 from hv hik, Rat.cast_zero])]
    · refine sum_congr rfl fun i => ?_
      intro
      simp only [hBq]
      exact congrArg _ (StrictMono.sign_comp (f := Rat.castHom ℝ) Rat.cast_strictMono _).symm
    · rintro ⟨x, -⟩
      refine ⟨fun i => ∑ g, x.coeff g * (v.repr (Pi.single g 1) i : ℝ), Subtype.ext ?_⟩
      ext h
      have key : ∀ g, (∑ i, (v.repr (Pi.single g 1) i : ℝ) * (v i h : ℝ)) =
          ((Pi.single g 1 : G → ℚ) h : ℝ) := fun g => by
        have := congrFun (v.sum_repr (Pi.single g 1)) h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this]
        push_cast
        rfl
      rw [Submodule.coe_sum, coeff_sum, Finsupp.finsetSum_apply]
      simp only [SetLike.val_smul, coeff_smul, Finsupp.smul_apply, hup, smul_eq_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, key]
      rw [Finset.sum_eq_single h (fun g _ hg => by simp [Pi.single_eq_of_ne (Ne.symm hg)])
        (by simp)]
      simp
  rw [hsig, signatureOn_weighted_eq_sum χ hχ hB₀s hB₀i hqRe s hs]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨i, -, rfl⟩ := exists_eigenIdempotent_eq χ hP
  rw [hmult, signatureOn_eq_finrank hB₀s fun x _ => hB₀pos x]
  exact congrArg (fun n : ℕ => s (eigenIdempotent χ i) * (n : ℤ)) (hdim i)

/-- The weighted multiplicities of the idempotents add up to the order of the group. -/
theorem sum_mult_eigenIdempotents (hχ : Function.Injective χ) (mult : ℝ[G] → ℕ)
    (hmult : ∀ i, mult (eigenIdempotent χ i) = eigenMultiplicity χ i) :
    ∑ P ∈ eigenIdempotents χ, (mult P : ℤ) = Fintype.card G := by
  classical
  have h : ∑ P ∈ eigenIdempotents χ, (mult P : ℝ) = Fintype.card G := by
    have h1 := congrArg (fun w : ℝ[G] => w.coeff 1)
      (show ∑ P ∈ eigenIdempotents χ, P = 1 from sum_image_eigenIdempotent χ hχ)
    simp only [coeff_sum, Finsupp.finsetSum_apply, one_def, coeff_single,
      Finsupp.single_eq_same] at h1
    rw [Finset.sum_congr rfl fun P hP => ?_, ← Finset.sum_div] at h1
    · exact (div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h1
    obtain ⟨i, -, rfl⟩ := exists_eigenIdempotent_eq χ hP
    rw [coeff_eigenIdempotent, hmult]
    simp [div_eq_mul_inv]
  exact_mod_cast h

/-- The signature of a rational circulant form whose Fourier values are negative on one
idempotent and positive on the others. -/
theorem signatureOn_circulantForm_eq (hχ : Function.Injective χ) {j : ℕ}
    (hj : j < Fintype.card G) {q : ℚ[G]} (hq : q.mapDomain (·⁻¹) = q)
    (hneg : ∀ i, eigenIdempotent χ i = eigenIdempotent χ j →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q) i < 0)
    (hpos : ∀ i, eigenIdempotent χ i ≠ eigenIdempotent χ j →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q) i) :
    (circulantForm q).signatureOn ⊤ = (Fintype.card G : ℤ) - 2 * eigenMultiplicity χ j := by
  classical
  let mult : ℝ[G] → ℕ := fun P =>
    if h : ∃ i, eigenIdempotent χ i = P then eigenMultiplicity χ h.choose else 0
  have hmult : ∀ i, mult (eigenIdempotent χ i) = eigenMultiplicity χ i := fun i => by
    have h : ∃ k, eigenIdempotent χ k = eigenIdempotent χ i := ⟨i, rfl⟩
    simp only [mult, dif_pos h]
    exact eigenMultiplicity_congr χ h.choose_spec
  rw [signatureOn_circulantForm_eq_sum χ hχ hq
      (fun P => if P = eigenIdempotent χ j then -1 else 1) (fun i => ?_) mult hmult,
    ← sum_mult_eigenIdempotents χ hχ mult hmult,
    ← Finset.add_sum_erase _ _ (eigenIdempotent_mem χ hj),
    ← Finset.add_sum_erase _ (fun P => (mult P : ℤ)) (eigenIdempotent_mem χ hj), if_pos rfl,
    Finset.sum_congr rfl fun P hP => by rw [if_neg (Finset.ne_of_mem_erase hP), one_mul], hmult]
  · ring
  · split_ifs with he
    · rw [sign_neg (hneg i he)]; rfl
    · rw [sign_pos (hpos i he)]; rfl

/-- **Eigenspace signatures from rational weights.**  For every power of the embedding one
rational even unit weight computes the signatures on its eigenspace of all forms with isometric
actions of the group. -/
theorem exists_weight_eigenPart (hχ : Function.Injective χ) {j : ℕ} (hj : j < Fintype.card G) :
    ∃ q : ℚ[G], IsUnit q ∧ q.mapDomain (·⁻¹) = q ∧
      (circulantForm q).signatureOn ⊤ = (Fintype.card G : ℤ) - 2 * eigenMultiplicity χ j ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (C : LinearMap.BilinForm ℝ W) (σ : Representation ℝ G W), C.IsSymm →
        (∀ g x y, C (σ g x) (σ g y) = C x y) →
          signatureOn (C.compl₂ (σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q)))
              ⊤ = C.signatureOn ⊤ - 2 * C.signatureOn (eigenPart χ σ j) := by
  obtain ⟨q, hu, hq, hneg, hpos⟩ := exists_rat_weight χ hχ (j := j)
  refine ⟨q, hu, hq, signatureOn_circulantForm_eq χ hχ hj hq hneg hpos,
    fun W _ _ _ C σ hC hσ => signatureOn_weighted_eq_sub χ hχ hC hσ ?_ hj hneg hpos⟩
  ext g
  show Finsupp.mapDomain (·⁻¹) _ g = _
  conv_lhs => rw [← inv_inv g]
  rw [Finsupp.mapDomain_apply inv_injective]
  simp only [MonoidAlgebra.coeff_mapRingHom]
  exact congrArg _ (by conv_lhs => rw [← hq]
                       exact Finsupp.mapDomain_apply inv_injective q.coeff g)

end Real

end LinearMap.BilinForm
