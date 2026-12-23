/-
Good filtrations of restrictions of modules over differential operators.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RelativeCoherence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Restrictions of modules along some of the coordinates

Let `Φ` be a frame of `D` over `R`, let `Ψ` be a frame of `E` over an `R`-algebra `B`, and let `ℓ`
be a semilinear map from a `D`-module to an `E`-module on which the derivations of `Ψ` act as some
of those of `Φ`, for example the restriction to a level set of the other coordinates.  If the
symbols of the other coordinates are nilpotent the images of a good filtration give a good
filtration.

## Main results

* `DifferentialFrame.Filtration.IsGood.pullback_of_rename`: the filtration is good.
* `DifferentialFrame.comap_rename_mem_characteristicPrimes`: points of the characteristic variety of
  a restriction.
* `DifferentialFrame.eq_zero_of_coeff_smul`: modules whose characteristic variety is horizontal have
  no torsion along a coordinate.
* `DifferentialFrame.comap_rename_mem_characteristicPrimes_of_isSMulRegular`: the case of general
  level sets of such a coordinate.
-/

noncomputable section

open MvPolynomial

universe u

namespace DifferentialFrame

variable {R B : Type u} {D E M N : Type*} [CommRing R] [CommRing B] [Algebra R B] [Ring D] [Ring E]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E m} {e : Fin m → Fin n} {ℓ : M →+ N}
  (hcoeff : ∀ r x, ℓ (Φ.coeff r • x) = Ψ.coeff (algebraMap R B r) • ℓ x)
  (hop : ∀ i x, Ψ.op i • ℓ x = ℓ (Φ.op (e i) • x))
  (hgen : AddSubgroup.closure (Set.range fun p : B × M => Ψ.coeff p.1 • ℓ p.2) = ⊤)

omit [Algebra R B] in
include hop in
/-- The rule for maps that commute with some of the derivations as a chain rule. -/
theorem op_smul_eq_sum (i : Fin m) (x : M) :
    Ψ.op i • ℓ x = ∑ l, Ψ.coeff (if l = e i then 1 else 0) • ℓ (Φ.op l • x) := by
  simp [hop, apply_ite Ψ.coeff, ite_smul]

namespace Filtration

variable (G : Φ.Filtration M)

include hcoeff in
/-- The classes of images are semilinear over the symbols along these coordinates. -/
theorem grPullback_rename_smul (s : MvPolynomial (Fin m) R) (y : G.Gr) :
    G.grPullback (op_smul_eq_sum hop) hgen (rename e s • y) =
      MvPolynomial.map (algebraMap R B) s • G.grPullback (op_smul_eq_sum hop) hgen y := by
  induction s using MvPolynomial.induction_on generalizing y with
  | C r =>
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [rename_C, map_C, G.smul_cls (isHomogeneous_C _ r), grPullback_cls, grPullback_cls,
        (G.pullback _ hgen).smul_cls (isHomogeneous_C _ _)]
      exact (G.pullback _ hgen).cls_congr rfl (by simp [hcoeff])
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, mul_smul, map_mul, mul_smul, hp, rename_X, map_X]
    congr 1
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [G.smul_cls (isHomogeneous_X R _), grPullback_cls, grPullback_cls,
        (G.pullback _ hgen).smul_cls (isHomogeneous_X _ _)]
      exact (G.pullback _ hgen).cls_congr rfl (by simp [hop])

include hcoeff in
/-- **Restrictions of good filtrations are good** if the symbols of the other coordinates are
nilpotent on the graded module. -/
theorem IsGood.pullback_of_rename {G : Φ.Filtration M} (hG : G.IsGood)
    (h : ∀ j ∉ Set.range e, X j ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical) :
    (G.pullback (op_smul_eq_sum hop) hgen).IsGood := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let _ : Module (MvPolynomial (Fin m) R) G.Gr := Module.compHom _ (rename (R := R) e).toRingHom
  obtain ⟨s, hs⟩ := (Module.Finite.of_rename e (fun _ _ => rfl) h).fg_top
  classical
  refine ⟨⟨s.image (G.grPullback (op_smul_eq_sum hop) hgen), eq_top_iff.2 ?_⟩⟩
  rw [← G.span_range_grPullback (op_smul_eq_sum hop) hgen, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  have hy := hs.ge (Submodule.mem_top (x := y))
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul t p _ hp =>
    exact (G.grPullback_rename_smul hcoeff hop hgen t p).symm ▸ Submodule.smul_mem _ _ hp

section Restriction

variable {σ : B →+* R} (hσ : ∀ b, algebraMap R B (σ b) = b)

include hcoeff hσ in
/-- If functions lift, the restricted filtration consists of images. -/
theorem exists_apply_eq_of_mem_pullbackSpan {j : ℕ} {y : N}
    (hy : y ∈ pullbackSpan Ψ ℓ (G.level j)) : ∃ x ∈ G.level j, ℓ x = y := by
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
    exact ⟨Φ.coeff (σ b) • x, by simpa using G.smul_mem' (Φ.coeff_mem_orderLT (σ b)) hx,
      by rw [hcoeff, hσ]⟩
  | zero => exact ⟨0, zero_mem _, map_zero ℓ⟩
  | add p q _ _ hp hq =>
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    exact ⟨x + y, add_mem hx hy, map_add ℓ x y⟩
  | neg p _ hp =>
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨-x, neg_mem hx, map_neg ℓ x⟩

include hcoeff hop hσ in
/-- A symbol that kills the graded module of the restriction maps that of the module to the classes
of elements with restriction zero. -/
theorem rename_map_smul_mem {J : Ideal (MvPolynomial (Fin n) R)}
    (hJ : ∀ j (x : G.level (j + 1)), ℓ x = 0 →
      G.cls j x ∈ (J • ⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr)) {t : MvPolynomial (Fin m) B}
    (ht : t ∈ Module.annihilator (MvPolynomial (Fin m) B)
      (G.pullback (op_smul_eq_sum hop) hgen).Gr) (y : G.Gr) :
    rename e (MvPolynomial.map σ t) • y ∈
      (J • ⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr) := by
  let H := G.pullback (op_smul_eq_sum hop) hgen
  rw [← sum_homogeneousComponent t, map_sum, map_sum, Finset.sum_smul]
  refine sum_mem fun a _ => ?_
  replace ht := H.homogeneousComponent_mem_annihilator ht a
  have ha := homogeneousComponent_isHomogeneous a t
  generalize homogeneousComponent a t = t at ht ha
  induction y using G.gr_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add p q hp hq => rw [smul_add]; exact add_mem hp hq
  | cls j x =>
    have h1 := G.grPullback_rename_smul hcoeff hop hgen (MvPolynomial.map σ t) (G.cls j x)
    have h2 : MvPolynomial.map (algebraMap R B) (MvPolynomial.map σ t) = t := by
      rw [MvPolynomial.map_map, show (algebraMap R B).comp σ = .id B from RingHom.ext hσ,
        MvPolynomial.map_id]
    have hs := (ha.map σ).rename_isHomogeneous (f := e)
    rw [h2, Module.mem_annihilator.1 ht, G.smul_cls hs, grPullback_cls, H.cls_eq_zero_iff] at h1
    obtain ⟨z, hz, hzx⟩ := G.exists_apply_eq_of_mem_pullbackSpan hcoeff hσ h1
    let z' : G.level (a + j + 1) := ⟨z, G.mono' (Nat.le_succ _) hz⟩
    rw [G.smul_cls hs, ← sub_zero (G.cls _ _), ← (G.cls_eq_zero_iff z').2 hz, ← map_sub]
    exact hJ (a + j) _ ((map_sub ℓ _ _).trans (sub_eq_zero.2 hzx.symm))

include hcoeff hop hσ in
/-- **The characteristic variety of a restriction** contains the points of that of the module at
which the functions with restriction zero vanish. -/
theorem IsGood.annihilator_pullback_le {G : Φ.Filtration M} (hG : G.IsGood)
    {J : Ideal (MvPolynomial (Fin n) R)} (hJ : ∀ j (x : G.level (j + 1)), ℓ x = 0 →
      G.cls j x ∈ (J • ⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr))
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hP : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal) (hJP : J ≤ P.asIdeal) :
    Module.annihilator (MvPolynomial (Fin m) B) (G.pullback (op_smul_eq_sum hop) hgen).Gr ≤
      (PrimeSpectrum.comap ((rename e).toRingHom.comp (MvPolynomial.map σ)) P).asIdeal := by
  intro t ht
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have h1 : P ∈ Module.support (MvPolynomial (Fin n) R)
      (G.Gr ⧸ (J • ⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr)) := by
    rw [Module.support_quotient]
    exact ⟨(hG.mem_support_iff P).2 hP, hJP⟩
  refine Module.mem_support_iff_of_finite.1 h1 (Module.mem_annihilator.2 fun y => ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact G.rename_map_smul_mem hcoeff hop hgen hσ hJ ht y

end Restriction

end Filtration

include hcoeff hop in
/-- **The characteristic variety of a restriction** of a module that need not be finitely generated:
the points of a submodule at which the functions with restriction zero vanish. -/
theorem comap_rename_mem_characteristicPrimes (S : Submodule D M) {G : Φ.Filtration S}
    (hG : G.IsGood)
    (h : ∀ j ∉ Set.range e, X j ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical)
    {σ : B →+* R} (hσ : ∀ b, algebraMap R B (σ b) = b) {J : Ideal (MvPolynomial (Fin n) R)}
    (hJ : ∀ j (x : G.level (j + 1)), ℓ x = 0 →
      G.cls j x ∈ (J • ⊤ : Submodule (MvPolynomial (Fin n) R) G.Gr))
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hP : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal) (hJP : J ≤ P.asIdeal) :
    PrimeSpectrum.comap ((rename e).toRingHom.comp (MvPolynomial.map σ)) P ∈
      Ψ.characteristicPrimes N := by
  let T := pullbackSubmodule (op_smul_eq_sum hop) S
  let ℓ₀ : S →+ T := (ℓ.comp S.subtype.toAddMonoidHom).codRestrict T fun x => by
    have h := coeff_smul_mem_pullbackSpan (Ψ := Ψ) (ℓ := ℓ) (1 : B) (s := S.toAddSubgroup) x.2
    rwa [map_one, one_smul] at h
  have hgen : AddSubgroup.closure (Set.range fun p : B × S => Ψ.coeff p.1 • ℓ₀ p.2) = ⊤ := by
    refine eq_top_iff.2 fun ⟨y, hy⟩ _ => ?_
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨(b, ⟨x, hx⟩), rfl⟩
    | zero => exact zero_mem _
    | add p q hp hq h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
    | neg p hp h1 => exact neg_mem (h1 trivial)
  have hcoeff₀ (r : R) (x : S) : ℓ₀ (Φ.coeff r • x) = Ψ.coeff (algebraMap R B r) • ℓ₀ x :=
    Subtype.ext (hcoeff r x)
  have hop₀ (i : Fin m) (x : S) : Ψ.op i • ℓ₀ x = ℓ₀ (Φ.op (e i) • x) := Subtype.ext (hop i x)
  exact ⟨T, _, hG.pullback_of_rename hcoeff₀ hop₀ hgen h, hG.annihilator_pullback_le hcoeff₀ hop₀
    hgen hσ (fun j x hx => hJ j x (congrArg Subtype.val hx)) hP hJP⟩

section Torsion

variable {u : R} {x : M} (hx : Φ.coeff u • x = 0)

include hx

/-- Operators of small order applied to an element that a function kills. -/
theorem coeff_pow_smul_smul_eq_zero (d : ℕ) {P : D} (hP : P ∈ Φ.orderLT d) :
    Φ.coeff u ^ d • P • x = 0 := by
  induction d generalizing P with
  | zero =>
    rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [hP, zero_smul, smul_zero]
  | succ d ih =>
    have h := ih (Φ.commutator_coeff_mem hP u)
    rw [sub_smul, mul_smul, hx, smul_zero, zero_sub, smul_neg, neg_eq_zero, mul_smul] at h
    rwa [pow_succ, mul_smul]

/-- Powers of a derivation applied to an element that a function with derivative one kills. -/
theorem coeff_pow_smul_op_pow_smul {i : Fin n} (hu : Φ.der i u = 1) (d : ℕ) :
    Φ.coeff u ^ d • Φ.op i ^ d • x = ((-1) ^ d * d.factorial : ℤ) • x := by
  have hc : Φ.op i * Φ.coeff u = Φ.coeff u * Φ.op i + 1 := by rw [Φ.op_coeff, hu, map_one]
  have h (d : ℕ) : Φ.op i ^ (d + 1) * Φ.coeff u =
      Φ.coeff u * Φ.op i ^ (d + 1) + ((d + 1 : ℕ) : D) * Φ.op i ^ d := by
    induction d with
    | zero => simp [hc]
    | succ d ih =>
      rw [pow_succ' _ (d + 1), mul_assoc, ih, mul_add, ← mul_assoc, hc, add_mul, one_mul,
        mul_assoc, ← mul_assoc (Φ.op i), ← (Nat.cast_commute (d + 1) (Φ.op i)).eq, mul_assoc,
        ← pow_succ' _ d, add_assoc, Nat.cast_succ (d + 1), add_mul _ (1 : D), one_mul,
        add_comm _ (Φ.op i ^ (d + 1))]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := congrArg (· • x) (h d)
    simp only [add_smul, mul_smul, hx, smul_zero] at h1
    rw [pow_succ, mul_smul, eq_neg_of_add_eq_zero_left h1.symm, smul_neg, Nat.cast_smul_eq_nsmul,
      smul_comm, ih, ← natCast_zsmul, smul_smul, ← neg_smul, Nat.factorial_succ]
    congr 1
    push_cast
    ring

omit hx in
/-- **No torsion along a coordinate**: if the symbol of a derivation vanishes on the characteristic
variety, a function with derivative one kills no element. -/
theorem eq_zero_of_coeff_smul [Algebra ℚ R] {i : Fin n}
    (h : ∀ P ∈ Φ.characteristicPrimes M, X i ∈ P.asIdeal) (hu : Φ.der i u = 1)
    (hx : Φ.coeff u • x = 0) : x = 0 := by
  let y : Submodule.span D {x} := ⟨x, Submodule.mem_span_singleton_self x⟩
  let t : Finset (Submodule.span D {x}) := {y}
  have hy : Submodule.span D (t : Set (Submodule.span D {x})) = ⊤ := by
    rw [← Submodule.span_setOfPred_mem_eq_top (R := D) (s := ({x} : Set M))]
    congr 1
    ext z
    simp [t, y, Subtype.ext_iff]
  have hG := spanFiltration_isGood (Φ := Φ) t hy
  let G := Φ.spanFiltration (t : Set (Submodule.span D {x})) hy
  have h1 : X i ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun {P} hP => h ⟨P, hP.2⟩ ⟨_, G, hG, hP.1⟩
  obtain ⟨d, hd⟩ := h1
  have h3 := (G.mem_annihilator_iff (isHomogeneous_X_pow i d)).1 hd 0 y
    (AddSubgroup.subset_closure ⟨1, Φ.one_mem_orderLT, y, by simp [t], (one_smul D y).symm⟩)
  have h4 (z) (hz : z ∈ G.level (d + 0)) : Φ.coeff u ^ d • (z : M) = 0 := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨P, hP, g, hg, rfl⟩ := hz
      obtain rfl : g = y := by simpa [t] using hg
      exact coeff_pow_smul_smul_eq_zero hx d hP
    | zero => exact smul_zero _
    | add p q _ _ hp hq => exact (smul_add _ _ _).trans (by rw [hp, hq, add_zero])
    | neg p _ hp => exact (smul_neg _ _).trans (by rw [hp, neg_zero])
  have h5 (d : ℕ) : Φ.nf (X i ^ d) = Φ.op i ^ d := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, nf_mul_X, ih, pow_succ]
  have h6 := h4 _ h3
  rw [Submodule.coe_smul, h5, coeff_pow_smul_op_pow_smul hx hu, ← Int.cast_smul_eq_zsmul D] at h6
  have h7 : (((-1) ^ d * d.factorial : ℤ) : ℚ) ≠ 0 := by simp [d.factorial_ne_zero]
  have h8 := congrArg (Φ.coeff (algebraMap ℚ R (((-1) ^ d * d.factorial : ℤ) : ℚ)⁻¹) • ·) h6
  beta_reduce at h8
  rwa [← map_intCast (Φ.coeff.comp (algebraMap ℚ R)), RingHom.comp_apply, ← mul_smul, ← map_mul,
    ← map_mul, inv_mul_cancel₀ h7, map_one, map_one, one_smul, smul_zero] at h8

end Torsion

/-- **Translates of a function** by constants: all but finitely many are regular on the graded
module of a good filtration. -/
theorem Filtration.IsGood.exists_finset_isSMulRegular {k : Type*} [Field k] [Algebra k R]
    [IsNoetherianRing R] {G : Φ.Filtration M} (hG : G.IsGood) (r : R) : ∃ F : Finset k,
      ∀ a ∉ F, IsSMulRegular G.Gr (C (r - algebraMap k R a) : MvPolynomial (Fin n) R) := by
  let S := MvPolynomial (Fin n) R
  have : Module.Finite S G.Gr := hG
  have h : (⋃ p ∈ associatedPrimes S G.Gr, {a : k | C (r - algebraMap k R a) ∈ p}).Finite := by
    refine (associatedPrimes.finite S G.Gr).biUnion fun p hp => Set.Subsingleton.finite ?_
    intro a ha b hb
    by_contra hab
    have h1 : C (r - algebraMap k R a) - C (r - algebraMap k R b) ∈ p := sub_mem ha hb
    rw [← C_sub, sub_sub_sub_cancel_left, ← map_sub] at h1
    exact hp.isPrime.ne_top (p.eq_top_of_isUnit_mem h1
      (((sub_ne_zero.2 (Ne.symm hab)).isUnit.map (algebraMap k R)).map C))
  refine ⟨h.toFinset, fun a ha => .of_right_eq_zero_of_smul fun x hx => ?_⟩
  by_contra h0
  obtain ⟨p, hp, hpa⟩ := Set.mem_iUnion₂.1
    ((biUnion_associatedPrimes_eq_zero_divisors S G.Gr).ge ⟨x, h0, hx⟩)
  exact ha (h.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨p, hp, hpa⟩))

/-- If a function is regular on the graded module, an element belongs to a level of the filtration
if its multiple does. -/
theorem Filtration.mem_level_of_coeff_smul_mem (G : Φ.Filtration M) {u : R}
    (hu : IsSMulRegular G.Gr (C u : MvPolynomial (Fin n) R)) {j : ℕ} {z : M}
    (hz : Φ.coeff u • z ∈ G.level j) : z ∈ G.level j := by
  obtain ⟨m, hm⟩ := G.exhaustive z
  induction m with
  | zero => exact G.mono' j.zero_le hm
  | succ m ih =>
    obtain hmj | hjm := Nat.lt_or_ge m j
    · exact G.mono' hmj hm
    · refine ih ((G.cls_eq_zero_iff ⟨z, hm⟩).1 (hu.right_eq_zero_of_smul ?_))
      rw [G.smul_cls (isHomogeneous_C _ u), G.cls_eq_zero_iff]
      simpa using G.mono' hjm hz

include hcoeff hop in
/-- **The characteristic variety of the restriction to a general level set** of a coordinate along
which the characteristic variety of the module is horizontal. -/
theorem comap_rename_mem_characteristicPrimes_of_isSMulRegular [Algebra ℚ R] {i : Fin n}
    (hi : ∀ j ∉ Set.range e, j = i) (h : ∀ P ∈ Φ.characteristicPrimes M, X i ∈ P.asIdeal)
    {S : Submodule D M} {G : Φ.Filtration S} (hG : G.IsGood) {σ : B →+* R}
    (hσ : ∀ b, algebraMap R B (σ b) = b) {u v : R} (hu : Φ.der i u = 1)
    (hG' : IsSMulRegular G.Gr (C u : MvPolynomial (Fin n) R))
    (hℓ : ∀ x, ℓ x = 0 → ∃ z, Φ.coeff v • x = Φ.coeff u • z)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hP : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal) (huP : C u ∈ P.asIdeal)
    (hvP : C (1 - v) ∈ P.asIdeal) :
    PrimeSpectrum.comap ((rename e).toRingHom.comp (MvPolynomial.map σ)) P ∈
      Ψ.characteristicPrimes N := by
  refine comap_rename_mem_characteristicPrimes hcoeff hop S hG (fun j hj => ?_) hσ
    (J := P.asIdeal) (fun j x hx => ?_) hP le_rfl
  · rw [hi j hj, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun {p} hp => h ⟨p, hp.2⟩ ⟨S, G, hG, hp.1⟩
  obtain ⟨z, hz⟩ := hℓ x hx
  have hzS : z ∈ S := by
    rw [← S.ker_mkQ, LinearMap.mem_ker]
    refine eq_zero_of_coeff_smul (Φ := Φ) (u := u) (fun P hP => h P
      (characteristicPrimes_subset_of_surjective S.mkQ S.mkQ_surjective hP)) hu ?_
    rw [← map_smul, ← hz]
    exact (Submodule.Quotient.mk_eq_zero S).2 (S.smul_mem _ x.1.2)
  have h1 : Φ.coeff v • (x : S) = Φ.coeff u • (⟨z, hzS⟩ : S) := Subtype.ext hz
  have hx : Φ.coeff v • (x : S) ∈ G.level (j + 1) := by
    simpa using G.smul_mem' (Φ.coeff_mem_orderLT v) x.2
  have hz' : (⟨z, hzS⟩ : S) ∈ G.level (j + 1) := G.mem_level_of_coeff_smul_mem hG' (h1 ▸ hx)
  have h2 : (C v : MvPolynomial (Fin n) R) • G.cls j x =
      (C u : MvPolynomial (Fin n) R) • G.cls j ⟨_, hz'⟩ := by
    rw [G.smul_cls (isHomogeneous_C _ _), G.smul_cls (isHomogeneous_C _ _)]
    exact G.cls_congr rfl (by simpa using h1)
  have h3 : G.cls j x = (C v : MvPolynomial (Fin n) R) • G.cls j x +
      (C (1 - v) : MvPolynomial (Fin n) R) • G.cls j x := by
    rw [← add_smul, ← C_add, add_sub_cancel, C_1, one_smul]
  rw [h3, h2]
  exact add_mem (Submodule.smul_mem_smul huP trivial) (Submodule.smul_mem_smul hvP trivial)

end DifferentialFrame

end
