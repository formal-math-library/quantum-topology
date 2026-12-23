import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualTori
import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The points of a stable maximal torus over a finite field

Let `T` be a maximal torus that is stable under a Frobenius endomorphism `F` with respect to the
field with `q` elements. Then `F` acts on the characters of `T` by a multiple of `q`, so the
cokernel of `F - 1` is finite, of order prime to `q`, and the finite torus `T^F` is its group of
characters.

* `ComplementaryLemmas.TorusDuality.exists_frobenius_eq_nsmul`: the action on the characters is divisible
  by `q`.
* `ComplementaryLemmas.TorusDuality.torusHom_bijective`: the points of `T^F` are the characters of the
  cokernel.
* `ComplementaryLemmas.TorusDuality.card_fixed`: the number of points of `T^F` is the absolute value of the
  determinant of `F - 1` on the characters.
* `ComplementaryLemmas.TorusDuality.card_fixed_eq`: finite tori in duality have equally many elements.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas.TorusDuality

section Lattice

variable {X : Type*} [AddCommGroup X]

/-- If the values of an endomorphism `f` of a finitely generated abelian group are multiples of `q`,
then the cokernel of `f - 1` has an exponent prime to `q`. -/
theorem exists_coprime_nsmul_eq_sub [Module.Finite ℤ X] {q : ℕ} (f : X →+ X)
    (hf : ∀ x, ∃ y, f x = q • y) : ∃ n : ℕ, n.Coprime q ∧ ∀ x, ∃ y, f y - y = n • x := by
  let L : X →ₗ[ℤ] X := f.toIntLinearMap - LinearMap.id
  have hin : (⊤ : Submodule ℤ (X ⧸ LinearMap.range L)) ≤ Ideal.span {(q : ℤ)} • ⊤ := by
    rintro c -
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨y, hy⟩ := hf x
    have h : (LinearMap.range L).mkQ x = (q : ℤ) • (LinearMap.range L).mkQ y := by
      rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨-x, ?_⟩
      simp only [L, LinearMap.sub_apply, AddMonoidHom.coe_toIntLinearMap, map_neg, hy,
        LinearMap.id_apply, natCast_zsmul]
      abel
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
    Module.Finite.fg_top hin
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.1 hr
  refine ⟨r.natAbs, ?_, fun x => ?_⟩
  · rw [← Int.natAbs_natCast q, Nat.Coprime, ← Int.gcd_def, ← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨1, -m, by linear_combination hm⟩
  · have hx := h ((LinearMap.range L).mkQ x) Submodule.mem_top
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    have hy' : f y - y = r • x := hy
    rcases Int.natAbs_eq r with h' | h'
    · exact ⟨y, by rw [hy', h', natCast_zsmul, Int.natAbs_natCast]⟩
    · refine ⟨-y, ?_⟩
      rw [map_neg, neg_sub_neg, ← neg_sub, hy', h', neg_smul, neg_neg, natCast_zsmul,
        Int.natAbs_neg, Int.natAbs_natCast]

/-- The order of the cokernel of `f - 1` is the absolute value of its determinant. -/
theorem card_coinvariants_eq [Module.Finite ℤ X] [Module.Free ℤ X] {f : X →+ X}
    (hf : ∀ x, f x = x → x = 0) : Nat.card (X ⧸ (f - .id X).range) =
      (LinearMap.det (f.toIntLinearMap - LinearMap.id)).natAbs := by
  have hi : Function.Injective (f.toIntLinearMap - LinearMap.id : X →ₗ[ℤ] X) :=
    (injective_iff_map_eq_zero _).2 fun x hx => hf x (sub_eq_zero.1 hx)
  exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hi)).symm

theorem apply_sub_eq_one {M : Type*} [Monoid M] {f : X →+ X} {t : Multiplicative X →* M}
    (ht : t.comp f.toMultiplicative = t) (x : X) : t (.ofAdd (f x - x)) = 1 := by
  have h : t (.ofAdd (f x)) = t (.ofAdd x) := DFunLike.congr_fun ht (.ofAdd x)
  rw [sub_eq_add_neg, ofAdd_add, map_mul, h, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    map_one]

variable (f : X →+ X) {k : Type*} [Field k]

/-- The cokernel of `f - 1`, written multiplicatively. -/
abbrev Coinvariants : Type _ := Multiplicative (X ⧸ (f - .id X).range)

/-- A character of the cokernel of `f - 1` as a character of `X`. -/
def fixedCharacter (φ : Coinvariants f →* kˣ) : Multiplicative X →* k :=
  (Units.coeHom k).comp (φ.comp (QuotientAddGroup.mk' _).toMultiplicative)

theorem fixedCharacter_apply (φ : Coinvariants f →* kˣ) (x : X) :
    fixedCharacter f φ (.ofAdd x) = φ (.ofAdd (x : X ⧸ (f - .id X).range)) := rfl

theorem fixedCharacter_one : fixedCharacter f (1 : Coinvariants f →* kˣ) = 1 := rfl

theorem fixedCharacter_mul (φ ψ : Coinvariants f →* kˣ) :
    fixedCharacter f (φ * ψ) = fixedCharacter f φ * fixedCharacter f ψ := rfl

theorem fixedCharacter_injective : Function.Injective (fixedCharacter (k := k) f) := by
  intro φ ψ h
  ext x
  exact DFunLike.congr_fun h (.ofAdd x)

theorem fixedCharacter_comp (φ : Coinvariants f →* kˣ) :
    (fixedCharacter f φ).comp f.toMultiplicative = fixedCharacter f φ := by
  ext x
  exact congrArg (fun c : X ⧸ (f - .id X).range => (φ (.ofAdd c) : k))
    (QuotientAddGroup.eq_iff_sub_mem.2 ⟨x, rfl⟩)

variable {f} in
/-- The characters of `X` that `f` fixes are those of the cokernel of `f - 1`. -/
theorem exists_fixedCharacter_eq {t : Multiplicative X →* k} (ht : t.comp f.toMultiplicative = t) :
    ∃ φ, fixedCharacter f φ = t := by
  have h : (f - .id X).range ≤ (MonoidHom.toAdditiveRight t.toHomUnits).ker := by
    rintro _ ⟨x, rfl⟩
    exact Units.ext (apply_sub_eq_one ht x)
  exact ⟨AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ _ h), rfl⟩

end Lattice

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'} {ι X Y : Type u} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

omit [Module.Finite ℤ X] in
/-- In characteristic `p` the characters in the `p ^ f`-th power of a function on a torus are
multiples of `p ^ f`. -/
theorem exists_pow_eq_mapDomain (p f : ℕ) [Fact p.Prime] [CharP k p] (b : AddMonoidAlgebra k X) :
    ∃ c : AddMonoidAlgebra k X, b ^ p ^ f = AddMonoidAlgebra.mapDomain (p ^ f • ·) c := by
  have : CharP (AddMonoidAlgebra k X) p := charP_of_injective_algebraMap' k p
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]; simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [add_pow_char_pow, hc, hd, AddMonoidAlgebra.mapDomain_add]⟩
  | single x r => exact ⟨.single x (r ^ p ^ f), by rw [AddMonoidAlgebra.single_pow]; simp⟩

/-- A Frobenius endomorphism with respect to the field with `q` elements acts on the characters of a
stable torus by a multiple of `q`. -/
theorem exists_frobenius_eq_nsmul [IsAlgClosed k] {q : ℕ} (hφ : IsFrobeniusEndomorphism q φ)
    (P : DualTori φ φ' ι X Y) (x : X) : ∃ y, P.frobenius x = q • y := by
  obtain ⟨hp, ⟨f, -, rfl⟩, hspan⟩ := hφ
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra k X) (ringChar k) := charP_of_injective_algebraMap' k _
  have key (h : H) : ∃ b : AddMonoidAlgebra k X, P.splitting.torus (φ h) = b ^ ringChar k ^ f := by
    have hh : h ∈ Submodule.span k {h : H | φ h = h ^ ringChar k ^ f} := hspan ▸ Submodule.mem_top
    induction hh using Submodule.span_induction with
    | mem h hh => exact ⟨P.splitting.torus h, (congrArg P.splitting.torus hh).trans (map_pow _ _ _)⟩
    | zero => exact ⟨0, by rw [map_zero, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, map_add, hc, hd, add_pow_char_pow]⟩
    | smul r a _ ha =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r (pow_pos hp.pos f)
      exact ⟨s • c, by rw [map_smul, map_smul, hc, smul_pow, hs]⟩
  obtain ⟨h, hh⟩ := P.splitting.torus_surjective (.single x 1)
  obtain ⟨b, hb⟩ := key h
  obtain ⟨c, hc⟩ := exists_pow_eq_mapDomain (ringChar k) f b
  rw [P.torus_apply, hh, hc, AddMonoidAlgebra.mapDomain_single] at hb
  by_contra! hx
  have h1 : (AddMonoidAlgebra.single (P.frobenius x) (1 : k)).coeff (P.frobenius x) = 0 := by
    rw [hb]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hx y hy.symm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- The cokernel of `F - 1` on the characters of a stable torus has an exponent prime to the
characteristic. -/
theorem exists_not_dvd_nsmul_eq_sub [IsAlgClosed k] {q : ℕ} (hφ : IsFrobeniusEndomorphism q φ)
    (P : DualTori φ φ' ι X Y) :
    ∃ n : ℕ, ¬ ringChar k ∣ n ∧ ∀ x, ∃ y, P.frobenius y - y = n • x := by
  obtain ⟨n, hn, h⟩ := exists_coprime_nsmul_eq_sub P.frobenius (exists_frobenius_eq_nsmul hφ P)
  obtain ⟨hp, ⟨f, hf, hq⟩, -⟩ := hφ
  refine ⟨n, fun hd => hp.one_lt.ne' ?_, h⟩
  exact Nat.eq_one_of_dvd_coprimes hn hd (hq ▸ dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 hf))

/-- The cokernel of `F - 1` on the characters of a stable torus is finite, of order prime to the
characteristic. -/
theorem finite_coinvariants [IsAlgClosed k] {q : ℕ} (hφ : IsFrobeniusEndomorphism q φ)
    (P : DualTori φ φ' ι X Y) : Finite (Coinvariants P.frobenius) ∧
      NeZero ((Monoid.exponent (Coinvariants P.frobenius) : ℕ) : k) := by
  obtain ⟨n, hn, h⟩ := exists_not_dvd_nsmul_eq_sub hφ P
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have h1 (c : X ⧸ (P.frobenius - .id X).range) : n • c = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy⟩ := h x
    exact (QuotientAddGroup.eq_zero_iff (n • x)).2 ⟨y, hy⟩
  have : Module.Finite ℤ (X ⧸ (P.frobenius - .id X).range) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' _).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have hfin : Finite (X ⧸ (P.frobenius - .id X).range) := Module.finite_of_fg_torsion _ fun c =>
    ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hn0)⟩, (natCast_zsmul c n).trans (h1 c)⟩
  refine ⟨hfin, ⟨fun h0 => hn ?_⟩⟩
  rw [CharP.cast_eq_zero_iff k (ringChar k)] at h0
  exact h0.trans (Monoid.exponent_dvd_of_forall_pow_eq_one fun c =>
    congrArg Multiplicative.ofAdd (h1 c.toAdd))

variable {P : DualTori φ φ' ι X Y} {M : Subgroup (Points k H k)} {M' : Subgroup (Points k H' k)}

theorem point_one : P.point 1 = 1 := torusPoint_one P.splitting.torus

theorem point_mul (s t : Multiplicative X →* k) : P.point (s * t) = P.point s * P.point t :=
  torusPoint_mul P.splitting.torus s t

/-- The points of the finite torus `T^F` that belong to the characters of the cokernel of
`F - 1`. -/
def torusHom (hM : Set.range P.point = M) : (Coinvariants P.frobenius →* kˣ) →*
    M.subgroupOf ((pointsEnd φ k).eqLocus (MonoidHom.id _)) where
  toFun ψ := ⟨⟨P.point (fixedCharacter P.frobenius ψ),
    (P.pointsEnd_point _).trans (congrArg P.point (fixedCharacter_comp _ ψ))⟩,
      (hM ▸ Set.mem_range_self _ : P.point _ ∈ (M : Set (Points k H k)))⟩
  map_one' := Subtype.ext (Subtype.ext ((congrArg P.point (fixedCharacter_one _)).trans point_one))
  map_mul' ψ χ := Subtype.ext (Subtype.ext
    ((congrArg P.point (fixedCharacter_mul _ ψ χ)).trans (point_mul _ _)))

theorem torusHom_apply (hM : Set.range P.point = M) (ψ : Coinvariants P.frobenius →* kˣ) :
    ((torusHom hM ψ).1 : Points k H k) = P.point (fixedCharacter P.frobenius ψ) := rfl

theorem torusHom_bijective (hM : Set.range P.point = M) : Function.Bijective (torusHom hM) := by
  refine ⟨fun ψ χ h => fixedCharacter_injective _ (P.point_injective ?_), fun g => ?_⟩
  · rw [← torusHom_apply hM, h, torusHom_apply]
  · obtain ⟨t, ht⟩ : (g : Points k H k) ∈ Set.range P.point := hM ▸ g.2
    have h1 : t.comp P.frobenius.toMultiplicative = t := P.point_injective <| by
      rw [← P.pointsEnd_point, ht]
      exact g.1.2
    obtain ⟨ψ, rfl⟩ := exists_fixedCharacter_eq h1
    exact ⟨ψ, Subtype.ext (Subtype.ext ht)⟩

variable [IsAlgClosed k] {q q' : ℕ} (hφ : IsFrobeniusEndomorphism q φ)
  (hφ' : IsFrobeniusEndomorphism q' φ')
include hφ'

/-- The endomorphism `F` fixes no character of a stable torus other than `0`. -/
theorem eq_zero_of_frobenius_eq (P : DualTori φ φ' ι X Y) {x : X} (hx : P.frobenius x = x) :
    x = 0 := by
  obtain ⟨n, hn, h⟩ := exists_not_dvd_nsmul_eq_sub hφ' P.symm
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn (h ▸ dvd_zero _)
  refine P.splitting.rootDatum.toLinearMap.toPerfPair.injective (LinearMap.ext fun y => ?_)
  obtain ⟨w, hw⟩ := h y
  have hw' : P.frobenius' w - w = n • y := hw
  refine mul_left_cancel₀ hn0 ?_
  rw [map_zero, LinearMap.zero_apply, mul_zero, LinearMap.toPerfPair_apply, ← nsmul_eq_mul,
    ← map_nsmul, ← hw', map_sub, ← P.adjoint, hx, sub_self]

include hφ

/-- The number of points of the finite torus `T^F` is the absolute value of the determinant of
`F - 1` on the characters. -/
theorem card_fixed (hM : Set.range P.point = M) :
    Nat.card (M.subgroupOf ((pointsEnd φ k).eqLocus (MonoidHom.id _))) =
      (LinearMap.det (P.frobenius.toIntLinearMap - LinearMap.id)).natAbs := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.splitting.rootDatum.toLinearMap
  obtain ⟨hfin, hne⟩ := finite_coinvariants hφ P
  rw [← Nat.card_congr (Equiv.ofBijective _ (torusHom_bijective hM)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    ← card_coinvariants_eq fun _ => eq_zero_of_frobenius_eq hφ' P]
  rfl

/-- Finite tori in duality have the same number of elements. -/
theorem card_fixed_eq (hM : Set.range P.point = M) (hM' : Set.range P.point' = M') :
    Nat.card (M.subgroupOf ((pointsEnd φ k).eqLocus (MonoidHom.id _))) =
      Nat.card (M'.subgroupOf ((pointsEnd φ' k).eqLocus (MonoidHom.id _))) := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.splitting'.rootDatum.toLinearMap
  rw [card_fixed hφ hφ' hM, card_fixed (P := P.symm) hφ' hφ hM',
    ← LinearMap.det_dualMap (P.symm.frobenius.toIntLinearMap - LinearMap.id),
    ← LinearMap.det_conj (P.frobenius.toIntLinearMap - LinearMap.id)
      P.splitting.rootDatum.toLinearMap.toPerfPair]
  congr 2
  refine LinearMap.ext fun z => LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := P.splitting.rootDatum.toLinearMap.toPerfPair.surjective z
  simp [P.adjoint, DualTori.symm]

end ComplementaryLemmas.TorusDuality

end
