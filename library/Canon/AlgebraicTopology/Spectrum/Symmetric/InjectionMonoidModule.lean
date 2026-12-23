import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Data.ENat.Lattice
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RepresentationTheory.Rep.Res

open CategoryTheory

noncomputable section

attribute [local instance high] Rep.hV2
namespace InjectionMonoid

/-- `|f|`: least `i ≥ 0` with `f(i+1) ≠ i+1` (`ℕ`: `f i ≠ i`); `f = id` on `{1, …, |f|}`, `|1| = ⊤`.
See more: Schwede, Symmetric spectra, §8.2, unnumbered, opening notation.
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
def fixLength (f : InjectionMonoid) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : f.1 i ≠ i), (i : ℕ∞)

variable {W : Type*} [AddCommGroup W] {_ : Module ℤ W}

/-- The filtration subgroup `W^(n)`: the `x` with `f x = x` for every `f ∈ M` with `|f| ≥ n`.
See more: Schwede, Symmetric spectra, §8.2, unnumbered, opening notation.
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
def filtration (ρ : Representation ℤ InjectionMonoid W) (n : ℕ) : AddSubgroup W where
  carrier := {x | ∀ f : InjectionMonoid, (n : ℕ∞) ≤ fixLength f → ρ f x = x}
  add_mem' {a b} ha hb f hf := by rw [map_add, ha f hf, hb f hf]
  zero_mem' f _ := map_zero _
  neg_mem' {a} ha f hf := by rw [map_neg, ha f hf]

/-- The filtration of `x`: the least `n` with `x ∈ W^(n)` (`⊤` if none); ⸢exactly `n`⸣ is `= n`.
See more: Schwede, Symmetric spectra, §8.2, unnumbered, opening notation.
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
def elementFiltration (ρ : Representation ℤ InjectionMonoid W) (x : W) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : x ∈ filtration ρ n), (n : ℕ∞)

/-- `W` is tame: each `x` has an `n ≥ 0` with `f x = x` for all `f ∈ M` fixing `{1, …, n}`.
See more: Schwede, Symmetric spectra, Definition 8.1.
Catalogue: ht-def-tame-module-over-the-injection-monoid. -/
def IsTame (ρ : Representation ℤ InjectionMonoid W) : Prop :=
  ∀ x : W, ∃ n : ℕ, ∀ f : InjectionMonoid, (∀ i < n, f.1 i = i) → ρ f x = x

/-- `M` acts on `I_n = ({1, …, n} ↪ ω)` (and any `α ↪ ω`) by `f · (x₁, …, xₙ) = (f x₁, …, f xₙ)`.
See more: Schwede, Symmetric spectra, Example 8.9.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
instance instMulActionEmbedding {α : Type*} : MulAction InjectionMonoid (α ↪ ℕ) where
  smul f t := t.trans f.toEmbedding
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The tame `M`-module `P_n = ℤ I_n`, free abelian on `I_n` with `M` acting on the basis.
See more: Schwede, Symmetric spectra, Example 8.9.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
def tupleRep (n : ℕ) : Representation ℤ InjectionMonoid (MonoidAlgebra ℤ (Fin n ↪ ℕ)) :=
  Representation.ofMulAction ℤ InjectionMonoid (Fin n ↪ ℕ)

/-- `sh : M → M`, `(sh f)(1) = 1`, `(sh f)(1+i) = 1+f(i)`; in `ℕ`: `0 ↦ 0`, `i+1 ↦ f i + 1`.
See more: Schwede, Symmetric spectra, Example 8.12 (Shift).
Catalogue: ht-con-shift-homomorphism-sh-m-m-and-the-shifted-m-module-sh-w. -/
def shiftHom : InjectionMonoid →* InjectionMonoid where
  toFun f := ⟨((fun | 0 => 0 | i + 1 => f.1 i + 1) : ℕ → ℕ), show Function.Injective _ by
    rintro (_ | a) (_ | b) (h : _ = _)
    exacts [rfl, absurd h.symm (Nat.succ_ne_zero _), absurd h (Nat.succ_ne_zero _),
      congrArg (· + 1) ((show Function.Injective f.1 from f.2) (Nat.succ_injective h))]⟩
  map_one' := Subtype.ext <| funext fun i ↦ by cases i <;> rfl
  map_mul' _ _ := Subtype.ext <| funext fun i ↦ by cases i <;> rfl

/-- The shifted `M`-module `sh W`: the same abelian group, `f ∈ M` acting as `sh f`.
See more: Schwede, Symmetric spectra, Example 8.12 (Shift).
Catalogue: ht-con-shift-homomorphism-sh-m-m-and-the-shifted-m-module-sh-w. -/
def shiftRep (ρ : Representation ℤ InjectionMonoid W) : Representation ℤ InjectionMonoid W :=
  ρ.comp shiftHom

/-- The `m`-fold shift `sh^m : M → M`, `sh^m f = 1_m + f`.
See more: Schwede, Symmetric spectra, p. 178, unnumbered, continuation of Example 8.12.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
def shiftPow (m : ℕ) : InjectionMonoid →* InjectionMonoid :=
  (show Monoid.End InjectionMonoid from shiftHom) ^ m

/-- `Σ_m ⊆ M`: a permutation of `{1, …, m}` extended by the identity on the rest of `ω`.
See more: Schwede, Symmetric spectra, p. 178, unnumbered, continuation of Example 8.12.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
def permExtend (m : ℕ) : Equiv.Perm (Fin m) →* InjectionMonoid :=
  ofPerm.comp (Equiv.Perm.extendDomainHom Fin.equivSubtype)

/-- `σ + f ∈ M` for `(σ, f) ∈ Σ_m × M`: `σ` on `{1, …, m}`, `m + i ↦ m + f(i)`; `(σ + 1)(sh^m f)`.
See more: Schwede, Symmetric spectra, p. 178, unnumbered, continuation of Example 8.12.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
def blockSum (m : ℕ) : Equiv.Perm (Fin m) × InjectionMonoid →* InjectionMonoid where
  toFun p := permExtend m p.1 * shiftPow m p.2
  map_one' := by rw [Prod.fst_one, Prod.snd_one, map_one, map_one, one_mul]
  map_mul' p q := by
    have hS (k : ℕ) (f : InjectionMonoid) (i : ℕ) :
        (shiftPow k f).1 i = if i < k then i else f.1 (i - k) + k := by
      rw [show (shiftPow k : InjectionMonoid → InjectionMonoid) = (⇑shiftHom)^[k] from rfl]
      induction k generalizing i with
      | zero =>
        simp only [Function.iterate_zero, id_eq, not_lt_zero, ↓reduceIte, tsub_zero, add_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases i with _ | i
        · rw [if_pos (Nat.zero_lt_succ k)]; rfl
        · rw [Nat.add_sub_add_right]
          show ((⇑shiftHom)^[k] f).1 i + 1 = _
          rw [ih]
          split_ifs <;> omega
    have hE (σ : Equiv.Perm (Fin m)) (i : ℕ) :
        (permExtend m σ).1 i = if h : i < m then (σ ⟨i, h⟩ : ℕ) else i := by
      split_ifs with h
      exacts [σ.extendDomain_apply_subtype Fin.equivSubtype h,
        σ.extendDomain_apply_not_subtype Fin.equivSubtype h]
    have comm (σ : Equiv.Perm (Fin m)) (f : InjectionMonoid) :
        permExtend m σ * shiftPow m f = shiftPow m f * permExtend m σ := by
      refine Subtype.ext (funext fun i ↦ ?_)
      show (permExtend m σ).1 ((shiftPow m f).1 i) = (shiftPow m f).1 ((permExtend m σ).1 i)
      by_cases h : i < m
      · rw [hS m f i, if_pos h, hE σ i, dif_pos h, hS m f, if_pos (σ ⟨i, h⟩).2]
      · rw [hS m f i, if_neg h, hE σ i, dif_neg h, hS m f i, if_neg h, hE σ,
          dif_neg (Nat.not_lt.2 (Nat.le_add_left _ _))]
    show permExtend m (p.1 * q.1) * shiftPow m (p.2 * q.2) =
      permExtend m p.1 * shiftPow m p.2 * (permExtend m q.1 * shiftPow m q.2)
    rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (shiftPow m p.2), ← comm, mul_assoc]

/-- The `Σ_m`-twisted `m`-fold shift `sh^m W`, a `Σ_m × M`-module: `(σ, f) · x = sgn(σ)(σ + f) x`.
See more: Schwede, Symmetric spectra, p. 178, unnumbered, continuation of Example 8.12.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
def twistedShift (m : ℕ) (ρ : Representation ℤ InjectionMonoid W) :
    Representation ℤ (Equiv.Perm (Fin m) × InjectionMonoid) W where
  toFun p := (Equiv.Perm.sign p.1 : ℤ) • ρ (blockSum m p)
  map_one' := by simp only [Prod.fst_one, Units.val_one, map_one, one_smul]
  map_mul' p q := by
    simp only [Prod.fst_mul, map_mul, Units.val_mul]; exact (smul_mul_smul_comm _ _ _ _).symm

/-- `σ ∈ Σ_N` acting on `sh^N X` by the twisted action `sgn(σ) · (σ + 1)`, an `M`-linear map.
See more: Schwede, Symmetric spectra, p. 178, unnumbered, continuation of Example 8.12.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
def twistedShiftPerm (N : ℕ) (X : Rep ℤ InjectionMonoid) (σ : Equiv.Perm (Fin N)) :
    Rep.res (shiftPow N) X ⟶ Rep.res (shiftPow N) X :=
  Rep.ofHom
    { toLinearMap := twistedShift N X.ρ (σ, 1)
      isIntertwining' g := by
        have e : twistedShift N X.ρ (1, g) = X.ρ (shiftPow N g) := by
          simp only [twistedShift, blockSum, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, zsmul_eq_mul,
            Units.val_one, Int.cast_one, map_one, one_mul]
        have h : twistedShift N X.ρ (σ, 1) * twistedShift N X.ρ (1, g) =
            twistedShift N X.ρ (1, g) * twistedShift N X.ρ (σ, 1) := by
          rw [← map_mul, ← map_mul]; congr 1
        rw [e] at h
        exact h }

/-- `Δ(χ_{1,p}) ∈ Σ_{(p+1)n}`: `χ_{1,p}` (`1 ↦ p+1`, `i ↦ i-1`) on `p + 1` blocks of size `n`.
See more: Schwede, Symmetric spectra, Construction 6.48.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
def blockShuffle (n p : ℕ) : Equiv.Perm (Fin ((p + 1) * n)) :=
  finProdFinEquiv.permCongr ((finRotate (p + 1)).symm.prodCongr (Equiv.refl (Fin n)))

variable (V : ℤ → Rep ℤ InjectionMonoid) (n : ℕ) (k : ℤ)

/-- A graded-shifted selfmap `f : V → sh^n V[k]`: `M`-linear `f_l : V_l → sh^n V_{l+k}`.
See more: Schwede, Symmetric spectra, Construction 6.48.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
abbrev GradedShiftedSelfMap := ∀ l : ℤ, V l ⟶ Rep.res (shiftPow n) (V (l + k))

/-- The term `V(f, p)_l = sh^{pn} V_{l + pk}` of the sequence inverting a selfmap.
See more: Schwede, Symmetric spectra, Construction 6.48.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
abbrev localizationTerm (l : ℤ) (p : ℕ) : Rep ℤ InjectionMonoid :=
  Rep.res (shiftPow (p * n)) (V (l + p * k))

/-- `V(f, p) → V(f, p+1)`: `sh^{pn} f[pk]`, `(-1)^{kp}`, then `Δ(χ_{1,p})` acting on `sh^{(p+1)n}`.
See more: Schwede, Symmetric spectra, Construction 6.48.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
def localizationMap (f : GradedShiftedSelfMap V n k) (l : ℤ) (p : ℕ) :
    localizationTerm V n k l p ⟶ localizationTerm V n k l (p + 1) :=
  Rep.resMap (shiftPow (p * n)) (f (l + p * k)) ≫ eqToHom (by
      have h2 : shiftPow ((p + 1) * n) = (shiftPow n).comp (shiftPow (p * n)) := by
        rw [show (p + 1) * n = n + p * n by ring]
        exact pow_add (show Monoid.End InjectionMonoid from shiftHom) n (p * n)
      show Rep.res (shiftPow (p * n)) (Rep.res (shiftPow n) (V (l + p * k + k))) =
        Rep.res (shiftPow ((p + 1) * n)) (V (l + ((p + 1 : ℕ) : ℤ) * k))
      rw [show l + ((p + 1 : ℕ) : ℤ) * k = l + p * k + k by push_cast; ring, h2]
      all_goals rfl) ≫
    (((-1 : ℤ) ^ (k.natAbs * p)) •
      twistedShiftPerm ((p + 1) * n) (V (l + ((p + 1 : ℕ) : ℤ) * k)) (blockShuffle n p))

/-- `f⁻¹V` in degree `l`: `colim_p sh^{pn} V_{l+pk}` in `M`-modules (the internal `M`-action).
See more: Schwede, Symmetric spectra, Construction 6.48.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
def localization (f : GradedShiftedSelfMap V n k) (l : ℤ) : Rep ℤ InjectionMonoid :=
  Limits.colimit (Functor.ofSequence (localizationMap V n k f l))

end InjectionMonoid
