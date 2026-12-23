import Canon.NumberTheory.FunctionField.WeilGroup
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- An *étale covering* (revêtement étale) is a finite étale morphism of schemes `f : X ⟶ Y`.
Surjectivity is not required: the empty scheme is an étale covering of every scheme.
See more: Lafforgue, Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,
Lemme 8.8, p. 109, prose.
Catalogue: nt-def-tale-covering. -/
@[mk_iff]
class IsEtaleCovering {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop extends IsFinite f, Etale f

/-- A finite étale morphism is an étale covering.
See more: Lafforgue, Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,
Lemme 8.8, p. 109, prose.
Catalogue: nt-def-tale-covering. -/
instance {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Etale f] : IsEtaleCovering f where

end AlgebraicGeometry

namespace FunctionField

open FiniteField

variable (Fq : Type*) [Field Fq] [Fintype Fq] (p : ℕ) {F L I : Type*} [Field F] [Algebra Fq F]
  [Field L] [Algebra Fq L] [ExpChar L p] [PerfectRing L p]

/-- The *partial-Frobenius Weil group* `FWeil(η^I, η̄^I)`: the `Fq`-automorphisms `ε` of
`L = F̄^I` that fix the constants `F̄_q` (the algebraic closure of `Fq` in `L`) and restrict on
`(F^I)^perf` to a monomial `∏_i Frob_i^{n_i}` in the partial Frobenii, `(n_i) ∈ ℤ^I`. Here
`ι i : F → L` is the `i`-th factor of `F ⊗_{F_q} ⋯ ⊗_{F_q} F ⊂ F̄^I`, and the condition reads
`ε (ι i x) = Φ^{n_i} (ι i x)` with `Φ = (· ^ q)` the `q`-Frobenius of the perfect field `L`.
For `I` a singleton it is the Weil group `Weil(η, η̄) = π_1(η, η̄) ×_Ẑ ℤ`, via `σ ↦ Φ^{deg σ} σ`.
See more: Lafforgue, Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,
Remarque 8.18, p. 114.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
def partialFrobeniusWeilGroup (ι : I → F →ₐ[Fq] L) : Subgroup (L ≃ₐ[Fq] L) where
  carrier := {ε | (∀ c ∈ algebraicClosure Fq L, ε c = c) ∧
    ∃ n : I → ℤ, ∀ i x, ε (ι i x) = (frobeniusAlgEquiv Fq L p ^ n i) (ι i x)}
  one_mem' := ⟨fun _ _ => rfl, 0, fun _ _ => by rw [Pi.zero_apply, zpow_zero]⟩
  mul_mem' := by
    rintro ε δ ⟨hε, n, hn⟩ ⟨hδ, m, hm⟩
    have hc (k : ℤ) : ε * frobeniusAlgEquiv Fq L p ^ k = frobeniusAlgEquiv Fq L p ^ k * ε :=
      Commute.zpow_right (AlgEquiv.ext fun y => by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, frobeniusAlgEquiv_apply,
          frobeniusAlgEquiv_apply, map_pow]) k
    refine ⟨fun c hc => ?_, m + n, fun i x => ?_⟩
    · rw [AlgEquiv.mul_apply, hδ c hc, hε c hc]
    · rw [Pi.add_apply, AlgEquiv.mul_apply, hm, ← AlgEquiv.mul_apply, hc, AlgEquiv.mul_apply, hn,
        ← AlgEquiv.mul_apply, ← zpow_add]
  inv_mem' := by
    rintro ε ⟨hε, n, hn⟩
    have hc (k : ℤ) : ε * frobeniusAlgEquiv Fq L p ^ k = frobeniusAlgEquiv Fq L p ^ k * ε :=
      Commute.zpow_right (AlgEquiv.ext fun y => by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, frobeniusAlgEquiv_apply,
          frobeniusAlgEquiv_apply, map_pow]) k
    refine ⟨fun c hc => ?_, -n, fun i x => ?_⟩
    · rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hε c hc]
    · rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, Pi.neg_apply, ← AlgEquiv.mul_apply, hc,
        AlgEquiv.mul_apply, hn, ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        AlgEquiv.one_apply]

namespace partialFrobeniusWeilGroup

variable {Fq p} {ι : I → F →ₐ[Fq] L}

/-- The exponents `(n_i) ∈ ℤ^I` of `ε ∈ FWeil(η^I, η̄^I)`, `ε|_{(F^I)^perf} = ∏ Frob_i^{n_i}`
(a choice; unique when `F` is transcendental over `Fq`).
See more: Lafforgue, Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,
Remarque 8.18, (8.3), p. 114.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
noncomputable def exponent (ε : partialFrobeniusWeilGroup Fq p ι) : I → ℤ :=
  ε.2.2.choose

variable [Algebra.Transcendental Fq F]

variable (Fq p ι) in
/-- The morphism `(8.3)` `FWeil(η^I, η̄^I) → Weil(η, η̄)^I`: the `i`-th component of `ε` is
`Φ^{-n_i} ε` restricted to `L_i`, the algebraic closure of the `i`-th factor `ι i (F)` in `L`
(`F` acting through `ι i`); it lies in the Weil group because it acts on `F̄_q` as the `n_i`-th
power of the geometric Frobenius. `F` is transcendental over `Fq`, so `(n_i)` is unique. The
source says it is surjective, depends on `sp`, and is not injective for `#I > 1`.
See more: Lafforgue, Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,
Remarque 8.18, (8.3), p. 114.
Catalogue: nt-con-partial-frobenius-weil-group-fweil-i-i-with-identifications. -/
noncomputable def restrictToWeilGroup :
    partialFrobeniusWeilGroup Fq p ι →*
      ((i : I) → Field.weilGroup Fq (ι i).fieldRange (algebraicClosure (ι i).fieldRange L)) :=
  MonoidHom.mk' (fun ε i => ⟨(AlgEquiv.ofRingEquiv
      (f := (frobeniusAlgEquiv Fq L p ^ (-exponent ε i) * ε).toRingEquiv) fun y => by
        obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
        change (frobeniusAlgEquiv Fq L p ^ (-exponent ε i) * ε) (y : L) = y
        have hε : (ε : L ≃ₐ[Fq] L) (ι i x) = (frobeniusAlgEquiv Fq L p ^ exponent ε i) (ι i x) :=
          ε.2.2.choose_spec i x
        rw [← hx, AlgEquiv.mul_apply, hε, ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel,
          zpow_zero, AlgEquiv.one_apply]).algebraicClosure, by
      refine Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨Multiplicative.ofAdd (exponent ε i),
        AlgEquiv.ext fun y => Subtype.ext (Subtype.ext ?_)⟩)
      have hy : ((y : algebraicClosure (ι i).fieldRange L) : L) ∈ algebraicClosure Fq L :=
        (map_mem_algebraicClosure_iff
          ((algebraicClosure (ι i).fieldRange L).val.restrictScalars Fq)).2 y.2
      have hfrob (k : ℤ) (z : algebraicClosure Fq (algebraicClosure (ι i).fieldRange L)) :
          (((frobeniusAlgEquivOfAlgebraic Fq
            (algebraicClosure Fq (algebraicClosure (ι i).fieldRange L)) ^ k) z :
              algebraicClosure (ι i).fieldRange L) : L) =
            (frobeniusAlgEquiv Fq L p ^ k) ((z : algebraicClosure (ι i).fieldRange L) : L) := by
        have hn (m : ℕ) (z : algebraicClosure Fq (algebraicClosure (ι i).fieldRange L)) :
            (((frobeniusAlgEquivOfAlgebraic Fq
              (algebraicClosure Fq (algebraicClosure (ι i).fieldRange L)) ^ m) z :
                algebraicClosure (ι i).fieldRange L) : L) =
              (frobeniusAlgEquiv Fq L p ^ m) ((z : algebraicClosure (ι i).fieldRange L) : L) := by
          have h : ⇑(frobeniusAlgEquiv Fq L p) = (· ^ Fintype.card Fq) :=
            funext fun _ => frobeniusAlgEquiv_apply ..
          rw [AlgEquiv.coe_pow (frobeniusAlgEquiv Fq L p), h, pow_iterate, AlgEquiv.coe_pow,
            coe_frobeniusAlgEquivOfAlgebraic_iterate]
          rfl
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
        · rw [zpow_natCast, zpow_natCast, hn]
        · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
            AlgEquiv.aut_inv (frobeniusAlgEquiv Fq L p ^ m), AlgEquiv.eq_symm_apply, ← hn,
            ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [zpowersHom_apply, toAdd_ofAdd, geomFrobenius, inv_zpow', hfrob]
      change _ = (frobeniusAlgEquiv Fq L p ^ (-exponent ε i)) ((ε : L ≃ₐ[Fq] L) (y : L))
      rw [ε.2.1 _ hy]⟩)
    fun ε δ => by
      have hspec (η : partialFrobeniusWeilGroup Fq p ι) (i : I) (x : F) :
          (η : L ≃ₐ[Fq] L) (ι i x) = (frobeniusAlgEquiv Fq L p ^ exponent η i) (ι i x) :=
        η.2.2.choose_spec i x
      have hc (σ : L ≃ₐ[Fq] L) (k : ℤ) : Commute σ (frobeniusAlgEquiv Fq L p ^ k) :=
        Commute.zpow_right (AlgEquiv.ext fun y => by
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, frobeniusAlgEquiv_apply,
            frobeniusAlgEquiv_apply, map_pow]) k
      have huniq (i : I) {a b : ℤ} (h : ∀ x, (frobeniusAlgEquiv Fq L p ^ a) (ι i x) =
          (frobeniusAlgEquiv Fq L p ^ b) (ι i x)) : a = b := by
        obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := Fq) (A := F)
        have hy : Transcendental Fq (ι i x) := fun h' =>
          hx ((isAlgebraic_algHom_iff (ι i) (ι i).injective).1 h')
        have key (m : ℕ) (hm : (frobeniusAlgEquiv Fq L p ^ m) (ι i x) = ι i x) : m = 0 := by
          by_contra hm0
          refine hy ⟨Polynomial.X ^ Fintype.card Fq ^ m - Polynomial.X,
            X_pow_card_pow_sub_X_ne_zero Fq hm0 Fintype.one_lt_card, ?_⟩
          have h : ⇑(frobeniusAlgEquiv Fq L p) = (· ^ Fintype.card Fq) :=
            funext fun _ => frobeniusAlgEquiv_apply ..
          rw [AlgEquiv.coe_pow, h, pow_iterate] at hm
          rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
          exact hm
        have hk : (frobeniusAlgEquiv Fq L p ^ (a - b)) (ι i x) = ι i x := by
          rw [show a - b = -b + a by ring, zpow_add, AlgEquiv.mul_apply, h x,
            ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (a - b)
        · rw [hm, zpow_natCast] at hk
          have := key m hk
          omega
        · have h' : (frobeniusAlgEquiv Fq L p ^ m) (ι i x) = ι i x := by
            conv_lhs => rw [← hk]
            rw [hm, ← AlgEquiv.mul_apply, zpow_neg, zpow_natCast, mul_inv_cancel,
              AlgEquiv.one_apply]
          have := key m h'
          omega
      have hmul (i : I) : exponent (ε * δ) i = exponent ε i + exponent δ i :=
        huniq i fun x => by
          rw [← hspec, add_comm, zpow_add, AlgEquiv.mul_apply, ← hspec, Subgroup.coe_mul,
            AlgEquiv.mul_apply, hspec, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
          congr 1
          exact (hc _ _).eq
      refine funext fun i => Subtype.ext <| AlgEquiv.ext fun y => Subtype.ext ?_
      change (frobeniusAlgEquiv Fq L p ^ (-exponent (ε * δ) i) *
        ((ε : L ≃ₐ[Fq] L) * δ)) (y : L) = (frobeniusAlgEquiv Fq L p ^ (-exponent ε i) * ε)
          ((frobeniusAlgEquiv Fq L p ^ (-exponent δ i) * δ) (y : L))
      rw [hmul, neg_add, zpow_add, ← AlgEquiv.mul_apply]
      congr 1
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, (hc (ε : L ≃ₐ[Fq] L) _).eq]

end partialFrobeniusWeilGroup

end FunctionField
