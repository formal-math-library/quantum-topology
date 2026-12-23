import Canon.Algebra.Star.FreeStarAlgebra
import Canon.Analysis.CStarAlgebra.CStarSeminorm
import Mathlib.Analysis.Real.Sqrt

/-!
# Universal C*-algebras of generators and relations

For a set `R` of `*`-polynomials in the letters `X`, the universal unital C*-algebra
`⟨X | R⟩` is the completion of the free `*`-algebra for the largest C*-seminorm that vanishes on
`R`.  It exists exactly when the C*-seminorms vanishing on `R` are bounded at each element, which
for unitarity relations is automatic.

## Main definitions

* `CStarSeminorm.IsBoundedRelations R`: the C*-seminorms vanishing on `R` are bounded pointwise.
* `CStarSeminorm.universal hR`: their supremum.
* `UniversalCStarAlgebra hR`: the universal C*-algebra, with `gen` and `lift`.
-/

noncomputable section

universe u v

namespace CStarSeminorm

variable {X : Type u} (R : Set (FreeStarAlgebra X))

/-- The C*-seminorms on the free `*`-algebra that vanish on the relations. -/
abbrev Vanishing := {p : CStarSeminorm (FreeStarAlgebra X) // ∀ r ∈ R, p r = 0}

/-- Relations are bounded when the C*-seminorms that vanish on them are bounded at each element,
so that a universal C*-algebra exists.

See more: standard textbooks -/
def IsBoundedRelations : Prop :=
  ∀ a : FreeStarAlgebra X, BddAbove (Set.range fun p : Vanishing R => p.1 a)

/-- The zero seminorm vanishes on every set of relations. -/
def zeroVanishing : Vanishing R :=
  ⟨{  toFun := fun _ => 0
      map_zero' := rfl
      add_le' := fun _ _ => (add_zero _).ge
      neg' := fun _ => rfl
      smul' := fun _ _ => (mul_zero _).symm
      map_mul_le' := fun _ _ => (mul_zero _).ge
      map_star_mul_self' := fun _ => (zero_pow two_ne_zero).symm }, fun _ _ => rfl⟩

instance : Nonempty (Vanishing R) := ⟨zeroVanishing R⟩

variable {R} (hR : IsBoundedRelations R)

include hR in
theorem le_iSup_vanishing (p : Vanishing R) (a : FreeStarAlgebra X) :
    p.1 a ≤ ⨆ q : Vanishing R, q.1 a :=
  le_ciSup (hR a) p

/-- The supremum of the C*-seminorms that vanish on bounded relations. -/
def universal : CStarSeminorm (FreeStarAlgebra X) where
  toFun a := ⨆ p : Vanishing R, p.1 a
  map_zero' := (iSup_congr fun p => p.1.map_zero').trans ciSup_const
  add_le' a b := ciSup_le fun p =>
    (p.1.add_le' a b).trans (add_le_add (le_iSup_vanishing hR p a) (le_iSup_vanishing hR p b))
  neg' a := iSup_congr fun p => p.1.neg' a
  smul' c a := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
    exact iSup_congr fun p => p.1.smul' c a
  map_mul_le' a b := ciSup_le fun p => (p.1.map_mul_le a b).trans <|
    mul_le_mul (le_iSup_vanishing hR p a) (le_iSup_vanishing hR p b) (p.1.nonneg b)
      ((p.1.nonneg a).trans (le_iSup_vanishing hR p a))
  map_star_mul_self' a := by
    simp_rw [map_star_mul_self]
    refine le_antisymm (ciSup_le fun p => pow_le_pow_left₀ (p.1.nonneg a)
      (le_iSup_vanishing hR p a) 2) ?_
    have h0 : (0 : ℝ) ≤ ⨆ p : Vanishing R, p.1 a := Real.iSup_nonneg fun p => p.1.nonneg a
    have hb : BddAbove (Set.range fun p : Vanishing R => p.1 a ^ 2) := by
      simpa only [map_star_mul_self] using hR (star a * a)
    calc (⨆ p : Vanishing R, p.1 a) ^ 2
        ≤ Real.sqrt (⨆ p : Vanishing R, p.1 a ^ 2) ^ 2 := by
          refine pow_le_pow_left₀ h0 (ciSup_le fun p => ?_) 2
          rw [← Real.sqrt_sq (p.1.nonneg a)]
          exact Real.sqrt_le_sqrt (le_ciSup hb p)
      _ = _ := Real.sq_sqrt (Real.iSup_nonneg fun p => sq_nonneg _)

theorem universal_eq_zero {r : FreeStarAlgebra X} (hr : r ∈ R) : universal hR r = 0 := by
  change (⨆ p : Vanishing R, p.1 r) = 0
  simp [fun p : Vanishing R => p.2 r hr]

/-- The universal seminorm dominates every C*-seminorm that vanishes on the relations. -/
theorem le_universal (p : Vanishing R) (a : FreeStarAlgebra X) : p.1 a ≤ universal hR a :=
  le_iSup_vanishing hR p a

/-- Relations are bounded as soon as the C*-seminorms vanishing on them are bounded at the
generators. -/
theorem isBoundedRelations_of_gen (C : X → ℝ)
    (h : ∀ (p : Vanishing R) (x : X), p.1 (FreeStarAlgebra.gen x) ≤ C x) :
    IsBoundedRelations R := by
  intro a
  induction a using FreeStarAlgebra.induction with
  | word w =>
    induction w using FreeMonoid.inductionOn with
    | one =>
      refine ⟨1, Set.forall_mem_range.2 fun p => ?_⟩
      have h1 := p.1.map_star_mul_self (1 : FreeStarAlgebra X)
      rw [star_one, one_mul, sq] at h1
      rw [map_one]
      rcases (p.1.nonneg (1 : FreeStarAlgebra X)).eq_or_lt with h0 | h0
      · rw [← h0]; exact zero_le_one
      · exact (mul_left_cancel₀ h0.ne' (by rw [mul_one]; exact h1.symm)).le
    | of g =>
      obtain ⟨x, i⟩ := g
      refine ⟨C x, Set.forall_mem_range.2 fun p => ?_⟩
      fin_cases i
      · exact h p x
      · change p.1 (FreeStarAlgebra.word (.of (x, 1))) ≤ C x
        rw [← FreeStarAlgebra.star_gen, p.1.map_star]
        exact h p x
    | mul v w hv hw =>
      obtain ⟨c, hc⟩ := hv
      obtain ⟨d, hd⟩ := hw
      refine ⟨c * d, Set.forall_mem_range.2 fun p => ?_⟩
      rw [map_mul]
      exact (p.1.map_mul_le _ _).trans (mul_le_mul (hc ⟨p, rfl⟩) (hd ⟨p, rfl⟩) (p.1.nonneg _)
        ((p.1.nonneg _).trans (hc ⟨p, rfl⟩)))
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, Set.forall_mem_range.2 fun p =>
      (p.1.add_le' a b).trans (add_le_add (hc ⟨p, rfl⟩) (hd ⟨p, rfl⟩))⟩
  | smul t a ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨‖t‖ * c, Set.forall_mem_range.2 fun p =>
      (p.1.smul' t a).le.trans (mul_le_mul_of_nonneg_left (hc ⟨p, rfl⟩) (norm_nonneg t))⟩

end CStarSeminorm

variable {X : Type u} {R : Set (FreeStarAlgebra X)}

/-- The universal unital C*-algebra generated by `X` with the bounded relations `R`: the completion
of the free `*`-algebra for the largest C*-seminorm that vanishes on `R`.

See more: standard textbooks -/
def UniversalCStarAlgebra (hR : CStarSeminorm.IsBoundedRelations R) : Type u :=
  (CStarSeminorm.universal hR).Completion
  deriving CStarAlgebra

namespace UniversalCStarAlgebra

variable (hR : CStarSeminorm.IsBoundedRelations R)

/-- The quotient `*`-homomorphism from the free `*`-algebra. -/
def mk : FreeStarAlgebra X →⋆ₐ[ℂ] UniversalCStarAlgebra hR :=
  (CStarSeminorm.universal hR).toCompletion

/-- The generators. -/
def gen (x : X) : UniversalCStarAlgebra hR := mk hR (FreeStarAlgebra.gen x)

theorem mk_eq_zero {r : FreeStarAlgebra X} (hr : r ∈ R) : mk hR r = 0 :=
  norm_eq_zero.1 (((CStarSeminorm.universal hR).norm_toCompletion r).trans
    (CStarSeminorm.universal_eq_zero hR hr))

theorem denseRange_mk : DenseRange (mk hR) :=
  (CStarSeminorm.universal hR).denseRange_toCompletion

/-- The generators satisfy the relations. -/
theorem eval_gen_eq_mk (a : FreeStarAlgebra X) : FreeStarAlgebra.eval (gen hR) a = mk hR a :=
  DFunLike.congr_fun (FreeStarAlgebra.hom_ext fun x => FreeStarAlgebra.eval_gen _ x) a

variable {B : Type v} [CStarAlgebra B]

/-- The universal property: a family in a C*-algebra that satisfies the relations gives a
`*`-homomorphism out of the universal C*-algebra. -/
def lift (b : X → B) (hb : ∀ r ∈ R, FreeStarAlgebra.eval b r = 0) :
    UniversalCStarAlgebra hR →⋆ₐ[ℂ] B :=
  (CStarSeminorm.universal hR).extend (FreeStarAlgebra.eval b) fun a =>
    CStarSeminorm.le_universal hR ⟨.ofHom (FreeStarAlgebra.eval b), fun r hr => by
      rw [CStarSeminorm.ofHom_apply, hb r hr, norm_zero]⟩ a

theorem lift_mk (b : X → B) (hb : ∀ r ∈ R, FreeStarAlgebra.eval b r = 0)
    (a : FreeStarAlgebra X) : lift hR b hb (mk hR a) = FreeStarAlgebra.eval b a :=
  (CStarSeminorm.universal hR).extend_toCompletion _ _ a

theorem lift_gen (b : X → B) (hb : ∀ r ∈ R, FreeStarAlgebra.eval b r = 0) (x : X) :
    lift hR b hb (gen hR x) = b x :=
  (lift_mk hR b hb _).trans (FreeStarAlgebra.eval_gen b x)

/-- A `*`-homomorphism out of the universal C*-algebra is determined by the generators. -/
theorem hom_ext {φ ψ : UniversalCStarAlgebra hR →⋆ₐ[ℂ] B}
    (h : ∀ x, φ (gen hR x) = ψ (gen hR x)) : φ = ψ :=
  (CStarSeminorm.universal hR).hom_ext fun a =>
    DFunLike.congr_fun (FreeStarAlgebra.hom_ext (φ := φ.comp (mk hR)) (ψ := ψ.comp (mk hR)) h) a

end UniversalCStarAlgebra
