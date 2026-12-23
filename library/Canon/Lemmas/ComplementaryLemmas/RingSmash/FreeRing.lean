import Canon.Lemmas.ComplementaryLemmas.RingSmash.MonoidRing
import Canon.Lemmas.FurtherNotions.SphericalMonoidMaps
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Maps out of the ring spectrum of a free monoid

The space `R_0` of a ring spectrum `R` is a monoid, and a homomorphism `M → R_0` from a discrete
monoid gives a map `S[M] → R` of ring spectra.  For the free monoid on a set `A` these are the maps
of spectra `Σ^∞ A₊ → R`.

## Main results

* `ComplementaryLemmas.existsUnique_freeMonoid`
-/

open CategoryTheory FurtherTheory FurtherNotions Topology
open ComplementaryLemmas.OrthogonalSmash

noncomputable section

namespace ComplementaryLemmas

/-- The monoid `R_0` of a ring spectrum `R`. -/
abbrev levelZeroMonoid (R : OrthogonalRing) : Monoid (R.X 0) where
  mul := R.μ 0 0 0 rfl
  one := R.ι
  mul_assoc := R.μ_assoc 0 0 0 0 0 rfl rfl
  one_mul x := (R.μ_unit 0 x).1
  mul_one x := (R.μ_unit 0 x).2

variable {M : Type} {R : OrthogonalRing}

/-- The map `Sⁿ × M₊ → R_n`, `(v, a) ↦ σ(f(a), v)`, for a map `f : M → R_0`. -/
def extendLevel (f : M → R.X 0) (n : ℕ) (q : OnePoint (Fin n → ℝ) × (M ⊕ Unit)) : R.X n :=
  q.2.elim (fun a => R.σ 0 n n (Nat.zero_add n) (f a) q.1) fun _ => R.base n

theorem extendLevel_eq_base (f : M → R.X 0) {n : ℕ} {q : OnePoint (Fin n → ℝ) × (M ⊕ Unit)}
    (h : q.1 = OnePoint.infty ∨ q.2 = .inr ()) : extendLevel f n q = R.base n := by
  obtain ⟨v, a | a⟩ := q
  · obtain rfl : v = OnePoint.infty := h.resolve_right nofun
    exact R.σ_infty 0 n n _ _
  · rfl

variable [Monoid M] [TopologicalSpace M] [DiscreteTopology M]

/-- The map `S[M] → R` of ring spectra that a homomorphism `M → R_0` gives. -/
def monoidRingLift (f : M → R.X 0) (h₁ : f 1 = R.ι)
    (hf : ∀ a b, f (a * b) = R.μ 0 0 0 rfl (f a) (f b)) : discreteMonoidRing M ⟶ R where
  f n := Quot.lift (extendLevel f n) fun p q h =>
    (extendLevel_eq_base f h.1).trans (extendLevel_eq_base f h.2).symm
  continuous_f n := continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun a => by
    obtain a | a := a
    · exact (R.continuous_σ 0 n n _).comp (continuous_const.prodMk continuous_id)
    · exact continuous_const)
  f_base n := extendLevel_eq_base f (Or.inl rfl)
  f_act n A := Quot.ind fun q => by
    obtain ⟨v, a | a⟩ := q
    · exact (congrArg (R.σ 0 n n _ · _) (R.act_one 0 _)).symm.trans
        (R.σ_equivariant 0 n n _ 1 A A (RingSpectrumUnit.eq_reindex _ _) _ _)
    · exact (R.act_base n A).symm
  f_σ n m k h := Quot.ind fun q v => by
    obtain ⟨w, a | a⟩ := q
    · refine Eq.trans ?_ (R.σ_eq_μ n m k h _ v).symm
      refine Eq.trans ?_ (SphericalMonoidRing.σ_mul_σ R h (f a) R.ι w v).symm
      exact congrArg (R.σ 0 k k _ · _) (R.μ_unit 0 (f a)).2.symm
    · exact (R.σ_base n m k h v).symm
  f_μ n m k h := Quot.ind fun p => Quot.ind fun q => by
    obtain ⟨v, a | a⟩ := p <;> obtain ⟨w, b | b⟩ := q
    · refine (congrArg (R.σ 0 k k _ · _) (hf a b)).trans ?_
      exact (SphericalMonoidRing.σ_mul_σ R h (f a) (f b) v w).symm
    · exact (R.μ_base n m k h _ (R.base m)).2.symm
    · exact (R.μ_base n m k h (R.base n) _).1.symm
    · exact (R.μ_base n m k h (R.base n) _).1.symm
  f_ι := (congrArg (R.σ 0 0 0 _ · _) h₁).trans (R.σ_zero 0 _)

/-- A map of spectra `φ : Σ^∞ A₊ → R` has the values `φ(v ∧ a) = σ(φ(0 ∧ a), v)`. -/
theorem apply_point {A : Type} [TopologicalSpace A] (φ : suspension A ⟶ R.toMatrixGroupSpectrum)
    {n : ℕ} (v : OnePoint (Fin n → ℝ)) (a : A) :
    φ.f n (point v a) = R.σ 0 n n (Nat.zero_add n) (φ.f 0 (point ((0 : Fin 0 → ℝ) :) a)) v := by
  refine Eq.trans (congrArg (φ.f n) ?_) (φ.f_σ 0 n n _ _ v)
  exact congrArg (point · a) (SphereRing.sphereSmash_zero v).symm

variable (A : Type) [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace (FreeMonoid A)] [DiscreteTopology (FreeMonoid A)]

/-- The inclusion `Σ^∞ A₊ → S[M]` for the free monoid `M` on `A`. -/
def freeInclusion :
    suspension A ⟶ (discreteMonoidRing (FreeMonoid A)).toMatrixGroupSpectrum where
  f n := Quot.map (Prod.map id (Sum.map FreeMonoid.of id)) fun p q h =>
    ⟨h.1.imp id fun e => by rw [Prod.map_snd, e]; rfl,
      h.2.imp id fun e => by rw [Prod.map_snd, e]; rfl⟩
  continuous_f n := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_id.prodMap (continuous_of_discreteTopology.sumMap continuous_id)))
  f_base n := rfl
  f_act n A := Quot.ind fun _ => rfl
  f_σ n m k h := Quot.ind fun _ _ => rfl

/-- **The ring spectrum of a free monoid** is the free ring spectrum on `Σ^∞ A₊`. -/
theorem existsUnique_freeMonoid (φ : suspension A ⟶ R.toMatrixGroupSpectrum) :
    ∃! ψ : discreteMonoidRing (FreeMonoid A) ⟶ R, freeInclusion A ≫ ψ.toHom = φ := by
  let := levelZeroMonoid R
  let f (a : A) : R.X 0 := φ.f 0 (point ((0 : Fin 0 → ℝ) :) a)
  let g : FreeMonoid A →* R.X 0 := FreeMonoid.lift f
  refine ⟨monoidRingLift g (map_one g) (map_mul g), OrthogonalSpectrum.hom_ext (funext fun n =>
    funext fun x => ?_), fun ψ hψ => ringHom_ext fun n x => ?_⟩
  · obtain rfl | ⟨v, a, rfl⟩ := suspension_cases x
    · exact (extendLevel_eq_base g (q := (OnePoint.infty, .inr ())) (Or.inl rfl)).trans
        (φ.f_base n).symm
    · refine Eq.trans ?_ (apply_point φ v a).symm
      exact congrArg (R.σ 0 n n _ · v) (FreeMonoid.lift_eval_of f a)
  · let g' : FreeMonoid A →* R.X 0 :=
      { toFun := fun w => ψ.f 0 (point ((0 : Fin 0 → ℝ) :) w)
        map_one' := ψ.f_ι
        map_mul' := fun a b => by
          refine Eq.trans (congrArg (ψ.f 0) ?_) (ψ.f_μ 0 0 0 rfl (point ((0 : Fin 0 → ℝ) :) a)
            (point ((0 : Fin 0 → ℝ) :) b))
          exact congrArg (point · (a * b)) (SphereRing.sphereSmash_zero _).symm }
    have hg : g' = g := FreeMonoid.hom_eq fun a =>
      (congrArg (fun φ => φ.f 0 (point ((0 : Fin 0 → ℝ) :) a)) hψ).trans
        (FreeMonoid.lift_eval_of f a).symm
    obtain rfl | ⟨v, w, rfl⟩ := suspension_cases x
    · exact (ψ.f_base n).trans
        (extendLevel_eq_base g (q := (OnePoint.infty, .inr ())) (Or.inl rfl)).symm
    · exact (apply_point ψ.toHom v w).trans
        (congrArg (fun f : FreeMonoid A →* R.X 0 => R.σ 0 n n (Nat.zero_add n) (f w) v) hg)

end ComplementaryLemmas
