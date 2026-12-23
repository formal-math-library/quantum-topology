/-
Shifts of contravariant dg functors and of their pairings.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.SplitPairing

/-!
# Shifted pairings

A map of degree `k` of contravariant dg functors that commutes with the differentials up to
`(-1) ^ k` is a map into a shifted functor.

* `ChainFactorization.DerivedExtension.shiftFunctor`: the functor `X` with degrees raised by `k`.
* `ChainFactorization.DerivedExtension.Pairing.shift`: the pairing of shifted functors.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- The contravariant dg functor `X` with degrees raised by `k`. The differential is multiplied by
`(-1) ^ k`. -/
@[reducible]
def shiftFunctor (X : ContravariantFunctor.{u, u, u, u} R A) (k : ℤ) :
    ContravariantFunctor.{u, u, u, u} R A where
  obj := X.obj
  deg a n := X.deg a (n - k)
  decomposition a := (GComplex.shift (ofFamily X.toComplexFamily a) k).decomposition
  d a := koszul R k • X.d a
  d_mem {a n x} hx := by
    rw [LinearMap.smul_apply, show n - 1 - k = n - k - 1 by ring]
    exact Submodule.smul_mem _ _ (X.d_mem hx)
  d_d x := by simp [X.d_d]
  act := X.act
  act_mem {a a' p q φ x} hφ hx := by
    rw [show p + q - k = p + (q - k) by ring]
    exact X.act_mem hφ hx
  d_act {a a' q} φ x hx := by
    simp only [LinearMap.smul_apply, X.d_act _ hx, map_smul, smul_add, negOnePow_smul (R := R),
      smul_smul, ← koszul_add]
    exact congrArg (fun t => _ + koszul R t • _) (by ring)
  act_id := X.act_id
  act_comp := X.act_comp

/-- A transformation of contravariant dg functors as one of shifted functors. -/
def shiftHom {X Y : ContravariantFunctor.{u, u, u, u} R A} (r : ContravariantFunctor.Hom X Y)
    (k : ℤ) : ContravariantFunctor.Hom (shiftFunctor X k) (shiftFunctor Y k) where
  app := r.app
  app_mem h := r.app_mem h
  d_app x := by simp [r.d_app]
  app_act := r.app_act

/-- Differentials may be multiplied by the same sign. -/
theorem isHomologyIso_smul {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N} (h : IsHomologyIso dM dN f)
    (k : ℤ) : IsHomologyIso (koszul R k • dM) (koszul R k • dN) f := by
  have hk : ∀ {P : Type u} [AddCommGroup P] [Module R P] (x : P),
      koszul R k • koszul R k • x = x := fun x => by rw [smul_smul, koszul_self, one_smul]
  refine ⟨by rw [LinearMap.comp_smul, h.1, LinearMap.smul_comp], fun x hx ⟨y, hy⟩ => ?_,
    fun z hz => ?_⟩
  · obtain ⟨w, hw⟩ := h.2.1 x (by rw [← hk (dM x), ← LinearMap.smul_apply, hx, smul_zero])
      ⟨koszul R k • y, by rw [map_smul, ← hy, LinearMap.smul_apply]⟩
    exact ⟨koszul R k • w, by rw [LinearMap.smul_apply, map_smul, hk, hw]⟩
  · obtain ⟨x, hx, w, hw⟩ := h.2.2 z (by rw [← hk (dN z), ← LinearMap.smul_apply, hz, smul_zero])
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_zero],
      koszul R k • w, by rw [LinearMap.smul_apply, map_smul, hk, hw]⟩

/-- The pairing of shifted functors. -/
def Pairing.shift {X X' X'' : ContravariantFunctor.{u, u, u, u} R A} (π : Pairing X X' X'')
    (k k' : ℤ) : Pairing (shiftFunctor X k) (shiftFunctor X' k') (shiftFunctor X'' (k + k')) where
  mul a a' := π.mul a a' ∘ₗ (GComplex.shift (ofFamily X.toComplexFamily a) k).scale
    fun n => koszul R (k' * n)
  mul_mem {a a' p q x y} hx hy := by
    rw [LinearMap.comp_apply, scale_apply (GComplex.shift (ofFamily X.toComplexFamily a) k) _ hx,
      map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    show _ ∈ X''.deg _ (p + q - (k + k'))
    rw [show p + q - (k + k') = p - k + (q - k') by ring]
    exact π.mul_mem hx hy
  d_mul {a a' p x} y hx := by
    have hdx : X.d a x ∈ (GComplex.shift (ofFamily X.toComplexFamily a) k).deg (p - 1) :=
      (GComplex.shift (ofFamily X.toComplexFamily a) k).d_mem hx
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      scale_apply (GComplex.shift (ofFamily X.toComplexFamily a) k) _ hx,
      scale_apply (GComplex.shift (ofFamily X.toComplexFamily a) k) _ hdx, π.d_mul y hx, smul_add,
      smul_smul, ← koszul_add]
    exact congrArg₂ (· • _ + · • _) (koszul_congr ⟨k', by ring⟩) (koszul_congr ⟨0, by ring⟩)
  mul_act {a b a' b' p q φ} ψ x {y} hφ hy := by
    refine (GComplex.shift (ofFamily X.toComplexFamily b) k).induction (P := fun x =>
      (π.mul a a' ∘ₗ (GComplex.shift (ofFamily X.toComplexFamily a) k).scale
        fun n => koszul R (k' * n)) (X.act φ x) (X'.act ψ y) = koszul R (p * q) •
          X''.act (tensorHom φ ψ) ((π.mul b b' ∘ₗ
            (GComplex.shift (ofFamily X.toComplexFamily b) k).scale
              fun n => koszul R (k' * n)) x y))
      (by simp) (fun {n x} hx => ?_) (fun x x' h h' => by
        simp only [map_add, LinearMap.add_apply, smul_add, h, h']) x
    have hφx : X.act φ x ∈ (GComplex.shift (ofFamily X.toComplexFamily a) k).deg (p + n) := by
      show _ ∈ X.deg a (p + n - k)
      rw [show p + n - k = p + (n - k) by ring]
      exact X.act_mem hφ hx
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      scale_apply (GComplex.shift (ofFamily X.toComplexFamily b) k) _ hx,
      scale_apply (GComplex.shift (ofFamily X.toComplexFamily a) k) _ hφx,
      π.mul_act ψ x hφ hy, smul_smul, ← koszul_add]
    exact congrArg (· • _) (koszul_congr ⟨0, by ring⟩)

section Functor

variable {B : Type u} [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] {f : DGSymmetricMonoidalFunctor R A B}
  {X X' X'' : ContravariantFunctor.{u, u, u, u} R A}
  {Y Y' Y'' : ContravariantFunctor.{u, u, u, u} R B}

/-- A transformation over a functor as one of shifted functors. -/
def shiftOver (r : ContravariantFunctor.Hom X (precomp f Y)) (k : ℤ) :
    ContravariantFunctor.Hom (shiftFunctor X k) (precomp f (shiftFunctor Y k)) :=
  shiftHom r k

/-- Transformations over a functor that respect pairings respect the shifted ones. -/
theorem Pairing.shift_comp (s : Splitting f) (π : Pairing X X' X'') (ρ : Pairing Y Y' Y'')
    {r : ContravariantFunctor.Hom X (precomp f Y)} {r' : ContravariantFunctor.Hom X' (precomp f Y')}
    {r'' : ContravariantFunctor.Hom X'' (precomp f Y'')}
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      Y''.act (s.ν a a') (ρ.mul (f.obj a) (f.obj a') (r.app a x) (r'.app a' x'))) (k k' : ℤ)
    (a a' : A) (x : X.obj a) (x' : X'.obj a') :
    (shiftOver r'' (k + k')).app (tensorObj a a') ((π.shift k k').mul a a' x x') =
      (shiftFunctor Y'' (k + k')).act (s.ν a a') ((ρ.shift k k').mul (f.obj a) (f.obj a')
        ((shiftOver r k).app a x) ((shiftOver r' k').app a' x')) := by
  refine (h a a' _ x').trans (congrArg (fun y => Y''.act (s.ν a a') (ρ.mul _ _ y _)) ?_)
  refine LinearMap.congr_fun ((GComplex.shift (ofFamily X.toComplexFamily a) k).hom_ext
    (f := r.app a ∘ₗ (GComplex.shift (ofFamily X.toComplexFamily a) k).scale
      fun n => koszul R (k' * n))
    (g := (GComplex.shift (ofFamily Y.toComplexFamily (f.obj a)) k).scale
      (fun n => koszul R (k' * n)) ∘ₗ r.app a) fun n x hx => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scale_apply _ _ hx, map_smul]
  exact (scale_apply (GComplex.shift (ofFamily Y.toComplexFamily (f.obj a)) k)
    (fun n => koszul R (k' * n)) (r.app_mem hx)).symm

end Functor

end ChainFactorization.DerivedExtension
