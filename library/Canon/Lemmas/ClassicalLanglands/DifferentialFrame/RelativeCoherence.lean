/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Modules whose characteristic variety is horizontal along some coordinates

Let `Φ` be a frame of `D` over `R` and let `Ψ` be the frame of the operators along some of its
coordinates only, for example those of `Y` on a product `Y × Z`. If the symbols of the remaining
fields are nilpotent on the graded module of a good filtration, this filtration is good over the
operators along `Y`, relative to the functions. Such a module has no torsion over the functions on
`Z`: a function that kills an element generates a stable ideal.

## Main results

* `DifferentialFrame.Filtration.IsGood.relative`: coherence over the relative operators.
* `DifferentialFrame.eq_zero_of_coeff_smul_eq_zero`: no torsion over the parameters.
-/

noncomputable section

open MvPolynomial

universe u

/-- A finitely generated module on which all other variables are nilpotent is finitely generated
over the polynomials in some of the variables. -/
theorem Module.Finite.of_rename {R σ τ N : Type*} [CommRing R] [Finite τ] [AddCommGroup N]
    [Module (MvPolynomial τ R) N] [Module (MvPolynomial σ R) N]
    [Module.Finite (MvPolynomial τ R) N] (e : σ → τ)
    (hsmul : ∀ (s : MvPolynomial σ R) (y : N), s • y = rename e s • y)
    (h : ∀ j ∉ Set.range e, X j ∈ (Module.annihilator (MvPolynomial τ R) N).radical) :
    Module.Finite (MvPolynomial σ R) N := by
  let I := Module.annihilator (MvPolynomial τ R) N
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial τ R) := (rename e).toAlgebra
  let _ : Module (MvPolynomial τ R ⧸ I) N := Module.quotientAnnihilator
  have hI : ∀ (t : MvPolynomial τ R) (y : N), Ideal.Quotient.mk I t • y = t • y := fun _ _ => rfl
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial τ R ⧸ I) N := ⟨fun s t y => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [hI, hsmul, ← mul_smul, ← hI]
    rfl⟩
  have : IsScalarTower (MvPolynomial τ R) (MvPolynomial τ R ⧸ I) N := ⟨fun s t y => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [hI, ← mul_smul, ← hI]
    rfl⟩
  have : Module.Finite (MvPolynomial τ R ⧸ I) N := Module.Finite.of_restrictScalars_finite
    (MvPolynomial τ R) _ _
  have htop : Algebra.adjoin (MvPolynomial σ R)
      (Set.range fun j => Ideal.Quotient.mk I (X j)) = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction t using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk I (C c) =
          algebraMap (MvPolynomial σ R) (MvPolynomial τ R ⧸ I) (C c) :=
        congrArg (Ideal.Quotient.mk I) (rename_C e c).symm
      exact h ▸ Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact map_add (Ideal.Quotient.mk I) p q ▸ add_mem (hp trivial) (hq trivial)
    | mul_X p j hp =>
      exact map_mul (Ideal.Quotient.mk I) p _ ▸
        mul_mem (hp trivial) (Algebra.subset_adjoin ⟨j, rfl⟩)
  have : Module.Finite (MvPolynomial σ R) (MvPolynomial τ R ⧸ I) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← htop]
    refine fg_adjoin_of_finite (Set.finite_range _) ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have h : Ideal.Quotient.mk I (X (e i)) =
          algebraMap (MvPolynomial σ R) (MvPolynomial τ R ⧸ I) (X i) :=
        congrArg (Ideal.Quotient.mk I) (rename_X e i).symm
      show IsIntegral _ (Ideal.Quotient.mk I (X (e i)))
      rw [h]
      exact isIntegral_algebraMap
    · obtain ⟨k, hk⟩ := h j hj
      exact ⟨Polynomial.X ^ k, Polynomial.monic_X_pow k, by
        rw [Polynomial.eval₂_X_pow, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hk⟩
  exact Module.Finite.trans (MvPolynomial τ R ⧸ I) N

namespace DifferentialFrame

variable {R : Type u} {D E M : Type*} [CommRing R] [Ring D] [Ring E] [AddCommGroup M]
  [Module D M] [Module E M] {n m : ℕ} {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame R E m}
  {e : Fin m → Fin n}

/-- Operators along some of the coordinates act through their normal forms. -/
theorem nf_smul_eq_rename (hcoeff : ∀ f (x : M), Ψ.coeff f • x = Φ.coeff f • x)
    (hop : ∀ i (x : M), Ψ.op i • x = Φ.op (e i) • x) (s : MvPolynomial (Fin m) R) (x : M) :
    Ψ.nf s • x = Φ.nf (rename e s) • x := by
  induction s using MvPolynomial.induction_on generalizing x with
  | C c => rw [nf_C, rename_C, nf_C, hcoeff]
  | add p q hp hq => rw [map_add, add_smul, hp, hq, map_add, map_add, add_smul]
  | mul_X p i hp => rw [nf_mul_X, mul_smul, hp, hop, map_mul, rename_X, nf_mul_X, mul_smul]

/-- Renaming of the variables keeps the degree. -/
theorem rename_mem_polyLT {d : ℕ} {s : MvPolynomial (Fin m) R} (hs : s ∈ polyLT R m d) :
    rename e s ∈ polyLT R n d :=
  polyLT_induction (P := fun s => rename e s ∈ polyLT R n d) (by simp)
    (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun α c hα => by
      rw [rename_monomial]
      exact monomial_mem_polyLT _ (by simpa [Finsupp.degree_mapDomain] using hα)) hs

namespace Filtration

/-- A filtration of a module over `D` as one over the operators along some of the coordinates. -/
def relative (hcoeff : ∀ f (x : M), Ψ.coeff f • x = Φ.coeff f • x)
    (hop : ∀ i (x : M), Ψ.op i • x = Φ.op (e i) • x) (G : Φ.Filtration M) : Ψ.Filtration M where
  level := G.level
  level_zero := G.level_zero
  mono' := G.mono'
  exhaustive := G.exhaustive
  smul_mem' := by
    rintro a j _ x ⟨s, hs, rfl⟩ hx
    exact (nf_smul_eq_rename hcoeff hop s x).symm ▸
      G.smul_mem' (Φ.nf_mem_orderLT (rename_mem_polyLT hs)) hx

variable (hcoeff : ∀ f (x : M), Ψ.coeff f • x = Φ.coeff f • x)
  (hop : ∀ i (x : M), Ψ.op i • x = Φ.op (e i) • x) (G : Φ.Filtration M)

/-- The graded module does not depend on the operators that act. -/
def grRelative : G.Gr ≃+ (G.relative hcoeff hop).Gr :=
  AddEquiv.refl (DirectSum ℕ fun j => G.Piece j)

/-- The identification of graded modules on classes. -/
theorem grRelative_cls (j : ℕ) (x : G.level (j + 1)) :
    G.grRelative hcoeff hop (G.cls j x) = (G.relative hcoeff hop).cls j x :=
  rfl

/-- The identification of graded modules is semilinear over the inclusion of the variables. -/
theorem grRelative_smul (s : MvPolynomial (Fin m) R) (y : G.Gr) :
    G.grRelative hcoeff hop (rename e s • y) = s • G.grRelative hcoeff hop y := by
  induction s using MvPolynomial.induction_on generalizing y with
  | C c =>
    rw [rename_C]
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [G.smul_cls (isHomogeneous_C _ c), grRelative_cls, grRelative_cls]
      refine Eq.trans ?_ ((G.relative hcoeff hop).smul_cls (isHomogeneous_C _ c) j x).symm
      exact (G.relative hcoeff hop).cls_congr rfl (by simp [hcoeff])
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | mul_X p i hp =>
    rw [map_mul, mul_smul, hp, mul_smul, rename_X]
    congr 1
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [G.smul_cls (isHomogeneous_X R _), grRelative_cls, grRelative_cls]
      refine Eq.trans ?_ ((G.relative hcoeff hop).smul_cls (isHomogeneous_X R i) j x).symm
      exact (G.relative hcoeff hop).cls_congr rfl (by simp [hop])

/-- **Coherence over the relative operators.** If the symbols of the remaining coordinate fields
are nilpotent on the graded module of a good filtration, this filtration is good over the
operators along the first coordinates alone. -/
theorem IsGood.relative {G : Φ.Filtration M} (hG : G.IsGood)
    (h : ∀ j ∉ Set.range e, X j ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical) :
    (G.relative hcoeff hop).IsGood := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let _ : Module (MvPolynomial (Fin m) R) G.Gr :=
    inferInstanceAs (Module (MvPolynomial (Fin m) R) (G.relative hcoeff hop).Gr)
  exact (Module.Finite.of_rename e (fun s y => (G.grRelative_smul hcoeff hop s y).symm) h :
    Module.Finite (MvPolynomial (Fin m) R) G.Gr)

end Filtration

/-- A function without derivatives commutes with all operators. -/
theorem commute_coeff_of_der_eq_zero {f : R} (hf : ∀ i, Ψ.der i f = 0) (P : E) :
    Commute (Ψ.coeff f) P := by
  obtain ⟨s, rfl⟩ := Ψ.nf.surjective P
  induction s using MvPolynomial.induction_on with
  | C c => rw [nf_C]; exact (Commute.all f c).map Ψ.coeff
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p i hp =>
    rw [nf_mul_X]
    exact hp.mul_right (by rw [Commute, SemiconjBy, Ψ.op_coeff, hf, map_zero, add_zero])

/-- **No torsion over the parameters.** Let a module over `D` be finitely generated over the
operators along some of the coordinates, and let `Z` be a domain of functions of the remaining ones
without stable ideals. Then no function in `Z` different from zero kills an element. -/
theorem eq_zero_of_coeff_smul_eq_zero [IsNoetherianRing R] [Module.Finite E M]
    (hcoeff : ∀ f (x : M), Ψ.coeff f • x = Φ.coeff f • x) {Z ι : Type*} [CommRing Z] [IsDomain Z]
    (κ : Z →+* R) (hκ : ∀ i h, Ψ.der i (κ h) = 0) (t : ι → Fin n) (δ : ι → Z → Z)
    (hδ : ∀ i h, Φ.der (t i) (κ h) = κ (δ i h))
    (hZ : ∀ I : Ideal Z, (∀ i, ∀ h ∈ I, δ i h ∈ I) → I ≠ ⊥ → I = ⊤) {h : Z} (hh : h ≠ 0) {x : M}
    (hx : Φ.coeff (κ h) • x = 0) : x = 0 := by
  have := DifferentialFrame.isNoetherian_of_finite (Φ := Ψ) M
  classical
  have hmul : ∀ (g h : Z) (y : M), Φ.coeff (κ (g * h)) • y = Φ.coeff (κ g) • Φ.coeff (κ h) • y :=
    fun g h y => by rw [map_mul, map_mul, mul_smul]
  -- the elements killed by a function different from zero
  let T : Submodule E M :=
    { carrier := {x | ∃ h : Z, h ≠ 0 ∧ Φ.coeff (κ h) • x = 0}
      zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
      add_mem' := by
        rintro x y ⟨h, hh, hx⟩ ⟨g, hg, hy⟩
        refine ⟨h * g, mul_ne_zero hh hg, ?_⟩
        rw [smul_add, hmul h g y, hy, smul_zero, add_zero, mul_comm, hmul, hx, smul_zero]
      smul_mem' := by
        rintro P x ⟨h, hh, hx⟩
        refine ⟨h, hh, ?_⟩
        rw [← hcoeff, ← mul_smul, (commute_coeff_of_der_eq_zero (hκ · h) P).eq, mul_smul, hcoeff,
          hx, smul_zero] }
  have hop : ∀ i (g : Z) (x : M), Φ.op (t i) • Φ.coeff (κ g) • x =
      Φ.coeff (κ g) • Φ.op (t i) • x + Φ.coeff (κ (δ i g)) • x := fun i g x => by
    rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, hδ]
  have hT : ∀ i, ∀ x ∈ T, Φ.op (t i) • x ∈ T := by
    rintro i x ⟨g, hg, hx⟩
    refine ⟨g * g, mul_ne_zero hg hg, ?_⟩
    have h1 := hop i g x
    rw [hx, smul_zero, eq_comm, ← eq_neg_iff_add_eq_zero] at h1
    rw [hmul, h1, smul_neg, ← hmul, mul_comm, hmul, hx, smul_zero, neg_zero]
  let I : Ideal Z :=
    { carrier := {h | ∀ x ∈ T, Φ.coeff (κ h) • x = 0}
      zero_mem' := fun x _ => by rw [map_zero, map_zero, zero_smul]
      add_mem' := fun {g h} hg hh x hx => by
        rw [map_add, map_add, add_smul, hg x hx, hh x hx, add_zero]
      smul_mem' := fun g h hh x hx => by rw [smul_eq_mul, hmul, hh x hx, smul_zero] }
  have hI : I = ⊤ := by
    refine hZ I (fun i h hh x hx => ?_) ?_
    · have h1 := hop i h x
      rwa [hh x hx, smul_zero, hh _ (hT i x hx), zero_add, eq_comm] at h1
    · obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
      choose g hg hgs using fun y : s => hs.le (Submodule.subset_span y.2)
      refine (Submodule.ne_bot_iff _).2 ⟨∏ y, g y, fun x hx => ?_,
        Finset.prod_ne_zero_iff.2 fun y _ => hg y⟩
      rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨x, hx⟩ : s)), hmul, hgs ⟨x, hx⟩,
          smul_zero]
      | zero => exact smul_zero _
      | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
      | smul P x _ hx =>
        rw [← hcoeff, ← mul_smul, (commute_coeff_of_der_eq_zero (hκ · _) P).eq, mul_smul, hcoeff,
          hx, smul_zero]
  have h1 : (1 : Z) ∈ I := hI ▸ Submodule.mem_top
  have h2 := h1 x ⟨h, hh, hx⟩
  rwa [map_one, map_one, one_smul] at h2

end DifferentialFrame
