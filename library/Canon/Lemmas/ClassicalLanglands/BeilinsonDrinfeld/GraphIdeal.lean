import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Unramified

/-!
# Graphs of points on a curve with an étale coordinate

Let `A` be an `R`-algebra of finite type with a coordinate `x : A` over which it is unramified,
and let `s : A → R` be a section.  The graph `ker s` is cut out by `x - s x` away from the other
sheets: there is `e ∈ ker s` with `(1 - e) · ker s ⊆ (x - s x)`.  If the graphs of a list of
sections are cut out by their functions `x - sᵢ x` and `R[X] → A` is flat, then `A` modulo the
product of these functions is free over `R` on the powers of `x` below the number of sections.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- Nakayama: if a finitely generated ideal satisfies `J ⊆ J ^ 2 + (t)`, then `(1 - e) J ⊆ (t)`
for some `e ∈ J`. -/
theorem exists_mem_mul_mem_span_of_le_sq_sup {J : Ideal A} (hfg : J.FG) (t : A)
    (hle : J ≤ J * J ⊔ Ideal.span {t}) :
    ∃ e ∈ J, ∀ j ∈ J, (1 - e) * j ∈ Ideal.span {t} := by
  set T : Ideal A := Ideal.span {t}
  let M : Submodule A (A ⧸ T) := Submodule.map (Submodule.mkQ T) J
  have hM : M ≤ J • M := by
    have : Submodule.map (Submodule.mkQ T) (J * J ⊔ T) ≤ J • M := by
      rw [Submodule.map_sup, ← Ideal.smul_eq_mul, Submodule.map_smul'']
      refine sup_le le_rfl ?_
      rw [Submodule.mkQ_map_self]
      exact bot_le
    exact (Submodule.map_mono hle).trans this
  obtain ⟨r, hr, hrz⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J M (Submodule.FG.map _ hfg) hM
  refine ⟨1 - r, by simpa using J.neg_mem hr, fun j hj => ?_⟩
  have := hrz _ (Submodule.mem_map_of_mem hj)
  rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ] at this
  simpa using this

/-- The kernel of a section of an algebra of finite type is finitely generated. -/
theorem fg_ker_of_finiteType [Algebra.FiniteType R A] (s : A →ₐ[R] R) : (RingHom.ker s).FG := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := A)
  refine ⟨S.image fun a => a - algebraMap R A (s a), le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    simp
  · intro j hj
    set K : Ideal A := Ideal.span ↑(S.image fun a => a - algebraMap R A (s a))
    have key : ∀ a ∈ Algebra.adjoin R (S : Set A), a - algebraMap R A (s a) ∈ K := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem a ha => exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
      | algebraMap r => simp
      | add a b _ _ h h' =>
        have := K.add_mem h h'
        rwa [sub_add_sub_comm, ← map_add, ← map_add] at this
      | mul a b _ _ h h' =>
        have := K.add_mem (K.mul_mem_right b h) (K.mul_mem_left (algebraMap R A (s a)) h')
        convert this using 1
        simp only [map_mul]
        ring
    have := key j (by rw [hS]; trivial)
    simpa [RingHom.mem_ker.1 hj] using this

/-- The graph of a section of an algebra of finite type, unramified over `R[X]`, is cut out by
`x - s x` on an open subscheme containing it. -/
theorem exists_mem_ker_mul_mem_span [Algebra.FiniteType R A] (x : A)
    (hunr : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.FormallyUnramified) (s : A →ₐ[R] R) :
    ∃ e ∈ RingHom.ker s, ∀ j ∈ RingHom.ker s,
      (1 - e) * j ∈ Ideal.span {x - algebraMap R A (s x)} := by
  set J : Ideal A := RingHom.ker s with hJ
  set T : Ideal A := Ideal.span {x - algebraMap R A (s x)} with hT
  have hsub : ∀ a : A, a - algebraMap R A (s a) ∈ J := fun a => by simp [hJ]
  have hfg : J.FG := fg_ker_of_finiteType s
  -- `J = J ^ 2 + (t)`
  let N : Ideal A := J * J ⊔ T
  have hle : J ≤ N := by
    let _ : Algebra R[X] A := (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.toAlgebra
    have : Algebra.FormallyUnramified R[X] A := hunr
    let B := A ⧸ N
    let g₂ : A →ₐ[R[X]] B :=
      { toRingHom := (Ideal.Quotient.mk N).comp ((algebraMap R A).comp s.toRingHom)
        commutes' := fun p => by
          change Ideal.Quotient.mk N (algebraMap R A (s (Polynomial.aeval x p))) =
            Ideal.Quotient.mk N (Polynomial.aeval x p)
          rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algebraMap_apply,
            Ideal.Quotient.eq]
          refine le_sup_right (a := J * J) (Ideal.mem_span_singleton.2 ?_)
          rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
          have := sub_dvd_eval_sub x (algebraMap R A (s x)) (p.map (algebraMap R A))
          rwa [← dvd_neg, neg_sub] at this }
    let I : Ideal B := J.map (Ideal.Quotient.mk N)
    have hI : IsNilpotent I := ⟨2, by
      rw [pow_two, ← Ideal.map_mul, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker,
        Ideal.mk_ker]
      exact le_sup_left⟩
    have heq : IsScalarTower.toAlgHom R[X] A B = g₂ :=
      Algebra.FormallyUnramified.ext (I := I) hI fun a => by
        rw [Ideal.Quotient.eq]
        change Ideal.Quotient.mk N a - Ideal.Quotient.mk N (algebraMap R A (s a)) ∈ I
        rw [← map_sub]
        exact Ideal.mem_map_of_mem _ (hsub a)
    intro j hj
    have h := AlgHom.congr_fun heq j
    change Ideal.Quotient.mk N j = Ideal.Quotient.mk N (algebraMap R A (s j)) at h
    rw [RingHom.mem_ker.1 hj, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h
    exact h
  exact exists_mem_mul_mem_span_of_le_sq_sup hfg _ hle

/-- After inverting `g ∈ (x - s x, 1 - e)` with `s g` a unit, the extended section has kernel
inside `(x - s x)`. -/
theorem ker_le_span_of_isLocalizationAway (x e g : A) (s : A →ₐ[R] R)
    (he : e ∈ RingHom.ker s)
    (hmul : ∀ j ∈ RingHom.ker s, (1 - e) * j ∈ Ideal.span {x - algebraMap R A (s x)})
    (hg : g ∈ Ideal.span {x - algebraMap R A (s x), 1 - e})
    {A' : Type*} [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [IsLocalization.Away g A'] (s' : A' →ₐ[R] R) (hs' : ∀ a, s' (algebraMap A A' a) = s a) :
    RingHom.ker s' ≤ Ideal.span {algebraMap A A' x - algebraMap R A' (s' (algebraMap A A' x))} := by
  have ht : algebraMap A A' x - algebraMap R A' (s' (algebraMap A A' x)) =
      algebraMap A A' (x - algebraMap R A (s x)) := by
    rw [map_sub, hs', IsScalarTower.algebraMap_apply R A A']
  rw [ht]
  set T := Ideal.span {algebraMap A A' (x - algebraMap R A (s x))}
  have hmem : ∀ a ∈ Ideal.span {x - algebraMap R A (s x)}, algebraMap A A' a ∈ T := fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hu : IsUnit (algebraMap A A' g) := IsLocalization.Away.algebraMap_isUnit g
  have heT : algebraMap A A' e ∈ T := by
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hg
    refine (Ideal.unit_mul_mem_iff_mem T hu).1 ?_
    rw [← map_mul]
    refine hmem _ ?_
    have := add_mem (Ideal.mul_mem_left _ (c * e) (Ideal.subset_span
      (Set.mem_singleton (x - algebraMap R A (s x))))) (Ideal.mul_mem_left _ d (hmul e he))
    convert this using 1
    ring
  intro a ha
  obtain ⟨⟨b, ⟨y, hy⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) a
  have hbJ : b ∈ RingHom.ker s := by
    rw [RingHom.mem_ker, ← hs', ← hb, map_mul, RingHom.mem_ker.1 ha, zero_mul]
  have hb' : algebraMap A A' b ∈ T := by
    have := add_mem (hmem _ (hmul b hbJ)) (T.mul_mem_right (algebraMap A A' b) heT)
    convert this using 1
    simp [sub_mul]
  rw [← hb] at hb'
  exact (Ideal.mul_unit_mem_iff_mem T (IsLocalization.map_units A' ⟨y, hy⟩)).1 hb'

/-- The polynomial `∏ (X - sᵢ x)` of a list of sections. -/
def graphPoly (x : A) (l : List (A →ₐ[R] R)) : R[X] :=
  (l.map fun s => X - C (s x)).prod

/-- The graph polynomial of a list repeated `m` times is the `m`th power. -/
theorem graphPoly_replicate_flatten (x : A) (l : List (A →ₐ[R] R)) (m : ℕ) :
    graphPoly x (List.replicate m l).flatten = graphPoly x l ^ m := by
  induction m with
  | zero => simp [graphPoly]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, graphPoly, List.map_append,
      List.prod_append] at *
    rw [ih, pow_succ']

/-- The graph polynomial is monic. -/
theorem graphPoly_monic (x : A) (l : List (A →ₐ[R] R)) : (graphPoly x l).Monic := by
  induction l with
  | nil => simp [graphPoly]
  | cons s l ih => simpa [graphPoly] using (monic_X_sub_C (s x)).mul ih

/-- If `R[X] → A` is flat, monic polynomials in `x` are non-zero-divisors of `A`. -/
theorem isSMulRegular_aeval (x : A) (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    {p : R[X]} (hp : p.Monic) : IsSMulRegular A (Polynomial.aeval x p) := by
  let _ : Algebra R[X] A := (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.toAlgebra
  have : Module.Flat R[X] A := hflat
  have h : IsSMulRegular A p := Module.Flat.isSMulRegular_of_isRegular hp.isRegular
  exact h

/-- Every element is a polynomial in `x` of degree below the number of sections modulo the
product of the graph functions. -/
theorem exists_degreeLT_add_mul (x : A) (l : List (A →ₐ[R] R))
    (hker : ∀ s ∈ l, RingHom.ker s ≤ Ideal.span {x - algebraMap R A (s x)}) (a : A) :
    ∃ p ∈ Polynomial.degreeLT R l.length, ∃ b,
      a = aeval x p + aeval x (graphPoly x l) * b := by
  induction l generalizing a with
  | nil => exact ⟨0, zero_mem _, a, by simp [graphPoly]⟩
  | cons s l ih =>
    have hmem : a - algebraMap R A (s a) ∈ RingHom.ker s := by simp
    obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton'.1 (hker s (by simp) hmem)
    obtain ⟨p, hp, b, rfl⟩ := ih (fun t ht => hker t (by simp [ht])) a₁
    refine ⟨C (s a) + (X - C (s x)) * p, ?_, b, ?_⟩
    · rw [Polynomial.mem_degreeLT] at *
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact degree_C_le.trans_lt (by simp; exact_mod_cast Nat.succ_pos _)
      · refine (degree_mul_le _ _).trans_lt ?_
        calc (X - C (s x)).degree + p.degree ≤ 1 + p.degree := by
              gcongr; exact degree_X_sub_C_le _
          _ < 1 + (l.length : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hp
          _ = _ := by simp [add_comm]
    · rw [show graphPoly x (s :: l) = (X - C (s x)) * graphPoly x l from List.prod_cons,
        ← add_sub_cancel (algebraMap R A (s a)) a, ← ha₁]
      simp
      ring

/-- A polynomial of degree below the number of sections whose value at `x` is divisible by the
product of the graph functions is zero. -/
theorem eq_zero_of_aeval_eq_mul (x : A) (l : List (A →ₐ[R] R))
    (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    {p : R[X]} (hp : p ∈ Polynomial.degreeLT R l.length) {b : A}
    (h : aeval x p = aeval x (graphPoly x l) * b) : p = 0 := by
  nontriviality R
  induction l generalizing p b with
  | nil =>
    simp only [List.length_nil, Polynomial.mem_degreeLT, CharP.cast_eq_zero] at hp
    rw [← degree_eq_bot]
    exact Nat.WithBot.lt_zero_iff.1 hp
  | cons s l ih =>
    have hroot : p.eval (s x) = 0 := by
      have := congrArg s h
      rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply] at this
      simpa [graphPoly, coe_aeval_eq_eval] using this
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hroot
    rw [show graphPoly x (s :: l) = (X - C (s x)) * graphPoly x l from List.prod_cons,
      map_mul, map_mul, mul_assoc] at h
    have hq : q ∈ Polynomial.degreeLT R l.length := by
      rw [Polynomial.mem_degreeLT] at *
      rw [mul_comm, (monic_X_sub_C _).degree_mul, degree_X_sub_C] at hp
      simp only [List.length_cons, Nat.cast_succ] at hp
      exact lt_of_add_lt_add_right hp
    rw [ih hq (isSMulRegular_aeval x hflat (monic_X_sub_C (s x)) (by simpa using h)), mul_zero]

/-- **The divisor of a list of graphs is free over the base**: if the graphs are cut out by the
functions `x - sᵢ x` and `R[X] → A` is flat, then `A / ∏ (x - sᵢ x)` has as basis the powers of
`x` below the number of sections. -/
theorem quotient_graphPoly_bijective (x : A) (l : List (A →ₐ[R] R))
    (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    (hker : ∀ s ∈ l, RingHom.ker s ≤ Ideal.span {x - algebraMap R A (s x)}) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ R (Ideal.span {aeval x (graphPoly x l)})).toLinearMap ∘ₗ
        (aeval x).toLinearMap ∘ₗ (Polynomial.degreeLT R l.length).subtype) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
    exact Subtype.ext (eq_zero_of_aeval_eq_mul x l hflat p.2 (b := b)
      (by rw [mul_comm]; exact hb.symm))
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hp, b, rfl⟩ := exists_degreeLT_add_mul x l hker a
    refine ⟨⟨p, hp⟩, ?_⟩
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨-b, by simp; ring⟩)

end BeilinsonDrinfeldGrassmannian
