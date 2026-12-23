import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.Line

/-!
# Holonomic D-modules on a point and a line

The disjoint union of a point and an affine line has parts of different dimension.  Its functions
are a holonomic D-module, in the sense that they are finitely generated and holonomic on every open
and closed part of pure dimension (`isHolonomic_functions`).  Its differential operators are not
(`not_isHolonomic_operators`).
-/

universe u

noncomputable section

namespace ComplementaryLemmas.HolonomicParts

open CategoryTheory Algebra Polynomial

variable {k : Type u} [Field k]

/-- The functions on a point are a holonomic D-module. -/
theorem isHolonomicDModule_point
    (hk : ∀ p ∈ minimalPrimes k, ringKrullDim (k ⧸ p) = ringKrullDim k) :
    IsHolonomicDModule k k hk (ModuleCat.of (diffOp k k) k) := by
  have h1 : Function.Bijective (LinearMap.toSpanSingleton (diffOp k k) k 1) :=
    ⟨(injective_iff_map_eq_zero _).2 fun P hP =>
      Subtype.ext (LinearMap.ext_ring (f := P.1) (g := 0) hP),
      fun a => ⟨⟨lmul k k a, DirectImage.lmul_mem_diffOp a⟩, mul_one a⟩⟩
  have e := LinearEquiv.ofBijective _ h1
  have : Module.Projective (diffOp k k) k := .of_equiv e
  have : Projective (ModuleCat.of (diffOp k k) k) := (IsProjective.iff_projective k).1 this
  refine ⟨.of_surjective _ h1.2, fun j hj => HasProjectiveDimensionLT.subsingleton _ 1 j ?_ _⟩
  rw [ringKrullDim_eq_zero_of_field] at hj
  exact Nat.one_le_iff_ne_zero.2 fun h => hj (by rw [h, Nat.cast_zero])

/-- The zero module is holonomic. -/
theorem isHolonomicDModule_of_subsingleton {B : Type u} [CommRing B] [Algebra k B]
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B)
    (M : ModuleCat.{u} (diffOp k B)) [Subsingleton M] : IsHolonomicDModule k B hB M :=
  ⟨inferInstance, fun j _ => subsingleton_ext_of_isZero (ModuleCat.isZero_of_subsingleton M) _ j⟩

section Product

variable {R : Type u} [CommRing R] (C D : Type u) [CommRing C] [CommRing D] [Algebra R C]
  [Algebra R D]

/-- The first part of a disjoint union is open and closed. -/
theorem isClopen_fst : IsClopen (AlgHom.fst R C D) (0, 1) where
  surjective := Prod.fst_surjective
  idem := Prod.ext (zero_mul 0) (one_mul 1)
  ker_eq := Ideal.ext fun x => by
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hx => ⟨x, Prod.ext ?_ (one_mul x.2).symm⟩, fun ⟨c, hc⟩ => ?_⟩
    · exact Eq.trans hx (zero_mul x.1).symm
    · rw [hc]
      exact zero_mul c.1

/-- The second part of a disjoint union is open and closed. -/
theorem isClopen_snd : IsClopen (AlgHom.snd R C D) (1, 0) where
  surjective := Prod.snd_surjective
  idem := Prod.ext (one_mul 1) (zero_mul 0)
  ker_eq := Ideal.ext fun x => by
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hx => ⟨x, Prod.ext (one_mul x.1).symm ?_⟩, fun ⟨c, hc⟩ => ?_⟩
    · exact Eq.trans hx (zero_mul x.2).symm
    · rw [hc]
      exact zero_mul c.2

end Product

section Equiv

variable {R : Type u} [CommRing R] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

theorem isClopen_algEquiv (i : A ≃ₐ[R] B) : IsClopen i.toAlgHom 0 where
  surjective := i.surjective
  idem := .zero
  ker_eq := by
    rw [Ideal.span_singleton_zero]
    exact (RingHom.injective_iff_ker_eq_bot _).1 i.injective

/-- An open and closed part is determined by its idempotent. -/
def IsClopen.algEquiv {φ : A →ₐ[R] B} {ψ : A →ₐ[R] C} {e : A} (h : IsClopen φ e)
    (h' : IsClopen ψ e) : B ≃ₐ[R] C :=
  (Ideal.quotientKerAlgEquivOfSurjective h.surjective).symm.trans
    ((Ideal.quotientEquivAlgOfEq R (h.ker_eq.trans h'.ker_eq.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective h'.surjective))

/-- Open and closed parts do not change under isomorphisms. -/
theorem IsClopen.comp_algEquiv {φ : A →ₐ[R] B} {e : A} (h : IsClopen φ e) (i : C ≃ₐ[R] A) :
    IsClopen (φ.comp i.toAlgHom) (i.symm e) where
  surjective := h.surjective.comp i.surjective
  idem := h.idem.map i.symm
  ker_eq := Ideal.ext fun x => by
    have h1 : i x ∈ RingHom.ker φ ↔ i x ∈ Ideal.span {e} := by rw [h.ker_eq]
    rw [Ideal.mem_span_singleton, ← map_dvd_iff i, i.apply_symm_apply, ← Ideal.mem_span_singleton]
    exact h1

end Equiv

theorem pureDimension_of_isDomain (D : Type u) [CommRing D] [IsDomain D] :
    ∀ p ∈ minimalPrimes D, ringKrullDim (D ⧸ p) = ringKrullDim D := by
  rw [IsDomain.minimalPrimes_eq_singleton_bot]
  rintro _ rfl
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot D)

/-- The functions on every open and closed part of pure dimension of the disjoint union of a point
and a line are a holonomic D-module. -/
theorem isHolonomicDModule_functions_pointAndLine [CharZero k] {B : Type u} [CommRing B]
    [Algebra k B] {φ : k × k[X] →ₐ[k] B} {e : k × k[X]} (h : IsClopen φ e)
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B) :
    IsHolonomicDModule k B hB (ModuleCat.of (diffOp k B) B) := by
  obtain ⟨a, f⟩ := e
  have h1 : IsIdempotentElem a := congrArg Prod.fst h.idem
  have h2 : IsIdempotentElem f := congrArg Prod.snd h.idem
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with rfl | rfl <;>
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2 with rfl | rfl
  · let i := (isClopen_algEquiv (AlgEquiv.refl (R := k) (A₁ := k × k[X]))).algEquiv h
    have h3 := ((isClopen_fst k k[X]).comp_algEquiv i.symm).ringKrullDim_eq hB
      (pureDimension_of_isDomain k)
    have h4 := ((isClopen_snd k k[X]).comp_algEquiv i.symm).ringKrullDim_eq hB
      (pureDimension_of_isDomain k[X])
    rw [h3, ringKrullDim_eq_zero_of_field, ringKrullDim_polynomial] at h4
    exact absurd h4 zero_ne_one
  · exact (isClopen_algEquiv ((isClopen_fst k k[X]).algEquiv h)).isHolonomicDModule_functions
      (pureDimension_of_isDomain k) hB (isHolonomicDModule_point _)
  · exact (isClopen_algEquiv ((isClopen_snd k k[X]).algEquiv h)).isHolonomicDModule_functions
      (pureDimension_of_isDomain k[X]) hB (isHolonomicDModule_line _)
  · have h3 : (0 : B) = 1 := h.map_eq_zero.symm.trans (map_one φ)
    have := subsingleton_of_zero_eq_one h3
    exact isHolonomicDModule_of_subsingleton hB (ModuleCat.of (diffOp k B) B)

/-- **The functions on the disjoint union of a point and a line are a holonomic D-module**: finitely
generated, and holonomic on every open and closed part of pure dimension. -/
theorem isHolonomic_functions [CharZero k] :
    Module.Finite (diffOp k (k × k[X])) (ModuleCat.of (diffOp k (k × k[X])) (k × k[X])) ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : k × k[X] →ₐ[k] B)
        (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B),
        Function.Surjective φ → (∃ e, IsIdempotentElem e ∧ RingHom.ker φ = Ideal.span {e}) →
          IsHolonomicDModule k B hB
            ((inverseImage φ).obj (ModuleCat.of (diffOp k (k × k[X])) (k × k[X]))) :=
  ⟨.of_surjective (LinearMap.toSpanSingleton _ (k × k[X]) 1) fun a =>
      ⟨⟨lmul k _ a, DirectImage.lmul_mem_diffOp a⟩, mul_one a⟩,
    fun _ _ _ _ hB hφ ⟨_, he, hk⟩ =>
      isHolonomicDModule_of_iso (IsClopen.functionsIso ⟨hφ, he, hk⟩).symm
        (isHolonomicDModule_functions_pointAndLine ⟨hφ, he, hk⟩ hB)⟩

/-- The differential operators on a scheme of positive dimension are not a holonomic D-module. -/
theorem not_isHolonomicDModule_operators {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Nontrivial A] (hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (h0 : ringKrullDim A ≠ 0) :
    ¬ IsHolonomicDModule R A hA (ModuleCat.of (diffOp R A) (diffOp R A)) := fun h => by
  have h1 := h.2 0 (by rw [Nat.cast_zero]; exact h0.symm)
  have h2 := Abelian.Ext.homEquiv₀.subsingleton_congr.1 h1
  have h3 : (1 : diffOp R A) = 0 :=
    congr(($(h2.elim (𝟙 _) 0)).hom (1 : diffOp R A))
  exact one_ne_zero (α := A) (congr(($h3).1 1))

/-- The differential operators on the disjoint union of a point and a line are not a holonomic
D-module. -/
theorem not_isHolonomic_operators :
    ¬ ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : k × k[X] →ₐ[k] B)
        (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B),
        Function.Surjective φ → (∃ e, IsIdempotentElem e ∧ RingHom.ker φ = Ideal.span {e}) →
          IsHolonomicDModule k B hB
            ((inverseImage φ).obj (ModuleCat.of _ (diffOp k (k × k[X])))) := fun h => by
  have h1 := isClopen_snd k k[X] (R := k)
  exact not_isHolonomicDModule_operators (pureDimension_of_isDomain k[X])
    (by rw [ringKrullDim_polynomial]; exact one_ne_zero)
    (isHolonomicDModule_of_iso h1.operatorsIso (h _ _ _ h1.surjective ⟨_, h1.idem, h1.ker_eq⟩))

end ComplementaryLemmas.HolonomicParts
