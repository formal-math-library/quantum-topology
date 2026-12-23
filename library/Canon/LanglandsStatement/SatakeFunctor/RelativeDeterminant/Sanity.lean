import Canon.AlgebraicGeometry.TateModule.Determinant
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.DirectSums
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.LaurentSeries
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.NestedLattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FieldTriples
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FreeQuotients
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Isomorphisms
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Scalars
import Mathlib.RingTheory.Polynomial.Quotient
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.ExchangedSums

/-!
# Tests of the relative determinant
-/

namespace LanglandsStatement.RelativeDetSanity

universe u

open RelativeDet

open scoped TensorProduct Pointwise LaurentSeries PowerSeries

noncomputable section

section Lattices

open Polynomial

/-- A power of the ideal has to lie in a lattice, and any power may. -/
theorem isLattice_X_sq : IsLattice ℚ (Ideal.span {X}) (Ideal.span {X ^ 2} : Ideal ℚ[X]) :=
  ⟨(monic_X_pow 2).finite_quotient, inferInstance, 2, by
    rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]⟩

/-- The functions that vanish at another point are no lattice. -/
theorem not_isLattice_X_sub_one :
    ¬ IsLattice ℚ (Ideal.span {X}) (Ideal.span {X - C 1} : Ideal ℚ[X]) := by
  rintro ⟨-, -, n, h⟩
  have h := h (Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
    (Submodule.mem_top (x := 1)))
  rw [smul_eq_mul, mul_one] at h
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.1 h
  simpa using congrArg (eval 1) hp

/-- The even integers are no lattice: the quotient is not projective. -/
theorem not_isLattice_two : ¬ IsLattice ℤ (⊥ : Ideal ℤ) (Ideal.span {2} : Ideal ℤ) := by
  rintro ⟨-, h, -⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ (Ideal.span {2} : Ideal ℤ))
    LinearMap.id (Submodule.mkQ_surjective _)
  have h2 : (2 : ℤ) • Submodule.mkQ (Ideal.span {2} : Ideal ℤ) 1 = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton_self 2)
  have hs1 : s (Submodule.mkQ (Ideal.span {2} : Ideal ℤ) 1) = 0 := by
    have := congrArg s h2
    rw [map_smul, map_zero, smul_eq_mul] at this
    omega
  have h1 := LinearMap.congr_fun hs (Submodule.mkQ (Ideal.span {2} : Ideal ℤ) 1)
  rw [LinearMap.comp_apply, hs1, map_zero] at h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)
  omega

/-- Zero is no lattice in a space of infinite dimension. -/
theorem not_isLattice_bot : ¬ IsLattice ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℕ →₀ ℚ)) := by
  rintro ⟨h, -⟩
  have := Module.Finite.equiv (Submodule.quotEquivOfEqBot (⊥ : Submodule ℚ (ℕ →₀ ℚ)) rfl)
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- Zero is no lattice in the functions on another point. -/
theorem not_isLattice_of_eq_bot {L : Submodule ℚ[X] (ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X]))}
    (hL : L = ⊥) : ¬ IsLattice ℚ (Ideal.span {X}) L := by
  rintro ⟨-, -, n, h⟩
  have h := h (Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
    (Submodule.mem_top (x := Submodule.Quotient.mk 1)))
  rw [hL] at h
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  simpa using congrArg (eval 1) hp

/-- The functions on another point have no common lattice with zero. -/
theorem isEmpty_commonLattice : IsEmpty (CommonLattice ℚ (Ideal.span {X})
    (⊥ : Submodule ℚ[X] (PUnit × ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X])))) :=
  isEmpty_iff.2 fun L => not_isLattice_of_eq_bot (by
    rw [le_bot_iff.1 L.2.1, Submodule.map_bot]) L.2.2.2

/-- Zero has no common lattice with them either. -/
theorem isEmpty_commonLattice_swap : IsEmpty (CommonLattice ℚ (Ideal.span {X})
    (⊥ : Submodule ℚ[X] ((ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X])) × PUnit))) :=
  isEmpty_iff.2 fun L => not_isLattice_of_eq_bot (by
    rw [le_bot_iff.1 L.2.1, Submodule.map_bot]) L.2.2.1

/-- Their relative determinant is then zero. -/
theorem subsingleton_relativeDetLine : Subsingleton (relativeDetLine ℚ (Ideal.span {X})
    (⊥ : Submodule ℚ[X] (PUnit × ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X])))) :=
  have := isEmpty_commonLattice
  ⟨fun _ _ => Subtype.ext (funext fun L => isEmptyElim L)⟩

/-- Lattices without a common one have no canonical isomorphism with a third one. -/
theorem not_isComposite
    (γ : relativeDetLine ℚ (Ideal.span {X})
        (⊥ : Submodule ℚ[X] (PUnit × ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X]))) ⊗[ℚ]
      relativeDetLine ℚ (Ideal.span {X})
        (LinearMap.id : (ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X])) →ₗ[ℚ[X]] _).graph ≃ₗ[ℚ]
      relativeDetLine ℚ (Ideal.span {X})
        (⊥ : Submodule ℚ[X] (PUnit × ℚ[X] ⧸ (Ideal.span {X - C 1} : Ideal ℚ[X])))) :
    ¬ IsComposite γ :=
  fun ⟨_, L, _⟩ => isEmpty_commonLattice.false L

end Lattices

section Identity

variable {R A N V : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N]
  [Module R N] [IsScalarTower R A N] [AddCommGroup V] [Module A V] [Module R V]
  [IsScalarTower R A V] {J : Ideal A}

theorem exists_map_of_eq {S T : Submodule A N} (e : S = T) :
    ∃ φ : determinant R (N ⧸ S) →ₗ[R] determinant R (N ⧸ T), ∀ x hx,
      (φ ⟨classOf S x, hx⟩ : ExteriorAlgebra R (N ⧸ T)) = classOf T x := by
  subst e
  exact ⟨LinearMap.id, fun _ _ => rfl⟩

theorem exists_identity_of_eq {Γ : Submodule A (N × N)} (hΓ : ∀ p ∈ Γ, p.1 = p.2) :
    ∃ ω : relativeDetLine R J Γ, ∀ L x, classOf L.left x ∈ determinant R (N ⧸ L.left) →
      Carries ω.1 L x x := by
  have h (L : CommonLattice R J Γ) (p) (hp : p ∈ L.pairs) : p.1 = p.2 := hΓ p (L.2.1 hp)
  choose ω hω using fun L : CommonLattice R J Γ => exists_map_of_eq (R := R)
    (le_antisymm (fun v ⟨p, hp, hv⟩ => ⟨p, hp, (h L p hp).symm.trans hv⟩)
      fun v ⟨p, hp, hv⟩ => ⟨p, hp, (h L p hp).trans hv⟩ : L.left = L.right)
  refine ⟨⟨ω, fun L L' _ u hu x hx => ⟨x, ⟨hx, hω L x hx⟩, ?_⟩⟩, fun L x hx => ⟨hx, hω L x hx⟩⟩
  have : (LinearMap.snd R N N ∘ₗ L.pairs.subtype.restrictScalars R) =
      .fst R N N ∘ₗ L.pairs.subtype.restrictScalars R := LinearMap.ext fun p => (h L p p.2).symm
  rw [this]
  exact ⟨classOf_mul_mem (.fst A N N) L.2.2.1.2.1 hx hu, hω L' _ _⟩

/-- The relative determinant of a lattice with itself contains the identity. -/
theorem exists_identity (Λ : Submodule A V) : ∃ ω : relativeDetLine R J (equalPairs Λ Λ),
    ∀ L x, classOf L.left x ∈ determinant R (Λ ⧸ L.left) → Carries ω.1 L x x :=
  exists_identity_of_eq fun _ hp => Subtype.ext hp

/-- The identity is the canonical map for the same disc. -/
theorem isExtensionOf_refl {Γ : Submodule A (N × V)} :
    IsExtensionOf .id .id (.refl R (relativeDetLine R J Γ)) :=
  ⟨fun _ hp => hp, fun L => ⟨L, .refl R _, .refl R _, fun _ _ => .rfl, fun _ => rfl, fun _ => rfl,
    fun ω => (comp_determinantMap_iff (fun _ => rfl) fun _ => rfl).2 fun x y h => by
      rwa [ExteriorAlgebra.map_id, ExteriorAlgebra.map_id]⟩⟩

end Identity

section Lines

/-- The pairs of equal rational numbers. -/
abbrev diagonal : Submodule ℚ (ℚ × ℚ) :=
  LinearMap.id.graph

theorem diagonal_fst (p : ℚ × ℚ) (hp : p ∈ diagonal) (h : p.1 = 0) : p = 0 :=
  Prod.ext h (hp.trans h)

theorem diagonal_snd (p : ℚ × ℚ) (hp : p ∈ diagonal) (h : p.2 = 0) : p = 0 :=
  Prod.ext (hp.symm.trans h) h

/-- Every subspace of the agreeing pairs of finite-dimensional spaces is a common lattice. -/
def ofLe {N₀ N₁ : Type} [AddCommGroup N₀] [Module ℚ N₀] [Module.Finite ℚ N₀] [AddCommGroup N₁]
    [Module ℚ N₁] [Module.Finite ℚ N₁] {L Γ : Submodule ℚ (N₀ × N₁)} (h : L ≤ Γ) :
    CommonLattice ℚ (⊥ : Ideal ℚ) Γ :=
  ⟨L, h, ⟨inferInstance, inferInstance, 1, by simp⟩, inferInstance, inferInstance, 1, by simp⟩

/-- An element of the relative determinant that vanishes at one common lattice is zero. -/
theorem eq_zero_of_apply_eq_zero (ω : relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal)
    (h : ω.1 (ofLe le_rfl) = 0) : ω = 0 :=
  (bijective_valueAt diagonal_fst diagonal_snd (exists_common_le diagonal_fst diagonal_snd)
    (ofLe le_rfl)).1 h

/-- The unit represents no element of the determinant of a line and is carried to nothing. -/
theorem not_carries_one (ω : Family ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ))) (L y) :
    ¬ Carries ω L 1 y := fun ⟨h, _⟩ => by
  have h := h (L.left.mkQ 1)
  rw [map_one (classOf L.left), mul_one] at h
  obtain ⟨p, hp, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((ExteriorAlgebra.ι_eq_zero_iff _).1 h)
  rw [(Submodule.mem_bot ℚ).1 (L.2.1 hp)] at h
  exact zero_ne_one h

/-- No element of the relative determinant of two lines carries the unit. -/
theorem not_carries_one_of_relativeDetLine
    (ω : relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ))) (L y) : ¬ Carries ω.1 L 1 y :=
  not_carries_one ω.1 L y

/-- The spaces `0` and `0` with a common summand `ℚ` have exactly one canonical isomorphism. -/
theorem existsUnique_isExtensionOf_zero :
    ∃! e : relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (PUnit × PUnit)) ≃ₗ[ℚ]
      relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal, IsExtensionOf 0 0 e := by
  have h (p : PUnit.{1} × PUnit.{1}) : p = 0 := rfl
  have hK (S : Submodule ℚ ℚ) (hS : S = ⊤) (T : Submodule ℚ PUnit) :
      IsExtendedQuotient (0 : ℚ →ₗ[ℚ] PUnit) S T := by
    subst hS
    exact isExtendedQuotient_of_quotientEquiv 0 fun _ => rfl
  refine RelativeDet.existsUnique_isExtensionOf (fun p _ _ => h p) (fun p _ _ => h p)
    (fun L _ => ⟨L, le_rfl, fun p _ => (h p) ▸ zero_mem _⟩) diagonal_fst diagonal_snd
    (exists_common_le diagonal_fst diagonal_snd) (fun _ _ => zero_mem _) (fun L => ⟨ofLe le_rfl,
      ⟨fun p _ => (h (0, 0)) ▸ zero_mem _, hK _ ?_ _, hK _ ?_ _⟩, fun p hp _ => hp⟩) (ofLe le_rfl)
  · exact eq_top_iff.2 fun v _ => ⟨(v, v), rfl, rfl⟩
  · exact eq_top_iff.2 fun v _ => ⟨(v, v), rfl, rfl⟩

/-- The identity pushes a family to itself alone: every common lattice counts. -/
theorem isPushedBy_id_iff {ω ω' : Family ℚ (⊥ : Ideal ℚ) diagonal} :
    IsPushedBy (σ := RingHom.id ℚ) .id .id ω ω' ↔ ω = ω' := by
  refine ⟨fun h => funext fun L => LinearMap.ext fun z => ?_, fun h => h ▸ .refl (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ω⟩
  obtain ⟨L', ⟨hp, hl, -⟩, H⟩ := h L
  obtain rfl : L = L' := Subtype.ext (le_antisymm (fun p => hp p) fun p h' => by
    obtain ⟨q, hq, e⟩ := (hl.mem_iff p.1).2 ⟨p, h', rfl⟩
    have h₁ : q.2 = q.1 := L.2.1 hq
    have h₂ : p.2 = p.1 := L'.2.1 h'
    obtain rfl : q = p := Prod.ext e (h₁.trans (e.trans h₂.symm))
    exact hq)
  obtain ⟨x, hx⟩ := surjective_classOf L.left z.1
  obtain ⟨y, h₁⟩ := Carries.exists_right ω (hx ▸ z.2)
  have h₂ := H x y h₁
  rw [exteriorMap_of_id (fun _ => rfl) (fun _ => rfl), exteriorMap_of_id (fun _ => rfl)
    (fun _ => rfl)] at h₂
  obtain rfl : z = ⟨_, h₁.1⟩ := Subtype.ext hx.symm
  exact Subtype.ext (h₁.2.trans h₂.2.symm)

/-- Agreeing pairs have to stay agreeing pairs. -/
theorem not_isPushedBy_neg (ω : Family ℚ (⊥ : Ideal ℚ) diagonal)
    (ω' : Family ℚ (⊥ : Ideal ℚ) (-LinearMap.id : ℚ →ₗ[ℚ] ℚ).graph) :
    ¬ IsPushedBy (σ := RingHom.id ℚ) .id .id ω ω' := fun h => by
  obtain ⟨L', ⟨h, -⟩, -⟩ := h (ofLe le_rfl)
  have h : (1 : ℚ) = -1 := L'.2.1 (h (1, 1) rfl)
  norm_num at h

/-- Zero maps push nothing. -/
theorem not_isPushedBy_zero (ω ω' : Family ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (PUnit × ℚ))) :
    ¬ IsPushedBy (σ := RingHom.id ℚ) 0 0 ω ω' := fun h => by
  obtain ⟨L', ⟨-, -, hL⟩, -⟩ := h (ofLe le_rfl)
  obtain ⟨p, hp, h1⟩ := (hL.mem_iff 1).2 (zero_mem _)
  rw [(Submodule.mem_bot ℚ).1 hp] at h1
  exact zero_ne_one h1

/-- Zero maps identify no quotients that are not zero. -/
theorem not_isExtensionOf_zero
    (e : relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ)) ≃ₗ[ℚ]
      relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ))) : ¬ IsExtensionOf 0 0 e :=
  fun h => by
  obtain ⟨K, q, -, -, hq, -⟩ := h.2 (ofLe le_rfl)
  obtain ⟨p, hp, h1⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (q.map_eq_zero_iff.1 ((hq 1).trans (map_zero _)))
  rw [(Submodule.mem_bot ℚ).1 (K.2.1 hp)] at h1
  exact zero_ne_one h1

/-- A line on the smaller disc is not the restriction of zero, whatever the isomorphism. -/
theorem not_isExtensionOf_bot
    (e : relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ)) ≃ₗ[ℚ]
      relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (PUnit × PUnit))) : ¬ IsExtensionOf 0 0 e :=
  fun h => by
  obtain ⟨K, q, -, -, hq, -⟩ := h.2 (ofLe le_rfl)
  obtain ⟨z, hz⟩ := q.surjective (Submodule.mkQ _ 1)
  obtain ⟨v, rfl⟩ := K.left.mkQ_surjective z
  obtain ⟨p, hp, h1⟩ := (Submodule.Quotient.eq _).1 (hz.symm.trans (hq v))
  rw [(Submodule.mem_bot ℚ).1 hp] at h1
  exact zero_ne_one (h1.trans (sub_zero 1))

/-- Lattices that agree on the larger disc agree on the smaller one. -/
theorem not_isExtensionOf_id (e : relativeDetLine ℚ (⊥ : Ideal ℚ) (⊥ : Submodule ℚ (ℚ × ℚ)) ≃ₗ[ℚ]
    relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal) : ¬ IsExtensionOf .id .id e := fun h =>
  one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).1 (h.1 (1, 1) rfl)))

/-- The common lattice of three equal lines. -/
theorem isTriple_diagonal : IsTriple (LinearMap.range (LinearMap.id.prod (LinearMap.id.prod .id)))
    (ofLe (L := diagonal) (Γ := diagonal) le_rfl) (ofLe (L := diagonal) (Γ := diagonal) le_rfl)
    (ofLe (L := diagonal) (Γ := diagonal) le_rfl) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext ⟨a, b⟩
    constructor
    · intro h
      exact ⟨_, ⟨a, rfl⟩, Prod.ext rfl h.symm⟩
    · rintro ⟨_, ⟨c, rfl⟩, h⟩
      exact h ▸ rfl

theorem existsUnique_isComposite_diagonal : ∃! γ : relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal ⊗[ℚ]
    relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal ≃ₗ[ℚ] relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal,
    IsComposite γ :=
  existsUnique_isComposite_of_field diagonal_fst diagonal_snd diagonal_fst diagonal_snd diagonal_fst
    diagonal_snd isTriple_diagonal

/-- The identity composed with itself is the identity. -/
theorem exists_isComposite_identity :
    ∃ (γ : relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal ⊗[ℚ] relativeDetLine ℚ (⊥ : Ideal ℚ)
        diagonal ≃ₗ[ℚ] relativeDetLine ℚ (⊥ : Ideal ℚ) diagonal) (ω : _),
      IsComposite γ ∧ γ (ω ⊗ₜ ω) = ω ∧
        ∀ L x, classOf L.left x ∈ determinant ℚ (ℚ ⧸ L.left) → Carries ω.1 L x x := by
  refine existsUnique_isComposite_diagonal.exists.elim fun γ hγ =>
    (exists_identity_of_eq (Γ := diagonal) fun _ hp => hp.symm).elim fun ω hω => ⟨γ, ω, hγ, ?_, hω⟩
  refine (bijective_valueAt diagonal_fst diagonal_snd (exists_common_le diagonal_fst diagonal_snd)
    (ofLe le_rfl)).1 (apply_eq_of_carries fun x y hxy => ?_)
  have h := hω _ x hxy.1
  exact h.congr_right ((hγ.composesAt_of_field diagonal_fst diagonal_snd diagonal_fst diagonal_snd
    diagonal_fst diagonal_snd isTriple_diagonal _ _ _ _ _ h h).unique hxy)

end Lines

section Reduction

theorem eq_of_le_bot {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (L L' : CommonLattice R (⊥ : Ideal R) (⊥ : Submodule R (PUnit × N))) : L = L' :=
  Subtype.ext ((le_bot_iff.1 L.2.1).trans (le_bot_iff.1 L'.2.1).symm)

theorem right_eq_bot {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (L : CommonLattice R (⊥ : Ideal R) (⊥ : Submodule R (PUnit × N))) : L.right = ⊥ := by
  rw [CommonLattice.right, CommonLattice.pairs, le_bot_iff.1 L.2.1, Submodule.map_bot]

theorem classOf_injective {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (L : CommonLattice R (⊥ : Ideal R) (⊥ : Submodule R (PUnit × N))) :
    Function.Injective (classOf (R := R) L.right) :=
  ExteriorAlgebra.map_injective ⟨(L.right.quotEquivOfEqBot (right_eq_bot L)).toLinearMap,
    LinearMap.ext (L.right.quotEquivOfEqBot (right_eq_bot L)).apply_symm_apply⟩

theorem carries_algebraMap {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : Family R (⊥ : Ideal R) (⊥ : Submodule R (PUnit × N))} {L} {v : N}
    (h : Carries ω L 1 (.ι R v)) (c : R) : Carries ω L (algebraMap R _ c) (.ι R (c • v)) := by
  obtain ⟨h1, h⟩ := h
  have e : classOf (R := R) L.left (algebraMap R _ c) = c • classOf L.left 1 := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_one]
  have hx : classOf (R := R) L.left (algebraMap R _ c) ∈ determinant R (PUnit ⧸ L.left) :=
    e ▸ Submodule.smul_mem _ c h1
  have e' : (⟨_, hx⟩ : determinant R (PUnit ⧸ L.left)) = c • ⟨_, h1⟩ := Subtype.ext e
  exact ⟨hx, by rw [e', map_smul, map_smul, map_smul, ← h]; rfl⟩

/-- **Reduction modulo 2** sends the element `r` of `det(0|ℤ) = ℤ` to its residue. -/
theorem isPushedBy_reduction_iff {ω : Family ℤ (⊥ : Ideal ℤ) (⊥ : Submodule ℤ (PUnit × ℤ))}
    {ω' : Family (ZMod 2) (⊥ : Ideal (ZMod 2)) (⊥ : Submodule (ZMod 2) (PUnit × ZMod 2))}
    {L L'} {r : ℤ} {r' : ZMod 2} (h : Carries ω L 1 (.ι ℤ r))
    (h' : Carries ω' L' 1 (.ι (ZMod 2) r')) :
    IsPushedBy (σ := Int.castRingHom (ZMod 2)) 0 (Int.castRingHom (ZMod 2)).toSemilinearMap ω ω' ↔
      r' = r := by
  constructor
  · intro H
    obtain ⟨L'', -, H⟩ := H L
    obtain rfl := eq_of_le_bot L' L''
    have := H _ _ h
    rw [map_one, exteriorMap_ι] at this
    exact ((ExteriorAlgebra.ι_inj _ _ _).1 (classOf_injective _ (this.unique h'))).symm
  · rintro rfl M
    obtain rfl := eq_of_le_bot L M
    refine ⟨L', ⟨fun p hp => ?_, isExtendedQuotient_of_extends ?_ ?_ ?_,
      isExtendedQuotient_of_extends ?_ ?_ ?_⟩, fun x y hxy => ?_⟩
    · obtain rfl : p = 0 := L.2.1 hp
      exact L'.pairs.zero_mem
    · exact fun v _ => L'.left.zero_mem
    · exact Subsingleton.elim _ _
    · exact fun Q _ _ g _ => ⟨0, fun _ _ => rfl, fun v => (map_zero g).symm⟩
    · intro v hv
      rw [right_eq_bot] at hv
      obtain rfl : v = 0 := hv
      exact (map_zero (Int.castRingHom (ZMod 2))) ▸ L'.right.zero_mem
    · refine eq_top_iff.2 (le_sup_of_le_left fun v _ => ?_)
      rw [← mul_one v]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨1, map_one (Int.castRingHom (ZMod 2))⟩)
    · refine fun Q _ _ g _ => ⟨LinearMap.toSpanSingleton _ _ (g 1), fun v hv => ?_, fun v => ?_⟩
      · rw [right_eq_bot] at hv
        obtain rfl : v = 0 := hv
        exact map_zero _
      · exact (map_smulₛₗ g v 1).symm.trans (by rw [smul_eq_mul, mul_one])
    · obtain ⟨c, rfl⟩ := exists_eq_algebraMap (R := ℤ) x
      obtain rfl : .ι ℤ (c • r) = y := classOf_injective L ((carries_algebraMap h c).unique hxy)
      rw [exteriorMap_algebraMap, exteriorMap_ι, map_smulₛₗ]
      exact carries_algebraMap h' _

end Reduction

section Signs

/-- The line spanned by the first vector of `ℚ²`, which is also all of `ℚ`. -/
def firstAxis : Submodule ℚ ((ℚ × ℚ) × ℚ) :=
  LinearMap.range ((LinearMap.inl ℚ ℚ ℚ).prod .id)

theorem ι_mem_determinant {M : Type} [AddCommGroup M] [Module ℚ M] {v : M}
    (h : ∀ w, ∃ c : ℚ, w = c • v) : ExteriorAlgebra.ι ℚ v ∈ determinant ℚ M := fun w => by
  obtain ⟨c, rfl⟩ := h w
  rw [map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- The map for the smaller lattice has the larger factors on the left: what carries `e₂` to `1`
modulo `e₁` carries `e₂ ∧ e₁` to `e₁`. -/
theorem exists_carries : ∃ ω : relativeDetLine ℚ (⊥ : Ideal ℚ) firstAxis,
    Carries ω.1 (ofLe le_rfl) (ExteriorAlgebra.ι ℚ (0, 1)) 1 ∧ Carries ω.1 (ofLe bot_le)
      (ExteriorAlgebra.ι ℚ (0, 1) * ExteriorAlgebra.ι ℚ (1, 0)) (ExteriorAlgebra.ι ℚ 1) := by
  have h₀ (p) (hp : p ∈ firstAxis) (e : p.1 = 0) : p = 0 := by
    obtain ⟨v, rfl⟩ := hp
    obtain rfl : v = 0 := congrArg Prod.fst e
    exact map_zero _
  have h₁ (p) (hp : p ∈ firstAxis) (e : p.2 = 0) : p = 0 := by
    obtain ⟨v, rfl⟩ := hp
    obtain rfl : v = 0 := e
    exact map_zero _
  let L : CommonLattice ℚ (⊥ : Ideal ℚ) firstAxis := ofLe le_rfl
  have e : classOf L.left (ExteriorAlgebra.ι ℚ (0, 1)) = ExteriorAlgebra.ι ℚ (L.left.mkQ (0, 1)) :=
    ExteriorAlgebra.map_apply_ι _ _
  have hz : classOf L.left (ExteriorAlgebra.ι ℚ (0, 1)) ∈ determinant ℚ ((ℚ × ℚ) ⧸ L.left) := by
    rw [e]
    refine ι_mem_determinant fun w => ?_
    obtain ⟨w, rfl⟩ := L.left.mkQ_surjective w
    refine ⟨w.2, (Submodule.Quotient.eq _).2 ⟨((w.1, 0), w.1), ⟨w.1, rfl⟩, ?_⟩⟩
    ext <;> simp
  have hz' : (⟨_, hz⟩ : determinant ℚ ((ℚ × ℚ) ⧸ L.left)) ≠ 0 := fun h => by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (Submodule.Quotient.mk_eq_zero L.left).1
      ((ExteriorAlgebra.ι_eq_zero_iff _).1 (e.symm.trans (congrArg Subtype.val h)))
    exact zero_ne_one (congrArg Prod.snd hv)
  have h1 : (1 : ExteriorAlgebra ℚ (ℚ ⧸ L.right)) ∈ determinant ℚ (ℚ ⧸ L.right) := fun w => by
    obtain ⟨w, rfl⟩ := L.right.mkQ_surjective w
    rw [(L.right.mkQ_apply w).trans ((Submodule.Quotient.mk_eq_zero L.right).2
      ⟨((w, 0), w), ⟨w, rfl⟩, rfl⟩), map_zero, zero_mul]
  obtain ⟨f, hf⟩ : ∃ f : determinant ℚ ((ℚ × ℚ) ⧸ L.left) →ₗ[ℚ] ℚ, f ⟨_, hz⟩ = 1 := by
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ _).1 hz')
    exact ⟨(f ⟨_, hz⟩)⁻¹ • f, inv_mul_cancel₀ hf⟩
  refine (existsUnique_isCompatible h₀ h₁ (exists_common_le h₀ h₁) L
    (f.smulRight ⟨1, h1⟩)).exists.elim
    fun ω hω => ?_
  have c : Carries ω L (ExteriorAlgebra.ι ℚ (0, 1)) 1 := by
    refine ⟨hz, ?_⟩
    rw [hω.2, LinearMap.smulRight_apply, hf, one_smul, map_one]
  refine ⟨⟨ω, hω.1⟩, c, ?_⟩
  have hu : classOf ((⊥ : Submodule ℚ ((ℚ × ℚ) × ℚ)).submoduleOf L.pairs)
      (ExteriorAlgebra.ι ℚ ⟨((1, 0), 1), ⟨1, rfl⟩⟩) ∈ determinant ℚ (L.pairs ⧸ _) := by
    rw [ExteriorAlgebra.map_apply_ι]
    refine ι_mem_determinant fun w => ?_
    obtain ⟨⟨_, v, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨v, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    ext <;> simp
  have := c.mul h₁ hω.1 (L' := ofLe bot_le) bot_le hu
  rwa [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, one_mul] at this

end Signs

section Families

variable {R A V : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup V] [Module A V]
  [Module R V] [IsScalarTower R A V] {Λ₀ Λ₁ : Submodule A V} {t : A}

/-- **Two families of lattices** over `R`, each containing a multiple of the other by a power of the
parameter, have a line as relative determinant. -/
theorem invertible_of_families (ht : Function.Bijective fun v : V => t • v)
    [Module.Projective R (V ⧸ Λ₀)] [Module.Projective R (V ⧸ Λ₁)]
    [Module.Finite R (Λ₀ ⧸ (t • ⊤ : Submodule A Λ₀))]
    [Module.Finite R (Λ₁ ⧸ (t • ⊤ : Submodule A Λ₁))] {m n : ℕ} (h₀ : t ^ m • Λ₀ ≤ Λ₁)
    (h₁ : t ^ n • Λ₁ ≤ Λ₀) :
    Module.Invertible R (relativeDetLine R (Ideal.span {t}) (equalPairs Λ₀ Λ₁)) := by
  obtain ⟨L⟩ := exists_common_of_families (R := R) ht h₀ h₁
  exact invertible_relativeDetLine eq_zero_of_fst eq_zero_of_snd (exists_common_le_of_families ht) L

open PowerSeries (X)

attribute [local instance] isScalarTower_laurentSeries free_quotient_laurentLattice
  finite_quotient_laurentLattice

/-- **Laurent series** without terms of degree below `a` and `b`. -/
theorem invertible_laurentLattice (a b : ℤ) : Module.Invertible R
    (relativeDetLine R (Ideal.span {X}) (equalPairs (laurentLattice R a) (laurentLattice R b))) :=
  invertible_of_families bijective_X_smul (X_pow_smul_le (n := (b - a).toNat) (by omega))
    (X_pow_smul_le (n := (a - b).toNat) (by omega))

/-- Three such lattices have exactly one canonical isomorphism, over every ring. -/
theorem existsUnique_isComposite_laurentLattice (a b c : ℤ) :
    ∃! γ : relativeDetLine R (Ideal.span {X})
          (equalPairs (laurentLattice R a) (laurentLattice R b)) ⊗[R]
        relativeDetLine R (Ideal.span {X})
          (equalPairs (laurentLattice R b) (laurentLattice R c)) ≃ₗ[R]
      relativeDetLine R (Ideal.span {X}) (equalPairs (laurentLattice R a) (laurentLattice R c)),
      IsComposite γ :=
  existsUnique_isComposite_of_families bijective_X_smul
    (X_pow_smul_le (n := (b - a).toNat) (by omega))
    (X_pow_smul_le (n := (a - b).toNat) (by omega)) (X_pow_smul_le (n := (c - a).toNat) (by omega))
    (X_pow_smul_le (n := (a - c).toNat) (by omega))

/-- **Change of the ring**: every element has exactly one image, and the images span the line over
the new ring. -/
theorem exists_isPushedBy_coefficientMap {R' : Type u} [CommRing R'] (σ : R →+* R') (a b : ℤ) :
    ∃ p : relativeDetLine R (Ideal.span {X})
          (equalPairs (laurentLattice R a) (laurentLattice R b)) →ₛₗ[σ]
        relativeDetLine R' (Ideal.span {X})
          (equalPairs (laurentLattice R' a) (laurentLattice R' b)),
      Submodule.span R' (Set.range p) = ⊤ ∧ ∀ ω ω',
        IsPushedBy (coefficientMap σ a) (coefficientMap σ b) ω.1 ω'.1 ↔ ω' = p ω := by
  obtain ⟨L⟩ := exists_common_of_families (R := R) (bijective_X_smul (R := R))
    (X_pow_smul_le (a := a) (b := b) (n := (b - a).toNat) (by omega))
    (X_pow_smul_le (n := (a - b).toNat) (by omega))
  exact exists_isPushedBy eq_zero_of_fst eq_zero_of_snd
    (exists_common_le_of_families bijective_X_smul)
    eq_zero_of_fst eq_zero_of_snd (exists_common_le_of_families bijective_X_smul)
    (span_coefficientMap σ a) exists_isImage_coefficientMap L

end Families

section Fields

variable {F A V : Type u} [Field F] [CommRing A] [Algebra F A] {J : Ideal A} [AddCommGroup V]
  [Module A V] [Module F V] [IsScalarTower F A V] {Λ₀ Λ₁ Λ₂ K : Submodule A V}

/-- **The relative determinant of two lattices**: for every lattice contained in both it is the
space of maps between the top exterior powers of the quotients, whose dimensions need not agree. -/
theorem exists_equiv_exteriorPower (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁)
    (l₀ : IsLattice F J (K.submoduleOf Λ₀)) (l₁ : IsLattice F J (K.submoduleOf Λ₁)) {m n : ℕ}
    (hm : Module.finrank F (Λ₀ ⧸ K.submoduleOf Λ₀) = m)
    (hn : Module.finrank F (Λ₁ ⧸ K.submoduleOf Λ₁) = n) :
    ∃ e : relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F]
        (⋀[F]^m (Λ₀ ⧸ K.submoduleOf Λ₀) →ₗ[F] ⋀[F]^n (Λ₁ ⧸ K.submoduleOf Λ₁)),
      ∀ ω x y, Carries ω.1 (common h₀ h₁ l₀ l₁) x y →
        ∃ hx, (e ω ⟨classOf (K.submoduleOf Λ₀) x, hx⟩ : ExteriorAlgebra F (Λ₁ ⧸ K.submoduleOf Λ₁)) =
          classOf (K.submoduleOf Λ₁) y := by
  subst hm hn
  exact RelativeDet.exists_equiv_exteriorPower eq_zero_of_fst eq_zero_of_snd
    (exists_common_le eq_zero_of_fst eq_zero_of_snd) (common h₀ h₁ l₀ l₁) (map_fst_diagonalPairs h₁)
    (map_snd_diagonalPairs h₀)

/-- The relative determinant of two lattices is a line, whatever their index. -/
theorem finrank_relativeDetLine (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁)
    (l₀ : IsLattice F J (K.submoduleOf Λ₀)) (l₁ : IsLattice F J (K.submoduleOf Λ₁)) :
    Module.finrank F (relativeDetLine F J (equalPairs Λ₀ Λ₁)) = 1 :=
  have := invertible_relativeDetLine eq_zero_of_fst eq_zero_of_snd
    (exists_common_le eq_zero_of_fst eq_zero_of_snd) (common h₀ h₁ l₀ l₁)
  Module.Invertible.finrank_eq_one F _

/-- For a lattice `Λ₀` in `Λ₁` the relative determinant is `det(Λ₁/Λ₀)`. -/
theorem exists_equiv_of_le (h : Λ₀ ≤ Λ₁) (l : IsLattice F J (Λ₀.submoduleOf Λ₁)) {n : ℕ}
    (hn : Module.finrank F (Λ₁ ⧸ Λ₀.submoduleOf Λ₁) = n) :
    ∃ e : relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F] ⋀[F]^n (Λ₁ ⧸ Λ₀.submoduleOf Λ₁), ∀ ω y,
      Carries ω.1 (common le_rfl h (isLattice_submoduleOf_self Λ₀) l) 1 y →
        (e ω : ExteriorAlgebra F (Λ₁ ⧸ Λ₀.submoduleOf Λ₁)) = classOf (Λ₀.submoduleOf Λ₁) y := by
  refine (exists_equiv_exteriorPower le_rfl h (isLattice_submoduleOf_self Λ₀) l
    (finrank_quotient_self Λ₀) hn).elim fun e he => ?_
  refine ⟨e ≪≫ₗ .arrowCongr (exteriorPower.zeroEquiv F _) (.refl F _) ≪≫ₗ
    LinearMap.ringLmapEquivSelf F F _, fun ω y hy => ?_⟩
  obtain ⟨_, hy⟩ := he ω 1 y hy
  exact (congrArg (fun z => (e ω z).1) (Subtype.ext ((zeroEquiv_symm_apply 1).trans
    ((map_one _).trans (map_one _).symm)))).trans hy

/-- For a lattice `Λ₁` in `Λ₀` the relative determinant is the dual of `det(Λ₀/Λ₁)`. -/
theorem exists_equiv_of_ge (h : Λ₁ ≤ Λ₀) (l : IsLattice F J (Λ₁.submoduleOf Λ₀)) {n : ℕ}
    (hn : Module.finrank F (Λ₀ ⧸ Λ₁.submoduleOf Λ₀) = n) :
    ∃ e : relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F]
        Module.Dual F (⋀[F]^n (Λ₀ ⧸ Λ₁.submoduleOf Λ₀)), ∀ ω x c,
      Carries ω.1 (common h le_rfl l (isLattice_submoduleOf_self Λ₁)) x (algebraMap F _ c) →
        ∃ hx, e ω ⟨classOf (Λ₁.submoduleOf Λ₀) x, hx⟩ = c := by
  refine (exists_equiv_exteriorPower h le_rfl l (isLattice_submoduleOf_self Λ₁) hn
    (finrank_quotient_self Λ₁)).elim fun e he => ?_
  refine ⟨e ≪≫ₗ .arrowCongr (.refl F _) (exteriorPower.zeroEquiv F _), fun ω x c hx => ?_⟩
  obtain ⟨hx, hc⟩ := he ω x _ hx
  exact ⟨hx, (LinearEquiv.eq_symm_apply _).1 (Subtype.ext (hc.trans ((AlgHom.commutes _ c).trans
    (zeroEquiv_symm_apply c).symm)))⟩

/-- **Composition**: three lattices have exactly one canonical isomorphism. -/
theorem existsUnique_isComposite (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁)
    (h₂ : K ≤ Λ₂) (l₀ : IsLattice F J (K.submoduleOf Λ₀)) (l₁ : IsLattice F J (K.submoduleOf Λ₁))
    (l₂ : IsLattice F J (K.submoduleOf Λ₂)) :
    ∃! γ : relativeDetLine F J (equalPairs Λ₀ Λ₁) ⊗[F] relativeDetLine F J (equalPairs Λ₁ Λ₂) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₂), IsComposite γ :=
  existsUnique_isComposite_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd
    eq_zero_of_fst eq_zero_of_snd (isTriple_common h₀ h₁ h₂ l₀ l₁ l₂)

/-- For every lattice in all three the canonical isomorphism composes the maps of determinants,
without a sign. -/
theorem carries_of_isComposite (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (h₂ : K ≤ Λ₂)
    (l₀ : IsLattice F J (K.submoduleOf Λ₀)) (l₁ : IsLattice F J (K.submoduleOf Λ₁))
    (l₂ : IsLattice F J (K.submoduleOf Λ₂))
    {γ : relativeDetLine F J (equalPairs Λ₀ Λ₁) ⊗[F] relativeDetLine F J (equalPairs Λ₁ Λ₂) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₂)} (hγ : IsComposite γ) {ω ω' x y z}
    (hxy : Carries ω.1 (common h₀ h₁ l₀ l₁) x y) (hyz : Carries ω'.1 (common h₁ h₂ l₁ l₂) y z) :
    Carries (γ (ω ⊗ₜ ω')).1 (common h₀ h₂ l₀ l₂) x z :=
  hγ.composesAt_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst
    eq_zero_of_snd (isTriple_common h₀ h₁ h₂ l₀ l₁ l₂) _ _ _ _ _ hxy hyz

/-- **Nested lattices**: for `Λ₀ ⊂ Λ₁ ⊂ Λ₂` the composite of `y` in `det(Λ₁/Λ₀)` and `z` in
`det(Λ₂/Λ₁)` is `z ∧ y`, without a sign. -/
theorem isComposite_mul (h₀ : Λ₀ ≤ Λ₁) (h₁ : Λ₁ ≤ Λ₂) (l₀ : IsLattice F J (Λ₀.submoduleOf Λ₁))
    (l₁ : IsLattice F J (Λ₁.submoduleOf Λ₂)) (l : IsLattice F J (Λ₀.submoduleOf Λ₂))
    {γ : relativeDetLine F J (equalPairs Λ₀ Λ₁) ⊗[F] relativeDetLine F J (equalPairs Λ₁ Λ₂) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₂)} (hγ : IsComposite γ) {ω ω' y z}
    (hω : Carries ω.1 (common le_rfl h₀ (isLattice_submoduleOf_self Λ₀) l₀) 1 y)
    (hω' : Carries ω'.1 (common le_rfl h₁ (isLattice_submoduleOf_self Λ₁) l₁) 1 z) :
    Carries (γ (ω ⊗ₜ ω')).1 (common le_rfl (h₀.trans h₁) (isLattice_submoduleOf_self Λ₀) l) 1
      (z * inclusionMap F h₁ y) := by
  have h := carries_mul le_rfl h₁ h₀ (k₀ := l₀) (k₁ := l) hω'
    ((classOf_mem_congr (map_snd_diagonalPairs le_rfl)).1 hω.right_mem)
  rw [one_mul] at h
  exact hγ.composesAt_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd
    eq_zero_of_fst eq_zero_of_snd (isTriple_common le_rfl h₀ (h₀.trans h₁)
      (isLattice_submoduleOf_self Λ₀) l₀ l) _ _ _ _ _ hω
    (h.congr_left (congrArg _ (AlgHom.congr_fun ExteriorAlgebra.map_id y)))

/-- **The formula with a lattice that contains both**: `det(Λ₀|Λ₁) = det(Λ/Λ₀) ⊗ det(Λ/Λ₁)⁻¹`. Here
`a ⊗ b⁻¹` carries `u` to the `v` for which `a ∧ u = b ∧ v` modulo the intersection. -/
theorem exists_equiv_tensor_dual {Λ : Submodule A V} (h₀ : Λ₀ ≤ Λ) (h₁ : Λ₁ ≤ Λ)
    (l₀ : IsLattice F J (Λ₀.submoduleOf Λ)) (l₁ : IsLattice F J (Λ₁.submoduleOf Λ)) {m n : ℕ}
    (hm : Module.finrank F (Λ ⧸ Λ₀.submoduleOf Λ) = m)
    (hn : Module.finrank F (Λ ⧸ Λ₁.submoduleOf Λ) = n) :
    ∃ e : ⋀[F]^m (Λ ⧸ Λ₀.submoduleOf Λ) ⊗[F] Module.Dual F (⋀[F]^n (Λ ⧸ Λ₁.submoduleOf Λ)) ≃ₗ[F]
        relativeDetLine F J (equalPairs Λ₀ Λ₁),
      ∀ a ha b hb φ u v, φ ⟨classOf (Λ₁.submoduleOf Λ) b, hb⟩ = 1 →
        Carries (e (⟨classOf (Λ₀.submoduleOf Λ) a, ha⟩ ⊗ₜ φ)).1 (common inf_le_left inf_le_right
          (isLattice_submoduleOf_of_le h₀ (isLattice_inf_submoduleOf l₀ l₁))
          (isLattice_submoduleOf_of_le h₁ (isLattice_inf_submoduleOf l₀ l₁))) u v →
        classOf ((Λ₀ ⊓ Λ₁).submoduleOf Λ) (a * inclusionMap F h₀ u) =
          classOf _ (b * inclusionMap F h₁ v) := by
  refine (exists_equiv_of_le h₀ l₀ hm).elim fun e₀ he₀ =>
    (exists_equiv_of_ge h₁ l₁ hn).elim fun e₁ he₁ => ?_
  have k := isLattice_inf_submoduleOf l₀ l₁
  refine (existsUnique_isComposite (inf_le_left : Λ₀ ⊓ Λ₁ ≤ Λ₀) (inf_le_left.trans h₀) inf_le_right
    (isLattice_submoduleOf_of_le h₀ k) k (isLattice_submoduleOf_of_le h₁ k)).exists.elim
      fun γ hγ => ?_
  refine ⟨(TensorProduct.congr e₀ e₁).symm ≪≫ₗ γ, fun a ha b hb φ u v hφ huv => ?_⟩
  obtain ⟨ω₀, hω₀⟩ := e₀.surjective ⟨_, ha⟩
  obtain ⟨ω₁, rfl⟩ := e₁.surjective φ
  rw [← hω₀, LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul, e₀.symm_apply_apply,
    e₁.symm_apply_apply] at huv
  refine (exists_carries_one h₀ l₀ ω₀.1).elim fun a' h₀a => ?_
  have ea := (he₀ ω₀ a' h₀a).symm.trans (congrArg Subtype.val hω₀)
  have hb' : classOf (Λ₁.submoduleOf Λ) b ∈ determinant F (Λ ⧸ Λ₁.submoduleOf Λ) := by
    have _ := l₁.1
    rwa [determinant_eq_of_free, hn]
  refine (exists_carries_algebraMap h₁ l₁ ω₁.1 hb').elim fun c h₁b => ?_
  obtain ⟨_, hc⟩ := he₁ ω₁ b c h₁b
  obtain rfl : c = 1 := hc.symm.trans hφ
  rw [map_one] at h₁b
  refine classOf_mul_eq_of_isComposite k hγ (fun h => ?_)
    (h₀a.congr_right ((classOf_congr (map_snd_diagonalPairs le_rfl)).2 ea)) h₁b huv
  rw [h, map_zero] at hφ
  exact zero_ne_one hφ

/-- The canonical isomorphisms are associative: `γ₁₃₄ γ₁₂₃ = γ₁₂₄ γ₂₃₄` for any four of the
lattices. -/
theorem isComposite_assoc {ι : Type*} {Λ : ι → Submodule A V} (h : ∀ i, K ≤ Λ i)
    (l : ∀ i, IsLattice F J (K.submoduleOf (Λ i)))
    {γ : ∀ i j k, relativeDetLine F J (equalPairs (Λ i) (Λ j)) ⊗[F]
      relativeDetLine F J (equalPairs (Λ j) (Λ k)) ≃ₗ[F]
        relativeDetLine F J (equalPairs (Λ i) (Λ k))}
    (hγ : ∀ i j k, IsComposite (γ i j k)) (i j k m ω₁ ω₂ ω₃) :
    γ i k m (γ i j k (ω₁ ⊗ₜ ω₂) ⊗ₜ ω₃) = γ i j m (ω₁ ⊗ₜ γ j k m (ω₂ ⊗ₜ ω₃)) := by
  refine (bijective_valueAt eq_zero_of_fst eq_zero_of_snd (exists_common_le eq_zero_of_fst
    eq_zero_of_snd) (common (h i) (h m) (l i) (l m))).1 (apply_eq_of_carries fun x w hxw => ?_)
  have t i j k := isTriple_common (h i) (h j) (h k) (l i) (l j) (l k)
  have c i j k := (hγ i j k).composesAt_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst
    eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd (t i j k)
  refine (Carries.exists_right ω₁.1 ((classOf_mem_congr (t i j m).left_eq).1 hxw.1)).elim
    fun y hxy => ?_
  refine (Carries.exists_right ω₂.1 ((classOf_mem_congr (t i j k).middle_eq).1 hxy.right_mem)).elim
    fun z hyz => ?_
  refine (Carries.exists_right ω₃.1 ((classOf_mem_congr (t j k m).middle_eq).1 hyz.right_mem)).elim
    fun w' hzw => ?_
  exact (c i j m _ _ _ _ _ hxy (c j k m _ _ _ _ _ hyz hzw)).congr_right
    ((c i k m _ _ _ _ _ (c i j k _ _ _ _ _ hxy hyz) hzw).unique hxw)

/-- The identity of `det(Λ₀|Λ₀)` is a unit for the canonical isomorphisms. -/
theorem isComposite_identity (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (l₀ : IsLattice F J (K.submoduleOf Λ₀))
    (l₁ : IsLattice F J (K.submoduleOf Λ₁))
    {γ : relativeDetLine F J (equalPairs Λ₀ Λ₀) ⊗[F] relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₁)} (hγ : IsComposite γ)
    {ι : relativeDetLine F J (equalPairs Λ₀ Λ₀)}
    (hι : ∀ L x, classOf L.left x ∈ determinant F (Λ₀ ⧸ L.left) → Carries ι.1 L x x) (ω) :
    γ (ι ⊗ₜ ω) = ω := by
  have t := isTriple_common h₀ h₀ h₁ l₀ l₀ l₁
  refine (bijective_valueAt eq_zero_of_fst eq_zero_of_snd (exists_common_le eq_zero_of_fst
    eq_zero_of_snd) (common h₀ h₁ l₀ l₁)).1 (apply_eq_of_carries fun x y hxy => ?_)
  refine (Carries.exists_right ω.1 hxy.1).elim fun z hxz => ?_
  have hx := hι _ x ((classOf_mem_congr t.left_eq).1 hxy.1)
  exact hxz.congr_right ((hγ.composesAt_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst
    eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd t _ _ _ _ _ hx hxz).unique hxy)

/-- The composite of an element and its inverse is the identity, without a sign. -/
theorem isComposite_inverse (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (l₀ : IsLattice F J (K.submoduleOf Λ₀))
    (l₁ : IsLattice F J (K.submoduleOf Λ₁))
    {γ : relativeDetLine F J (equalPairs Λ₀ Λ₁) ⊗[F] relativeDetLine F J (equalPairs Λ₁ Λ₀) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₀)} (hγ : IsComposite γ) {ω ω'}
    (h : ∀ x y, Carries ω.1 (common h₀ h₁ l₀ l₁) x y → Carries ω'.1 (common h₁ h₀ l₁ l₀) y x)
    {ι : relativeDetLine F J (equalPairs Λ₀ Λ₀)}
    (hι : ∀ L x, classOf L.left x ∈ determinant F (Λ₀ ⧸ L.left) → Carries ι.1 L x x) :
    γ (ω ⊗ₜ ω') = ι := by
  refine (bijective_valueAt eq_zero_of_fst eq_zero_of_snd (exists_common_le eq_zero_of_fst
    eq_zero_of_snd) (common h₀ h₀ l₀ l₀)).1 (apply_eq_of_carries fun x z hxz => ?_)
  have t := isTriple_common h₀ h₁ h₀ l₀ l₁ l₀
  refine (Carries.exists_right ω.1 ((classOf_mem_congr t.left_eq).1 hxz.1)).elim fun y hxy => ?_
  exact (hι _ x hxz.1).congr_right
    ((carries_of_isComposite h₀ h₁ h₀ l₀ l₁ l₀ hγ hxy (h x y hxy)).unique hxz)

section Isomorphisms

variable {V' V'' : Type u} [AddCommGroup V'] [Module A V'] [Module F V'] [IsScalarTower F A V']
  [AddCommGroup V''] [Module A V''] [Module F V''] [IsScalarTower F A V'']

variable (F) in
/-- An isomorphism of modules, on a lattice. -/
abbrev onLattice (g : V ≃ₗ[A] V') (Λ : Submodule A V) : Λ ≃ₗ[F] Λ.map g.toLinearMap :=
  (g.submoduleMap Λ).restrictScalars F

/-- **Isomorphisms**: an isomorphism `g` of modules gives exactly one isomorphism of the relative
determinants of two lattices and of their images. -/
theorem existsUnique_isPushedBy (g : V ≃ₗ[A] V') (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁)
    (l₀ : IsLattice F J (K.submoduleOf Λ₀)) (l₁ : IsLattice F J (K.submoduleOf Λ₁)) :
    ∃! e : relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F]
        relativeDetLine F J (equalPairs (Λ₀.map g.toLinearMap) (Λ₁.map g.toLinearMap)),
      ∀ ω, IsPushedBy (onLattice F g Λ₀).toLinearMap (onLattice F g Λ₁).toLinearMap ω.1 (e ω).1 :=
  existsUnique_isPushedBy_equiv eq_zero_of_fst eq_zero_of_snd
    (exists_common_le eq_zero_of_fst eq_zero_of_snd) eq_zero_of_fst eq_zero_of_snd
    (exists_common_le eq_zero_of_fst eq_zero_of_snd) _ _ (fun _ hp => congrArg g hp)
    (common h₀ h₁ l₀ l₁)

/-- The image under `g'` of the image under `g` is the one under the composite. -/
theorem isPushedBy_trans (g : V ≃ₗ[A] V') (g' : V' ≃ₗ[A] V'') {ω : Family F J (equalPairs Λ₀ Λ₁)}
    {ω' : Family F J (equalPairs (Λ₀.map g.toLinearMap) (Λ₁.map g.toLinearMap))}
    {ω'' : Family F J (equalPairs ((Λ₀.map g.toLinearMap).map g'.toLinearMap)
      ((Λ₁.map g.toLinearMap).map g'.toLinearMap))}
    (h : IsPushedBy (onLattice F g Λ₀).toLinearMap (onLattice F g Λ₁).toLinearMap ω ω')
    (h' : IsPushedBy (onLattice F g' _).toLinearMap (onLattice F g' _).toLinearMap ω' ω'') :
    IsPushedBy (onLattice F g Λ₀ ≪≫ₗ onLattice F g' _).toLinearMap
      (onLattice F g Λ₁ ≪≫ₗ onLattice F g' _).toLinearMap ω ω'' :=
  h.comp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h'

/-- For an isomorphism of modules the two canonical isomorphisms are the same. -/
theorem isExtensionOf_iff_isPushedBy (g : V ≃ₗ[A] V')
    (e : relativeDetLine F J (equalPairs Λ₀ Λ₁) ≃ₗ[F]
      relativeDetLine F J (equalPairs (Λ₀.map g.toLinearMap) (Λ₁.map g.toLinearMap))) :
    IsExtensionOf (onLattice F g Λ₀).symm.toLinearMap (onLattice F g Λ₁).symm.toLinearMap e ↔
      ∀ ω, IsPushedBy (onLattice F g Λ₀).toLinearMap (onLattice F g Λ₁).toLinearMap
        ω.1 (e ω).1 := by
  refine isExtensionOf_symm_iff (g.submoduleMap Λ₀) (g.submoduleMap Λ₁) (fun _ hp => congrArg g hp)
    (fun p hp => g.injective ?_) eq_zero_of_fst eq_zero_of_fst e
  exact (congrArg Subtype.val ((g.submoduleMap Λ₀).apply_symm_apply p.1)).trans
    ((show (p.1 : V') = p.2 from hp).trans
      (congrArg Subtype.val ((g.submoduleMap Λ₁).apply_symm_apply p.2)).symm)

end Isomorphisms

/-- A scalar `c` acts on the relative determinant by `c` to the difference of the two dimensions. -/
theorem isPushedBy_smul_iff (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (l₀ : IsLattice F J (K.submoduleOf Λ₀))
    (l₁ : IsLattice F J (K.submoduleOf Λ₁)) {m n : ℕ}
    (hm : Module.finrank F (Λ₀ ⧸ K.submoduleOf Λ₀) = m)
    (hn : Module.finrank F (Λ₁ ⧸ K.submoduleOf Λ₁) = n) {c : F} (hc : c ≠ 0)
    (ω ω' : relativeDetLine F J (equalPairs Λ₀ Λ₁)) :
    IsPushedBy (c • LinearMap.id : Λ₀ →ₗ[F] Λ₀) (c • LinearMap.id : Λ₁ →ₗ[F] Λ₁) ω.1 ω'.1 ↔
      c ^ m • ω' = c ^ n • ω :=
  RelativeDet.isPushedBy_smul_iff eq_zero_of_fst eq_zero_of_snd hc (common h₀ h₁ l₀ l₁)
    (by rw [← hm, ← map_fst_diagonalPairs h₁]; rfl)
    (by rw [← hn, ← map_snd_diagonalPairs h₀]; rfl) ω ω'

section Sums

variable {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module F N₀] [IsScalarTower F A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module F N₁] [IsScalarTower F A N₁] {Γ : Submodule A (N₀ × N₁)}

/-- **A common summand changes nothing**: two lattices on a disc, and the same with a common summand
`M` on a larger one, have exactly one canonical isomorphism of relative determinants. -/
theorem existsUnique_isExtensionOf {B M : Type u} [CommRing B] [Algebra F B] [Algebra B A]
    [Module B N₀] [IsScalarTower B A N₀] [IsScalarTower F B N₀] [Module B N₁] [IsScalarTower B A N₁]
    [IsScalarTower F B N₁] [AddCommGroup M] [Module B M] [Module F M] [IsScalarTower F B M]
    {JB : Ideal B} (hJ : JB ≤ J.comap (algebraMap B A)) (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (L : CommonLattice F J Γ) :
    ∃! e : relativeDetLine F J Γ ≃ₗ[F]
        relativeDetLine F JB (sumPairs (Γ.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph),
      IsExtensionOf (.fst F N₀ M) (.fst F N₁ M) e := by
  have h₀' := sumPairs_fst (Γ := Γ.restrictScalars B) h₀ (graph_id_fst (N₀ := M))
  have h₁' := sumPairs_snd (Γ := Γ.restrictScalars B) h₁ (graph_id_snd (N₀ := M))
  exact RelativeDet.existsUnique_isExtensionOf h₀ h₁ (exists_common_le h₀ h₁) h₀' h₁'
    (exists_common_le h₀' h₁') (fun _ hp => hp.1) (exists_isImage_fst hJ) L

open ExteriorAlgebra in
/-- The common summand is left alone, without a sign: what an element carries for a lattice `L` its
image carries for `L ⊕ M`. -/
theorem carries_inl {B M : Type u} [CommRing B] [Algebra F B] [Algebra B A] [Module B N₀]
    [IsScalarTower B A N₀] [IsScalarTower F B N₀] [Module B N₁] [IsScalarTower B A N₁]
    [IsScalarTower F B N₁] [AddCommGroup M] [Module B M] [Module F M] [IsScalarTower F B M]
    {JB : Ideal B} {L : CommonLattice F J Γ} {K : CommonLattice F JB
      (sumPairs (Γ.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph)}
    (hK : K.pairs = sumPairs (L.pairs.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph)
    {e : relativeDetLine F J Γ ≃ₗ[F]
        relativeDetLine F JB (sumPairs (Γ.restrictScalars B) (LinearMap.id : M →ₗ[B] M).graph)}
    (he : IsExtensionOf (.fst F N₀ M) (.fst F N₁ M) e) {ω x y} (h : Carries ω.1 L x y) :
    Carries (e ω).1 K (map (.inl F N₀ M) x) (map (.inl F N₁ M) y) := by
  obtain ⟨K', q₀, q₁, hK', h₀, h₁, H⟩ := he.2 L
  obtain rfl : K' = K := by
    refine Subtype.ext (Submodule.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
    · exact hK.ge ⟨(hK' p (K'.2.1 hp)).1 hp, (K'.2.1 hp).2⟩
    · exact (hK' p (K.2.1 hp)).2 (hK.le hp).1
  exact Carries.of_map h₀ h₁ ((comp_determinantMap_iff h₀ h₁).1 (H ω)) (by
    rwa [map_map, map_map, LinearMap.fst_comp_inl, LinearMap.fst_comp_inl, map_id, map_id])

/-- **The relative determinant of a sum** is the tensor product of those of the summands: one
summand changes after the other. -/
theorem exists_equiv_sum {M₀ M₁ : Type u} [AddCommGroup M₀] [Module A M₀] [Module F M₀]
    [IsScalarTower F A M₀] [AddCommGroup M₁] [Module A M₁] [Module F M₁] [IsScalarTower F A M₁]
    {Γ' : Submodule A (M₀ × M₁)} (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0) (L : CommonLattice F J Γ)
    (L' : CommonLattice F J Γ') :
    ∃ (e₀ : relativeDetLine F J Γ ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph))
      (e₁ : relativeDetLine F J Γ' ≃ₗ[F]
        relativeDetLine F J (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph Γ'))
      (e : relativeDetLine F J Γ ⊗[F] relativeDetLine F J Γ' ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ Γ')),
      IsExtensionOf (.fst F N₀ M₀) (.fst F N₁ M₀) e₀ ∧
        IsExtensionOf (.snd F N₁ M₀) (.snd F N₁ M₁) e₁ ∧
        IsComposite (TensorProduct.congr e₀.symm e₁.symm ≪≫ₗ e) := by
  have a₀ := sumPairs_fst h₀ (graph_id_fst (B := A) (N₀ := M₀))
  have a₁ := sumPairs_snd h₁ (graph_id_snd (B := A) (N₀ := M₀))
  have b₀ := sumPairs_fst (graph_id_fst (B := A) (N₀ := N₁)) h₀'
  have b₁ := sumPairs_snd (graph_id_snd (B := A) (N₀ := N₁)) h₁'
  have c₀ := sumPairs_fst h₀ h₀'
  have c₁ := sumPairs_snd h₁ h₁'
  refine (RelativeDet.existsUnique_isExtensionOf (π₀ := .fst F N₀ M₀) (π₁ := .fst F N₁ M₀) h₀ h₁
    (exists_common_le h₀ h₁) a₀ a₁ (exists_common_le a₀ a₁) (fun _ hp => hp.1)
    (exists_isImage_fst (JB := J) le_rfl) L).exists.elim fun e₀ he₀ => ?_
  refine (RelativeDet.existsUnique_isExtensionOf (π₀ := .snd F N₁ M₀) (π₁ := .snd F N₁ M₁) h₀' h₁'
    (exists_common_le h₀' h₁') b₀ b₁ (exists_common_le b₀ b₁) (fun _ hp => hp.2)
    (exists_isImage_snd (JB := J) le_rfl) L').exists.elim fun e₁ he₁ => ?_
  refine (existsUnique_isComposite_of_field a₀ a₁ b₀ b₁ c₀ c₁ (isTriple_sum L L')).exists.elim
    fun γ hγ => ⟨e₀, e₁, TensorProduct.congr e₀ e₁ ≪≫ₗ γ, he₀, he₁, ?_⟩
  rwa [← LinearEquiv.trans_assoc,
    show TensorProduct.congr e₀.symm e₁.symm = (TensorProduct.congr e₀ e₁).symm from rfl,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_trans]

open ExteriorAlgebra Module in
/-- **The order of the summands** matters by the sign `(-1) ^ (r * s)`, where `r` and `s` have the
parity of their relative ranks: the composite in which the second summand changes first is this
multiple of the other. -/
theorem composite_exchanged {M₀ M₁ : Type u} [AddCommGroup M₀] [Module A M₀] [Module F M₀]
    [IsScalarTower F A M₀] [AddCommGroup M₁] [Module A M₁] [Module F M₁] [IsScalarTower F A M₁]
    {Γ' : Submodule A (M₀ × M₁)} (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0) (L : CommonLattice F J Γ)
    (L' : CommonLattice F J Γ') {r s : ℕ}
    (hr : r = finrank F (N₀ ⧸ L.left) + finrank F (N₁ ⧸ L.right))
    (hs : s = finrank F (M₀ ⧸ L'.left) + finrank F (M₁ ⧸ L'.right))
    {e₀ : relativeDetLine F J Γ ≃ₗ[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph)}
    {e₁ : relativeDetLine F J Γ' ≃ₗ[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph Γ')}
    {e₀' : relativeDetLine F J Γ ≃ₗ[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₁ →ₗ[A] M₁).graph)}
    {e₁' : relativeDetLine F J Γ' ≃ₗ[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph Γ')}
    (he₀ : IsExtensionOf (.fst F N₀ M₀) (.fst F N₁ M₀) e₀)
    (he₁ : IsExtensionOf (.snd F N₁ M₀) (.snd F N₁ M₁) e₁)
    (he₀' : IsExtensionOf (.fst F N₀ M₁) (.fst F N₁ M₁) e₀')
    (he₁' : IsExtensionOf (.snd F N₀ M₀) (.snd F N₀ M₁) e₁')
    {γ : relativeDetLine F J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph) ⊗[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph Γ') ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ Γ')} (hγ : IsComposite γ)
    {γ' : relativeDetLine F J (sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph Γ') ⊗[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₁ →ₗ[A] M₁).graph) ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ Γ')} (hγ' : IsComposite γ') (ω ω') :
    γ' (e₁' ω' ⊗ₜ e₀' ω) = (-1 : F) ^ (r * s) • γ (e₀ ω ⊗ₜ e₁ ω') := by
  have c₀ := sumPairs_fst h₀ h₀'
  have c₁ := sumPairs_snd h₁ h₁'
  refine eq_smul_of_carries (L := L) (L' := L') c₀ c₁ fun x hx m hm hxL hmL => ?_
  obtain ⟨z, hz, hxz⟩ := exists_carries_homogeneous ω hxL
  obtain ⟨w, hw, hmw⟩ := exists_carries_homogeneous ω' hmL
  refine ⟨_, carries_sum_composite h₀ h₁ h₀' h₁' hxz hmw he₀ he₁ hγ hz hm, ?_⟩
  have h := (carries_sum_exchanged h₀ h₁ h₀' h₁' hxz hmw he₀' he₁' hγ' hw hx).const_smul
    ((-1 : F) ^ (finrank F (N₀ ⧸ L.left) * finrank F (M₀ ⧸ L'.left)))
  rw [← mul_comm_of_mem (map_mem_exteriorPower (.inl F N₀ M₀) hx)
    (map_mem_exteriorPower (.inr F N₀ M₀) hm), mul_comm_of_mem
    (map_mem_exteriorPower (.inl F N₁ M₁) hz) (map_mem_exteriorPower (.inr F N₁ M₁) hw)] at h
  have e (a b c d : ℕ) : (-1 : F) ^ ((a + b) * (c + d)) * (-1) ^ (b * c) =
      (-1) ^ (a * c) * (-1) ^ (d * a) * (-1) ^ (b * d) := by
    rw [← pow_add, ← pow_add, ← pow_add, show (a + b) * (c + d) + b * c =
      a * c + d * a + b * d + 2 * (b * c) by ring, pow_add _ _ (2 * _), pow_mul _ 2, neg_one_sq,
      one_pow, mul_one]
  rwa [smul_smul, smul_smul, ← e, ← hr, ← hs, ← smul_smul] at h

end Sums

end Fields

section Expansion

open Polynomial

section

variable {A : Type u} [CommRing A] {t : A}

/-- The agreeing pairs of two lattices of which the first is `t` times the second. -/
abbrev multiplePairs (t : A) : Submodule A (A × A) :=
  (LinearMap.lsmul A A t).graph

theorem multiplePairs_fst (p) (hp : p ∈ multiplePairs t) (h : p.1 = 0) : p = 0 :=
  Prod.ext h ((show p.2 = t * p.1 from hp).trans (by rw [h, mul_zero]; rfl))

theorem multiplePairs_snd [IsDomain A] (ht : t ≠ 0) (p) (hp : p ∈ multiplePairs t) (h : p.2 = 0) :
    p = 0 :=
  Prod.ext ((mul_eq_zero.1 ((show p.2 = t * p.1 from hp).symm.trans h)).resolve_left ht) h

end

variable (F : Type u) [Field F]

/-- The expansion of polynomials at the origin. -/
abbrev expansion : F[X] →ₗ[F] F⟦X⟧ :=
  (Algebra.linearMap F[X] F⟦X⟧).restrictScalars F

variable {F}

theorem expansion_apply (p : F[X]) : expansion F p = (p : F⟦X⟧) := by
  simp [expansion, PowerSeries.algebraMap_apply']

theorem expansion_X_mul (p : F[X]) : expansion F (X * p) = PowerSeries.X * expansion F p := by
  rw [expansion_apply, expansion_apply, Polynomial.coe_mul, Polynomial.coe_X]

/-- A submodule of power series that holds the multiples of the parameter is a lattice. -/
theorem isLattice_of_X_mul_mem {L : Submodule F⟦X⟧ F⟦X⟧}
    (h : ∀ f, (PowerSeries.X : F⟦X⟧) * f ∈ L) :
    IsLattice F (Ideal.span {(PowerSeries.X : F⟦X⟧)}) L := by
  refine ⟨.of_surjective (LinearMap.toSpanSingleton F (F⟦X⟧ ⧸ L) (L.mkQ 1)) fun z => ?_,
    inferInstance, 1, ?_⟩
  · obtain ⟨f, rfl⟩ := L.mkQ_surjective z
    refine ⟨PowerSeries.constantCoeff f, ((Submodule.Quotient.eq L).2 ?_).symm⟩
    change f - PowerSeries.constantCoeff f • 1 ∈ L
    rw [PowerSeries.smul_eq_C_mul, mul_one,
      sub_eq_iff_eq_add.2 (PowerSeries.eq_X_mul_shift_add_const f)]
    exact h _
  · rw [pow_one, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_le_iff_mem]
    exact mul_one (PowerSeries.X : F⟦X⟧) ▸ h 1

/-- A submodule of polynomials and a lattice of power series have the same quotients if the first
holds the polynomials whose expansions lie in the second. -/
theorem exists_quotientEquiv_expansion {K : Submodule F[X] F[X]} {L : Submodule F⟦X⟧ F⟦X⟧}
    (hL : IsLattice F (Ideal.span {(PowerSeries.X : F⟦X⟧)}) L)
    (h : ∀ v, v ∈ K ↔ expansion F v ∈ L) :
    ∃ e : (F[X] ⧸ K) ≃ₗ[F] F⟦X⟧ ⧸ L, ∀ v, e (K.mkQ v) = L.mkQ (expansion F v) := by
  let q : F[X] →ₗ[F] F⟦X⟧ ⧸ L := L.mkQ.restrictScalars F ∘ₗ expansion F
  have hq : K.restrictScalars F = LinearMap.ker q := by
    ext v
    exact (h v).trans (Submodule.Quotient.mk_eq_zero L).symm
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv F K).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hq ≪≫ₗ
    q.quotKerEquivOfSurjective fun z => ?_, fun v => rfl⟩
  obtain ⟨f, rfl⟩ := L.mkQ_surjective z
  obtain ⟨-, -, n, hn⟩ := hL
  refine ⟨PowerSeries.trunc n f, ((Submodule.Quotient.eq L).2 (hn ?_)).symm⟩
  rw [expansion_apply, sub_eq_iff_eq_add.2 (PowerSeries.eq_shift_mul_X_pow_add_trunc n f),
    Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩

/-- **A larger disc that is no sum**: lattices of functions on the line, at the points `0` and `1`,
and their completions at `0` have exactly one canonical isomorphism.  Restriction to the smaller
disc is the expansion at `0`, which is not surjective. -/
theorem existsUnique_isExtensionOf_expansion :
    ∃! e : relativeDetLine F (Ideal.span {PowerSeries.X}) (multiplePairs (A := F⟦X⟧) .X) ≃ₗ[F]
        relativeDetLine F (Ideal.span {X * (X - 1)}) (multiplePairs (A := F[X]) X),
      IsExtensionOf (expansion F) (expansion F) e := by
  have hJ : (Ideal.span {X * (X - 1)} : Ideal F[X]) ≤
      (Ideal.span {(PowerSeries.X : F⟦X⟧)}).comap (algebraMap F[X] F⟦X⟧) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change expansion F (X * (X - 1)) ∈ _
    rw [expansion_X_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hX : (X : F[X]) ≠ 0 := X_ne_zero
  have hX' : (PowerSeries.X : F⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero
  refine RelativeDet.existsUnique_isExtensionOf multiplePairs_fst (multiplePairs_snd hX')
    (exists_common_le multiplePairs_fst (multiplePairs_snd hX')) multiplePairs_fst
    (multiplePairs_snd hX) (exists_common_le multiplePairs_fst (multiplePairs_snd hX))
    (fun p hp => (congrArg (expansion F) hp).trans (expansion_X_mul p.1)) (fun L => ?_)
    ⟨multiplePairs PowerSeries.X, le_rfl, ?_, ?_⟩
  · let K : Submodule F[X] (F[X] × F[X]) := multiplePairs X ⊓ (L.pairs.restrictScalars F[X]).comap
      ((Algebra.linearMap F[X] F⟦X⟧).prodMap (Algebra.linearMap F[X] F⟦X⟧))
    have h₀ (v) : v ∈ K.map (.fst F[X] F[X] F[X]) ↔ expansion F v ∈ L.left := by
      refine ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨_, hp.2, rfl⟩, fun ⟨q, hq, e⟩ =>
        ⟨(v, X * v), ⟨show X * v = X * v from rfl, ?_⟩, rfl⟩⟩
      have h : q.2 = PowerSeries.X * q.1 := L.2.1 hq
      have hv : q = (expansion F v, expansion F (X * v)) :=
        Prod.ext e (h.trans ((congrArg _ e).trans (expansion_X_mul v).symm))
      exact show (expansion F v, expansion F (X * v)) ∈ L.pairs from hv ▸ hq
    have h₁ (w) : w ∈ K.map (.snd F[X] F[X] F[X]) ↔ expansion F w ∈ L.right := by
      refine ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨_, hp.2, rfl⟩, fun ⟨q, hq, e⟩ => ?_⟩
      have h : expansion F w = PowerSeries.X * q.1 := e.symm.trans (L.2.1 hq)
      obtain ⟨v, rfl⟩ : X ∣ w := by
        rw [Polynomial.X_dvd_iff, ← Polynomial.coeff_coe, ← expansion_apply, h,
          PowerSeries.coeff_zero_X_mul]
      have hv : q = (expansion F v, expansion F (X * v)) :=
        Prod.ext (mul_left_cancel₀ hX' (h.symm.trans (expansion_X_mul v))) e
      exact ⟨(v, X * v), ⟨show X * v = X * v from rfl,
        show (expansion F v, expansion F (X * v)) ∈ L.pairs from hv ▸ hq⟩, rfl⟩
    obtain ⟨e₀, he₀⟩ := exists_quotientEquiv_expansion L.2.2.1 h₀
    obtain ⟨e₁, he₁⟩ := exists_quotientEquiv_expansion L.2.2.2 h₁
    exact ⟨⟨K, inf_le_left, isLattice_of_equiv hJ (π := Algebra.linearMap F[X] F⟦X⟧) L.2.2.1 h₀ e₀,
      isLattice_of_equiv hJ (π := Algebra.linearMap F[X] F⟦X⟧) L.2.2.2 h₁ e₁⟩,
      ⟨fun p hp => hp.2, isExtendedQuotient_of_quotientEquiv e₀ he₀,
        isExtendedQuotient_of_quotientEquiv e₁ he₁⟩, fun p hp h => ⟨hp, h⟩⟩
  · exact isLattice_of_X_mul_mem fun f =>
      ⟨(PowerSeries.X * f, PowerSeries.X * (PowerSeries.X * f)), show _ = _ from rfl, rfl⟩
  · exact isLattice_of_X_mul_mem fun f => ⟨(f, PowerSeries.X * f), show _ = _ from rfl, rfl⟩

open ExteriorAlgebra in
/-- That canonical isomorphism compares values at the origin alone: if `ω` carries `1` to the power
series `1`, then `e ω` carries `1` to exactly the polynomials with value `1` at the origin, whatever
their value at the other point. -/
theorem carries_one_ι_iff
    {e : relativeDetLine F (Ideal.span {PowerSeries.X}) (multiplePairs (A := F⟦X⟧) .X) ≃ₗ[F]
      relativeDetLine F (Ideal.span {X * (X - 1)}) (multiplePairs (A := F[X]) X)}
    (he : IsExtensionOf (expansion F) (expansion F) e) {L} (hL : L.pairs = multiplePairs .X) {K}
    (hK : K.pairs = multiplePairs X) {ω} (h : Carries ω.1 L 1 (ι F 1)) (p : F[X]) :
    Carries (e ω).1 K 1 (ι F p) ↔ p.eval 0 = 1 := by
  obtain ⟨K', q₀, q₁, hK', h₀, h₁, H⟩ := he.2 L
  obtain rfl : K' = K := Subtype.ext (le_antisymm (fun p hp => hK.ge (K'.2.1 hp)) fun p hp =>
    (hK' p (hK.le hp)).2 (hL.ge ((congrArg (expansion F) (hK.le hp)).trans (expansion_X_mul p.1))))
  have H := (comp_determinantMap_iff h₀ h₁).1 (H ω)
  have hp : classOf L.right (ι F 1) = classOf L.right (ι F (expansion F p)) ↔ p.eval 0 = 1 := by
    have h (f : F⟦X⟧) : f ∈ L.right ↔ PowerSeries.X ∣ f :=
      ⟨fun ⟨q, hq, e⟩ => ⟨q.1, e.symm.trans (hL.le hq)⟩, fun ⟨g, hg⟩ => ⟨(g, f), hL.ge hg, rfl⟩⟩
    rw [map_apply_ι, map_apply_ι, ι_inj, eq_comm]
    refine (Submodule.Quotient.eq _).trans ((h _).trans ?_)
    rw [PowerSeries.X_dvd_iff, map_sub, expansion_apply, map_one, sub_eq_zero,
      Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  refine (⟨fun hx => ?_, fun hx => .of_map h₀ h₁ H ?_⟩ : _ ↔ _).trans hp
  · have hx := H _ _ hx
    rw [map_one, map_apply_ι] at hx
    exact h.2.symm.trans hx.2
  · rw [map_one, map_apply_ι]
    exact ⟨h.1, h.2.trans hx⟩

end Expansion

section Commensurable

variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V] (Λ₀ Λ₁ : Submodule F V)

theorem map_fst_equalPairs : (equalPairs Λ₀ Λ₁).map (.fst F Λ₀ Λ₁) = Λ₁.comap Λ₀.subtype := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (p.1 : V) ∈ Λ₁
    rw [show (p.1 : V) = p.2 from hp]
    exact p.2.2
  · exact fun hv => ⟨(v, ⟨v, hv⟩), rfl, rfl⟩

theorem map_snd_equalPairs : (equalPairs Λ₀ Λ₁).map (.snd F Λ₀ Λ₁) = Λ₀.comap Λ₁.subtype := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (p.2 : V) ∈ Λ₀
    rw [← show (p.1 : V) = p.2 from hp]
    exact p.1.2
  · exact fun hv => ⟨(⟨v, hv⟩, v), rfl, rfl⟩

variable [Module.Finite F (Λ₀ ⧸ Λ₁.comap Λ₀.subtype)] [Module.Finite F (Λ₁ ⧸ Λ₀.comap Λ₁.subtype)]

/-- The intersection of two commensurable subspaces, as a common lattice. -/
def intersection : CommonLattice F (⊥ : Ideal F) (equalPairs Λ₀ Λ₁) :=
  ⟨equalPairs Λ₀ Λ₁, le_rfl, by
    rw [map_fst_equalPairs]
    exact ⟨‹_›, inferInstance, 1, by simp⟩, by
    rw [map_snd_equalPairs]
    exact ⟨‹_›, inferInstance, 1, by simp⟩⟩

/-- For commensurable subspaces it is the relative determinant defined from their intersection. -/
theorem exists_equiv_relDet : ∃ e : Submodule.RelDet Λ₀ Λ₁ ≃ₗ[F]
    relativeDetLine F (⊥ : Ideal F) (equalPairs Λ₀ Λ₁), ∀ y φ a b,
      Carries (e (y ⊗ₜ φ)).1 (intersection Λ₀ Λ₁) a b →
        ∃ ha, classOf (Λ₀.comap Λ₁.subtype) b = φ ⟨classOf (Λ₁.comap Λ₀.subtype) a, ha⟩ • y.1 := by
  refine (RelativeDet.exists_equiv_exteriorPower eq_zero_of_fst eq_zero_of_snd
    (exists_common_le eq_zero_of_fst eq_zero_of_snd) (intersection Λ₀ Λ₁) (map_fst_equalPairs Λ₀ Λ₁)
    (map_snd_equalPairs Λ₀ Λ₁)).elim fun e he => ?_
  refine ⟨TensorProduct.comm F _ _ ≪≫ₗ dualTensorHomEquiv F _ _ ≪≫ₗ e.symm, fun y φ a b h => ?_⟩
  exact (he _ _ _ h).imp fun ha hb => hb.symm.trans (congrArg Subtype.val
    (LinearMap.congr_fun (e.apply_symm_apply (dualTensorHomEquiv F _ _ (φ ⊗ₜ y))) ⟨_, ha⟩))

end Commensurable

end

end LanglandsStatement.RelativeDetSanity
