import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveLocalRing
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Finitely many coordinates serving all small sets of points of an affine curve

For a bound `n`, finitely many elements in general position serve every set of at most `n`
rational points of an affine curve: they contain one that vanishes at none of the points, and
one that takes distinct values at them and is unramified there.  A non-zero element vanishes at
finitely many rational points.
-/

noncomputable section

universe u

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

variable {k : Type u} [Field k]

/-- **General position**: finitely many combinations of `r` vectors avoid the kernels of any `n`
functionals, none of which vanishes on all the vectors. -/
theorem exists_combinations_forall_apply_ne_zero [Infinite k] {E : Type*} [AddCommGroup E]
    [Module k E] {r : ℕ} (v : Fin r → E) (n : ℕ) :
    ∃ (N : ℕ) (w : Fin N → E), (∀ a, w a ∈ Submodule.span k (Set.range v)) ∧
      ∀ {ι : Type u} [Fintype ι] (f : ι → E →ₗ[k] k), Fintype.card ι ≤ n →
        (∀ i, ∃ j, f i (v j) ≠ 0) → ∃ a, ∀ i, f i (w a) ≠ 0 := by
  classical
  let c : Fin (n * r + 1) ↪ k := Fin.valEmbedding.trans (Infinite.natEmbedding k)
  refine ⟨n * r + 1, fun a => ∑ j : Fin r, c a ^ (j : ℕ) • v j, fun a => Submodule.sum_mem _
    fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun {ι} _ f hn hf => ?_⟩
  let P : ι → k[X] := fun i => ∑ j : Fin r, monomial (j : ℕ) (f i (v j))
  have hP : ∀ i, P i ≠ 0 := by
    intro i h
    obtain ⟨j, hj⟩ := hf i
    refine hj ?_
    have := congrArg (fun p => coeff p (j : ℕ)) h
    simpa [P, finsetSum_coeff, coeff_monomial, Fin.val_inj] using this
  have hdeg : ∀ i, (P i).natDegree ≤ r := fun i =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.2.le
  by_contra! hne
  choose i hi using hne
  have hroot : ∀ a, c a ∈ (P (i a)).roots := by
    intro a
    rw [mem_roots (hP _), IsRoot, eval_finsetSum, ← hi a, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have hcard : (Finset.univ.map c).card ≤
      (Finset.univ.biUnion fun i => (P i).roots.toFinset).card :=
    Finset.card_le_card fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_biUnion.2 ⟨i a, Finset.mem_univ _, Multiset.mem_toFinset.2 (hroot a)⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  have := hcard.trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ r fun i _ =>
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg i)))))
  rw [Finset.card_univ, smul_eq_mul] at this
  exact absurd (this.trans (Nat.mul_le_mul_right r hn)) (by omega)

/-- **Shifts avoiding finitely many points**: among more than `|P| * |B|` scalars there is one
whose sum with each of the elements `Y b` has its inverse in each of the valuation rings `O p`
with residue field `k`. -/
theorem exists_forall_inv_mem {K : Type*} [Field K] [Algebra k K] {P B : Type*} [Fintype P]
    [Fintype B] (O : P → ValuationSubring K) (hk : ∀ p x, algebraMap k K x ∈ O p)
    (ev : ∀ p, O p →+* k) (hev : ∀ p x, ev p ⟨algebraMap k K x, hk p x⟩ = x) (Y : B → K)
    {R : ℕ} (c : Fin R ↪ k) (hR : Fintype.card P * Fintype.card B < R) :
    ∃ r, ∀ p b, (Y b + algebraMap k K (c r))⁻¹ ∈ O p := by
  -- where the inverse is not regular the element vanishes
  have hzero : ∀ p (z : K), z⁻¹ ∉ O p → ∃ hz : z ∈ O p, ev p ⟨z, hz⟩ = 0 := by
    intro p z hz
    have hzO := ((O p).mem_or_inv_mem z).resolve_right hz
    refine ⟨hzO, ?_⟩
    by_contra hne
    have hunit : IsUnit (⟨z, hzO⟩ : O p) := by
      by_contra hnu
      refine hne ?_
      have hker : RingHom.ker (ev p) = IsLocalRing.maximalIdeal (O p) :=
        IsLocalRing.eq_maximalIdeal
          (RingHom.ker_isMaximal_of_surjective _ fun x => ⟨_, hev p x⟩)
      rw [← RingHom.mem_ker, hker]
      exact hnu
    obtain ⟨v, hv⟩ := hunit.exists_left_inv
    exact hz (eq_inv_of_mul_eq_one_left (congrArg Subtype.val hv) ▸ v.2)
  by_contra! hall
  choose p b hpb using hall
  have hinj : Function.Injective fun r => (p r, b r) := by
    intro r r' h
    obtain ⟨hp, hb⟩ := Prod.ext_iff.1 h
    simp only at hp hb
    have hpb' := hpb r'
    rw [← hp, ← hb] at hpb'
    obtain ⟨h₁, e₁⟩ := hzero _ _ (hpb r)
    obtain ⟨h₂, e₂⟩ := hzero _ _ hpb'
    refine c.injective (sub_eq_zero.1 ?_)
    rw [← hev (p r) (c r - c r')]
    have he : (⟨algebraMap k K (c r - c r'), hk (p r) _⟩ : O (p r)) = ⟨_, h₁⟩ - ⟨_, h₂⟩ :=
      Subtype.ext (by
        show algebraMap k K (c r - c r') = _ - _
        rw [map_sub]
        ring)
    rw [he, map_sub, e₁, e₂, sub_zero]
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_prod] at this
  omega

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A rational point is determined by its ideal. -/
theorem algHom_eq_of_ker_eq {s t : A →ₐ[k] k} (h : RingHom.ker s = RingHom.ker t) : s = t := by
  refine AlgHom.ext fun a => ?_
  have : a - algebraMap k A (s a) ∈ RingHom.ker t := h ▸ by simp
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at this
  exact this.symm

/-- A finitely generated algebra with a maximal ideal has a rational point there, over an
algebraically closed field. -/
theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k A] (m : Ideal A)
    [m.IsMaximal] : ∃ s : A →ₐ[k] k, RingHom.ker s = m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun a => ?_⟩
  rw [RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_eq_zero_iff _ e.symm.injective,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

variable [IsDomain A] [Algebra.FiniteType k A]
  (hpt : ∀ s : A →ₐ[k] k, RingHom.ker s ≠ ⊥ ∧ ∃ t ∈ RingHom.ker s,
    RingHom.ker s ≤ RingHom.ker s * RingHom.ker s ⊔ Ideal.span {t})

include hpt in
/-- **A non-zero element vanishes at finitely many rational points of a curve.** -/
theorem finite_setOf_apply_eq_zero {a : A} (ha : a ≠ 0) : {s : A →ₐ[k] k | s a = 0}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine Set.Finite.of_finite_image (f := fun s : A →ₐ[k] k => RingHom.ker s) ?_
    fun s _ t _ h => algHom_eq_of_ker_eq h
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨⟨RingHom.ker_isPrime s, (Ideal.span_singleton_le_iff_mem _).2 hs⟩, fun P hP hPJ => ?_⟩
  obtain ⟨hne, t, htJ, hle⟩ := hpt s
  obtain ⟨e, he, hmul⟩ := exists_mem_mul_mem_span_of_le_sq_sup (fg_ker_of_finiteType s) t hle
  by_contra hJP
  have := hP.1
  have haP : a ∈ P := hP.2 (Ideal.mem_span_singleton_self a)
  have he1 : 1 - e ∉ RingHom.ker s := fun h => by
    simpa [RingHom.mem_ker.1 he] using RingHom.mem_ker.1 h
  have htP : t ∉ P := fun htP => hJP fun j hj =>
    (hP.1.mem_or_mem (((Ideal.span_singleton_le_iff_mem P).2 htP) (hmul j hj))).resolve_left
      fun h => he1 (hPJ h)
  have hle' : (P : Submodule A A) ≤ RingHom.ker s • (P : Submodule A A) := fun x hx => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hmul x (hPJ hx))
    have hcP : c ∈ P := (hP.1.mem_or_mem (show c * t ∈ P from hc ▸ P.mul_mem_left _ hx)).resolve_right htP
    have hx' : x = t * c + e * x := by linear_combination -hc
    rw [hx']
    exact add_mem (Submodule.smul_mem_smul htJ hcP) (Submodule.smul_mem_smul he hx)
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker s) P (IsNoetherian.noetherian P) hle'
  rcases mul_eq_zero.1 (hr0 a haP) with h | h
  · subst h; simp at hr
  · exact ha h

include hpt in
/-- The elements constant modulo the square of the ideal of a point do not generate the
algebra, and are cut out by a functional. -/
theorem exists_tangent (s : A →ₐ[k] k) {r : ℕ} {x : Fin r → A}
    (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ f : A →ₗ[k] k, (∃ j, f (x j) ≠ 0) ∧ ∀ y, f y ≠ 0 →
      y - algebraMap k A (s y) ∉ RingHom.ker s * RingHom.ker s := by
  set J := RingHom.ker s
  let N : Submodule k A := ((J * J).restrictScalars k).comap
    (LinearMap.id - (Algebra.linearMap k A ∘ₗ s.toLinearMap))
  have hN : ∀ y, y ∈ N ↔ y - algebraMap k A (s y) ∈ J * J := fun _ => Iff.rfl
  have hj : ∃ j, x j ∉ N := by
    by_contra! hall
    have hall' : ∀ y : A, y ∈ N := fun y => by
      have hy : y ∈ Algebra.adjoin k (Set.range x) := hx ▸ trivial
      induction hy using Algebra.adjoin_induction with
      | mem y h => obtain ⟨j, rfl⟩ := h; exact hall j
      | algebraMap c => simp [hN]
      | add y z _ _ hy hz => exact add_mem hy hz
      | mul y z _ _ hy hz =>
        rw [hN] at hy hz ⊢
        rw [map_mul, map_mul, show y * z - algebraMap k A (s y) * algebraMap k A (s z) =
          (y - algebraMap k A (s y)) * z + algebraMap k A (s y) * (z - algebraMap k A (s z)) by ring]
        exact add_mem (Ideal.mul_mem_right _ _ hy) (Ideal.mul_mem_left _ _ hz)
    obtain ⟨e, he, hmul⟩ := exists_mem_mul_mem_span_of_le_sq_sup (fg_ker_of_finiteType s) 0
      (J := J) fun j hj => by
        have h := hall' j
        rw [hN, RingHom.mem_ker.1 hj, map_zero, sub_zero] at h
        exact Submodule.mem_sup_left h
    refine (hpt s).1 ((Submodule.eq_bot_iff _).2 fun j hj => ?_)
    have h := hmul j hj
    rw [Ideal.span_singleton_zero, Ideal.mem_bot, mul_eq_zero] at h
    exact h.resolve_left fun h => one_ne_zero (α := k) (by
      rw [← sub_eq_zero.1 h] at he
      simp [J] at he)
  obtain ⟨j, hj⟩ := hj
  obtain ⟨f, hfj, hf⟩ := Submodule.exists_le_ker_of_notMem hj
  exact ⟨f, ⟨j, hfj⟩, fun y hy h => hy (hf ((hN y).2 h))⟩

variable [IsAlgClosed k]

include hpt in
/-- **A finite family of coordinates**: for every set of at most `n` rational points, one pair
`(y, g)` of the family has `g` vanishing at none of them and `y` taking distinct values at them,
and for every pair `A[1/g]` is flat and unramified over `k[y]`. -/
theorem exists_coordinate_family (n : ℕ) :
    ∃ (N : ℕ) (y g : Fin N → A),
      (∀ a, g a ≠ 0 ∧ ∀ (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A']
        [IsScalarTower k A A'] [IsLocalization.Away (g a) A'],
        (Polynomial.aeval (algebraMap A A' (y a)) : k[X] →ₐ[k] A').toRingHom.Flat ∧
        (Polynomial.aeval (algebraMap A A' (y a)) : k[X] →ₐ[k] A').toRingHom.FormallyUnramified) ∧
      ∀ F : Finset (A →ₐ[k] k), F.Nonempty → F.card ≤ n →
        ∃ a, (∀ s ∈ F, s (g a) ≠ 0) ∧ ∀ s ∈ F, ∀ t ∈ F, s (y a) = t (y a) → s = t := by
  classical
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let x : Fin T.card → A := fun j => (T.equivFin.symm j : A)
  have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [show Set.range x = T from (Set.range_comp Subtype.val T.equivFin.symm).trans (by simp), hT]
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨M, w, hw, hwF⟩ := exists_combinations_forall_apply_ne_zero.{u} (k := k) x (n * n + n)
  -- the elements killing the differentials over `k[w a]`
  let Ann : Fin M → Ideal A := fun a =>
    letI := (Polynomial.aeval (w a) : k[X] →ₐ[k] A).toRingHom.toAlgebra
    Module.annihilator A (KaehlerDifferential k[X] A)
  choose r v hv using fun a => Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Ann a))
  choose M' w' hw' hwF' using fun a =>
    exists_combinations_forall_apply_ne_zero.{u} (k := k) (v a) n
  let Good : Type := {p : Σ a, Fin (M' a) // w' p.1 p.2 ≠ 0 ∧ ∀ c, w p.1 ≠ algebraMap k A c}
  let e : Good ≃ Fin (Fintype.card Good) := Fintype.equivFin Good
  refine ⟨_, fun b => w (e.symm b).1.1, fun b => w' _ (e.symm b).1.2, fun b => ?_, ?_⟩
  · beta_reduce
    obtain ⟨⟨a, c⟩, hg0, hy⟩ := e.symm b
    refine ⟨hg0, fun A' _ _ _ _ _ => ?_⟩
    have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hg0
    have : IsDomain A' := IsLocalization.isDomain_of_le_nonZeroDivisors A' hle
    refine ⟨flat_aeval_of_forall_ne_algebraMap _ fun z h => hy z (IsLocalization.injective A' hle
      (h.trans (IsScalarTower.algebraMap_apply k A A' z))), ?_⟩
    let _ : Algebra k[X] A := (Polynomial.aeval (w a) : k[X] →ₐ[k] A).toRingHom.toAlgebra
    let _ : Algebra k[X] A' :=
      (Polynomial.aeval (algebraMap A A' (w a)) : k[X] →ₐ[k] A').toRingHom.toAlgebra
    have : IsScalarTower k[X] A A' :=
      IsScalarTower.of_algebraMap_eq fun p => Polynomial.aeval_algebraMap_apply A' (w a) p
    refine formallyUnramified_of_smul_kaehler_eq_zero (g := w' a c) (fun ω => ?_) A'
    have hmem : w' a c ∈ Ann a := by
      rw [← hv a]
      exact Submodule.span_le_restrictScalars k A _ (hw' a c)
    exact Module.mem_annihilator.1 hmem ω
  intro F hne hF
  choose f hfx hf using fun s : A →ₐ[k] k => exists_tangent hpt s hx
  -- avoid the tangent functionals and the differences
  let P := {p : F × F // p.1 ≠ p.2}
  obtain ⟨a, ha⟩ := hwF (ι := F ⊕ P) (Sum.elim (fun s : F => f s.1)
    (fun p : P => p.1.1.1.toLinearMap - p.1.2.1.toLinearMap)) (by
      rw [Fintype.card_sum, Fintype.card_coe, add_comm]
      refine add_le_add ((Fintype.card_subtype_le _).trans ?_) hF
      rw [Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul hF hF) (by
      rintro (s | ⟨p, hp⟩)
      · exact hfx s.1
      · by_contra! hall
        refine hp (Subtype.ext (AlgHom.ext_of_adjoin_eq_top hx ?_))
        rintro _ ⟨j, rfl⟩
        exact sub_eq_zero.1 (hall j))
  have hsq : ∀ s ∈ F, w a - algebraMap k A (s (w a)) ∉ RingHom.ker s * RingHom.ker s :=
    fun s hs => hf s _ (ha (.inl ⟨s, hs⟩))
  let _ : Algebra k[X] A := (Polynomial.aeval (w a) : k[X] →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((Polynomial.aeval (w a)).commutes r).symm
  obtain ⟨c, hc⟩ := hwF' a (ι := F) (fun s => s.1.toLinearMap) (by rwa [Fintype.card_coe]) fun s => by
    obtain ⟨hne', t, ht, hle⟩ := hpt s.1
    obtain ⟨ρ, hρ, hρ0⟩ := exists_smul_kaehler_eq_zero s.1 (by
      rw [show algebraMap k[X] A X = w a from Polynomial.aeval_X _]
      exact le_sq_sup_of_sub_notMem_sq s.1 ht hle (hsq _ s.2))
    by_contra! hall
    refine hρ ((?_ : Ann a ≤ RingHom.ker s.1) (Module.mem_annihilator.2 hρ0))
    rw [← hv a, Ideal.submodule_span_eq, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hall j
  obtain ⟨s₀, hs₀⟩ := hne
  let good : Good := ⟨⟨a, c⟩, fun h => hc ⟨s₀, hs₀⟩ (by simp [h]), fun z h => hsq s₀ hs₀ (by simp [h])⟩
  refine ⟨e good, fun s hs => ?_, fun s hs t ht h => ?_⟩
  · show s (w' _ (e.symm (e good)).1.2) ≠ 0
    rw [Equiv.symm_apply_apply]
    exact hc ⟨s, hs⟩
  · by_contra hst
    refine ha (.inr ⟨(⟨s, hs⟩, ⟨t, ht⟩), fun h' => hst (congrArg Subtype.val h')⟩) ?_
    change s (w (e.symm (e good)).1.1) = t (w (e.symm (e good)).1.1) at h
    rw [Equiv.symm_apply_apply] at h
    exact sub_eq_zero.2 h

omit [IsAlgClosed k] [IsDomain A] in
/-- **Finitely many denominators** for finitely many elements of the fraction field: for every
set of at most `n` points at which all of them are regular, one denominator vanishes at none. -/
theorem exists_denominator_family [Infinite k] {K : Type*} [Field K] [Algebra A K] {ι : Type*}
    [Fintype ι] (f : ι → K) (n : ℕ) :
    ∃ (N : ℕ) (g : Fin N → A),
      (∀ a, g a ≠ 0 ∧ ∀ i, ∃ c, f i * algebraMap A K (g a) = algebraMap A K c) ∧
      ∀ F : Finset (A →ₐ[k] k), F.Nonempty → F.card ≤ n →
        (∀ s ∈ F, ∀ i, ∃ c b, s b ≠ 0 ∧ f i * algebraMap A K b = algebraMap A K c) →
        ∃ a, ∀ s ∈ F, s (g a) ≠ 0 := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let D : Ideal A :=
    { carrier := {b | ∀ i, ∃ c, f i * algebraMap A K b = algebraMap A K c}
      add_mem' := fun {b b'} hb hb' i => by
        obtain ⟨c, hc⟩ := hb i
        obtain ⟨c', hc'⟩ := hb' i
        exact ⟨c + c', by rw [map_add, map_add, mul_add, hc, hc']⟩
      zero_mem' := fun i => ⟨0, by simp⟩
      smul_mem' := fun r b hb i => by
        obtain ⟨c, hc⟩ := hb i
        exact ⟨r * c, by rw [smul_eq_mul, map_mul, map_mul, mul_left_comm, hc]⟩ }
  obtain ⟨r, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian D)
  obtain ⟨M, w, hw, hwF⟩ := exists_combinations_forall_apply_ne_zero.{u} (k := k) v n
  let Good : Type := {a : Fin M // w a ≠ 0}
  let e : Good ≃ Fin (Fintype.card Good) := Fintype.equivFin Good
  refine ⟨_, fun b => w (e.symm b).1, fun b => ⟨(e.symm b).2,
    show w (e.symm b).1 ∈ D from hv ▸ Submodule.span_le_restrictScalars k A _ (hw _)⟩, ?_⟩
  intro F hne hF hreg
  obtain ⟨a, ha⟩ := hwF (ι := F) (fun s => s.1.toLinearMap) (by rwa [Fintype.card_coe]) fun s => by
    choose c b hb hc using hreg s.1 s.2
    by_contra! hall
    have hmem : ∏ i, b i ∈ RingHom.ker s.1 := by
      refine (?_ : D ≤ RingHom.ker s.1) fun i => ?_
      · rw [← hv, Ideal.submodule_span_eq, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hall j
      · exact ⟨c i * ∏ j ∈ Finset.univ.erase i, b j, by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc, hc]⟩
    rw [RingHom.mem_ker, map_prod] at hmem
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hb i) hmem
  obtain ⟨s₀, hs₀⟩ := hne
  refine ⟨e ⟨a, fun h => ha ⟨s₀, hs₀⟩ (by simp [h])⟩, fun s hs => ?_⟩
  simpa using ha ⟨s, hs⟩

end BeilinsonDrinfeldGrassmannian
