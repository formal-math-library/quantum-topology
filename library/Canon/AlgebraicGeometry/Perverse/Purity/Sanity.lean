import Canon.AlgebraicGeometry.Perverse.Purity
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

universe v₁ u₁ u v

open CategoryTheory Limits AlgebraicGeometry Polynomial FiniteField

namespace FrobeniusCohomology

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
  (H : FrobeniusCohomology.{v₁, u₁} k E) (L : Type u) [Field L] [Fintype L] [Algebra k L]

/-- For `f = 𝟙 X`, the shorthand `H^i(X, f^*F)` is `H^i(X, F)`.
Catalogue: rt-not-shorthand-h-h. -/
theorem pullbackCohomology_id {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of L))
    (F : H.formalism.Fiber X) (i : ℤ) :
    Nonempty (FrobeniusModule.Iso (H.pullbackCohomology L s (𝟙 X) F i) (H.cohomology L s F i)) :=
  H.cohomology_iso L s s (Iso.refl X) (Category.id_comp s) _ F (Iso.refl _) i

/-- The shorthand is transitive: `H^i(X, (g ∘ f)^*F) ≅ H^i(X, f^*(g^*F))`.
Catalogue: rt-not-shorthand-h-h. -/
theorem pullbackCohomology_comp {X Y Z : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of L))
    (f : X ⟶ Y) (g : Y ⟶ Z) (F : H.formalism.Fiber Z) (i : ℤ) :
    Nonempty (FrobeniusModule.Iso (H.pullbackCohomology L s (f ≫ g) F i)
      (H.pullbackCohomology L s f ((H.formalism.inverseImage g).obj F) i)) :=
  H.cohomology_iso L s s (Iso.refl X) (Category.id_comp s) _ _
    ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op X⟩)).app _ ≪≫
      ((Cat.Hom.toNatIso (H.formalism.sheaves.mapComp g.op.toLoc f.op.toLoc)).app F).symm) i

end FrobeniusCohomology

/-- `q⁻¹` is a Weil number of weight `w` relative to `q` iff `q⁻¹ = q^{w/2}`. -/
theorem isWeilNumber_inv_natCast_iff {E : Type*} [Field E] [CharZero E] (q : ℕ) (w : ℤ) :
    IsWeilNumber q w ((q : E)⁻¹) ↔ (q : ℝ)⁻¹ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  have hα : (q : E)⁻¹ = algebraMap ℚ E ((q : ℚ)⁻¹) := by simp
  unfold IsWeilNumber
  rw [hα, minpoly.eq_X_sub_C]
  simp only [isAlgebraic_algebraMap, true_and, map_sub, aeval_X, aeval_C, sub_eq_zero, forall_eq]
  simp

namespace Representation

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V]
  [Module E V]

/-- If the arithmetic Frobenius acts by `q`, the geometric Frobenius acts by `q⁻¹`. -/
theorem geomFrobenius_apply_of_frobenius (ρ : Representation E Gal(Ω/K) V)
    (hρ : ∀ v, ρ (frobeniusAlgEquivOfAlgebraic K Ω) v = (Fintype.card K : E) • v) (v : V) :
    ρ (geomFrobenius K Ω) v = (Fintype.card K : E)⁻¹ • v := by
  have hq : (Fintype.card K : E) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : (ρ (frobeniusAlgEquivOfAlgebraic K Ω) * ρ (geomFrobenius K Ω)) v = v := by
    rw [← map_mul, geomFrobenius, mul_inv_cancel, map_one]; rfl
  rw [Module.End.mul_apply, hρ] at h1
  calc ρ (geomFrobenius K Ω) v
      = (Fintype.card K : E)⁻¹ • ((Fintype.card K : E) • ρ (geomFrobenius K Ω) v) := by
        rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    _ = (Fintype.card K : E)⁻¹ • v := by rw [h1]

variable [IsAlgClosed Ω] [IsAlgClosed E]

/-- The zero representation is pointwise pure of every weight.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem isPointwisePure_of_subsingleton [Subsingleton V] [FiniteDimensional E V]
    (ρ : Representation E Gal(Ω/K) V) (w : ℤ) : ρ.IsPointwisePure w :=
  ⟨inferInstance, fun _ hα => by
    obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
    exact ((Module.End.hasEigenvector_iff.1 hv).2 (Subsingleton.elim v 0)).elim⟩

/-- The zero representation is mixed.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem isMixed_of_subsingleton [Subsingleton V] [FiniteDimensional E V]
    (ρ : Representation E Gal(Ω/K) V) : ρ.IsMixed :=
  ⟨inferInstance, 0, fun _ => ⊥, Fin.elim0, monotone_const, rfl,
    by ext v; simp [Subsingleton.elim v 0], fun _ _ v hv => by
      rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero], fun i => i.elim0⟩

/-- `Q̄_ℓ(1)^r` (arithmetic Frobenius acting by `q`) is pure of weight `-2`.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem isPointwisePure_neg_two_of_frobenius [FiniteDimensional E V]
    (ρ : Representation E Gal(Ω/K) V)
    (hρ : ∀ v, ρ (frobeniusAlgEquivOfAlgebraic K Ω) v = (Fintype.card K : E) • v) :
    ρ.IsPointwisePure (-2) := by
  refine ⟨inferInstance, fun α hα => ?_⟩
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  obtain ⟨hv1, hv0⟩ := Module.End.hasEigenvector_iff.1 hv
  rw [Module.End.mem_eigenspace_iff, geomFrobenius_apply_of_frobenius ρ hρ] at hv1
  have hαq : α = (Fintype.card K : E)⁻¹ :=
    (sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hv1, sub_self])).resolve_right hv0)).symm
  rw [hαq, isWeilNumber_inv_natCast_iff]
  rw [show (((-2 : ℤ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- `Q̄_ℓ(1)^r ≠ 0` is not pure of weight `2`: the weight sign is that of the geometric
Frobenius.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem not_isPointwisePure_two_of_frobenius [Nontrivial V] (ρ : Representation E Gal(Ω/K) V)
    (hρ : ∀ v, ρ (frobeniusAlgEquivOfAlgebraic K Ω) v = (Fintype.card K : E) • v) :
    ¬ ρ.IsPointwisePure 2 := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hw := h _ (Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 (geomFrobenius_apply_of_frobenius ρ hρ v), hv⟩))
  rw [isWeilNumber_inv_natCast_iff, show (((2 : ℤ) : ℝ) / 2) = 1 by norm_num,
    Real.rpow_one] at hw
  have h1 : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have h2 := inv_lt_one_of_one_lt₀ h1
  linarith

/-- A pointwise pure representation is mixed.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem IsPointwisePure.isMixed {ρ : Representation E Gal(Ω/K) V} {w : ℤ}
    (h : ρ.IsPointwisePure w) : ρ.IsMixed := by
  refine ⟨h.1, 1, fun j => if j = 0 then ⊥ else ⊤, fun _ => w, ?_, if_pos rfl,
    by dsimp only; rw [if_neg (by decide)], ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) (Fin.zero_le _))
      simp [ha, hb]
  · intro i g v hv
    by_cases hi : i = 0 <;> simp_all
  · intro i α v _ hv0 hF
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Fin.castSucc_zero, if_pos, Submodule.mem_bot, sub_eq_zero] at hv0 hF
    exact h.2 α (Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 hF, hv0⟩))

/-- If the geometric Frobenius acts on `V ≠ 0` by a scalar `a` that is not a Weil number of
any weight, `V` is not mixed.
Catalogue: rt-def-pure-mixed-galois-representation. -/
theorem not_isMixed_of_geomFrobenius [Nontrivial V]
    (ρ : Representation E Gal(Ω/K) V) (a : E) (hρ : ∀ v, ρ (geomFrobenius K Ω) v = a • v)
    (ha : ∀ w, ¬ IsWeilNumber (Fintype.card K) w a) : ¬ ρ.IsMixed := by
  rintro ⟨-, n, W, w, -, h0, hlast, -, hweil⟩
  by_cases hex : ∃ i : Fin n, ¬ W i.succ ≤ W i.castSucc
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨v, hv1, hv0⟩ := SetLike.not_le_iff_exists.1 hi
    exact ha (w i) (hweil i a v hv1 hv0 (by rw [hρ, sub_self]; exact zero_mem _))
  · have hex : ∀ i : Fin n, W i.succ ≤ W i.castSucc := fun i =>
      Classical.byContradiction fun h => hex ⟨i, h⟩
    have key : ∀ j : Fin (n + 1), W j ≤ W 0 := fun j =>
      Fin.induction (motive := fun j => W j ≤ W 0) le_rfl (fun i hi => (hex i).trans hi) j
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv0 : v ∈ W 0 := key (Fin.last n) (by rw [hlast]; exact Submodule.mem_top)
    rw [h0, Submodule.mem_bot] at hv0
    exact hv hv0

end Representation

namespace CategoryTheory.PullbackTensorFormalism

variable (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{u}) (k : Type u) [Field k] [IsAlgClosed k]

/-- A sheaf on `Spec k` pulled back from `Spec ℤ` is potentially `True`: spread out over
`S = S₀ = Spec ℤ`.
Catalogue: rt-def-potentially-having-property-p. -/
theorem isPotentially_true_of_specZ (F₀ : D.Fiber (⊤_ Scheme.{u})) :
    D.IsPotentially (fun _ _ => True) k (𝟙 _) ((D.inverseImage (terminal.from _)).obj F₀) := by
  have h : terminal.from (⊤_ Scheme.{u}) = 𝟙 _ := terminal.hom_ext _ _
  refine ⟨⊤_ Scheme.{u}, ⊤_ Scheme.{u}, 𝟙 _, terminal.from _, F₀,
    (asIso (pullback.snd (𝟙 _) (terminal.from (Spec (.of k))))).symm, ?_, ?_, inferInstance,
    inferInstance, by simp, ⟨eqToIso (congrArg (fun m => (D.inverseImage m).obj F₀)
      (terminal.hom_ext _ _))⟩, fun _ _ => trivial⟩
  · rw [h]; infer_instance
  · rw [h]; infer_instance

/-- No sheaf is potentially `False`: `S`, quasi-compact and nonempty, has a closed point.
Catalogue: rt-def-potentially-having-property-p. -/
theorem not_isPotentially_false {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (F : D.Fiber X) :
    ¬ D.IsPotentially (fun _ _ => False) k sX F := by
  rintro ⟨S, _, _, x, _, _, _, hqc, _, _, _, _, hP⟩
  have : CompactSpace S := (compactSpace_iff_quasiCompact S).2 hqc
  obtain ⟨s, -, hs⟩ := IsClosed.exists_closed_singleton isClosed_univ
    ⟨x.base (IsLocalRing.closedPoint k), Set.mem_univ _⟩
  exact hP s hs

/-- Nothing is potentially pure for the empty purity predicate.
Catalogue: rt-def-potentially-pure-complex. -/
theorem not_isPotentiallyPure_bot (p : ℕ) {X S : Scheme.{u}} (f : X ⟶ S) (K : D.Fiber X) :
    ¬ D.IsPotentiallyPure (fun _ => False) p k f K := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  exact h

/-- Nothing over an empty base `S` is potentially pure: `S` is the spectrum of a local ring.
Catalogue: rt-def-potentially-pure-complex. -/
theorem not_isPotentiallyPure_of_isEmpty (IsPure : ∀ {Y : Scheme.{u}}, D.Fiber Y → Prop)
    (p : ℕ) {X S : Scheme.{u}} [IsEmpty S] (f : X ⟶ S) (K : D.Fiber X) :
    ¬ D.IsPotentiallyPure IsPure p k f K := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, R, _, eS, _, _, _, _, _, _, hφ, _⟩
  have := hφ.1
  exact ‹IsEmpty S›.false (eS.inv.base (IsLocalRing.closedPoint R))

end CategoryTheory.PullbackTensorFormalism

namespace CategoryTheory.PullbackTensorFormalism

variable (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{0}) (k : Type) [Field k] [IsAlgClosed k]

/-- A sheaf on `Spec k` pulled back from `Spec ℤ` potentially has the property `P` that the
residue field is finite: `P` is evaluated on the fibres over the closed points `(p)` of
`Spec ℤ`, with residue field `F_p`.
`P` depends on the fibre, so this fails if `P` is also asked at the generic point (residue
field `ℚ`).
Catalogue: rt-def-potentially-having-property-p. -/
theorem isPotentially_finite_of_specZ (F₀ : D.Fiber (Spec (.of ℤ))) :
    D.IsPotentially (fun {_ L} _ _ => Finite L) k (𝟙 _)
      ((D.inverseImage (Spec.map (CommRingCat.ofHom (algebraMap ℤ k)))).obj F₀) := by
  set x : Spec (.of k) ⟶ Spec (.of ℤ) := Spec.map (CommRingCat.ofHom (algebraMap ℤ k))
  have hZ : IsIso (terminal.from (Spec (.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal terminalIsTerminal _
  have hx : inv (pullback.snd (𝟙 (Spec (.of ℤ))) x) ≫ pullback.fst (𝟙 _) x = x := by
    rw [IsIso.inv_comp_eq]; simpa using pullback.condition (f := 𝟙 (Spec (.of ℤ))) (g := x)
  refine ⟨Spec (.of ℤ), Spec (.of ℤ), 𝟙 _, x, F₀, (asIso (pullback.snd (𝟙 _) x)).symm,
    inferInstance, inferInstance, inferInstance, inferInstance, by simp,
    ⟨eqToIso (congrArg (fun m => (D.inverseImage m).obj F₀) hx)⟩, fun s hs => ?_⟩
  have : s.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).1 hs
  have : Finite (ℤ ⧸ s.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ring.ne_bot_of_isMaximal_of_not_isField this
      Int.not_isField)
  show Finite _
  exact Finite.of_equiv _
    (Scheme.Spec.residueFieldIso (.of ℤ) s).commRingCatIsoToRingEquiv.symm.toEquiv

end CategoryTheory.PullbackTensorFormalism

/-- The identity of a henselian local ring is a henselization.
Catalogue: rt-def-henselization-strict-henselization. -/
theorem RingHom.isHenselization_id (R : Type u) [CommRing R] [HenselianLocalRing R] :
    (RingHom.id R).IsHenselization :=
  ⟨inferInstance, isLocalHom_id R, fun _ _ _ ψ hψ =>
    ⟨ψ, ⟨hψ, RingHom.comp_id ψ⟩, fun χ hχ => by rw [← hχ.2, RingHom.comp_id]⟩⟩

/-- A henselization `φ : A → R` of a henselian local ring `A` is an isomorphism: the local map
`χ : R → A` through which `id_A` factors is a two-sided inverse, since `φ ∘ χ` and `id_R` both
factor `φ` through `φ`, and such a factorisation is unique.
Catalogue: rt-def-henselization-strict-henselization. -/
theorem RingHom.IsHenselization.exists_inverse_of_henselianLocalRing {A R : Type u} [CommRing A]
    [HenselianLocalRing A] [CommRing R] {φ : A →+* R} (h : φ.IsHenselization) :
    ∃ χ : R →+* A, χ.comp φ = RingHom.id A ∧ φ.comp χ = RingHom.id R := by
  obtain ⟨hR, hφ, hu⟩ := h
  obtain ⟨χ, ⟨hχ, hχφ⟩, -⟩ := hu A (RingHom.id A) (isLocalHom_id A)
  refine ⟨χ, hχφ, ?_⟩
  obtain ⟨θ, -, hθ⟩ := hu R φ hφ
  have h1 : φ.comp χ = θ := hθ _ ⟨by
    have := hχ; exact RingHom.isLocalHom_comp φ χ, by rw [RingHom.comp_assoc, hχφ]; rfl⟩
  have h2 : RingHom.id R = θ := hθ _ ⟨isLocalHom_id R, RingHom.id_comp φ⟩
  rw [h1, ← h2]

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (H : Type*) [Group H]
  [Fintype H] [DecidableEq H] [MulSemiringAction H A] [FaithfulSMul H A]
  (hres : ∀ a : A, ∃ b : A, (∀ h : H, h • b = b) ∧ a - b ∈ IsLocalRing.maximalIdeal A)

/-- `⟨a_H, 1⟩ = 0`: the values of the Artin character sum to zero.
Catalogue: rt-def-artin-character. -/
theorem sum_artinCharacter : ∑ h, artinCharacter A H hres h = 0 := by
  have h1 : artinCharacter A H hres 1 =
      ∑ h ∈ Finset.univ.erase (1 : H), ((⨅ a : A, addVal A (h • a - a)).toNat : ℤ) := if_pos rfl
  have h2 : ∀ h ∈ Finset.univ.erase (1 : H),
      artinCharacter A H hres h = -((⨅ a : A, addVal A (h • a - a)).toNat : ℤ) :=
    fun h hh => if_neg (Finset.ne_of_mem_erase hh)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)), h1, Finset.sum_congr rfl h2,
    Finset.sum_neg_distrib, add_neg_cancel]

/-- Sign: `a_H(h) ≤ 0` for `h ≠ 1` and `a_H(1) ≥ 0`.
Catalogue: rt-def-artin-character. -/
theorem artinCharacter_nonpos_and_one_nonneg :
    (∀ h : H, h ≠ 1 → artinCharacter A H hres h ≤ 0) ∧ 0 ≤ artinCharacter A H hres 1 := by
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [artinCharacter, if_neg hh]
    exact neg_nonpos.2 (Nat.cast_nonneg _)
  · rw [artinCharacter, if_pos rfl]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- `a_H(h) ≤ -1` for `h ≠ 1`: `h` moves some `a` (faithfulness), so `i(h) < ∞`, and
`h a - a ∈ 𝔪` for all `a` (`a ≡ b` with `b` invariant, so `h a - a = h (a - b) - (a - b)`), so
`i(h) ≥ 1`.
Catalogue: rt-def-artin-character. -/
theorem artinCharacter_le_neg_one {h : H} (hh : h ≠ 1) : artinCharacter A H hres h ≤ -1 := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, h • a₀ ≠ a₀ := by
    by_contra hc
    push Not at hc
    exact hh (FaithfulSMul.eq_of_smul_eq_smul fun a => by rw [one_smul]; exact hc a)
  have hne : (⨅ a : A, addVal A (h • a - a)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Ne, addVal_eq_top_iff]; exact sub_ne_zero.2 ha₀) (iInf_le _ a₀)
  have hin : ∀ a : A, h • a - a ∈ IsLocalRing.maximalIdeal A := fun a => by
    obtain ⟨b, hb, hab⟩ := hres a
    have hm : h • (a - b) ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hab ⊢
      exact fun hu => hab (by
        simpa using hu.map (MulSemiringAction.toRingEquiv H A h⁻¹).toRingHom)
    have : h • a - a = h • (a - b) - (a - b) := by rw [smul_sub, hb]; ring
    rw [this]
    exact sub_mem hm hab
  have hge : 1 ≤ ⨅ a : A, addVal A (h • a - a) := le_iInf fun a => by
    rw [Order.one_le_iff_ne_zero, Ne, addVal_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).1 (hin a)
  rw [artinCharacter, if_neg hh]
  generalize (⨅ a : A, addVal A (h • a - a)) = I at hne hge
  lift I to ℕ using hne
  have : 1 ≤ I := by exact_mod_cast hge
  simp only [ENat.toNat_natCast]
  omega

end IsDiscreteValuationRing

