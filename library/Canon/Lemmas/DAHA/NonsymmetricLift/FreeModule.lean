/-
Free nonsymmetric modules of lattices of figure-eight sequences.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.Lemmas.DAHA.NonsymmetricLift.CrossedModule
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightLattice
import Canon.Lemmas.DAHA.NonsymmetricLift.LaurentDivisibility
import Canon.Lemmas.DAHA.RankOne.SpecialisedAction

/-!
# Nonsymmetric modules of figure-eight lattices

Let a module over the symmetric part of the quantum torus over `ℂ[t^{±1}]` map injectively onto a
lattice of invariant figure-eight sequences. The lift of the lattice is a nonsymmetric module of
it which is free over the Laurent polynomials in `X`, and every such free nonsymmetric module is
equivariantly the lift; so `1 - s Y` maps each into its multiples by `1 - t² X²`.

## Main results

* `DAHA.RankOne.FigureEight.IsLattice.exists_free_symmetricPart`
* `DAHA.RankOne.FigureEight.IsLattice.exists_sub_smul_eq`
* `DAHA.RankOne.FigureEight.IsLattice.existsUnique_linearEquiv`
-/

open Skein
open scoped LaurentPolynomial
open LaurentPolynomial (C T)

noncomputable section

namespace DAHA.RankOne

section Symmetrizer

variable {R : Type*} [CommRing R] [Algebra ℚ R] {q : Rˣ} {N : Type*} [AddCommGroup N]
  [Module (CrossedProduct R q) N]

/-- The vectors fixed by the symmetriser are those fixed by the involution. -/
theorem symmetrizer_smul_eq_self_iff (x : N) : symmetrizer q • x = x ↔ s q • x = x := by
  have h : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_add, ← map_one (algebraMap ℚ R)]
    norm_num
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← hx, smul_smul, symmetrizer, mul_smul_comm, mul_add, mul_one, s_mul_s, add_comm]
  · rw [symmetrizer, Algebra.smul_def, mul_smul, add_smul, one_smul, hx, smul_add, ← add_smul,
      ← map_add, h, map_one, one_smul]

end Symmetrizer

/-- A monomial in `X` acts on a module as a multiple of a power of `X`. -/
theorem evalX_C_mul_T_smul {R : Type*} [CommRing R] (q : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (CrossedProduct R q) M] [Module R M] [IsScalarTower R (CrossedProduct R q) M]
    (r : R) (i : ℤ) (m : M) :
    evalX q (C r * T i) • m = r • (TorusRep.ofModule q M).mono i 0 m := by
  rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_assoc, evalX_T,
    TorusRep.ofModule_mono_apply, mul_zero, zpow_zero, Units.val_one, one_smul]

/-- A linear map of modules over the crossed product which commutes with the monomials and the
involution is linear over the crossed product. -/
theorem map_smul_of_equivariant {R : Type*} [CommRing R] {q : Rˣ} {V W : Type*}
    [AddCommGroup V] [Module (CrossedProduct R q) V] [Module R V]
    [IsScalarTower R (CrossedProduct R q) V] [AddCommGroup W] [Module (CrossedProduct R q) W]
    [Module R W] [IsScalarTower R (CrossedProduct R q) W] (f : V →ₗ[R] W)
    (hm : ∀ i k v, f ((TorusRep.ofModule q V).mono i k v) =
      (TorusRep.ofModule q W).mono i k (f v))
    (hs : ∀ v, f (s q • v) = s q • f v) (a : CrossedProduct R q) (v : V) :
    f (a • v) = a • f v := by
  have he : ∀ (c : ℤ × ℤ) v, f (ofTorus q (QuantumTorus.e q detForm c) • v) =
      ofTorus q (QuantumTorus.e q detForm c) • f v := fun c v => by
    have h := hm c.1 c.2 v
    rw [TorusRep.ofModule_mono_apply, TorusRep.ofModule_mono_apply, map_smul] at h
    exact (Units.isUnit _).smul_left_cancel.1 h
  have ht : ∀ (u : QuantumTorus R q detForm) v, f (ofTorus q u • v) = ofTorus q u • f v := by
    intro u
    induction (Submodule.eq_top_iff'.1 (QuantumTorus.span_e (q := q) (ω := detForm)) u)
      using Submodule.span_induction with
    | mem u hu => obtain ⟨c, rfl⟩ := hu; exact he c
    | zero => simp
    | add a b _ _ ha hb => intro v; simp only [map_add, add_smul, ha, hb]
    | smul r a _ ha => intro v; simp only [map_smul, smul_assoc, ha]
  induction a using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | single g u =>
    rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd) with h | h
    · obtain rfl : g = 1 := h
      exact ht u v
    · obtain rfl : g = Multiplicative.ofAdd 1 := h
      have e : (SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) u :
          CrossedProduct R q) = ofTorus q u * s q := by
        rw [ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
      rw [e, mul_smul, mul_smul, ht, hs]

namespace FigureEight

variable {F : Type} [Field F] [Algebra ℂ[T;T⁻¹] F] {A : (ℂ[T;T⁻¹])ˣ}

/-- The crossed product acts on sequences through their values at `X`. -/
theorem crossedHom_evalX (f : ℂ[T;T⁻¹][T;T⁻¹]) (w : ℤ → F) :
    (seqRep F A).crossedHom (evalX A f) w = seqEval F A f * w := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, LinearMap.add_apply, hf, hg, map_add, add_mul]
  | C_mul_T i r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, evalX_T,
      TorusRep.crossedHom_ofTorus, TorusRep.torusHom_e, LinearMap.smul_apply,
      LinearMap.smul_apply, LaurentPolynomial.smul_eq_C_mul, map_mul, mul_assoc, seqEval_C_mul,
      seqEval_T_mul]
    simp

variable [IsFractionRing ℂ[T;T⁻¹] F] (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
  {P : Type} [AddCommGroup P] [Module ℂ[T;T⁻¹] P]
  {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]] Module.End ℂ[T;T⁻¹] P}
  {Ψ : P →ₗ[ℂ[T;T⁻¹]] (ℤ → F)} {l : Fin 3 → ℤ → F} (hinj : Function.Injective Ψ)
  (hw : ∀ w v, Ψ (ρ w v) =
    (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v))
  (hL : IsLattice A (LinearMap.range Ψ) l)
include hA hinj hw hL

/-- **Existence.** The lift of the lattice is a free module with the lattice as symmetric part. -/
theorem IsLattice.exists_free_symmetricPart :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (CrossedProduct ℂ[T;T⁻¹] A) M)
      (_ : Module ℂ[T;T⁻¹] M) (_ : IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M)
      (η : P →ₗ[ℂ[T;T⁻¹]] M), (Function.Injective η ∧
        (∀ x, x ∈ LinearMap.range η ↔ symmetrizer A • x = x) ∧
          ∀ w v, η (ρ w v) = ofTorus A w • η v) ∧ IsFreeOverX A M := by
  obtain ⟨b, hb, hbM, -⟩ := hL.exists_basis_lift hA
  let _ : Module (CrossedProduct ℂ[T;T⁻¹] A) (ℤ → F) :=
    Module.compHom _ (seqRep F A).crossedHom.toRingHom
  have hsm : ∀ (a : CrossedProduct ℂ[T;T⁻¹] A) (w : ℤ → F),
      a • w = (seqRep F A).crossedHom a w := fun _ _ => rfl
  have : IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) (ℤ → F) := ⟨fun r a w => by
    rw [hsm, hsm, map_smul]; rfl⟩
  let MS : Submodule (CrossedProduct ℂ[T;T⁻¹] A) (ℤ → F) :=
    { carrier := (seqRep F A).lift (LinearMap.range Ψ)
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a w hw => (seqRep F A).crossedHom_mem
        (fun i k w hw => (seqRep F A).mono_mem_lift hw i k)
        (fun w hw => (seqRep F A).s_mem_lift hw) a hw }
  let η : P →ₗ[ℂ[T;T⁻¹]] MS :=
    { toFun := fun v => ⟨Ψ v, (seqRep F A).le_lift hL.fixed hL.symm_mem ⟨v, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (map_add Ψ u v)
      map_smul' := fun r v => Subtype.ext (map_smul Ψ r v) }
  refine ⟨MS, inferInstance, inferInstance, inferInstance, inferInstance, η,
    ⟨fun u v h => hinj (congrArg Subtype.val h), fun x => ⟨?_, fun hx => ?_⟩,
      fun w v => Subtype.ext (hw w v)⟩, ?_⟩
  · rintro ⟨v, rfl⟩
    rw [symmetrizer_smul_eq_self_iff]
    refine Subtype.ext ?_
    show (seqRep F A).crossedHom (s A) (Ψ v) = Ψ v
    rw [TorusRep.crossedHom_s, hL.fixed _ ⟨v, rfl⟩]
  · rw [symmetrizer_smul_eq_self_iff] at hx
    have hx' : (seqRep F A).crossedHom (s A) x.1 = x.1 := congrArg Subtype.val hx
    rw [TorusRep.crossedHom_s] at hx'
    obtain ⟨v, hv⟩ := mem_of_mem_lift_of_fixed x.2 hx'
    exact ⟨v, Subtype.ext hv⟩
  · let _ : Module ℂ[T;T⁻¹][T;T⁻¹] MS := Module.compHom MS (evalX A).toRingHom
    have hval : ∀ (f : ℂ[T;T⁻¹][T;T⁻¹]) (x : MS), (f • x).1 = seqEval F A f * x.1 :=
      fun f x => crossedHom_evalX f x.1
    let b' : Fin 3 → MS := fun j => ⟨b j, (hbM _).2 ⟨Pi.single j 1, by simp [Pi.single_apply]⟩⟩
    have hsum : ∀ g : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹],
        (∑ j, g j • b' j).1 = ∑ j, seqEval F A (g j) * b j := fun g => by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ => hval _ _
    refine Module.Free.of_basis (Module.Basis.mk (v := b') ?_ fun x _ => ?_)
    · exact Fintype.linearIndependent_iff.2 fun g hg =>
        congrFun (hb g ((hsum g).symm.trans (congrArg Subtype.val hg)))
    · obtain ⟨g, hg⟩ := (hbM _).1 x.2
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨g, Subtype.ext ((hsum g).trans hg)⟩

/-- **Embedding.** A free nonsymmetric module is equivariantly the lift of the lattice. -/
theorem IsLattice.exists_lift_embedding (M : Type) [AddCommGroup M]
    [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
    [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M] {η : P →ₗ[ℂ[T;T⁻¹]] M}
    (hη : IsNonsymmetricModule ρ η) (hfree : IsFreeOverX A M) :
    ∃ ψ : M →ₗ[ℂ[T;T⁻¹]] (ℤ → F),
      (∀ i k v, ψ ((TorusRep.ofModule A M).mono i k v) = (seqRep F A).mono i k (ψ v)) ∧
        (∀ v, ψ ((TorusRep.ofModule A M).s v) = (seqRep F A).s (ψ v)) ∧ Function.Injective ψ ∧
          LinearMap.range ψ = (seqRep F A).lift (LinearMap.range Ψ) ∧ ∀ v, ψ (η v) = Ψ v := by
  obtain ⟨π, hπη, hηπ⟩ := exists_linearMap_retraction hη
  let σ := seqRep F A
  let τ := TorusRep.ofModule A M
  let _ : Module ℂ[T;T⁻¹][T;T⁻¹] M := Module.compHom M (evalX A).toRingHom
  have : Module.Free ℂ[T;T⁻¹][T;T⁻¹] M := hfree
  have hC : ∀ (r : ℂ[T;T⁻¹]) (v : M), (C r : ℂ[T;T⁻¹][T;T⁻¹]) • v = r • v := fun r v => by
    show evalX A (C r) • v = r • v
    rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, algebraMap_smul]
  have hT : ∀ (i : ℤ) (v : M), (T i : ℂ[T;T⁻¹][T;T⁻¹]) • v = τ.mono i 0 v := fun i v => by
    show evalX A (T i) • v = _
    rw [← one_mul (T i), ← map_one C, evalX_C_mul_T_smul, one_smul]
  have hq : (A : ℂ[T;T⁻¹]) ^ 4 - 1 ≠ 0 := fun h =>
    pow_four_sub_one_ne_zero (param_zpow_ne_one (F := F) A hA) (by
      have h' := congrArg (algebraMap ℂ[T;T⁻¹] F) h
      simpa [param] using h')
  have hc := seqRep_bijective_smul F A
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 hq)
  have htf : ∀ {r : ℂ[T;T⁻¹]}, r ≠ 0 → ∀ v : M, r • v = 0 → v = 0 := fun {r} hr v hv => by
    have h1 : (C r : ℂ[T;T⁻¹][T;T⁻¹]) • v = 0 := by rw [hC, hv]
    refine (smul_eq_zero.1 h1).resolve_left fun h => hr ?_
    simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) 1) h
  have htwo : (2 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
    have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  -- the fixed vectors are those of `P`
  have hfix : ∀ v : M, τ.s v = v → η (π v) = v := fun v hv => by
    rw [hηπ, (symmetrizer_smul_eq_self_iff v).2 hv]
  let f : M →ₗ[ℂ[T;T⁻¹]] (ℤ → F) := Ψ ∘ₗ π ∘ₗ τ.e
  obtain ⟨ψ, hm, hs, he⟩ := TorusRep.exists_lift (ρ := τ) (σ := σ) hc f
    (fun v => hL.fixed _ ⟨_, rfl⟩) (fun i k v => by
      show Ψ (π (τ.e (τ.mono i k (τ.e v)))) = σ.symm i k (Ψ (π (τ.e v)))
      obtain ⟨u, hu⟩ : ∃ u, η u = τ.e v := ⟨_, hfix _ (τ.s_e_apply v)⟩
      rw [τ.e_mono_apply_of_fixed i k (τ.s_e_apply v), ← hu, TorusRep.ofModule_symm_apply,
        ← hη.2.2, ← map_smul, hπη, hπη, map_smul, hw, TorusRep.crossedHom_threaded,
        LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul])
    fun v => by
      show Ψ (π (τ.e (τ.s v))) = Ψ (π (τ.e v))
      rw [TorusRep.e_s_apply]
  have hψfix : ∀ v, τ.s v = v → ψ v = Ψ (π v) := fun v hv => by
    refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero htwo ?_)
    rw [smul_sub, two_smul, two_smul, sub_eq_zero]
    have h1 := he v
    rw [TorusRep.e_apply, ← hs, hv] at h1
    refine h1.trans ?_
    show Ψ (π (τ.e v)) = _
    rw [TorusRep.e_apply, hv, map_add, map_add]
  have hψinj : Function.Injective ψ :=
    TorusRep.injective_of_injective_on_fixed hm hs
      (fun v hv h0 => by
        rw [hψfix v hv, map_eq_zero_iff Ψ hinj] at h0
        rw [← hfix v hv, h0, map_zero])
      (htf hq)
  have hrange : LinearMap.range ψ = σ.lift (LinearMap.range Ψ) :=
    TorusRep.range_eq_lift hm hs (fun w => ⟨by
        rintro ⟨u, rfl⟩
        have hu : τ.s (η u) = η u := by
          rw [TorusRep.ofModule_s_apply]
          exact (symmetrizer_smul_eq_self_iff _).1 ((hη.2.1 _).1 ⟨u, rfl⟩)
        exact ⟨η u, hu, by rw [hψfix _ hu, hπη]⟩,
      by
        rintro ⟨v, hv, rfl⟩
        exact ⟨π v, (hψfix v hv).symm⟩⟩)
      hψinj hc.1 fun n n' h => by
        obtain ⟨w, hw⟩ := exists_C_smul_eq_of_sub_smul (ρ := (A : ℂ[T;T⁻¹]) ^ 4 - 1) (v := n)
          (v' := n') (by rw [sub_smul, hT, hT, hC, h])
        exact ⟨w, by rw [← hC, hw]⟩
  exact ⟨ψ, hm, hs, hψinj, hrange, fun v => by
    rw [hψfix _ ((TorusRep.ofModule_s_apply A M _).trans
      ((symmetrizer_smul_eq_self_iff _).1 ((hη.2.1 _).1 ⟨v, rfl⟩))), hπη]⟩

/-- **Divisibility.** In every free nonsymmetric module `1 - s Y` maps into the multiples by
`1 - A² X²`. -/
theorem IsLattice.exists_sub_smul_eq (M : Type) [AddCommGroup M]
    [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
    [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M] {η : P →ₗ[ℂ[T;T⁻¹]] M}
    (hη : IsNonsymmetricModule ρ η) (hfree : IsFreeOverX A M) (x : M) :
    ∃ d, (1 - algebraMap ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A)
      (((A ^ 2 : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])) * X A * X A) • d = x - (s A * Y A) • x := by
  obtain ⟨b, -, -, hdiv⟩ := hL.exists_basis_lift hA
  obtain ⟨ψ, hm, hs, hψinj, hrange, -⟩ := hL.exists_lift_embedding hA hinj hw M hη hfree
  let σ := seqRep F A
  let τ := TorusRep.ofModule A M
  have hev : ∀ (g : ℂ[T;T⁻¹][T;T⁻¹]) (v : M), ψ (evalX A g • v) = seqEval F A g * ψ v := by
    intro g v
    induction g using LaurentPolynomial.induction_on' with
    | add g g' hg hg' => rw [map_add, add_smul, map_add ψ, hg, hg', map_add, add_mul]
    | C_mul_T i r =>
      rw [evalX_C_mul_T_smul, map_smul, hm, map_mul, mul_assoc, seqEval_C_mul, seqEval_T_mul]
  have hmem : ψ x ∈ σ.lift (LinearMap.range Ψ) := hrange ▸ LinearMap.mem_range_self ψ x
  obtain ⟨d, hd, hdx⟩ := hdiv _ hmem
  rw [← hrange] at hd
  obtain ⟨d, rfl⟩ := hd
  refine ⟨d, hψinj ?_⟩
  have hX : (1 - algebraMap ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A)
      (((A ^ 2 : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])) * X A * X A) =
      evalX A (1 - C ((A : ℂ[T;T⁻¹]) ^ 2) * T 2) := by
    rw [map_sub, map_one, map_mul,
      show (T 2 : ℂ[T;T⁻¹][T;T⁻¹]) = T 1 * T 1 from LaurentPolynomial.T_add 1 1,
      map_mul, evalX_T_one, ← mul_assoc, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes,
      Units.val_pow_eq_pow_val]
  rw [hX, hev, hdx, map_sub, mul_smul]
  show _ = ψ x - ψ (τ.s ((Y A : CrossedProduct ℂ[T;T⁻¹] A) • x))
  rw [hs, show (Y A : CrossedProduct ℂ[T;T⁻¹] A) • x = τ.mono 0 1 x by
    rw [TorusRep.ofModule_mono_apply, zero_mul, zpow_zero, Units.val_one, one_smul]; rfl, hm]

/-- **Uniqueness.** Two free nonsymmetric modules are isomorphic by exactly one isomorphism
compatible with their symmetric parts. -/
theorem IsLattice.existsUnique_linearEquiv (M₁ : Type) [AddCommGroup M₁]
    [Module (CrossedProduct ℂ[T;T⁻¹] A) M₁] [Module ℂ[T;T⁻¹] M₁]
    [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M₁] {η₁ : P →ₗ[ℂ[T;T⁻¹]] M₁}
    (h₁ : IsNonsymmetricModule ρ η₁) (hfree₁ : IsFreeOverX A M₁) (M₂ : Type) [AddCommGroup M₂]
    [Module (CrossedProduct ℂ[T;T⁻¹] A) M₂] [Module ℂ[T;T⁻¹] M₂]
    [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M₂] {η₂ : P →ₗ[ℂ[T;T⁻¹]] M₂}
    (h₂ : IsNonsymmetricModule ρ η₂) (hfree₂ : IsFreeOverX A M₂) :
    ∃! e : M₁ ≃ₗ[CrossedProduct ℂ[T;T⁻¹] A] M₂, ∀ v, e (η₁ v) = η₂ v := by
  obtain ⟨ψ₁, hm₁, hs₁, hi₁, hr₁, hv₁⟩ := hL.exists_lift_embedding hA hinj hw M₁ h₁ hfree₁
  obtain ⟨ψ₂, hm₂, hs₂, hi₂, hr₂, hv₂⟩ := hL.exists_lift_embedding hA hinj hw M₂ h₂ hfree₂
  let E : M₁ ≃ₗ[ℂ[T;T⁻¹]] M₂ := (LinearEquiv.ofInjective ψ₁ hi₁).trans
    ((LinearEquiv.ofEq _ _ (hr₁.trans hr₂.symm)).trans (LinearEquiv.ofInjective ψ₂ hi₂).symm)
  have hE : ∀ x, ψ₂ (E x) = ψ₁ x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ψ₂ hi₂).apply_symm_apply
      (LinearEquiv.ofEq _ _ (hr₁.trans hr₂.symm) (LinearEquiv.ofInjective ψ₁ hi₁ x)))
  have hlin := map_smul_of_equivariant E.toLinearMap
    (fun i k x => hi₂ (by
      show ψ₂ (E _) = ψ₂ (_ : M₂)
      rw [hE, hm₁, hm₂]
      exact congrArg _ (hE x).symm))
    (fun x => hi₂ (by
      show ψ₂ (E _) = ψ₂ (s A • E x)
      rw [hE, ← TorusRep.ofModule_s_apply, ← TorusRep.ofModule_s_apply, hs₁, hs₂, hE]))
  let e₀ : M₁ ≃ₗ[CrossedProduct ℂ[T;T⁻¹] A] M₂ := { E with map_smul' := hlin }
  have he₀ : ∀ v, e₀ (η₁ v) = η₂ v := fun v => hi₂ (by
    show ψ₂ (E _) = _
    rw [hE, hv₁, hv₂])
  refine ⟨e₀, he₀, fun e he => LinearEquiv.ext fun x => sub_eq_zero.1 ?_⟩
  have hq : (A : ℂ[T;T⁻¹]) ^ 4 - 1 ≠ 0 := fun h =>
    pow_four_sub_one_ne_zero (param_zpow_ne_one (F := F) A hA) (by
      have h' := congrArg (algebraMap ℂ[T;T⁻¹] F) h
      simpa [param] using h')
  refine hi₂ ((map_zero ψ₂).symm ▸ ?_)
  refine (seqRep_bijective_smul F A
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 hq)).1 ?_
  show ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • _ = ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • (0 : ℤ → F)
  rw [smul_zero, ← map_smul, TorusRep.pow_four_sub_one_smul_eq_zero
    (ρ := TorusRep.ofModule A M₂) fun i k => ?_, map_zero]
  let τ := TorusRep.ofModule A M₁
  have hcom : ∀ (f : M₁ ≃ₗ[CrossedProduct ℂ[T;T⁻¹] A] M₂),
      (TorusRep.ofModule A M₂).e ((TorusRep.ofModule A M₂).mono i k (f x)) =
        f (τ.e (τ.mono i k x)) := fun f => by
    rw [TorusRep.e_apply, TorusRep.e_apply, map_add, TorusRep.ofModule_s_apply,
      TorusRep.ofModule_s_apply, map_smul, TorusRep.ofModule_mono_apply,
      TorusRep.ofModule_mono_apply, ← algebraMap_smul (CrossedProduct ℂ[T;T⁻¹] A)
        ((A ^ (i * k) : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) (_ : M₁), map_smul, map_smul,
      algebraMap_smul]
  obtain ⟨v, hv⟩ := (h₁.2.1 _).2
    ((symmetrizer_smul_eq_self_iff _).2 (τ.s_e_apply (τ.mono i k x)))
  rw [map_sub, map_sub, hcom, hcom, ← hv, he, he₀, sub_self]

end FigureEight

end DAHA.RankOne

end
