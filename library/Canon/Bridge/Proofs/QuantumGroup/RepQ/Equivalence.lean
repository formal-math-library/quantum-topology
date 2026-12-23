/-
The functor from `Rep_q^fd(G)` to integral representations is an equivalence.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Lattice
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour
import Mathlib.RingTheory.Localization.Integral

/-!
# `Rep_q^fd(G)` and integral representations

The parameter is transcendental, so a free module has no torsion for the quantum factorials: a
linear map that commutes with `E i`, `F i` and preserves the weights commutes with the integral
form, and every integral representation is a module of the integral form.

## Main statements

* `QuantumGroup.FreeLusztigRep.toRepQFd.full`, `QuantumGroup.FreeLusztigRep.toRepQFd.essSurj`,
  `QuantumGroup.FreeLusztigRep.toRepQFd.isEquivalence`
-/

open CategoryTheory
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace QuantumGroup

namespace FreeLusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} [RingHomInvPair σ σ] {d : ℕ}
  (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d) (hd : 0 < d)
  {J X : Type} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)

include hq in
/-- The twist of the parameter of the other part of the library is `q`. -/
theorem map_twist_rootVariable_pow :
    Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (Canon.rootVariable ^ d) = q := by
  rw [← hq]
  exact Units.ext RingHomInvPair.comp_apply_eq

include hq hd in
/-- The parameter is transcendental. -/
theorem transcendental_parameter :
    Transcendental ℚ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹])) := by
  let g : Polynomial ℤ →+* FractionRing ℤ[T;T⁻¹] :=
    (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp (σ.comp Polynomial.toLaurent)
  let ψ : Polynomial ℤ →ₐ[ℤ] FractionRing ℤ[T;T⁻¹] :=
    { g with commutes' := fun n => by simp }
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp
      ((Function.LeftInverse.injective (g := σ) fun _ => RingHomInvPair.comp_apply_eq).comp
        Polynomial.toLaurent_injective)
  have h : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹]) =
      ψ (Polynomial.X ^ d) := by
    rw [← map_twist_rootVariable_pow hq]
    show _ = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
      (σ (Polynomial.toLaurent (Polynomial.X ^ d : Polynomial ℤ)))
    rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow Polynomial.toLaurent,
      Polynomial.toLaurent_X, Canon.rootVariable, IsUnit.unit_spec]
    rfl
  intro halg
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := FractionRing ℤ[T;T⁻¹])
    fun n => by rw [eq_intCast, eq_intCast, map_intCast]
  rw [h, ← IsFractionRing.isAlgebraic_iff ℤ ℚ (FractionRing ℤ[T;T⁻¹]),
    isAlgebraic_algHom_iff ψ hψ] at halg
  exact (Polynomial.transcendental_X ℤ).pow hd halg

/-- The map of `ℚ(X)` to the field of fractions that sends `X` to `q`. -/
def genericToFraction : RatFunc ℚ →+* FractionRing ℤ[T;T⁻¹] :=
  RatFunc.liftRingHom (Polynomial.aeval
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹]))).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 (transcendental_parameter hq hd)))

theorem genericToFraction_genericParameter :
    genericToFraction hq hd (genericParameter ℚ : RatFunc ℚ) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹]) := by
  show RatFunc.liftRingHom _ _ RatFunc.X = _
  rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
  exact Polynomial.aeval_X _

include hq hd in
/-- The quantum factorials do not vanish. -/
theorem qFactorial_ne_zero_parameter (i : I) (n : ℕ) : qFactorial (q ^ G.cartan.d i) n ≠ 0 :=
  LusztigRep.qFactorial_ne_zero_of_map (genericToFraction_genericParameter hq hd) i n

include hq hd in
/-- The parameter is not a root of unity. -/
theorem parameter_pow_ne_one (n : ℕ) (hn : n ≠ 0) : q ^ n ≠ 1 := fun h => by
  refine (transcendental_parameter hq hd).pow (Nat.pos_of_ne_zero hn) ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]
  exact isAlgebraic_one

section Full

include hq hd in
/-- A linear map that commutes with the first divided powers and preserves the degrees is a
morphism. -/
theorem comm_rho_of_one {V W : LusztigRep G ℤ[T;T⁻¹] q} [Module.Free ℤ[T;T⁻¹] W.V]
    (φ : V.V →ₗ[ℤ[T;T⁻¹]] W.V) (hw : ∀ x, ∀ v ∈ V.weight x, φ v ∈ W.weight x)
    (hE : ∀ i, φ ∘ₗ V.ρ (RestrictedUq.E G.latticeDatum _ q i 1) =
      W.ρ (RestrictedUq.E G.latticeDatum _ q i 1) ∘ₗ φ)
    (hF : ∀ i, φ ∘ₗ V.ρ (RestrictedUq.F G.latticeDatum _ q i 1) =
      W.ρ (RestrictedUq.F G.latticeDatum _ q i 1) ∘ₗ φ)
    (a : RestrictedUq G.latticeDatum ℤ[T;T⁻¹] q) : φ ∘ₗ V.ρ a = W.ρ a ∘ₗ φ := by
  have hpow : ∀ (x : RestrictedUq G.latticeDatum ℤ[T;T⁻¹] q), φ ∘ₗ V.ρ x = W.ρ x ∘ₗ φ →
      ∀ n : ℕ, φ ∘ₗ V.ρ (x ^ n) = W.ρ (x ^ n) ∘ₗ φ := fun x hx n => by
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ih =>
      rw [pow_succ, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hx, LinearMap.comp_assoc]
  have hdiv : ∀ (i : I) (n : ℕ) (x y : RestrictedUq G.latticeDatum ℤ[T;T⁻¹] q),
      φ ∘ₗ V.ρ x = W.ρ x ∘ₗ φ → x ^ n = qFactorial (q ^ G.cartan.d i) n • y →
      φ ∘ₗ V.ρ y = W.ρ y ∘ₗ φ := fun i n x y hx hy => by
    have h := hpow x hx n
    rw [hy, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp] at h
    exact LinearMap.ext fun v => smul_right_injective W.V
      (qFactorial_ne_zero_parameter (G := G) hq hd i n) (LinearMap.congr_fun h v)
  have ha : a ∈ Algebra.adjoin ℤ[T;T⁻¹]
      (Set.range (fun p : I × ℕ => RestrictedUq.E G.latticeDatum _ q p.1 p.2) ∪
        Set.range (fun p : I × ℕ => RestrictedUq.F G.latticeDatum _ q p.1 p.2) ∪
        Set.range (RestrictedUq.K G.latticeDatum ℤ[T;T⁻¹] q)) := by
    rw [RestrictedUq.adjoin_generators]
    exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact hdiv i n _ _ (hE i) (RestrictedUq.E_one_pow _ _ _ i n)
    · exact hdiv i n _ _ (hF i) (RestrictedUq.F_one_pow _ _ _ i n)
    · refine V.linearMap_ext fun x v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, V.K_apply μ x v hv, map_smul,
        W.K_apply μ x _ (hw x v hv)]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v => map_smul φ c v
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

include hd in
theorem toRepQFd.full : (toRepQFd (G := G) hq eI eX).Full where
  map_surjective {V W} g := by
    let φ : V.obj.V →ₗ[ℤ[T;T⁻¹]] W.obj.V :=
      (LinearEquiv.arrowCongrAddEquiv (toTwisted σ V.obj.V) (toTwisted σ W.obj.V)).symm
        g.hom.toLinearMap
    have hφ : ∀ v, toTwisted σ W.obj.V (φ v) = g.hom.toLinearMap (toTwisted σ V.obj.V v) :=
      fun v => (toTwisted σ W.obj.V).apply_symm_apply _
    have hw : ∀ x, ∀ v ∈ V.obj.weight x, φ v ∈ W.obj.weight x := fun x v hv => by
      obtain ⟨w, hw, hw'⟩ := g.hom.map_mem (eX.symm x) (toTwisted σ V.obj.V v)
        ⟨v, by simpa using hv, rfl⟩
      rw [eX.apply_symm_apply] at hw
      have h : w = φ v := (toTwisted σ W.obj.V).injective (hw'.trans (hφ v).symm)
      exact h ▸ hw
    refine ⟨ObjectProperty.homMk ⟨φ, comm_rho_of_one hq hd φ hw (fun i => ?_) (fun i => ?_), hw⟩,
      ?_⟩
    · refine LinearMap.ext fun v => (toTwisted σ W.obj.V).injective ?_
      have h := g.hom.comm_E (eI.symm i) (toTwisted σ V.obj.V v)
      simp only [toRepQFd, toWeightRepresentation, Equiv.apply_symm_apply] at h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ]
      exact h.trans ((congrArg _ (hφ v).symm).trans (twistEnd_apply σ _ _))
    · refine LinearMap.ext fun v => (toTwisted σ W.obj.V).injective ?_
      have h := g.hom.comm_F (eI.symm i) (toTwisted σ V.obj.V v)
      simp only [toRepQFd, toWeightRepresentation, Equiv.apply_symm_apply] at h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ]
      exact h.trans ((congrArg _ (hφ v).symm).trans (twistEnd_apply σ _ _))
    · exact ObjectProperty.hom_ext _ (Canon.WeightRepresentation.hom_ext
        ((LinearEquiv.arrowCongrAddEquiv (toTwisted σ V.obj.V)
          (toTwisted σ W.obj.V)).apply_symm_apply g.hom.toLinearMap))

end Full

include hd in
theorem toRepQFd.essSurj : (toRepQFd (G := G) hq eI eX).EssSurj where
  mem_essImage W := by
    have : IsNoetherianRing ℤ[T;T⁻¹] := IsLocalization.isNoetherianRing
      (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
    have hpar : ∀ i, Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
        ((Canon.rootVariable ^ d) ^ G.cartan.d i) = q ^ G.cartan.d i := fun i => by
      rw [map_pow, map_twist_rootVariable_pow hq]
    have hroot : ∀ i, eX ((G.otherRootDatum eI eX).root (eI.symm i)) = G.root i := fun i => by
      simp
    let τ := toTwisted σ W.obj.space
    have hmem : ∀ {x : X} {v : W.obj.space}, v ∈ W.obj.weightSpace x →
        τ v ∈ (W.obj.weightSpace (eX.symm (eX x))).map τ.toLinearMap := fun {x v} hv => by
      rw [eX.symm_apply_apply]
      exact ⟨v, hv, rfl⟩
    obtain ⟨W', φ, hφw, hφE, hφF⟩ := LusztigRep.exists_of_operators (G := G)
      (genericToFraction_genericParameter hq hd)
      (fun x => (W.obj.weightSpace (eX.symm x)).map τ.toLinearMap)
      ((W.obj.weightSpace_indep.comp eX.symm.injective).map_orderIso
        (Submodule.orderIsoMapComap τ))
      (by
        rw [← Submodule.map_iSup, eX.symm.surjective.iSup_comp W.obj.weightSpace,
          W.obj.iSup_weightSpace, Submodule.map_top, LinearEquiv.range])
      (fun i => twistEnd σ (W.obj.E (eI.symm i))) (fun i => twistEnd σ (W.obj.F (eI.symm i)))
      (fun i x => by
        rintro _ ⟨v, hv, rfl⟩
        have h := hmem (W.obj.E_mem (eI.symm i) _ v hv)
        rwa [map_add, eX.apply_symm_apply, hroot] at h)
      (fun i x => by
        rintro _ ⟨v, hv, rfl⟩
        have h := hmem (W.obj.F_mem (eI.symm i) _ v hv)
        rwa [map_sub, eX.apply_symm_apply, hroot] at h)
      (fun i x => by
        rintro _ ⟨v, hv, rfl⟩
        show twistEnd σ _ (twistEnd σ _ (τ v)) - twistEnd σ _ (twistEnd σ _ (τ v)) = _ • τ v
        rw [twistEnd_apply, twistEnd_apply, twistEnd_apply, twistEnd_apply, ← map_sub,
          W.obj.E_F_self _ _ v hv, map_smulₛₗ, otherQInt_eq, map_qInt]
        simp [hpar]
        rfl)
      (fun i j hij => by
        rw [← map_mul, ← map_mul, W.obj.E_F_ne _ _ fun h => hij (eI.symm.injective h)])
      (fun i j hij => by
        have h := congrArg (twistEnd σ)
          (W.obj.serre_E (eI.symm i) (eI.symm j) fun h => hij (eI.symm.injective h))
        rw [map_zero] at h
        simp only [Canon.CartanDatum.quantumSerre, ReductiveDatum.otherCartan_a,
          ReductiveDatum.otherCartan_d, Equiv.apply_symm_apply, otherQBinom_eq] at h
        change twistEnd σ (qSerre ℤ[T;T⁻¹] ((Canon.rootVariable ^ d) ^ G.cartan.d i)
          (G.cartan.serreExp i j) (W.obj.E (eI.symm i)) (W.obj.E (eI.symm j))) = 0 at h
        rwa [twistEnd_qSerre, hpar] at h)
      (fun i j hij => by
        have h := congrArg (twistEnd σ)
          (W.obj.serre_F (eI.symm i) (eI.symm j) fun h => hij (eI.symm.injective h))
        rw [map_zero] at h
        simp only [Canon.CartanDatum.quantumSerre, ReductiveDatum.otherCartan_a,
          ReductiveDatum.otherCartan_d, Equiv.apply_symm_apply, otherQBinom_eq] at h
        change twistEnd σ (qSerre ℤ[T;T⁻¹] ((Canon.rootVariable ^ d) ^ G.cartan.d i)
          (G.cartan.serreExp i j) (W.obj.F (eI.symm i)) (W.obj.F (eI.symm j))) = 0 at h
        rwa [twistEnd_qSerre, hpar] at h)
      (fun i n => by
        obtain ⟨A, hA⟩ := (W.property (eI.symm i)).1 n
        refine ⟨twistEnd σ A, ?_⟩
        rw [← map_pow, hA, twistEnd_smul, otherQFactorial_eq, map_qFactorial]
        simp [hpar])
      (fun i n => by
        obtain ⟨A, hA⟩ := (W.property (eI.symm i)).2 n
        refine ⟨twistEnd σ A, ?_⟩
        rw [← map_pow, hA, twistEnd_smul, otherQFactorial_eq, map_qFactorial]
        simp [hpar])
    let V : FreeLusztigRep G ℤ[T;T⁻¹] q :=
      ⟨W', Module.Finite.equiv φ, Module.Free.of_equiv φ⟩
    let e : Twisted σ W'.V ≃ₗ[ℤ[T;T⁻¹]] W.obj.space :=
      (toTwisted σ W'.V).symm.trans (φ.symm.trans (toTwisted σ W.obj.space).symm)
    have he : ∀ v, e (toTwisted σ W'.V (φ (τ v))) = v := fun v => by simp [e, τ]
    have hsurj : ∀ y : Twisted σ W'.V, ∃ v, toTwisted σ W'.V (φ (τ v)) = y := fun y =>
      ⟨τ.symm (φ.symm ((toTwisted σ W'.V).symm y)), by simp⟩
    refine ⟨V, ⟨ObjectProperty.isoMk _ (Canon.WeightRepresentation.isoOfLinearEquiv
      (V := V.toWeightRepresentation hq eI eX) (W := W.obj) e ?_ ?_ ?_ ?_)⟩⟩
    · rintro x y ⟨w, hw, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective w
      obtain ⟨v, hv, rfl⟩ := (hφw _ _).1 hw
      rw [eX.symm_apply_apply] at hv
      exact (he v).symm ▸ hv
    · intro x v hv
      refine ⟨φ (τ v), ?_, e.injective ((he v).trans (e.apply_symm_apply v).symm)⟩
      exact (hφw _ _).2 (hmem hv)
    · intro i y
      obtain ⟨v, rfl⟩ := hsurj y
      show e (twistEnd σ (W'.ρ _) (toTwisted σ W'.V (φ (τ v)))) = _
      rw [he, twistEnd_apply, hφE]
      show e (toTwisted σ W'.V (φ (τ (W.obj.E (eI.symm (eI i)) v)))) = _
      rw [he, eI.symm_apply_apply]
    · intro i y
      obtain ⟨v, rfl⟩ := hsurj y
      show e (twistEnd σ (W'.ρ _) (toTwisted σ W'.V (φ (τ v)))) = _
      rw [he, twistEnd_apply, hφF]
      show e (toTwisted σ W'.V (φ (τ (W.obj.F (eI.symm (eI i)) v)))) = _
      rw [he, eI.symm_apply_apply]

include hd in
/-- The functor to integral representations is an equivalence. -/
theorem toRepQFd.isEquivalence : (toRepQFd (G := G) hq eI eX).IsEquivalence where
  full := toRepQFd.full hq hd eI eX
  essSurj := toRepQFd.essSurj hq hd eI eX

end FreeLusztigRep

end QuantumGroup

end
