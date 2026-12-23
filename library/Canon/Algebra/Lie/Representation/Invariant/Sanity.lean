import Canon.Algebra.Lie.Representation.Invariant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Algebra.Lie.Abelian
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.FinCases

open Module
open scoped TensorProduct InnerProductSpace

section Irreducible

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard representation `V₁ = K²` of `sl₂(K)` is irreducible. -/
theorem sl_two_isIrreducible_standard (K : Type*) [Field K] :
    LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (Fin 2 → K) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hact : ∀ (i j : Fin 2) (h : i ≠ j), ∀ w ∈ N, w j • Pi.single i (1 : K) ∈ N := by
    intro i j h w hw
    have hmem := N.lie_mem (x := LieAlgebra.SpecialLinear.single i j h (1 : K)) hw
    rwa [LieSubalgebra.coe_bracket_of_module, LieAlgebra.SpecialLinear.val_single,
      Matrix.lie_apply, Matrix.single_mulVec_eq, one_mul] at hmem
  have hone : ∀ (i j : Fin 2) (h : i ≠ j), Pi.single i (1 : K) ∈ N → Pi.single j (1 : K) ∈ N := by
    intro i j h hi
    simpa [Pi.single_apply, h] using hact j i h.symm _ hi
  obtain ⟨v, hvN, hv⟩ : ∃ v ∈ N, v ≠ 0 := by
    by_contra hc
    exact hN ((LieSubmodule.eq_bot_iff N).2 fun m hm => by_contra fun h0 => hc ⟨m, hm, h0⟩)
  have hboth : Pi.single 0 (1 : K) ∈ N ∧ Pi.single 1 (1 : K) ∈ N := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
      have := N.smul_mem (v 0)⁻¹ (hact 1 0 (by decide) v hvN)
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
      exact ⟨hone 1 0 (by decide) this, this⟩
    · have := N.smul_mem (v 1)⁻¹ (hact 0 1 (by decide) v hvN)
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      exact ⟨this, hone 0 1 (by decide) this⟩
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • Pi.single 0 (1 : K) + w 1 • Pi.single 1 (1 : K) := by
    funext i; fin_cases i <;> simp
  rw [hw]
  exact N.add_mem (N.smul_mem _ hboth.1) (N.smul_mem _ hboth.2)

end Irreducible

section Invariants

/-- For the trivial representation every vector is invariant, `V^g = V`. -/
theorem maxTrivSubmodule_eq_top_of_isTrivial (R L M : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [LieModule.IsTrivial L M] : LieModule.maxTrivSubmodule R L M = ⊤ :=
  (LieModule.isTrivial_iff_max_triv_eq_top R L M).1 inferInstance

end Invariants

section Antisymmetrizer

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- For `q = 2` the antisymmetrizer is `½(id − swap)`,
`m ⊗ n ↦ ½ (m ⊗ n − n ⊗ m)`. -/
theorem antisymmetrizer_two_tprod (m n : M) :
    TensorPower.antisymmetrizer R M 2 (PiTensorProduct.tprod R ![m, n]) =
      algebraMap ℚ R (1 / 2) •
        (PiTensorProduct.tprod R ![m, n] - PiTensorProduct.tprod R ![n, m]) := by
  have huniv : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
    intro σ
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have key : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      revert h01
      generalize σ 0 = a
      generalize σ 1 = b
      fin_cases a <;> fin_cases b <;> simp
    rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
    have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp at this
  have hsw : (fun i => ![m, n] ((Equiv.swap (0 : Fin 2) 1).symm i)) = ![n, m] := by
    funext i; fin_cases i <;> rfl
  have hfac : ((Nat.factorial 2 : ℕ) : ℚ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
  rw [TensorPower.antisymmetrizer, hfac, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_add 1 (Equiv.swap 0 1) hne
      (fun σ _ h => absurd (huniv σ) (by tauto)) (by simp) (by simp)]
  have happ : ∀ σ : Equiv.Perm (Fin 2),
      (Equiv.Perm.sign σ • (PiTensorProduct.reindex R (fun _ : Fin 2 => M) σ).toLinearMap)
        (PiTensorProduct.tprod R ![m, n]) =
        Equiv.Perm.sign σ • PiTensorProduct.tprod R (fun i => ![m, n] (σ.symm i)) := fun σ => by
    show Equiv.Perm.sign σ • PiTensorProduct.reindex R (fun _ : Fin 2 => M) σ
      (PiTensorProduct.tprod R ![m, n]) = _
    rw [PiTensorProduct.reindex_tprod]
  congr 1
  rw [happ, happ, Equiv.Perm.sign_one, one_smul, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.neg_smul, one_smul, hsw, sub_eq_add_neg]
  rfl

/-- The antisymmetrizer is idempotent, a projector: `A_q ∘ A_q = A_q`. -/
theorem antisymmetrizer_mul_self (q : ℕ) :
    TensorPower.antisymmetrizer R M q * TensorPower.antisymmetrizer R M q =
      TensorPower.antisymmetrizer R M q := by
  let P : Equiv.Perm (Fin q) → Module.End R (⨂[R]^q M) := fun σ =>
    (PiTensorProduct.reindex R (fun _ : Fin q => M) σ).toLinearMap
  have hPmul : ∀ σ τ, P σ * P τ = P (σ * τ) := fun σ τ => by
    ext v
    simp only [P, LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod]
    rfl
  let S : Module.End R (⨂[R]^q M) := ∑ σ, Equiv.Perm.sign σ • P σ
  have hSS : S * S = (q.factorial : R) • S := by
    simp only [S, Finset.sum_mul_sum, Units.smul_def, smul_mul_smul_comm, hPmul]
    have hin : ∀ σ : Equiv.Perm (Fin q),
        ∑ τ, ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) • P (σ * τ) =
          ∑ ρ, (Equiv.Perm.sign ρ : ℤ) • P ρ := fun σ => by
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft σ) fun ρ => (Equiv.Perm.sign ρ : ℤ) • P ρ)
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Equiv.Perm.sign_mul]
    rw [Finset.sum_congr rfl fun σ _ => hin σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R]
  have hc : algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (q.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)), map_one]
  change (algebraMap ℚ R (q.factorial : ℚ)⁻¹ • S) * (algebraMap ℚ R (q.factorial : ℚ)⁻¹ • S) =
    algebraMap ℚ R (q.factorial : ℚ)⁻¹ • S
  rw [smul_mul_smul_comm, hSS, smul_smul, mul_assoc, hc, mul_one]

/-- The antisymmetrizer fixes `⨂^q M` modulo the kernel of the projection onto `Λ^q M`:
followed by `v₁ ⊗ ⋯ ⊗ v_q ↦ v₁ ∧ ⋯ ∧ v_q` it is that projection. -/
theorem lift_ιMulti_comp_antisymmetrizer (q : ℕ) :
    PiTensorProduct.lift (exteriorPower.ιMulti R q (M := M)).toMultilinearMap ∘ₗ
        TensorPower.antisymmetrizer R M q =
      PiTensorProduct.lift (exteriorPower.ιMulti R q (M := M)).toMultilinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have hperm : ∀ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ •
      exteriorPower.ιMulti R q (fun i => v (σ.symm i)) = exteriorPower.ιMulti R q v := by
    intro σ
    rw [show (fun i => v (σ.symm i)) = v ∘ ⇑σ.symm from rfl, AlternatingMap.map_perm,
      Equiv.Perm.sign_symm, smul_smul, Int.units_mul_self, one_smul]
  have hc : algebraMap ℚ R (q.factorial : ℚ)⁻¹ * (q.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)), map_one]
  have hterm : ∀ σ : Equiv.Perm (Fin q),
      PiTensorProduct.lift (exteriorPower.ιMulti R q (M := M)).toMultilinearMap
        ((Equiv.Perm.sign σ • (PiTensorProduct.reindex R (fun _ : Fin q => M) σ).toLinearMap)
          (PiTensorProduct.tprod R v)) = exteriorPower.ιMulti R q v := by
    intro σ
    rw [show (Equiv.Perm.sign σ • (PiTensorProduct.reindex R (fun _ : Fin q => M) σ).toLinearMap)
        (PiTensorProduct.tprod R v) = Equiv.Perm.sign σ •
          PiTensorProduct.reindex R (fun _ : Fin q => M) σ (PiTensorProduct.tprod R v) from rfl,
      PiTensorProduct.reindex_tprod, Units.smul_def, map_zsmul, ← Units.smul_def]
    simp only [PiTensorProduct.lift.tprod, AlternatingMap.coe_multilinearMap, hperm]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.lift.tprod,
    AlternatingMap.coe_multilinearMap]
  rw [TensorPower.antisymmetrizer, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul]

end Antisymmetrizer

section JHalf

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  [DecidableEq ι]

private theorem jSeries_constantCoeff' (b : Basis ι K L) :
    MvPowerSeries.constantCoeff (LieAlgebra.jSeries b) = 1 := by
  dsimp only [LieAlgebra.jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  rw [RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix E = 1 from ?_, Matrix.det_one]
  ext k l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    hE]
  by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]

/-- `j^{1/2}` is a square root of `j`: `(j^{1/2})² = j`. -/
theorem jHalfSeries_sq (b : Basis ι K L) :
    LieAlgebra.jHalfSeries b ^ 2 = LieAlgebra.jSeries b := by
  have hj : MvPowerSeries.constantCoeff (LieAlgebra.jSeries b - 1) = 0 := by
    rw [map_sub, jSeries_constantCoeff', map_one, sub_self]
  have ha : PowerSeries.HasSubst (LieAlgebra.jSeries b - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hj
  rw [LieAlgebra.jHalfSeries, ← PowerSeries.subst_pow ha, pow_two,
    ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one, ← PowerSeries.coe_substAlgHom ha, map_add, map_one,
    PowerSeries.substAlgHom_X]
  ring

/-- `j^{1/2}` begins with `1`: its constant term is `1`. -/
theorem jHalfSeries_constantCoeff (b : Basis ι K L) :
    MvPowerSeries.constantCoeff (LieAlgebra.jHalfSeries b) = 1 := by
  have hj : MvPowerSeries.constantCoeff (LieAlgebra.jSeries b - 1) = 0 := by
    rw [map_sub, jSeries_constantCoeff', map_one, sub_self]
  have ha : PowerSeries.HasSubst (LieAlgebra.jSeries b - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hj
  rw [LieAlgebra.jHalfSeries, PowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [map_pow, hj, zero_pow hd]

/-- For an abelian Lie algebra `ad x = 0`, so `j^{1/2} = 1`. -/
theorem jHalfSeries_of_isLieAbelian [IsLieAbelian L] (b : Basis ι K L) :
    LieAlgebra.jHalfSeries b = 1 := by
  have hjs : LieAlgebra.jSeries b = 1 := by
    dsimp only [LieAlgebra.jSeries]
    set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
      ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
    set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
    have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
        (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
          MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
    have hA0 : A = 0 := by
      ext k l
      simp [hAdef, LieAlgebra.structureConstants, trivial_lie_zero]
    rw [show E = 1 from ?_, Matrix.det_one]
    ext k l α
    rw [hE, hA0]
    by_cases hα : α = 0
    · subst hα
      by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]
    · have hd : α.degree ≠ 0 := fun h => hα ((Finsupp.degree_eq_zero_iff α).1 h)
      by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl, zero_pow hd, MvPowerSeries.coeff_one, hα]
  rw [LieAlgebra.jHalfSeries, hjs, sub_self, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

end JHalf

section UnitaryRep

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The functor `Rep(G) → Vect_ℂ` forgetting the action is faithful. -/
theorem UnitaryRep.toModuleCat_faithful : (UnitaryRep.toModuleCat.{u, v} G).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg ModuleCat.Hom.hom h
    simp only [UnitaryRep.toModuleCat, ModuleCat.hom_ofHom] at h'
    exact UnitaryRep.Hom.ext (Representation.IntertwiningMap.ext h')

/-- Unitary operators are isometries: `‖ρ g x‖ = ‖x‖`. -/
theorem UnitaryRep.norm_map (X : UnitaryRep.{u, v} G) (g : G) (x : X) : ‖X.ρ g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), X.inner_map_map]

/-- The morphisms `X ⟶ Y` are exactly the equivariant linear maps, isometric or not. -/
theorem UnitaryRep.exists_hom_iff (X Y : UnitaryRep.{u, v} G) (f : X →ₗ[ℂ] Y) :
    (∃ φ : X ⟶ Y, φ.hom.toLinearMap = f) ↔ ∀ g, f ∘ₗ X.ρ g = Y.ρ g ∘ₗ f := by
  constructor
  · rintro ⟨φ, rfl⟩ g
    exact φ.hom.isIntertwining' g
  · intro h
    exact ⟨⟨⟨f, h⟩⟩, rfl⟩

/-- A group with the indiscrete topology has only trivial unitary representations: continuity
forces `ρ g = id`. -/
theorem UnitaryRep.apply_eq_self_of_indiscrete [IndiscreteTopology G] (X : UnitaryRep.{u, v} G)
    (g : G) (x : X) : X.ρ g x = x := by
  have h := ((Inseparable.all g 1).map (X.continuous_apply x)).eq
  simpa using h

end UnitaryRep

section UnitaryRepModels

namespace UnitaryRep

universe w

variable (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The sign action of `ℤˣ = {±1}` on a complex inner product space, `u ↦ ((u : ℤ) : ℂ) • id`. -/
noncomputable def signAction : Representation ℂ ℤˣ V :=
  (algebraMap ℂ (Module.End ℂ V)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ))

theorem signAction_apply (u : ℤˣ) (x : V) : signAction V u x = ((u : ℤ) : ℂ) • x := rfl

/-- Each `signAction V u = ±id` preserves the inner product. -/
theorem inner_signAction (u : ℤˣ) (x y : V) :
    ⟪signAction V u x, signAction V u y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [signAction_apply, signAction_apply, inner_smul_left, inner_smul_right]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The sign representation of `ℤˣ = {±1}` on a finite-dimensional complex inner product space
`V`, as an object of `Rep(ℤ/2)`: `−1` acts as `−id`. -/
noncomputable def signRep [FiniteDimensional ℂ V] : UnitaryRep ℤˣ where
  V := V
  ρ := signAction V
  inner_map_map := inner_signAction V
  continuous_apply _ := continuous_of_discreteTopology

theorem signRep_ρ [FiniteDimensional ℂ V] : (signRep V).ρ = signAction V := rfl

/-- Model (Kitaev §E.7, an object of `Rep(G)`): `ℤ/2 = {±1}` acting on `ℂ²` by `±1`, two copies
of the sign character — the defining rank-2 unitary representation of `ℤ/2`. -/
noncomputable def twoSign : UnitaryRep ℤˣ := signRep (EuclideanSpace ℂ (Fin 2))

/-- The sign character on `ℂ` itself, the rank-1 target of the projection `ℂ² → ℂ`. -/
noncomputable def oneSign : UnitaryRep ℤˣ := signRep ℂ

/-- `twoSign` is not trivial — `−1` acts as `−id`. -/
theorem twoSign_neg_one_apply (x : EuclideanSpace ℂ (Fin 2)) : twoSign.ρ (-1) x = -x :=
  (by simp : (((-1 : ℤˣ) : ℤ) : ℂ) • x = -x)

/-- `twoSign` has rank 2. -/
theorem finrank_twoSign : Module.finrank ℂ twoSign.V = 2 := finrank_euclideanSpace_fin

variable {V}

/-- Every linear map between sign representations is an intertwiner: scalars commute. -/
noncomputable def signHom {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (f : V →ₗ[ℂ] W) :
    Hom (signRep V) (signRep W) where
  hom := ⟨f, fun u => LinearMap.ext fun x => f.map_smul ((u : ℤ) : ℂ) x⟩

/-- Model (Kitaev §E.7, a morphism of `Rep(G)`): the projection `ℂ² → ℂ` onto the first
coordinate, an intertwiner from the rank-2 sign representation to the sign character. -/
noncomputable def projHom : Hom twoSign oneSign :=
  signHom (V := EuclideanSpace ℂ (Fin 2)) (W := ℂ) (EuclideanSpace.projₗ (𝕜 := ℂ) 0)

theorem projHom_apply (x : EuclideanSpace ℂ (Fin 2)) : projHom.hom x = x 0 := rfl

/-- `projHom` is not the zero intertwiner — it sends `e₀` to `1`. -/
theorem projHom_single : projHom.hom (EuclideanSpace.single 0 1) = (1 : ℂ) :=
  (by simp : (EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1 : EuclideanSpace ℂ (Fin 2)) 0 = 1)

end UnitaryRep

end UnitaryRepModels

section Agreement

/-- Agreement (CDM §A.1.4): a representation `ρ : g → gl(V)` is irreducible in the sense of
`LieModule.IsIrreducible` iff `V` is nontrivial and its only Lie submodules are `0` and `V`.

Catalogue: qt-def-irreducible-representation-of-a-lie-algebra. -/
theorem isIrreducible_iff_nontrivial_and_forall (R L M : Type*) [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] :
    LieModule.IsIrreducible R L M ↔
      Nontrivial M ∧ ∀ N : LieSubmodule R L M, N = ⊥ ∨ N = ⊤ := by
  constructor
  · intro h
    exact ⟨(LieSubmodule.nontrivial_iff R L M).1 inferInstance, IsSimpleOrder.eq_bot_or_eq_top⟩
  · rintro ⟨h, hN⟩
    have : Nontrivial (LieSubmodule R L M) := (LieSubmodule.nontrivial_iff R L M).2 h
    exact { eq_bot_or_eq_top := hN }

/-- Agreement (CDM §A.1.4): `LieModule.maxTrivSubmodule` is the space of invariants `V^g`, the
vectors lying in the kernel of `ρ(x)` for every `x ∈ g`.

Catalogue: qt-def-invariants-of-a-lie-algebra-representation. -/
theorem mem_maxTrivSubmodule_iff_forall_mem_ker (R L M : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (v : M) :
    v ∈ LieModule.maxTrivSubmodule R L M ↔
      ∀ x : L, v ∈ LinearMap.ker (LieModule.toEnd R L M x) := by
  simp [LieModule.mem_maxTrivSubmodule]

end Agreement

section ConcreteRows

/-- `j^{1/2}` squares to `j` for every Lie algebra over `ℚ` with a basis indexed by `Fin 2`. With
the exponent `-1/2` the square would be `j⁻¹`, which is not `j` for the nonabelian algebra
`[e₀, e₁] = e₁` (there `j = 1 + x₀²/24 + ⋯`).

Catalogue: qt-def-duflo-j-function. -/
theorem jHalfSeries_sq_rat_fin_two :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (b : Module.Basis (Fin 2) ℚ L),
      LieAlgebra.jHalfSeries b ^ 2 = LieAlgebra.jSeries b :=
  fun _ _ _ b => jHalfSeries_sq b

/-- On `⨂^2 ℚ` the antisymmetrizer kills `1 ⊗ 1`: the product functional of
`½ (1 ⊗ 1 − 1 ⊗ 1)` is `0`. The symmetrizer (the sign dropped) would give `1`.

Catalogue: qt-def-antisymmetrization-alternation-tensor. -/
theorem lift_mkPiAlgebra_antisymmetrizer_rat_two :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ)
      (TensorPower.antisymmetrizer ℚ ℚ 2 (PiTensorProduct.tprod ℚ ![(1 : ℚ), 1])) = 0 := by
  rw [antisymmetrizer_two_tprod, sub_self, smul_zero, map_zero]

/-- The determinant functional of `A₂ (e₀ ⊗ e₁)` on `⨂^2 ℚ²` is `det (e₀, e₁) = 1`:
`½ (1 − (−1)) = 1`. Without the normalisation `1/2!` it would be `2`; without the sign, `0`.

Catalogue: qt-def-antisymmetrization-alternation-tensor. -/
theorem lift_detRowAlternating_antisymmetrizer_rat_two :
    PiTensorProduct.lift (Matrix.detRowAlternating (n := Fin 2) (R := ℚ)).toMultilinearMap
      (TensorPower.antisymmetrizer ℚ (Fin 2 → ℚ) 2
        (PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 1 1])) = 1 := by
  rw [antisymmetrizer_two_tprod, map_smul, map_sub, PiTensorProduct.lift.tprod,
    PiTensorProduct.lift.tprod]
  have hdet : ∀ v : Fin 2 → Fin 2 → ℚ, Matrix.detRowAlternating v = (Matrix.of v).det :=
    fun _ => rfl
  simp [hdet, Matrix.det_fin_two]
  norm_num

/-- A unitary representation of a group with the indiscrete topology is trivial, stated for every
group in `Type`. Without the continuity field the sign character of `{±1}` would be one.

Catalogue: qt-def-category-of-finite-dimensional-unitary-representations-of-a. -/
theorem UnitaryRep.apply_eq_self_of_indiscrete_type :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IndiscreteTopology G] (X : UnitaryRep.{0, 0} G)
      (g : G) (x : X.V), X.ρ g x = x :=
  fun _ _ _ _ X g x => UnitaryRep.apply_eq_self_of_indiscrete X g x

/-- Every object of `Rep(G)` acts by isometries, for every group in `Type`. With self-adjoint
instead of unitary operators, `n ↦ 2ⁿ` on `ℂ` would be an object.

Catalogue: qt-def-category-of-finite-dimensional-unitary-representations-of-a. -/
theorem UnitaryRep.norm_map_type :
    ∀ (G : Type) [Group G] [TopologicalSpace G] (X : UnitaryRep.{0, 0} G) (g : G) (x : X.V),
      ‖X.ρ g x‖ = ‖x‖ :=
  fun _ _ _ X g x => UnitaryRep.norm_map X g x

/-- The zero map is a morphism `X ⟶ X` of `Rep(G)`, for every group in `Type`. If the morphisms
were the isometric intertwiners only, no object with `V ≠ 0` would have one.

Catalogue: qt-def-category-of-finite-dimensional-unitary-representations-of-a. -/
theorem UnitaryRep.exists_hom_eq_zero_type :
    ∀ (G : Type) [Group G] [TopologicalSpace G] (X : UnitaryRep.{0, 0} G),
      ∃ φ : X ⟶ X, ∀ x : X.V, φ.hom x = 0 :=
  fun _ _ _ _ => ⟨⟨⟨0, fun _ => by ext; simp⟩⟩, fun _ => rfl⟩

end ConcreteRows

section ConcreteRowsJHalf

/-- `j^{1/2}` determines `j`: two Lie algebras over `ℚ` with bases indexed by `Fin 2` whose series
`j^{1/2}` agree have the same `j`. If `j` itself, not `j - 1`, were substituted into
`(1 + X)^{1/2}`, the substitution would leave its domain (the constant term of `j` is `1`, not nilpotent).
`j^{1/2}` would then be one junk value for every such algebra, while `j` is `1` for the abelian
algebra and `1 + x₀²/24 + ⋯` for `[e₀, e₁] = e₁`.

Catalogue: qt-def-duflo-j-function. -/
theorem jHalfSeries_eq_imp_jSeries_eq_rat_fin_two :
    ∀ (L₁ L₂ : Type) [LieRing L₁] [LieAlgebra ℚ L₁] [LieRing L₂] [LieAlgebra ℚ L₂]
      (b₁ : Module.Basis (Fin 2) ℚ L₁) (b₂ : Module.Basis (Fin 2) ℚ L₂),
      LieAlgebra.jHalfSeries b₁ = LieAlgebra.jHalfSeries b₂ →
        LieAlgebra.jSeries b₁ = LieAlgebra.jSeries b₂ :=
  fun _ _ _ _ _ _ b₁ b₂ h => by rw [← jHalfSeries_sq b₁, ← jHalfSeries_sq b₂, h]

end ConcreteRowsJHalf
