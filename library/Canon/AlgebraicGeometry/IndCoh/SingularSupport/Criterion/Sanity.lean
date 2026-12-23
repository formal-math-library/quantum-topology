import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Criterion

universe u v w w'

open CategoryTheory Limits MvPolynomial Pretriangulated

namespace AlgebraicGeometry.QuasiSmooth.Sanity

section singAlong

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] (f : τ → MvPolynomial σ k)

/-- For `g = 0` we have `Z' = Z`, and `Sing(Z)_{Z'}` is all of `Sing(Z)`.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem singAlong_zero : singAlong f 0 = Set.univ := by
  simp only [singAlong, map_zero, PrimeSpectrum.zeroLocus_singleton_zero]

/-- For `g = 1` we have `Z' = ∅`, and `Sing(Z)_{Z'}` is empty.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem singAlong_one : singAlong f 1 = ∅ := by
  simp only [singAlong, map_one, PrimeSpectrum.zeroLocus_singleton_one]

/-- `Sing(Z)_{V(gh)} = Sing(Z)_{V(g)} ∪ Sing(Z)_{V(h)}`.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem singAlong_mul (g h : MvPolynomial σ k) :
    singAlong f (g * h) = singAlong f g ∪ singAlong f h := by
  simp only [singAlong, map_mul, PrimeSpectrum.zeroLocus_singleton_mul]

/-- `Sing(Z)_{Z'}` is conical Zariski-closed in `Sing(Z)`, so it can bound singular supports.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem isConicalClosed_singAlong (g : MvPolynomial σ k) : IsConicalClosed f (singAlong f g) := by
  refine ⟨{rename Sum.inl g}, ?_, by rw [Set.image_singleton]; rfl⟩
  rintro _ rfl
  refine ⟨0, ?_⟩
  induction g using MvPolynomial.induction_on with
  | C a => rw [rename_C]; exact isWeightedHomogeneous_C _ a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, rename_X]
    simpa only [Sum.elim_inl, add_zero] using hp.mul
      (isWeightedHomogeneous_X k (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) (Sum.inl i))

end singAlong

section scalarCone

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] (d : CohomologicalOperators f E)

/-- The constant `1` acts by the identity (module law `1 • φ = φ`). -/
theorem scalar_one_app (X : E) : (d.scalar 1).app X = 𝟙 X := by
  let inst := d.endModule X
  have h := d.smul_C X 1 0 ((shiftFunctorZero E ℤ).inv.app X)
  simp only [map_one, one_smul] at h
  have h' := DirectSum.of_injective (β := fun n : ℤ => ShiftedHom X X n) 0 h
  have nat := (d.scalar 1).naturality ((shiftFunctorZero E ℤ).inv.app X)
  simp only [Functor.id_obj, Functor.id_map] at nat
  rw [← cancel_mono ((shiftFunctorZero E ℤ).inv.app X), ← nat, ← h']
  exact (Category.id_comp _).symm

/-- The constant `0` acts by zero (module law `0 • φ = 0`). -/
theorem scalar_zero_app (X : E) : (d.scalar 0).app X = 0 := by
  let inst := d.endModule X
  have h := d.smul_C X 0 0 ((shiftFunctorZero E ℤ).inv.app X)
  simp only [map_zero] at h
  have h' := DirectSum.of_injective (β := fun n : ℤ => ShiftedHom X X n) 0
    ((h.symm.trans (@Module.zero_smul (SingRing f) (GradedEnd X) _ _ (d.endModule X) _)).trans
      (map_zero (DirectSum.of (fun n : ℤ => ShiftedHom X X n) 0)).symm)
  have nat := (d.scalar 0).naturality ((shiftFunctorZero E ℤ).inv.app X)
  simp only [Functor.id_obj, Functor.id_map] at nat
  rw [← cancel_mono ((shiftFunctorZero E ℤ).inv.app X), ← nat, h']
  exact zero_comp.symm

variable [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- The chosen cone triangle is distinguished. -/
theorem scalarConeTriangle_distinguished (g : MvPolynomial σ k) (X : E) :
    d.scalarConeTriangle g X ∈ distTriang E :=
  (distinguished_cocone_triangle _).choose_spec.choose_spec.choose_spec

variable [d.isCoh.IsTriangulated]

/-- For the unit `g = 1` (`Z' = ∅`), the twisted object `F' = Cone(1 : F → F)` is zero.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem isZero_scalarCone_one (F : d.isCoh.FullSubcategory) : IsZero (d.scalarCone 1 F).obj :=
  Triangle.isZero₃_of_isIso₁ _ (scalarConeTriangle_distinguished d 1 F.obj) (by
    change IsIso ((d.scalar 1).app F.obj)
    rw [scalar_one_app]
    exact IsIso.id _)

/-- For `g = 0` (`Z' = Z`), the twisted object `F' = Cone(0 : F → F) ≅ F ⊕ F[1]` is nonzero as
soon as `F` is.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
theorem not_isZero_scalarCone_zero (F : d.isCoh.FullSubcategory) (hF : ¬ IsZero F.obj) :
    ¬ IsZero (d.scalarCone 0 F).obj := by
  intro h
  have hiso : IsIso ((d.scalar 0).app F.obj) :=
    (Triangle.isZero₃_iff_isIso₁ _ (scalarConeTriangle_distinguished d 0 F.obj)).1 h
  rw [scalar_zero_app] at hiso
  exact hF ((IsZero.iff_id_eq_zero _).2 (by
    rw [← IsIso.hom_inv_id (0 : F.obj ⟶ F.obj), zero_comp]))

end scalarCone

section test

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}

/-- The chain rule `∂ᵢ(φ ∘ f) = ∑ⱼ (∂ⱼφ ∘ f) · ∂ᵢfⱼ`. -/
theorem pderiv_bind₁ (i : σ) (p : MvPolynomial τ k) :
    pderiv i (bind₁ f p) = ∑ j, bind₁ f (pderiv j p) * pderiv i (f j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [algHom_C, algebraMap_eq, derivation_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j h =>
    have e : ∀ l, pderiv l (p * X j) =
        pderiv l p * X j + p * Pi.single (M := fun _ => MvPolynomial τ k) l 1 j := by
      intro l
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      ring
    simp only [e]
    simp only [map_mul, map_add, bind₁_X_right]
    rw [Derivation.leibniz, h]
    simp only [smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_eq_single j
        (fun l _ hl => by
          simp only [ne_eq, Ne.symm hl, not_false_eq_true, Pi.single_eq_of_ne, map_zero, mul_zero,
            zero_mul])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp only [Pi.single_eq_same, map_one, mul_one]

/-- On `φ ∘ f`, evaluation at `z ∈ Z` is evaluation at the origin `pt ∈ V`. -/
theorem eval_bind₁_z (T : HypersurfaceTest f) (q : MvPolynomial τ k) :
    eval T.z (bind₁ f q) = eval 0 q := by
  rw [← show (fun j => eval T.z (f j)) = 0 from funext T.eval_z]
  exact eval₂Hom_bind₁ _ _ _ _

/-- The point `z` lies on the test scheme: `(φ ∘ f)(z) = 0`, i.e. `Z ↪ Z''` passes through `z`.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem eval_testScheme (T : HypersurfaceTest f) : eval T.z (T.testScheme PUnit.unit) = 0 := by
  change eval T.z (bind₁ f T.φ) = 0
  rw [eval_bind₁_z, T.eval_zero_φ]

/-- The single equation of `Z''` has vanishing differential at `z`. So `H^{-1}(T_z^* Z'') = k` is
the whole line, the one whose image in `H^{-1}(T_z^* Z)` is `Span(ξ)`.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem eval_pderiv_testScheme (T : HypersurfaceTest f) (i : σ) :
    eval T.z (pderiv i (T.testScheme PUnit.unit)) = 0 := by
  change eval T.z (pderiv i (bind₁ f T.φ)) = 0
  rw [pderiv_bind₁, map_sum]
  simp only [map_mul, eval_bind₁_z, T.eval_zero_pderiv_φ]
  exact T.jacobian_ξ i

/-- Every `(z, ξ) ∈ Sing(Z)` with `ξ ≠ 0` has test data, for instance the linear function `φ = ξ`.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem nonempty_hypersurfaceTest (z : σ → k) (hz : ∀ j, eval z (f j) = 0) (ξ : τ → k)
    (hξ : ξ ≠ 0) (hjac : ∀ i, ∑ j, ξ j * eval z (pderiv i (f j)) = 0) :
    ∃ T : HypersurfaceTest f, T.z = z ∧ T.ξ = ξ := by
  classical
  refine ⟨⟨z, hz, ξ, hξ, hjac, ∑ j, C (ξ j) * X j, ?_, fun j => ?_⟩, rfl, rfl⟩
  · simp only [eval_zero, map_sum, map_mul, constantCoeff_C, constantCoeff_X, mul_zero,
      Finset.sum_const_zero]
  rw [map_sum, map_sum, Finset.sum_eq_single j
    (fun l _ hl => by
      simp only [eval_zero, Derivation.leibniz, pderiv_X, ne_eq, hl, not_false_eq_true,
        Pi.single_eq_of_ne, smul_eq_mul, mul_zero, derivation_C, add_zero, map_zero])
    (fun hj => absurd (Finset.mem_univ j) hj)]
  simp only [eval_zero, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
    derivation_C, mul_zero, add_zero, constantCoeff_C]

/-- The fat point `Z = V(x²) ⊂ 𝔸¹` with `z = 0`, `ξ = 1` and the nonlinear choice
`φ(y) = y + y²`. -/
noncomputable def fatPointTest : HypersurfaceTest (fun _ : Unit => (X () ^ 2 : MvPolynomial Unit ℤ))
    where
  z := 0
  eval_z _ := by
    simp only [eval_zero, map_pow, constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  ξ := 1
  ξ_ne_zero := one_ne_zero
  jacobian_ξ _ := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Pi.one_apply, eval_zero,
      Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, pderiv_X, Pi.single_eq_same,
      smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat, map_mul, constantCoeff_X, mul_zero,
      Finset.sum_const_zero]
  φ := X () + X () ^ 2
  eval_zero_φ := by
    simp only [eval_zero, map_add, constantCoeff_X, map_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  eval_zero_pderiv_φ _ := by
    simp only [eval_zero, map_add, pderiv_X, Pi.single_eq_same, Derivation.leibniz_pow,
      Nat.add_one_sub_one, pow_one, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat, map_one,
      map_mul, constantCoeff_X, mul_zero, add_zero, Pi.one_apply]

/-- For `Z = V(x²)`, `ξ = 1` and `φ(y) = y + y²`, the test scheme is `Z'' = V(x² + x⁴)`: it
depends on the chosen `φ`, not only on its linear part `ξ`.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem fatPointTest_testScheme : fatPointTest.testScheme () = X () ^ 2 + X () ^ 4 := by
  change bind₁ (fun _ : Unit => (X () ^ 2 : MvPolynomial Unit ℤ)) (X () + X () ^ 2) = _
  simp only [map_add, map_pow, bind₁_X_right]
  ring

/-- The fibre of `Sing(Z'') = Spec (SingRing T.testScheme)` over `z` is the whole line: every
`t : k` gives a `k`-point of `Sing(Z'')` with `x ↦ z` and `y ↦ t`.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem exists_algHom_singRing_testScheme (T : HypersurfaceTest f) (t : k) :
    ∃ ψ : SingRing T.testScheme →ₐ[k] k,
      (∀ i, ψ (algebraMap (MvPolynomial (σ ⊕ PUnit.{v + 1}) k) _ (X (Sum.inl i))) = T.z i) ∧
        ψ (algebraMap (MvPolynomial (σ ⊕ PUnit.{v + 1}) k) _ (X (Sum.inr PUnit.unit))) = t := by
  let e : σ ⊕ PUnit.{v + 1} → k := Sum.elim T.z fun _ => t
  have he (p : MvPolynomial σ k) : aeval e (rename Sum.inl p) = eval T.z p := by
    rw [aeval_rename, Sum.elim_comp_inl]
    rfl
  have hle : Ideal.span (Set.range (fun u => rename Sum.inl (T.testScheme u)) ∪
      Set.range fun i : σ => ∑ u, rename Sum.inl (pderiv i (T.testScheme u)) * X (Sum.inr u)) ≤
      RingHom.ker (aeval e) := by
    rw [Ideal.span_le]
    rintro _ (⟨u, rfl⟩ | ⟨i, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;> dsimp only
    · cases u
      rw [he, eval_testScheme]
    · rw [map_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      cases u
      rw [map_mul, he, eval_pderiv_testScheme, zero_mul]
  refine ⟨Ideal.Quotient.liftₐ _ (aeval e) fun a ha => RingHom.mem_ker.1 (hle ha), fun i => ?_, ?_⟩
  · exact aeval_X e (Sum.inl i)
  · exact aeval_X e (Sum.inr PUnit.unit)

/-- Degenerate: at a smooth point (`Z = V(x) ⊂ 𝔸¹`), `Sing(Z)` is the zero section, so no test
datum with `ξ ≠ 0` exists.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
theorem isEmpty_hypersurfaceTest_X :
    IsEmpty (HypersurfaceTest (![X 0] : Fin 1 → MvPolynomial (Fin 1) k)) := by
  refine ⟨fun T => T.ξ_ne_zero (funext fun j => ?_)⟩
  fin_cases j
  simpa only [Fin.isValue, Fin.zero_eta, Pi.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
    Matrix.cons_val_fin_one, pderiv_X, Pi.single_eq_same, map_one, mul_one,
    Finset.sum_singleton] using T.jacobian_ξ 0

end test

end AlgebraicGeometry.QuasiSmooth.Sanity
