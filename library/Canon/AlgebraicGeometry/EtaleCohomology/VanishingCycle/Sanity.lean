import Canon.AlgebraicGeometry.EtaleCohomology.VanishingCycle

universe u

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The `ℚ_ℓ`-span of the integral kernel lies in `E_s`: `c ⊗ x ∈ E_s` whenever the `ℤ_ℓ`-adic
restriction kills `x`.
Catalogue: nt-def-vanishing-cycle-3. -/
theorem Hom.tmul_mem_vanishingCycleGroup (ν : Y ⟶ X) (c : ℚ_[ℓ])
    (x : (X.constantEllAdicSystem ℓ).cohomology 1)
    (hx : ((ν.constantEllAdicUnit ℓ).cohomologyMap 1).hom x = 0) :
    c ⊗ₜ x ∈ ν.vanishingCycleGroup ℓ :=
  LinearMap.mem_ker.2 (by
    simp only [Hom.ellAdicRestriction, EllAdicSystem.Hom.rationalCohomologyMap,
      LinearMap.baseChange_tmul, hx, TensorProduct.tmul_zero])

/-- `E_s` is all of `H¹(X_s, ℚ_ℓ)` exactly when the restriction to the normalisation vanishes.
Catalogue: nt-def-vanishing-cycle-3. -/
theorem Hom.vanishingCycleGroup_eq_top_iff (ν : Y ⟶ X) :
    ν.vanishingCycleGroup ℓ = ⊤ ↔ ν.ellAdicRestriction ℓ 1 = 0 :=
  LinearMap.ker_eq_top

/-- The vanishing cycle `δ_s` spans `E_s`.
Catalogue: nt-def-vanishing-cycle-3. -/
theorem Hom.span_vanishingCycle (ν : Y ⟶ X) (e : ν.vanishingCycleGroup ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Submodule.span ℚ_[ℓ] {ν.vanishingCycle ℓ e} = ν.vanishingCycleGroup ℓ := by
  refine le_antisymm ((Submodule.span_le).2 (Set.singleton_subset_iff.2 (e.symm 1).2))
    fun y hy => ?_
  have h : (⟨y, hy⟩ : ν.vanishingCycleGroup ℓ) = e ⟨y, hy⟩ • e.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [Submodule.mem_span_singleton]
  exact ⟨e ⟨y, hy⟩, by rw [Hom.vanishingCycle, ← Submodule.coe_smul, ← h]⟩

/-- Changing the trivialisation `e` by the sign `-1` changes `δ_s` to `-δ_s`.
Catalogue: nt-def-vanishing-cycle-3. -/
theorem Hom.vanishingCycle_neg (ν : Y ⟶ X) (e : ν.vanishingCycleGroup ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    ν.vanishingCycle ℓ (e.trans (LinearEquiv.neg ℚ_[ℓ])) = -ν.vanishingCycle ℓ e := by
  simp only [Hom.vanishingCycle, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_neg, LinearEquiv.coe_neg, Pi.neg_apply, map_neg, Submodule.coe_neg, id_eq]

/-- Along a morphism from an empty scheme nothing survives: `ν_*(ℤ/ℓⁿ) = 0` (every section over
`U ×_X ∅` is zero), so the restriction vanishes and `E_s` is all of `H¹(X, ℚ_ℓ)`.
Catalogue: nt-def-vanishing-cycle-3. -/
theorem Hom.vanishingCycleGroup_eq_top_of_isEmpty [IsEmpty Y] (ν : Y ⟶ X) :
    ν.vanishingCycleGroup ℓ = ⊤ := by
  have hY : Y.smallEtaleTopology = ⊤ := by
    rw [GrothendieckTopology.eq_top_iff]
    intro U
    have : IsEmpty U.left := ⟨fun x => isEmptyElim (show Y from U.hom.base x)⟩
    have h := (Scheme.ofArrows_mem_smallEtaleTopology_iff (W := U)
      (Z := fun _ : PEmpty.{1} => U) (fun e => e.elim)).2
        (Set.eq_univ_of_forall fun x => isEmptyElim x)
    refine GrothendieckTopology.superset_covering _ ?_ h
    rintro V g ⟨W, a, b, ⟨e⟩, -⟩
    exact e.elim
  have hz (n : ℕ) : IsZero (((Y.constantEllAdicSystem ℓ).directImage ν).obj n) :=
    Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun U =>
      ((sheafToPresheaf _ _).map_isZero
        (Sheaf.isTerminalOfEqTop hY ((Y.constantEllAdicSystem ℓ).obj n)).isZero).obj _)
  have hd (n : ℕᵒᵖ) : Subsingleton
      ((((Y.constantEllAdicSystem ℓ).directImage ν).cohomologyDiagram 1).obj n) :=
    AddCommGrpCat.subsingleton_of_isZero (Functor.map_isZero (Scheme.etaleCohomology _ 1) (hz _))
  have : Subsingleton (((Y.constantEllAdicSystem ℓ).directImage ν).cohomology 1) :=
    ⟨fun x y => Concrete.limit_ext _ x y fun n => (hd n).elim _ _⟩
  have : Subsingleton (((Y.constantEllAdicSystem ℓ).directImage ν).rationalCohomology 1) :=
    subsingleton_of_forall_eq 0 fun t => t.induction_on rfl
      (fun a y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
  exact LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- The equation `y² - x²(x + 1)` of the nodal cubic, `x = X 0`, `y = X 1`. -/
def nodalEquation : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + 1)

/-- The coordinate ring `ℂ[x, y]/(y² - x²(x + 1))` of the nodal cubic. -/
abbrev NodalRing : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {nodalEquation}

/-- The parametrisation `x ↦ t² - 1`, `y ↦ t(t² - 1)` on polynomials. -/
def nodalParam : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  (MvPolynomial.aeval (R := ℂ)
    ![Polynomial.X ^ 2 - 1, Polynomial.X * (Polynomial.X ^ 2 - 1)]).toRingHom

/-- The parametrisation satisfies the cubic's equation. -/
theorem nodalParam_nodalEquation : nodalParam nodalEquation = 0 := by
  simp only [nodalParam, nodalEquation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    map_pow, map_mul, map_add, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The normalisation `ℂ[x, y]/(y² - x²(x + 1)) → ℂ[t]` of the nodal cubic on rings. -/
def nodalNormalisationRingHom : NodalRing →+* Polynomial ℂ :=
  Ideal.Quotient.lift _ nodalParam fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, nodalParam_nodalEquation, mul_zero]

/-- The normalisation `ν : 𝔸¹_ℂ → C` of the nodal cubic `C : y² = x²(x + 1)`. -/
def nodalNormalisation : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of NodalRing) :=
  Spec.map (CommRingCat.ofHom nodalNormalisationRingHom)

/-- The unit `ℤ/2ⁿ → ν_*(ℤ/2ⁿ)` on the étale site of the nodal cubic, for `ν` its
normalisation: the morphism of `2`-adic systems inducing `H¹(C, ℚ₂) → H¹(C, ν_*ℚ₂)`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, Tag 03PV.
Catalogue: nt-def-vanishing-cycle-3. -/
def nodalNormalisationUnit :
    ((Spec (.of NodalRing)).constantEllAdicSystem 2).Hom
      (((Spec (.of (Polynomial ℂ))).constantEllAdicSystem 2).directImage nodalNormalisation) :=
  nodalNormalisation.constantEllAdicUnit 2

variable {k : Type u} [Field k]

/-- There is exactly one `0`-jet (`A_0 = k[ε]/(1) = 0`), even on the empty scheme.
Catalogue: nt-def-jet. -/
theorem jet_zero_unique (f : X ⟶ Spec (.of k)) : Nonempty (Unique (X.Jet f 0)) := by
  have : Subsingleton (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 0}) :=
    Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.span_singleton_one])
  have : IsEmpty (Spec (.of (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 0}))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum _))
  unfold Scheme.Jet
  exact ⟨{ default := ⟨isInitialOfIsEmpty.to X, isInitialOfIsEmpty.hom_ext _ _⟩
           uniq := fun g => Subtype.ext (isInitialOfIsEmpty.hom_ext _ _) }⟩

/-- `Spec k` has at most one `n`-jet over `k`, for every `n`: jets are morphisms over `k`.
Catalogue: nt-def-jet. -/
theorem jet_spec_subsingleton (n : ℕ) : Subsingleton ((Spec (.of k)).Jet (𝟙 _) n) := by
  unfold Scheme.Jet
  exact ⟨fun g h => Subtype.ext (by rw [← Category.comp_id g.1, ← Category.comp_id h.1, g.2, h.2])⟩

variable [Finite k] {B : Scheme.{u}}

/-- The empty fibration has no points: `e(t) = q + 1`.
Catalogue: nt-def-deviation-e-t-for-an-elliptic-fibration. -/
theorem pointCountDeviation_empty (f : (∅ : Scheme.{u}) ⟶ Spec (.of k)) (π : ∅ ⟶ B)
    (t : Spec (.of k) ⟶ B) : π.pointCountDeviation f t = Nat.card k + 1 := by
  have : IsEmpty {x : Spec (.of k) ⟶ (∅ : Scheme.{u}) // x ≫ f = 𝟙 _ ∧ x ≫ π = t} :=
    ⟨fun x => IsEmpty.false (x.1 (IsLocalRing.closedPoint k))⟩
  simp only [Hom.pointCountDeviation, Nat.card_of_isEmpty, CharP.cast_eq_zero, sub_zero]

/-- Over the point `t = π` the fibre of `Spec F_q → B` is one `F_q`-point: `e(t) = q`.
Catalogue: nt-def-deviation-e-t-for-an-elliptic-fibration. -/
theorem pointCountDeviation_spec_self (π : Spec (.of k) ⟶ B) :
    π.pointCountDeviation (𝟙 _) π = Nat.card k := by
  have : Unique {x : Spec (.of k) ⟶ Spec (.of k) // x ≫ 𝟙 _ = 𝟙 _ ∧ x ≫ π = π} :=
    { default := ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
      uniq := fun x => Subtype.ext ((Category.comp_id _).symm.trans x.2.1) }
  simp only [Hom.pointCountDeviation, Nat.card_unique, Nat.cast_one, add_sub_cancel_right]

/-- Over a point `t ≠ π` the fibre of `Spec F_q → B` is empty: `e(t) = q + 1`.
Catalogue: nt-def-deviation-e-t-for-an-elliptic-fibration. -/
theorem pointCountDeviation_spec_of_ne (π t : Spec (.of k) ⟶ B) (h : t ≠ π) :
    π.pointCountDeviation (𝟙 _) t = Nat.card k + 1 := by
  have : IsEmpty {x : Spec (.of k) ⟶ Spec (.of k) // x ≫ 𝟙 _ = 𝟙 _ ∧ x ≫ π = t} :=
    ⟨fun x => h (by rw [← x.2.2, (Category.comp_id _).symm.trans x.2.1, Category.id_comp])⟩
  simp only [Hom.pointCountDeviation, Nat.card_of_isEmpty, CharP.cast_eq_zero, sub_zero]

end AlgebraicGeometry.Scheme
