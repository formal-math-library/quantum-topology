import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealPlaces

/-!
# Extension of scalars of a rational algebra to the real numbers

If the values of a ring homomorphism `f : A → N` from a rational algebra to a real algebra of the
same dimension span `N`, then `A ⊗ ℝ = N` through `a ⊗ t ↦ t f(a)`. For algebras over a totally real
number field the spanning can be checked at one real place at a time.
-/

open TensorProduct Module

namespace ComplementaryLemmas.ShimuraClassical

section Splitting

variable {A N : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [Ring N] [Algebra ℚ N]
  [Algebra ℝ N] [FiniteDimensional ℝ N]

/-- The map `a ⊗ t ↦ t f(a)` for a ring homomorphism `f : A → N`. -/
noncomputable def realExtension (f : A →+* N) : A ⊗[ℚ] ℝ →ₐ[ℚ] N :=
  Algebra.TensorProduct.lift f.toRatAlgHom ((Algebra.ofId ℝ N).restrictScalars ℚ)
    fun _ t => (Algebra.commutes t _).symm

omit [FiniteDimensional ℚ A] [FiniteDimensional ℝ N] in
/-- `realExtension` on a pure tensor. -/
@[simp]
theorem realExtension_tmul (f : A →+* N) (a : A) (t : ℝ) :
    realExtension f (a ⊗ₜ t) = t • f a := by
  rw [Algebra.smul_def, Algebra.commutes]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- If the values of `f : A → N` span the real vector space `N` and `N` has the dimension of `A`,
then `A ⊗ ℝ = N`. -/
theorem bijective_realExtension (f : A →+* N) (hs : Submodule.span ℝ (Set.range f) = ⊤)
    (hd : finrank ℝ N = finrank ℚ A) : Function.Bijective (realExtension f) := by
  let g : ℝ ⊗[ℚ] A →ₗ[ℝ] N := f.toRatAlgHom.toLinearMap.liftBaseChange ℝ
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, by simp [g]⟩
  have hg : Function.Bijective g := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_baseChange, hd])).2 hsurj, hsurj⟩
  have h : ⇑(realExtension f) = g ∘ TensorProduct.comm ℚ A ℝ := by
    funext y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a t => simp [g]
    | add x y hx hy => rw [map_add, hx, hy, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, map_add, map_add]
  rw [h]
  exact hg.comp (TensorProduct.comm ℚ A ℝ).bijective

end Splitting

section Places

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- For a vector space `M` over a totally real number field `F` let `fᵥ : M → Nᵥ` be `v`-semilinear
maps to real vector spaces, one for each real place `v`. If the values of `fᵥ` span `Nᵥ` for every
`v`, then the values of `(fᵥ)ᵥ` span the product. -/
theorem span_pi_eq_top {M : Type*} [AddCommGroup M] [Module F M] {N : (F →+* ℝ) → Type*}
    [∀ v, AddCommGroup (N v)] [∀ v, Module ℝ (N v)] (f : ∀ v, M →ₛₗ[v] N v)
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤) :
    Submodule.span ℝ (Set.range fun a v => f v a) = ⊤ := by
  classical
  set S := Submodule.span ℝ (Set.range fun a v => f v a)
  have h1 : ∀ (a : M) (y : F ⊗[ℚ] ℝ), (fun v => realPlaces F ℝ y v • f v a) ∈ S := fun a y => by
    induction y using TensorProduct.induction_on with
    | zero =>
      convert S.zero_mem using 1
      funext v
      simp
    | tmul x t =>
      have h := S.smul_mem t (Submodule.subset_span ⟨x • a, rfl⟩)
      convert h using 1
      funext v
      simp [mul_smul, smul_comm t]
    | add x y hx hy =>
      convert S.add_mem hx hy using 1
      funext v
      simp [add_smul]
  have h2 : ∀ (v : F →+* ℝ) (n : N v), Pi.single v n ∈ S := fun v n => by
    have hn : n ∈ Submodule.span ℝ (Set.range (f v)) := hs v ▸ trivial
    induction hn using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      convert h1 a ((realPlaces F ℝ).symm (Pi.single v 1)) using 1
      funext w
      rw [AlgEquiv.apply_symm_apply]
      rcases eq_or_ne w v with rfl | hw
      · simp
      · simp [hw]
    | zero => rw [Pi.single_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [Pi.single_add]; exact S.add_mem hx hy
    | smul t x _ hx => rw [Pi.single_smul]; exact S.smul_mem t hx
  refine eq_top_iff.2 fun n _ => ?_
  rw [← Finset.univ_sum_single n]
  exact S.sum_mem fun v _ => h2 v (n v)

/-- Let `fᵥ : A → Nᵥ` be homomorphisms from an algebra over a totally real number field `F` to real
algebras, one for each real place `v`, that are `v` on `F`. If the values of `fᵥ` span `Nᵥ` and `Nᵥ`
has the dimension of `A` for every `v`, then `A ⊗ ℝ = ∏ᵥ Nᵥ`. -/
theorem bijective_realExtension_pi {A : Type*} [Ring A] [Algebra F A] [Algebra ℚ A]
    [FiniteDimensional F A] {N : (F →+* ℝ) → Type*} [∀ v, Ring (N v)] [∀ v, Algebra ℚ (N v)]
    [∀ v, Algebra ℝ (N v)] [∀ v, FiniteDimensional ℝ (N v)] (f : ∀ v, A →+* N v)
    (hf : ∀ v x, f v (algebraMap F A x) = v x • 1)
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤)
    (hd : ∀ v, finrank ℝ (N v) = finrank F A) :
    Function.Bijective (realExtension (RingHom.pi f)) := by
  have : FiniteDimensional ℚ A := FiniteDimensional.trans ℚ F A
  refine bijective_realExtension _ (span_pi_eq_top (M := A) (fun v => ({
    toFun := f v
    map_add' := map_add (f v)
    map_smul' := fun x a => by
      rw [Algebra.smul_def, map_mul, hf, smul_mul_assoc, one_mul] } : A →ₛₗ[v] N v)) hs) ?_
  rw [finrank_pi_fintype, Finset.sum_congr rfl fun v _ => hd v, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← finrank_mul_finrank ℚ F A, ← card_realEmbeddings,
    Fintype.card_congr (RingHom.equivRatAlgHom F ℝ)]

end Places

section Restriction

/-- `A ⊗_F (F ⊗ R) = A ⊗ R`. -/
noncomputable def cancelRestriction (F A R : Type*) [Field F] [CharZero F] [Ring A] [Algebra F A]
    [Algebra ℚ A] [CommRing R] [Algebra ℚ R] : A ⊗[F] (F ⊗[ℚ] R) ≃ₐ[F] A ⊗[ℚ] R :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F F A R).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)

variable {F A : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Ring A]
  [Algebra F A] [FiniteDimensional F A] {N : (F →+* ℝ) → Type*} [∀ v, Ring (N v)]
  [∀ v, Algebra ℝ (N v)] [∀ v, FiniteDimensional ℝ (N v)]

/-- `A ⊗_F (F ⊗ ℝ) = ∏ᵥ Nᵥ` for homomorphisms `fᵥ : A → Nᵥ` that are `v` on `F`, if the values of
`fᵥ` span `Nᵥ` and `Nᵥ` has the dimension of `A`. -/
noncomputable def placesEquiv (f : ∀ v, A →+* N v) (hf : ∀ v x, f v (algebraMap F A x) = v x • 1)
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤) (hd : ∀ v, finrank ℝ (N v) = finrank F A) :
    A ⊗[F] (F ⊗[ℚ] ℝ) ≃+* ∀ v, N v :=
  letI : Algebra ℚ A := Algebra.compHom _ (algebraMap ℚ F)
  letI : ∀ v, Algebra ℚ (N v) := fun _ => Algebra.compHom _ (algebraMap ℚ ℝ)
  (cancelRestriction F A ℝ).toRingEquiv.trans
    (AlgEquiv.ofBijective _ (bijective_realExtension_pi f hf hs hd)).toRingEquiv

/-- `placesEquiv` on a pure tensor. -/
theorem placesEquiv_tmul (f : ∀ v, A →+* N v) (hf : ∀ v x, f v (algebraMap F A x) = v x • 1)
    (hs : ∀ v, Submodule.span ℝ (Set.range (f v)) = ⊤) (hd : ∀ v, finrank ℝ (N v) = finrank F A)
    (a : A) (y : F ⊗[ℚ] ℝ) (v : F →+* ℝ) :
    placesEquiv f hf hs hd (a ⊗ₜ y) v = realPlaces F ℝ y v • f v a := by
  let : Algebra ℚ A := Algebra.compHom _ (algebraMap ℚ F)
  let : ∀ v, Algebra ℚ (N v) := fun _ => Algebra.compHom _ (algebraMap ℚ ℝ)
  have h : ∀ y, placesEquiv f hf hs hd (a ⊗ₜ y) = realExtension (RingHom.pi f)
      (cancelRestriction F A ℝ (a ⊗ₜ y)) := fun _ => rfl
  rw [h]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x t =>
    have h1 : cancelRestriction F A ℝ (a ⊗ₜ (x ⊗ₜ t)) = (x • a) ⊗ₜ t :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul _ _ _ _ _ _
    rw [h1, realExtension_tmul, realPlaces_tmul, Pi.smul_apply, RingHom.pi_apply,
      Algebra.smul_def x, map_mul, hf, smul_mul_assoc, one_mul, smul_smul, mul_comm t,
      Algebra.algebraMap_self_apply]
  | add x y hx hy => rw [tmul_add, map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply,
      add_smul]

end Restriction

end ComplementaryLemmas.ShimuraClassical
