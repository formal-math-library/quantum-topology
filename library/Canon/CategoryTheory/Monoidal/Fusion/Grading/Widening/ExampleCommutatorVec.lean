import Canon.CategoryTheory.Monoidal.Fusion.Grading.Sanity

noncomputable section

namespace CategoryTheory.CommutatorVecExample

open MonoidalCategory ObjectProperty GradingSanity

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- If `A ⊗ B` is the identity of `V ⊗ W` and `W ≠ 0`, then `A` is a scalar: `c • A x = x`. -/
theorem exists_smul_eq_of_map_eq_id {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A : V →ₗ[K] V) (B : W →ₗ[K] W)
    (hAB : TensorProduct.map A B = LinearMap.id) (w : W) (hw : w ≠ 0) :
    ∃ c : K, ∀ x, c • A x = x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K W, φ w ≠ 0 := by
    by_contra! h
    exact hw ((Module.forall_dual_apply_eq_zero_iff K w).1 h)
  refine ⟨(φ w)⁻¹ * φ (B w), fun x => ?_⟩
  have h := congrArg ((TensorProduct.rid K V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ)
    (LinearMap.congr_fun hAB (x ⊗ₜ w))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul] at h
  rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hφ, one_smul]

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The finite-dimensional rational representations of `S₃`. -/
abbrev RepS3 : Type 1 := Action (FGModuleCat ℚ) S3

/-- If `S₃` acts trivially on `X ⊗ Xᘁ`, then `g` acts on `X` by a scalar. -/
theorem exists_smul_rho_eq (X : RepS3) (g : S3) (h : (X ⊗ Xᘁ).ρ g = 𝟙 _) :
    ∃ c : ℚ, ∀ x, c • (X.ρ g).hom.hom x = x := by
  by_cases hs : Subsingleton X.V.obj
  · exact ⟨1, fun x => Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hs
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X.V.obj)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ X.V.obj, φ x₀ ≠ 0 := by
    by_contra! h'
    exact hx₀ ((Module.forall_dual_apply_eq_zero_iff ℚ x₀).1 h')
  have hT : TensorProduct.map (X.ρ g).hom.hom (Xᘁ.ρ g).hom.hom = LinearMap.id := by
    rw [Action.tensor_ρ] at h
    exact congrArg (fun f => f.hom.hom) h
  exact exists_smul_eq_of_map_eq_id _ _ hT (φ : (Xᘁ).V.obj) (fun h0 => hφ (by
    rw [show φ = 0 from h0]; rfl))

/-- If every element of `S₃` acts on `X` by a scalar, the actions of any two elements commute. -/
theorem rho_mul_comm (X : RepS3) (hX : ∀ g, ∃ c : ℚ, ∀ x, c • (X.ρ g).hom.hom x = x)
    (g h : S3) : X.ρ g * X.ρ h = X.ρ h * X.ρ g := by
  obtain ⟨a, ha⟩ := hX g
  obtain ⟨b, hb⟩ := hX h
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  show (X.ρ g).hom.hom ((X.ρ h).hom.hom x) = (X.ρ h).hom.hom ((X.ρ g).hom.hom x)
  by_cases ha0 : a = 0
  · have hz : ∀ y : X.V.obj, y = 0 := fun y => by rw [← ha y, ha0, zero_smul]
    rw [hz ((X.ρ g).hom.hom _), hz ((X.ρ h).hom.hom _)]
  by_cases hb0 : b = 0
  · have hz : ∀ y : X.V.obj, y = 0 := fun y => by rw [← hb y, hb0, zero_smul]
    rw [hz ((X.ρ g).hom.hom _), hz ((X.ρ h).hom.hom _)]
  have hA : ∀ y, (X.ρ g).hom.hom y = a⁻¹ • y := fun y => by
    calc (X.ρ g).hom.hom y = (a⁻¹ * a) • (X.ρ g).hom.hom y := by
          rw [inv_mul_cancel₀ ha0, one_smul]
      _ = a⁻¹ • y := by rw [mul_smul, ha y]
  have hB : ∀ y, (X.ρ h).hom.hom y = b⁻¹ • y := fun y => by
    calc (X.ρ h).hom.hom y = (b⁻¹ * b) • (X.ρ h).hom.hom y := by
          rw [inv_mul_cancel₀ hb0, one_smul]
      _ = b⁻¹ • y := by rw [mul_smul, hb y]
  rw [hB x, hA, hA x, hB, smul_comm]

/-- If every element of `S₃` acts on `X` by a scalar, then `A₃` acts trivially on `X`: the
3-cycle is the commutator `σ c σ⁻¹ c⁻¹` of the transposition `σ = (0 1)` and `c` itself. -/
theorem trivialOn_zpowers_of_scalar (X : RepS3)
    (hX : ∀ g, ∃ c : ℚ, ∀ x, c • (X.ρ g).hom.hom x = x) :
    trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) X := by
  have hc : finRotate 3 = Equiv.swap 0 1 * finRotate 3 * (Equiv.swap 0 1)⁻¹ * (finRotate 3)⁻¹ :=
    by decide
  have hr : X.ρ (finRotate 3) = 𝟙 X.V := by
    rw [hc, map_mul, map_mul, map_mul, rho_mul_comm X hX (Equiv.swap 0 1) (finRotate 3),
      mul_assoc (X.ρ (finRotate 3)), ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul,
      mul_inv_cancel, map_one]
    rfl
  intro n hn
  have hle : Subgroup.zpowers (finRotate 3) ≤ (Action.ρAut X).ker :=
    Subgroup.zpowers_le.2 (by
      rw [MonoidHom.mem_ker]
      exact Iso.ext hr)
  have h1 := hle hn
  rw [MonoidHom.mem_ker] at h1
  exact congrArg Iso.hom h1

/-- `Vec^co ⊆ Rep(S₃/A₃)` in `Rep_ℚ(S₃)`: every simple `X` with `S₃` acting trivially on
`X ⊗ Xᘁ` has `A₃` acting trivially, and `Rep(S₃/A₃)` is a tensor Serre subcategory.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem commutator_vec_le_repS3A3 :
    (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator ≤
      trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) :=
  tensorSerreClosure_le (trivialOn_isTensorSerreClass _) fun X ⟨_, hX⟩ =>
    trivialOn_zpowers_of_scalar X fun g => exists_smul_rho_eq X g (hX g trivial)

/-- The permutation representation `ℚ[Fin 3]` is not in `Vec^co`: `A₃` moves it.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem permRep_not_mem_commutator_vec :
    ¬ (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator permRep := fun h =>
  permRep_not_mem_repS3A3 (commutator_vec_le_repS3A3 _ h)

/-- The sign representation of `S₃` on `ℚ`: `g` acts by `sign g ∈ {1, -1}`. -/
def signRepr : Representation ℚ S3 ℚ where
  toFun g := ((Equiv.Perm.sign g : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [Equiv.Perm.sign_mul, mul_comm]

/-- The sign representation of `S₃`, as an object of `Rep_ℚ(S₃)`. -/
abbrev signRep : RepS3 := FDRep.of signRepr

/-- The sign representation is simple: it is one-dimensional. -/
theorem simple_signRep : Simple signRep where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have h1 : 𝟙 signRep = 0 := by
        subst h0
        rw [← IsIso.inv_hom_id (0 : Y ⟶ signRep), Limits.comp_zero]
      have h2 := congrArg (fun g : signRep ⟶ signRep => g.hom.hom.hom (1 : ℚ)) h1
      exact one_ne_zero h2
    · intro hf
      have : Mono f.hom := (Action.forget (FGModuleCat ℚ) S3).map_mono f
      have hinj : Function.Injective f.hom.hom.hom := injective_of_mono_fg f.hom
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom.hom y ≠ 0 := by
        by_contra! h
        refine hf ?_
        ext1
        ext1
        ext1
        exact (h _).trans rfl
      have hsurj : Function.Surjective f.hom.hom.hom := fun t => by
        refine ⟨(t / f.hom.hom.hom y) • y, ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ t hy
      have : IsIso f.hom := isIso_of_bijective_fg f.hom ⟨hinj, hsurj⟩
      exact Action.isIso_of_hom_isIso f

/-- An even permutation acts on the sign representation by the identity. -/
theorem signRep_ρ_of_sign_eq_one (g : S3) (h : Equiv.Perm.sign g = 1) :
    signRep.ρ g = 𝟙 signRep.V := by
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  show ((Equiv.Perm.sign g : ℤ) : ℚ) • x = x
  rw [h, Units.val_one, Int.cast_one, one_smul]

/-- An odd permutation acts on the sign representation by `-1`. -/
theorem signRep_ρ_of_sign_eq_neg_one (g : S3) (h : Equiv.Perm.sign g = -1) :
    signRep.ρ g = -𝟙 signRep.V := by
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  show ((Equiv.Perm.sign g : ℤ) : ℚ) • x = -x
  rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- The right adjoint mate of `-f` is `-fᘁ`. -/
theorem rightAdjointMate_neg {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] {X Y : D} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    (-f)ᘁ = -fᘁ := by
  have h1 : (-f) ▷ Xᘁ = -(f ▷ Xᘁ) := (tensorRight Xᘁ).map_neg
  have h2 : Yᘁ ◁ (-(f ▷ Xᘁ)) = -(Yᘁ ◁ f ▷ Xᘁ) := (tensorLeft Yᘁ).map_neg
  simp only [rightAdjointMate, h1, h2, Preadditive.comp_neg, Preadditive.neg_comp]

/-- `(-f) ⊗ (-g) = f ⊗ g`. -/
theorem neg_tensorHom_neg {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] {X₁ Y₁ X₂ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (-f) ⊗ₘ (-g) = f ⊗ₘ g := by
  have h1 : (-f) ▷ X₂ = -(f ▷ X₂) := (tensorRight X₂).map_neg
  have h2 : Y₁ ◁ (-g) = -(Y₁ ◁ g) := (tensorLeft Y₁).map_neg
  rw [CategoryTheory.MonoidalCategory.tensorHom_def (-f), h1, h2, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, ← CategoryTheory.MonoidalCategory.tensorHom_def]

/-- `S₃` acts trivially on `sign ⊗ signᘁ`: `g` acts by `sign g ⊗ sign g⁻¹ = sign g ² = 1`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem signRep_tensor_rightDual_mem_vec :
    trivialOn (k := ℚ) (⊤ : Subgroup S3) (signRep ⊗ signRepᘁ) := by
  intro g _
  rw [Action.tensor_ρ, Action.rightDual_ρ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · rw [signRep_ρ_of_sign_eq_one g h,
      signRep_ρ_of_sign_eq_one g⁻¹ (by rw [Equiv.Perm.sign_inv, h]), rightAdjointMate_id]
    exact id_tensorHom_id _ _
  · rw [signRep_ρ_of_sign_eq_neg_one g h,
      signRep_ρ_of_sign_eq_neg_one g⁻¹ (by rw [Equiv.Perm.sign_inv, h]), rightAdjointMate_neg,
      rightAdjointMate_id]
    exact (neg_tensorHom_neg _ _).trans (id_tensorHom_id _ _)

/-- The sign representation lies in `Vec^co`: it is simple and `sign ⊗ signᘁ ∈ Vec`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem signRep_mem_commutator_vec :
    (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator signRep :=
  commutator_simple simple_signRep signRep_tensor_rightDual_mem_vec

/-- The sign representation is not in `Vec`: the transposition `(0 1)` acts on it by `-1`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem signRep_not_mem_vec : ¬ trivialOn (k := ℚ) (⊤ : Subgroup S3) signRep := fun h => by
  have h1 := congrArg (fun f : signRep.V ⟶ signRep.V => f.hom.hom (1 : ℚ))
    (h (Equiv.swap 0 1) trivial)
  change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℚ) • (1 : ℚ) = 1 at h1
  rw [Equiv.Perm.sign_swap (by decide)] at h1
  norm_num at h1

/-- The commutator of `Vec` in `Rep_ℚ(S₃)`, computed as far as it separates: it contains the
sign representation, which `Vec` does not, it lies in `Rep(S₃/A₃)`, and it misses the
permutation representation `ℚ[Fin 3]`. So `Vec ≠ Vec^co ≠ Rep_ℚ(S₃)`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem commutator_vec_computed :
    (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator signRep ∧
      ¬ trivialOn (k := ℚ) (⊤ : Subgroup S3) signRep ∧
      (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator ≤
        trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) ∧
      ¬ (trivialOn (k := ℚ) (⊤ : Subgroup S3)).commutator permRep :=
  ⟨signRep_mem_commutator_vec, signRep_not_mem_vec, commutator_vec_le_repS3A3,
    permRep_not_mem_commutator_vec⟩

end CategoryTheory.CommutatorVecExample
