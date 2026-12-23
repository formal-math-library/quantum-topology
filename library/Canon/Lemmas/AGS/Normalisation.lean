import Canon.AGS.ModuliAlgebra

/-!
# Monodromies with and without the framing factor

Multiplying matrices by a power of an automorphism `κ` of the identity is right multiplication by
a scalar matrix, central for dinatural matrices.  So the monodromy `M(r_g)` of the source, times
`κ`, is `θ^(-2g)` times the product of the commutators of the loops, for `θ = κ⁻²`, and its
quantum characters are the q-traces of that matrix.

## Main results

* `AGS.Monodromy.mul_scale_one`, `AGS.Monodromy.scale_one_mul`: scalar matrices.
* `AGS.isBoundaryMonodromy_unmarked_iff`: the boundary monodromy in the loops of the coend.
* `AGS.quantumCharacter_eq_quantumTrace`, `AGS.flatnessProjection_eq_traceProjection`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

namespace Monodromy

variable {A : C} (c : 𝟭 C ≅ 𝟭 C)

omit [BraidedCategory C] in
/-- The zeroth power changes nothing. -/
theorem scale_zero (M : Monodromy A) : scale c 0 M = M := by
  funext V
  show (Vᘁ : C) ◁ 𝟙 V ≫ M V = M V
  rw [MonoidalCategory.whiskerLeft_id]
  exact Category.id_comp _

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Powers of an automorphism in the second factor add. -/
theorem whiskerLeft_zpow_comp {W V : C} (e : Aut V) (n p : ℤ) (f : W ⊗ V ⟶ A) :
    W ◁ (e ^ n).hom ≫ W ◁ (e ^ p).hom ≫ f = W ◁ (e ^ (n + p)).hom ≫ f := by
  rw [add_comm n p, zpow_add, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

omit [BraidedCategory C] in
/-- Powers add. -/
theorem scale_scale (n p : ℤ) (M : Monodromy A) : scale c n (scale c p M) = scale c (n + p) M :=
  funext fun V => whiskerLeft_zpow_comp (c.app V) n p (M V)

omit [BraidedCategory C] in
/-- A map of the second factor passes the comultiplication of matrix units. -/
theorem whiskerLeft_comp_comul (V : C) (f : V ⟶ V) :
    (Vᘁ : C) ◁ f ≫ (matrixComonoid V).comul =
      (matrixComonoid V).comul ≫ ((Vᘁ : C) ⊗ V) ◁ ((Vᘁ : C) ◁ f) := by
  show (Vᘁ : C) ◁ f ≫ (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _ =
    ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _
  calc _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((𝟙_ C) ◁ f ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [BraidedCategory C] in
/-- A map between the two factors of the comultiplication moves across as its mate. -/
theorem comul_comp_whiskerRight (V : C) (f : V ⟶ V) :
    (matrixComonoid V).comul ≫ ((Vᘁ : C) ◁ f) ▷ ((Vᘁ : C) ⊗ V) =
      (matrixComonoid V).comul ≫ ((Vᘁ : C) ⊗ V) ◁ (fᘁ ▷ V) := by
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _ =
    ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _
  calc _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ≫ f ▷ (Vᘁ : C)) ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ≫ V ◁ (fᘁ)) ▷ V ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate]
    _ = _ := by monoidal

variable [MonObj A]

omit [BraidedCategory C] in
/-- A map of the second factor of the second matrix passes to the product. -/
theorem comul_comp_mul_whiskerLeft {V : C} (f : V ⟶ V) (x y : (Vᘁ : C) ⊗ V ⟶ A) :
    (matrixComonoid V).comul ≫ x ▷ _ ≫ A ◁ ((Vᘁ : C) ◁ f ≫ y) ≫ μ[A] =
      (Vᘁ : C) ◁ f ≫ (matrixComonoid V).comul ≫ x ▷ _ ≫ A ◁ y ≫ μ[A] := by
  rw [reassoc_of% whiskerLeft_comp_comul V f, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whisker_exchange_assoc]

omit [BraidedCategory C] in
/-- A map of the second factor of the first matrix passes a matrix that is dinatural at it. -/
theorem comul_comp_mul_whiskerRight {V : C} (f : V ⟶ V) (x y : (Vᘁ : C) ⊗ V ⟶ A)
    (hy : fᘁ ▷ V ≫ y = (Vᘁ : C) ◁ f ≫ y) :
    (matrixComonoid V).comul ≫ ((Vᘁ : C) ◁ f ≫ x) ▷ _ ≫ A ◁ y ≫ μ[A] =
      (Vᘁ : C) ◁ f ≫ (matrixComonoid V).comul ≫ x ▷ _ ≫ A ◁ y ≫ μ[A] := by
  rw [comp_whiskerRight, Category.assoc, reassoc_of% comul_comp_whiskerRight V f,
    whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hy, whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc, ← reassoc_of% whiskerLeft_comp_comul V f]

omit [BraidedCategory C] in
/-- Multiplying on the right by a scalar matrix scales the matrices. -/
theorem mul_scale_one (n : ℤ) (M : Monodromy A) : M * scale c n 1 = scale c n M := by
  funext V
  refine (comul_comp_mul_whiskerLeft _ (M V) ((1 : Monodromy A) V)).trans ?_
  exact congrArg ((Vᘁ : C) ◁ _ ≫ ·) (congrFun (mul_one M) V)

omit [BraidedCategory C] in
/-- A scalar matrix is central for a matrix that is dinatural at the scalar. -/
theorem scale_one_mul (n : ℤ) (N : Monodromy A)
    (hN : ∀ V : C, (((show Aut V from c.app V) ^ n).hom)ᘁ ▷ V ≫ N V =
      (Vᘁ : C) ◁ ((show Aut V from c.app V) ^ n).hom ≫ N V) :
    scale c n 1 * N = scale c n N := by
  funext V
  refine (comul_comp_mul_whiskerRight _ ((1 : Monodromy A) V) (N V) (hN V)).trans ?_
  exact congrArg ((Vᘁ : C) ◁ _ ≫ ·) (congrFun (one_mul N) V)

/-- The scalar matrices as units. -/
noncomputable def scalarUnit (n : ℤ) : (Monodromy A)ˣ where
  val := scale c n 1
  inv := scale c (-n) 1
  val_inv := by rw [mul_scale_one, scale_scale, neg_add_cancel, scale_zero]
  inv_val := by rw [mul_scale_one, scale_scale, add_neg_cancel, scale_zero]

end Monodromy

variable (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The matrices of a loop are dinatural. -/
theorem generator_dinatural {n : ℕ} (P : GluingPattern n) (i : Fin n) {V : C} (f : V ⟶ V) :
    fᘁ ▷ V ≫ generator P F i V = (Vᘁ : C) ◁ f ≫ generator P F i V := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ factorIncl F.one n i) (F.dinatural V V f)).trans (Category.assoc _ _ _))

/-- A scalar matrix commutes with the matrices of a loop. -/
theorem commute_scale_one_generator (c : 𝟭 C ≅ 𝟭 C) (p : ℤ) {n : ℕ} (P : GluingPattern n)
    (i : Fin n) : Commute (Monodromy.scale c p 1) (generator P F i) :=
  (Monodromy.scale_one_mul c p _ fun _ => generator_dinatural F P i _).trans
    (Monodromy.mul_scale_one c p _).symm

/-- A central factor cancels in a commutator. -/
theorem commutator_mul_central {G : Type*} [Group G] {a b z : G} (ha : Commute z a)
    (hb : Commute z b) :
    a * z * (b * z)⁻¹ * (a * z)⁻¹ * (b * z) = a * b⁻¹ * a⁻¹ * b := by
  have h : Commute z (a⁻¹ * b) := ha.inv_right.mul_right hb
  calc a * z * (b * z)⁻¹ * (a * z)⁻¹ * (b * z) = a * b⁻¹ * (z⁻¹ * ((a⁻¹ * b) * z)) := by group
    _ = a * b⁻¹ * a⁻¹ * b := by rw [← h.eq, inv_mul_cancel_left]; group

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- An even power of an automorphism is a power of its square. -/
theorem aut_pow_two_mul_hom {V : C} (e : Aut V) (n : ℕ) :
    (e ^ (2 * n)).hom = ((show End V from e.hom ≫ e.hom) ^ n : End V) := by
  rw [pow_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ (e ^ 2) n, pow_succ _ n, ← ih, pow_two]
    rfl

/-- **The boundary monodromy without marked points**, in the loops of the coend: times `κ` it is
`θ^(-2g)` times the product of the commutators, for `θ = κ⁻²`. -/
theorem isBoundaryMonodromy_unmarked_iff {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (g : ℕ)
    (M : Monodromy (graphAlgebra F g).X) :
    IsBoundaryMonodromy κ F g 0 M ↔ TensorCat.IsRibbon θ ∧
      ∃ a b : Fin g → (Monodromy (graphAlgebra F g).X)ˣ,
        (∀ i, (a i).1 = generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i, by omega⟩) ∧
        (∀ i, (b i).1 =
          generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i + 1, by omega⟩) ∧
        ∀ V : C, Monodromy.scale κ 1 M V =
          (Vᘁ : C) ◁ ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫
            ((List.finRange g).map fun i => a i * (b i)⁻¹ * (a i)⁻¹ * b i).prod.1 V := by
  have hpow : ∀ V : C, ((show Aut V from κ.app V) ^ ((1 : ℤ) + ((4 * g + (0 : ℕ) : ℤ) - 1))).hom =
      ((show End V from θ.inv.app V) ^ (2 * g) : End V) := fun V => by
    have h2 : θ.inv.app V = κ.hom.app V ≫ κ.hom.app V :=
      (congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) hκ).symm
    rw [show (1 : ℤ) + ((4 * g + (0 : ℕ) : ℤ) - 1) = ((4 * g : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show 4 * g = 2 * (2 * g) by ring]
    exact (aut_pow_two_mul_hom _ _).trans (congrArg (fun x : End V => x ^ (2 * g)) h2.symm)
  have hM : ∀ P : Monodromy (graphAlgebra F g).X,
      M = Monodromy.scale κ ((4 * g + (0 : ℕ) : ℤ) - 1) P ↔ ∀ V : C, Monodromy.scale κ 1 M V =
        (Vᘁ : C) ◁ ((show End V from θ.inv.app V) ^ (2 * g) : End V) ≫ P V := fun P => by
    constructor
    · rintro rfl V
      rw [Monodromy.scale_scale, ← hpow V]
      rfl
    · intro h
      have e : Monodromy.scale κ 1 M = Monodromy.scale κ 1
          (Monodromy.scale κ ((4 * g + (0 : ℕ) : ℤ) - 1) P) := funext fun V => by
        rw [h V, Monodromy.scale_scale, ← hpow V]
        rfl
      have e' := congrArg (Monodromy.scale κ (-1)) e
      rw [Monodromy.scale_scale κ (-1) 1, Monodromy.scale_scale κ (-1) 1, neg_add_cancel,
        Monodromy.scale_zero, Monodromy.scale_zero] at e'
      exact e'
  let z := Monodromy.scalarUnit (A := (graphAlgebra F g).X) κ
  have hz : ∀ (p : ℤ) (i : Fin (2 * g)) (u : (Monodromy (graphAlgebra F g).X)ˣ),
      u.1 = generator (GluingPattern.puncturedTorus.rep g) F i → Commute (z p) u := fun p i u hu =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, hu]
      exact commute_scale_one_generator F κ p _ i)
  have hprod : ∀ a b : Fin g → (Monodromy (graphAlgebra F g).X)ˣ,
      (∀ i, (a i).1 = generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i, by omega⟩) →
      (∀ i, (b i).1 = generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i + 1, by omega⟩) →
      ((List.finRange g).map fun i => a i * z (-1) * (b i * z (-1))⁻¹ * (a i * z (-1))⁻¹ *
          (b i * z (-1))).prod =
        ((List.finRange g).map fun i => a i * (b i)⁻¹ * (a i)⁻¹ * b i).prod := fun a b ha hb => by
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact commutator_mul_central (hz _ _ _ (ha i)) (hz _ _ _ (hb i))
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm ↔ TensorCat.IsRibbon θ := by
    rw [hκ, Iso.symm_symm_eq]
  constructor
  · rintro ⟨hθ, B, A, hB, hA, h⟩
    have key : ∀ (u : (Monodromy (graphAlgebra F g).X)ˣ) (i : Fin (2 * g)),
        u.1 = loopMonodromy κ (GluingPattern.puncturedTorus.rep g) F i →
          (u * z 1).1 = generator (GluingPattern.puncturedTorus.rep g) F i := fun u i hu => by
      show u.1 * Monodromy.scale κ 1 1 = _
      rw [Monodromy.mul_scale_one, hu, loopMonodromy_eq_scale hθ, Monodromy.scale_scale,
        add_neg_cancel, Monodromy.scale_zero]
    refine ⟨hr.1 hθ, fun i => B i * z 1, fun i => A i * z 1, fun i => key _ _ (hB i),
      fun i => key _ _ (hA i), (hM _).1 ?_⟩
    rw [← hprod _ _ (fun i => key _ _ (hB i)) fun i => key _ _ (hA i)]
    have hzz : z 1 * z (-1) = 1 := Units.ext <| by
      show Monodromy.scale κ 1 1 * Monodromy.scale κ (-1) 1 = 1
      rw [Monodromy.mul_scale_one, Monodromy.scale_scale, neg_add_cancel, Monodromy.scale_zero]
    have hc : ∀ u : (Monodromy (graphAlgebra F g).X)ˣ, u * z 1 * z (-1) = u := fun u => by
      rw [_root_.mul_assoc, hzz, _root_.mul_one]
    simp only [hc]
    simpa using h
  · rintro ⟨hθ, a, b, ha, hb, h⟩
    have key : ∀ (u : (Monodromy (graphAlgebra F g).X)ˣ) (i : Fin (2 * g)),
        u.1 = generator (GluingPattern.puncturedTorus.rep g) F i →
          (u * z (-1)).1 = loopMonodromy κ (GluingPattern.puncturedTorus.rep g) F i :=
      fun u i hu => by
        show u.1 * Monodromy.scale κ (-1) 1 = _
        rw [Monodromy.mul_scale_one, hu, loopMonodromy_eq_scale (hr.2 hθ)]
    refine ⟨hr.2 hθ, fun i => a i * z (-1), fun i => b i * z (-1), fun i => key _ _ (ha i),
      fun i => key _ _ (hb i), ?_⟩
    rw [hprod a b ha hb]
    simpa using (hM _).2 h

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- For a root `κ` of `v` the quantum character is the q-trace of `κ M`. -/
theorem quantumCharacter_eq_quantumTrace {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) {A : C}
    (M : Monodromy A) (V : C) :
    quantumCharacter κ M V = quantumTrace θ (Monodromy.scale κ 1 M) V := by
  rw [quantumCharacter, hκ, Iso.symm_symm_eq]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- For a root `κ` of `v` the projection `χ⁰` is the sum of the q-traces of `κ M`. -/
theorem flatnessProjection_eq_traceProjection {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) {A : C}
    (M : Monodromy A) :
    flatnessProjection k κ M = traceProjection k θ (Monodromy.scale κ 1 M) := by
  rw [flatnessProjection, hκ, Iso.symm_symm_eq]

end AGS
