import Canon.DGGPR.CobordismOperations.Sanity
import Canon.DGGPR.StateSpace.Witnesses.Pairings
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.DGGPR.Bichrome.BlueOperations
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Weights of bichrome cobordisms

A cobordism with another weight, and the cylinders over a surface between Lagrangian subspaces,
whose composites have the weight of a Maslov index.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe w v u

namespace DGGPR.StateSpaceTest

open BichromeCobordism StateSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {R S T : DecoratedSurface C}

/-- A cobordism with its weight raised by `n`. -/
def reweight (M : BichromeCobordism i S T) (n : ℤ) : BichromeCobordism i S T :=
  ⟨{ M.toDecorated with weight := M.toDecorated.weight + n }, M.isBichrome⟩

theorem isAdmissible_reweight {M : BichromeCobordism i S T} (h : M.IsAdmissible) (n : ℤ) :
    (reweight M n).IsAdmissible :=
  h

/-- The weight of a composite is raised with that of its first part. -/
theorem isGluing_reweight_left {M : BichromeCobordism i R S} {N : BichromeCobordism i S T}
    {X : BichromeCobordism i R T} (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) (n : ℤ) :
    (reweight M n).toDecorated.IsGluing N.toDecorated (reweight X n).toDecorated := by
  obtain ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, hw⟩ := h
  have h (a b c : ℤ) : a + b - c + n = a + n + b - c := by ring
  exact ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, (congrArg (· + n) hw).trans (h _ _ _)⟩

/-- The weight of a composite is raised with that of its second part. -/
theorem isGluing_reweight_right {M : BichromeCobordism i R S} {N : BichromeCobordism i S T}
    {X : BichromeCobordism i R T} (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) (n : ℤ) :
    M.toDecorated.IsGluing (reweight N n).toDecorated (reweight X n).toDecorated := by
  obtain ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, hw⟩ := h
  have h (a b c : ℤ) : a + b - c + n = a + (b + n) - c := by ring
  exact ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, (congrArg (· + n) hw).trans (h _ _ _)⟩

theorem reweight_reweight_neg (M : BichromeCobordism i S T) (n : ℤ) :
    reweight (reweight M n) (-n) = M := by
  simp [reweight]

section Cylinder

open AlgebraicTopology DecoratedCobordism CobordismGraph CobordismOperationsTest

/-- The first cohomology of a surface. -/
abbrev CohomologyOne (A : BordismB.ClosedOrientedManifold 2) : Type :=
  singularCohomologyB ℝ A.carrier ℝ 1

variable (i) (A : BordismB.ClosedOrientedManifold 2) {L₁ L₂ L₃ : Submodule ℝ (CohomologyOne A)}
  (h₁ : A.IsLagrangianB L₁) (h₂ : A.IsLagrangianB L₂) (h₃ : A.IsLagrangianB L₃)

/-- The cylinder over a surface between two Lagrangian subspaces, of weight `n`. -/
def lagrangianCylinder (n : ℤ) : BichromeCobordism i (DecoratedSurface.ofExtended ⟨A, L₁, h₁⟩)
    (DecoratedSurface.ofExtended ⟨A, L₂, h₂⟩) :=
  .ofBlue i (plain rfl rfl (BordismB.cylinder A) n)

theorem isAdmissible_lagrangianCylinder (n : ℤ) :
    (lagrangianCylinder i A h₁ h₂ n).IsAdmissible := by
  refine isAdmissible_ofBlue_iff.2 fun x hx => ?_
  let e := BordismB.cylinderDiffeomorphSwap A
  have hc : IsPreconnected ((fun t : Icc (0 : ℝ) 1 => e.symm ((e x).1, t)) '' univ) :=
    isPreconnected_univ.image _ (e.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  exact (disjoint_left.1 hx (hc.subset_connectedComponent ⟨(e x).2, trivial, e.symm_apply_apply x⟩
    ⟨⊥, trivial, rfl⟩) ⟨(e x).1, e.injective ((BordismB.cylinderDiffeomorphSwap_inEnd A _).trans
      (e.apply_symm_apply _).symm)⟩).elim

theorem reweight_lagrangianCylinder (n : ℤ) :
    reweight (lagrangianCylinder i A h₁ h₂ 0) n = lagrangianCylinder i A h₁ h₂ n :=
  congrArg (fun m => lagrangianCylinder i A h₁ h₂ m) (zero_add n)

/-- The cylinder from a Lagrangian subspace to itself is an identity. -/
theorem isMappingCylinder_lagrangianCylinder :
    (lagrangianCylinder i A h₁ h₁ 0).IsMappingCylinder (.refl _ _ _) := by
  have h : (plain (S := DecoratedSurface.ofExtended (C := C) ⟨A, L₁, h₁⟩)
      (S' := DecoratedSurface.ofExtended ⟨A, L₁, h₁⟩) rfl rfl
      (BordismB.cylinder A) 0).IsMappingCylinder (Diffeomorph.refl (𝓡 2) A.carrier ∞) := by
    refine ⟨BordismB.cylinderDiffeomorph A, CGP.isCylinderMap_cylinder A,
      (figure_withoutRibbons rfl rfl _).trans (Prod.ext ?_ rfl), rfl⟩
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro z ⟨p, hp, -⟩
    exact hp
  exact h.blue

/-- The weight of a composite of cylinders is corrected by the Maslov index. -/
theorem isGluing_lagrangianCylinder
    {β : LinearMap.BilinForm ℝ (CohomologyOne A)}
    (hβ : A.IsCupPairing (p := 1) (q := 1) ℝ β) :
    (lagrangianCylinder i A h₁ h₂ 0).toDecorated.IsGluing
      (lagrangianCylinder i A h₂ h₃ 0).toDecorated
      (lagrangianCylinder i A h₁ h₃ (-β.maslovIndexB L₁ L₂ L₃)).toDecorated := by
  obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder (BordismB.cylinder A)
  refine IsGluing.blue ⟨j₁, j₂, hj, eq_union_image_of_empty (support_withoutRibbons rfl rfl _)
    (support_withoutRibbons rfl rfl _) (support_withoutRibbons rfl rfl _) _ _,
    eq_union_image_of_empty (Set.eq_empty_of_forall_notMem fun z hz =>
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _)).le hz.1)
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.fst (figure_withoutRibbons rfl rfl _)) _ _,
    eq_union_image_of_empty (congrArg Prod.snd (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.snd (figure_withoutRibbons rfl rfl _))
      (congrArg Prod.snd (figure_withoutRibbons rfl rfl _)) _ _, β, hβ, ?_⟩
  have e (L) : (BordismB.cylinder A).pushLagrangian L = L := cylinder_pushLagrangian _ _
  have e' (L) : (BordismB.cylinder A).pullLagrangian L = L := cylinder_pullLagrangian _ _
  exact (zero_sub _).symm.trans (congrArg (0 + 0 - ·)
    (congrArg₂ (fun L L' => β.maslovIndexB L L₂ L') (e L₁) (e' L₃)).symm)

end Cylinder

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- Raising the weight by `n` multiplies the values of a closed cobordism by `δ^n`. -/
theorem isClosedValue_reweight
    {X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty} {z : k}
    (h : IsClosedValue k θ hF Λ t D δ X z) (n : ℤ) :
    IsClosedValue k θ hF Λ t D δ (reweight X n) (δ ^ n * z) := by
  let E (n : ℤ) := emptyClass i DecoratedSurface.empty DecoratedSurface.empty n
  have hE := DecoratedCobordism.isMappingCylinder_ofIsEmpty
    (DecoratedSurface.empty : DecoratedSurface C).blue DecoratedSurface.empty.blue (.refl _ _ _)
  obtain ⟨Z, hZ⟩ := X.exists_isGluing (E 0).1
  obtain ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, hw⟩ := StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hZ
    (DecoratedCobordism.gluing_refl hE hZ)
  refine mul_comm z _ ▸ .union X (E n).1 _ z _ h (.empty (E n).1 inferInstance)
    ⟨j₁, j₂, h₁, h₂, h₃, h₄, β, hβ, ?_⟩
  exact (sub_eq_self.2 (sub_eq_self.1 ((congrArg (· - _) (add_zero _).symm).trans hw.symm))).symm

variable (hL : IsSingleValued θ hF Λ t D δ)

include hL

/-- The framing anomaly: raising the weight of a filling by `n` multiplies its vector by `δ^n`. -/
theorem vector_reweight {N : BichromeCobordism i DecoratedSurface.empty S} (hN : N.IsAdmissible)
    (n : ℤ) : vector k θ hF Λ t D δ (reweight N n) hN = δ ^ n • vector k θ hF Λ t D δ N hN := by
  refine (Submodule.Quotient.eq (x := Finsupp.single (Quot.mk _ ⟨reweight N n, hN⟩) (1 : k))
    (y := δ ^ n • Finsupp.single (Quot.mk _ ⟨N, hN⟩) 1) _).2
    ((Submodule.Quotient.mk_eq_zero _).1 ((mk_eq_zero_iff _).2 fun M' l hM' hl => ?_))
  rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, smul_eq_mul, sub_eq_zero]
  obtain ⟨X, hX⟩ := N.exists_isGluing M'
  have hXn := isGluing_reweight_left hX n
  rcases hl ⟨reweight N n, hN⟩ _ hXn with h | h <;> rcases hl ⟨N, hN⟩ X hX with h' | h'
  · exact hL _ ((show (reweight N n).IsAdmissible from hN).of_isGluing hM' hXn) h
      (isClosedValue_reweight h' n)
  · exact (h'.1 _ (reweight_reweight_neg X n ▸ isClosedValue_reweight h (-n))).elim
  · exact (h.1 _ (isClosedValue_reweight h' n)).elim
  · rw [h.2, h'.2, mul_zero]

/-- Raising the weight of a cobordism by `n` multiplies its map by `δ^n`. -/
theorem map_reweight {M : BichromeCobordism i S T} (hM : M.IsAdmissible) (n : ℤ) :
    map k θ hF Λ t D δ (reweight M n) (isAdmissible_reweight hM n) =
      δ ^ n • map k θ hF Λ t D δ M hM := by
  refine StateSpace.hom_ext fun N hN => ?_
  obtain ⟨X, hX⟩ := N.exists_isGluing M
  have hXa := hN.of_isGluing hM hX
  rw [LinearMap.smul_apply, map_vector hM hN hXa (hom_comp hX), ← vector_reweight hL hXa]
  exact map_vector (M := reweight M n) (X := reweight X n) hM hN hXa
    (hom_comp (isGluing_reweight_right hX n))

end DGGPR.StateSpaceTest

end
