import Canon.Geometry.Manifold.ChernSimons.Form


open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimonsFormDiscreteIntegersSingle

abbrev chartedInt : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedInt

theorem lieGroup_int : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
    IsManifold.of_discreteTopology ∞
  have : ContMDiffMul 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
    ⟨contMDiff_of_discreteTopology⟩
  ⟨contMDiff_of_discreteTopology⟩

attribute [local instance] lieGroup_int

@[instance_reducible]
def prodRightAction (G X : Type*) [Group G] : MulAction Gᵐᵒᵖ (X × G) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] prodRightAction

abbrev bundle : PrincipalBundle (Multiplicative ℤ) ℝ :=
  { E := ℝ × Multiplicative ℤ
    mulAction := prodRightAction (Multiplicative ℤ) ℝ
    continuousSMul := ⟨(continuous_fst.comp continuous_snd).prodMk
      ((contMDiff_mul (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (n := ∞)).continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_unop.comp continuous_fst)))⟩
    proj := Prod.fst
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun _ ↦
      ⟨{ toOpenPartialHomeomorph :=
           (Homeomorph.refl (ℝ × Multiplicative ℤ)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl⟩ }

theorem isSmooth_bundle : bundle.IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) :=
  ⟨contMDiff_fst, fun _ ↦
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (ℝ × Multiplicative ℤ)).toOpenPartialHomeomorph
       baseSet := Set.univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl,
      (show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) ∞
        (fun q : ℝ × Multiplicative ℤ ↦ q) from contMDiff_id).contMDiffOn,
      (show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) ∞
        (fun q : ℝ × Multiplicative ℤ ↦ q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) ∞
      (fun x : (ℝ × Multiplicative ℤ) × Multiplicative ℤ ↦ (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

theorem zero_mem_connections :
    (0 : ∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) ∈
      bundle.connections 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) isSmooth_bundle := by
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  refine ⟨?_, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  have e : (fun v : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) bundle.E ↦
      @id (EuclideanSpace ℝ (Fin 0))
        ((0 : ∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) p →L[ℝ]
          GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) v.1 v.2)) =
      fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  rw [e]
  exact contMDiff_const

theorem invariantForm_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (m : Fin (k + 1) → GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) :
    pol.1 m = 0 := by
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  rw [Subsingleton.elim m 0, MultilinearMap.map_zero]

theorem chernSimonsForm_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (Θ : bundle.connections 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) isSmooth_bundle) (p : bundle.E) :
    bundle.chernSimonsForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) pol Θ p = 0 := by
  have h (y : ℝ × (bundle.E × Multiplicative ℤ)) : LieGroup.invariantForms.chernWeilForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))) pol
      (LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨bundle.diagonalConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))), AffineSubspace.mem_top _ _ _⟩
        ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) y = 0 := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    show (2 ^ (k + 1) : ℝ)⁻¹ • MultilinearMap.alternatization
      (LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨bundle.diagonalConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
            (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))), AffineSubspace.mem_top _ _ _⟩
          ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) y).1 v = 0
    have h0 : LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨bundle.diagonalConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
            (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))), AffineSubspace.mem_top _ _ _⟩
          ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) y = 0 := by
      ext
      exact invariantForm_eq_zero pol _
    rw [h0]
    simp
  have hL : LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨bundle.diagonalConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))), AffineSubspace.mem_top _ _ _⟩
      ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩ (p, 1) = 0 := by
    unfold LieGroup.chernSimonsForm
    change @Eq (((ℝ × EuclideanSpace ℝ (Fin 0)) × EuclideanSpace ℝ (Fin 0))
      [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) _ 0
    simp only [h]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s _ ↦ ?_).trans
      intervalIntegral.integral_zero
    exact ContinuousAlternatingMap.ext fun _ ↦ rfl
  show (LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨bundle.diagonalConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))), AffineSubspace.mem_top _ _ _⟩
      ⟨PrincipalBundle.pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩
      (p, 1)).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ (ℝ × EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) = 0
  rw [hL]
  exact ContinuousAlternatingMap.ext fun _ ↦ rfl

theorem not_finite_connectedComponents : ¬ Finite (ConnectedComponents (Multiplicative ℤ)) := by
  intro hfin
  have hinj : Function.Injective (ConnectedComponents.mk : Multiplicative ℤ → _) := by
    intro x y hxy
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
      connectedComponent_eq_singleton] at hxy
    exact Set.singleton_eq_singleton_iff.1 hxy
  have : Finite (Multiplicative ℤ) := Finite.of_injective _ hinj
  exact not_finite (Multiplicative ℤ)

end ChernSimonsFormDiscreteIntegersSingle
