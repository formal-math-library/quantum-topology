import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.TwoPointBlowUp
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.Sanity

open Set Filter Metric Topology Manifold EuclideanSpace
open scoped ENNReal

noncomputable section

namespace SphereConfigurationSpace

attribute [local instance] TwoPointBlowUp.centreTopology TwoPointBlowUp.centreCharted
  TwoPointBlowUp.centreManifold

variable {d n : ℕ}

/-- A point of `C̄_2(S^d, ∞)` lies on the boundary exactly when its two positions lie in `Σ₁`. -/
private theorem mem_boundary_iff (p : FultonMacPherson d 2) :
    p ∈ FultonMacPherson.boundary ↔ (p.1.1 (some 0), p.1.1 (some 1)) ∈ sigmaOne d := by
  have hf : p.1.1 =
      fun o : Option (Fin 2) => o.elim (northPole d) ![p.1.1 (some 0), p.1.1 (some 1)] := by
    funext o
    rcases o with _ | a
    · exact position_none p
    · fin_cases a <;> rfl
  rw [FultonMacPherson.boundary, mem_ofPred_eq, ← not_iff_not, not_not, not_mem_sigmaOne_iff]
  conv_lhs => rw [hf]

/-- Under the blow-up identification, the boundary of `C̄_2(S^d, ∞)` lies exactly over `Σ₁`. -/
theorem TwoPointBlowUp.homeomorph_mem_boundary_iff {E₁ H₁ E₂ H₂ F G : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {K : ModelWithCorners ℝ F G} (T : TwoPointBlowUp d I₁ I₂ K) (b : T.second.carrier) :
    T.homeomorph b ∈ FultonMacPherson.boundary ↔
      T.first.blowDown (T.second.blowDown b) ∈ sigmaOne d := by
  rw [mem_boundary_iff, T.position_homeomorph]

/-- The inclusion of the second centre is injective (weaker than embedded; a bijective
centre satisfies this): two of its points never go to one point of
`Bℓ(S^d × S^d, Σ₀)`. -/
theorem TwoPointBlowUp.injective_centreIncl {E₁ H₁ E₂ H₂ F G : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {K : ModelWithCorners ℝ F G} (T : TwoPointBlowUp d I₁ I₂ K) :
    Function.Injective T.centreIncl :=
  T.isEmbedding_centreIncl.injective

/-- A second centre modelled on a point (`K = 𝓘(ℝ, ℝ^0)`) is never allowed for `d ≥ 1`: the
centre is `d`-dimensional. -/
theorem TwoPointBlowUp.isEmpty_pointModel {E₁ H₁ E₂ H₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂} :
    IsEmpty (TwoPointBlowUp (d + 1) I₁ I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) :=
  ⟨fun T => Nat.succ_ne_zero d (by simpa only [finrank_euclideanSpace_fin] using T.finrank_eq.symm)⟩

open scoped ContDiff in
/-- At `d = 0` there is a term: `S⁰ × S⁰` has four points, `Bℓ(S⁰ × S⁰, Σ₀)` is the open set of
the three points other than `(∞, ∞)` (the normal rays of a point of a `0`-manifold are empty), the
second centre is all of it, included by `id`, and both the second blow-up and `C̄_2(S⁰, ∞)` are
empty. -/
theorem TwoPointBlowUp.nonempty_zero : Nonempty
    (TwoPointBlowUp 0 ((𝓡 0).prod (𝓡 0)) ((𝓡 0).prod (𝓡 0)) ((𝓡 0).prod (𝓡 0))) := by
  have hS0 : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      a ≠ EuclideanSpace.northPole 0 → b ≠ EuclideanSpace.northPole 0 → a = b := by
    have key : ∀ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
        a ≠ EuclideanSpace.northPole 0 → (a : EuclideanSpace ℝ (Fin (0 + 1))) 0 = -1 := by
      intro a ha
      have hn : |(a : EuclideanSpace ℝ (Fin (0 + 1))) 0| = 1 := by
        have h1 := mem_sphere_zero_iff_norm.1 a.2
        rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs] at h1
      rcases (abs_eq zero_le_one).1 hn with h1 | h1
      · refine absurd ?_ ha
        apply Subtype.ext
        ext i
        fin_cases i
        simp [EuclideanSpace.northPole, h1]
      · exact h1
    intro a b ha hb
    apply Subtype.ext
    ext i
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue]
    rw [key a ha, key b hb]
  have hE0 : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  have hE : Subsingleton (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) :=
    inferInstance
  have hQ : ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M), Subsingleton M →
      Module.Ray ℝ (M ⧸ N) → False := fun M _ _ N hM r => r.someVector_ne_zero (by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective N r.someVector
    rw [← hw, Subsingleton.elim w 0, Submodule.Quotient.mk_zero])
  let N := EuclideanSpace.northPole 0
  let U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ⟨{(N, N)}ᶜ, isOpen_compl_singleton⟩
  have hU : ∀ u : U, u.1 ∈ sigmaOne 0 \ sigmaZero 0 := by
    intro u
    have hu : u.1 ≠ (N, N) := u.2
    refine ⟨?_, hu⟩
    by_cases h1 : u.1.1 = N
    · exact Or.inr (Or.inr h1)
    · by_cases h2 : u.1.2 = N
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (hS0 _ _ h1 h2)
  let I₁ := (𝓡 0).prod (𝓡 0)
  let ι := fun _ : EuclideanSpace ℝ (Fin 0) => (N, N)
  have hι : range ι = {(N, N)} := range_const
  have hpre : ∀ b : U, (b : _ × _) ∉ range ι := fun b hb => b.2 (by rw [hι] at hb; exact hb)
  let first : RealBlowUp.{0} ((𝓡 0).prod (𝓡 0)) I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ι :=
    { carrier := U
      blowDown := Subtype.val
      contMDiff_blowDown := contMDiff_subtype_val
      bijOn_blowDown := by
        refine ⟨fun b hb => hb, Subtype.val_injective.injOn, fun y hy => ?_⟩
        have hy' : y ∈ (U : Set _) := by rw [hι] at hy; exact hy
        exact ⟨⟨y, hy'⟩, hy, rfl⟩
      isLocalDiffeomorphAt := fun b _ => by
        let Φ : PartialDiffeomorph I₁ ((𝓡 0).prod (𝓡 0)) U _ ∞ :=
          { toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe ⟨b⟩).toPartialEquiv
            open_source := (U.openPartialHomeomorphSubtypeCoe ⟨b⟩).open_source
            open_target := (U.openPartialHomeomorphSubtypeCoe ⟨b⟩).open_target
            contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
            contMDiffOn_invFun := by
              rw [contMDiffOn_iff]
              exact ⟨(U.openPartialHomeomorphSubtypeCoe ⟨b⟩).continuousOn_symm,
                fun _ _ => contDiff_of_subsingleton.contDiffOn⟩ }
        exact ⟨Φ, mem_univ _, fun _ _ => rfl⟩
      isSmoothEmbedding := ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 0))
        fun p => IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const
          (ContinuousLinearEquiv.refl ℝ _) (chartAt _ p) (chartAt _ (N, N)) (mem_chart_source _ p)
          (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
          (IsManifold.chart_mem_maximalAtlas _) fun _ _ => @Subsingleton.elim _ hE _ _,
        .of_subsingleton _⟩
      boundary_eq := by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty,
          ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
        exact (eq_empty_of_forall_notMem hpre).symm
      sphereEquiv := @Homeomorph.empty _ _ _ _ ⟨fun b => hpre b.1 b.2⟩
        ⟨fun x => hQ _ _ hE x.2⟩
      blowDown_eq := fun b => absurd b.2 (hpre b.1)
      mfderiv_inward := fun b => absurd b.2 (hpre b.1)
      exists_polarCoordinates := fun b => absurd b.2 (hpre b.1) }
  let centreIncl : U → first.carrier := id
  have hsurj : ∀ x : first.carrier, x ∈ range centreIncl := fun x => ⟨x, rfl⟩
  have hFM : IsEmpty (FultonMacPherson 0 2) := by
    refine ⟨fun ⟨x, hp⟩ => ?_⟩
    have hempty : IsEmpty (SphereConfigurationSpace 0 2) :=
      ⟨fun c => absurd (c.2 (Subtype.ext (hS0 _ _ (c.1 0).2 (c.1 1).2)))
        (by decide : (0 : Fin 2) ≠ 1)⟩
    rw [range_eq_empty, closure_empty] at hp
    exact hp
  let _ : TopologicalSpace Empty := ⊥
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) Empty :=
    ChartedSpace.empty _ _
  let second : RealBlowUp.{0} I₁ I₁ I₁ centreIncl :=
    { carrier := Empty
      isManifold := IsManifold.empty ∞
      blowDown := Empty.elim
      contMDiff_blowDown := fun x => x.elim
      bijOn_blowDown := ⟨fun x => x.elim, fun x => x.elim, fun y hy => absurd (hsurj y) hy⟩
      isLocalDiffeomorphAt := fun b => b.elim
      isSmoothEmbedding := .id
      boundary_eq := Subsingleton.elim _ _
      sphereEquiv := @Homeomorph.empty _ _ _ _ ⟨fun b => b.1.elim⟩
        ⟨fun x => hQ _ _ hE x.2⟩
      blowDown_eq := fun b => b.1.elim
      mfderiv_inward := fun b => b.1.elim
      exists_polarCoordinates := fun b => b.1.elim }
  exact ⟨{ first := first
           centre := U
           centreIncl := centreIncl
           range_centreIncl := by
             rw [eq_univ_of_forall hsurj]
             symm
             rw [eq_univ_iff_forall]
             intro x
             exact subset_closure (hU x)
           finrank_eq := by simp
           contMDiff_centreIncl := contMDiff_id
           isEmbedding_centreIncl := IsEmbedding.id
           injective_mfderiv_centreIncl := fun p _ _ _ => @Subsingleton.elim _ hE _ _
           preimage_boundary := preimage_id
           transverse_boundary := fun p hp => by
             rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
             exact hp.elim
           second := second
           homeomorph := Homeomorph.empty
           position_homeomorph := fun b => b.elim }⟩

end SphereConfigurationSpace
