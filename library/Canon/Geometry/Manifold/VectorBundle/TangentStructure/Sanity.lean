import Canon.Geometry.Manifold.VectorBundle.TangentStructure
import Canon.Topology.VectorBundle.StringStructure.Sanity

open Bundle
open scoped Manifold ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The bundle of `p`-forms is a vector bundle with model fibre `E [⋀^Fin p]→L[ℝ] ℝ`.
Catalogue: ht-con-bundle-of-differential-p-forms. -/
theorem DifferentialFormBundle.vectorBundle [IsManifold I 1 M] (p : ℕ) :
    VectorBundle ℝ (E [⋀^Fin p]→L[ℝ] ℝ) (DifferentialFormBundle I M p) :=
  inferInstance

/-- The bundle of `0`-forms has fibre `ℝ` (`Trivial M ℝ x = ℝ`): evaluation on the empty tuple is
a linear isomorphism. Fibrewise only: this holds for every line bundle.
Catalogue: ht-con-bundle-of-differential-p-forms. -/
theorem DifferentialFormBundle.nonempty_zero_equiv (x : M) :
    Nonempty (DifferentialFormBundle I M 0 x ≃ₗ[ℝ] Trivial M ℝ x) :=
  ⟨{ toFun := fun α => α Fin.elim0
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun c => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c
     left_inv := fun α => by
       ext v
       exact congrArg α (Subsingleton.elim _ _)
     right_inv := fun _ => rfl }⟩

/-- The bundle of `0`-forms is the trivial line bundle `M × ℝ`, globally as a bundle. The
map `(x, α) ↦ (x, α ())`, evaluation on the empty tuple, is a trivialization over all of `M`,
linear on fibres.
Catalogue: ht-con-bundle-of-differential-p-forms. -/
theorem DifferentialFormBundle.exists_trivialization_zero [IsManifold I 1 M] :
    ∃ e : Trivialization ℝ (π (E [⋀^Fin 0]→L[ℝ] ℝ) (DifferentialFormBundle I M 0)),
      e.baseSet = Set.univ ∧
        ∀ x, IsLinearMap ℝ fun α : DifferentialFormBundle I M 0 x => (e ⟨x, α⟩).2 := by
  have hc : ∀ (x₀ x : M) (α : DifferentialFormBundle I M 0 x),
      ContinuousAlternatingMap.inCoordinates E ℝ x₀ x x₀ x α Fin.elim0 = α Fin.elim0 :=
    fun x₀ x α => by
      simp only [ContinuousAlternatingMap.inCoordinates,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
      rw [Subsingleton.elim (⇑((trivializationAt E (TangentSpace I) x₀).symmL ℝ x) ∘ Fin.elim0)
        Fin.elim0]
      simp only [Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  let h : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ) (DifferentialFormBundle I M 0) ≃ₜ M × ℝ :=
    { toFun := fun p => (p.proj, p.2 Fin.elim0)
      invFun := fun q => ⟨q.1, ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I q.1)
        (Fin 0) (q.2 : Trivial M ℝ q.1)⟩
      left_inv := fun ⟨x, α⟩ => by
        refine congrArg (TotalSpace.mk x) ?_
        ext v
        exact congrArg α (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine (FiberBundle.continuous_proj _ _).prodMk ?_
        refine continuous_iff_continuousAt.mpr fun p₀ => ?_
        let e := trivializationAt (E [⋀^Fin 0]→L[ℝ] ℝ) (DifferentialFormBundle I M 0) p₀.proj
        have he : ContinuousAt (fun p => (e p).2) p₀ := continuous_snd.continuousAt.comp
          (e.continuousAt FiberBundle.mem_trivializationAt_proj_source)
        have := ((continuous_eval_const (Fin.elim0 : Fin 0 → E)).continuousAt).comp he
        refine this.congr (Filter.Eventually.of_forall fun p => ?_)
        exact hc p₀.proj p.proj p.2
      continuous_invFun := by
        refine continuous_iff_continuousAt.mpr fun q₀ => ?_
        refine (continuousAt_continuousAlternatingMap_bundle _).mpr
          ⟨continuous_fst.continuousAt, ?_⟩
        have hk : ∀ q : M × ℝ, ContinuousAlternatingMap.inCoordinates E ℝ q₀.1 q.1 q₀.1 q.1
            (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I q.1) (Fin 0)
              (N := Trivial M ℝ q.1) q.2) = q.2 • ContinuousAlternatingMap.constOfIsEmpty ℝ E
                (Fin 0) (1 : ℝ) := fun q => by
          ext v
          obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
          rw [hc]
          simp only [ContinuousAlternatingMap.constOfIsEmpty_apply,
            ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_one]
        simp_rw [hk]
        exact (continuous_snd.smul continuous_const).continuousAt }
  exact ⟨{ toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
           baseSet := Set.univ
           open_baseSet := isOpen_univ
           source_eq := by
             simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
           target_eq := by
             simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
           proj_toFun := fun _ _ => rfl },
    rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The bundle of `1`-forms is the cotangent bundle: its fibre is `T_x*M = Hom(T_xM, ℝ)`.
Catalogue: ht-con-bundle-of-differential-p-forms. -/
theorem DifferentialFormBundle.nonempty_one_equiv (x : M) :
    Nonempty ((TangentSpace I x →L[ℝ] Trivial M ℝ x) ≃ DifferentialFormBundle I M 1 x) :=
  ⟨ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (Trivial M ℝ x) 0⟩

/-- On the line `ℝ` every `2`-form vanishes (`p > dim M`).
Catalogue: ht-con-bundle-of-differential-p-forms. -/
theorem DifferentialFormBundle.eq_zero_of_real_two (x : ℝ)
    (α : DifferentialFormBundle 𝓘(ℝ, ℝ) ℝ 2 x) : α = 0 := by
  ext
  exact (α.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)).trans
    (congrFun ContinuousAlternatingMap.coe_zero _).symm

/-- No real `f : ℝ → ℝ` linear has `f ∘ f = -1`. -/
theorem real_clm_comp_ne_neg_one (f : ℝ →L[ℝ] ℝ) : f (f 1) ≠ -1 := by
  intro h
  have h1 := f.map_smul (f 1) 1
  simp only [smul_eq_mul, mul_one] at h1
  linarith [mul_self_nonneg (f 1)]

/-- Non-instance: the line `ℝ` (odd dimension) has no almost complex structure of any class.
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.isEmpty_real (n : ℕ∞ω) :
    IsEmpty (AlmostComplexStructure 𝓘(ℝ, ℝ) ℝ n) :=
  ⟨fun s => real_clm_comp_ne_neg_one (s.J 0) (s.J_J 0 (1 : ℝ))⟩

/-- `ℂ` is almost complex: `J = ` multiplication by `i` on `T_zℂ = ℂ`, a smooth section.
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.nonempty_complex (n : ℕ∞ω) :
    Nonempty (AlmostComplexStructure 𝓘(ℝ, ℂ) ℂ n) :=
  ⟨{ J := fun _ => ContinuousLinearMap.mul ℝ ℂ Complex.I
     J_J := fun _ v => by
       show Complex.I * (Complex.I * @id ℂ v) = -(@id ℂ v)
       rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
     contMDiff := fun x => by
       refine (contMDiffAt_section x).2 ?_
       convert! contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ Complex.I)
       ext v
       simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
       rfl }⟩

end Manifold

namespace InnerProductSpace

/-- Every element of `Spin(1)` is central in `Cl(ℝ¹)` (`Spin(1) = {±1}`). -/
theorem spin_one_commute (x : spin (𝔼 1)) (y : CliffordAlgebra (negNormSq (𝔼 1))) :
    (x : (CliffordAlgebra (negNormSq (𝔼 1)))ˣ).val * y = y * (x : _ˣ).val := by
  obtain ⟨x, hx⟩ := x
  revert y
  refine Subgroup.closure_induction (p := fun x _ => ∀ y, x.val * y = y * x.val) ?_ ?_ ?_ ?_ hx
  · rintro x (h | ⟨u, v, -, -, h⟩) y
    · rw [h, neg_one_mul, mul_neg_one]
    · have e1 : ∀ w : 𝔼 1, w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := fun w => by
        ext i; fin_cases i; simp
      rw [h, e1 u, e1 v, map_smul, map_smul, smul_mul_smul_comm, CliffordAlgebra.ι_sq_scalar,
        smul_mul_assoc, mul_smul_comm, Algebra.commutes]
  · intro y; rw [Units.val_one, one_mul, mul_one]
  · intro x z _ _ hx hz y
    rw [Units.val_mul, mul_assoc, hz, ← mul_assoc, hx, mul_assoc]
  · intro x _ hx y
    calc (x⁻¹).val * y = (x⁻¹).val * (y * x.val) * (x⁻¹).val := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = (x⁻¹).val * (x.val * y) * (x⁻¹).val := by rw [← hx y]
      _ = y * (x⁻¹).val := by rw [← mul_assoc, Units.inv_mul, one_mul]

end InnerProductSpace

namespace Bundle

/-- The trivial bundle `B × ℝⁿ` has a spin structure (one chart, trivial cocycle): a framing
determines a spin structure, in its easiest instance.
Catalogue: ht-def-spin-structure. -/
theorem SpinStructure.nonempty_trivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    Nonempty (SpinStructure n (𝔼 n) (Trivial B (𝔼 n))) :=
  ⟨{ U := fun _ => Set.univ
     isOpen_U := fun _ => isOpen_univ
     mem_U := fun _ => Set.mem_univ _
     transition := fun _ _ _ => 1
     continuousOn_transition := fun _ _ => continuousOn_const
     transition_self := fun _ _ _ => rfl
     transition_comp := fun _ _ _ _ _ _ _ => mul_one 1
     frame := fun _ => Trivial.trivialization B (𝔼 n)
     U_subset := fun _ => Set.subset_univ _
     frame_linear := fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
     frame_compat := fun _ _ _ _ _ _ => by
       simp only [InnerProductSpace.spinAd_one, LinearMap.id_apply] }⟩

/-- In rank `1` a spin structure has no reflections among its changes of frame: the frames agree on
overlaps, since `Spin(1) = {±1}` covers `SO(1) = 1` (a spin structure determines an orientation).
Catalogue: ht-def-spin-structure. -/
theorem SpinStructure.frame_eq_of_rank_one {B : Type*} [TopologicalSpace B] {F : Type*}
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] (s : SpinStructure 1 F E) {a b y : B} (ha : y ∈ s.U a)
    (hb : y ∈ s.U b) (v : E y) : (s.frame b ⟨y, v⟩).2 = (s.frame a ⟨y, v⟩).2 := by
  rw [s.frame_compat a b y ha hb v, InnerProductSpace.spinAd_eq_id_of_commute _
    (fun w => InnerProductSpace.spin_one_commute _ _), LinearMap.id_apply]

end Bundle

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]

/-- A parallelizable `n`-manifold is spin (a framing of `TM` determines a spin structure).
Catalogue: ht-def-spin-manifold. -/
theorem isSpin_of_isParallelizable (I : ModelWithCorners ℝ (𝔼 n) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (h : IsParallelizable I M) :
    IsSpin I M := by
  obtain ⟨e, he, hl⟩ := h
  unfold IsSpin
  rw [finrank_euclideanSpace_fin]
  exact ⟨{ U := fun _ => Set.univ
           isOpen_U := fun _ => isOpen_univ
           mem_U := fun _ => Set.mem_univ _
           transition := fun _ _ _ => 1
           continuousOn_transition := fun _ _ => continuousOn_const
           transition_self := fun _ _ _ => rfl
           transition_comp := fun _ _ _ _ _ _ _ => mul_one 1
           frame := fun _ => e
           U_subset := fun _ => by rw [he]
           frame_linear := fun _ y _ => hl.linear y (by rw [he]; exact Set.mem_univ y)
           frame_compat := fun _ _ _ _ _ _ => by
             simp only [InnerProductSpace.spinAd_one, LinearMap.id_apply] }⟩

/-- Degenerate case: the empty manifold is spin, whatever its model.
Catalogue: ht-def-spin-manifold. -/
theorem isSpin_of_isEmpty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsEmpty M] : IsSpin I M :=
  ⟨{ U := isEmptyElim
     isOpen_U := isEmptyElim
     mem_U := isEmptyElim
     transition := isEmptyElim
     continuousOn_transition := isEmptyElim
     transition_self := isEmptyElim
     transition_comp := isEmptyElim
     frame := isEmptyElim
     U_subset := isEmptyElim
     frame_linear := isEmptyElim
     frame_compat := isEmptyElim }⟩

end Manifold

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the identity the invariant framing is the chosen identification `φ : T_eG ≅ F`.
Catalogue: ht-con-lie-group-invariant-framing. -/
theorem invariantFraming_one [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (φ : GroupLieAlgebra I G ≃L[ℝ] F) (v : GroupLieAlgebra I G) :
    (invariantFraming φ).1 ⟨1, v⟩ = (1, φ v) := by
  have h1 : (fun h : G => (1 : G)⁻¹ * h) = id := funext fun h => by rw [inv_one, one_mul]; rfl
  show ((1 : G), φ (mfderiv I I (fun h : G => (1 : G)⁻¹ * h) 1 v)) = (1, φ v)
  rw [h1, mfderiv_id]
  rfl

/-- The invariant framing is left invariant: `D(L_g)_h v ∈ T_{gh}G` and `v ∈ T_hG` have the same
coordinates.
Catalogue: ht-con-lie-group-invariant-framing. -/
theorem invariantFraming_mfderiv_mul_left [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (φ : GroupLieAlgebra I G ≃L[ℝ] F) (g h : G) (v : TangentSpace I h) :
    ((invariantFraming φ).1 ⟨g * h, mfderiv I I (g * ·) h v⟩).2 =
      ((invariantFraming φ).1 ⟨h, v⟩).2 := by
  show φ (mfderiv I I (fun x => (g * h)⁻¹ * x) (g * h) (mfderiv I I (g * ·) h v)) =
    φ (mfderiv I I (fun x => h⁻¹ * x) h v)
  have key : mfderiv I I ((fun x => (g * h)⁻¹ * x) ∘ fun x => g * x) h v =
      mfderiv I I (fun x => (g * h)⁻¹ * x) (g * h) (mfderiv I I (fun x => g * x) h v) :=
    mfderiv_comp_apply h ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)) v
  have hfun : ((fun x => (g * h)⁻¹ * x) ∘ fun x => g * x) = fun x => h⁻¹ * x := by
    funext x
    simp only [Function.comp_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [← key, hfun]

end LieGroup

namespace Bundle

/-- Test (the source's description): `S(TS²)`, read in `ℝ³ × ℝ³` by `(x, v) ↦ (x, v)`, is
`{(P, v) | ‖P‖ = 1, ‖v‖ = 1, P · v = 0}`.
Catalogue: ht-def-sphere-bundle-of-a-vector-bundle. -/
theorem unitSphereTangent_two_image :
    (fun p : TotalSpace (𝔼 2) (SphereTangent 2) =>
      (((p.proj : 𝕊 2) : 𝔼 3), Subtype.val (p.2 : sphereTangentSpace 2 p.proj))) ''
        unitSphereTangent 2 =
      {q : 𝔼 3 × 𝔼 3 | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ inner ℝ q.1 q.2 = 0} := by
  ext ⟨P, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.mp p.proj.2, hp,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (Subtype.property (p.2 : sphereTangentSpace 2 p.proj))⟩
  · rintro ⟨hP, hv, hPv⟩
    exact ⟨⟨⟨P, mem_sphere_zero_iff_norm.mpr hP⟩,
      (⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hPv⟩ :
        sphereTangentSpace 2 ⟨P, mem_sphere_zero_iff_norm.mpr hP⟩)⟩, hv, rfl, rfl⟩

/-- Degenerate case: `TS⁰` is the zero bundle over `S⁰ = {±1}`, so `S(TS⁰)` is empty.
Catalogue: ht-def-sphere-bundle-of-a-vector-bundle. -/
theorem unitSphereTangent_zero : unitSphereTangent 0 = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  change ‖Subtype.val (p.2 : sphereTangentSpace 0 p.proj)‖ = 1 at hp
  have hx : ‖(p.proj : 𝔼 1)‖ = 1 := mem_sphere_zero_iff_norm.mp p.proj.2
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Subtype.property (p.2 : sphereTangentSpace 0 p.proj))
  simp only [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, RCLike.inner_apply, conj_trivial]
    at hx hv hp
  rcases mul_eq_zero.mp hv with h | h <;> simp [h] at hx hp

end Bundle

namespace Manifold

/-- Standard example: the smooth almost complex structure of the line `ℂ`, `J_z = ` multiplication
by `i` on `T_zℂ = ℂ` (the standard complex structure of `ℂⁿ` at `n = 1`, a smooth section).
Catalogue: ht-def-almost-complex-manifold. -/
def AlmostComplexStructure.complexLine : AlmostComplexStructure 𝓘(ℝ, ℂ) ℂ ∞ where
  J _ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  J_J _ v := by
    show Complex.I * (Complex.I * @id ℂ v) = -(@id ℂ v)
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  contMDiff x := by
    refine (contMDiffAt_section x).2 ?_
    convert! contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ Complex.I)
    ext v
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    rfl

end Manifold

namespace Bundle

/-- Standard example: the spin structure of `ℝ³` — the tangent bundle `Tℝ³`, a `3`-plane
bundle, framed by its single chart `Tℝ³ ≅ ℝ³ × ℝ³`, with the trivial `Spin(3)`-cocycle.
Catalogue: ht-def-spin-structure. -/
def SpinStructure.euclideanThree :
    SpinStructure 3 (𝔼 3) (TangentSpace 𝓘(ℝ, 𝔼 3) : 𝔼 3 → Type) where
  U _ := Set.univ
  isOpen_U _ := isOpen_univ
  mem_U _ := Set.mem_univ _
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuousOn_const
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ := mul_one 1
  frame _ := trivializationAt (𝔼 3) (TangentSpace 𝓘(ℝ, 𝔼 3)) 0
  U_subset _ := by simp [chartAt_self_eq]
  frame_linear _ y _ := (trivializationAt (𝔼 3) (TangentSpace 𝓘(ℝ, 𝔼 3)) 0).linear ℝ
    (by simp [chartAt_self_eq])
  frame_compat _ _ _ _ _ _ := by
    simp only [InnerProductSpace.spinAd_one, LinearMap.id_apply]

/-- A point of `S¹ ⊆ ℂ` with imaginary part `0` is `1` or `-1`.
Catalogue: ht-def-spin-structure. -/
theorem _root_.Circle.eq_one_or_eq_neg_one_of_im_eq_zero {y : Circle} (h : (y : ℂ).im = 0) :
    y = 1 ∨ y = -1 := by
  have hn := Circle.normSq_coe y
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.mp hn with h1 | h1
  · exact Or.inl (Circle.ext (Complex.ext h1 h))
  · refine Or.inr (Circle.ext (Complex.ext ?_ ?_))
    · rw [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]; exact h1
    · rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]; exact h

/-- The sign `S¹ → Spin(1) = {±1}` of the two arcs, `1` where `Im y > 0` and `-1`
elsewhere (the transition of `circleTwisted` on the overlap of its two charts).
Catalogue: ht-def-spin-structure. -/
def SpinStructure.circleSign (y : Circle) : InnerProductSpace.spin (𝔼 1) :=
  if 0 < (y : ℂ).im then 1 else
    ⟨-1, Subgroup.subset_closure (Or.inl (by rw [Units.val_neg, Units.val_one]))⟩

/-- `circleSign y` squares to `1`.
Catalogue: ht-def-spin-structure. -/
theorem SpinStructure.circleSign_mul_self (y : Circle) : circleSign y * circleSign y = 1 := by
  unfold circleSign
  split_ifs
  · exact mul_one 1
  · exact Subtype.ext (Units.ext (by
      simp only [Subgroup.coe_mul, Units.val_one, mul_neg, mul_one, neg_neg,
        OneMemClass.coe_one]))

/-- `circleSign` is continuous on `S¹ ∖ {±1}`, the union of the two open arcs.
Catalogue: ht-def-spin-structure. -/
theorem SpinStructure.continuousOn_circleSign :
    ContinuousOn circleSign ({y : Circle | y ≠ 1} ∩ {y | y ≠ -1}) := by
  refine ContinuousOn.if ?_ continuousOn_const continuousOn_const
  rintro y ⟨⟨h1, h2⟩, hy⟩
  have h0 : (y : ℂ).im = 0 := frontier_lt_subset_eq continuous_const
    (Complex.continuous_im.comp continuous_subtype_val) hy |>.symm
  rcases Circle.eq_one_or_eq_neg_one_of_im_eq_zero h0 with h | h
  · exact absurd h h1
  · exact absurd h h2

open scoped Classical in
/-- Standard example: a spin structure on the trivial line bundle `S¹ × ℝ` whose transitions are
not all `1`. Two charts: `U₋ = S¹ ∖ {1}` for the index `a = -1` and `U₊ = S¹ ∖ {-1}` for every
other index, each with the standard frame. On `U₊ ∩ U₋`, the two open arcs, the transition between
the charts is `1` on the upper arc and `-1 ∈ Spin(1)` on the lower arc. The principal
`Spin(1) = {±1}`-bundle it presents is the connected double cover of `S¹`, so the cocycle is not a
coboundary. The frames agree on overlaps, as they must: `spinAd (±1) = 1`.
Catalogue: ht-def-spin-structure. -/
def SpinStructure.circleTwisted : SpinStructure 1 (𝔼 1) (Trivial Circle (𝔼 1)) where
  U a := if a = -1 then {y | y ≠ 1} else {y | y ≠ -1}
  isOpen_U a := by split_ifs <;> exact isOpen_ne
  mem_U a := by
    split_ifs with h
    · rw [h]; exact Circle.neg_ne_self 1
    · exact h
  transition a b y := if (a = -1 ↔ b = -1) then 1 else circleSign y
  continuousOn_transition a b := by
    by_cases ha : a = -1 <;> by_cases hb : b = -1 <;>
      simp only [ha, hb, iff_self, if_true, if_false, true_iff, iff_true, continuousOn_const]
    · exact continuousOn_circleSign
    · exact continuousOn_circleSign.mono (Set.inter_comm _ _).subset
  transition_self a y _ := by simp only [iff_self, if_true]
  transition_comp a b c y _ _ _ := by
    by_cases ha : a = -1 <;> by_cases hb : b = -1 <;> by_cases hc : c = -1 <;>
      simp only [ha, hb, hc, iff_self, if_true, if_false, true_iff, iff_true, mul_one, one_mul,
        circleSign_mul_self]
  frame _ := Trivial.trivialization Circle (𝔼 1)
  U_subset _ := Set.subset_univ _
  frame_linear _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  frame_compat _ _ _ _ _ _ := by
    rw [InnerProductSpace.spinAd_eq_id_of_commute _
      (fun w => InnerProductSpace.spin_one_commute _ _), LinearMap.id_apply]

/-- A spin structure can use `-1 ∈ Spin(n)`: the transition of `circleTwisted` from the chart `U₊`
to the chart `U₋` is `-1` at the point `-i` of the lower arc.
Catalogue: ht-def-spin-structure. -/
theorem SpinStructure.circleTwisted_transition_neg_one :
    ∃ y ∈ circleTwisted.U 1 ∩ circleTwisted.U (-1),
      (circleTwisted.transition 1 (-1) y).1.val = -1 := by
  have him : (Circle.exp (-(Real.pi / 2)) : ℂ).im = -1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
  have hne : ∀ c : Circle, (c : ℂ).im = 0 → Circle.exp (-(Real.pi / 2)) ≠ c := fun c hc h => by
    rw [h, hc] at him
    norm_num at him
  have h1 : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  refine ⟨Circle.exp (-(Real.pi / 2)), ⟨?_, ?_⟩, ?_⟩
  · simp only [circleTwisted, h1, if_false]
    exact hne (-1) (by rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im,
      neg_zero])
  · simp only [circleTwisted, if_true]
    exact hne 1 (by rw [Circle.coe_one, Complex.one_im])
  · simp only [circleTwisted, h1, iff_true, if_false, circleSign, him]
    norm_num

end Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- An almost complex structure of class `n` is one of every lower class `m ≤ n`; in particular a
smooth one (`n = ∞`) gives May's topological one (`n = 0`).
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.nonempty_of_le [IsManifold I 1 M] {m n : ℕ∞ω} (h : m ≤ n)
    (hn : Nonempty (AlmostComplexStructure I M n)) : Nonempty (AlmostComplexStructure I M m) :=
  let s := hn.some
  ⟨{ J := s.J, J_J := s.J_J, contMDiff := s.contMDiff.of_le h }⟩

/-- A nonempty manifold with an almost complex structure of any class has even dimension:
`det(J_x)² = det(-1) = (-1)^{dim M}` (for an infinite-dimensional model `finrank ℝ E = 0`).
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.even_finrank [IsManifold I 1 M] [Nonempty M] {n : ℕ∞ω}
    (s : AlmostComplexStructure I M n) : Even (Module.finrank ℝ E) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  change Even (Module.finrank ℝ (TangentSpace I x))
  let f : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (s.J x).toLinearMap
  have hff : f ∘ₗ f = (-1 : ℝ) • LinearMap.id := by
    ext v
    simp only [f, LinearMap.comp_apply, neg_one_smul]
    exact s.J_J x v
  have hdet := congrArg LinearMap.det hff
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (LinearMap.det f)]

/-- Non-instance: `ℝ³` (odd dimension) has no almost complex structure of any class.
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.isEmpty_euclideanThree (n : ℕ∞ω) :
    IsEmpty (AlmostComplexStructure 𝓘(ℝ, 𝔼 3) (𝔼 3) n) :=
  ⟨fun s => by
    have h := s.even_finrank
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by decide)⟩

/-- Degenerate case: the empty manifold carries exactly one almost complex structure of each class.
Catalogue: ht-def-almost-complex-manifold. -/
theorem AlmostComplexStructure.nonempty_subsingleton_of_isEmpty [IsManifold I 1 M] [IsEmpty M]
    (n : ℕ∞ω) : Nonempty (AlmostComplexStructure I M n) ∧
      Subsingleton (AlmostComplexStructure I M n) :=
  ⟨⟨{ J := isEmptyElim, J_J := isEmptyElim, contMDiff := isEmptyElim }⟩,
    ⟨fun s t => by
      cases s
      cases t
      congr
      funext x
      exact isEmptyElim x⟩⟩

/-- Junk value: over an infinite-dimensional model `finrank ℝ E = 0`, and no nonempty manifold is
spin (a `Spin(0)`-frame would carry the fibre `E ≠ 0` injectively into `ℝ⁰`).
Catalogue: ht-def-spin-manifold. -/
theorem not_isSpin_of_not_finiteDimensional [IsManifold I 1 M] [Nonempty M]
    (h : ¬ FiniteDimensional ℝ E) : ¬ IsSpin I M := by
  rintro ⟨s⟩
  rw [Module.finrank_of_not_finite h] at s
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx : x ∈ (s.frame x).baseSet := s.U_subset x (s.mem_U x)
  have hE : Subsingleton E := ⟨fun v w => by
    have hv : (⟨x, v⟩ : TotalSpace E (TangentSpace I : M → Type _)) ∈ (s.frame x).source :=
      (s.frame x).mem_source.mpr hx
    have hw : (⟨x, w⟩ : TotalSpace E (TangentSpace I : M → Type _)) ∈ (s.frame x).source :=
      (s.frame x).mem_source.mpr hx
    have heq := (s.frame x).injOn hv hw (Prod.ext
      (((s.frame x).coe_fst hv).trans ((s.frame x).coe_fst hw).symm) (Subsingleton.elim _ _))
    exact TotalSpace.mk_inj.mp heq⟩
  exact h inferInstance

/-- Junk value at a closed model: the Banach space `ℓ^∞ = ℕ →ᵇ ℝ` of bounded sequences has
`finrank = 0`; as a manifold over itself it is parallelizable and not spin.
Catalogue: ht-def-spin-manifold. -/
theorem not_isSpin_boundedContinuousFunction :
    Module.finrank ℝ (BoundedContinuousFunction ℕ ℝ) = 0 ∧
      IsParallelizable 𝓘(ℝ, BoundedContinuousFunction ℕ ℝ) (BoundedContinuousFunction ℕ ℝ) ∧
        ¬ IsSpin 𝓘(ℝ, BoundedContinuousFunction ℕ ℝ) (BoundedContinuousFunction ℕ ℝ) := by
  let v : ℕ → BoundedContinuousFunction ℕ ℝ := fun j => BoundedContinuousFunction.mkOfDiscrete
    (fun k : ℕ => if k = j then (1 : ℝ) else 0) 1 fun x y => by
      split_ifs <;> norm_num
  have hv1 : ∀ j k, v j k = if k = j then 1 else 0 := fun _ _ => rfl
  have hv : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (BoundedContinuousFunction.evalCLM ℝ i) hg
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at h
    · change g i • v i i = 0 at h
      rwa [hv1, if_pos rfl, smul_eq_mul, mul_one] at h
    · intro j _ hj
      change g j • v j i = 0
      rw [hv1, if_neg hj.symm, smul_zero]
  have hinf : ¬ FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ) := fun h =>
    Module.Finite.not_linearIndependent_of_infinite v hv
  refine ⟨Module.finrank_of_not_finite hinf, ?_,
    not_isSpin_of_not_finiteDimensional _ _ hinf⟩
  exact ⟨trivializationAt (BoundedContinuousFunction ℕ ℝ)
    (TangentSpace 𝓘(ℝ, BoundedContinuousFunction ℕ ℝ)) 0,
    by rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
      OpenPartialHomeomorph.refl_source], inferInstance⟩

end Manifold
