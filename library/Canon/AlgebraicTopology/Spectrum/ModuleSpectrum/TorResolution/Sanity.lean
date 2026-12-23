import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.TorResolution
import Canon.HT.Witnesses.Algebra.Homology.ProjectiveResolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Polynomial.Quotient

universe v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Limits TensorProduct

attribute [local instance 2000] TensorProduct.instModule

noncomputable section

namespace TorResolutionSanity

/-- The ideal `(1, 0)ℤ × ℤ` is not a free `ℤ × ℤ`-module: `(0, 1)` kills it. -/
theorem not_free_ideal : ¬ Module.Free (ℤ × ℤ) (Ideal.span {((1 : ℤ), (0 : ℤ))}) := by
  intro hfree
  have he : (⟨(1, 0), Ideal.subset_span (Set.mem_singleton _)⟩ :
      Ideal.span {((1 : ℤ), (0 : ℤ))}) ≠ 0 := fun h0 => by
    have := congrArg (fun z : Ideal.span {((1 : ℤ), (0 : ℤ))} => (z : ℤ × ℤ).1) h0
    simp at this
  have : Nontrivial (Ideal.span {((1 : ℤ), (0 : ℤ))}) := ⟨⟨_, 0, he⟩⟩
  let b := Module.Free.chooseBasis (ℤ × ℤ) (Ideal.span {((1 : ℤ), (0 : ℤ))})
  let i : Module.Free.ChooseBasisIndex (ℤ × ℤ) (Ideal.span {((1 : ℤ), (0 : ℤ))}) :=
    Classical.arbitrary _
  have hb : ((0 : ℤ), (1 : ℤ)) • b i = 0 := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (b i).2
    apply Subtype.ext
    rw [Submodule.coe_smul, ← ha]
    ext <;> simp
  have h1 := congrArg (fun z => b.repr z i) hb
  simp at h1

/-- The trivial grading of `ℤ`: everything in degree `0`. -/
def trivialGrading : ℤ → AddSubgroup ℤ := fun m => if m = 0 then ⊤ else ⊥

/-- The grading of an abelian group concentrated in degree `0`. -/
def degZero (X : Type*) [AddCommGroup X] : ℤ → AddSubgroup X := fun m => if m = 0 then ⊤ else ⊥

/-- Every additive map preserves the gradings concentrated in degree `0`. -/
theorem map_mem_degZero {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) {k : ℤ}
    {x : X} (hx : x ∈ degZero X k) : f x ∈ degZero Y k := by
  by_cases hk : k = 0
  · simp only [degZero, hk, if_true, AddSubgroup.mem_top]
  · simp only [degZero, hk, if_false, AddSubgroup.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- The balancing relation `(m·r) ⊗ n = m ⊗ (r·n)` holds in `M ⊗_R N`. -/
theorem mk_op_smul_tmul {R : Type u} [Ring R] (M N : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] (r : R) (m : M) (n : N) :
    (Submodule.Quotient.mk ((MulOpposite.op r • m) ⊗ₜ n) :
      ModuleCat.BalancedTensor (A := R) (B := ℤ) M N) = Submodule.Quotient.mk (m ⊗ₜ (r • n)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨m, r, n, rfl⟩)

/-- If `m · r = 0` then `m ⊗ r·n = 0` in `M ⊗_R N`. -/
theorem mk_tmul_smul_eq_zero {R : Type u} [Ring R] (M N : Type u) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N] (r : R) (m : M) (n : N)
    (hm : MulOpposite.op r • m = 0) :
    (Submodule.Quotient.mk (m ⊗ₜ (r • n)) : ModuleCat.BalancedTensor (A := R) (B := ℤ) M N) =
      0 := by
  rw [← mk_op_smul_tmul, hm, zero_tmul, Submodule.Quotient.mk_zero]

/-- Right exactness of `M ⊗_R - = ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M`: it carries
an exact `X₁ → X₀ → X → 0` to an exact `M ⊗_R X₁ → M ⊗_R X₀ → M ⊗_R X → 0`. -/
theorem balancedTensorLeft_exact {R : Type u} [Ring R] (M : Type u) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {X₁ X₀ X : ModuleCat.{u} R} (f : X₁ ⟶ X₀) (g : X₀ ⟶ X)
    (hex : ∀ x, g.hom x = 0 → ∃ y, f.hom y = x) (hfg : f ≫ g = 0)
    (hg : Function.Surjective g.hom) :
    (∀ z, ((ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M).map g).hom z = 0 →
      ∃ w, ((ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M).map f).hom w = z) ∧
    Function.Surjective ((ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M).map g).hom := by
  let f' := f.hom.toAddMonoidHom.toIntLinearMap
  let g' := g.hom.toAddMonoidHom.toIntLinearMap
  have hmap : ∀ {Y Y' : ModuleCat.{u} R} (h : Y ⟶ Y') (t : M ⊗[ℤ] Y),
      ((ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M).map h).hom (Submodule.Quotient.mk t) =
        Submodule.Quotient.mk (h.hom.toAddMonoidHom.toIntLinearMap.lTensor M t) := by
    intro Y Y' h t
    exact congrArg Submodule.Quotient.mk
      (congrFun (AlgebraTensorModule.coe_lTensor (A := ℤ) (M := M)
        h.hom.toAddMonoidHom.toIntLinearMap) t)
  have hg' : Function.Surjective g' := hg
  have hsurj := LinearMap.lTensor_surjective M hg'
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [hmap] at hz
    have hz' : g'.lTensor M t ∈ ModuleCat.balancingRelations (A := R) (B := ℤ) M X :=
      (Submodule.Quotient.mk_eq_zero _).1 hz
    have hlift : ∀ s ∈ ModuleCat.balancingRelations (A := R) (B := ℤ) M X,
        ∃ b ∈ ModuleCat.balancingRelations (A := R) (B := ℤ) M X₀, g'.lTensor M b = s := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨v, a, m, rfl⟩ := hs
        obtain ⟨p, rfl⟩ := hg m
        refine ⟨(MulOpposite.op a • v) ⊗ₜ p - v ⊗ₜ (a • p),
          Submodule.subset_span ⟨v, a, p, rfl⟩, ?_⟩
        rw [map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        change _ - v ⊗ₜ g.hom (a • p) = _
        rw [map_smul]
        rfl
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add s₁ s₂ _ _ h₁ h₂ =>
        obtain ⟨b₁, hb₁, rfl⟩ := h₁
        obtain ⟨b₂, hb₂, rfl⟩ := h₂
        exact ⟨b₁ + b₂, add_mem hb₁ hb₂, map_add _ _ _⟩
      | smul c s _ h =>
        obtain ⟨b, hb, rfl⟩ := h
        exact ⟨c • b, Submodule.smul_mem _ c hb, map_zsmul _ _ _⟩
    obtain ⟨b, hb, hbt⟩ := hlift _ hz'
    have hex' : Function.Exact f' g' := fun x => ⟨fun hx => hex x hx, by
      rintro ⟨y, rfl⟩
      exact congrArg (fun φ => φ.hom y) hfg⟩
    obtain ⟨w, hw⟩ := ((lTensor_exact M hex' hg') (t - b)).1 (by rw [map_sub, hbt, sub_self])
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [hmap]
    change Submodule.Quotient.mk (f'.lTensor M w) = _
    rw [hw, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).2 hb, sub_zero]
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨t', rfl⟩ := hsurj t
    exact ⟨Submodule.Quotient.mk t', hmap g t'⟩

variable {R : Type u} [Ring R]

/-- The resolution `0 → N → N → 0` of a free module `N`, with `P₀ = N`. -/
def trivialResolution (N : ModuleCat.{u} R) [Module.Free R N] : ModuleCat.FreeResolution N :=
  haveI := ModuleCat.projective_of_free (Module.Free.chooseBasis R N)
  { ProjectiveResolution.self N with
    free := fun n => by
      rcases n with _ | n
      · exact Module.Free.of_equiv
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).symm.toLinearEquiv
      · have : Subsingleton ((ProjectiveResolution.self N).complex.X (n + 1)) :=
          ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
            (c := ComplexShape.down ℕ) (j := 0) (A := N) (i := n + 1) (hi := by omega))
        infer_instance }

/-- Every free module `N` has the free resolution `0 → N → N → 0`,
read through the imported `ModuleCat.FreeResolution`. -/
theorem freeResolution_of_free (N : ModuleCat.{u} R) [Module.Free R N] :
    Nonempty (ModuleCat.FreeResolution N) ∧ Module.Free R ((trivialResolution N).complex.X 0) :=
  ⟨⟨trivialResolution N⟩, (trivialResolution N).free 0⟩

/-- The projective, non-free ideal `(1, 0)ℤ × ℤ` is not in `freeModules`. -/
theorem not_freeModules_ideal :
    ¬ ModuleCat.freeModules (ℤ × ℤ) (ModuleCat.of (ℤ × ℤ) (Ideal.span {((1 : ℤ), (0 : ℤ))})) :=
  not_free_ideal

/-- `L_nF` agrees with Mathlib's `Functor.leftDerived` when `F` is the restriction of an additive
functor `G` on all modules. -/
theorem leftDerivedObj_iso_leftDerived {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (G : ModuleCat.{u} R ⥤ A) [G.Additive] {N : ModuleCat.{u} R} (P : ModuleCat.FreeResolution N)
    (n : ℕ) : Nonempty (P.leftDerivedObj ((ModuleCat.freeModules R).ι ⋙ G) n ≅
      (G.leftDerived n).obj N) :=
  ⟨(P.isoLeftDerivedObj G n).symm⟩

/-- Test (exact `F`): for the inclusion of free modules, `L_0F(N) ≅ N` on every free
resolution. -/
theorem leftDerivedObj_ι_zero {N : ModuleCat.{u} R} (P : ModuleCat.FreeResolution N) :
    Nonempty (P.leftDerivedObj (ModuleCat.freeModules R).ι 0 ≅ N) :=
  ⟨(leftDerivedObj_iso_leftDerived (𝟭 _) P 0).some ≪≫ (Functor.leftDerivedZeroIsoSelf (𝟭 _)).app N⟩

/-- Degenerate: on the trivial resolution of a free module, `L_{n+1}F(N) = 0`. -/
theorem leftDerivedObj_trivial_succ {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (N : ModuleCat.{u} R) [Module.Free R N] (F : (ModuleCat.freeModules R).FullSubcategory ⥤ A)
    [F.Additive] (n : ℕ) : IsZero ((trivialResolution N).leftDerivedObj F (n + 1)) := by
  have hX : IsZero ((trivialResolution N).complex.X (n + 1)) :=
    HomologicalComplex.isZero_single_obj_X (c := ComplexShape.down ℕ) (j := 0) (A := N)
      (i := n + 1) (hi := by omega)
  have hZ : IsZero ((trivialResolution N).freeComplex.X (n + 1)) :=
    (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 hX))
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero hZ))

/-- On the trivial resolution, `L_0F(N) ≅ F(P₀)`. -/
def trivialLeftDerivedZeroIso {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (N : ModuleCat.{u} R) [Module.Free R N] (F : (ModuleCat.freeModules R).FullSubcategory ⥤ A)
    [F.Additive] :
    (trivialResolution N).leftDerivedObj F 0 ≅ F.obj ((trivialResolution N).freeComplex.X 0) :=
  (HomologicalComplex.isoHomologyπ _ 1 0 (by simp) (F.map_zero _ _)).symm ≪≫
    HomologicalComplex.iCyclesIso _ 0 0 (by simp) (HomologicalComplex.shape _ _ _ (by simp))

/-- The unit isomorphism `R ⊗_R X ≃ X`, `s ⊗ x ↦ s • x`. -/
def unitEquiv (X : Type u) [AddCommGroup X] [Module R X] :
    ModuleCat.BalancedTensor (A := R) (B := ℤ) R X ≃ₗ[ℤ] X :=
  LinearEquiv.ofLinearMap
    (f := (ModuleCat.balancingRelations (A := R) (B := ℤ) R X).liftQ
      (TensorProduct.lift (LinearMap.mk₂ ℤ
      (fun (s : R) (x : X) => s • x) add_smul (fun c s x => smul_assoc c s x) smul_add
      (fun c s x => smul_comm s c x)))
      (Submodule.span_le.2 (by
        rintro _ ⟨r, m, n, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, op_smul_eq_mul, mul_smul, sub_self])))
    (g := (ModuleCat.balancingRelations (A := R) (B := ℤ) R X).mkQ ∘ₗ TensorProduct.mk ℤ R X 1)
    (LinearMap.ext fun x => by change (1 : R) • x = x; exact one_smul R x)
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun s x => by
      change Submodule.Quotient.mk ((1 : R) ⊗ₜ (s • x)) = Submodule.Quotient.mk (s ⊗ₜ x)
      rw [← mk_op_smul_tmul, op_smul_eq_mul, one_mul]))

/-- The right unit isomorphism `M ⊗_R R ≃ M`, `m ⊗ s ↦ m · s`. -/
def rightUnitEquiv (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    ModuleCat.BalancedTensor (A := R) (B := ℤ) M R ≃ₗ[ℤ] M :=
  LinearEquiv.ofLinearMap
    (f := (ModuleCat.balancingRelations (A := R) (B := ℤ) M R).liftQ
      (TensorProduct.lift (LinearMap.mk₂ ℤ
      (fun (m : M) (s : R) => MulOpposite.op s • m) (fun m₁ m₂ s => smul_add _ m₁ m₂)
      (fun c m s => smul_comm _ c m)
      (fun m s₁ s₂ => by rw [MulOpposite.op_add, add_smul])
      (fun c m s => by rw [MulOpposite.op_smul, smul_assoc])))
      (Submodule.span_le.2 (by
        rintro _ ⟨m, r, s, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, smul_eq_mul, MulOpposite.op_mul, mul_smul, sub_self])))
    (g := (ModuleCat.balancingRelations (A := R) (B := ℤ) M R).mkQ ∘ₗ
      (TensorProduct.mk ℤ M R).flip 1)
    (LinearMap.ext fun m => by
      change MulOpposite.op (1 : R) • m = m
      exact one_smul _ m)
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun m s => by
      change Submodule.Quotient.mk ((MulOpposite.op s • m) ⊗ₜ (1 : R)) =
        Submodule.Quotient.mk (m ⊗ₜ s)
      rw [mk_op_smul_tmul, smul_eq_mul, mul_one]))

/-- `Tor^R_0(M, N) ≅ M ⊗_R N`, in full generality: for every right `R`-module `M` and
every free resolution `P` of a left `R`-module `N`, `H₀(M ⊗_R P) ≅ M ⊗_R N`, by right exactness
of `M ⊗_R -` on `P₁ → P₀ → N → 0`. -/
theorem tor_zero_iso (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] {N : ModuleCat.{u} R}
    (P : ModuleCat.FreeResolution N) :
    Nonempty (P.tor M 0 ≅ (ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M).obj N) := by
  let F := ModuleCat.balancedTensorLeft (A := R) (B := ℤ) M
  let K := ((ModuleCat.freeModules R).ι ⋙ F).mapHomologicalComplex _ |>.obj P.freeComplex
  let ε : P.complex.X 0 ⟶ N :=
    P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom
  have hdε : P.complex.d 1 0 ≫ ε = 0 := by
    simp only [ε, ← Category.assoc, P.complex_d_comp_π_f_zero, Limits.zero_comp]
  have hex : ∀ x, ε.hom x = 0 → ∃ y, (P.complex.d 1 0).hom y = x := by
    intro x hx
    have hx' : (P.π.f 0).hom x = 0 :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv.injective
        (by rw [map_zero]; exact hx)
    exact (ShortComplex.moduleCat_exact_iff _).1 P.exact₀ x hx'
  have hε : Function.Surjective ε.hom := by
    have h1 := (ModuleCat.epi_iff_surjective (P.π.f 0)).1 inferInstance
    exact
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv.surjective.comp h1
  obtain ⟨hFex, hFε⟩ := balancedTensorLeft_exact M _ ε hex hdε hε
  have hKε : K.d 1 0 ≫ F.map ε = 0 := by
    change F.map (P.complex.d 1 0) ≫ F.map ε = 0
    rw [← F.map_comp, hdε, F.map_zero]
  let S := ShortComplex.mk (K.d 1 0) (F.map ε) hKε
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff _).2 hFex
  have : Epi S.g := (ModuleCat.epi_iff_surjective _).2 hFε
  exact ⟨ChainComplex.isoHomologyι₀ K ≪≫
    IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp)) hS.gIsCokernel⟩

/-- `Tor^R_0(M, N) ≅ M ⊗_R N` at `M = R`: `Tor^R_0(R, N) ≅ N` on the trivial resolution of
a free module `N`. -/
theorem tor_trivial_zero (N : ModuleCat.{u} R) [Module.Free R N] :
    Nonempty ((trivialResolution N).tor R 0 ≅ ModuleCat.of ℤ N) :=
  ⟨trivialLeftDerivedZeroIso N _ ≪≫ (unitEquiv _).toModuleIso ≪≫
    ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv.toAddEquiv
      |>.toIntLinearEquiv).toModuleIso⟩

/-- Degenerate: `Tor^R_{n+1}(M, N) = 0` for a free module `N` (trivial resolution). -/
theorem tor_trivial_succ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : ModuleCat.{u} R)
    [Module.Free R N] (n : ℕ) : IsZero ((trivialResolution N).tor M (n + 1)) :=
  leftDerivedObj_trivial_succ N _ n

/-- `R[n]`, the ring with grading `R[n]_m = R_{m-n}`, is graded-free. -/
theorem isGradedFree_shift (𝒜 : ℤ → AddSubgroup R) (n : ℤ) :
    ModuleCat.IsGradedFree 𝒜 (fun m => 𝒜 (m - n)) :=
  ⟨PUnit, fun _ => n, Finsupp.uniqueLinearEquiv R R PUnit.unit, fun m => by
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf PUnit.unit
    · intro hx
      exact ⟨Finsupp.single PUnit.unit x, fun i => by cases i; simpa using hx,
        Finsupp.single_eq_same⟩⟩

/-- Non-instance: `ℤ` with no homogeneous elements (every degree `0`) over trivially graded `ℤ`
is free but not graded-free. -/
theorem not_isGradedFree_bot :
    ¬ ModuleCat.IsGradedFree trivialGrading (fun _ : ℤ => (⊥ : AddSubgroup ℤ)) := by
  rintro ⟨ι, deg, e, h⟩
  rcases isEmpty_or_nonempty ι with hι | hne
  · have := congrArg e (Subsingleton.elim (e.symm 1) 0)
    simp at this
  · obtain ⟨i⟩ := hne
    have hmem : e (Finsupp.single i 1) ∈ (⊥ : AddSubgroup ℤ) := by
      have h' : _ = (⊥ : AddSubgroup ℤ) := h (deg i)
      rw [← h']
      refine ⟨Finsupp.single i 1, AddSubgroup.mem_iInf.2 fun j => ?_, rfl⟩
      by_cases hij : i = j
      · subst hij; simp [trivialGrading]
      · simp [hij]
    have : Finsupp.single i (1 : ℤ) = 0 := e.injective (by simp at hmem)
    simp at this

/-- Non-instance: `ℤ` with every degree equal to all of `ℤ` is not graded-free: a degree-`0` and a
degree-`1` preimage of `1` would coincide and vanish. -/
theorem not_isGradedFree_top :
    ¬ ModuleCat.IsGradedFree trivialGrading (fun _ : ℤ => (⊤ : AddSubgroup ℤ)) := by
  rintro ⟨ι, deg, e, h⟩
  obtain ⟨f, hf, hfe⟩ := AddSubgroup.mem_map.1 ((h 0).ge (AddSubgroup.mem_top (1 : ℤ)))
  obtain ⟨g, hg, hge⟩ := AddSubgroup.mem_map.1 ((h 1).ge (AddSubgroup.mem_top (1 : ℤ)))
  have hfg : f = g := e.injective (hfe.trans hge.symm)
  subst hfg
  have hzero : f = 0 := by
    ext i
    have a := AddSubgroup.mem_iInf.1 hf i
    have b := AddSubgroup.mem_iInf.1 hg i
    simp only [AddSubgroup.mem_comap, Finsupp.applyAddHom_apply, trivialGrading] at a b
    by_cases hd : deg i = 0
    · have hd' : 1 - deg i ≠ 0 := by omega
      have hd'' : deg i ≠ 1 := by omega
      simpa [hd', hd''] using b
    · simpa [hd] using a
  subst hzero
  simp at hfe

/-- The graded-free resolution `0 → ℤ[1] → ℤ[1] → 0` over trivially graded `ℤ`. -/
def shiftedResolution :
    ModuleCat.GradedFreeResolution trivialGrading (N := ModuleCat.of ℤ ℤ)
      (fun m => trivialGrading (m - 1)) where
  toFreeResolution := trivialResolution (ModuleCat.of ℤ ℤ)
  grading
    | 0 => fun m => trivialGrading (m - 1)
    | _ + 1 => fun _ => ⊥
  isGradedFree
    | 0 => isGradedFree_shift trivialGrading 1
    | n + 1 => by
      have : Subsingleton ((trivialResolution (ModuleCat.of ℤ ℤ)).complex.X (n + 1)) :=
        ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
          (c := ComplexShape.down ℕ) (j := 0) (A := ModuleCat.of ℤ ℤ) (i := n + 1)
          (hi := by omega))
      refine ⟨PEmpty, PEmpty.elim, LinearEquiv.ofSubsingleton _ _, fun m => ?_⟩
      ext x
      exact ⟨fun _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _),
        fun _ => ⟨0, by simp, Subsingleton.elim _ _⟩⟩
  d_mem p q k x hx := by
    have : (trivialResolution (ModuleCat.of ℤ ℤ)).complex.d p q = 0 := rfl
    simp [this]
  π_mem k x hx := hx

/-- Graded Tor sees the grading of `N`: `Tor_0(ℤ, ℤ[1])` vanishes in degree `0`. -/
theorem gradedTor_shifted_zero :
    IsZero (shiftedResolution.gradedTor trivialGrading 0 0) := by
  have hbot : ∀ y ∈ ModuleCat.tensorDegree trivialGrading (shiftedResolution.grading 0) 0,
      y = 0 := by
    intro y hy
    refine (Submodule.span_le.2 ?_ hy : y ∈ (⊥ : Submodule ℤ _))
    rintro _ ⟨i, j, hij, m, hm, x, hx, rfl⟩
    change x ∈ trivialGrading (j - 1) at hx
    by_cases hi : i = 0
    · have hj : j - 1 ≠ 0 := by omega
      simp only [trivialGrading, hj, if_false] at hx
      have hx0 : x = 0 := AddSubgroup.mem_bot.1 hx
      rw [hx0]
      simp
    · simp [trivialGrading, hi] at hm
      simp [hm]
  have hX : IsZero ((shiftedResolution.tensorDegreeComplex trivialGrading 0).X 0) := by
    have : Subsingleton ((shiftedResolution.tensorDegreeComplex trivialGrading 0).X 0) :=
      ⟨fun a b => Subtype.ext ((hbot a.1 a.2).trans (hbot b.1 b.2).symm)⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ hX)

/-- In degree `1` the degree-`k` part of `ℤ ⊗_ℤ ℤ[1]` is everything: the span of `Set.univ`
(a plausible wrong `tensorDegree` ignoring the degree of `ℤ[1]` gives `⊥` here). -/
theorem tensorDegree_shifted_one :
    ModuleCat.tensorDegree trivialGrading (shiftedResolution.grading 0) 1 =
      Submodule.span ℤ Set.univ := by
  rw [Submodule.span_univ, eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul m x =>
    exact Submodule.subset_span ⟨0, 1, rfl, m, by simp [trivialGrading], x,
      by
        change x ∈ trivialGrading (1 - 1)
        simp only [trivialGrading, sub_self, if_true]
        exact AddSubgroup.mem_top _, rfl⟩
  | add t₁ t₂ h₁ h₂ => exact add_mem h₁ h₂

/-- Graded Tor is nonzero in the right degree: `Tor_0(ℤ, ℤ[1])` is `ℤ` in degree `1`. -/
theorem gradedTor_shifted_one :
    Nonempty (shiftedResolution.gradedTor trivialGrading 0 1 ≅ ModuleCat.of ℤ ℤ) := by
  let C := shiftedResolution.tensorDegreeComplex trivialGrading 1
  have hX1 : IsZero (C.X 1) := by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => Subtype.ext ?_⟩
    have hbot : ∀ y ∈ ModuleCat.tensorDegree trivialGrading (shiftedResolution.grading 1) 1,
        y = 0 := by
      intro y hy
      refine (Submodule.span_le.2 ?_ hy : y ∈ (⊥ : Submodule ℤ _))
      rintro _ ⟨i, j, _, m, _, x, hx, rfl⟩
      rw [show x = 0 from AddSubgroup.mem_bot.1 hx]
      simp
    exact (hbot a.1 a.2).trans (hbot b.1 b.2).symm
  have htop := tensorDegree_shifted_one
  rw [Submodule.span_univ] at htop
  exact ⟨(HomologicalComplex.isoHomologyπ C 1 0 (by simp) (hX1.eq_of_src _ _)).symm ≪≫
    HomologicalComplex.iCyclesIso C 0 0 (by simp) (C.shape _ _ (by simp)) ≪≫
    (LinearEquiv.ofEq _ _ htop ≪≫ₗ LinearEquiv.ofTop ⊤ rfl ≪≫ₗ unitEquiv ℤ).toModuleIso⟩

/-- `ℤ` concentrated in degree `0` is graded-free over trivially graded `ℤ`. -/
theorem isGradedFree_degZero : ModuleCat.IsGradedFree trivialGrading (degZero ℤ) := by
  have h := isGradedFree_shift trivialGrading 0
  simp only [sub_zero] at h
  exact h

open HT.Witnesses.Algebra.Homology.ProjectiveResolution in
/-- Hatcher's resolution
`0 → ℤ --·2--> ℤ --mod 2--> ℤ/2 → 0` (the library's witness `zmod2`) over trivially graded `ℤ`,
every module concentrated in degree `0`. The differential `·2` and the augmentation are neither
zero nor the identity. -/
def twoGradedResolution :
    ModuleCat.GradedFreeResolution trivialGrading (N := ModuleCat.of ℤ (ZMod 2)) (degZero _) where
  toFreeResolution := zmod2
  grading p := degZero _
  isGradedFree
    | 0 => isGradedFree_degZero
    | 1 => isGradedFree_degZero
    | n + 2 => by
      have : Subsingleton (zmod2.complex.X (n + 2)) := inferInstanceAs (Subsingleton PUnit)
      refine ⟨PEmpty, PEmpty.elim, LinearEquiv.ofSubsingleton _ _, fun m => ?_⟩
      ext x
      exact ⟨fun _ => Subsingleton.elim x 0 ▸ zero_mem _,
        fun _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩
  d_mem p q k x hx := map_mem_degZero (twoResComplex.d p q).hom.toAddMonoidHom hx
  π_mem k x hx := map_mem_degZero
    ((zmod2.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom).hom
      |>.toAddMonoidHom) hx

section PolyModel

open Polynomial

/-- The grading of `ℤ[x]` with `|x| = 1`: `ℤ[x]_m = ℤ·x^m` for `m ≥ 0`, zero for `m < 0`. -/
def polyGrading : ℤ → AddSubgroup ℤ[X] := fun m =>
  if 0 ≤ m then AddSubgroup.zmultiples (X ^ m.toNat) else ⊥

/-- `ℤ = ℤ[x]/(x)`, the `ℤ[x]`-module on which `x` acts by `0`. -/
abbrev polyQuot : ModuleCat.{0} ℤ[X] := ModuleCat.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})

/-- The terms: `ℤ[x]` in degrees `0` and `1`, zero above. -/
def polyResX : ℕ → ModuleCat.{0} ℤ[X]
  | 0 => ModuleCat.of ℤ[X] ℤ[X]
  | 1 => ModuleCat.of ℤ[X] ℤ[X]
  | _ + 2 => ModuleCat.of ℤ[X] PUnit

/-- The differentials: multiplication by `x` from degree `1` to degree `0`, zero above. -/
def polyResD : ∀ n : ℕ, polyResX (n + 1) ⟶ polyResX n
  | 0 => ModuleCat.ofHom ((X : ℤ[X]) • LinearMap.id)
  | _ + 1 => 0

/-- The chain complex `⋯ → 0 → ℤ[x] --·x--> ℤ[x]`. -/
def polyResComplex : ChainComplex (ModuleCat.{0} ℤ[X]) ℕ :=
  ChainComplex.of polyResX polyResD fun n => by
    cases n <;> exact Limits.zero_comp

theorem polyResComplex_free (n : ℕ) : Module.Free ℤ[X] (polyResComplex.X n) := by
  match n with
  | 0 => exact Module.Free.self ℤ[X]
  | 1 => exact Module.Free.self ℤ[X]
  | n + 2 => exact Module.Free.of_subsingleton ℤ[X] PUnit

/-- The augmentation `ev₀ : ℤ[x] → ℤ[x]/(x) = ℤ`. -/
def polyResAug : polyResComplex.X 0 ⟶ polyQuot :=
  ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(X : ℤ[X])}))

theorem polyRes_d_comp_aug : polyResComplex.d 1 0 ≫ polyResAug = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (p : ℤ[X]) => ?_)
  change Submodule.Quotient.mk (X * p) = (0 : ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})
  rw [Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- The augmentation as a chain map to `ℤ[x]/(x)` concentrated in degree `0`. -/
def polyResπ :
    polyResComplex ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ[X])).obj polyQuot :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨polyResAug, polyRes_d_comp_aug⟩

instance polyResπ_quasiIso : QuasiIso polyResπ := ⟨fun n => by
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro (p : ℤ[X]) hp
        have hp' : Submodule.Quotient.mk (p := Ideal.span {(X : ℤ[X])}) p = 0 := hp
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hp'
        obtain ⟨q, hq⟩ := hp'
        exact ⟨q, hq.symm⟩
      · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      match n with
      | 0 =>
        intro (p : ℤ[X]) hp
        have hp' : X * p = 0 := hp
        have hp0 : p = 0 := (mul_eq_zero.1 hp').resolve_left X_ne_zero
        exact ⟨0, by rw [map_zero]; exact hp0.symm⟩
      | n + 1 =>
        intro x _
        have : Subsingleton (polyResComplex.X (n + 2)) := inferInstanceAs (Subsingleton PUnit)
        exact ⟨0, Subsingleton.elim (α := polyResComplex.X (n + 2)) _ _⟩
    · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- The free resolution `0 → ℤ[x] --·x--> ℤ[x] --ev₀--> ℤ → 0`. -/
def polyResolution : ModuleCat.FreeResolution polyQuot where
  complex := polyResComplex
  projective n := by
    have := polyResComplex_free n
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ[X] _)
  π := polyResπ
  free := polyResComplex_free

/-- `x · ℤ[x]_{k-1} ⊆ ℤ[x]_k`. -/
theorem X_mul_mem_polyGrading {k : ℤ} {p : ℤ[X]} (hp : p ∈ polyGrading (k - 1)) :
    X * p ∈ polyGrading k := by
  unfold polyGrading at hp ⊢
  by_cases hk : 0 ≤ k - 1
  · rw [if_pos hk] at hp
    rw [if_pos (by omega)]
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hp
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨c, ?_⟩
    rw [mul_smul_comm, ← pow_succ']
    congr 2
    omega
  · rw [if_neg hk, AddSubgroup.mem_bot] at hp
    rw [hp, mul_zero]
    exact zero_mem _

/-- The degree-`k` part of `ℤ[x]` lies in the image of `·x` when `k ≠ 0`. -/
theorem mem_range_X_mul {k : ℤ} (hk : k ≠ 0) {p : ℤ[X]} (hp : p ∈ polyGrading k) :
    ∃ q : ℤ[X], X * q = p := by
  unfold polyGrading at hp
  by_cases h0 : 0 ≤ k
  · rw [if_pos h0] at hp
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hp
    refine ⟨c • X ^ (k.toNat - 1), ?_⟩
    rw [mul_smul_comm, ← pow_succ']
    congr 2
    omega
  · rw [if_neg h0, AddSubgroup.mem_bot] at hp
    exact ⟨0, by rw [hp, mul_zero]⟩

/-- `ℤ[x]` with its own grading is graded-free. -/
theorem isGradedFree_polyGrading : ModuleCat.IsGradedFree polyGrading polyGrading := by
  simpa using isGradedFree_shift polyGrading 0

/-- The graded-free resolution
`0 → ℤ[x][1] --·x--> ℤ[x] --ev₀--> ℤ → 0` over `ℤ[x]` with `|x| = 1` (`ℤ[x]_m = ℤ·x^m`), `ℤ` in
degree `0`. The ring grading is non-trivial, `P₁ = ℤ[x][1]` is shifted, the differential `·x`
raises the polynomial degree (it is degree-preserving only because of the shift) and is neither
zero nor the identity. -/
def polyGradedResolution :
    ModuleCat.GradedFreeResolution polyGrading (N := polyQuot) (degZero _) where
  complex := polyResComplex
  projective := polyResolution.projective
  π := polyResπ
  free := polyResComplex_free
  grading
    | 0 => polyGrading
    | 1 => fun m => polyGrading (m - 1)
    | _ + 2 => fun _ => ⊥
  isGradedFree
    | 0 => isGradedFree_polyGrading
    | 1 => isGradedFree_shift polyGrading 1
    | n + 2 => by
      have : Subsingleton (polyResComplex.X (n + 2)) :=
        inferInstanceAs (Subsingleton PUnit)
      refine ⟨PEmpty, PEmpty.elim, LinearEquiv.ofSubsingleton _ _, fun m => ?_⟩
      ext x
      exact ⟨fun _ => Subsingleton.elim x 0 ▸ zero_mem _,
        fun _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩
  d_mem p q k x hx := by
    match p, q with
    | 1, 0 => exact X_mul_mem_polyGrading hx
    | 0, q =>
      rw [show polyResComplex.d 0 q = 0 from polyResComplex.shape 0 q (by simp)]
      exact zero_mem _
    | p + 2, q =>
      rw [AddSubgroup.mem_bot.1 hx, map_zero]
      exact zero_mem _
    | 1, q + 1 =>
      rw [show polyResComplex.d 1 (q + 1) = 0 from
        polyResComplex.shape 1 (q + 1) (by simp)]
      exact zero_mem _
  π_mem k x hx := by
    by_cases hk : k = 0
    · simp only [degZero, hk, if_true, AddSubgroup.mem_top]
    · obtain ⟨q, rfl⟩ := mem_range_X_mul hk hx
      have h := congrArg (fun f => f.hom q) (polyResolution.complex_d_comp_π_f_zero)
      simp only [degZero, hk, if_false, AddSubgroup.mem_bot]
      change (polyResolution.π.f 0 ≫ _).hom ((polyResComplex.d 1 0).hom q) = 0
      have h' : (polyResolution.π.f 0).hom ((polyResComplex.d 1 0).hom q) = 0 := h
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 polyQuot).hom).hom
        ((polyResolution.π.f 0).hom ((polyResComplex.d 1 0).hom q)) = 0
      rw [h', map_zero]

/-- The model's grading is genuine: `x` lies in degree `1` of `P₀ = ℤ[x]` and not in degree `0`,
and `1 ∈ P₁ = ℤ[x][1]` lies in degree `1`, not in degree `0` (a trivial or unshifted grading gets
these wrong). -/
theorem polyGradedResolution_grading :
    (X : ℤ[X]) ∈ polyGradedResolution.grading 0 1 ∧
      (X : ℤ[X]) ∉ polyGradedResolution.grading 0 0 ∧
      (1 : ℤ[X]) ∈ polyGradedResolution.grading 1 1 ∧
      (1 : ℤ[X]) ∉ polyGradedResolution.grading 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change X ∈ polyGrading 1
    simp only [polyGrading, if_pos (show (0 : ℤ) ≤ 1 by omega)]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩
  · change X ∉ polyGrading 0
    simp only [polyGrading, if_pos le_rfl, Int.toNat_zero, pow_zero]
    rintro ⟨c, hc⟩
    have := congrArg (fun p : ℤ[X] => p.coeff 1) hc
    simp only [zsmul_eq_mul, mul_one, coeff_X_one] at this
    rw [← C_eq_intCast, coeff_C] at this
    simp at this
  · change (1 : ℤ[X]) ∈ polyGrading (1 - 1)
    simp only [sub_self, polyGrading, if_pos le_rfl, Int.toNat_zero, pow_zero]
    exact AddSubgroup.mem_zmultiples _
  · change (1 : ℤ[X]) ∉ polyGrading (0 - 1)
    simp [polyGrading]

end PolyModel

section PolyTest

open Polynomial

/-- `ℤ = ℤ[x]/(x)` as a right `ℤ[x]`-module, through the commutativity of `ℤ[x]`
(`Module.compHom` along `(RingEquiv.toOpposite ℤ[X]).symm`). Local to this section: Mathlib's
`Submodule.Quotient.module'` gives the same action `m · r = m r`. -/
abbrev polyQuotRight : Module ℤ[X]ᵐᵒᵖ (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}) :=
  Module.compHom _ (RingEquiv.toOpposite ℤ[X]).symm.toRingHom

attribute [local instance 1100] polyQuotRight

/-- `ℤ[x]/(x) ≃ ℤ`, evaluation at `0`. -/
def polyQuotEquiv : (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}) ≃ₗ[ℤ] ℤ :=
  ((Ideal.quotEquivOfEq (by rw [map_zero, sub_zero])).trans
    (quotientSpanXSubCAlgEquiv (0 : ℤ)).toRingEquiv).toAddEquiv.toIntLinearEquiv

/-- `x` acts by `0` on `ℤ[x]/(x)`. -/
theorem X_smul_polyQuot (m : ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}) : (X : ℤ[X]) • m = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- The grading concentrated in degree `0` is everything in degree `0`. -/
theorem degZero_zero (V : Type*) [AddCommGroup V] : degZero V 0 = ⊤ := if_pos rfl

/-- A `ℤ`-module given by the zero submodule is zero. -/
theorem isZero_of_eq_bot {V : Type} [AddCommGroup V] [Module ℤ V] {S : Submodule ℤ V}
    (h : S = ⊥) : IsZero (ModuleCat.of ℤ S) :=
  @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => Subtype.ext
    (((Submodule.eq_bot_iff _).1 h a.1 a.2).trans ((Submodule.eq_bot_iff _).1 h b.1 b.2).symm)⟩

/-- The degree-`k` part of `M ⊗_R R` is everything when `M` is everything in degree `0` and
`1 ∈ R` has degree `k`: `m ⊗ s = m·s ⊗ 1`. -/
theorem tensorDegree_self_eq_top (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ℳ : ℤ → AddSubgroup M) (hℳ : ℳ 0 = ⊤) (𝒳 : ℤ → AddSubgroup (ModuleCat.of R R)) {k : ℤ}
    (h1 : (1 : R) ∈ 𝒳 k) : ModuleCat.tensorDegree ℳ 𝒳 k = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul m s =>
    have h := mk_op_smul_tmul M R s m 1
    rw [smul_eq_mul, mul_one] at h
    rw [← h]
    exact Submodule.subset_span ⟨0, k, zero_add k, _, hℳ ▸ AddSubgroup.mem_top _, 1, h1, rfl⟩
  | add t₁ t₂ h₁ h₂ => exact add_mem h₁ h₂

/-- `(ℤ ⊗_{ℤ[x]} P₀)₁ = 0`: `m ⊗ x·q = m·x ⊗ q = 0`. -/
theorem polyTensorDegree_zero_one :
    ModuleCat.tensorDegree (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}))
      (polyGradedResolution.grading 0) 1 = ⊥ := by
  rw [eq_bot_iff, ModuleCat.tensorDegree, Submodule.span_le]
  rintro _ ⟨i, j, hij, m, hm, x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  by_cases hi : i = 0
  · have hj : j = 1 := by omega
    subst hj
    obtain ⟨q, hq⟩ := mem_range_X_mul one_ne_zero (show x ∈ polyGrading 1 from hx)
    rw [show x = (X : ℤ[X]) • (q : polyGradedResolution.complex.X 0) from hq.symm]
    exact mk_tmul_smul_eq_zero _ _ X m q (X_smul_polyQuot m)
  · simp only [degZero, hi, if_false, AddSubgroup.mem_bot] at hm
    rw [hm, zero_tmul, Submodule.Quotient.mk_zero]

/-- `(ℤ ⊗_{ℤ[x]} P₁)₀ = 0`: `P₁ = ℤ[x][1]` has nothing in degree `0`. -/
theorem polyTensorDegree_one_zero :
    ModuleCat.tensorDegree (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}))
      (polyGradedResolution.grading 1) 0 = ⊥ := by
  rw [eq_bot_iff, ModuleCat.tensorDegree, Submodule.span_le]
  rintro _ ⟨i, j, hij, m, hm, x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  by_cases hi : i = 0
  · have hx' : x ∈ polyGrading (j - 1) := hx
    simp only [polyGrading, show ¬ (0 ≤ j - 1) by omega, if_false] at hx'
    rw [show x = 0 from AddSubgroup.mem_bot.1 hx', tmul_zero, Submodule.Quotient.mk_zero]
  · simp only [degZero, hi, if_false, AddSubgroup.mem_bot] at hm
    rw [hm, zero_tmul, Submodule.Quotient.mk_zero]

/-- `(ℤ ⊗_{ℤ[x]} P₂)_k = 0`: `P₂ = 0`. -/
theorem polyTensorDegree_two (k : ℤ) :
    ModuleCat.tensorDegree (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}))
      (polyGradedResolution.grading 2) k = ⊥ := by
  rw [eq_bot_iff, ModuleCat.tensorDegree, Submodule.span_le]
  rintro _ ⟨i, j, -, m, -, x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, show x = 0 from AddSubgroup.mem_bot.1 hx, tmul_zero,
    Submodule.Quotient.mk_zero]

/-- Test (ht-con-tor-functor-graded-version, `ℤ[x]` model, `M = ℤ[x]/(x)` in degree `0`):
`Tor_1^{ℤ[x]}(ℤ, ℤ)` is `ℤ` in degree `1`, generated by `1 ⊗ 1 ∈ ℤ ⊗ ℤ[x][1]` (a zero fallback,
an unshifted `P₁` or `Tor` read at `n + 1` gets this wrong). -/
theorem polyGradedTor_one_one :
    Nonempty (polyGradedResolution.gradedTor
      (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 1 1 ≅ ModuleCat.of ℤ ℤ) := by
  let C := polyGradedResolution.tensorDegreeComplex (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 1
  have hX0 : IsZero (C.X 0) := isZero_of_eq_bot polyTensorDegree_zero_one
  have hX2 : IsZero (C.X 2) := isZero_of_eq_bot (polyTensorDegree_two 1)
  have htop : ModuleCat.tensorDegree (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}))
      (polyGradedResolution.grading 1) 1 = ⊤ :=
    tensorDegree_self_eq_top (R := ℤ[X]) _ _ (degZero_zero _) (polyGradedResolution.grading 1)
      polyGradedResolution_grading.2.2.1
  exact ⟨(HomologicalComplex.isoHomologyπ C 2 1 (by simp) (hX2.eq_of_src _ _)).symm ≪≫
    HomologicalComplex.iCyclesIso C 1 0 (by simp) (hX0.eq_of_tgt _ _) ≪≫
    (LinearEquiv.ofEq _ _ htop ≪≫ₗ LinearEquiv.ofTop ⊤ rfl ≪≫ₗ rightUnitEquiv _ ≪≫ₗ
      polyQuotEquiv).toModuleIso⟩

/-- Test (ht-con-tor-functor-graded-version, `ℤ[x]` model): `Tor_1^{ℤ[x]}(ℤ, ℤ)` vanishes in
degree `0` (an unshifted `P₁` puts `ℤ` here). -/
theorem polyGradedTor_one_zero :
    IsZero (polyGradedResolution.gradedTor (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 1 0) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ (isZero_of_eq_bot polyTensorDegree_one_zero))

/-- Test (ht-con-tor-functor-graded-version, `ℤ[x]` model): `Tor_0^{ℤ[x]}(ℤ, ℤ)` is `ℤ` in
degree `0`, i.e. `(ℤ ⊗_{ℤ[x]} ℤ)₀`. -/
theorem polyGradedTor_zero_zero :
    Nonempty (polyGradedResolution.gradedTor
      (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 0 0 ≅ ModuleCat.of ℤ ℤ) := by
  let C := polyGradedResolution.tensorDegreeComplex (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 0
  have hX1 : IsZero (C.X 1) := isZero_of_eq_bot polyTensorDegree_one_zero
  have htop : ModuleCat.tensorDegree (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}))
      (polyGradedResolution.grading 0) 0 = ⊤ :=
    tensorDegree_self_eq_top (R := ℤ[X]) _ _ (degZero_zero _) (polyGradedResolution.grading 0)
      (by
        change (1 : ℤ[X]) ∈ polyGrading 0
        simp only [polyGrading, if_pos le_rfl, Int.toNat_zero, pow_zero]
        exact AddSubgroup.mem_zmultiples _)
  exact ⟨(HomologicalComplex.isoHomologyπ C 1 0 (by simp) (hX1.eq_of_src _ _)).symm ≪≫
    HomologicalComplex.iCyclesIso C 0 0 (by simp) (C.shape _ _ (by simp)) ≪≫
    (LinearEquiv.ofEq _ _ htop ≪≫ₗ LinearEquiv.ofTop ⊤ rfl ≪≫ₗ rightUnitEquiv _ ≪≫ₗ
      polyQuotEquiv).toModuleIso⟩

/-- Test (ht-con-tor-functor-graded-version, `ℤ[x]` model): `Tor_0^{ℤ[x]}(ℤ, ℤ)` vanishes in
degree `1`: `m ⊗ x = m·x ⊗ 1 = 0` (a `tensorDegree` without the balancing relation keeps `ℤ`
here). -/
theorem polyGradedTor_zero_one :
    IsZero (polyGradedResolution.gradedTor (degZero (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) 0 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ (isZero_of_eq_bot polyTensorDegree_zero_one))

end PolyTest

variable {RMod : Type u₁} {LMod : Type u₂} {Sp : Type u₃} [Category.{v₁} RMod]
  [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod] [Preadditive Sp]
  [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ] [∀ n : ℤ, (shiftFunctor Sp n).Additive]
  (D : ModuleSpectrum.HomotopyData RMod LMod Sp)

/-- `1 ⊗ 1 = 1`: the canonical map sends the unit classes of `π₀R`, as a right and as a
left module, to the unit `1 ∈ π₀(R ⊗_R R)` (a sign-flipped map gives `-1`). -/
theorem homotopyTensorMap_unit :
    D.homotopyTensorMap D.unitRight D.unitLeft 0
      (DirectSum.of _ ⟨(0, 0), rfl⟩ ((shiftFunctorZero RMod ℤ).hom.app D.unitRight ⊗ₜ[ℤ]
        (shiftFunctorZero LMod ℤ).hom.app D.unitLeft)) =
      (shiftFunctorZero Sp ℤ).hom.app D.sphere ≫ D.one := by
  simp [ModuleSpectrum.HomotopyData.homotopyTensorMap,
    ModuleSpectrum.HomotopyData.homotopyPairing, Functor.commShiftIso_zero,
    shiftFunctorAdd'_zero_add_hom_app, Preadditive.leftComp]

/-- `x · 1 = x`: the unit class of `π₀R` acts trivially on the right (a sign `(-1)^m` or
the wrong shift gives `±x` read elsewhere). -/
theorem rightAct_unit {M : RMod} {m : ℤ} (x : D.unitRight⟦m⟧ ⟶ M) :
    D.rightAct x ((shiftFunctorZero RMod ℤ).hom.app D.unitRight) =
      eqToHom (by rw [zero_add]) ≫ x := by
  simp [ModuleSpectrum.HomotopyData.rightAct, shiftFunctorAdd'_eq_shiftFunctorAdd,
    shiftFunctorAdd_zero_add_hom_app]

/-- `a · 1 = a`: `a ∈ π_j R` acting on the unit class of `π₀R` (as a left module) is `a`
read in `_RR` through `balance`. -/
theorem leftAct_unit {j : ℤ} (a : D.unitRight⟦j⟧ ⟶ D.unitRight) :
    D.leftAct a ((shiftFunctorZero LMod ℤ).hom.app D.unitLeft) =
      eqToHom (by rw [add_zero]) ≫ D.balance j a := by
  simp [ModuleSpectrum.HomotopyData.leftAct, shiftFunctorAdd'_eq_shiftFunctorAdd,
    shiftFunctorAdd_add_zero_hom_app]

/-- The balancing generator `(x·a) ⊗ y − x ⊗ (a·y)` generates a subgroup of the relations. -/
theorem torZeroRelations_closure (M : RMod) (N : LMod) {j m n k : ℤ} (h₁ : j + m + n = k)
    (h₂ : m + (j + n) = k) (a : D.unitRight⟦j⟧ ⟶ D.unitRight) (x : D.unitRight⟦m⟧ ⟶ M)
    (y : D.unitLeft⟦n⟧ ⟶ N) :
    AddSubgroup.closure {DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(j + m, n), h₁⟩
          (D.rightAct x a ⊗ₜ y) -
      DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(m, j + n), h₂⟩
          (x ⊗ₜ D.leftAct a y)} ≤ D.torZeroRelations M N k :=
  (AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2
    (AddSubgroup.subset_closure ⟨j, m, n, h₁, h₂, a, x, y, rfl⟩))

/-- In `Tor_0^{π_*R}(π_*M, π_*N)` the classes of `(x·a) ⊗ y` and `x ⊗ (a·y)` agree. -/
theorem torZero_mk_balance (M : RMod) (N : LMod) {j m n k : ℤ} (h₁ : j + m + n = k)
    (h₂ : m + (j + n) = k) (a : D.unitRight⟦j⟧ ⟶ D.unitRight) (x : D.unitRight⟦m⟧ ⟶ M)
    (y : D.unitLeft⟦n⟧ ⟶ N) :
    (QuotientAddGroup.mk (DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(j + m, n), h₁⟩
          (D.rightAct x a ⊗ₜ y)) : D.TorZero M N k) =
      QuotientAddGroup.mk (DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = k} =>
        (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) ⟨(m, j + n), h₂⟩
          (x ⊗ₜ D.leftAct a y)) :=
  QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure ⟨j, m, n, h₁, h₂, a, x, y, rfl⟩)

/-- The `π_*R`-balancing relation for the pairing: `(x·a) ⊗ y = x ⊗ (a·y)` in `π_k(M ⊗_R N)`,
with the Koszul sign of `rightAct`. -/
theorem homotopyTensorMap_balance (M : RMod) (N : LMod) {j m n k : ℤ} (h₁ : j + m + n = k)
    (h₂ : m + (j + n) = k) (a : D.unitRight⟦j⟧ ⟶ D.unitRight) (x : D.unitRight⟦m⟧ ⟶ M)
    (y : D.unitLeft⟦n⟧ ⟶ N) :
    D.homotopyTensorMap M N k (DirectSum.of _ ⟨(j + m, n), h₁⟩ (D.rightAct x a ⊗ₜ y)) =
      D.homotopyTensorMap M N k (DirectSum.of _ ⟨(m, j + n), h₂⟩ (x ⊗ₜ D.leftAct a y)) := by
  have h := congrArg (D.torZeroMap M N k) (torZero_mk_balance D M N h₁ h₂ a x y)
  exact (QuotientAddGroup.lift_mk _ _ _).symm.trans (h.trans (QuotientAddGroup.lift_mk _ _ _))

/-- `1 ⊗ 1 = 1` through the quotient: the canonical map out of `Tor_0^{π_*R}` sends the
class of the unit classes to `1 ∈ π₀(R ⊗_R R)`. -/
theorem torZeroMap_unit :
    D.torZeroMap D.unitRight D.unitLeft 0 (QuotientAddGroup.mk
      (DirectSum.of _ ⟨(0, 0), rfl⟩ ((shiftFunctorZero RMod ℤ).hom.app D.unitRight ⊗ₜ[ℤ]
        (shiftFunctorZero LMod ℤ).hom.app D.unitLeft))) =
      (shiftFunctorZero Sp ℤ).hom.app D.sphere ≫ D.one :=
  (QuotientAddGroup.lift_mk _ _ _).trans (homotopyTensorMap_unit D)

/-- Quasi-freeness excludes something for every `D`: a quasi-free `N` that receives no nonzero
map from any shift `R[n]` is zero. -/
theorem isZero_of_isQuasiFree {N : LMod} (h : D.IsQuasiFree N)
    (h0 : ∀ (n : ℤ) (f : D.unitLeft⟦n⟧ ⟶ N), f = 0) : IsZero N := by
  obtain ⟨ι, deg, c, ⟨hc⟩, ⟨e⟩⟩ := h
  have hpt : IsZero c.pt := (IsZero.iff_id_eq_zero _).2 <|
    Cofan.IsColimit.hom_ext hc _ _ fun i => by
      rw [Category.comp_id, comp_zero]
      exact (cancel_mono e.hom).1 (by rw [h0 (deg i) (c.inj i ≫ e.hom), zero_comp])
  exact hpt.of_iso e.symm

/-- Every shift `R[n]` is quasi-free. -/
theorem isQuasiFree_shift (n : ℤ) : D.IsQuasiFree (D.unitLeft⟦n⟧) :=
  ⟨PUnit, fun _ => n, Cofan.mk _ fun _ => 𝟙 _, ⟨Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit)
    (fun s j => by cases j; simp) (fun s m hm => by simpa using hm PUnit.unit)⟩, ⟨Iso.refl _⟩⟩

/-- `R` itself is quasi-free. -/
theorem isQuasiFree_unit : D.IsQuasiFree D.unitLeft := by
  obtain ⟨ι, deg, c, hc, ⟨e⟩⟩ := isQuasiFree_shift D 0
  exact ⟨ι, deg, c, hc, ⟨e ≪≫ (shiftFunctorZero LMod ℤ).app D.unitLeft⟩⟩

/-- Degenerate: a zero module is quasi-free (the empty family). -/
theorem isQuasiFree_of_isZero {N : LMod} (hN : IsZero N) : D.IsQuasiFree N :=
  ⟨PEmpty, PEmpty.elim, Cofan.mk N fun i => i.elim,
    ⟨Cofan.IsColimit.mk _ (fun s => hN.to_ s.pt) (fun _ j => j.elim)
      (fun _ _ _ => hN.eq_of_src _ _)⟩,
    ⟨Iso.refl _⟩⟩

/-- The canonical map out of `Tor_0^{π_*R}(π_*M, π_*N)_k` is the lift of `homotopyTensorMap`: on
the class of `z ∈ ⊕_{m+n=k} π_m M ⊗_ℤ π_n N` it is `homotopyTensorMap z`. Catches a canonical map
defined on the unbalanced `π_*M ⊗_ℤ π_*N` instead of on the balanced quotient `TorZero`.
Catalogue: ht-con-canonical-map-from-algebraic-tor-to-the-homotopy-of-a-relati. -/
theorem torZeroMap_mk (M : RMod) (N : LMod) (k : ℤ)
    (z : DirectSum {p : ℤ × ℤ // p.1 + p.2 = k}
      fun p => (D.unitRight⟦p.1.1⟧ ⟶ M) ⊗[ℤ] (D.unitLeft⟦p.1.2⟧ ⟶ N)) :
    D.torZeroMap M N k (QuotientAddGroup.mk z) = D.homotopyTensorMap M N k z :=
  QuotientAddGroup.lift_mk _ _ _

/-- Agreement with the source (free resolution): `ModuleCat.FreeResolution N` is inhabited exactly
when there is an exact sequence `⋯ → P₂ → P₁ → P₀ → N → 0` of left `R`-modules with every `P_i`
free, exactness written out elementwise at `N`, at `P₀` and at every `P_{n+1}`.
Catalogue: ht-def-free-resolution-2. -/
theorem freeResolution_agreement (N : ModuleCat.{u} R) :
    Nonempty (ModuleCat.FreeResolution N) ↔
      ∃ (C : ChainComplex (ModuleCat.{u} R) ℕ) (ε : C.X 0 ⟶ N), C.d 1 0 ≫ ε = 0 ∧
        (∀ n, Module.Free R (C.X n)) ∧ Function.Surjective ε.hom ∧
        (∀ x, ε.hom x = 0 → ∃ y, (C.d 1 0).hom y = x) ∧
        ∀ (n : ℕ) (x : C.X (n + 1)), (C.d (n + 1) n).hom x = 0 →
          ∃ y, (C.d (n + 2) (n + 1)).hom y = x := by
  constructor
  · rintro ⟨P⟩
    let ε : P.complex.X 0 ⟶ N :=
      P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom
    refine ⟨P.complex, ε, ?_, P.free, ?_, ?_, fun n => ?_⟩
    · simp only [ε, ← Category.assoc, P.complex_d_comp_π_f_zero, Limits.zero_comp]
    · have h1 := (ModuleCat.epi_iff_surjective (P.π.f 0)).1 inferInstance
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv
      exact e.surjective.comp h1
    · intro x hx
      have hx' : (P.π.f 0).hom x = 0 :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).toLinearEquiv.injective
          (by rw [map_zero]; exact hx)
      exact (ShortComplex.moduleCat_exact_iff _).1 P.exact₀ x hx'
    · have h := P.complex_exactAt_succ n
      rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff] at h
      exact h
  · rintro ⟨C, ε, hε0, hfree, hsurj, hex₀, hex⟩
    let aug : C ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj N :=
      (ChainComplex.toSingle₀Equiv _ _).symm ⟨ε, hε0⟩
    have haug : QuasiIso aug := ⟨fun n => by
      cases n with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · refine ⟨?_, ?_⟩
          · rw [ShortComplex.moduleCat_exact_iff]
            exact fun x hx => hex₀ x hx
          · exact (ModuleCat.epi_iff_surjective _).2 hsurj
        all_goals try rfl
        all_goals exact C.shape _ _ (by simp)
      | succ n =>
        rw [quasiIsoAt_iff_exactAt']
        · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff]
          exact fun x hx => hex n x hx
        · exact ChainComplex.exactAt_succ_single_obj _ _⟩
    exact ⟨{ complex := C
             projective := fun n => by
               have := hfree n
               exact ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
             π := aug
             free := hfree }⟩

end TorResolutionSanity

