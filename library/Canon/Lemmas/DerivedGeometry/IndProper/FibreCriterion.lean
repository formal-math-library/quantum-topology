import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.IndProper.FibrewiseAcyclic
import Canon.Lemmas.DerivedGeometry.IndProper.GraphAlgebra
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A semifree module is acyclic when its fibres over affine space are

Let `a` be finitely many cycles of degree zero of a commutative dg algebra `R` that is free over
a Noetherian ground ring, such as a field.  The
base change of a semifree `R`-module to the graph of `a` over the polynomial algebra `P` is a
complex of free `P`-modules whose fibre at a point with values in a field is the base change to
the graph over that field, and the graph retracts onto `R`.  So a semifree module is acyclic as
soon as these fibres are (Neeman, *The chromatic tower for D(R)*, Lemma 2.12).

## Main results

* `DerivedGeometry.DGModule.forall_mem_boundaries_iff`: acyclicity without degrees.
* `DerivedGeometry.SemifreeModule.forall_mem_boundaries_of_graph`: the criterion.
-/

universe u v

open CategoryTheory TensorProduct

noncomputable section

namespace DerivedGeometry

/-- All homogeneous cycles bound if and only if all cycles do. -/
theorem DGModule.forall_mem_boundaries_iff {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}
    (M : DGModule A) : (∀ n, ∀ x ∈ M.cycles n, x ∈ M.boundaries n) ↔
      ∀ x, M.d x = 0 → ∃ y, M.d y = x := by
  let _ := M.isInternal.chooseDecomposition
  have hc : ∀ n x, M.component n (M.d x) = M.d (M.component (n + 1) x) := fun n x => by
    induction x using DGModule.induction_on with
    | h₀ => simp
    | hmem m y hy =>
      rcases eq_or_ne m (n + 1) with rfl | h
      · have hd := M.d_mem hy
        rw [add_sub_cancel_right] at hd
        rw [M.component_of_mem hy, M.component_of_mem hd]
      · rw [M.component_of_mem_ne hy h, M.component_of_mem_ne (M.d_mem hy) (by omega), map_zero]
    | hadd y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  refine ⟨fun h x hx => ?_, fun h n x hx => ?_⟩
  · classical
    have hcomp : ∀ n, ∃ y, M.d y = M.component n x := fun n => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨y, -, hy⟩ := h _ _ ⟨M.component_mem (m + 1) x, (hc m x).symm.trans (by
        rw [hx, map_zero])⟩
      exact ⟨y, hy⟩
    choose y hy using hcomp
    refine ⟨∑ n ∈ (DirectSum.decompose M.deg x).support, y n, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun n _ => hy n]
    exact DirectSum.sum_support_decompose M.deg x
  · obtain ⟨y, hy⟩ := h x hx.2
    refine ⟨M.component (n + 1) y, M.component_mem _ _, ?_⟩
    rw [← hc, hy, M.component_of_mem hx.1]

/-- An endomorphism of square zero of a flat module over a Noetherian ring is exact when it is so
at points with values in fields with every prime as kernel. -/
theorem exact_of_forall_exists_field_const {P : Type u} [CommRing P] [IsNoetherianRing P]
    {N : Type u} [AddCommGroup N] [Module P N] [Module.Flat P N] (D : N →ₗ[P] N)
    (hD : D ∘ₗ D = 0)
    (h : ∀ (p : Ideal P) [p.IsPrime], ∃ (L : Type u) (_ : Field L) (_ : Algebra P L),
      RingHom.ker (algebraMap P L) = p ∧ Function.Exact (D.lTensor L) (D.lTensor L)) :
    Function.Exact D D :=
  exact_of_forall_exists_field (M := fun _ : ℤ => N) (fun _ => D) (fun _ => hD)
    (fun p _ =>
      let ⟨L, hL, hA, hk, he⟩ := h p
      ⟨L, hL, hA, hk, fun _ => he⟩) 0

namespace SemifreeModule

section Fibre

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
  (M : SemifreeModule R.obj) {σ : Type u} (a : σ → CommDGAlgCat.zeroCycles R)

/-- The generators of the base change to a graph over the coefficients. -/
abbrev graphSpace : Type u :=
  M.basis →₀ FreeExtension.Exponent (fun _ : σ => 1) →₀ R.obj.carrier

variable {C : Type u} [CommRing C] [Algebra k C] (c : σ → C)

/-- The base change to a graph. -/
abbrev graphChange : SemifreeModule (graphAlgebra R a C c).obj :=
  M.baseChange (graphAlgebra.fromBase R a C c).hom

open Classical in
/-- The base change to a graph is `C ⊗ W` for the space `W` of generators. -/
def graphEquiv : C ⊗[k] graphSpace M (σ := σ) ≃ₗ[k]
    (M.basis →₀ (graphAlgebra R a C c).obj.carrier) :=
  TensorProduct.finsuppRight k k C (FreeExtension.Exponent (fun _ : σ => 1) →₀ R.obj.carrier)
      M.basis ≪≫ₗ
    Finsupp.mapRange.linearEquiv
      (TensorProduct.finsuppRight k k C R.obj.carrier (FreeExtension.Exponent fun _ : σ => 1) ≪≫ₗ
        Finsupp.mapRange.linearEquiv (TensorProduct.comm k C R.obj.carrier ≪≫ₗ
          GradedTensorProduct.of k R.obj.deg (CommDGAlgCat.ofAlgebra k C).obj.deg))

theorem graphEquiv_tmul_single (x : C) (i : M.basis)
    (e : FreeExtension.Exponent fun _ : σ => 1) (r : R.obj.carrier) :
    graphEquiv M a c (x ⊗ₜ Finsupp.single i (Finsupp.single e r)) =
      Finsupp.single i (FreeExtension.monomial
        (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)) (fun _ : σ => 1) e.1
          (CommDGAlgCat.tm (A := R) (B := CommDGAlgCat.ofAlgebra k C) r x)) := by
  refine Eq.trans ?_ (congrArg (Finsupp.single i) (FreeExtension.monomial_coe e _).symm)
  classical
  simp [graphEquiv]
  refine congrArg (Finsupp.single i) ?_
  refine (LinearEquiv.trans_apply _).trans ?_
  refine (congrArg _ (TensorProduct.finsuppRight_tmul_single (R := k) (S := k) e x r)).trans ?_
  exact Finsupp.mapRange_single (hf := map_zero _)

/-- The coefficients act on the left factor. -/
theorem graphEquiv_smul (x : C) (z : C ⊗[k] graphSpace M (σ := σ)) :
    graphEquiv M a c (x • z) =
      (graphAlgebra.fromCoeff R a C c).hom.toAlgHom x • graphEquiv M a c z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
  | tmul y w =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => rw [tmul_add, smul_add, map_add, hw, hw', map_add, smul_add]
    | single i p =>
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p p' hp hp' =>
        rw [Finsupp.single_add, tmul_add, smul_add, map_add, hp, hp', map_add, smul_add]
      | single e r =>
        induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => simp
        | add r r' hr hr' =>
          rw [Finsupp.single_add, Finsupp.single_add, tmul_add, smul_add, map_add, hr, hr',
            map_add, smul_add]
        | @homogeneous j r =>
          rw [smul_tmul', smul_eq_mul, graphEquiv_tmul_single, graphEquiv_tmul_single]
          refine Eq.trans ?_ (Finsupp.smul_single _ _ _).symm
          refine congrArg (Finsupp.single i) ?_
          let _ : LinearOrder σ := (graphCells R a C c).order
          refine Eq.symm ((FreeExtension.monomial_mul_monomial 0 e.1 _ _).trans ?_)
          simp only [FreeExtension.crossing_zero_left, Nat.cast_zero, Int.negOnePow_zero,
            Units.val_one, one_smul, FreeExtension.weight_zero, pow_zero,
            zero_add]
          refine congrArg _ ?_
          refine (CommDGAlgCat.tm_mul (A := R) (B := CommDGAlgCat.ofAlgebra k C) 1 y
            (CommDGAlgCat.mem_degreeZeroDeg_zero x) r.2).trans ?_
          simp

/-- The differential of the base change to a graph, on combinations of generators. -/
abbrev graphChangeD :
    (M.basis →₀ (graphAlgebra R a C c).obj.carrier) →+
      (M.basis →₀ (graphAlgebra R a C c).obj.carrier) :=
  extendD (graphAlgebra R a C c).obj (M.graphChange a c).differential

/-- The differential of the base change to a graph, on `C ⊗ W`. -/
def graphD : C ⊗[k] graphSpace M (σ := σ) →ₗ[C] C ⊗[k] graphSpace M (σ := σ) where
  toFun z := (graphEquiv M a c).symm (M.graphChangeD a c (graphEquiv M a c z))
  map_add' z w := by rw [map_add, map_add]; exact map_add (graphEquiv M a c).symm _ _
  map_smul' x z := by
    refine (graphEquiv M a c).injective ?_
    rw [LinearEquiv.apply_symm_apply, graphEquiv_smul, RingHom.id_apply, graphEquiv_smul,
      LinearEquiv.apply_symm_apply]
    have hx : (graphAlgebra R a C c).obj.d ((graphAlgebra.fromCoeff R a C c).hom.toAlgHom x) = 0 :=
      ((graphAlgebra.fromCoeff R a C c).hom.map_d x).symm.trans (map_zero _)
    refine (extendD_smul _ _ _).trans ?_
    rw [hx, Twist.twist_apply ((graphAlgebra.fromCoeff R a C c).hom.map_mem
      (CommDGAlgCat.mem_degreeZeroDeg_zero x))]
    simp

theorem graphEquiv_graphD (z : C ⊗[k] graphSpace M (σ := σ)) :
    graphEquiv M a c (graphD M a c z) =
      M.graphChangeD a c (graphEquiv M a c z) :=
  (graphEquiv M a c).apply_symm_apply _

/-- The differential has square zero. -/
theorem graphD_comp_graphD : graphD M a c ∘ₗ graphD M a c = 0 := by
  refine LinearMap.ext fun z => (graphEquiv M a c).injective ?_
  rw [LinearMap.comp_apply, graphEquiv_graphD, graphEquiv_graphD, LinearMap.zero_apply, map_zero]
  exact (M.graphChange a c).extendD_extendD _

/-- Acyclicity of the base change to a graph, on `C ⊗ W`. -/
theorem exact_graphD_iff : Function.Exact (graphD M a c) (graphD M a c) ↔
    ∀ n, ∀ x ∈ (M.graphChange a c).toDGModule.cycles n,
      x ∈ (M.graphChange a c).toDGModule.boundaries n := by
  rw [DGModule.forall_mem_boundaries_iff]
  change _ ↔ ∀ x : M.basis →₀ (graphAlgebra R a C c).obj.carrier, M.graphChangeD a c x = 0 →
    ∃ y : M.basis →₀ (graphAlgebra R a C c).obj.carrier, M.graphChangeD a c y = x
  refine ⟨fun h x hx => ?_, fun h z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := (h ((graphEquiv M a c).symm x)).1 ((graphEquiv M a c).injective (by
      rw [graphEquiv_graphD, LinearEquiv.apply_symm_apply, map_zero]
      exact hx))
    refine ⟨graphEquiv M a c y, ?_⟩
    rw [← graphEquiv_graphD, hy, LinearEquiv.apply_symm_apply]
  · obtain ⟨y, hy⟩ := h (graphEquiv M a c z) (by rw [← graphEquiv_graphD, hz]; exact map_zero _)
    refine ⟨(graphEquiv M a c).symm y, (graphEquiv M a c).injective ?_⟩
    rw [graphEquiv_graphD, LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (graphD_comp_graphD M a c) w

variable {C' : Type u} [CommRing C'] [Algebra k C'] {c' : σ → C'} (g : C →ₐ[k] C')
  (hg : ∀ i, g (c i) = c' i)

include hg in
/-- The differential is natural in the coefficients. -/
theorem graphD_rTensor (z : C ⊗[k] graphSpace M (σ := σ)) :
    graphD M a c' (LinearMap.rTensor _ g.toLinearMap z) =
      LinearMap.rTensor _ g.toLinearMap (graphD M a c z) := by
  have hf : (graphAlgebra.fromBase R a C c).hom ≫ (graphAlgebra.map R a g hg).hom =
      (graphAlgebra.fromBase R a C' c').hom :=
    congrArg InducedCategory.Hom.hom (graphAlgebra.fromBase_map R a g hg)
  let Φ := M.baseChangeMap (graphAlgebra.fromBase R a C c).hom
    (graphAlgebra.fromBase R a C' c').hom (graphAlgebra.map R a g hg).hom
  have hΦ : ∀ w, Φ (graphEquiv M a c w) =
      graphEquiv M a c' (LinearMap.rTensor _ g.toLinearMap w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact map_zero Φ
    | add w w' hw hw' => simp only [map_add]; exact (map_add Φ _ _).trans (congrArg₂ _ hw hw')
    | tmul y w =>
      induction w using Finsupp.induction_linear with
      | zero => simp only [tmul_zero, map_zero]; exact map_zero Φ
      | add w w' hw hw' =>
        simp only [tmul_add, map_add]
        exact (map_add Φ _ _).trans (congrArg₂ _ hw hw')
      | single i p =>
        induction p using Finsupp.induction_linear with
        | zero => simp only [Finsupp.single_zero, tmul_zero, map_zero]; exact map_zero Φ
        | add p p' hp hp' =>
          simp only [Finsupp.single_add, tmul_add, map_add]
          exact (map_add Φ _ _).trans (congrArg₂ _ hp hp')
        | single e r =>
          rw [LinearMap.rTensor_tmul, graphEquiv_tmul_single, graphEquiv_tmul_single]
          refine (Finsupp.mapRange_single (hf := map_zero _)).trans
            (congrArg (Finsupp.single i) ?_)
          refine (graphAlgebra.map_monomial R a g hg e.1 _).trans (congrArg _ ?_)
          exact CommDGAlgCat.tensorMapLinear_tm _ _ _ _
  refine (graphEquiv M a c').injective ?_
  rw [graphEquiv_graphD, ← hΦ, ← hΦ, graphEquiv_graphD]
  exact (M.baseChangeMap_d (graphAlgebra.map R a g hg).hom hf _).symm

/-- At a point of the coefficients the complex on `C ⊗ W` has as fibre that of the point. -/
theorem exact_lTensor_graphD [Algebra C C'] [IsScalarTower k C C']
    (hc : ∀ i, algebraMap C C' (c i) = c' i)
    (h : Function.Exact (graphD M a c') (graphD M a c')) :
    Function.Exact ((graphD M a c).lTensor C') ((graphD M a c).lTensor C') := by
  let π : C →ₐ[k] C' := IsScalarTower.toAlgHom k C C'
  let E := AlgebraTensorModule.cancelBaseChange k C C' C' (graphSpace M (σ := σ))
  have hE : ∀ (l : C') (z : C ⊗[k] graphSpace M (σ := σ)),
      E (l ⊗ₜ[C] z) = l • LinearMap.rTensor _ π.toLinearMap z := fun l z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q w =>
      rw [AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul, smul_tmul',
        Algebra.smul_def, mul_comm]
      rfl
    | add z z' hz hz' => rw [tmul_add, map_add, hz, hz', map_add, smul_add]
  have hsq : ∀ x, E ((graphD M a c).lTensor C' x) = graphD M a c' (E x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul l z =>
      rw [LinearMap.lTensor_tmul, hE, hE, map_smul, graphD_rTensor M a c (c' := c') π hc]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (h (E x)).1 (by rw [← hsq, hx, map_zero])
    exact ⟨E.symm y, E.injective (by rw [hsq, LinearEquiv.apply_symm_apply, hy])⟩
  · rintro ⟨y, rfl⟩
    refine E.injective ?_
    rw [hsq, hsq, map_zero]
    exact (h _).2 ⟨_, rfl⟩

/-- A module is acyclic when its base change to the graph over the polynomial algebra is. -/
theorem forall_mem_boundaries_of_retraction
    (h : ∀ n, ∀ x ∈ (M.graphChange a (MvPolynomial.X : σ → MvPolynomial σ k)).toDGModule.cycles n,
      x ∈ (M.graphChange a (MvPolynomial.X : σ → MvPolynomial σ k)).toDGModule.boundaries n) :
    ∀ n, ∀ x ∈ M.toDGModule.cycles n, x ∈ M.toDGModule.boundaries n := by
  let φ := (graphAlgebra.fromBase R a (MvPolynomial σ k) MvPolynomial.X).hom
  let ψ := (graphAlgebra.retraction R a).hom
  have hid : φ ≫ ψ = 𝟙 R.obj :=
    congrArg InducedCategory.Hom.hom (graphAlgebra.fromBase_retraction R a)
  rw [DGModule.forall_mem_boundaries_iff] at h ⊢
  intro x hx
  obtain ⟨y, hy⟩ := h (M.toBaseChange φ x) ((M.toBaseChange_d φ x).symm.trans
    ((congrArg (M.toBaseChange φ) hx).trans (map_zero _)))
  refine ⟨(M.baseChange φ).toBaseChange ψ y, ?_⟩
  have hδ : ((M.baseChange φ).baseChange ψ).differential = M.differential := funext fun i =>
    Finsupp.ext fun j => congrArg (fun θ : R.obj ⟶ R.obj => θ.toAlgHom (M.differential i j)) hid
  have h₁ : extendD R.obj M.differential ((M.baseChange φ).toBaseChange ψ y) =
      (M.baseChange φ).toBaseChange ψ (M.toBaseChange φ x) :=
    (congrArg (fun δ => extendD R.obj δ ((M.baseChange φ).toBaseChange ψ y)) hδ).symm.trans
      (((M.baseChange φ).toBaseChange_d ψ y).symm.trans
        (congrArg ((M.baseChange φ).toBaseChange ψ) hy))
  exact h₁.trans (Finsupp.ext fun i =>
    congrArg (fun θ : R.obj ⟶ R.obj => θ.toAlgHom ((show M.basis →₀ _ from x) i)) hid)

end Fibre

/-- Let `R` be a commutative dg algebra, free as a module over a Noetherian ground ring.  A
semifree `R`-module is acyclic when, for finitely many cycles `a` and every point `c` of affine
space in a field, its base change to the graph over some extension of that field is acyclic. -/
theorem forall_mem_boundaries_of_graph {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    {R : CommDGAlgCat.{u} k} [Module.Free k R.obj.carrier] (M : SemifreeModule R.obj) {σ : Type u}
    [Finite σ]
    (a : σ → CommDGAlgCat.zeroCycles R)
    (h : ∀ (L : Type u) [Field L] [Algebra k L] (c : σ → L),
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L'),
        ∀ n, ∀ x ∈ (M.graphChange a fun i => g (c i)).toDGModule.cycles n,
          x ∈ (M.graphChange a fun i => g (c i)).toDGModule.boundaries n) :
    ∀ n, ∀ x ∈ M.toDGModule.cycles n, x ∈ M.toDGModule.boundaries n := by
  refine forall_mem_boundaries_of_retraction M a ?_
  refine (exact_graphD_iff M a _).1 ?_
  have : IsNoetherianRing (MvPolynomial σ k) := MvPolynomial.isNoetherianRing
  have : Module.Free k (graphSpace M (σ := σ)) := inferInstance
  have : Module.Free (MvPolynomial σ k) (MvPolynomial σ k ⊗[k] graphSpace M (σ := σ)) :=
    Module.Free.of_basis ((Module.Free.chooseBasis k (graphSpace M (σ := σ))).baseChange _)
  have : Module.Flat (MvPolynomial σ k) (MvPolynomial σ k ⊗[k] graphSpace M (σ := σ)) :=
    Module.Flat.of_free
  refine exact_of_forall_exists_field_const (graphD M a (MvPolynomial.X : σ → MvPolynomial σ k))
    (graphD_comp_graphD M a (MvPolynomial.X : σ → MvPolynomial σ k)) fun p _ => ?_
  obtain ⟨L, hL, _, g, hM⟩ := h p.ResidueField fun i =>
    algebraMap (MvPolynomial σ k) p.ResidueField (MvPolynomial.X i)
  let π : MvPolynomial σ k →ₐ[k] L :=
    g.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) p.ResidueField)
  let := π.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) L :=
    IsScalarTower.of_algebraMap_eq fun x => (π.commutes x).symm
  refine ⟨L, hL, inferInstance, ?_, ?_⟩
  · refine Ideal.ext fun x => ?_
    rw [RingHom.mem_ker]
    refine Iff.trans ?_ Ideal.algebraMap_residueField_eq_zero
    exact map_eq_zero_iff g g.toRingHom.injective
  · exact exact_lTensor_graphD M a (MvPolynomial.X : σ → MvPolynomial σ k) (fun i => rfl)
      ((exact_graphD_iff M a _).2 hM)

end SemifreeModule

end DerivedGeometry

end
