import Canon.AlgebraicGeometry.IndCoh.ShiftedTangent
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

universe u

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

section Shifted

open ShiftedSymmetricAlgebra

variable {k : Type u} [Field k]

/-- In `𝒪(𝔸¹[-1]) = k[x^{-1}]` (`V = k`, `V[-1]`), the coordinate `x^{-1}` of degree `-1`
squares to zero. -/
theorem coord_mul_self_shiftedLine :
    (ι k (Module.Dual k k) (-1) LinearMap.id * ι k (Module.Dual k k) (-1) LinearMap.id :
      ShiftedVectorSpaceRing k k (-1)) = 0 := by
  change RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (LinearMap.id : Module.Dual k k)) *
    RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (LinearMap.id : Module.Dual k k)) = 0
  rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.sq (R := k) (n := -1)
    (LinearMap.id : Module.Dual k k) ⟨-1, by norm_num⟩), map_zero]

/-- `Sym(k[-2]) → k[X]`, the coordinate (of even degree `2`) to `X`. -/
noncomputable def toPolynomial : ShiftedSymmetricAlgebra k k 2 →ₐ[k] Polynomial k :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (LinearMap.toSpanSingleton k _ Polynomial.X), by
    rintro _ _ (⟨m, m'⟩ | ⟨m, hm⟩)
    · simp [Int.negOnePow_even 2 even_two, mul_comm]
    · exact absurd hm (by rw [Int.odd_iff]; norm_num)⟩

/-- In `𝒪(𝔸¹[2]) = Sym(k[-2]) = k[x]` (the placeholder `T^*[2]` of a point direction), the
coordinate of even degree `2` is not nilpotent of order two. -/
theorem coord_mul_self_two_ne_zero : ι k k 2 1 * ι k k 2 1 ≠ 0 := by
  intro h
  have hX : toPolynomial (ι k k 2 (1 : k)) = Polynomial.X := by
    simp only [toPolynomial, ι, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply,
      LinearMap.toSpanSingleton_apply_one]
  have := congrArg toPolynomial h
  rw [map_mul, map_zero, hX] at this
  exact Polynomial.X_ne_zero (mul_self_eq_zero.mp this)

/-- Agreement: the coordinate `x^{-1}` of `𝔸¹[-1]` lies in cohomological degree `-1`. -/
theorem coord_mem_grading_negOne (x : k) : ι k k (-1) x ∈ grading k k (-1) (-1) :=
  Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by norm_num) (by
    rw [pow_one]; exact LinearMap.mem_range_self _ x))

/-- `Sym_R(M[-n]) → ⋀_R M` for `n` odd, the coordinates to the exterior generators. -/
noncomputable def toExteriorAlgebra {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℤ} (hn : Odd n) : ShiftedSymmetricAlgebra R M n →ₐ[R] ExteriorAlgebra R M :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (ExteriorAlgebra.ι R), by
    rintro _ _ (⟨m, m'⟩ | ⟨m, -⟩)
    · rw [map_zsmul, map_mul, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
        Int.negOnePow_odd _ hn, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m m')
    · simp⟩

/-- Non-degeneracy: in `𝒪(𝔸¹[-1]) = k[x^{-1}]` the coordinate `x^{-1}` is not zero (the odd shift
is the exterior algebra, not its quotient by the coordinates). -/
theorem coord_ne_zero_shiftedLine :
    (ι k (Module.Dual k k) (-1) LinearMap.id : ShiftedVectorSpaceRing k k (-1)) ≠ 0 := by
  intro h
  have h1 := congrArg
    (toExteriorAlgebra (R := k) (M := Module.Dual k k) (n := -1) ⟨-1, by norm_num⟩) h
  rw [map_zero] at h1
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k _)) = 0 at h1
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply,
    ← map_zero (ExteriorAlgebra.ι k), ExteriorAlgebra.ι_inj] at h1
  simpa using LinearMap.congr_fun h1 1

/-- Degenerate case: for the shift `n = 0` everything sits in degree `0`. -/
theorem grading_zero_zero (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    grading R M 0 0 = ⊤ := by
  set S : Submodule R (ShiftedSymmetricAlgebra R M 0) := ⨆ i : ℕ, LinearMap.range (ι R M 0) ^ i
  have hS : grading R M 0 0 = S := iSup_congr fun i => iSup_pos (by simp)
  have hSS : S * S ≤ S := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun j => (pow_add (LinearMap.range (ι R M 0)) i j).symm ▸ le_iSup _ (i + j)
  rw [hS, eq_top_iff]
  rintro a -
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R M 0) a
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Submodule.mem_iSup_of_mem 0 (by rw [pow_zero]; exact Submodule.algebraMap_mem r)
  | ι m =>
    exact Submodule.mem_iSup_of_mem 1 (by rw [pow_one]; exact LinearMap.mem_range_self (ι R M 0) m)
  | mul a b ha hb => rw [map_mul]; exact hSS (Submodule.mul_mem_mul ha hb)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end Shifted

section Codifferential

open QuasiSmooth

variable {k : Type u} [Field k]

/-- The self-intersection `{0} ×^L_{𝔸¹} {0}`, the zero function on `𝔸⁰`. -/
noncomputable abbrev selfInt : Unit → MvPolynomial Empty k := fun _ => 0

/-- The endomorphism `e ↦ a e` of `{0} ×^L_{𝔸¹} {0}` (identity on `𝔸⁰`). -/
noncomputable def scaleHom (a : k) : ZeroLocusHom (selfInt (k := k)) (selfInt (k := k)) where
  map e := e.elim
  coeff _ _ := C a
  bind₁_map_eq _ := by simp

/-- The `k`-point `ξ` of `Sing(Z₂)_{Z₁} = 𝔸¹` for `scaleHom a`. -/
noncomputable def evalScale (a ξ : k) : SingPullbackRing (scaleHom a) →+* k :=
  Ideal.Quotient.lift _ (aeval (Sum.elim (fun e : Empty => e.elim) fun _ => ξ)).toRingHom
    fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker _)).mpr ?_ (show p ∈ Ideal.span _ from hp)
      rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
      · simp
      · exact i.elim

/-- For `e ↦ a e` on `{0} ×^L_{𝔸¹} {0}`, the singular codifferential
`Sing(f) : 𝔸¹ → 𝔸¹` is `ξ ↦ a ξ` (the transpose of `c = a` on `H^{-1}` of the cotangent complex). -/
theorem evalScale_singCodiff (a ξ : k) :
    evalScale a ξ (singCodiff (scaleHom a) (Ideal.Quotient.mk _ (X (Sum.inr ())))) = a * ξ := by
  change aeval (Sum.elim (fun e : Empty => e.elim) fun _ => ξ)
    (singCodiffAmbient (scaleHom a) (X (Sum.inr ()))) = a * ξ
  simp [singCodiffAmbient, scaleHom]

/-- The identity morphism of a derived zero locus, `φ = id`, `c = 1`. -/
noncomputable def idHom {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ k) : ZeroLocusHom f f where
  map := X
  coeff j l := if j = l then 1 else 0
  bind₁_map_eq j := by simp [bind₁_X_left]

/-- Degenerate case: the singular codifferential of the identity fixes the fibre coordinates
`y_l` of `Sing(Z)`. -/
theorem singCodiff_idHom {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ k) (l : τ) :
    singCodiff (idHom f) (Ideal.Quotient.mk _ (X (Sum.inr l))) =
      Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  change Ideal.Quotient.mk _ (singCodiffAmbient (idHom f) (X (Sum.inr l))) = _
  congr 1
  simp [singCodiffAmbient, idHom, apply_ite (rename (R := k) (@Sum.inl σ τ))]

/-- Example: the scaling `x ↦ 2x` of the derived double point `Z = 𝔸¹ ×^L_{𝔸¹} {0}` over `ℚ`,
the derived zero locus of `x²` (the derived fibre of `x ↦ x²`), as a map of Koszul algebras
`x ↦ 2x`, `e ↦ 4e` (`(2x)² = 4x²`). -/
noncomputable def doublePointScale :
    ZeroLocusHom (fun _ : Unit => (X () ^ 2 : MvPolynomial Unit ℚ)) fun _ : Unit => X () ^ 2 where
  map _ := C 2 * X ()
  coeff _ _ := C 4
  bind₁_map_eq _ := by
    rw [map_pow, bind₁_X_right, Finset.univ_unique, Finset.sum_singleton, mul_pow, ← C_pow]
    norm_num

end Codifferential

end AlgebraicGeometry

namespace CochainComplex

variable {k : Type u} [Field k]

/-- The cochains of the 2-sphere reduced to its top class, `k` in degree `2`. -/
noncomputable abbrev sphereTop : CochainComplex (ModuleCat.{u} k) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 2).obj (ModuleCat.of k k)

/-- The orientation of the sphere, the identity trace. -/
noncomputable def sphereOrientation : (sphereTop (k := k)).SurfaceOrientation where
  trace := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 (ModuleCat.of k k)).hom
  d_comp_trace := by simp [HomologicalComplex.single_obj_d]
  surjective_trace r := ⟨⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2
    (ModuleCat.of k k)).inv.hom r, by simp [HomologicalComplex.single_obj_d]⟩,
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 (ModuleCat.of k k)).inv_hom_id_apply r⟩
  ker_trace_inf_ker_le := by
    rintro x ⟨hx, -⟩
    have hx0 : x = 0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2
      (ModuleCat.of k k)).toLinearEquiv.injective
        ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    rw [hx0]; exact Submodule.zero_mem _

/-- For the sphere, `C*(S²)[1] → k[-1]` is an isomorphism in degree `1`, where `H²(S²)[1]`
sits (the orientation identifies `H²(S²; k)` with `k`). -/
theorem isIso_locGaToShiftedLine_sphere :
    IsIso ((sphereOrientation (k := k)).locGaToShiftedLine.f 1) := by
  change IsIso ((HomologicalComplex.mkHomToSingle (sphereOrientation (k := k)).trace
    fun i _ => by simp [HomologicalComplex.single_obj_d]).f 2)
  rw [HomologicalComplex.mkHomToSingle_f]
  simp only [sphereOrientation, Iso.hom_inv_id]
  all_goals infer_instance

/-- Non-instance: the cochains of two disjoint spheres (`H² = k²`, two top cells) carry no
orientation: no trace `k² → k` identifies `H²` with `k`. -/
theorem isEmpty_surfaceOrientation_twoSpheres :
    IsEmpty (SurfaceOrientation ((HomologicalComplex.single (ModuleCat.{u} k)
      (ComplexShape.up ℤ) 2).obj (ModuleCat.of k (k × k)))) := by
  refine ⟨fun o => ?_⟩
  let t : k × k →ₗ[k] k := o.trace.hom
  have hinj (w : k × k) (hw : t w = 0) : w = 0 := by
    have := o.ker_trace_inf_ker_le ⟨LinearMap.mem_ker.mpr hw,
      LinearMap.mem_ker.mpr (by rw [HomologicalComplex.single_obj_d]; rfl)⟩
    simp [HomologicalComplex.single_obj_d] at this
    exact (Submodule.mem_bot k).mp this
  have h : t (t (0, 1), -t (1, 0)) = 0 := by
    have e : ((t (0, 1), -t (1, 0)) : k × k) = t (0, 1) • (1, 0) + (-t (1, 0)) • (0, 1) := by
      ext <;> simp
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hα : t (1, 0) = 0 := by simpa using congrArg Prod.snd (hinj _ h)
  simpa using congrArg Prod.fst (hinj _ hα)

/-- The acyclic complex `k --id--> k` in degrees `2, 3` (`H² = 0`, quasi-isomorphic to the
cochains of the empty surface). -/
noncomputable abbrev acyclicTwoThree : CochainComplex (ModuleCat.{u} k) ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of k k)) (show (ComplexShape.up ℤ).Rel 2 3 from rfl)

/-- Non-instance: an acyclic complex (`k --id--> k` in degrees `2, 3`, `H² = 0` although
`C²/dC¹ = k`) carries no orientation: the trace sees only `H²`. -/
theorem isEmpty_surfaceOrientation_acyclic :
    IsEmpty (SurfaceOrientation (acyclicTwoThree (k := k))) := by
  refine ⟨fun o => ?_⟩
  obtain ⟨⟨v, hv⟩, h⟩ := o.surjective_trace 1
  have hd : (acyclicTwoThree (k := k)).d 2 3 = (HomologicalComplex.doubleXIso₀ _ _).hom ≫
      (HomologicalComplex.doubleXIso₁ _ _ (by decide)).inv :=
    (HomologicalComplex.double_d _ _ (by decide)).trans (by rw [Category.id_comp])
  have hv0 : v = 0 := by
    have hinj : Function.Injective ((acyclicTwoThree (k := k)).d 2 3).hom := by
      rw [hd]
      exact ((ModuleCat.mono_iff_injective _).mp inferInstance)
    exact hinj ((LinearMap.mem_ker.mp hv).trans (map_zero _).symm)
  subst hv0
  simp at h

end CochainComplex

namespace LieModuleCat

open ModuleCat TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {L : Type u} [LieRing L] [LieAlgebra k L]

/-- `𝔥` acts on a tensor product of `𝔥`-modules by the Leibniz rule (primitive coproduct
`x ↦ x ⊗ 1 + 1 ⊗ x`), not on one factor and not trivially. -/
theorem ι_smul_tmul (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) (x : L) (m : M)
    (n : N) : UniversalEnvelopingAlgebra.ι k x • @id (tensorObj k L M N) (m ⊗ₜ[k] n) =
      ((UniversalEnvelopingAlgebra.ι k x • m) ⊗ₜ[k] n +
        m ⊗ₜ[k] (UniversalEnvelopingAlgebra.ι k x • n) : M ⊗[k] N) := by
  change (UniversalEnvelopingAlgebra.lift k (L := L) (A := Module.End k (M ⊗[k] N)) _)
    (UniversalEnvelopingAlgebra.ι k x) (m ⊗ₜ[k] n) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- `𝔥` acts trivially on the unit of `𝔥-mod`. -/
theorem ι_smul_unitObj (x : L) (r : unitObj k L) : UniversalEnvelopingAlgebra.ι k x • r = 0 := by
  change UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k) (UniversalEnvelopingAlgebra.ι k x) *
    @id k r = 0
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  simp

/-- Agreement: the `k`-scalar action on `oblv_𝔥` of the tensor product `M ⊗ N` coincides with
its own `k`-module structure as `M ⊗[k] N` (the fibre functor is monoidal on objects). -/
theorem algebraMap_smul_tensorObj (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) (c : k)
    (t : M ⊗[k] N) : c • @id ((oblv k L).obj (tensorObj k L M N)) t = (c • t : M ⊗[k] N) := by
  change (UniversalEnvelopingAlgebra.lift k (L := L) (A := Module.End k (M ⊗[k] N)) _)
    (algebraMap k _ c) t = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

open MonoidalCategory

attribute [local instance] monoidalCategoryStruct monoidalCategory braidedCategory

/-- The symmetry of `𝔥-mod` (through the `SymmetricCategory` instance) is the swap
`m ⊗ n ↦ n ⊗ m`, with no sign or twist. -/
theorem braiding_hom_tmul (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) (m : M)
    (n : N) : (β_ M N).hom.hom (show (M ⊗ N : ModuleCat.{u} _) from m ⊗ₜ[k] n) =
      show (N ⊗ M : ModuleCat.{u} _) from n ⊗ₜ[k] m :=
  rfl

/-- `𝔥` acts on the monoidal tensor `M ⊗ N` of `𝔥-mod` by the Leibniz rule
`x(m ⊗ n) = xm ⊗ n + m ⊗ xn`. -/
theorem ι_smul_tensorObj_tmul (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) (x : L)
    (m : M) (n : N) :
    UniversalEnvelopingAlgebra.ι k x • (show (M ⊗ N : ModuleCat.{u} _) from m ⊗ₜ[k] n) =
      show (M ⊗ N : ModuleCat.{u} _) from
        ((UniversalEnvelopingAlgebra.ι k x • m) ⊗ₜ[k] n +
          m ⊗ₜ[k] (UniversalEnvelopingAlgebra.ι k x • n) : M ⊗[k] N) := by
  change (UniversalEnvelopingAlgebra.lift k (L := L) (A := Module.End k (M ⊗[k] N)) _)
    (UniversalEnvelopingAlgebra.ι k x) (m ⊗ₜ[k] n) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Degenerate case: the left unitor of `𝔥-mod` sends `c ⊗ m` (`c` in the unit `k`) to `c • m`. -/
theorem leftUnitor_hom_tmul (M : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) (c : k)
    (m : M) :
    (λ_ M).hom.hom (show (𝟙_ _ ⊗ M : ModuleCat.{u} _) from (c : k) ⊗ₜ[k] m) =
      algebraMap k (UniversalEnvelopingAlgebra k L) c • m :=
  rfl

/-- Degenerate case: the monoidal tensor of two trivial `𝔥`-modules is trivial. -/
theorem ι_smul_tensorObj_of_trivial (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L))
    (hM : ∀ (x : L) (m : M), UniversalEnvelopingAlgebra.ι k x • m = 0)
    (hN : ∀ (x : L) (n : N), UniversalEnvelopingAlgebra.ι k x • n = 0) (x : L)
    (t : (M ⊗ N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L))) :
    UniversalEnvelopingAlgebra.ι k x • t = 0 := by
  refine TensorProduct.induction_on (motive := fun t : M ⊗[k] N =>
    UniversalEnvelopingAlgebra.ι k x • (show (M ⊗ N : ModuleCat.{u} _) from t) = 0) t
    (smul_zero (A := (M ⊗ N : ModuleCat.{u} _)) _) (fun m n => ?_) fun a b ha hb => ?_
  · rw [ι_smul_tensorObj_tmul, hM, hN, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero]
    rfl
  · exact (smul_add (A := (M ⊗ N : ModuleCat.{u} _)) _ a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

end LieModuleCat

