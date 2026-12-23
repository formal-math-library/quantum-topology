import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Maximal.Topology

universe u

open CategoryTheory TensorProduct AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SimpleSanity

/-- `SL_n` as a group functor: `SL_n(R)` for a `K`-algebra `R`. -/
def specialLinear (K : Type u) [Field K] (n : ℕ) : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin n) R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map φ.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G × G` as a group functor: `(G × G)(R) = G(R) × G(R)`. -/
def prodSelf {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (G.obj R × G.obj R)
  map φ := GrpCat.ofHom ((G.map φ).hom.prodMap (G.map φ).hom)
  map_id R := by
    ext x <;> simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_id, Prod.map_id, id_eq, MonoidHom.id_apply]
  map_comp f g := by
    ext x <;> simp only [Functor.map_comp, GrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_prodMap, MonoidHom.coe_comp, Prod.map_fst, Prod.map_snd, Function.comp_apply]

/-- The first factor `G → G × G`, `x ↦ (x, 1)`. -/
def inlProdSelf {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : G ⟶ prodSelf G where
  app R := GrpCat.ofHom (MonoidHom.inl _ _)
  naturality _ _ φ := by
    ext x
    exact Prod.ext rfl (map_one (G.map φ).hom).symm

/-- The first projection `G × G → G`, `(x, y) ↦ x`. -/
def fstProdSelf {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : prodSelf G ⟶ G where
  app R := GrpCat.ofHom (MonoidHom.fst _ _)

/-- `(x, y) ↦ x` retracts `x ↦ (x, 1)`. -/
theorem inlProdSelf_comp_fst {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    inlProdSelf G ≫ fstProdSelf G = 𝟙 G := rfl

/-- `G × 1 ⊆ G × G` as a smooth connected normal subgroup, for `G` smooth and connected: a closed
embedding through the retraction `pr_1`, normal as the kernel of `pr_2`. -/
def inlProdSelfSubgroup {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] [(prodSelf G ⋙ forget GrpCat).IsCorepresentable]
    (hs : IsSmooth G) (hc : IsConnected G) : SmoothConnectedNormalSubgroup (prodSelf G) where
  group := G
  ι := inlProdSelf G
  isClosedEmbedding := ReductiveExample.isClosedEmbedding_of_comp_eq_id _ _
    (inlProdSelf_comp_fst G)
  isSmooth := hs
  isConnected := hc
  normal R := by
    change (MonoidHom.inl (G.obj R) (G.obj R)).range.Normal
    have : (MonoidHom.inl (G.obj R) (G.obj R)).range = (MonoidHom.snd (G.obj R) (G.obj R)).ker := by
      ext ⟨p, q⟩
      refine ⟨fun ⟨x, hx⟩ => ?_, fun hq => ⟨p, Prod.ext rfl (MonoidHom.mem_ker.1 hq).symm⟩⟩
      rw [MonoidHom.mem_ker, ← hx]
      rfl
    rw [this]
    exact MonoidHom.normal_ker _

/-- `(𝔾_m)_K(R) = Rˣ` for every `K`-algebra `R`. -/
theorem baseChange_multiplicativeGroup_obj (k K : Type u) [Field k] [Field K] [Algebra k K]
    (R : CommAlgCat.{u} K) : Nonempty ((restrictBase K (multiplicativeGroup k)).obj R ≃* Rˣ) :=
  ⟨MulEquiv.refl _⟩

/-- `(𝔾_m)_K` acts on a `K`-algebra map `φ : R → S` by `Units.map φ`. -/
theorem baseChange_multiplicativeGroup_map (k K : Type u) [Field k] [Field K] [Algebra k K]
    {R S : CommAlgCat.{u} K} (φ : R ⟶ S) (t : Rˣ) :
    ((show Sˣ from ((restrictBase K (multiplicativeGroup k)).map φ).hom t) : S) = φ.hom (t : R) :=
  rfl

/-- `i² ≠ 1` in `ℂˣ`. -/
lemma units_I_sq_ne_one : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 ≠ 1 := fun h => by
  have := congrArg Units.val h
  simp [Complex.I_sq] at this
  norm_num at this

/-- `i⁴ = 1` in `ℂˣ`. -/
lemma units_I_pow_four : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1 :=
  Units.ext (by simp [Complex.I_pow_four])

/-- `𝔾_m(ℂ)` over `ℝ` contains `i`, of order `4` (`𝔾_m(ℝ) = ℝˣ` has no such element). -/
theorem exists_points_multiplicativeGroup_complex :
    ∃ x : valueGroup (multiplicativeGroup ℝ) ℂ, x ^ 2 ≠ 1 ∧ x ^ 4 = 1 :=
  ⟨(Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ), units_I_sq_ne_one, units_I_pow_four⟩

/-- Base change along the identity of `k` gives back `G(R)` for every `k`-algebra `R`. -/
theorem baseChange_self_obj {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (R : Type u) [CommRing R] [Algebra k R] :
    Nonempty ((restrictBase k G).obj (CommAlgCat.of k R) ≃* G.obj (CommAlgCat.of k R)) := by
  have h : (CommAlgCat.restrictScalarsAlgebraMap k k).obj (CommAlgCat.of k R) =
      CommAlgCat.of k R :=
    congrArg (fun i => @CommAlgCat.of k _ R _ i) (Algebra.algebra_ext _ _ fun _ => rfl)
  exact ⟨(G.mapIso (eqToIso h)).groupIsoToMulEquiv⟩

/-- `𝔾_m(K) = Kˣ`. -/
theorem points_multiplicativeGroup (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Nonempty (valueGroup (multiplicativeGroup k) K ≃* Kˣ) :=
  ⟨MulEquiv.refl _⟩

/-- `(𝔾_m)_{L/F}(F) = (L ⊗_F F)ˣ ≅ Lˣ`. -/
theorem weilRestrictionMultiplicativeGroup_obj_self (F L : Type u) [Field F] [Field L]
    [Algebra F L] :
    Nonempty ((weilRestrictionMultiplicativeGroup F L).obj (CommAlgCat.of F F) ≃* Lˣ) :=
  ⟨Units.mapEquiv (Algebra.TensorProduct.rid F F L).toMulEquiv⟩

/-- `(𝔾_m)_{ℂ/ℝ}(ℝ) ≅ ℂˣ` contains an element of order `4` (`ℝˣ` does not). -/
theorem exists_weilRestriction_real_complex :
    ∃ x : (weilRestrictionMultiplicativeGroup ℝ ℂ).obj (CommAlgCat.of ℝ ℝ),
      x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
  obtain ⟨e⟩ := weilRestrictionMultiplicativeGroup_obj_self ℝ ℂ
  refine ⟨e.symm (Units.mk0 Complex.I Complex.I_ne_zero), fun h => units_I_sq_ne_one ?_, ?_⟩
  · simpa using congrArg e h
  · rw [← map_pow, units_I_pow_four, map_one]

/-- `(𝔾_m)_{F/F} = 𝔾_m`: `(F ⊗_F R)ˣ ≅ Rˣ`. -/
theorem weilRestrictionMultiplicativeGroup_self (F : Type u) [Field F] (R : CommAlgCat.{u} F) :
    Nonempty ((weilRestrictionMultiplicativeGroup F F).obj R ≃* Rˣ) :=
  ⟨Units.mapEquiv (Algebra.TensorProduct.lid F R).toMulEquiv⟩

/-- The standard representation of `𝔾_m` on `k`: `t ↦ t · id`. -/
def stdRep (k : Type u) [Field k] : Representation (multiplicativeGroup k) k where
  app R := GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[k] k))).toMonoidHom)
  naturality R S φ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (LinearMap.ext fun x => ?_))
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change φ.hom (Units.val (α := R) t) • (s ⊗ₜ[k] v) = Module.End.baseChangeAlgHom φ.hom
        (algebraMap R (Module.End R (R ⊗[k] k)) (Units.val (α := R) t)) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The identity character `χ(t) = t` of `𝔾_m`, over `K`. -/
def stdChar (k K : Type u) [Field k] [Field K] [Algebra k K] :
    CommAlgCat.restrictScalarsAlgebraMap k K ⋙ multiplicativeGroup k ⟶ multiplicativeGroup K where
  app R := 𝟙 _

/-- The trivial character `χ(t) = 1` of `𝔾_m`, over `K`. -/
def trivChar (k K : Type u) [Field k] [Field K] [Algebra k K] :
    CommAlgCat.restrictScalarsAlgebraMap k K ⋙ multiplicativeGroup k ⟶ multiplicativeGroup K where
  app R := GrpCat.ofHom 1
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun t => by simp [multiplicativeGroup])

/-- The standard representation of `𝔾_m` has weight `χ(t) = t` on all of `K ⊗ k`. -/
theorem weightSpace_stdChar (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (stdRep k).weightSpace K (stdChar k K) = ⊤ := by
  exact eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun R => (Submodule.mem_iInf _).2
    fun t => LinearMap.mem_ker.2 (sub_self _)

/-- `R ⊗_k k → R` after `K ⊗_k k → R ⊗_k k` is `K ⊗_k k ≅ K → R`. -/
lemma rid_rTensor {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra K R]
    [Algebra k R] [IsScalarTower k K R] (v : K ⊗[k] k) :
    AlgebraTensorModule.rid k R R (AlgebraTensorModule.rTensor k k (Algebra.linearMap K R) v) =
      algebraMap K R (TensorProduct.rid k K v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k K R, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A vector of weight `1` for the standard representation is killed by `t - 1`, `t ∈ Rˣ`. -/
lemma sub_one_mul_eq_zero {k K : Type u} [Field k] [Field K] [Algebra k K] {v : K ⊗[k] k}
    (hv : v ∈ (stdRep k).weightSpace K (trivChar k K)) (R : CommAlgCat.{u} K) (t : Rˣ) :
    ((t : R) - 1) * algebraMap K R (TensorProduct.rid k K v) = 0 := by
  let _ : Algebra k R := Algebra.compHom R (algebraMap k K)
  have _ : IsScalarTower k K R := .of_algebraMap_eq' rfl
  have h : (Units.val (α := R) t) • AlgebraTensorModule.rTensor k k (Algebra.linearMap K R) v -
      (1 : R) • AlgebraTensorModule.rTensor k k (Algebra.linearMap K R) v = 0 :=
    LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv R) t)
  have h' := congrArg (AlgebraTensorModule.rid k R R) h
  rw [map_sub, map_smul, map_smul, rid_rTensor, map_zero, smul_eq_mul, smul_eq_mul] at h'
  rw [sub_mul, h']

/-- The trivial character has weight space `0` in the standard representation: tested at the
point `1 + ε ∈ 𝔾_m(K[ε])` (over `𝔽_2` the `K`-points alone would not detect it). -/
theorem weightSpace_trivChar (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (stdRep k).weightSpace K (trivChar k K) = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  let u : (DualNumber K)ˣ := ⟨1 + DualNumber.eps, 1 - DualNumber.eps,
    by simp only [mul_sub, add_mul, one_mul, mul_one, DualNumber.eps_mul_eps]; abel,
    by simp only [sub_mul, mul_add, one_mul, mul_one, DualNumber.eps_mul_eps]; abel⟩
  have h : (1 + DualNumber.eps - 1 : DualNumber K) * TrivSqZeroExt.inl (TensorProduct.rid k K v) =
      0 := sub_one_mul_eq_zero hv (CommAlgCat.of K (DualNumber K)) u
  have h2 : TensorProduct.rid k K v = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  exact (Submodule.mem_bot K).2 ((TensorProduct.rid k K).map_eq_zero_iff.1 h2)

/-- The identity character occurs in the standard representation; the trivial one does not. -/
theorem weightOccurs_std (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (stdRep k).WeightOccurs K (stdChar k K) ∧ ¬ (stdRep k).WeightOccurs K (trivChar k K) := by
  refine ⟨?_, fun h => h (weightSpace_trivChar k K)⟩
  rw [Representation.WeightOccurs, weightSpace_stdChar]
  exact top_ne_bot

end AlgebraicGeometry.AffineGroupScheme.SimpleSanity

namespace AlgebraicGeometry.SimpleSanity

variable (k : Type u) [Field k]

/-- A field is geometrically reduced over itself. -/
instance : Algebra.IsGeometricallyReduced k k :=
  (Algebra.isGeometricallyReduced_field_iff k k).2 <| isReduced_of_injective
    (Algebra.TensorProduct.rid k k (AlgebraicClosure k)).toRingEquiv.toRingHom
    (Algebra.TensorProduct.rid k k (AlgebraicClosure k)).injective

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance 2000] Module.Free.of_subsingleton

/-- `P(0) = ∅`: with no basis vectors every polynomial has degree `0`, so the irrelevant ideal is
`0`, contained in every homogeneous prime. -/
theorem isEmpty_projectiveSpace_zero : IsEmpty (projectiveSpace k PUnit.{u + 1}) := by
  have : IsEmpty (Module.Free.ChooseBasisIndex k PUnit.{u + 1}) :=
    ⟨fun i => (Module.Free.chooseBasis k PUnit).ne_zero i (Subsingleton.elim _ _)⟩
  refine ⟨fun x => ProjectiveSpectrum.not_irrelevant_le (𝒜 := MvPolynomial.homogeneousSubmodule
    (Module.Free.ChooseBasisIndex k PUnit.{u + 1}) k) x fun a ha => ?_⟩
  have hp : GradedRing.proj (MvPolynomial.homogeneousSubmodule
      (Module.Free.ChooseBasisIndex k PUnit.{u + 1}) k) 0 a =
      MvPolynomial.homogeneousComponent 0 a := MvPolynomial.decomposition.decompose'_apply a 0
  rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.eq_C_of_isEmpty] at hp
  rw [HomogeneousIdeal.mem_irrelevant_iff, hp] at ha
  rw [ha]
  exact zero_mem _

/-- `P(k)` is nonempty: the zero ideal of `k[X]` is a relevant homogeneous prime. -/
theorem nonempty_projectiveSpace_self : Nonempty (projectiveSpace k k) := by
  obtain ⟨i⟩ := (Module.Free.chooseBasis k k).index_nonempty
  refine ⟨({ asHomogeneousIdeal := ⊥, isPrime := ?_, not_irrelevant_le := fun h => ?_ } :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Module.Free.ChooseBasisIndex k k) k))⟩
  · rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  have hp : GradedRing.proj (MvPolynomial.homogeneousSubmodule
      (Module.Free.ChooseBasisIndex k k) k) 0 (MvPolynomial.X i) =
      MvPolynomial.homogeneousComponent 0 (MvPolynomial.X i) :=
    MvPolynomial.decomposition.decompose'_apply _ 0
  have hX : (MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex k k) k) ∈
      HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Module.Free.ChooseBasisIndex k k) k) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, hp, MvPolynomial.homogeneousComponent_zero,
      MvPolynomial.coeff_zero_X, map_zero]
  exact MvPolynomial.X_ne_zero i (Ideal.mem_bot.1
    (h hX : _ ∈ (⊥ : Ideal (MvPolynomial (Module.Free.ChooseBasisIndex k k) k))))

end AlgebraicGeometry.SimpleSanity

namespace Representation.SimpleSanity

/-- The contragredient of the standard representation of `GL(V)` is `g ↦ ᵗg⁻¹` in dual bases. -/
theorem dual_standard_toMatrix {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (g : LinearMap.GeneralLinearGroup k V) :
    LinearMap.toMatrix b.dualBasis b.dualBasis (Representation.dual (Units.coeHom (V →ₗ[k] V)) g) =
      (LinearMap.toMatrix b b (Units.val g⁻¹)).transpose := by
  rw [Representation.dual_apply, LinearMap.toMatrix_transpose]
  rfl

/-- A representation preserving a nondegenerate bilinear form is self-dual. -/
theorem isSelfDual_of_bilinForm {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) : ρ.IsSelfDual := by
  refine ⟨.mk (B.toDual hB) fun g => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  change B (ρ g x) y = B x (ρ g⁻¹ y)
  have hy : ρ g (ρ g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← hρ g x (ρ g⁻¹ y), hy]

/-- The character `n ↦ 2ⁿ` of `ℤ` on `ℚ`. -/
def twoPow : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := (2 : ℚ) ^ (Multiplicative.toAdd n) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [zpow_add₀ (two_ne_zero (α := ℚ)), mul_comm]

/-- `n ↦ 2ⁿ` is not self-dual: its contragredient is `n ↦ 2⁻ⁿ`. -/
theorem not_isSelfDual_twoPow : ¬ twoPow.IsSelfDual := by
  rintro ⟨φ⟩
  set e := φ.toLinearEquiv
  have he : ∀ g, e.toLinearMap ∘ₗ twoPow g = twoPow.dual g ∘ₗ e.toLinearMap := φ.isIntertwining'
  have h1 : e 2 1 = 2⁻¹ * e 1 1 := by
    simpa [twoPow, Module.Dual.transpose_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun (he (.ofAdd 1)) 1) 1
  have h2 : e 2 = (2 : ℚ) • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h2, LinearMap.smul_apply, smul_eq_mul] at h1
  have ha : e 1 1 = 0 := by linarith
  have he1 : e 1 = 0 := LinearMap.ext fun y => by simpa [ha] using (e 1).map_smul y 1
  exact one_ne_zero (e.map_eq_zero_iff.1 he1)

end Representation.SimpleSanity

namespace Representation.SimpleSanity

/-- The contragredient of the trivial representation is trivial. -/
theorem dual_trivial (k G V : Type*) [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V] :
    (Representation.trivial k G V).dual = Representation.trivial k G (Module.Dual k V) := by
  ext g f v
  rfl

/-- The trivial one-dimensional representation is self-dual, through `k ≃ k∨`. -/
theorem isSelfDual_trivial (k G : Type*) [CommSemiring k] [Group G] :
    (Representation.trivial k G k).IsSelfDual :=
  ⟨.mk (LinearMap.ringLmapEquivSelf k k k).symm fun _ => by ext; rfl⟩

end Representation.SimpleSanity

namespace AlgebraicGeometry.AffineGroupScheme.SimpleSanity

open AffineGroupScheme.Representation

/-- The trivial representation of a group functor on `V`. -/
def trivRep {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (V : Type u)
    [AddCommGroup V] [Module k V] : AffineGroupScheme.Representation G V where
  app _ := GrpCat.ofHom 1
  naturality _ _ φ := by
    ext
    exact (map_one ((Module.generalLinearGroupFunctor k V).map φ).hom).symm

/-- The defining pairing identity of the contragredient: `⟨ρ∨(g) ξ, x⟩ = ⟨ξ, ρ(g⁻¹) x⟩` for
`ξ ∈ R ⊗ V∨` and `x ∈ R ⊗ V`, at every `k`-algebra `R` and `g ∈ G(R)`. -/
theorem dualBaseChange_dualApp {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    (ρ : AffineGroupScheme.Representation G V) (R : CommAlgCat.{u} k) (g : G.obj R)
    (x : R ⊗[k] Module.Dual k V) :
    dualBaseChange R (ρ.dualApp R g x) = dualBaseChange R x ∘ₗ ((ρ.app R).hom g⁻¹).val := by
  ext y
  simp only [dualApp, _root_.Representation.dual_apply, LinearEquiv.conj_apply,
    LinearEquiv.symm_symm, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, Module.Dual.transpose_apply,
    LinearEquiv.apply_symm_apply, AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_comp,
    curry_apply, LinearMap.coe_restrictScalars, map_inv]
  rw [← map_inv]
  rfl

/-- Naturality of the contragredient: `dualApp` commutes with base change along `φ : R → S`. -/
theorem baseChangeAlgHom_dualApp {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    (ρ : AffineGroupScheme.Representation G V) {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : G.obj R) :
    Module.End.baseChangeAlgHom φ.hom (ρ.dualApp R g) = ρ.dualApp S (G.map φ g) := by
  have hρ : ∀ h : G.obj R,
      Units.val (α := Module.End S (S ⊗[k] V)) ((ρ.app S).hom (G.map φ h)) =
        Module.End.baseChangeAlgHom φ.hom (Units.val (α := Module.End R (R ⊗[k] V))
          ((ρ.app R).hom h)) := fun h =>
    congrArg Units.val (congrArg (fun F => F.hom h) (ρ.naturality φ))
  ext f : 3
  apply (dualBaseChange (V := V) S).injective
  ext y : 3
  simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars]
  rw [dualBaseChange_dualApp, LinearMap.comp_apply, ← map_inv, hρ]
  simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.liftBaseChange_tmul, one_smul, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.coe_restrictScalars]
  have h1 : ∀ (W : Type u) [AddCommGroup W] [Module k W] (w : W),
      (1 : S) ⊗ₜ[k] w = φ.hom.toLinearMap.rTensor W (1 ⊗ₜ w) := fun W _ _ w => by
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  rw [h1 V y, dualBaseChange_rTensor, h1 (Module.Dual k V) f, dualBaseChange_rTensor,
    dualBaseChange_dualApp, LinearMap.comp_apply]

/-- The contragredient of the trivial representation of a group functor is trivial. -/
theorem dual_trivRep {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (V : Type u)
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V] :
    (trivRep G V).dual = trivRep G (Module.Dual k V) := by
  ext R g : 4
  refine Units.ext (LinearMap.ext fun x => (dualBaseChange (V := V) R).injective ?_)
  change dualBaseChange R ((trivRep G V).dualApp R g x) = dualBaseChange R x
  rw [dualBaseChange_dualApp]
  rfl

/-- If `ρ(g)` is the scalar `t`, then `ρ∨(g)` is the scalar `t⁻¹`. -/
theorem dual_app_of_scalar {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    (ρ : AffineGroupScheme.Representation G V) {R : CommAlgCat.{u} k} (g : G.obj R) (t : Rˣ)
    (h : ((ρ.app R).hom g).val = algebraMap R (Module.End R (R ⊗[k] V)) t) :
    ((ρ.dual.app R).hom g).val = algebraMap R (Module.End R (R ⊗[k] Module.Dual k V)) ↑t⁻¹ := by
  have hinv : ((ρ.app R).hom g⁻¹).val = algebraMap R (Module.End R (R ⊗[k] V)) ↑t⁻¹ := by
    rw [map_inv]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← map_mul, Units.mul_inv, map_one]
  refine LinearMap.ext fun x => (dualBaseChange (V := V) R).injective ?_
  change dualBaseChange R (ρ.dualApp R g x) = _
  rw [dualBaseChange_dualApp, hinv]
  ext y
  simp [Module.algebraMap_end_apply]

/-- The contragredient of the standard representation of `𝔾_m` on `k` is `t ↦ t⁻¹`. -/
theorem dual_stdRep_app (k : Type u) [Field k] (R : CommAlgCat.{u} k) (t : Rˣ) :
    (((stdRep k).dual.app R).hom t).val =
      algebraMap R (Module.End R (R ⊗[k] Module.Dual k k)) ↑t⁻¹ :=
  dual_app_of_scalar (V := k) (stdRep k) (R := R) t t rfl

/-- The standard representation of `GL_V`: its contragredient preserves the pairing,
`⟨ρ∨(g) ξ, g x⟩ = ⟨ξ, x⟩` on `R ⊗ V∨` and `R ⊗ V`. -/
theorem dual_id_pairing {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (R : CommAlgCat.{u} k)
    (g : (Module.generalLinearGroupFunctor k V).obj R) (ξ : R ⊗[k] Module.Dual k V)
    (x : R ⊗[k] V) :
    dualBaseChange R ((((AffineGroupScheme.Representation.dual
      (𝟙 (Module.generalLinearGroupFunctor k V))).app R).hom g).val ξ)
        (Units.val (α := Module.End R (R ⊗[k] V)) g x) = dualBaseChange R ξ x := by
  change dualBaseChange R (AffineGroupScheme.Representation.dualApp _ R g ξ) _ = _
  rw [dualBaseChange_dualApp, LinearMap.comp_apply]
  congr 1
  change Units.val (α := Module.End R (R ⊗[k] V)) g⁻¹
    (Units.val (α := Module.End R (R ⊗[k] V)) g x) = x
  exact LinearMap.congr_fun (Units.inv_mul (α := Module.End R (R ⊗[k] V)) g) x

/-- The trivial representation of a group functor on `k` is self-dual. -/
theorem isSelfDual_trivRep_self {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    (trivRep G k).IsSelfDual := by
  refine ⟨(LinearMap.ringLmapEquivSelf k k k).symm, fun R g => ?_⟩
  rw [dual_trivRep]
  rfl

/-- The pairing `R ⊗ V∨ × R ⊗ V → R` of `R ⊗ e`, `e = B.toDual : V ≃ V∨`, is `B.baseChange R`. -/
theorem dualBaseChange_baseChange_toDual {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate)
    (R : Type u) [CommRing R] [Algebra k R] (x y : R ⊗[k] V) :
    dualBaseChange R ((B.toDual hB).baseChange k R V (Module.Dual k V) x) y =
      B.baseChange R x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b w =>
      rw [LinearEquiv.baseChange_tmul, dualBaseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearMap.BilinForm.toDual_def, Algebra.smul_def]
      ring

/-- For group functors, a representation `ρ : G → GL_V`, `V` finite-dimensional,
preserving a nondegenerate bilinear form `B` after every base change (`B_R(ρ(g) x, ρ(g) y) =
B_R(x, y)` for all `R` and `g ∈ G(R)`) is self-dual, through `e = B.toDual : V ≃ V∨`. -/
theorem isSelfDual_of_bilinForm_functor {k : Type u} [Field k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : AffineGroupScheme.Representation G V) (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate)
    (hρ : ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x y : R ⊗[k] V),
      B.baseChange R (((ρ.app R).hom g).val x) (((ρ.app R).hom g).val y) = B.baseChange R x y) :
    ρ.IsSelfDual := by
  refine ⟨B.toDual hB, fun R g => LinearMap.ext fun x => (dualBaseChange (V := V) R).injective ?_⟩
  change dualBaseChange R ((B.toDual hB).baseChange k R V (Module.Dual k V)
      (((ρ.app R).hom g).val x)) =
    dualBaseChange R (ρ.dualApp R g ((B.toDual hB).baseChange k R V (Module.Dual k V) x))
  rw [dualBaseChange_dualApp]
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, dualBaseChange_baseChange_toDual, dualBaseChange_baseChange_toDual,
    ← hρ R g x, map_inv]
  congr 1
  exact (LinearMap.congr_fun (Units.mul_inv ((ρ.app R).hom g)) y).symm

/-- The standard representation of `GL_1 = 𝔾_m` on `ℚ` is not self-dual: at `t = 2`,
`(R ⊗ e)(2 x) = 2⁻¹ (R ⊗ e)(x)` forces `R ⊗ e = 0`. -/
theorem not_isSelfDual_stdRep_rat : ¬ (stdRep ℚ).IsSelfDual := by
  rintro ⟨e, he⟩
  have h := LinearMap.congr_fun (he (CommAlgCat.of ℚ ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  rw [dual_stdRep_app] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.algebraMap_end_apply] at h
  change e.baseChange ℚ ℚ ℚ _ ((2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) = _ at h
  rw [LinearEquiv.map_smul] at h
  have h0 : e.baseChange ℚ ℚ ℚ _ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    have h' : ((2 : ℚ) - 2⁻¹) • e.baseChange ℚ ℚ ℚ _ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
      rw [sub_smul, h]
      simp
    exact (smul_eq_zero.1 h').resolve_left (by norm_num)
  have h1 := congrArg (TensorProduct.rid ℚ ℚ) ((e.baseChange ℚ ℚ ℚ _).map_eq_zero_iff.1 h0)
  simp at h1

end AlgebraicGeometry.AffineGroupScheme.SimpleSanity

namespace AlgebraicGeometry.SimpleSanity

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The point of a line lies over `Spec k`: `pointOfLine L ≫ toSpec = 𝟙`, a `k`-point. -/
theorem pointOfLine_toSpec (k V : Type u) [Field k] [AddCommGroup V] [Module k V]
    (L : Projectivization k V) :
    projectiveSpace.pointOfLine L ≫ projectiveSpace.toSpec k V = 𝟙 _ := by
  rw [projectiveSpace.pointOfLine, projectiveSpace.toSpec]
  erw [Proj.fromOfGlobalSections_toSpecZero_assoc]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert toSpecΓ_SpecMap_ΓSpecIso_inv (.of k)
  ext a
  exact congrArg (Scheme.ΓSpecIso (.of k)).inv.hom (MvPolynomial.eval_C a)

/-- The lines-to-`k`-points statement: `pointOfLine` is injective, and its range is exactly the
`k`-points of `P(V)` over `Spec k` (the sections of `P(V) → Spec k`), for `V` finite-dimensional.
Stated, not proved: surjectivity needs the classification of morphisms `Spec k → Proj k[X_i]`
(a `k`-point lies in some `D₊(X_i)`, whose points are `Spec k[X_j/X_i]`), and injectivity the
comparison of two `fromOfGlobalSections` points. -/
def PointOfLineBijectiveTest (k V : Type u) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : Prop :=
  Function.Injective (projectiveSpace.pointOfLine (k := k) (V := V)) ∧
    Set.range (projectiveSpace.pointOfLine (k := k) (V := V)) =
      {x | x ≫ projectiveSpace.toSpec k V = 𝟙 _}

end AlgebraicGeometry.SimpleSanity

namespace AlgebraicGeometry.AffineGroupScheme.SimpleSanity

/-- `(𝔾_m)_ℝ` at the `ℝ`-algebra `ℂ` is `ℂˣ`, with an element of order `4`; the constant functor
`R ↦ 𝔾_m(ℝ) = ℝˣ` (no base change) has none. -/
theorem exists_baseChange_multiplicativeGroup_real_complex :
    ∃ x : (restrictBase ℝ (multiplicativeGroup ℝ)).obj (CommAlgCat.of ℝ ℂ),
      x ^ 2 ≠ 1 ∧ x ^ 4 = 1 :=
  ⟨(Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ), units_I_sq_ne_one, units_I_pow_four⟩

/-- The standard representation `t ↦ t · id` of `𝔾_m` on `ℚ`, written out, has weight `χ(t) = t`
on all of `ℚ ⊗ ℚ`; a weight space tested against `χ(t)⁻¹` is `0` there. -/
theorem weightSpace_stdChar_rat :
    AffineGroupScheme.Representation.weightSpace ℚ
      ({ app := fun R =>
          GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[ℚ] ℚ))).toMonoidHom)
         naturality := fun R S φ => by
          refine GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (LinearMap.ext fun x => ?_))
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul s v =>
            change φ.hom (Units.val (α := R) t) • (s ⊗ₜ[ℚ] v) = Module.End.baseChangeAlgHom φ.hom
              (algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) (Units.val (α := R) t)) (s ⊗ₜ v)
            simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
          | add x y hx hy => rw [map_add, map_add, hx, hy] } :
        AffineGroupScheme.Representation (multiplicativeGroup ℚ) ℚ)
      ({ app := fun R => 𝟙 _ } :
        CommAlgCat.restrictScalarsAlgebraMap ℚ ℚ ⋙ multiplicativeGroup ℚ ⟶
          multiplicativeGroup ℚ) = ⊤ :=
  weightSpace_stdChar ℚ ℚ

/-- The identity character `χ(t) = t` occurs in the standard representation of `𝔾_m` on `ℚ`,
written out. Catches an inverted occurrence test (`V_χ = 0`). -/
theorem weightOccurs_stdChar_rat :
    AffineGroupScheme.Representation.WeightOccurs ℚ
      ({ app := fun R =>
          GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[ℚ] ℚ))).toMonoidHom)
         naturality := fun R S φ => by
          refine GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (LinearMap.ext fun x => ?_))
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul s v =>
            change φ.hom (Units.val (α := R) t) • (s ⊗ₜ[ℚ] v) = Module.End.baseChangeAlgHom φ.hom
              (algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) (Units.val (α := R) t)) (s ⊗ₜ v)
            simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
          | add x y hx hy => rw [map_add, map_add, hx, hy] } :
        AffineGroupScheme.Representation (multiplicativeGroup ℚ) ℚ)
      ({ app := fun R => 𝟙 _ } :
        CommAlgCat.restrictScalarsAlgebraMap ℚ ℚ ⋙ multiplicativeGroup ℚ ⟶
          multiplicativeGroup ℚ) :=
  (weightOccurs_std ℚ ℚ).1

/-- The pairing identity `⟨ρ∨(g) ξ, g x⟩ = ⟨ξ, x⟩` for the standard representation of `GL_1` over
`ℚ`. Catches a contragredient replaced by the trivial representation. -/
theorem dual_id_pairing_rat (R : CommAlgCat.{0} ℚ)
    (g : (Module.generalLinearGroupFunctor ℚ ℚ).obj R) (ξ : R ⊗[ℚ] Module.Dual ℚ ℚ)
    (x : R ⊗[ℚ] ℚ) :
    AffineGroupScheme.Representation.dualBaseChange R
        ((((AffineGroupScheme.Representation.dual
          (𝟙 (Module.generalLinearGroupFunctor ℚ ℚ))).app R).hom g).val ξ)
        (Units.val (α := Module.End R (R ⊗[ℚ] ℚ)) g x) =
      AffineGroupScheme.Representation.dualBaseChange R ξ x :=
  dual_id_pairing R g ξ x

/-- The standard representation of `GL_1` over `ℚ` is not self-dual: at `g = 2`,
`(R ⊗ e)(2 x) = 2⁻¹ (R ⊗ e)(x)` forces `e = 0`. Catches a self-duality that forgets
equivariance. -/
theorem not_isSelfDual_id_rat :
    ¬ AffineGroupScheme.Representation.IsSelfDual
      (𝟙 (Module.generalLinearGroupFunctor ℚ ℚ) :
        AffineGroupScheme.Representation (Module.generalLinearGroupFunctor ℚ ℚ) ℚ) := by
  rintro ⟨e, he⟩
  let t : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
  let g : (Module.generalLinearGroupFunctor ℚ ℚ).obj (CommAlgCat.of ℚ ℚ) :=
    Units.map (algebraMap ℚ (Module.End ℚ (ℚ ⊗[ℚ] ℚ))).toMonoidHom t
  have h := LinearMap.congr_fun (he (CommAlgCat.of ℚ ℚ) g) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  rw [dual_app_of_scalar (V := ℚ) (𝟙 (Module.generalLinearGroupFunctor ℚ ℚ))
    (R := CommAlgCat.of ℚ ℚ) g t rfl] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.algebraMap_end_apply] at h
  change e.baseChange ℚ ℚ ℚ _ ((2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) = _ at h
  rw [LinearEquiv.map_smul] at h
  have h0 : e.baseChange ℚ ℚ ℚ _ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    have h' : ((2 : ℚ) - 2⁻¹) • e.baseChange ℚ ℚ ℚ _ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
      rw [sub_smul, h]
      simp [t]
    exact (smul_eq_zero.1 h').resolve_left (by norm_num)
  have h1 := congrArg (TensorProduct.rid ℚ ℚ) ((e.baseChange ℚ ℚ ℚ _).map_eq_zero_iff.1 h0)
  simp at h1

end AlgebraicGeometry.AffineGroupScheme.SimpleSanity

namespace AlgebraicGeometry.SimpleSanity

/-- `P(0) = ∅` over `ℚ`. Catches an off-by-one `P(V) = P^{dim V}`, whose `P(0)` is a point. -/
theorem isEmpty_projectiveSpace_zero_rat : IsEmpty (projectiveSpace ℚ PUnit.{1}) :=
  isEmpty_projectiveSpace_zero ℚ

end AlgebraicGeometry.SimpleSanity

namespace Representation.SimpleSanity

/-- The standard representation of `GL_1(ℚ) = (ℚ →ₗ ℚ)ˣ` on `ℚ` is not self-dual: at `g = 2`,
`e(2 x) = 2⁻¹ e(x)` forces `e = 0`. Catches a self-duality that forgets equivariance. -/
theorem not_isSelfDual_units_coeHom_rat :
    ¬ Representation.IsSelfDual
      (Units.coeHom (ℚ →ₗ[ℚ] ℚ) : Representation ℚ (ℚ →ₗ[ℚ] ℚ)ˣ ℚ) := by
  rintro ⟨φ⟩
  set e := φ.toLinearEquiv
  let g : (ℚ →ₗ[ℚ] ℚ)ˣ := ⟨(2 : ℚ) • LinearMap.id, (2⁻¹ : ℚ) • LinearMap.id,
    by ext; norm_num, by ext; norm_num⟩
  have he : e.toLinearMap ∘ₗ Units.coeHom (ℚ →ₗ[ℚ] ℚ) g =
      Representation.dual (Units.coeHom (ℚ →ₗ[ℚ] ℚ) : Representation ℚ (ℚ →ₗ[ℚ] ℚ)ˣ ℚ) g ∘ₗ
        e.toLinearMap :=
    φ.isIntertwining' g
  have h1 : e 2 1 = 2⁻¹ * e 1 1 := by
    have := LinearMap.congr_fun (LinearMap.congr_fun he 1) 1
    simpa [g, Module.Dual.transpose_apply] using this
  have h2 : e 2 = (2 : ℚ) • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h2, LinearMap.smul_apply, smul_eq_mul] at h1
  have ha : e 1 1 = 0 := by linarith
  have he1 : e 1 = 0 := LinearMap.ext fun y => by simpa [ha] using (e 1).map_smul y 1
  exact one_ne_zero (e.map_eq_zero_iff.1 he1)

end Representation.SimpleSanity

namespace AlgebraicGeometry.AffineGroupScheme.SimpleSanity

open AffineGroupScheme.Representation

/-- The identity of an affine group functor is a closed embedding. -/
theorem isClosedEmbedding_id_self {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ := by
    exact (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- `G` itself as a smooth connected normal subgroup of `G`, for `G` smooth and connected. -/
def selfSubgroup {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hs : IsSmooth G) (hc : IsConnected G) :
    SmoothConnectedNormalSubgroup G where
  group := G
  ι := 𝟙 G
  isClosedEmbedding := isClosedEmbedding_id_self G
  isSmooth := hs
  isConnected := hc
  normal R := by
    have : ((𝟙 G : G ⟶ G).app R).hom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    rw [this]
    infer_instance

/-- For `G` with `G ⋙ forget` corepresented by `A`, the points `G(K)` are the `k`-algebra maps
`A → K`. -/
def pointsEquivAlgHom {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    {A : CommAlgCat.{u} k} (hA : (G ⋙ forget GrpCat).CorepresentableBy A) (K : Type u)
    [CommRing K] [Algebra k K] : valueGroup G K ≃ (A →ₐ[k] K) :=
  hA.homEquiv.symm.trans
    ⟨fun f => f.hom, fun f => CommAlgCat.ofHom f, fun _ => rfl, fun _ => rfl⟩

/-- The point of `G(K)` of `φ : A → K` is the image of the universal point under `G(φ)`. -/
theorem pointsEquivAlgHom_symm_apply {k : Type u} [CommRing k]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A : CommAlgCat.{u} k}
    (hA : (G ⋙ forget GrpCat).CorepresentableBy A) (K : Type u) [CommRing K] [Algebra k K]
    (φ : A →ₐ[k] K) :
    (pointsEquivAlgHom G hA K).symm φ =
      (G ⋙ forget GrpCat).map (CommAlgCat.ofHom φ) (hA.homEquiv (𝟙 A)) :=
  hA.homEquiv_eq _

/-- The dictionary with the printed points: for `G` corepresented by `A`, `G(K)` is in bijection
with the `k`-algebra maps `A → K`. -/
theorem nonempty_points_equiv_algHom {k : Type u} [CommRing k]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {A : CommAlgCat.{u} k}
    (hA : (G ⋙ forget GrpCat).CorepresentableBy A) (K : Type u) [CommRing K] [Algebra k K] :
    Nonempty (valueGroup G K ≃ (A →ₐ[k] K)) :=
  ⟨pointsEquivAlgHom G hA K⟩

/-- Inside the domain: a point `x ∈ 𝔾_m(ℂ) = ℂˣ`, over `ℚ`, with `x² ≠ 1` (it is `i`) is the
`ℚ`-algebra map `ℚ[ℤ] → ℂ` sending the generator to `i`. -/
theorem pointsEquivAlgHom_multiplicativeGroup_rat_complex :
    ∃ x : valueGroup (multiplicativeGroup ℚ) ℂ, x ^ 2 ≠ 1 ∧
      pointsEquivAlgHom (multiplicativeGroup ℚ) (multiplicativeGroupCorepresentableBy ℚ) ℂ x
        (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = Complex.I := by
  refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, units_I_sq_ne_one, ?_⟩
  change (MonoidAlgebra.lift ℚ ℂ (Multiplicative ℤ) ((Units.coeHom ℂ).comp
    (zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero))))
      (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = Complex.I
  rw [MonoidAlgebra.lift_of]
  simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    Units.coeHom_apply, Units.val_mk0]

/-- A self-dual representation of a group functor gives a self-dual representation of the group
`G(k)` of `k`-points on `k ⊗ V`: `e : V ≃ V∨` carried to `k ⊗ V ≃ (k ⊗ V)∨`. -/
theorem isSelfDual_points_of_isSelfDual {k : Type u} [CommRing k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (ρ : AffineGroupScheme.Representation G V)
    (h : ρ.IsSelfDual) :
    _root_.Representation.IsSelfDual ((Units.coeHom _).comp (ρ.app (CommAlgCat.of k k)).hom :
      _root_.Representation (CommAlgCat.of k k) (G.obj (CommAlgCat.of k k))
        ((CommAlgCat.of k k) ⊗[k] V)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨_root_.Representation.Equiv.mk
    ((e.baseChange k (CommAlgCat.of k k) V (Module.Dual k V)).trans
      (dualBaseChange (V := V) (CommAlgCat.of k k))) fun g => ?_⟩
  have h1 := he (CommAlgCat.of k k) g
  refine LinearMap.ext fun x => ?_
  have h2 := LinearMap.congr_fun h1 x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h2
  change dualBaseChange _ (e.baseChange k (CommAlgCat.of k k) V (Module.Dual k V)
    (((ρ.app (CommAlgCat.of k k)).hom g).val x)) = _
  rw [h2]
  change dualBaseChange _ ((dualBaseChange (V := V) (CommAlgCat.of k k)).symm.conj _ _) = _
  rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.coe_trans]

/-- Off the regime of density the two self-dualities part: the standard representation of `𝔾_m`
over `𝔽_2` on `𝔽_2` is not self-dual as a representation of the group functor (at `t ∈ 𝔽̄_2`,
`t ≠ 0, 1`, `(R ⊗ e)(t x) = t⁻¹ (R ⊗ e)(x)` forces `R ⊗ e = 0`), while the representation of
the group `𝔾_m(𝔽_2) = 𝔽_2ˣ = 1` of its `𝔽_2`-points on `𝔽_2 ⊗ 𝔽_2` is self-dual. -/
theorem not_isSelfDual_stdRep_zmod_two_and_isSelfDual_points :
    ¬ (stdRep (ZMod 2)).IsSelfDual ∧
      _root_.Representation.IsSelfDual ((Units.coeHom _).comp
        ((stdRep (ZMod 2)).app (CommAlgCat.of (ZMod 2) (ZMod 2))).hom :
          _root_.Representation (CommAlgCat.of (ZMod 2) (ZMod 2))
            ((multiplicativeGroup (ZMod 2)).obj (CommAlgCat.of (ZMod 2) (ZMod 2)))
            ((CommAlgCat.of (ZMod 2) (ZMod 2)) ⊗[ZMod 2] ZMod 2)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod 2)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    obtain ⟨ht0, ht1⟩ := ht
    let F := CommAlgCat.of (ZMod 2) (AlgebraicClosure (ZMod 2))
    let x : F ⊗[ZMod 2] ZMod 2 := (1 : F) ⊗ₜ[ZMod 2] (1 : ZMod 2)
    have h := LinearMap.congr_fun (he F (Units.mk0 t ht0)) x
    rw [dual_stdRep_app] at h
    simp only [LinearMap.coe_comp, Function.comp_apply, Module.algebraMap_end_apply] at h
    change e.baseChange (ZMod 2) F (ZMod 2) _ (t • x) = _ at h
    rw [LinearEquiv.map_smul] at h
    have two : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2]
      exact (congrArg (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) (by decide)).trans
        (map_zero _)
    have htt : t - t⁻¹ ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      have h1 : t * t = 1 := by
        nth_rewrite 2 [h0]
        exact mul_inv_cancel₀ ht0
      have h2 : (t + 1) * (t + 1) = 0 := by linear_combination h1 + (t + 1) * two
      exact ht1 (by linear_combination mul_self_eq_zero.1 h2 - two)
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, LinearEquiv.coe_coe] at h
    have h0 : e.baseChange (ZMod 2) F (ZMod 2) _ x = 0 := by
      have h' := sub_eq_zero.2 h
      rw [← sub_smul] at h'
      exact (smul_eq_zero.1 h').resolve_left htt
    have h1 := congrArg (AlgebraTensorModule.rid (ZMod 2) F F)
      ((e.baseChange (ZMod 2) F (ZMod 2) _).map_eq_zero_iff.1 h0)
    simp [x] at h1
  · refine ⟨_root_.Representation.Equiv.mk
      (Algebra.TensorProduct.basis (CommAlgCat.of (ZMod 2) (ZMod 2))
        (Module.Basis.singleton Unit (ZMod 2))).toDualEquiv fun g => ?_⟩
    have hg : g = 1 := (show ∀ v : (ZMod 2)ˣ, v = 1 by decide) g
    rw [hg, map_one, map_one]
    rfl

end AlgebraicGeometry.AffineGroupScheme.SimpleSanity
