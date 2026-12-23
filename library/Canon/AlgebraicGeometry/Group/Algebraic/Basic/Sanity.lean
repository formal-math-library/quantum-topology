import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Commutator
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.NumberTheory.Real.Irrational

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.AlgebraicExample

variable (k : Type u) (K : Type u) [Field k] [Field K] [Algebra k K]

/-- The `k`-algebra map `k → K`, as a map to the restricted `K`. -/
abbrev unitMap :=
  CommAlgCat.ofHom (Algebra.ofId k
    (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k (K := K)).obj (CommAlgCat.of K K))))

/-- `𝔾_a` over `k`, restricted to `K`-algebras, is `𝔾_a` over `K`. -/
def additiveGroupIso :
    CommAlgCat.restrictScalarsToBase k ⋙ additiveGroup k ≅ additiveGroup K :=
  Iso.refl _

/-- The standard `k`-structure on `𝔾_a` over `K`. -/
def stdStructure : RationalStructure k (additiveGroup K ⋙ forget GrpCat) where
  form := additiveGroup k ⋙ forget GrpCat
  hom := Functor.whiskerRight (additiveGroupIso k K).hom (forget GrpCat)

/-- The standard `k`-group structure on `𝔾_a` over `K`. -/
def stdGroupStructure : RationalGroupStructure k (additiveGroup K) where
  form := additiveGroup k
  hom := (additiveGroupIso k K).hom

/-- The standard `ℚ`-structure on `𝔾_a` over `ℝ`: the `ℚ`-form `𝔾_a/ℚ`, comparison the identity. -/
def stdStructureRatReal : RationalStructure ℚ (additiveGroup ℝ ⋙ forget GrpCat) :=
  stdStructure ℚ ℝ

/-- The standard `ℚ`-group structure on `𝔾_a` over `ℝ`: the `ℚ`-form `𝔾_a/ℚ`. -/
def stdGroupStructureRatReal : RationalGroupStructure ℚ (additiveGroup ℝ) :=
  stdGroupStructure ℚ ℝ

/-- The scaling endomorphism `x ↦ c x` of `𝔾_a`. -/
def scaleHom {F : Type u} [Field F] (c : F) : additiveGroup F ⟶ additiveGroup F where
  app R := GrpCat.ofHom (AddMonoidHom.toMultiplicative (DistribSMul.toAddMonoidHom R c))
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun x =>
    congrArg (Multiplicative.ofAdd (α := S))
      (map_smul f.hom c (Multiplicative.toAdd (α := R) x)).symm)

/-- The `k`-points of `𝔾_a` with its standard `k`-structure are `k ⊆ K`.
Catches `X(k)` taken as all of `X₀(K) ≅ X(K)`.
Catalogue: nt-def-k-structure. -/
theorem rationalPoints_stdStructure :
    (stdStructure k K).rationalPoints =
      Set.range fun a : k => (Multiplicative.ofAdd (algebraMap k K a) : Multiplicative K) :=
  Set.ext fun _ => ⟨fun ⟨x, hx⟩ => ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨a, ha⟩ => ⟨Multiplicative.ofAdd a, ha⟩⟩

/-- `X₀(k) → X(K)` is injective for every `k`-structure: `k → K` is injective and `X₀ ∘ res ≅ X`.
Catches a comparison `X₀ ∘ res → X` not required to be an iso.
Catalogue: nt-def-k-structure. -/
theorem injective_rationalPoints {X : CommAlgCat.{u} K ⥤ Type u} (S : RationalStructure k X) :
    Function.Injective fun x : S.form.obj (.of k k) =>
      S.hom.app (.of K K) (S.form.map (unitMap k K) x) := by
  have h1 : Function.Injective (S.hom.app (.of K K)) := (mono_iff_injective _).mp inferInstance
  refine h1.comp fun a b hab => ?_
  obtain ⟨a, rfl⟩ := S.form.corepresentableBy.homEquiv.surjective a
  obtain ⟨b, rfl⟩ := S.form.corepresentableBy.homEquiv.surjective b
  rw [← S.form.corepresentableBy.homEquiv_comp, ← S.form.corepresentableBy.homEquiv_comp] at hab
  have h := S.form.corepresentableBy.homEquiv.injective hab
  congr 1
  exact CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (algebraMap k K).injective (congrArg (fun f => f.hom x) h))

/-- `x ↦ c x` on `𝔾_a` is defined over `k` (for the standard structure) only if `c ∈ k`.
Catches `IsDefinedOver` without the square with `φ`.
Catalogue: nt-def-k-structure. -/
theorem mem_range_of_isDefinedOver_scaleHom (c : K)
    (h : (stdStructure k K).IsDefinedOver (stdStructure k K)
      (Functor.whiskerRight (scaleHom c) (forget GrpCat))) :
    c ∈ Set.range (algebraMap k K) := by
  obtain ⟨φ₀, hφ⟩ := h
  have h1 := congrArg (fun α => α.app (.of K K)
    ((stdStructure k K).form.map (unitMap k K) (Multiplicative.ofAdd (α := k) 1))) hφ
  have h2 := NatTrans.naturality_apply φ₀ (unitMap k K) (Multiplicative.ofAdd (α := k) 1)
  refine ⟨Multiplicative.toAdd (α := k) (φ₀.app (.of k k) (Multiplicative.ofAdd (α := k) 1)), ?_⟩
  have h3 : Multiplicative.toAdd (α := K) (φ₀.app _
      ((stdStructure k K).form.map (unitMap k K) (Multiplicative.ofAdd (α := k) 1))) =
      c * algebraMap k K 1 :=
    congrArg (Multiplicative.toAdd (α := K)) h1
  rw [(algebraMap k K).map_one, mul_one] at h3
  exact (congrArg (Multiplicative.toAdd (α := K)) h2).symm.trans h3

/-- Conversely, `x ↦ a x`, `a ∈ k`, is defined over `k`: the base change of `x ↦ a x` on `𝔾_a/k`.
Catches `IsDefinedOver` with the wrong or no square.
Catalogue: nt-def-k-structure. -/
theorem isDefinedOver_scaleHom_algebraMap (a : k) :
    (stdStructure k K).IsDefinedOver (stdStructure k K)
      (Functor.whiskerRight (scaleHom (algebraMap k K a)) (forget GrpCat)) :=
  ⟨Functor.whiskerRight (scaleHom a) (forget GrpCat), by ext R x; rfl⟩

/-- Degenerate case: for `k = K` every `K`-point is `K`-rational, `X(K) = X(K)`.
Catches `X(k)` cut down below the image of `X₀(k)` (e.g. empty) in the case `k = K`.
Catalogue: nt-def-k-structure. -/
theorem rationalPoints_self {X : CommAlgCat.{u} K ⥤ Type u} (S : RationalStructure K X) :
    S.rationalPoints = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  let e : (CommAlgCat.restrictScalarsToBase K (K := K)).obj (.of K K) ⟶ CommAlgCat.of K K :=
    CommAlgCat.ofHom { RingHom.id K with commutes' := fun _ => rfl }
  have he : e ≫ unitMap K K = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  refine ⟨S.form.map e ((asIso S.hom).inv.app (.of K K) x), ?_⟩
  show S.hom.app _ (S.form.map (unitMap K K) (S.form.map e _)) = x
  rw [← Functor.map_comp_apply, he, Functor.map_id_apply]
  exact Iso.inv_hom_id_app_apply (asIso S.hom) _ x

/-- The `k`-points of the `k`-group `𝔾_a` are the subgroup `k ⊆ K`.
Catches `G(k)` taken as all of `G(K)`.
Catalogue: nt-def-algebraic-group-defined-over-k. -/
theorem mem_rationalPoints_stdGroupStructure (y : (additiveGroup K).obj (.of K K)) :
    y ∈ (stdGroupStructure k K).rationalPoints ↔
      ∃ a : k, algebraMap k K a = Multiplicative.toAdd (α := K) y :=
  MonoidHom.mem_range.trans
    ⟨fun ⟨x, hx⟩ => ⟨Multiplicative.toAdd (α := k) x, congrArg (Multiplicative.toAdd (α := K)) hx⟩,
      fun ⟨a, ha⟩ => ⟨Multiplicative.ofAdd (α := k) a, congrArg (Multiplicative.ofAdd (α := K)) ha⟩⟩

/-- `G₀(k) → G(K)` is injective for every `k`-group structure.
Catches a group comparison not required to be an iso.
Catalogue: nt-def-algebraic-group-defined-over-k. -/
theorem injective_rationalPoints_group {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (S : RationalGroupStructure k G) :
    Function.Injective (S.form.map (unitMap k K) ≫ S.hom.app (.of K K)).hom :=
  injective_rationalPoints k K
    { form := S.form ⋙ forget GrpCat, hom := Functor.whiskerRight S.hom (forget GrpCat) }

/-- Degenerate case: for `k = K` the `K`-rational points of a `K`-group are all of `G(K)`.
Catches `G(k)` cut down below the image of `G₀(k)` (e.g. `⊥`) in the case `k = K`.
Catalogue: nt-def-algebraic-group-defined-over-k. -/
theorem rationalPoints_group_self {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (S : RationalGroupStructure K G) : S.rationalPoints = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ RationalStructure.rationalPoints
      { form := S.form ⋙ forget GrpCat, hom := Functor.whiskerRight S.hom (forget GrpCat) } := by
    rw [rationalPoints_self]; trivial
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy⟩

/-- `a + ε ∈ 𝔾_a(K[ε])` lies in the tangent space at `a`.
Catches `T_g` that ignores the basepoint `g`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem mem_tangentSpaceAt_additiveGroup (a : K) :
    (Multiplicative.ofAdd (TrivSqZeroExt.inl a + DualNumber.eps : DualNumber K) :
      (additiveGroup K).obj (.of K (DualNumber K))) ∈
      tangentSpaceAt (additiveGroup K) (Multiplicative.ofAdd a) := by
  show Multiplicative.ofAdd (TrivSqZeroExt.fst (TrivSqZeroExt.inl a + DualNumber.eps :
    DualNumber K)) = Multiplicative.ofAdd a
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero]

/-- `T_1(G) = Lie(G)`: the tangent space at `1` is the Lie algebra.
Catches a fibre map other than `ε ↦ 0` at `g = 1`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem coe_lieAlgebra_eq_tangentSpaceAt_one (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    (lieAlgebra G : Set (G.obj (.of K (DualNumber K)))) = tangentSpaceAt G 1 :=
  Set.ext fun _ => MonoidHom.mem_ker

/-- Degenerate case: the trivial group (dimension zero) has `T_1 = T(G)`, a single point.
Catches a tangent space that is not the whole fibre over `1` of `T(1) → 1(K)`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem tangentSpaceAt_trivialGroup : tangentSpaceAt (trivialGroup K) 1 = Set.univ :=
  Set.eq_univ_of_forall fun _ => rfl

/-- `b ε ∈ Lie(𝔾_a)`. -/
theorem ofAdd_smul_eps_mem_lieAlgebra (b : K) :
    (show (additiveGroup K).obj (.of K (DualNumber K)) from
      Multiplicative.ofAdd (α := DualNumber K) (b • DualNumber.eps)) ∈
      lieAlgebra (additiveGroup K) :=
  MonoidHom.mem_ker.mpr (by
    show Multiplicative.ofAdd (α := K) (TrivSqZeroExt.fst (b • DualNumber.eps : DualNumber K)) =
      Multiplicative.ofAdd 0
    rw [TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero])

/-- `d_X(1) = 0`: `X(1) = 1` has no `ε`-part.
Catches `d_X` reading the constant term `f(1)` instead of the `ε`-part.
Catalogue: nt-def-the-map-d-x-attached-to-a-tangent-vector-at-the-identity. -/
theorem tangentDeriv_one (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (x : lieAlgebra G) : tangentDeriv G x 1 = 0 := by
  simp [tangentDeriv]

/-- `d_X(c) = 0` for every constant function `c ∈ K ⊆ O(G)`.
Catches `d_X` reading the constant term, not the `ε`-part.
Catalogue: nt-def-the-map-d-x-attached-to-a-tangent-vector-at-the-identity. -/
theorem tangentDeriv_algebraMap (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (x : lieAlgebra G) (c : K) :
    tangentDeriv G x (algebraMap K _ c) = 0 := by
  simp [tangentDeriv]
  rfl

/-- `X ↦ d_X` is injective: `X(f) = f(1) + ε d_X(f)` is determined by `d_X`.
Catches `d_X := 0` and `d_X` reading the constant term `f(1)`.
Catalogue: nt-def-the-map-d-x-attached-to-a-tangent-vector-at-the-identity. -/
theorem tangentDeriv_injective (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Function.Injective (tangentDeriv G) := by
  intro x y hxy
  have hfst : ∀ z : lieAlgebra G,
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          (z : G.obj (.of K (DualNumber K))) ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K)) := fun z => by
    rw [Functor.CorepresentableBy.homEquiv_symm_comp]
    exact congrArg _ (MonoidHom.mem_ker.mp z.2)
  refine Subtype.ext ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => TrivSqZeroExt.ext ?_ ?_)
  · exact congrArg (fun ψ : _ ⟶ CommAlgCat.of K K => ψ.hom f) ((hfst x).trans (hfst y).symm)
  · exact LinearMap.congr_fun hxy f

/-- Degenerate case: `d(id) = id`.
Catches a trivial or non-functorial differential.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differential_id (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    differential (𝟙 G) = MonoidHom.id _ :=
  MonoidHom.ext fun _ => Subtype.ext rfl

/-- `d(x ↦ c x) = (ε ↦ c ε)` on `𝔾_a`.
Catches a differential forgetting `φ`.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differential_scaleHom (c : K) :
    (differential (scaleHom c) ⟨_, ofAdd_smul_eps_mem_lieAlgebra K 1⟩ :
      (additiveGroup K).obj (.of K (DualNumber K))) =
      Multiplicative.ofAdd (c • (1 : K) • DualNumber.eps : DualNumber K) :=
  rfl

/-- `Ad g = d(Int_g)`: the adjoint representation is the differential of the inner automorphism.
Catches `Int_g` by `g⁻¹`, trivial `Ad`, or trivial `d`.
Catalogue: nt-def-adjoint-representation. -/
theorem differential_innerAut (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) :
    differential (innerAut G g) = (adjoint G g).toMonoidHom :=
  MonoidHom.ext fun _ => Subtype.ext rfl

/-- Degenerate case: `Int_1 = id`.
Catches an `Int_g` that is not the identity at `g = 1`.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_one (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : innerAut G 1 = 𝟙 G := by
  ext R x
  simp [innerAut]

/-- `Int_{g₁ g₂} = Int_{g₁} ∘ Int_{g₂}`.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_mul (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g₁ g₂ : G.obj (.of K K)) :
    innerAut G (g₁ * g₂) = innerAut G g₂ ≫ innerAut G g₁ := by
  ext R x
  simp [innerAut, mul_assoc]

/-- `Int_g` is an automorphism of `G`, with inverse `Int_{g⁻¹}`.
Catalogue: nt-def-adjoint-representation. -/
theorem isIso_innerAut (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) :
    IsIso (innerAut G g) ∧ innerAut G g ≫ innerAut G g⁻¹ = 𝟙 G ∧
      innerAut G g⁻¹ ≫ innerAut G g = 𝟙 G := by
  have h1 : innerAut G g ≫ innerAut G g⁻¹ = 𝟙 G := by
    rw [← innerAut_mul, inv_mul_cancel, innerAut_one]
  have h2 : innerAut G g⁻¹ ≫ innerAut G g = 𝟙 G := by
    rw [← innerAut_mul, mul_inv_cancel, innerAut_one]
  exact ⟨⟨⟨innerAut G g⁻¹, h1, h2⟩⟩, h1, h2⟩

/-- For the commutative `𝔾_a`, `Ad` is trivial.
Catches an `Ad` that is not conjugation.
Catalogue: nt-def-adjoint-representation. -/
theorem adjoint_additiveGroup (g : (additiveGroup K).obj (.of K K)) :
    adjoint (additiveGroup K) g = 1 :=
  MulEquiv.ext fun _ => Subtype.ext (mul_inv_cancel_comm (G := Multiplicative (DualNumber K)) _ _)

/-- The base change of `f ∈ End(K ⊗ V)` to `K[ε]` on pure tensors: `s ⊗ v ↦ s ⊗ f̂ v`. -/
theorem baseChangeAlgHom_ofId_tmul (V : Type u) [AddCommGroup V] [Module K V]
    (f : Module.End K (K ⊗[K] V)) (s : DualNumber K) (v : V) :
    Module.End.baseChangeAlgHom (V := V) (Algebra.ofId K (DualNumber K)) f (s ⊗ₜ v) =
      s ⊗ₜ ((TensorProduct.lid K V).toLinearMap ∘ₗ f ∘ₗ
        (TensorProduct.lid K V).symm.toLinearMap) v := by
  have h1 : f (1 ⊗ₜ v) = 1 ⊗ₜ (TensorProduct.lid K V (f (1 ⊗ₜ v))) :=
    ((TensorProduct.lid K V).symm_apply_apply _).symm.trans (TensorProduct.lid_symm_apply _)
  simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply]
  rw [h1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, TensorProduct.lid_tmul, one_smul]

/-- The `ε`-part of a base-changed `f` is `f̂` of the `ε`-part. -/
theorem lid_rTensor_baseChangeAlgHom (V : Type u) [AddCommGroup V] [Module K V]
    (f : Module.End K (K ⊗[K] V)) (w : DualNumber K ⊗[K] V) :
    TensorProduct.lid K V ((TrivSqZeroExt.sndHom K K).rTensor V
      (Module.End.baseChangeAlgHom (V := V) (Algebra.ofId K (DualNumber K)) f w)) =
      ((TensorProduct.lid K V).toLinearMap ∘ₗ f ∘ₗ (TensorProduct.lid K V).symm.toLinearMap)
        (TensorProduct.lid K V ((TrivSqZeroExt.sndHom K K).rTensor V w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v =>
    rw [baseChangeAlgHom_ofId_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]

/-- For `G = GL_V`, `Ad(g)X = gXg⁻¹`, read in `gl(V)` through `Lie(GL_V) → gl(V)` and
`K ⊗_K V ≅ V`.
Catches an `Ad` that is trivial or not conjugation by the image of `g`.
Catalogue: nt-def-adjoint-representation. -/
theorem test_adjoint_GL (V : Type u) [AddCommGroup V] [Module K V]
    (g : (Module.generalLinearGroupFunctor K V).obj (.of K K))
    (x : lieAlgebra (Module.generalLinearGroupFunctor K V)) :
    Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor K V) (𝟙 _)
        (adjoint (Module.generalLinearGroupFunctor K V) g x) =
      ((TensorProduct.lid K V).toLinearMap ∘ₗ
          (show LinearMap.GeneralLinearGroup K (K ⊗[K] V) from g).val ∘ₗ
          (TensorProduct.lid K V).symm.toLinearMap) *
        Representation.lieAlgebraToEnd (G := Module.generalLinearGroupFunctor K V) (𝟙 _) x *
        ((TensorProduct.lid K V).toLinearMap ∘ₗ
          (show LinearMap.GeneralLinearGroup K (K ⊗[K] V) from g⁻¹).val ∘ₗ
          (TensorProduct.lid K V).symm.toLinearMap) := by
  ext v
  change TensorProduct.lid K V ((TrivSqZeroExt.sndHom K K).rTensor V
    ((Module.End.baseChangeAlgHom (V := V) (Algebra.ofId K (DualNumber K))
        (show LinearMap.GeneralLinearGroup K (K ⊗[K] V) from g).val *
      (show LinearMap.GeneralLinearGroup (DualNumber K) (DualNumber K ⊗[K] V) from x.1).val *
      Module.End.baseChangeAlgHom (V := V) (Algebra.ofId K (DualNumber K))
        (show LinearMap.GeneralLinearGroup K (K ⊗[K] V) from g⁻¹).val) (1 ⊗ₜ v))) = _
  rw [Module.End.mul_apply, Module.End.mul_apply, baseChangeAlgHom_ofId_tmul,
    lid_rTensor_baseChangeAlgHom]
  rfl

/-- In the commutative `𝔾_a` the conjugacy class of `γ` is `{γ}`.
Catches translates `hγ` taken for conjugates.
Catalogue: nt-def-conjugacy-class. -/
theorem conjugacyClass_additiveGroup (L : Type u) [CommRing L] [Algebra K L]
    (γ : (additiveGroup K).obj (.of K K)) :
    conjugacyClass (additiveGroup K) L γ =
      {((additiveGroup K).map (CommAlgCat.ofHom (Algebra.ofId K L))).hom γ} :=
  Set.ext fun _ => (isConj_iff_eq (α := Multiplicative L)).trans eq_comm

/-- `γ` lies in its own conjugacy class.
Catches a class not containing `γ`.
Catalogue: nt-def-conjugacy-class. -/
theorem mem_conjugacyClass_self (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (L : Type u) [CommRing L]
    [Algebra K L] (γ : G.obj (.of K K)) :
    (G.map (CommAlgCat.ofHom (Algebra.ofId K L))).hom γ ∈ conjugacyClass G L γ :=
  IsConj.refl _

/-- The `G(K)`-orbit of `γ` lies in the `K`-points `O(γ)(K)` of its orbit.
Catches an `O(γ)(K)` missing rational conjugates of `γ`.
Catalogue: nt-def-conjugacy-class. -/
theorem conjugacyClass_subset_orbitRationalPoints (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    (γ : G.obj (.of K K)) : conjugacyClass G K γ ⊆ orbitRationalPoints G γ := by
  intro x hx
  have e : CommAlgCat.ofHom (Algebra.ofId K K) ≫
      CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)) =
        CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have h := MonoidHom.map_isConj
    (G.map (CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)))).hom hx
  rw [← GrpCat.comp_apply, ← Functor.map_comp, e] at h
  exact h

/-- In `𝔾_a` the orbit `O(γ)` on `K̄`-points is the point `{γ}`.
Catalogue: nt-def-conjugacy-class. -/
theorem geometricOrbit_additiveGroup (γ : (additiveGroup K).obj (.of K K)) :
    geometricOrbit (additiveGroup K) γ =
      {((additiveGroup K).map (CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)))).hom γ} :=
  conjugacyClass_additiveGroup K (AlgebraicClosure K) γ

/-- In the constant group `S₃` the orbit of the transposition `(0 1)` holds `(1 2)`: there are
groups and `γ` whose orbit `O(γ)` has a `K̄`-point other than `γ`.
Catches an orbit collapsed to the point `γ`.
Catalogue: nt-def-conjugacy-class. -/
theorem exists_ne_mem_geometricOrbit :
    ∃ (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (γ : G.obj (.of ℚ ℚ))
      (x : G.obj (.of ℚ (AlgebraicClosure ℚ))), x ∈ geometricOrbit G γ ∧
        x ≠ (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (AlgebraicClosure ℚ)))).hom γ := by
  refine ⟨(Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Equiv.Perm (Fin 3))),
    Equiv.swap 0 1, Equiv.swap 1 2, ?_, ?_⟩
  · change IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    exact isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩
  · change Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1
    decide

/-- For `SL₂` over `ℚ` and `γ = [[1,1],[0,1]]`, the point `[[1,-1],[0,1]]` lies in `O(γ)(ℚ)`
(conjugate over `ℚ̄` by `diag(i, -i)`) and outside the `SL₂(ℚ)`-orbit of `γ` (a conjugator would
have determinant `-s² ≤ 0`): there are points of `O(γ)(K)` outside the `G(K)`-orbit of `γ`.
Catches the `G(K)`-orbit taken for `O(γ)(K)`.
Catalogue: nt-def-conjugacy-class. -/
theorem exists_mem_orbitRationalPoints_not_mem_conjugacyClass :
    ∃ (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (γ x : G.obj (.of ℚ ℚ)),
      x ∈ orbitRationalPoints G γ ∧ x ∉ conjugacyClass G ℚ γ := by
  refine ⟨{ obj := fun R => GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
            map := fun f => GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
            map_id := fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext rfl)
            map_comp := fun _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext rfl) },
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩,
    ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two_of]⟩, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : AlgebraicClosure ℚ)
    have hc : Matrix.det !![i, 0; 0, -i] = 1 := by
      simp [Matrix.det_fin_two_of, ← hi]
    let g : Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure ℚ) := ⟨!![i, 0; 0, -i], hc⟩
    refine ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩, ?_⟩
    refine Subtype.ext ?_
    change !![i, 0; 0, -i] * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map
        (algebraMap ℚ (AlgebraicClosure ℚ)) =
      (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ)) *
        !![i, 0; 0, -i]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨c, hc⟩
    let g : Matrix (Fin 2) (Fin 2) ℚ := (c.val : Matrix.SpecialLinearGroup (Fin 2) ℚ)
    have h := congrArg Subtype.val hc.eq
    change g * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℚ) =
      !![1, -1; 0, 1] * g at h
    have hd : g.det = 1 := (c.val : Matrix.SpecialLinearGroup (Fin 2) ℚ).2
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.det_fin_two] at hd
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hs : g 0 0 = -g 1 1 := by linarith
    rw [hs, h00] at hd
    nlinarith [sq_nonneg (g 1 1)]

/-- The containment of the `G(ℚ)`-orbit of `γ` in `O(γ)(ℚ)` is strict for a group functor whose
points are `SL₂`: `[[1, 1], [0, 1]]` and `[[1, -1], [0, 1]]` are conjugate over `ℚ̄`, not over `ℚ`.
Catches the `G(K)`-orbit taken for `O(γ)(K)`.
Catalogue: nt-def-conjugacy-class. -/
theorem exists_SL2_mem_orbitRationalPoints_not_mem_conjugacyClass :
    ∃ (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}),
      (∀ R : CommAlgCat.{0} ℚ,
        Nonempty (G.obj R ≃* Matrix.SpecialLinearGroup (Fin 2) R)) ∧
      ∃ γ x : G.obj (.of ℚ ℚ),
        x ∈ orbitRationalPoints G γ ∧ x ∉ conjugacyClass G ℚ γ := by
  refine ⟨{ obj := fun R => GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
            map := fun f => GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
            map_id := fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext rfl)
            map_comp := fun _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext rfl) },
    fun _ => ⟨MulEquiv.refl _⟩, ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩,
    ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two_of]⟩, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : AlgebraicClosure ℚ)
    have hc : Matrix.det !![i, 0; 0, -i] = 1 := by
      simp [Matrix.det_fin_two_of, ← hi]
    let g : Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure ℚ) := ⟨!![i, 0; 0, -i], hc⟩
    refine ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩, ?_⟩
    refine Subtype.ext ?_
    change !![i, 0; 0, -i] * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map
        (algebraMap ℚ (AlgebraicClosure ℚ)) =
      (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ)) *
        !![i, 0; 0, -i]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨c, hc⟩
    let g : Matrix (Fin 2) (Fin 2) ℚ := (c.val : Matrix.SpecialLinearGroup (Fin 2) ℚ)
    have h := congrArg Subtype.val hc.eq
    change g * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℚ) =
      !![1, -1; 0, 1] * g at h
    have hd : g.det = 1 := (c.val : Matrix.SpecialLinearGroup (Fin 2) ℚ).2
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.det_fin_two] at hd
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hs : g 0 0 = -g 1 1 := by linarith
    rw [hs, h00] at hd
    nlinarith [sq_nonneg (g 1 1)]

/-- For the commutative `𝔾_a` every function is conjugation-invariant.
Catches translation- in place of conjugation-invariance.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjInvariants_additiveGroup : conjInvariants (additiveGroup K) = ⊤ :=
  eq_top_iff.mpr fun f _ => Algebra.mem_iInf.mpr fun R => Algebra.mem_iInf.mpr fun g =>
    Algebra.mem_iInf.mpr fun h => (AlgHom.mem_equalizer _ _ f).mpr
      (congrArg (fun y => (((additiveGroup K ⋙ forget GrpCat).corepresentableBy.homEquiv
        (Y := R)).symm y).hom f) (mul_inv_cancel_comm (G := Multiplicative R) h g))

/-- The quotient map `G → G/Int(G)` is constant on conjugacy classes.
Catches invariance of the wrong kind.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjQuotientMap_conj (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{u} K) (g h : G.obj R) :
    (conjQuotientMap G).app R (h * g * h⁻¹) = (conjQuotientMap G).app R g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => ?_)
  have hf := f.2
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer] at hf
  exact hf R g h

/-- The quotient map sends `g ∈ G(R)` to evaluation at `g`: `f ↦ f(g)` on invariant functions.
Catches evaluation at `g⁻¹` (the antipode) in place of `g`.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjQuotientMap_app_apply (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{u} K) (g : G.obj R)
    (f : conjInvariants G) :
    ((conjQuotientMap G).app R g).hom f =
      (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := R)).symm g).hom f.1 :=
  rfl

/-- In the discrete two-point space `{true}` is an irreducible component.
Catches components taken as maximal closed subsets (those give only `univ`).
Catalogue: nt-def-irreducible-component. -/
theorem singleton_true_mem_irreducibleComponents_bool :
    ({true} : Set Bool) ∈ irreducibleComponents Bool :=
  ⟨isIrreducible_singleton, fun _ hs hsub _ hy => hs.isPreirreducible.subsingleton hy (hsub rfl)⟩

/-- Non-instance: the discrete two-point space is not irreducible, so `univ` is no component.
Catches a component notion that accepts the whole space.
Catalogue: nt-def-irreducible-component. -/
theorem univ_not_mem_irreducibleComponents_bool :
    (Set.univ : Set Bool) ∉ irreducibleComponents Bool := fun h => by
  have := h.1.isPreirreducible.subsingleton (Set.mem_univ true) (Set.mem_univ false)
  cases this

/-- Degenerate case: `1 = 1 + 1` in `Lie(1)`, through the zero representation `1 → GL_0`.
Catches a condition the trivial group (dimension zero) fails.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem isAdditiveJordanDecomposition_trivialGroup :
    IsAdditiveJordanDecomposition (G := trivialGroup K) 1 1 1 := by
  refine ⟨(mul_one 1).symm, PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, unitHom K _, isFaithful_of_trivialGroup K _,
    Subsingleton.elim _ _, ?_, ⟨1, Subsingleton.elim _ _⟩⟩
  rw [Subsingleton.elim (Representation.lieAlgebraToEnd _ _) 0, LinearMap.baseChange_zero]
  exact Module.End.isSemisimple_zero

/-- For nilpotent `X`, `1 + εX = 1 + (1 + εX)` is the Jordan decomposition in `Lie(GL_V)`.
Catches the roles of `s`, `n` swapped.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem isAdditiveJordanDecomposition_glDual (V : Type u) [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V]
    [(Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable]
    (X : Module.End K V) (hX : IsNilpotent X) :
    IsAdditiveJordanDecomposition (G := Module.generalLinearGroupFunctor K V)
      ⟨_, glDual_mem_lieAlgebra V X⟩ 1 ⟨_, glDual_mem_lieAlgebra V X⟩ := by
  refine ⟨(one_mul _).symm, V, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 𝟙 _, isFaithful_id K, ?_, ?_, ?_⟩
  · rw [lieAlgebraToEnd_one]
    show (0 : Module.End K V) * _ - _ * 0 = 0
    rw [zero_mul, mul_zero, sub_self]
  · rw [lieAlgebraToEnd_one, LinearMap.baseChange_zero]
    exact Module.End.isSemisimple_zero
  · rw [lieAlgebraToEnd_glDual]
    exact hX

/-- Over a perfect field a semisimple endomorphism that commutes with a nilpotent one is determined
by their sum. -/
theorem eq_of_add_eq_add_of_isSemisimple {F V : Type*} [Field F] [PerfectField F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {s n s' n' : Module.End F V} (h : s + n = s' + n')
    (hc : Commute s n) (hc' : Commute s' n') (hs : s.IsSemisimple) (hs' : s'.IsSemisimple)
    (hn : IsNilpotent n) (hn' : IsNilpotent n') : s = s' := by
  obtain ⟨n₀, h₁, s₀, h₂, h₃, h₄, h₅⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := s + n)
  have key : ∀ {a b : Module.End F V}, Commute a b → a.IsSemisimple → IsNilpotent b →
      a + b = s + n → a = s₀ := fun {a b} hab ha hb e => by
    have hca : Commute a (s + n) := e ▸ (Commute.refl a).add_right hab
    have hcb : Commute b (s + n) := e ▸ hab.symm.add_right (Commute.refl b)
    refine sub_eq_zero.1 (Module.End.eq_zero_of_isNilpotent_isSemisimple ?_
      (ha.sub_of_commute (Algebra.commute_of_mem_adjoin_singleton_of_commute h₂ hca) h₄))
    rw [show a - s₀ = n₀ - b by rw [sub_eq_sub_iff_add_eq_add, e]; exact h₅]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute h₁ hcb).symm.isNilpotent_sub h₃ hb
  exact (key hc hs hn rfl).trans (key hc' hs' hn' h.symm).symm

/-- An additive Jordan decomposition is unique: `s` and `n` are determined by their sum in `Lie(G)`
and the conditions on their action in a faithful representation.
Catches an `s` that need only be semisimple over `K` itself: then one element of `Lie(GL_4)` over
`𝔽₂(t)` has two decompositions.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem additiveJordanDecomposition_unique {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {V : Type u} [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V]
    [(Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation G V) (hρ : ρ.IsFaithful) {s n s' n' : lieAlgebra G} (h : s * n = s' * n')
    (hc : ⁅ρ.lieAlgebraToEnd s, ρ.lieAlgebraToEnd n⁆ = 0)
    (hc' : ⁅ρ.lieAlgebraToEnd s', ρ.lieAlgebraToEnd n'⁆ = 0)
    (hs : Module.End.IsSemisimple ((ρ.lieAlgebraToEnd s).baseChange (AlgebraicClosure K)))
    (hs' : Module.End.IsSemisimple ((ρ.lieAlgebraToEnd s').baseChange (AlgebraicClosure K)))
    (hn : IsNilpotent (ρ.lieAlgebraToEnd n)) (hn' : IsNilpotent (ρ.lieAlgebraToEnd n')) :
    s = s' ∧ n = n' := by
  let φ := Module.End.baseChangeHom K (AlgebraicClosure K) V
  have hφ : Function.Injective φ := fun a b hab => LinearMap.ext fun v =>
    (Module.Flat.rTensor_preserves_injective_linearMap (M := V)
      (Algebra.linearMap K (AlgebraicClosure K)) (algebraMap K _).injective).comp
      (TensorProduct.lid K V).symm.injective (by
        have h1 : a.baseChange (AlgebraicClosure K) (1 ⊗ₜ v) =
          b.baseChange (AlgebraicClosure K) (1 ⊗ₜ v) := congrArg (fun f => f (1 ⊗ₜ v)) hab
        simpa using h1)
  have comm : ∀ {a b : Module.End K V}, ⁅a, b⁆ = 0 → Commute (φ a) (φ b) := fun {a b} hab =>
    Commute.map (sub_eq_zero.1 hab : a * b = b * a) φ
  have e : s = s' := LieBracket.tangentInjective G V ρ hρ <| hφ <|
    eq_of_add_eq_add_of_isSemisimple (by
      rw [← map_add, ← map_add, ← LieBracket.lieAlgebraToEnd_mul,
        ← LieBracket.lieAlgebraToEnd_mul, h])
      (comm hc) (comm hc') hs hs' (hn.map φ) (hn'.map φ)
  exact ⟨e, mul_left_cancel (h.trans (by rw [e]))⟩

/-- Over a perfect field `K` it is enough that `s` acts by an endomorphism semisimple over `K`.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem isSemisimple_baseChange {F V : Type*} [Field F] [PerfectField F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {s : Module.End F V} (hs : s.IsSemisimple) :
    Module.End.IsSemisimple (s.baseChange (AlgebraicClosure F)) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.2 hs.minpoly_squarefree).map
      (f := algebraMap F (AlgebraicClosure F))).squarefree ?_
  rw [Polynomial.aeval_map_algebraMap]
  change Polynomial.aeval (Module.End.baseChangeHom F (AlgebraicClosure F) V s) (minpoly F s) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

open Polynomial in
/-- Over `𝔽₂(t)` the endomorphism `(x, y) ↦ (t y, x)`, whose square is `t`, is semisimple, but it is
not diagonalisable over an algebraic closure.
Catches an `s` that need only be semisimple over `K` itself.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem isSemisimple_not_baseChange :
    let K := RatFunc (ZMod 2)
    let s : Module.End K (K × K) :=
      ((RatFunc.X : K) • LinearMap.snd K K K).prod (LinearMap.fst K K K)
    s.IsSemisimple ∧ ¬ Module.End.IsSemisimple (s.baseChange (AlgebraicClosure K)) := by
  intro K s
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hss : s * s = algebraMap K _ RatFunc.X := LinearMap.ext fun v => rfl
  refine ⟨?_, fun h => ?_⟩
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_).squarefree
      (show aeval s (X ^ 2 - C (RatFunc.X : K)) = 0 by
        rw [map_sub, map_pow, aeval_X, aeval_C, pow_two, hss, sub_self])
    have h0 : b ≠ 0 := by
      rintro rfl
      exact RatFunc.X_ne_zero (K := ZMod 2) (by rw [← hb]; simp)
    have := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_X] at this
    omega
  · let Ω := AlgebraicClosure K
    have : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap K Ω).injective 2
    let φ := Module.End.baseChangeHom K Ω (K × K)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω RatFunc.X) (n := 2) two_pos
    have hr' : Module.End.IsSemisimple (algebraMap Ω (Module.End Ω (Ω ⊗[K] (K × K))) r) :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero (irreducible_X_sub_C r).squarefree
        (by rw [map_sub, aeval_X, aeval_C, sub_self])
    have h2 : φ s * φ s = algebraMap Ω _ (r * r) := by
      rw [← map_mul, hss, ← pow_two, hr, AlgHom.commutes, IsScalarTower.algebraMap_apply K Ω]
    have hc : Commute (φ s) (algebraMap Ω _ r) := Algebra.commutes r (φ s) |>.symm
    have sq : ∀ {A : Type} [Ring A] [Algebra Ω A] {a b : A}, Commute a b → a * a = b * b →
        (a - b) ^ 2 = 0 := fun {A} _ _ {a b} hab h => by
      have h2 : (2 : A) = 0 := by
        rw [← map_ofNat (algebraMap Ω A) 2, (CharTwo.two_eq_zero : (2 : Ω) = 0), map_zero]
      calc (a - b) ^ 2 = a * a - b * b - 2 * (b * a) + 2 * (b * b) := by
            rw [pow_two, sub_mul, mul_sub, mul_sub, hab.eq]; noncomm_ring
        _ = 0 := by rw [h, h2, zero_mul, zero_mul, sub_self, sub_self, add_zero]
    have h3 : φ s = algebraMap Ω (Module.End Ω (Ω ⊗[K] (K × K))) r :=
      sub_eq_zero.1 (Module.End.eq_zero_of_isNilpotent_isSemisimple
        ⟨2, sq hc (h2.trans (map_mul _ r r))⟩ (h.sub_of_commute hc hr'))
    have h4 := congrArg (fun f : Module.End Ω (Ω ⊗[K] (K × K)) =>
      (LinearMap.snd K K K).lTensor Ω (f (1 ⊗ₜ (0, 1)))) h3
    have h5 : φ s (1 ⊗ₜ (0, 1)) = 1 ⊗ₜ ((RatFunc.X : K), (0 : K)) := by
      change s.baseChange Ω (1 ⊗ₜ (0, 1)) = _
      simp [s]
    have h6 : algebraMap Ω (Module.End Ω (Ω ⊗[K] (K × K))) r (1 ⊗ₜ (0, 1)) =
        r ⊗ₜ ((0 : K), (1 : K)) := by
      rw [Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [h5, h6, LinearMap.lTensor_tmul, LinearMap.snd_apply, TensorProduct.tmul_zero] at h4
    have h7 := congrArg (TensorProduct.rid K Ω) h4
    rw [map_zero, TensorProduct.rid_tmul, one_smul] at h7
    have h8 : algebraMap K Ω RatFunc.X = 0 := by rw [← hr, ← h7]; simp
    exact RatFunc.X_ne_zero ((algebraMap K Ω).injective (h8.trans (map_zero _).symm))

/-- Every `ℚ`-structure on the constant functor `Bool` of `ℚ`-algebras has all of `X(ℚ)` rational.
Catches a comparison `X₀ ∘ res → X` not required to be an iso: `Spec ℚ → Bool` at `true`.
Catalogue: nt-def-k-structure. -/
theorem rationalPoints_const_bool :
    ∀ S : RationalStructure ℚ ((Functor.const (CommAlgCat.{0} ℚ)).obj Bool),
      S.rationalPoints = Set.univ :=
  fun S => rationalPoints_self ℚ S

/-- For the `ℚ`-form `Hom_ℚ(ℚ[X], -)` of the line over `ℝ`, `X(ℚ) ≠ X(ℝ)`: `X ↦ √2` is not
rational. Catches `X(k)` taken as all of `X₀(K) ≅ X(K)`.
Catalogue: nt-def-k-structure. -/
theorem rationalPoints_coyoneda_polynomial_ne_univ :
    ({ form := coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))), hom := 𝟙 _ } :
      RationalStructure ℚ (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙
        coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))))).rationalPoints ≠ Set.univ := by
  intro h
  let f : CommAlgCat.of ℚ (Polynomial ℚ) ⟶
      (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ) :=
    CommAlgCat.ofHom (Polynomial.aeval (R := ℚ)
      (A := (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ)) (Real.sqrt 2 : ℝ))
  obtain ⟨x, hx⟩ := h.symm ▸ Set.mem_univ f
  have h1 := congrArg (fun ψ => ψ.hom Polynomial.X) hx
  simp only [f] at h1
  refine irrational_sqrt_two ⟨x.hom Polynomial.X, ?_⟩
  exact h1.trans (Polynomial.aeval_X _)

/-- The `ℝ`-point `√2` of the line, a morphism from the point, is not defined over `ℚ`.
Catches `IsDefinedOver` without the square with `φ`.
Catalogue: nt-def-k-structure. -/
theorem not_isDefinedOver_sqrt_two :
    ¬ ({ form := coyoneda.obj (.op (CommAlgCat.of ℚ ℚ)), hom := 𝟙 _ } :
        RationalStructure ℚ (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙
          coyoneda.obj (.op (CommAlgCat.of ℚ ℚ)))).IsDefinedOver
      ({ form := coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))), hom := 𝟙 _ } :
        RationalStructure ℚ (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙
          coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ)))))
      { app := fun R => TypeCat.ofHom fun _ =>
          CommAlgCat.ofHom
            (Y := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj R))
            (Polynomial.aeval (R := ℚ)
            (algebraMap ℝ R (Real.sqrt 2)))
        naturality := fun R S f => by
          ext x
          refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
          change Polynomial.aeval (R := ℚ)
              (A := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj S))
              (algebraMap ℝ S (Real.sqrt 2)) Polynomial.X =
            f.hom (Polynomial.aeval (R := ℚ)
              (A := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj R))
              (algebraMap ℝ R (Real.sqrt 2)) Polynomial.X)
          exact (Polynomial.aeval_X (R := ℚ) _).trans ((f.hom.commutes _).symm.trans
            (congrArg f.hom (Polynomial.aeval_X (R := ℚ)
              (A := CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj R))
              _).symm)) } := by
  rintro ⟨φ₀, hφ⟩
  let ι : CommAlgCat.of ℚ ℚ ⟶ (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ) :=
    CommAlgCat.ofHom (Algebra.ofId ℚ
      (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ))))
  have h1 := congrArg (fun α => (α.app (.of ℝ ℝ) ι).hom Polynomial.X) hφ
  have h2 := congrArg (fun ψ => ψ.hom Polynomial.X)
    (NatTrans.naturality_apply φ₀ ι (𝟙 (CommAlgCat.of ℚ ℚ)))
  simp at h1 h2
  have h3 : ι.hom ((φ₀.app _ (𝟙 _)).hom Polynomial.X) = Real.sqrt 2 :=
    h2.symm.trans (h1.trans (Polynomial.aeval_X _))
  exact irrational_sqrt_two ⟨_, h3⟩

/-- Every `ℚ`-group structure on the constant group `ℤ/2` of `ℚ`-algebras has all of `G(ℚ)`
rational. Catches a group comparison not required to be an iso: the trivial form, mapped
to `1`.
Catalogue: nt-def-algebraic-group-defined-over-k. -/
theorem rationalPointsGroup_const_eq_top :
    ∀ S : RationalGroupStructure ℚ
      ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Multiplicative (ZMod 2)))),
      S.rationalPoints = ⊤ :=
  fun S => rationalPoints_group_self ℚ S

/-- For `𝔾_a` over `ℝ` with its `ℚ`-form `𝔾_a/ℚ`, `G(ℚ) ≠ G(ℝ)`: `√2` is not rational.
Catches `G(k)` taken as all of `G(K)`.
Catalogue: nt-def-algebraic-group-defined-over-k. -/
theorem rationalPointsGroup_additive_ne_top :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Multiplicative R)
        map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
        map_id _ := rfl
        map_comp _ _ := rfl }
    ∀ [(G ⋙ forget GrpCat).IsCorepresentable],
      ({ form := G, hom := 𝟙 _ } : RationalGroupStructure ℚ
        (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙ G)).rationalPoints ≠ ⊤ := by
  intro G _ h
  obtain ⟨x, hx⟩ := (Subgroup.eq_top_iff' _).mp h (Multiplicative.ofAdd (Real.sqrt 2))
  exact irrational_sqrt_two ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩

/-- For the constant group `ℤ/2`, `T(G) = G(K)` and `T_g` at the generator `g` contains `g`.
Catches `T_g` that ignores the basepoint `g`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem ofAdd_one_mem_tangentSpaceAt_const :
    (Multiplicative.ofAdd (α := ZMod 2) 1 : tangentBundle ((Functor.const (CommAlgCat.{0} ℚ)).obj
        (GrpCat.of (Multiplicative (ZMod 2))))) ∈
      tangentSpaceAt ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Multiplicative (ZMod 2))))
        (Multiplicative.ofAdd (α := ZMod 2) 1) :=
  rfl

/-- `d_X(1) = 0` on the trivial group over `ℚ` (its corepresentability a hypothesis).
Catches `d_X` reading the constant term `f(1) = 1` instead of the `ε`-part.
Catalogue: nt-def-the-map-d-x-attached-to-a-tangent-vector-at-the-identity. -/
theorem tangentDeriv_trivialGroup_one :
    ∀ [((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of PUnit) ⋙
      forget GrpCat).IsCorepresentable],
      tangentDeriv ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of PUnit)) 1 1 = 0 := by
  intro _
  exact tangentDeriv_one ℚ _ 1

/-- `d(id) = id` on `Lie(𝔾_a)` over `ℚ`, which contains `ε ≠ 0`.
Catches the trivial differential.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differential_id_additive :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Multiplicative R)
        map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
        map_id _ := rfl
        map_comp _ _ := rfl }
    differential (𝟙 G) = MonoidHom.id _ :=
  differential_id ℚ _

/-- For the constant group `S_3`, `Int_σ(τ) = στσ⁻¹ = (1 2)` for `σ = (0 1)(1 2)`, `τ = (0 1)`.
Catches `Int_g` conjugating by `g⁻¹`, which gives `(0 2)`.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_const_perm :
    ((innerAut ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Equiv.Perm (Fin 3))))
        (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))).app (.of ℚ ℚ)).hom
        (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) := by
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) * Equiv.swap 0 1 *
    (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ = Equiv.swap 1 2
  decide

/-- On `GL_2` over `ℚ`, the inner automorphism of `g` is `x ↦ g x g⁻¹` on rational points.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_GL2_apply :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
        map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
        map_id _ := by ext; rfl
        map_comp _ _ := by ext; rfl }
    ∀ g x : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      ((innerAut G g).app (.of ℚ ℚ)).hom x = g * x * g⁻¹ := by
  intro G g x
  have hg : (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ ℚ))).hom g = g := by
    ext i j; rfl
  show (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ ℚ))).hom g * x *
    ((G.map (CommAlgCat.ofHom (Algebra.ofId ℚ ℚ))).hom g)⁻¹ = g * x * g⁻¹
  rw [hg]

/-- On `GL_2` over `ℚ` some inner automorphism is not the identity: the upper unipotent matrix
does not commute with the lower one.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_GL2_ne_id :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
        map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
        map_id _ := by ext; rfl
        map_comp _ _ := by ext; rfl }
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℚ, innerAut G g ≠ 𝟙 G := by
  intro G
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp), fun h => ?_⟩
  have h1 := congrArg (fun φ : G ⟶ G => (φ.app (.of ℚ ℚ)).hom
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp))) h
  have h2 := innerAut_GL2_apply (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp))
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp))
  have h3 : (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℚ), 1; 0, 1] (by simp)) *
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℚ), 0; 1, 1] (by simp)) =
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℚ), 0; 1, 1] (by simp)) *
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℚ), 1; 0, 1] (by simp)) :=
    mul_inv_eq_iff_eq_mul.1 (h2.symm.trans h1)
  have h4 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) ℚ =>
    (A : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h3
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at h4

/-- `Ad g = d(Int_g)` on `GL_2` over `ℚ`, for every `g ∈ GL_2(ℚ)`.
Catches a trivial `Ad`: the swap matrix sends `1 + εE₁₂ ∈ Lie(GL_2)` to `1 + εE₂₁`.
Catalogue: nt-def-adjoint-representation. -/
theorem differential_innerAut_GL2 :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
        map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
        map_id _ := by ext; rfl
        map_comp _ _ := by ext; rfl }
    ∀ g : G.obj (.of ℚ ℚ), differential (innerAut G g) = (adjoint G g).toMonoidHom := by
  intro G g
  exact differential_innerAut ℚ G g

/-- In the constant group `ℤ/2`, `1` is not in the conjugacy class of the generator.
Catches translates `hγ` taken for conjugates.
Catalogue: nt-def-conjugacy-class. -/
theorem one_not_mem_conjugacyClass_const :
    (1 : Multiplicative (ZMod 2)) ∉ conjugacyClass
      ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Multiplicative (ZMod 2)))) ℚ
      (Multiplicative.ofAdd (α := ZMod 2) 1) := by
  intro h
  have h1 : IsConj (Multiplicative.ofAdd (1 : ZMod 2)) 1 := h
  exact absurd (congrArg Multiplicative.toAdd (isConj_one_left.mp h1)) (by decide)

/-- For `𝔾_a` over `ℚ` (corepresentability a hypothesis) every function is conjugation-invariant.
Catches translation-invariance: it would make the points `0, 1 ∈ 𝔾_a(ℚ)` inseparable.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjInvariants_additive_eq_top :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Multiplicative R)
        map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
        map_id _ := rfl
        map_comp _ _ := rfl }
    ∀ [(G ⋙ forget GrpCat).IsCorepresentable], conjInvariants G = ⊤ := by
  intro G _
  exact conjInvariants_additiveGroup ℚ

/-- The quotient map sends `1 ∈ 𝔾_a(ℚ)` to evaluation at `1` on invariant functions.
Catches evaluation at `g⁻¹ = -1` in place of `g`.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjQuotientMap_additive_apply :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Multiplicative R)
        map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
        map_id _ := rfl
        map_comp _ _ := rfl }
    ∀ [(G ⋙ forget GrpCat).IsCorepresentable] (f : conjInvariants G),
      ((conjQuotientMap G).app (.of ℚ ℚ)
        (Multiplicative.ofAdd (α := ℚ) 1 : (G ⋙ forget GrpCat).obj (.of ℚ ℚ))).hom f =
        (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := .of ℚ ℚ)).symm
          (Multiplicative.ofAdd (α := ℚ) 1 : (G ⋙ forget GrpCat).obj (.of ℚ ℚ))).hom f.1 := by
  intro G _ f
  rfl

/-- For `X = E₁₂`, `1 + εX = 1 + (1 + εX)` is the Jordan decomposition in `Lie(GL_2)` over `ℚ`.
Catches the roles of `s`, `n` swapped: `ρ(1 + εE₁₂)` is never semisimple for faithful `ρ`.
Catalogue: nt-def-additive-jordan-decomposition. -/
theorem isAdditiveJordanDecomposition_one_add_eps_single :
    let x : lieAlgebra (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) :=
      ⟨(IsNilpotent.isUnit_one_add
        (R := Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))
        (r := (DualNumber.eps : DualNumber ℚ) •
          (LinearMap.single ℚ (fun _ => ℚ) 0 ∘ₗ LinearMap.proj 1).baseChange (DualNumber ℚ))
        ⟨2, by
          rw [pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps]
          exact zero_smul (DualNumber ℚ)
            (_ : Module.End (DualNumber ℚ) (DualNumber ℚ ⊗[ℚ] (Fin 2 → ℚ)))⟩).unit, by
        refine MonoidHom.mem_ker.mpr (Units.ext (LinearMap.ext fun z => ?_))
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s v =>
          simp only [Module.generalLinearGroupFunctor, GrpCat.hom_ofHom]
          erw [Units.coe_map, IsUnit.unit_spec, Units.val_one]
          simp [Module.End.baseChangeAlgHom, TensorProduct.smul_tmul']
        | add x y hx hy => rw [map_add, map_add, hx, hy]⟩
    ∀ [(Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) ⋙ forget GrpCat).IsCorepresentable],
      IsAdditiveJordanDecomposition x 1 x := by
  intro x _
  exact isAdditiveJordanDecomposition_glDual ℚ (Fin 2 → ℚ)
    (LinearMap.single ℚ (fun _ => ℚ) 0 ∘ₗ LinearMap.proj 1)
    ⟨2, LinearMap.ext fun v => funext fun i => by fin_cases i <;> simp [pow_two]⟩

/-- For `GL_2` over `ℚ` (corepresentability a hypothesis) not every function is
conjugation-invariant: invariance of all of `O(G)` would make `G(ℚ)` commutative, and
`l u l⁻¹ ≠ u` for `u = [[1, 1], [0, 1]]`, `l = [[1, 0], [1, 1]]`.
Catches a subalgebra of invariants that imposes no condition (all of `O(G)`).
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjInvariants_GL2_ne_top :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
        map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
        map_id _ := by ext; rfl
        map_comp _ _ := by ext; rfl }
    ∀ [(G ⋙ forget GrpCat).IsCorepresentable], conjInvariants G ≠ ⊤ := by
  intro G _ htop
  have key : ∀ (R : CommAlgCat.{0} ℚ) (g h : G.obj R), h * g * h⁻¹ = g := by
    intro R g h
    apply ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := R)).symm.injective
    refine CommAlgCat.hom_ext (AlgHom.ext fun f => ?_)
    have hf : f ∈ conjInvariants G := htop ▸ Algebra.mem_top
    simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer] at hf
    exact hf R g h
  let u : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
      by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩
  let l : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
      by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩
  have h1 : l * u * l⁻¹ = u := key (.of ℚ ℚ) u l
  have h2 := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) ℚ =>
    (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h1
  simp [u, l, Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- For `GL_2` over `ℚ` (corepresentability a hypothesis) the determinant is a
conjugation-invariant function that is not a constant: some `f ∈ O(G)^{Int G}`, outside the
constants `ℚ ⊆ O(G)`, has `f(g) = det g` for every `g ∈ GL_2(R)`.
Catches invariants cut down to the constants.
Catalogue: nt-con-git-quotient-by-the-conjugation-action. -/
theorem conjInvariants_GL2_det :
    let G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
      { obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) R)
        map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
        map_id _ := by ext; rfl
        map_comp _ _ := by ext; rfl }
    ∀ [(G ⋙ forget GrpCat).IsCorepresentable],
      ∃ f ∈ conjInvariants G, f ∉ (⊥ : Subalgebra ℚ
          (ringOfFunctions (C := CommAlgCat.{0} ℚ) (G ⋙ forget GrpCat))) ∧
        ∀ (R : CommAlgCat.{0} ℚ) (g : Matrix.GeneralLinearGroup (Fin 2) R),
          (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := R)).symm g).hom f =
            (Matrix.GeneralLinearGroup.det g : R) := by
  intro G _
  let e := (G ⋙ forget GrpCat).corepresentableBy
  let x₀ : Matrix.GeneralLinearGroup (Fin 2) (G ⋙ forget GrpCat).coreprX :=
    e.homEquiv (𝟙 _)
  let f : (G ⋙ forget GrpCat).coreprX := (Matrix.GeneralLinearGroup.det x₀ : _)
  have hev : ∀ (R : CommAlgCat.{0} ℚ) (g : Matrix.GeneralLinearGroup (Fin 2) R),
      ((e.homEquiv (Y := R)).symm g).hom f = (Matrix.GeneralLinearGroup.det g : R) := by
    intro R g
    have hg : g = (G ⋙ forget GrpCat).map (e.homEquiv.symm g) x₀ := by
      rw [← e.homEquiv_eq, Equiv.apply_symm_apply]
    conv_rhs => rw [hg]
    show _ = ((Matrix.GeneralLinearGroup.map (e.homEquiv.symm g).hom.toRingHom x₀ :
      Matrix (Fin 2) (Fin 2) R)).det
    simp only [f, Matrix.GeneralLinearGroup.val_det_apply]
    exact RingHom.map_det (e.homEquiv.symm g).hom.toRingHom _
  refine ⟨f, ?_, ?_, hev⟩
  · simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
    intro R g h
    change ((e.homEquiv (Y := R)).symm (h * g * h⁻¹)).hom f =
      ((e.homEquiv (Y := R)).symm g).hom f
    rw [hev, hev, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · rintro ⟨c, hc⟩
    let d : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
        by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩
    have hcf : ∀ (R : CommAlgCat.{0} ℚ) (g : Matrix.GeneralLinearGroup (Fin 2) R),
        algebraMap ℚ R c = (Matrix.GeneralLinearGroup.det g : R) := by
      intro R g
      rw [← hev R g, ← hc]
      exact ((e.homEquiv.symm g).hom.commutes c).symm
    have h1 := hcf (.of ℚ ℚ) 1
    have h2 := hcf (.of ℚ ℚ) d
    simp [d, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h1 h2
    rw [h1] at h2
    norm_num at h2

/-- `T_a(𝔾_a)` computed: a point `x` of `𝔾_a(K[ε]) = K[ε]` is tangent at `a` exactly when its
constant term is `a`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem mem_tangentSpaceAt_additiveGroup_iff (a : K) (x : DualNumber K) :
    (Multiplicative.ofAdd x : (additiveGroup K).obj (.of K (DualNumber K))) ∈
      tangentSpaceAt (additiveGroup K) (Multiplicative.ofAdd a) ↔ TrivSqZeroExt.fst x = a :=
  Multiplicative.ofAdd.injective.eq_iff

/-- `T_a(𝔾_a) = {a + b ε : b ∈ K}`, a line in the tangent bundle `K[ε]`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem tangentSpaceAt_additiveGroup (a : K) :
    tangentSpaceAt (additiveGroup K) (Multiplicative.ofAdd a) =
      Set.range fun b : K => (Multiplicative.ofAdd
        (TrivSqZeroExt.inl a + b • DualNumber.eps : DualNumber K) :
          (additiveGroup K).obj (.of K (DualNumber K))) := by
  refine Set.ext ((Multiplicative.forall (α := DualNumber K)).2 fun y => ?_)
  refine (mem_tangentSpaceAt_additiveGroup_iff K a y).trans ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨TrivSqZeroExt.snd y,
      congrArg Multiplicative.ofAdd (TrivSqZeroExt.ext (by simp) (by simp))⟩
  · rintro ⟨b, hb⟩
    rw [← Multiplicative.ofAdd.injective hb]
    simp

/-- Non-member: `a + ε` is not tangent to `𝔾_a` at a point `b ≠ a`, so the tangent space at a
point is not the whole tangent bundle.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem notMem_tangentSpaceAt_additiveGroup {a b : K} (h : a ≠ b) :
    (Multiplicative.ofAdd (TrivSqZeroExt.inl a + DualNumber.eps : DualNumber K) :
      (additiveGroup K).obj (.of K (DualNumber K))) ∉
      tangentSpaceAt (additiveGroup K) (Multiplicative.ofAdd b) := by
  rw [mem_tangentSpaceAt_additiveGroup_iff]
  simpa using h

/-- The tangent spaces are the fibres of `T(G) → G(K)`: every point of the tangent bundle is
tangent at exactly one point of `G(K)`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem existsUnique_mem_tangentSpaceAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (x : tangentBundle G) :
    ∃! g, x ∈ tangentSpaceAt G g :=
  ⟨_, rfl, fun _ h => h.symm⟩

/-- The zero tangent vector at `g`: the image of `g` under `G(K) → G(K[ε])` is tangent at `g`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem map_ofId_mem_tangentSpaceAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) :
    (G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom g ∈ tangentSpaceAt G g := by
  show (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom
    ((G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom g) = g
  have h : CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)) ≫
      CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) = 𝟙 (CommAlgCat.of K K) :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => by simp)
  rw [← GrpCat.comp_apply, ← G.map_comp, h, G.map_id]
  rfl

/-- The source's form of the tangent space: for an affine group with coordinate ring `K[G]`, a
point `X : K[G] → K[ε]` of the tangent bundle is tangent at `g` exactly when `π ∘ X = ev_g`, for
the augmentation `π : K[ε] → K`.
Catalogue: nt-def-tangent-space-of-an-algebraic-group. -/
theorem mem_tangentSpaceAt_iff_comp (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (g : G.obj (.of K K)) (x : tangentBundle G) :
    x ∈ tangentSpaceAt G g ↔
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x ≫
          CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g := by
  rw [Functor.CorepresentableBy.homEquiv_symm_comp, Equiv.apply_eq_iff_eq]
  rfl

end AlgebraicGeometry.AffineGroupScheme.AlgebraicExample
