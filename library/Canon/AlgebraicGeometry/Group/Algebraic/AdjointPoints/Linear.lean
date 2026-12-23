import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Tangent

universe u

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGroup

variable {K : Type u} [Field K]

/-- The `ε`-coefficient `K[ε] ⊗_K R → R`, `(a + bε) ⊗ r ↦ b r`, a `K`-linear map. With the
constant part (the standing map `K[ε] ⊗ R → R`, `ε ↦ 0`) it fixes an element of `K[ε] ⊗ R`
(`eq_of_parts_eq`).

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def epsPart (R : CommAlgCat.{u} K) : DualNumber K ⊗[K] R →ₗ[K] R :=
  TensorProduct.lid K R ∘ₗ TensorProduct.map (TrivSqZeroExt.sndHom (R := K) (M := K))
    LinearMap.id

/-- `epsPart` on a pure tensor: `(a + bε) ⊗ r ↦ b r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_tmul (R : CommAlgCat.{u} K) (c : DualNumber K) (r : R) :
    epsPart R (c ⊗ₜ[K] r) = TrivSqZeroExt.snd c • r := by
  simp [epsPart, TrivSqZeroExt.sndHom]
  rfl

/-- The standing constant part `K[ε] ⊗ R → R`, `ε ↦ 0`, on a pure tensor: `(a + bε) ⊗ r ↦ a r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem constPart_tmul (R : CommAlgCat.{u} K) (c : DualNumber K) (r : R) :
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom (c ⊗ₜ[K] r) =
      TrivSqZeroExt.fst c • r := by
  change Algebra.TensorProduct.lid K R
    (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom K K K) (AlgHom.id K R) (c ⊗ₜ[K] r)) = _
  simp

/-- Every `z ∈ K[ε] ⊗ R` is `1 ⊗ a + ε ⊗ b`, `a` its constant part and `b` its `ε`-part.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem eq_one_tmul_add_eps_tmul (R : CommAlgCat.{u} K) (z : DualNumber K ⊗[K] R) :
    z = (1 : DualNumber K) ⊗ₜ[K]
        ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom z +
      (DualNumber.eps : DualNumber K) ⊗ₜ[K] epsPart R z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c r =>
    rw [constPart_tmul, epsPart_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  | add a b ha hb =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [ha, hb]
    abel

/-- An element of `K[ε] ⊗ R` is fixed by its constant part and its `ε`-part.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem eq_of_parts_eq (R : CommAlgCat.{u} K) {z w : DualNumber K ⊗[K] R}
    (h₀ : ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom z =
      ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom w)
    (h₁ : epsPart R z = epsPart R w) : z = w := by
  rw [eq_one_tmul_add_eps_tmul R z, eq_one_tmul_add_eps_tmul R w, h₀, h₁]

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The tangent map on `R`-points: for `x ∈ 𝔤(R)`, `d_x : O(G) → R` is the `ε`-part of the
`K`-algebra map `O(G) → K[ε] ⊗ R` of `x`. Not claimed here: the comparison at `R = K` with the
standing tangent vector.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def tangentDerivAt (R : CommAlgCat.{u} K) (x : lieAlgebraPoints G R) :
    (G ⋙ forget GrpCat).coreprX →ₗ[K] R :=
  epsPart R ∘ₗ ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom.toLinearMap

/-- `d_x(f)` is the `ε`-part of `x(f) ∈ K[ε] ⊗ R`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_apply (R : CommAlgCat.{u} K) (x : lieAlgebraPoints G R)
    (f : (G ⋙ forget GrpCat).coreprX) :
    tangentDerivAt G R x f =
      epsPart R (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom f) := rfl

/-- The constant part of `x(f) ∈ K[ε] ⊗ R` is `f(1)`, for `x ∈ 𝔤(R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem constPart_homEquiv_symm (R : CommAlgCat.{u} K) (x : lieAlgebraPoints G R)
    (f : (G ⋙ forget GrpCat).coreprX) :
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom
        (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom f) =
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj R)).hom f := by
  have h := homEquiv_symm_map G x.1
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom) f
  rw [MonoidHom.mem_ker.mp x.2] at h
  exact h.symm

/-- `x ↦ d_x` is injective on `𝔤(R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_injective (R : CommAlgCat.{u} K) :
    Function.Injective (tangentDerivAt G R) := by
  intro x y hxy
  refine Subtype.ext ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => eq_of_parts_eq R ?_ ?_)
  · exact (constPart_homEquiv_symm G R x f).trans (constPart_homEquiv_symm G R y f).symm
  · exact LinearMap.congr_fun hxy f

end AlgebraicGroup

namespace AlgebraicGroup

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (R : CommAlgCat.{u} K)

/-- `sqzMap g ▷ R` after `sqzMap f ▷ R` is `sqzMap (g ∘ f) ▷ R`, under any `G`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem map_sqzMap_whisker_sqzMap {M N P : Type u}
    [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [AddCommGroup P] [Module K P]
    [Module Kᵐᵒᵖ P] [IsCentralScalar K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P)
    (w : G.obj (CommAlgCat.of K (TrivSqZeroExt K M) ⊗ R)) :
    (G.map (sqzMap g ▷ R)).hom ((G.map (sqzMap f ▷ R)).hom w) =
      (G.map (sqzMap (g ∘ₗ f) ▷ R)).hom w := by
  have h : sqzMap f ≫ sqzMap g = sqzMap (g ∘ₗ f) := CommAlgCat.hom_ext (by ext a <;> simp)
  rw [← GrpCat.comp_apply, ← Functor.map_comp, ← comp_whiskerRight, h]

/-- `sqzMap id ▷ R` is the identity, under any `G`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem map_sqzMap_id_whisker (w : G.obj (CommAlgCat.of K (DualNumber K) ⊗ R)) :
    (G.map (sqzMap (LinearMap.id : K →ₗ[K] K) ▷ R)).hom w = w := by
  rw [show sqzMap (LinearMap.id : K →ₗ[K] K) = 𝟙 _ from CommAlgCat.hom_ext TrivSqZeroExt.map_id,
    id_whiskerRight, CategoryTheory.Functor.map_id, GrpCat.id_apply]

/-- `sqzMap 0 ▷ R` kills `𝔤(R)`: it factors through the map `K[ε] ⊗ R → R`, `ε ↦ 0`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem map_sqzMap_zero_whisker {M : Type u}
    [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    (x : lieAlgebraPoints G R) :
    (G.map (sqzMap (0 : K →ₗ[K] M) ▷ R)).hom x.1 = 1 := by
  have h0 : sqzMap (0 : K →ₗ[K] M) = CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ≫
      CommAlgCat.ofHom (Algebra.ofId K (TrivSqZeroExt K M)) := by
    refine CommAlgCat.hom_ext (TrivSqZeroExt.algHom_ext fun m => ?_)
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_comp, AlgHom.comp_apply,
      TrivSqZeroExt.map_inr, LinearMap.zero_apply, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_inr, map_zero, TrivSqZeroExt.inr_zero]
  have h : sqzMap (0 : K →ₗ[K] M) ▷ R =
      ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom) ≫ (λ_ R).inv ≫
        (CommAlgCat.ofHom (Algebra.ofId K (TrivSqZeroExt K M)) ▷ R) := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h0]
  rw [h, Functor.map_comp, GrpCat.comp_apply, MonoidHom.mem_ker.mp x.2, map_one]

/-- The `ε`-part adds along `K[ε₁, ε₂] ⊗ R → K[ε] ⊗ R`: `ε₁, ε₂ ↦ ε` is the sum of `ε₁ ↦ ε, ε₂ ↦ 0`
and `ε₁ ↦ 0, ε₂ ↦ ε` on `ε`-parts.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_whisker_add (w : TrivSqZeroExt K (K × K) ⊗[K] R) :
    epsPart R ((sqzMap (LinearMap.fst K K K + LinearMap.snd K K K) ▷ R).hom w) =
      epsPart R ((sqzMap (LinearMap.fst K K K) ▷ R).hom w) +
        epsPart R ((sqzMap (LinearMap.snd K K K) ▷ R).hom w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c r =>
    simp only [CommAlgCat.whiskerRight_hom, CommAlgCat.hom_ofHom]
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, epsPart_tmul, epsPart_tmul, epsPart_tmul]
    simp [add_smul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]; abel

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `d_{x y} = d_x + d_y`: the group law of `𝔤(R)` adds tangent maps.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_mul (x y : lieAlgebraPoints G R) :
    tangentDerivAt G R (x * y) = tangentDerivAt G R x + tangentDerivAt G R y := by
  let i₁ := LinearMap.inl K K K
  let i₂ := LinearMap.inr K K K
  let p₁ := LinearMap.fst K K K
  let p₂ := LinearMap.snd K K K
  let z := (G.map (sqzMap i₁ ▷ R)).hom x.1 * (G.map (sqzMap i₂ ▷ R)).hom y.1
  have hs : (G.map (sqzMap (p₁ + p₂) ▷ R)).hom z = (x * y).1 := by
    have e₁ : (p₁ + p₂) ∘ₗ i₁ = LinearMap.id := by ext; simp [p₁, p₂, i₁]
    have e₂ : (p₁ + p₂) ∘ₗ i₂ = LinearMap.id := by ext; simp [p₁, p₂, i₂]
    simp only [z, map_mul, map_sqzMap_whisker_sqzMap, e₁, e₂, map_sqzMap_id_whisker]
    rfl
  have h₁ : (G.map (sqzMap p₁ ▷ R)).hom z = x.1 := by
    have e₁ : p₁ ∘ₗ i₁ = LinearMap.id := by ext; simp [p₁, i₁]
    have e₂ : p₁ ∘ₗ i₂ = 0 := by ext; simp [p₁, i₂]
    simp only [z, map_mul, map_sqzMap_whisker_sqzMap, e₁, e₂, map_sqzMap_id_whisker,
      map_sqzMap_zero_whisker, mul_one]
  have h₂ : (G.map (sqzMap p₂ ▷ R)).hom z = y.1 := by
    have e₁ : p₂ ∘ₗ i₁ = 0 := by ext; simp [p₂, i₁]
    have e₂ : p₂ ∘ₗ i₂ = LinearMap.id := by ext; simp [p₂, i₂]
    simp only [z, map_mul, map_sqzMap_whisker_sqzMap, e₁, e₂, map_sqzMap_id_whisker,
      map_sqzMap_zero_whisker, one_mul]
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, tangentDerivAt_apply, tangentDerivAt_apply, tangentDerivAt_apply,
    ← hs, ← h₁, ← h₂, homEquiv_symm_map, homEquiv_symm_map, homEquiv_symm_map]
  exact epsPart_whisker_add R _

/-- `𝔤(R)` is commutative, for a corepresentable `G`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem lieAlgebraPoints_mul_comm (x y : lieAlgebraPoints G R) : x * y = y * x :=
  tangentDerivAt_injective G R (by rw [tangentDerivAt_mul, tangentDerivAt_mul, add_comm])

end AlgebraicGroup

namespace AlgebraicGroup

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (R : CommAlgCat.{u} K)

/-- The `K`-algebra endomorphism `μ_r` of `K[ε] ⊗ R` with `ε ⊗ 1 ↦ ε ⊗ r` and `1 ⊗ s ↦ 1 ⊗ s`:
it scales the `ε`-part by `r` and keeps the constant part. Through it `r ∈ R` acts on `𝔤(R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def epsScale (r : R) :
    CommAlgCat.of K (DualNumber K) ⊗ R ⟶ CommAlgCat.of K (DualNumber K) ⊗ R :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift
    (DualNumber.lift ⟨(Algebra.ofId K (DualNumber K ⊗[K] R),
      (DualNumber.eps : DualNumber K) ⊗ₜ[K] r), by
        rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps,
          TensorProduct.zero_tmul], fun _ => Commute.all _ _⟩)
    Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _))

/-- `μ_r` on a pure tensor: `(a + bε) ⊗ s ↦ 1 ⊗ a s + ε ⊗ b r s`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem epsScale_tmul (r : R) (c : DualNumber K) (s : R) :
    (epsScale R r).hom (c ⊗ₜ[K] s) =
      (1 : DualNumber K) ⊗ₜ[K] (TrivSqZeroExt.fst c • s) +
        (DualNumber.eps : DualNumber K) ⊗ₜ[K] (TrivSqZeroExt.snd c • (r * s)) := by
  change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (c ⊗ₜ[K] s) = _
  rw [Algebra.TensorProduct.lift_tmul, DualNumber.lift_apply_apply, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul]
  change (algebraMap K (DualNumber K ⊗[K] R) (TrivSqZeroExt.fst c) +
      algebraMap K (DualNumber K ⊗[K] R) (TrivSqZeroExt.snd c) *
        ((DualNumber.eps : DualNumber K) ⊗ₜ[K] r)) * ((1 : DualNumber K) ⊗ₜ[K] s) = _
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  erw [Distrib.right_distrib (R := DualNumber K ⊗[K] R), smul_mul_assoc, smul_mul_assoc]
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_mul]
  erw [smul_mul_assoc]
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one]

/-- `μ_r` keeps the constant part: `(μ_r z)(ε ↦ 0) = z(ε ↦ 0)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem constPart_epsScale (r : R) (z : DualNumber K ⊗[K] R) :
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom
        ((epsScale R r).hom z) =
      ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c s =>
    rw [epsScale_tmul, map_add, constPart_tmul, constPart_tmul, constPart_tmul]
    simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- `μ_r` scales the `ε`-part by `r`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_epsScale (r : R) (z : DualNumber K ⊗[K] R) :
    epsPart R ((epsScale R r).hom z) = r * epsPart R z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c s =>
    rw [epsScale_tmul, map_add, epsPart_tmul, epsPart_tmul, epsPart_tmul]
    simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]

/-- `μ_r` lies over `R`: it commutes with the map `K[ε] ⊗ R → R`, `ε ↦ 0`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem epsScale_comp_constPart (r : R) :
    epsScale R r ≫ ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom) =
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom :=
  CommAlgCat.hom_ext (AlgHom.ext fun z => constPart_epsScale R r z)

/-- The scalar action of `r ∈ R` on `𝔤(R)`: `r • x = G(μ_r)(x)`, `μ_r : ε ↦ r ε`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def lieSMulAt (r : R) (x : lieAlgebraPoints G R) : lieAlgebraPoints G R :=
  ⟨(G.map (epsScale R r)).hom x.1, by
    refine MonoidHom.mem_ker.mpr ?_
    rw [← GrpCat.comp_apply, ← Functor.map_comp, epsScale_comp_constPart]
    exact MonoidHom.mem_ker.mp x.2⟩

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `d_{r • x} = r d_x`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_lieSMulAt (r : R) (x : lieAlgebraPoints G R) :
    tangentDerivAt G R (lieSMulAt G R r x) = r • tangentDerivAt G R x := by
  refine LinearMap.ext fun f => ?_
  rw [tangentDerivAt_apply, LinearMap.smul_apply, tangentDerivAt_apply, smul_eq_mul]
  change epsPart R (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    ((G.map (epsScale R r)).hom x.1)).hom f) = _
  rw [homEquiv_symm_map, epsPart_epsScale]

/-- `d_1 = 0`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentDerivAt_one : tangentDerivAt G R 1 = 0 := by
  have h := tangentDerivAt_mul G R 1 1
  rw [mul_one] at h
  exact add_eq_left.mp h.symm

end AlgebraicGroup

namespace AlgebraicGroup

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (R : CommAlgCat.{u} K)

/-- `𝔤(R)` written additively, `1 + εX ↦ X`; for a corepresentable `G` an `R`-module, the
`R`-points of the Lie algebra as a module over `R`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def LieVecAt : Type u := Additive (lieAlgebraPoints G R)

namespace LieVecAt

/-- `LieVecAt G R` is an additive group, that of `𝔤(R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
instance instAddGroup : AddGroup (LieVecAt G R) :=
  inferInstanceAs (AddGroup (Additive (lieAlgebraPoints G R)))

/-- The scalar action of `R` on `LieVecAt G R`, that of `lieSMulAt`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
instance instSMul : SMul R (LieVecAt G R) :=
  ⟨fun r v => Additive.ofMul (lieSMulAt G R r (Additive.toMul v))⟩

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `LieVecAt G R` is commutative: `𝔤(R)` of a corepresentable `G` is commutative.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
instance instAddCommGroup : AddCommGroup (LieVecAt G R) :=
  { instAddGroup G R with
    add_comm := fun a b =>
      lieAlgebraPoints_mul_comm G R (Additive.toMul a) (Additive.toMul b) }

/-- The tangent map `v ↦ d_v` on `LieVecAt G R`, an additive map into `Hom_K(O(G), R)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
def tangentAddHom : LieVecAt G R →+ ((G ⋙ forget GrpCat).coreprX →ₗ[K] R) where
  toFun v := tangentDerivAt G R (Additive.toMul v)
  map_zero' := tangentDerivAt_one G R
  map_add' a b := tangentDerivAt_mul G R (Additive.toMul a) (Additive.toMul b)

/-- `LieVecAt G R` is an `R`-module, its laws carried along the injective `v ↦ d_v`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
instance instModule : Module R (LieVecAt G R) :=
  Function.Injective.module R (tangentAddHom G R)
    ((tangentDerivAt_injective G R).comp Additive.toMul.injective)
    fun r v => tangentDerivAt_lieSMulAt G R r (Additive.toMul v)

end LieVecAt

/-- `μ_r` fixes the image of `R`: `μ_r (1 ⊗ s) = 1 ⊗ s`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem iota_comp_epsScale (r : R) :
    ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R)) ≫ epsScale R r =
      (λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun s => ?_)
  have hι : ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R)).hom s =
      (1 : DualNumber K) ⊗ₜ[K] s := by
    change Algebra.TensorProduct.map (TrivSqZeroExt.inlAlgHom K K K) (AlgHom.id K R)
      ((1 : K) ⊗ₜ[K] s) = _
    simp
  change (epsScale R r).hom
    (((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R)).hom s) = _
  rw [hι, epsScale_tmul]
  simp

/-- `Ad_R(g)` is `R`-linear: it commutes with the scalar action `r • x = G(μ_r)(x)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Stacks Project, Tag 0B28.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_lieSMulAt (r : R) (g : G.obj R) (x : lieAlgebraPoints G R) :
    adjointAt G R g (lieSMulAt G R r x) = lieSMulAt G R r (adjointAt G R g x) := by
  have hg : (G.map (epsScale R r)).hom ((G.map ((λ_ R).inv ≫
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R))).hom g) =
      (G.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom K K K) ▷ R))).hom g := by
    rw [← GrpCat.comp_apply, ← Functor.map_comp, iota_comp_epsScale]
  refine Subtype.ext ?_
  change _ = (G.map (epsScale R r)).hom (adjointAt G R g x).1
  rw [adjointAt_val, adjointAt_val, map_mul, map_mul, map_inv, hg]
  rfl

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The adjoint action on `R`-points as `R`-linear automorphisms,
`Ad_R : G(R) → GL_R(𝔤(R))`, `Ad_R(g) v = g v g⁻¹` (given by `adjointAt`, read on the `R`-module
`LieVecAt G R`). Not claimed: `𝔤(R) ≃ R ⊗_K 𝔤(K)`, so this is not the usual
`Ad : G → GL(g)`.

Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2; Michor, Topics in
Differential Geometry (the adjoint representation).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def adjointLinearAt : G.obj R →* (LieVecAt G R ≃ₗ[R] LieVecAt G R) where
  toFun g :=
    { toFun := fun v => Additive.ofMul (adjointAt G R g (Additive.toMul v))
      invFun := fun v => Additive.ofMul (adjointAt G R g⁻¹ (Additive.toMul v))
      map_add' := fun a b => map_mul (adjointAt G R g) (Additive.toMul a) (Additive.toMul b)
      map_smul' := fun r v => adjointAt_lieSMulAt G R r g (Additive.toMul v)
      left_inv := fun v => by
        change adjointAt G R g⁻¹ (adjointAt G R g (Additive.toMul v)) = Additive.toMul v
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun v => by
        change adjointAt G R g (adjointAt G R g⁻¹ (Additive.toMul v)) = Additive.toMul v
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] }
  map_one' := LinearEquiv.ext fun v => by
    change adjointAt G R 1 (Additive.toMul v) = Additive.toMul v
    rw [map_one, MulAut.one_apply]
  map_mul' g h := LinearEquiv.ext fun v => by
    change adjointAt G R (g * h) (Additive.toMul v) =
      adjointAt G R g (adjointAt G R h (Additive.toMul v))
    rw [map_mul, MulAut.mul_apply]

end AlgebraicGroup
