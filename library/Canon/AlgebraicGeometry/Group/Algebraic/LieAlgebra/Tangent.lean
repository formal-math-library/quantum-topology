import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Claims

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

/-- For corepresentable `G`, the map `G(R) → G(S)` of an injective `K`-algebra map `R → S` is
injective. -/
theorem map_injective_of_injective (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] {R S : CommAlgCat.{u} K} (f : R ⟶ S)
    (hf : Function.Injective f.hom) : Function.Injective (G.map f).hom := by
  intro a b hab
  let e := (G ⋙ forget GrpCat).corepresentableBy
  have h : e.homEquiv.symm a ≫ f = e.homEquiv.symm b ≫ f := by
    rw [e.homEquiv_symm_comp, e.homEquiv_symm_comp]
    exact congrArg _ hab
  refine e.homEquiv.symm.injective (CommAlgCat.hom_ext (AlgHom.ext fun t => hf ?_))
  exact congrArg (fun φ : _ ⟶ S => φ.hom t) h

/-- The scalars `K → K[ε₁, ε₂]` land in the constants. -/
theorem algebraMap_dualNumber₂ (r : K) :
    algebraMap K (DualNumber₂ K) r = TrivSqZeroExt.inl (TrivSqZeroExt.inl r) := rfl

/-- The `ε₁`-free, `ε₂`-free constant coordinate of `K[ε₁, ε₂]`. -/
def c₀ (z : DualNumber₂ K) : K := z.fst.fst

/-- The `ε₁ ε₂`-coordinate of `K[ε₁, ε₂]`. -/
def c₁₂ (z : DualNumber₂ K) : K := z.snd.snd

/-- The image of `a + bε` under `ε ↦ ε₁ ε₂` has constant coordinate `a`. -/
theorem c₀_epsTo_eps₁₂ (a : DualNumber K) :
    c₀ ((epsTo (eps₁₂ (K := K)) eps₁₂_mul_self).hom a) = a.fst := by
  simp [c₀, epsTo, DualNumber.lift_apply_apply, eps₁₂, eps₁, eps₂, Algebra.ofId_apply,
    algebraMap_dualNumber₂]

/-- The image of `a + bε` under `ε ↦ ε₁ ε₂` has `ε₁ ε₂`-coordinate `b`. -/
theorem c₁₂_epsTo_eps₁₂ (a : DualNumber K) :
    c₁₂ ((epsTo (eps₁₂ (K := K)) eps₁₂_mul_self).hom a) = a.snd := by
  simp [c₁₂, epsTo, DualNumber.lift_apply_apply, eps₁₂, eps₁, eps₂, Algebra.ofId_apply,
    algebraMap_dualNumber₂]

/-- The map `K[ε] → K[ε₁, ε₂]`, `ε ↦ ε₁ ε₂`, is injective. -/
theorem epsTo_eps₁₂_injective :
    Function.Injective (epsTo (K := K) (eps₁₂ (K := K)) eps₁₂_mul_self).hom := by
  intro a b hab
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [← c₀_epsTo_eps₁₂ a, ← c₀_epsTo_eps₁₂ b, hab]
  · rw [← c₁₂_epsTo_eps₁₂ a, ← c₁₂_epsTo_eps₁₂ b, hab]

/-- Piece P2(b): for corepresentable `G`, `x ↦ x(ε₁ ε₂)` is injective on `Lie(G)`. -/
theorem push_eps₁₂_injective (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] :
    Function.Injective (push G (eps₁₂ (K := K)) eps₁₂_mul_self) := fun _ _ hxy =>
  Subtype.ext (map_injective_of_injective G _ epsTo_eps₁₂_injective hxy)

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

/-- The `K`-algebra map `K ⊕ M → K ⊕ N` of a `K`-linear map `f : M → N`, in `CommAlgCat`. -/
abbrev sqzMap {M N : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] (f : M →ₗ[K] N) :
    CommAlgCat.of K (TrivSqZeroExt K M) ⟶ CommAlgCat.of K (TrivSqZeroExt K N) :=
  CommAlgCat.ofHom (TrivSqZeroExt.map f)

section

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- `G` of `sqzMap g` after `G` of `sqzMap f` is `G` of `sqzMap (g ∘ f)`. -/
theorem map_sqzMap_sqzMap {M N P : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M]
    [IsCentralScalar K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P]
    (f : M →ₗ[K] N) (g : N →ₗ[K] P) (w : G.obj (.of K (TrivSqZeroExt K M))) :
    (G.map (sqzMap g)).hom ((G.map (sqzMap f)).hom w) = (G.map (sqzMap (g ∘ₗ f))).hom w := by
  rw [← GrpCat.comp_apply, ← Functor.map_comp]
  congr 3
  exact CommAlgCat.hom_ext (by ext a <;> simp)

/-- `G` of the identity `sqzMap` is the identity. -/
theorem map_sqzMap_id (w : G.obj (.of K (DualNumber K))) :
    (G.map (sqzMap (LinearMap.id : K →ₗ[K] K))).hom w = w := by
  rw [show sqzMap (LinearMap.id : K →ₗ[K] K) = 𝟙 _ from CommAlgCat.hom_ext TrivSqZeroExt.map_id,
    CategoryTheory.Functor.map_id, GrpCat.id_apply]

/-- `G` of the `sqzMap` of the zero map kills `Lie(G)`: it factors through `ε ↦ 0`. -/
theorem map_sqzMap_zero {M : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M]
    [IsCentralScalar K M] (x : lieAlgebra G) :
    (G.map (sqzMap (0 : K →ₗ[K] M))).hom x.1 = 1 := by
  have h : sqzMap (0 : K →ₗ[K] M) = CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ≫
      CommAlgCat.ofHom (Algebra.ofId K (TrivSqZeroExt K M)) := by
    refine CommAlgCat.hom_ext (TrivSqZeroExt.algHom_ext fun m => ?_)
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_comp, AlgHom.comp_apply,
      TrivSqZeroExt.map_inr, LinearMap.zero_apply, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_inr, map_zero, TrivSqZeroExt.inr_zero]
  rw [h, Functor.map_comp, GrpCat.comp_apply, MonoidHom.mem_ker.mp x.2, map_one]

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The map `O(G) → R'` of `G(h)(w)` is `h` after the map `O(G) → R` of `w`. -/
theorem homEquiv_symm_map {R R' : CommAlgCat.{u} K} (w : G.obj R) (h : R ⟶ R')
    (f : (G ⋙ forget GrpCat).coreprX) :
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm ((G.map h).hom w)).hom f =
      h.hom (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm w).hom f) :=
  (congrArg (fun φ => φ.hom f)
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv_symm_comp w h)).symm

/-- `d_x(f)` is the `ε`-part of `x(f) ∈ K[ε]`. -/
theorem tangentDeriv_apply (x : lieAlgebra G) (f : (G ⋙ forget GrpCat).coreprX) :
    tangentDeriv G x f = TrivSqZeroExt.snd
      (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom f) := rfl

/-- The constant part of `x(f) ∈ K[ε]` is `f(1)`, for `x ∈ Lie(G)`. -/
theorem fst_homEquiv_symm (x : lieAlgebra G) (f : (G ⋙ forget GrpCat).coreprX) :
    TrivSqZeroExt.fst (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom f) =
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom f := by
  have h := homEquiv_symm_map G x.1 (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K)) f
  rw [MonoidHom.mem_ker.mp x.2] at h
  exact h.symm

/-- `x ↦ d_x` is injective on `Lie(G)`: the map `O(G) → K[ε]` of `x` is `f ↦ f(1) + ε d_x(f)`. -/
theorem tangentDeriv_injective : Function.Injective (tangentDeriv G) := by
  intro x y hxy
  refine Subtype.ext ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => TrivSqZeroExt.ext ?_ ?_)
  · exact (fst_homEquiv_symm G x f).trans (fst_homEquiv_symm G y f).symm
  · exact LinearMap.congr_fun hxy f

/-- `d_{x y} = d_x + d_y`: the group law of `Lie(G)` adds tangent vectors. -/
theorem tangentDeriv_mul (x y : lieAlgebra G) :
    tangentDeriv G (x * y) = tangentDeriv G x + tangentDeriv G y := by
  let i₁ := LinearMap.inl K K K
  let i₂ := LinearMap.inr K K K
  let p₁ := LinearMap.fst K K K
  let p₂ := LinearMap.snd K K K
  let z := (G.map (sqzMap i₁)).hom x.1 * (G.map (sqzMap i₂)).hom y.1
  have hs : (G.map (sqzMap (p₁ + p₂))).hom z = (x * y).1 := by
    have e₁ : (p₁ + p₂) ∘ₗ i₁ = LinearMap.id := by ext; simp [p₁, p₂, i₁]
    have e₂ : (p₁ + p₂) ∘ₗ i₂ = LinearMap.id := by ext; simp [p₁, p₂, i₂]
    simp only [z, map_mul, map_sqzMap_sqzMap, e₁, e₂, map_sqzMap_id]
    rfl
  have h₁ : (G.map (sqzMap p₁)).hom z = x.1 := by
    have e₁ : p₁ ∘ₗ i₁ = LinearMap.id := by ext; simp [p₁, i₁]
    have e₂ : p₁ ∘ₗ i₂ = 0 := by ext; simp [p₁, i₂]
    simp only [z, map_mul, map_sqzMap_sqzMap, e₁, e₂, map_sqzMap_id, map_sqzMap_zero, mul_one]
  have h₂ : (G.map (sqzMap p₂)).hom z = y.1 := by
    have e₁ : p₂ ∘ₗ i₁ = 0 := by ext; simp [p₂, i₁]
    have e₂ : p₂ ∘ₗ i₂ = LinearMap.id := by ext; simp [p₂, i₂]
    simp only [z, map_mul, map_sqzMap_sqzMap, e₁, e₂, map_sqzMap_id, map_sqzMap_zero, one_mul]
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, tangentDeriv_apply, tangentDeriv_apply, tangentDeriv_apply, ← hs,
    ← h₁, ← h₂, homEquiv_symm_map, homEquiv_symm_map, homEquiv_symm_map]
  simp [p₁, p₂]

/-- `d_{c • x} = c d_x`: the scalar action of `Lie(G)` scales tangent vectors. -/
theorem tangentDeriv_smul (c : K) (x : lieAlgebra G) :
    tangentDeriv G (c • x) = c • tangentDeriv G x := by
  refine LinearMap.ext fun f => ?_
  change TrivSqZeroExt.snd (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      ((G.map (sqzMap (c • LinearMap.id))).hom x.1)).hom f) = c • tangentDeriv G x f
  rw [homEquiv_symm_map, tangentDeriv_apply]
  simp

/-- `d_1 = 0`. -/
theorem tangentDeriv_one : tangentDeriv G (1 : lieAlgebra G) = 0 := by
  have h := tangentDeriv_mul G 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

/-- `Lie(G)` is commutative. -/
theorem lie_mul_comm (x y : lieAlgebra G) : x * y = y * x :=
  tangentDeriv_injective G (by rw [tangentDeriv_mul, tangentDeriv_mul, add_comm])

/-- `d_x` is a derivation at `1`: `d_x(f g) = f(1) d_x(g) + g(1) d_x(f)`. -/
theorem tangentDeriv_mul_apply (x : lieAlgebra G) (f g : (G ⋙ forget GrpCat).coreprX) :
    tangentDeriv G x (f * g) =
      ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom f *
          tangentDeriv G x g +
        ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom g *
          tangentDeriv G x f := by
  rw [tangentDeriv_apply, tangentDeriv_apply, tangentDeriv_apply, ← fst_homEquiv_symm G x f,
    ← fst_homEquiv_symm G x g, map_mul, TrivSqZeroExt.snd_mul]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- `d_x` kills the scalars `K ⊆ O(G)`. -/
theorem tangentDeriv_algebraMap (x : lieAlgebra G) (c : K) :
    tangentDeriv G x (algebraMap K _ c) = 0 := by
  rw [tangentDeriv_apply, AlgHom.commutes]
  rfl

/-- Two points of `Lie(G)` whose tangent vectors agree on a generating set of `O(G)` are
equal. -/
theorem eq_of_tangentDeriv_eq_on {s : Set (G ⋙ forget GrpCat).coreprX}
    (hs : Algebra.adjoin K s = ⊤) {x y : lieAlgebra G}
    (h : ∀ f ∈ s, tangentDeriv G x f = tangentDeriv G y f) : x = y := by
  refine tangentDeriv_injective G (LinearMap.ext fun f => ?_)
  have hf : f ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c => rw [tangentDeriv_algebraMap, tangentDeriv_algebraMap]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [tangentDeriv_mul_apply, tangentDeriv_mul_apply, ha, hb]

end

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- `Lie(G)` written additively: products become sums. -/
def LieVec : Type u := Additive (lieAlgebra G)

variable {G} in
/-- A point of `Lie(G)` seen as a vector of `LieVec G`. -/
def toVec (x : lieAlgebra G) : LieVec G := Additive.ofMul x

variable {G} in
/-- A vector of `LieVec G` seen as a point of `Lie(G)`. -/
def ofVec (v : LieVec G) : lieAlgebra G := Additive.toMul v

/-- The scalar action on `LieVec G` is the tree's action on `Lie(G)`. -/
instance instSMulLieVec : SMul K (LieVec G) := ⟨fun c v => toVec (c • ofVec v)⟩

/-- `toVec` is injective. -/
theorem toVec_injective : Function.Injective (toVec (G := G)) := Additive.ofMul.injective

/-- `toVec` takes the tree's scalar action to that of `LieVec G`. -/
theorem toVec_smul (c : K) (x : lieAlgebra G) : toVec (c • x) = c • toVec x := rfl

section

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `LieVec G` is a commutative group: `Lie(G)` of a corepresentable `G` is commutative. -/
instance instAddCommGroupLieVec : AddCommGroup (LieVec G) :=
  { (inferInstance : AddGroup (Additive (lieAlgebra G))) with
    add_comm := fun a b => lie_mul_comm G (Additive.toMul a) (Additive.toMul b) }

/-- `toVec` takes products to sums. -/
theorem toVec_mul (x y : lieAlgebra G) : toVec (x * y) = toVec x + toVec y := rfl

/-- `toVec` takes `1` to `0`. -/
theorem toVec_one : toVec (1 : lieAlgebra G) = 0 := rfl

/-- `toVec` of a product of a list is the sum of the `toVec`s. -/
theorem toVec_list_prod (l : List (lieAlgebra G)) : toVec l.prod = (l.map toVec).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.sum_cons, toVec_mul, ih]

/-- The tangent vector `v ↦ d_v` on `LieVec G`, an additive map. -/
def tangentAddHom : LieVec G →+ ((G ⋙ forget GrpCat).coreprX →ₗ[K] K) where
  toFun v := tangentDeriv G (ofVec v)
  map_zero' := tangentDeriv_one G
  map_add' a b := tangentDeriv_mul G (ofVec a) (ofVec b)

/-- `LieVec G` is a `K`-vector space, its laws carried along the injective `v ↦ d_v`. -/
instance instModuleLieVec : Module K (LieVec G) :=
  Function.Injective.module K (tangentAddHom G)
    ((tangentDeriv_injective G).comp Additive.toMul.injective)
    fun c v => tangentDeriv_smul G c (ofVec v)

/-- The tangent vector `v ↦ d_v`, a `K`-linear injection `LieVec G → Hom_K(O(G), K)`. -/
def tangentLinear : LieVec G →ₗ[K] ((G ⋙ forget GrpCat).coreprX →ₗ[K] K) where
  toFun v := tangentDeriv G (ofVec v)
  map_add' a b := tangentDeriv_mul G (ofVec a) (ofVec b)
  map_smul' c v := tangentDeriv_smul G c (ofVec v)

/-- For an algebraic group (`O(G)` of finite type) `LieVec G` is finite-dimensional. -/
theorem finite_lieVec (hG : IsAlgebraicGroup G) : Module.Finite K (LieVec G) := by
  obtain ⟨t, ht⟩ := hG.out
  let r : ((G ⋙ forget GrpCat).coreprX →ₗ[K] K) →ₗ[K] (t → K) :=
    LinearMap.pi fun i => LinearMap.applyₗ (i : (G ⋙ forget GrpCat).coreprX)
  refine Module.Finite.of_injective (r ∘ₗ tangentLinear G) fun v w hvw => ?_
  exact eq_of_tangentDeriv_eq_on G ht fun f hf => congrFun hvw ⟨f, hf⟩

/-- Piece P1 for one `G`: the vector space laws of `Lie(G)` and finite dimension for an
algebraic group. -/
theorem vectorSpaceAxioms : VectorSpaceAxioms G where
  mul_comm := lie_mul_comm G
  smul_mul c x y := Subtype.ext (map_mul _ x.1 y.1)
  add_smul c d x := tangentDeriv_injective G (by
    rw [tangentDeriv_mul, tangentDeriv_smul, tangentDeriv_smul, tangentDeriv_smul, add_smul])
  mul_smul c d x := tangentDeriv_injective G (by
    rw [tangentDeriv_smul, tangentDeriv_smul, tangentDeriv_smul, mul_smul])
  one_smul x := tangentDeriv_injective G (by rw [tangentDeriv_smul, one_smul])
  zero_smul x := tangentDeriv_injective G (by
    rw [tangentDeriv_smul, zero_smul, tangentDeriv_one])
  finite hG := by
    have := finite_lieVec G hG
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K) (M := LieVec G)
    refine ⟨List.ofFn fun i => ofVec (s i), fun x => ?_⟩
    have hx : toVec x ∈ Submodule.span K (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨fun i => c (Fin.cast List.length_ofFn i), toVec_injective G ?_⟩
    rw [toVec_list_prod, List.map_ofFn, List.sum_ofFn, ← hc]
    refine (Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => ?_).symm
    rw [Function.comp_apply, List.get_ofFn]
    rfl

end

/-- Piece P1: for every affine `G`, `Lie(G)` is a `K`-vector space, finite-dimensional when `G`
is algebraic. -/
theorem vectorSpaceStatement : VectorSpaceStatement (K := K) := fun G _ => vectorSpaceAxioms G

end AlgebraicGeometry.AffineGroupScheme.LieBracket
