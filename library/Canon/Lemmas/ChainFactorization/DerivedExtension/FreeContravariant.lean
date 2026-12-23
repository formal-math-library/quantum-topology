/-
Free contravariant dg functors on families of complexes.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Coend
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex

/-!
# Free contravariant dg functors

The free contravariant dg functor on a family of complexes `M` takes `a` to the sum over `x` of
`M x ⊗ Hom(a, x)`.

* `ChainFactorization.DerivedExtension.free`, `freeMap`, `freeCounit`: the functor, its maps and
  the evaluation onto a contravariant dg functor, with the section `freeSection` at each object.
* `ChainFactorization.DerivedExtension.coendFreeEquiv`: tensoring it over `A` with a left module
  `N` gives the sum of the `M x ⊗ N x`.
-/

universe u v

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A]

/-- The complex of morphisms between two objects. -/
@[reducible]
def homComplex (a x : A) : GComplex.{u, u} R where
  carrier := ModuleCat.of R (a ⟶ x)
  deg := homDeg a x
  decomposition := ChainDGCategory.decomposition a x
  d := ChainDGCategory.d a x
  d_mem := ChainDGCategory.d_mem
  d_d := ChainDGCategory.d_d

variable (M : ComplexFamily.{u, u} R A)

/-- The complex of the free functor at an object. -/
@[reducible]
def freeComplex (a : A) : GComplex.{u, u} R :=
  GComplex.sum fun x => GComplex.tensor (GComplex.ofFamily M x) (homComplex a x)

/-- The elements of the free functor at an object. -/
abbrev FreeCarrier (a : A) : Type u := ⨁ x : A, M.obj x ⊗[R] (a ⟶ x)

/-- The generator `m g` of the free functor. -/
def freeGen (a x : A) : M.obj x →ₗ[R] (a ⟶ x) →ₗ[R] FreeCarrier M a :=
  (TensorProduct.mk R (M.obj x) (a ⟶ x)).compr₂
    (DirectSum.lof R A (fun y => M.obj y ⊗[R] (a ⟶ y)) x)

/-- The map out of the free functor at `a` with given values on generators. -/
def freeLift {a : A} {T : Type v} [AddCommMonoid T] [Module R T]
    (β : ∀ x, M.obj x →ₗ[R] (a ⟶ x) →ₗ[R] T) : FreeCarrier M a →ₗ[R] T :=
  DirectSum.toModule R A T fun x => TensorProduct.lift (β x)

omit [ChainDGCategory R A] in
@[simp]
theorem freeLift_freeGen {a x : A} {T : Type v} [AddCommMonoid T] [Module R T]
    (β : ∀ x, M.obj x →ₗ[R] (a ⟶ x) →ₗ[R] T) (m : M.obj x) (g : a ⟶ x) :
    freeLift M β (freeGen M a x m g) = β x m g := by
  simp [freeLift, freeGen]

/-- Linear maps that agree on homogeneous generators agree. -/
theorem free_hom_ext {a : A} {T : Type v} [AddCommMonoid T] [Module R T]
    {f f' : FreeCarrier M a →ₗ[R] T}
    (h : ∀ (x : A) (p q : ℤ) (m : M.obj x) (g : a ⟶ x), m ∈ M.deg x p → g ∈ homDeg a x q →
      f (freeGen M a x m g) = f' (freeGen M a x m g)) : f = f' := by
  refine DirectSum.linearMap_ext _ fun x => LinearMap.ext ?_
  exact GComplex.tensor_induction (GComplex.ofFamily M x) (homComplex a x) (by simp)
    (fun hm hg => h x _ _ _ _ hm hg) (fun s t hs ht => by simp only [map_add, hs, ht])

theorem freeGen_mem {a x : A} {p q n : ℤ} {m : M.obj x} {g : a ⟶ x} (hm : m ∈ M.deg x p)
    (hg : g ∈ homDeg a x q) (h : p + q = n) : freeGen M a x m g ∈ (freeComplex M a).deg n :=
  GComplex.lof_mem (fun y => GComplex.tensor (GComplex.ofFamily M y) (homComplex a y))
    (GComplex.tmul_mem (GComplex.ofFamily M x) (homComplex a x) hm hg h)

/-- A submodule with the generators of degree `n` contains all elements of degree `n`. -/
theorem free_deg_le {a : A} {n : ℤ} {S : Submodule R (FreeCarrier M a)}
    (h : ∀ (x : A) (p q : ℤ) (m : M.obj x) (g : a ⟶ x), m ∈ M.deg x p → g ∈ homDeg a x q →
      p + q = n → freeGen M a x m g ∈ S) : (freeComplex M a).deg n ≤ S :=
  iSup_le fun x => Submodule.map_le_iff_le_comap.2 (iSup_le fun p =>
    Submodule.map₂_le.2 fun m hm g hg => h x p (n - p) m g hm hg (by ring))

/-- The differential of the free functor. -/
def freeD (a : A) : FreeCarrier M a →ₗ[R] FreeCarrier M a :=
  (freeComplex M a).d

theorem freeD_freeGen {a x : A} {p : ℤ} {m : M.obj x} (hm : m ∈ M.deg x p) (g : a ⟶ x) :
    freeD M a (freeGen M a x m g) =
      freeGen M a x (M.d x m) g + GComplex.koszul R p • freeGen M a x m (d a x g) := by
  show DirectSum.lmap (fun y => GComplex.tensorDiff (GComplex.ofFamily M y) (homComplex a y))
    (DirectSum.lof R A (fun y => M.obj y ⊗[R] (a ⟶ y)) x (m ⊗ₜ g)) = _
  refine (DirectSum.lmap_lof _ _ _).trans ?_
  rw [GComplex.tensorDiff_tmul (GComplex.ofFamily M x) (homComplex a x) hm, map_add, map_smul]
  rfl

/-- Precomposition on the generators. -/
def freeAct (a b : A) : (a ⟶ b) →ₗ[R] FreeCarrier M b →ₗ[R] FreeCarrier M a :=
  LinearMap.flip (freeLift M fun x => LinearMap.compl₂
    (LinearMap.llcomp R (a ⟶ b) (a ⟶ x) (FreeCarrier M a) ∘ₗ freeGen M a x)
    (Linear.comp a b x).flip)

omit [ChainDGCategory R A] in
@[simp]
theorem freeAct_freeGen {a b x : A} (φ : a ⟶ b) (m : M.obj x) (g : b ⟶ x) :
    freeAct M a b φ (freeGen M b x m g) = freeGen M a x m (φ ≫ g) := by
  simp [freeAct]

/-- The free contravariant dg functor on a family of complexes. -/
@[reducible]
def free : ContravariantFunctor.{u, u, u, u} R A where
  obj a := ModuleCat.of R (FreeCarrier M a)
  deg a := (freeComplex M a).deg
  decomposition a := (freeComplex M a).decomposition
  d := freeD M
  d_mem {a} := (freeComplex M a).d_mem
  d_d {a} := (freeComplex M a).d_d
  act {a b} := freeAct M a b
  act_mem {a b p q φ t} hφ ht :=
    free_deg_le M (S := ((freeComplex M a).deg (p + q)).comap (freeAct M a b φ))
      (fun x r s m g hm hg h => by
        rw [Submodule.mem_comap, freeAct_freeGen]
        exact freeGen_mem M hm (comp_mem hφ hg) (by rw [← h]; ring)) ht
  d_act {a b q} φ t ht := by
    have key := free_deg_le M (S := LinearMap.ker (freeD M a ∘ₗ freeAct M a b φ -
      (freeAct M a b φ ∘ₗ freeD M b + GComplex.koszul R q • freeAct M a b (d a b φ))))
      (fun x r s m g hm hg h => by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, freeAct_freeGen, freeD_freeGen M hm,
          d_comp φ hg, map_add, map_smul]
        simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul R, map_smul]
        rw [← h, GComplex.koszul_add, mul_smul]
        module) ht
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    exact sub_eq_zero.1 key
  act_id {a} t := LinearMap.congr_fun
    (free_hom_ext M (f := freeAct M a a (𝟙 a)) (f' := LinearMap.id)
      fun x p q m g _ _ => by simp) t
  act_comp {a b c} φ ψ t := LinearMap.congr_fun
    (free_hom_ext M (f := freeAct M a c (φ ≫ ψ)) (f' := freeAct M a b φ ∘ₗ freeAct M b c ψ)
      fun x p q m g _ _ => by simp) t

variable {M} {M' : ComplexFamily.{u, u} R A}

/-- The value on the free functor of linear maps at all objects. -/
def freeMapApp (f : ∀ x, M.obj x →ₗ[R] M'.obj x) (a : A) : FreeCarrier M a →ₗ[R] FreeCarrier M' a :=
  freeLift M fun x => freeGen M' a x ∘ₗ f x

omit [ChainDGCategory R A] in
@[simp]
theorem freeMapApp_freeGen (f : ∀ x, M.obj x →ₗ[R] M'.obj x) {a x : A} (m : M.obj x) (g : a ⟶ x) :
    freeMapApp f a (freeGen M a x m g) = freeGen M' a x (f x m) g := by
  simp [freeMapApp]

/-- The map of free functors given by chain maps at all objects. -/
def freeMap (f : ∀ x, M.obj x →ₗ[R] M'.obj x)
    (hmem : ∀ {x n m}, m ∈ M.deg x n → f x m ∈ M'.deg x n)
    (hd : ∀ x m, f x (M.d x m) = M'.d x (f x m)) : ContravariantFunctor.Hom (free M) (free M') where
  app := freeMapApp f
  app_mem {a n t} ht :=
    free_deg_le M (S := ((freeComplex M' a).deg n).comap (freeMapApp f a))
      (fun x p q m g hm hg h => by
        rw [Submodule.mem_comap, freeMapApp_freeGen]
        exact freeGen_mem M' (hmem hm) hg h) ht
  d_app {a} t := LinearMap.congr_fun
    (free_hom_ext M (f := freeMapApp f a ∘ₗ freeD M a) (f' := freeD M' a ∘ₗ freeMapApp f a)
      fun x p q m g hm _ => by simp [freeD_freeGen M hm, freeD_freeGen M' (hmem hm), hd]) t
  app_act {a b} φ t := LinearMap.congr_fun
    (free_hom_ext M (f := freeMapApp f a ∘ₗ freeAct M a b φ)
      (f' := freeAct M' a b φ ∘ₗ freeMapApp f b) fun x p q m g _ _ => by simp) t

/-- The map of free functors given by a transformation. -/
abbrev freeMapHom {P P' : ContravariantFunctor.{u, u, u, u} R A}
    (g : ContravariantFunctor.Hom P P') :
    ContravariantFunctor.Hom (free P.toComplexFamily) (free P'.toComplexFamily) :=
  freeMap g.app g.app_mem fun _ => g.d_app

variable (P : ContravariantFunctor.{u, u, u, u} R A)

/-- Evaluation at one object. -/
def freeEvalApp (a : A) : FreeCarrier P.toComplexFamily a →ₗ[R] P.obj a :=
  freeLift P.toComplexFamily fun _ => P.act.flip

@[simp]
theorem freeEvalApp_freeGen {a x : A} (m : P.obj x) (g : a ⟶ x) :
    freeEvalApp P a (freeGen P.toComplexFamily a x m g) = P.act g m := by
  simp [freeEvalApp]

/-- Evaluation of the free functor on `P` to `P`. -/
def freeCounit : ContravariantFunctor.Hom (free P.toComplexFamily) P where
  app := freeEvalApp P
  app_mem {a n t} ht :=
    free_deg_le P.toComplexFamily (S := (P.deg a n).comap (freeEvalApp P a))
      (fun x p q m g hm hg h => by
        rw [Submodule.mem_comap, freeEvalApp_freeGen, ← h, add_comm p q]
        exact P.act_mem hg hm) ht
  d_app {a} t := LinearMap.congr_fun
    (free_hom_ext P.toComplexFamily (f := freeEvalApp P a ∘ₗ freeD P.toComplexFamily a)
      (f' := P.d a ∘ₗ freeEvalApp P a) fun x p q m g hm _ => by
        simp [freeD_freeGen P.toComplexFamily hm, P.d_act g hm, Units.smul_def,
          ← Int.cast_smul_eq_zsmul R]) t
  app_act {a b} φ t := LinearMap.congr_fun
    (free_hom_ext P.toComplexFamily (f := freeEvalApp P a ∘ₗ freeAct P.toComplexFamily a b φ)
      (f' := P.act φ ∘ₗ freeEvalApp P b) fun x p q m g _ _ => by simp [P.act_comp]) t

/-- The section `m ↦ m 𝟙` of the evaluation at one object; it is not natural. -/
def freeSection (a : A) : P.obj a →ₗ[R] FreeCarrier P.toComplexFamily a :=
  (freeGen P.toComplexFamily a a).flip (𝟙 a)

theorem freeEvalApp_freeSection (a : A) (m : P.obj a) :
    freeEvalApp P a (freeSection P a m) = m :=
  (freeEvalApp_freeGen P m (𝟙 a)).trans (P.act_id m)

theorem freeD_freeSection (a : A) (m : P.obj a) :
    freeD P.toComplexFamily a (freeSection P a m) = freeSection P a (P.d a m) := by
  let := P.decomposition a
  induction m using DirectSum.Decomposition.inductionOn (ℳ := P.deg a) with
  | zero => simp
  | add m m' hm hm' => simp only [map_add, hm, hm']
  | @homogeneous p m =>
    simp [freeSection, freeD_freeGen P.toComplexFamily m.2,
      show d a a (𝟙 a) = 0 from (closed A).id_mem a]

/-- The section is natural in maps of free functors. -/
theorem freeMapApp_freeSection {P' : ContravariantFunctor.{u, u, u, u} R A}
    (f : ∀ x, P.obj x →ₗ[R] P'.obj x) (a : A) (m : P.obj a) :
    freeMapApp (M' := P'.toComplexFamily) f a (freeSection P a m) = freeSection P' a (f a m) :=
  freeMapApp_freeGen f m (𝟙 a)

section Coend

variable [DGSymmetricMonoidalCategory R A] (M) (N : LeftModule.{u, u, u, u} R A)

/-- The sum of the complexes `M x ⊗ N x`. -/
@[reducible]
def pairComplex : GComplex.{u, u} R :=
  GComplex.sum fun x =>
    GComplex.tensor (GComplex.ofFamily M x) (GComplex.ofFamily N.toComplexFamily x)

/-- The elements of the sum of the `M x ⊗ N x`. -/
abbrev PairCarrier : Type u := ⨁ x : A, M.obj x ⊗[R] N.obj x

/-- The differential of the sum of the `M x ⊗ N x`. -/
def pairD : PairCarrier M N →ₗ[R] PairCarrier M N :=
  (pairComplex M N).d

/-- The pair `m ⊗ y` in its summand. -/
def pairGen (x : A) : M.obj x →ₗ[R] N.obj x →ₗ[R] PairCarrier M N :=
  (TensorProduct.mk R (M.obj x) (N.obj x)).compr₂
    (DirectSum.lof R A (fun y => M.obj y ⊗[R] N.obj y) x)

theorem pairD_pairGen {x : A} {p : ℤ} {m : M.obj x} (hm : m ∈ M.deg x p) (y : N.obj x) :
    pairD M N (pairGen M N x m y) =
      pairGen M N x (M.d x m) y + GComplex.koszul R p • pairGen M N x m (N.d x y) := by
  show DirectSum.lmap (fun x => GComplex.tensorDiff (GComplex.ofFamily M x)
      (GComplex.ofFamily N.toComplexFamily x))
    (DirectSum.lof R A (fun y => M.obj y ⊗[R] N.obj y) x (m ⊗ₜ y)) = _
  refine (DirectSum.lmap_lof _ _ _).trans ?_
  rw [GComplex.tensorDiff_tmul (GComplex.ofFamily M x) (GComplex.ofFamily N.toComplexFamily x) hm,
    map_add, map_smul]
  rfl

/-- The generators of the free functor, paired with values of the left module. -/
def freePair (a : A) : FreeCarrier M a →ₗ[R] N.obj a →ₗ[R] PairCarrier M N :=
  freeLift M fun x => LinearMap.compl₂
    (LinearMap.llcomp R (N.obj a) (N.obj x) (PairCarrier M N) ∘ₗ pairGen M N x) N.act

@[simp]
theorem freePair_freeGen {a x : A} (m : M.obj x) (g : a ⟶ x) (y : N.obj a) :
    freePair M N a (freeGen M a x m g) y = pairGen M N x m (N.act g y) := by
  simp [freePair]

theorem freePair_act {a b : A} (φ : a ⟶ b) (t : FreeCarrier M b) (y : N.obj a) :
    freePair M N a (freeAct M a b φ t) y = freePair M N b t (N.act φ y) :=
  LinearMap.congr_fun (free_hom_ext M (f := (freePair M N a).flip y ∘ₗ freeAct M a b φ)
    (f' := (freePair M N b).flip (N.act φ y)) fun x p q m g _ _ => by simp [N.act_comp]) t

/-- A pair as a class with an identity. -/
def pairInclusion : PairCarrier M N →ₗ[R] coendModule (free M) N :=
  DirectSum.toModule R A _ fun x => TensorProduct.lift
    (coendClass (free M) N x ∘ₗ (freeGen M x x).flip (𝟙 x))

@[simp]
theorem pairInclusion_pairGen {x : A} (m : M.obj x) (y : N.obj x) :
    pairInclusion M N (pairGen M N x m y) =
      coendClass (free M) N x (freeGen M x x m (𝟙 x)) y := by
  simp [pairInclusion, pairGen]

/-- The map from the tensor product to the sum of pairs. -/
def coendFreeHom : coendModule (free M) N →ₗ[R] PairCarrier M N :=
  coendDesc (P := free M) (freePair M N) fun φ t y => freePair_act M N φ t y

theorem coendFreeHom_coendClass {a x : A} (m : M.obj x) (g : a ⟶ x) (y : N.obj a) :
    coendFreeHom M N (coendClass (free M) N a (freeGen M a x m g) y) =
      pairGen M N x m (N.act g y) :=
  (coendDesc_coendClass (P := free M) (freePair M N) (fun φ t y => freePair_act M N φ t y) a _ y).trans
    (freePair_freeGen M N m g y)

theorem coendFreeHom_comp_pairInclusion :
    coendFreeHom M N ∘ₗ pairInclusion M N = LinearMap.id :=
  DirectSum.linearMap_ext _ fun x => TensorProduct.ext' fun m y => by
    show coendFreeHom M N (pairInclusion M N (pairGen M N x m y)) = pairGen M N x m y
    rw [pairInclusion_pairGen]
    exact (coendFreeHom_coendClass M N m (𝟙 x) y).trans (congrArg _ (N.act_id y))

theorem pairInclusion_comp_coendFreeHom :
    pairInclusion M N ∘ₗ coendFreeHom M N = LinearMap.id :=
  coend_hom_ext fun a p t _ y => LinearMap.congr_fun (free_hom_ext M
    (f := pairInclusion M N ∘ₗ coendFreeHom M N ∘ₗ (coendClass (free M) N a).flip y)
    (f' := (coendClass (free M) N a).flip y) fun x p q m g _ _ => by
      show pairInclusion M N (coendFreeHom M N (coendClass (free M) N a (freeGen M a x m g) y)) = _
      rw [coendFreeHom_coendClass, pairInclusion_pairGen, ← coendClass_act]
      exact congrArg (fun s => coendClass (free M) N a s y)
        ((freeAct_freeGen M g m (𝟙 x)).trans (by rw [Category.comp_id]))) t

/-- Tensoring a free functor over `A` with a left module gives the sum of the pairs. -/
def coendFreeEquiv : coendModule (free M) N ≃ₗ[R] PairCarrier M N :=
  LinearEquiv.ofLinearMap (coendFreeHom M N) (pairInclusion M N)
    (coendFreeHom_comp_pairInclusion M N) (pairInclusion_comp_coendFreeHom M N)

/-- The equivalence commutes with the differentials. -/
theorem coendFreeHom_coendD (z : coendModule (free M) N) :
    coendFreeHom M N (coendD (free M) N z) = pairD M N (coendFreeHom M N z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendFreeHom M N ∘ₗ coendD (free M) N)
    (g := pairD M N ∘ₗ coendFreeHom M N) fun a p t ht y => ?_) z
  have key := free_deg_le M (S := LinearMap.ker
    (coendFreeHom M N ∘ₗ coendD (free M) N ∘ₗ (coendClass (free M) N a).flip y -
      pairD M N ∘ₗ coendFreeHom M N ∘ₗ (coendClass (free M) N a).flip y))
    (fun x r s m g hm hg h => by
      have hmg : freeGen M a x m g ∈ (free M).deg a (r + s) := freeGen_mem M hm hg rfl
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.flip_apply]
      rw [coendD_coendClass (free M) N hmg]
      show coendFreeHom M N (coendClass (free M) N a (freeD M a (freeGen M a x m g)) y + _) - _ = 0
      rw [freeD_freeGen M hm]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Units.smul_def,
        ← Int.cast_smul_eq_zsmul R]
      rw [coendFreeHom_coendClass, coendFreeHom_coendClass, coendFreeHom_coendClass,
        coendFreeHom_coendClass, pairD_pairGen M N hm, N.d_act y hg]
      simp only [map_add, map_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul]
      module) ht
  exact sub_eq_zero.1 key

end Coend

end ChainFactorization.DerivedExtension
