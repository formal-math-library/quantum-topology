/-
Homotopy theory of modules over differential graded symmetric monoidal categories.
-/
import Canon.CategoryTheory.Linear.ModuleOverCategory.Restrict
import Canon.Lemmas.CategoryTheory.Linear.QuasiIsoTensor
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Modules over dg symmetric monoidal categories and their derived push-forwards

A left module over a dg symmetric monoidal category `A`
(`CategoryTheory.DGSymmetricMonoidalCategory.LeftModule`) is a symmetric monoidal dg functor from
`A` to chain complexes.  Here are the notions that a homotopy theory of these functors needs.

## Main definitions

* `ChainFactorization.IsHomologyIso`: a chain map is a quasi-isomorphism.
* `ChainFactorization.homology`: the homology of a value of a module in one degree.
* `ChainFactorization.quasiIso`: the quasi-isomorphisms of modules.
* `ChainFactorization.IsHSplit`, `ChainFactorization.HasUnitHomology`: a module is split up
  to homology, and has the homology of the ground ring at an object.
* `ChainFactorization.restrict`: restriction along a monoidal dg functor.
* `ChainFactorization.coendTensor`, `ChainFactorization.IsFlat`: the tensor product over `A`
  with a contravariant dg functor, and flat modules.
* `ChainFactorization.IsPushforward`, `ChainFactorization.IsDerivedPushforward`: the
  push-forward of a module, by its universal property, and its left derived version.
-/

universe w v v' u u₁ u₂ v₁ v₂ v₃

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

section LinearMap

variable {R : Type w} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'}
  [AddCommGroup N] [Module R N]

/-- A linear map `f` between modules with square-zero differentials `dM` and `dN` is a
*quasi-isomorphism* when it commutes with the differentials and induces a bijection on homology:
a cycle whose image is a boundary is a boundary, and every cycle of the target differs by a
boundary from the image of a cycle.

See more: costello-tcft-calabi-yau p.22
Convention: a complex enters through its total module; a map that keeps degrees is bijective on total homology exactly when it is in every degree. -/
def IsHomologyIso (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (f : M →ₗ[R] N) : Prop :=
  f ∘ₗ dM = dN ∘ₗ f ∧
    (∀ x, dM x = 0 → f x ∈ LinearMap.range dN → x ∈ LinearMap.range dM) ∧
      ∀ z, dN z = 0 → ∃ x, dM x = 0 ∧ z - f x ∈ LinearMap.range dN

/-- A composite of two quasi-isomorphisms is one. -/
theorem IsHomologyIso.comp {P : Type*} [AddCommGroup P] [Module R P] {dM : M →ₗ[R] M}
    {dN : N →ₗ[R] N} {dP : P →ₗ[R] P} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : IsHomologyIso dM dN f) (hg : IsHomologyIso dN dP g) :
    IsHomologyIso dM dP (g ∘ₗ f) := by
  refine ⟨by rw [LinearMap.comp_assoc, hf.1, ← LinearMap.comp_assoc, hg.1, LinearMap.comp_assoc],
    fun x hx h => hf.2.1 x hx (hg.2.1 _ ?_ h), fun z hz => ?_⟩
  · rw [← LinearMap.comp_apply, ← hf.1, LinearMap.comp_apply, hx, map_zero]
  · obtain ⟨y, hy, a, ha⟩ := hg.2.2 z hz
    obtain ⟨x, hx, b, hb⟩ := hf.2.2 y hy
    refine ⟨x, hx, a + g b, ?_⟩
    rw [map_add, ha, ← LinearMap.comp_apply, ← hg.1, LinearMap.comp_apply, hb, map_sub,
      LinearMap.comp_apply]
    abel

end LinearMap

variable {R : Type w} [CommRing R]

section ComplexFamily

variable {ι : Type u} {κ : Type u₂} (M : ComplexFamily.{w, v} R ι) (N : ComplexFamily.{w, v} R κ)

/-- The homogeneous cycles of degree `n` of the complex at `a`. -/
def cycles (a : ι) (n : ℤ) : Submodule R (M.obj a) := M.deg a n ⊓ LinearMap.ker (M.d a)

/-- The boundaries in degree `n` of the complex at `a`, as homogeneous cycles. -/
def boundaries (a : ι) (n : ℤ) : Submodule R (cycles M a n) :=
  ((M.deg a (n + 1)).map (M.d a)).comap (cycles M a n).subtype

/-- The `n`th homology of a complex: for a family of complexes, the cycles of degree `n` of the
one at `a` modulo the boundaries of the elements of degree `n + 1`.

See more: costello-tcft-calabi-yau p.21 -/
def homology (a : ι) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (cycles M a n ⧸ boundaries M a n)

/-- The map that multiplies an element of degree `n` of the complex at `a` by `(-1) ^ n`. -/
def degreeSign (a : ι) : M.obj a →ₗ[R] M.obj a :=
  letI := M.decomposition a
  DirectSum.toModule R ℤ (M.obj a) (fun n => ((n.negOnePow : ℤ) : R) • (M.deg a n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv (M.deg a)).toLinearMap

/-- On an element of degree `n` the sign map is multiplication by `(-1) ^ n`. -/
theorem degreeSign_apply {a : ι} {n : ℤ} {x : M.obj a} (hx : x ∈ M.deg a n) :
    degreeSign M a x = n.negOnePow • x := by
  let := M.decomposition a
  obtain ⟨m, rfl⟩ : ∃ m : M.deg a n, (m : M.obj a) = x := ⟨⟨x, hx⟩, rfl⟩
  simp only [degreeSign, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]

/-- The differential `d (x ⊗ y) = d x ⊗ y + (-1) ^ |x| x ⊗ d y` of the tensor product of the
complex of `M` at `a` and that of `N` at `b`. -/
def tensorD (a : ι) (b : κ) : M.obj a ⊗[R] N.obj b →ₗ[R] M.obj a ⊗[R] N.obj b :=
  TensorProduct.map (M.d a) LinearMap.id + TensorProduct.map (degreeSign M a) (N.d b)

/-- The differential of a tensor product on a pair whose first member is homogeneous. -/
theorem tensorD_tmul {a : ι} {b : κ} {n : ℤ} {x : M.obj a} (hx : x ∈ M.deg a n) (y : N.obj b) :
    tensorD M N a b (x ⊗ₜ y) = M.d a x ⊗ₜ y + n.negOnePow • (x ⊗ₜ N.d b y) := by
  simp only [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    degreeSign_apply M hx, Units.smul_def, TensorProduct.smul_tmul']

end ComplexFamily

section Modules

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B]
  [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- The quasi-isomorphisms of modules: the monoidal natural transformations whose components
are quasi-isomorphisms of complexes.

See more: costello-tcft-calabi-yau p.22 -/
def quasiIso : MorphismProperty (LeftModule.{w, v₁, u₁, v₃} R A) :=
  fun M N φ => ∀ a : A, IsHomologyIso (M.d a) (N.d a) (φ.app a)

/-- The symmetric monoidal dg functor `M` to complexes is *h-split*: each comparison map
`M a ⊗ M a' ⟶ M (a ⊗ a')` is a quasi-isomorphism.

See more: costello-tcft-calabi-yau p.7
Convention: p.7's condition, read over any commutative ring; over a field it says that homology is split, as on p.27, by Künneth. -/
def IsHSplit (M : LeftModule.{w, v₁, u₁, v₃} R A) : Prop :=
  ∀ a a' : A, IsHomologyIso (tensorD M.toComplexFamily M.toComplexFamily a a')
    (M.d (tensorObj a a')) (M.μ a a')

/-- The value of the module `M` at the object `e` has the homology of the ground ring: some cycle of
degree zero generates its homology freely. -/
def HasUnitHomology (M : LeftModule.{w, v₁, u₁, v₃} R A) (e : A) : Prop :=
  ∃ x ∈ M.deg e 0, IsHomologyIso (0 : R →ₗ[R] R) (M.d e) (LinearMap.toSpanSingleton R (M.obj e) x)

/-- *Restriction along* a monoidal dg functor `f`: a module is precomposed with `f`.  It is exact.

See more: costello-tcft-calabi-yau p.23 -/
def restrict (f : DGSymmetricMonoidalFunctor R A B) :
    LeftModule.{w, v₂, u₂, v₃} R B ⥤ LeftModule.{w, v₁, u₁, v₃} R A :=
  LeftModule.restrictScalarsMonoidal f

/-- Restriction keeps quasi-isomorphisms. -/
theorem quasiIso_restrict_map (f : DGSymmetricMonoidalFunctor R A B)
    {M N : LeftModule.{w, v₂, u₂, v₃} R B} {φ : M ⟶ N} (hφ : quasiIso φ) :
    quasiIso ((restrict f).map φ) :=
  fun a => hφ (f.obj a)

variable (R A) in
/-- A *contravariant dg functor* from `A` to complexes, that is a dg functor on the opposite dg
category of `A`: a complex at each object and an action of morphisms, read with the element to the
left of the morphism.

See more: standard textbooks -/
structure ContravariantFunctor extends ComplexFamily.{w, v₃, u₁} R A where
  /-- `act φ x` pulls `x` back along `φ`. -/
  act : ∀ {a a' : A}, (a ⟶ a') →ₗ[R] obj a' →ₗ[R] obj a
  /-- Degrees add. -/
  act_mem : ∀ {a a' : A} {p q : ℤ} {φ : a ⟶ a'} {x : obj a'},
    φ ∈ homDeg a a' p → x ∈ deg a' q → act φ x ∈ deg a (p + q)
  /-- The action is a chain map. -/
  d_act : ∀ {a a' : A} {q : ℤ} (φ : a ⟶ a') {x : obj a'}, x ∈ deg a' q →
    d a (act φ x) = act φ (d a' x) + q.negOnePow • act (ChainDGCategory.d a a' φ) x
  /-- Identities fix every element. -/
  act_id : ∀ {a : A} (x : obj a), act (𝟙 a) x = x
  /-- Functoriality. -/
  act_comp : ∀ {a a' a'' : A} (φ : a ⟶ a') (ψ : a' ⟶ a'') (x : obj a''),
    act (φ ≫ ψ) x = act φ (act ψ x)

/-- A natural transformation of contravariant dg functors: linear maps that keep degrees, commute
with the differentials and intertwine the actions.

See more: standard textbooks -/
@[ext]
structure ContravariantFunctor.Hom (P Q : ContravariantFunctor.{w, u₁, v₁, v₃} R A) where
  /-- The map at the object `a`. -/
  app : ∀ a : A, P.obj a →ₗ[R] Q.obj a
  /-- Degrees are kept. -/
  app_mem : ∀ {a : A} {p : ℤ} {x : P.obj a}, x ∈ P.deg a p → app a x ∈ Q.deg a p
  /-- Boundaries are kept. -/
  d_app : ∀ {a : A} (x : P.obj a), app a (P.d a x) = Q.d a (app a x)
  /-- The actions are intertwined. -/
  app_act : ∀ {a a' : A} (φ : a ⟶ a') (x : P.obj a'), app a (P.act φ x) = Q.act φ (app a' x)

variable (P Q : ContravariantFunctor.{w, u₁, v₁, v₃} R A) (N : LeftModule.{w, v₁, u₁, v₃} R A)

open scoped Classical in
/-- The relations `x φ ⊗ y = x ⊗ φ y` of the tensor product over `A`. -/
def coendRelations : Submodule R (DirectSum A fun a => P.obj a ⊗[R] N.obj a) :=
  Submodule.span R {w | ∃ (a b : A) (φ : a ⟶ b) (x : P.obj b) (y : N.obj a),
    w = DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a (P.act φ x ⊗ₜ y) -
      DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) b (x ⊗ₜ N.act φ y)}

/-- The total module of the tensor product over `A`: the sum of the `P a ⊗ N a` modulo the
relations. -/
abbrev coendModule : Type max u₁ v₃ :=
  (DirectSum A fun a => P.obj a ⊗[R] N.obj a) ⧸ coendRelations P N

open scoped Classical in
/-- The class of `x ⊗ y` in the tensor product over `A`. -/
def coendClass (a : A) : P.obj a →ₗ[R] N.obj a →ₗ[R] coendModule P N :=
  (TensorProduct.mk R (P.obj a) (N.obj a)).compr₂ ((coendRelations P N).mkQ ∘ₗ
    DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a)

open scoped Classical in
/-- The class of a pair is the class of their tensor in its summand. -/
theorem coendClass_apply (a : A) (x : P.obj a) (y : N.obj a) :
    coendClass P N a x y = (coendRelations P N).mkQ
      (DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a (x ⊗ₜ y)) := by
  simp only [coendClass, LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply]

open scoped Classical in
/-- In the tensor product over `A`, `x φ ⊗ y = x ⊗ φ y`. -/
theorem coendClass_act {a b : A} (φ : a ⟶ b) (x : P.obj b) (y : N.obj a) :
    coendClass P N a (P.act φ x) y = coendClass P N b x (N.act φ y) := by
  rw [coendClass_apply, coendClass_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
  exact (Submodule.Quotient.eq (coendRelations P N)).2
    (Submodule.subset_span ⟨a, b, φ, x, y, rfl⟩)

/-- The elements of degree `n` of the tensor product over `A`: the combinations of classes of
`x ⊗ y` with `|x| + |y| = n`. -/
def coendDeg (n : ℤ) : Submodule R (coendModule P N) :=
  Submodule.span R {z | ∃ (a : A) (p q : ℤ) (x : P.obj a) (y : N.obj a),
    x ∈ P.deg a p ∧ y ∈ N.deg a q ∧ p + q = n ∧ z = coendClass P N a x y}

open scoped Classical in
/-- The differential of the summands of the tensor product over `A`. -/
def sumD : (DirectSum A fun a => P.obj a ⊗[R] N.obj a) →ₗ[R]
    DirectSum A fun a => P.obj a ⊗[R] N.obj a :=
  DirectSum.toModule R A _ fun a =>
    DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a ∘ₗ
      tensorD P.toComplexFamily N.toComplexFamily a a

open scoped Classical in
/-- The differential of the summands sends relations to relations. -/
theorem coendRelations_le_comap : coendRelations P N ≤ (coendRelations P N).comap (sumD P N) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, φ, x, y, rfl⟩
  let := P.decomposition b
  let := ChainDGCategory.decomposition (R := R) a b
  change sumD P N _ ∈ coendRelations P N
  have gen : ∀ (ψ : a ⟶ b) (x' : P.obj b) (y' : N.obj a),
      DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a (P.act ψ x' ⊗ₜ y') -
        DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) b (x' ⊗ₜ N.act ψ y') ∈
        coendRelations P N :=
    fun ψ x' y' => Submodule.subset_span ⟨a, b, ψ, x', y', rfl⟩
  induction φ using DirectSum.Decomposition.inductionOn (ℳ := homDeg a b) with
  | zero => simp
  | add φ φ' hφ hφ' =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add,
      add_sub_add_comm]
    exact add_mem hφ hφ'
  | @homogeneous p f =>
    obtain ⟨f, hf⟩ := f
    induction x using DirectSum.Decomposition.inductionOn (ℳ := P.deg b) with
    | zero => simp
    | add x x' hx hx' =>
      simp only [map_add, TensorProduct.add_tmul, add_sub_add_comm]
      exact add_mem hx hx'
    | @homogeneous q g =>
      obtain ⟨g, hg⟩ := g
      have h : sumD P N (DirectSum.lof R A _ a (P.act f g ⊗ₜ y) -
            DirectSum.lof R A _ b (g ⊗ₜ N.act f y)) =
          (DirectSum.lof R A _ a (P.act f (P.d b g) ⊗ₜ y) -
            DirectSum.lof R A _ b (P.d b g ⊗ₜ N.act f y)) +
          q.negOnePow • (DirectSum.lof R A _ a (P.act (d a b f) g ⊗ₜ y) -
            DirectSum.lof R A _ b (g ⊗ₜ N.act (d a b f) y)) +
          (p + q).negOnePow • (DirectSum.lof R A _ a (P.act f g ⊗ₜ N.d a y) -
            DirectSum.lof R A _ b (g ⊗ₜ N.act f (N.d a y))) := by
        simp only [sumD, map_sub, DirectSum.toModule_lof, LinearMap.comp_apply,
          tensorD_tmul P.toComplexFamily N.toComplexFamily (P.act_mem hf hg),
          tensorD_tmul P.toComplexFamily N.toComplexFamily hg, P.d_act _ hg, N.d_act _ hf,
          Int.negOnePow_add, Units.smul_def, Units.val_mul, TensorProduct.add_tmul,
          TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add,
          map_zsmul, smul_sub, smul_add, smul_smul, mul_comm (q.negOnePow : ℤ)]
        abel
      rw [h]
      exact add_mem (add_mem (gen _ _ _) (zsmul_mem (gen _ _ _) _)) (zsmul_mem (gen _ _ _) _)

/-- The differential of `P ⊗_A N`. -/
def coendD : coendModule P N →ₗ[R] coendModule P N :=
  (coendRelations P N).mapQ (coendRelations P N) (sumD P N) (coendRelations_le_comap P N)

/-- Classes of pairs of homogeneous elements, placed in their total degree. -/
def coendPiece (a : A) (p q : ℤ) :
    P.deg a p →ₗ[R] N.deg a q →ₗ[R] DirectSum ℤ fun n => coendDeg P N n :=
  LinearMap.mk₂ R
    (fun x y => DirectSum.lof R ℤ (fun n => coendDeg P N n) (p + q)
      ⟨coendClass P N a x.1 y.1,
        Submodule.subset_span ⟨a, p, q, x.1, y.1, x.2, y.2, rfl, rfl⟩⟩)
    (fun x x' y => by rw [← map_add]; congr 1; exact Subtype.ext (by simp))
    (fun c x y => by rw [← map_smul]; congr 1; exact Subtype.ext (by simp))
    (fun x y y' => by rw [← map_add]; congr 1; exact Subtype.ext (by simp))
    (fun c x y => by rw [← map_smul]; congr 1; exact Subtype.ext (by simp))

open scoped Classical in
/-- The homogeneous parts of the classes of the summands. -/
def sumParts : (DirectSum A fun a => P.obj a ⊗[R] N.obj a) →ₗ[R]
    DirectSum ℤ fun n => coendDeg P N n :=
  DirectSum.toModule R A _ fun a =>
    letI := P.decomposition a
    letI := N.decomposition a
    TensorProduct.lift ((DirectSum.toModule R ℤ _ fun p =>
      ((DirectSum.toModule R ℤ _ fun q => (coendPiece P N a p q).flip) ∘ₗ
        (DirectSum.decomposeLinearEquiv (N.deg a)).toLinearMap).flip) ∘ₗ
      (DirectSum.decomposeLinearEquiv (P.deg a)).toLinearMap)

open scoped Classical in
/-- A pair of homogeneous elements has one homogeneous part. -/
theorem sumParts_tmul {a : A} {p q n : ℤ} {x : P.obj a} {y : N.obj a} (hx : x ∈ P.deg a p)
    (hy : y ∈ N.deg a q) (hn : p + q = n) :
    sumParts P N (DirectSum.lof R A (fun c => P.obj c ⊗[R] N.obj c) a (x ⊗ₜ y)) =
      DirectSum.lof R ℤ (fun n => coendDeg P N n) n
        ⟨coendClass P N a x y, Submodule.subset_span ⟨a, p, q, x, y, hx, hy, hn, rfl⟩⟩ := by
  let := P.decomposition a
  let := N.decomposition a
  subst hn
  simp only [sumParts, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of R, LinearMap.flip_apply, DirectSum.decompose_of_mem _ hy, coendPiece,
    LinearMap.mk₂_apply]

open scoped Classical in
/-- Relations have no homogeneous parts. -/
theorem coendRelations_le_ker : coendRelations P N ≤ LinearMap.ker (sumParts P N) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, φ, x, y, rfl⟩
  let := P.decomposition b
  let := N.decomposition a
  let := ChainDGCategory.decomposition (R := R) a b
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  induction φ using DirectSum.Decomposition.inductionOn (ℳ := homDeg a b) with
  | zero => simp
  | add φ φ' hφ hφ' =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, hφ,
      hφ']
  | @homogeneous r f =>
    induction x using DirectSum.Decomposition.inductionOn (ℳ := P.deg b) with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
    | @homogeneous p g =>
      induction y using DirectSum.Decomposition.inductionOn (ℳ := N.deg a) with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | @homogeneous q h =>
        rw [sumParts_tmul P N (P.act_mem f.2 g.2) h.2 rfl,
          sumParts_tmul P N g.2 (N.act_mem f.2 h.2) (show p + (q + r) = r + p + q by ring)]
        exact congrArg _ (Subtype.ext (coendClass_act P N (f : a ⟶ b) g h))

/-- The homogeneous parts of an element of the tensor product over `A`. -/
def coendParts : coendModule P N →ₗ[R] DirectSum ℤ fun n => coendDeg P N n :=
  Submodule.liftQ (M₂ := DirectSum ℤ fun n => coendDeg P N n) (coendRelations P N) (sumParts P N)
    (coendRelations_le_ker P N)

open scoped Classical in
/-- To prove a property of all elements of the tensor product over `A`, prove it for classes of
pairs of homogeneous elements. -/
theorem coend_induction {C : coendModule P N → Prop} (h₀ : C 0)
    (h : ∀ {a : A} {p q : ℤ} {x : P.obj a} {y : N.obj a}, x ∈ P.deg a p → y ∈ N.deg a q →
      C (coendClass P N a x y))
    (hadd : ∀ z w, C z → C w → C (z + w)) (z : coendModule P N) : C z := by
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ z
  induction t using DirectSum.induction_on with
  | zero => simpa using h₀
  | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht
  | of a u =>
    induction u using TensorProduct.induction_on with
    | zero => simpa using h₀
    | add s t hs ht => rw [map_add, map_add]; exact hadd _ _ hs ht
    | tmul x y =>
      change C (coendClass P N a x y)
      let := P.decomposition a
      let := N.decomposition a
      induction x using DirectSum.Decomposition.inductionOn (ℳ := P.deg a) with
      | zero => simpa using h₀
      | add x x' hx hx' => rw [map_add, LinearMap.add_apply]; exact hadd _ _ hx hx'
      | homogeneous g =>
        induction y using DirectSum.Decomposition.inductionOn (ℳ := N.deg a) with
        | zero => simpa using h₀
        | add y y' hy hy' => rw [map_add]; exact hadd _ _ hy hy'
        | homogeneous k => exact h g.2 k.2

/-- An element of degree `n` has one homogeneous part. -/
theorem coendParts_of_mem {n : ℤ} (z : coendDeg P N n) :
    coendParts P N z = DirectSum.lof R ℤ (fun n => coendDeg P N n) n z := by
  obtain ⟨z, hz⟩ := z
  induction hz using Submodule.span_induction with
  | mem z hz' =>
    obtain ⟨a, p, q, x, y, hx, hy, hn, rfl⟩ := hz'
    exact sumParts_tmul P N hx hy hn
  | zero =>
    change coendParts P N 0 = _
    rw [map_zero]
    exact (map_zero _).symm
  | add z z' _ _ hz hz' =>
    change coendParts P N (z + z') = _
    rw [map_add, hz, hz', ← map_add]
    rfl
  | smul c z _ hz =>
    change coendParts P N (c • z) = _
    rw [map_smul, hz, ← map_smul]
    rfl

open scoped Classical in
/-- The differential on the class of a pair. -/
theorem coendD_coendClass {a : A} {p : ℤ} {x : P.obj a} (hx : x ∈ P.deg a p) (y : N.obj a) :
    coendD P N (coendClass P N a x y) =
      coendClass P N a (P.d a x) y + p.negOnePow • coendClass P N a x (N.d a y) := by
  rw [coendClass_apply, coendClass_apply, coendClass_apply, coendD, Submodule.mkQ_apply,
    Submodule.mapQ_apply]
  simp only [sumD, DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.mkQ_apply,
    tensorD_tmul P.toComplexFamily N.toComplexFamily hx, Units.smul_def, map_add, map_zsmul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add]

/-- The *tensor product* `P ⊗_A N`, as a complex: the universal complex with maps from the
`P a ⊗ N a` in which `x φ ⊗ y = x ⊗ φ y` for all morphisms `φ`.  The class of `x ⊗ y` has degree
`|x| + |y|` and boundary `d x ⊗ y + (-1) ^ |x| x ⊗ d y`.  For `P = B(f -, b)` it is the value at
the object `b` of the tensor product of the bimodule `B` with `N`.

See more: costello-tcft-calabi-yau p.23 -/
def coendTensor : ComplexFamily.{w, max u₁ v₃} R PUnit.{1} where
  obj _ := ModuleCat.of R (coendModule P N)
  deg _ := coendDeg P N
  decomposition _ :=
    { decompose' := coendParts P N
      left_inv := fun z => by
        show DirectSum.coeLinearMap (coendDeg P N) (coendParts P N z) = z
        refine coend_induction P N (C := fun z =>
          DirectSum.coeLinearMap (coendDeg P N) (coendParts P N z) = z) (by simp) (fun hx hy => ?_)
          (fun z w hz hw => by rw [map_add, map_add, hz, hw]) z
        exact (congrArg (DirectSum.coeLinearMap (coendDeg P N))
          (sumParts_tmul P N hx hy rfl)).trans (by rw [DirectSum.coeLinearMap_lof])
      right_inv := fun z => by
        show coendParts P N (DirectSum.coeLinearMap (coendDeg P N) z) = z
        induction z using DirectSum.induction_on with
        | zero => simp
        | add z w hz hw => simp [hz, hw]
        | of n z =>
          rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof, coendParts_of_mem] }
  d _ := coendD P N
  d_mem {_ n z} hz := by
    refine (Submodule.span_le.2 ?_ :
      coendDeg P N n ≤ (coendDeg P N (n - 1)).comap (coendD P N)) hz
    rintro _ ⟨a, p, q, x, y, hx, hy, rfl, rfl⟩
    show coendD P N (coendClass P N a x y) ∈ coendDeg P N (p + q - 1)
    rw [coendD_coendClass P N hx y, Units.smul_def]
    exact add_mem (Submodule.subset_span ⟨a, p - 1, q, _, y, P.d_mem hx, hy, by ring, rfl⟩)
      (zsmul_mem (show coendClass P N a x (N.d a y) ∈ coendDeg P N (p + q - 1) from
        Submodule.subset_span ⟨a, p, q - 1, x, _, hx, N.d_mem hy, by ring, rfl⟩) _)
  d_d {_} z := by
    refine coend_induction P N (C := fun z => coendD P N (coendD P N z) = 0) (by simp)
      (fun {a p q x y} hx hy => ?_) (fun z w hz hw => by rw [map_add, map_add, hz, hw, add_zero]) z
    simp only [coendD_coendClass P N hx, Units.smul_def, map_add, map_zsmul,
      coendD_coendClass P N (P.d_mem hx), P.d_d, N.d_d, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero, zero_add, Int.negOnePow_sub, Int.negOnePow_one,
      Units.val_neg, mul_neg, mul_one, neg_smul, neg_add_cancel]

variable {P Q}

open scoped Classical in
/-- The map of summands that a transformation of contravariant functors gives. -/
def sumMap (g : ContravariantFunctor.Hom P Q) : (DirectSum A fun a => P.obj a ⊗[R] N.obj a) →ₗ[R]
    DirectSum A fun a => Q.obj a ⊗[R] N.obj a :=
  DirectSum.toModule R A _ fun a =>
    DirectSum.lof R A (fun c => Q.obj c ⊗[R] N.obj c) a ∘ₗ TensorProduct.map (g.app a) LinearMap.id

open scoped Classical in
/-- The map of summands sends relations to relations. -/
theorem coendRelations_le_comap_sumMap (g : ContravariantFunctor.Hom P Q) :
    coendRelations P N ≤ (coendRelations Q N).comap (sumMap N g) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, φ, x, y, rfl⟩
  refine Submodule.subset_span ⟨a, b, φ, g.app b x, y, ?_⟩
  simp [sumMap, g.app_act]

/-- The map `P ⊗_A N ⟶ Q ⊗_A N` that a transformation `P ⟶ Q` gives. -/
def coendMap (g : ContravariantFunctor.Hom P Q) : coendModule P N →ₗ[R] coendModule Q N :=
  (coendRelations P N).mapQ (coendRelations Q N) (sumMap N g) (coendRelations_le_comap_sumMap N g)

/-- The module `N` is *flat*: tensoring with it over `A` takes quasi-isomorphisms of contravariant
dg functors to quasi-isomorphisms of complexes.

See more: costello-tcft-calabi-yau p.23
Convention: a right module is read without pairing: p.25 applies flatness to a ↦ M(b, a) for a bimodule M and to B(f a, b) in Lf_*, which are not monoidal (p.22), and bar resolutions are flat in this sense. -/
def IsFlat : Prop :=
  ∀ (P Q : ContravariantFunctor.{w, u₁, v₁, v₃} R A) (g : ContravariantFunctor.Hom P Q),
    (∀ a, IsHomologyIso (P.d a) (Q.d a) (g.app a)) →
      IsHomologyIso (coendD P N) (coendD Q N) (coendMap N g)

variable (f : DGSymmetricMonoidalFunctor R A B) {N}

/-- The module `E` with `η : N ⟶ f^* E` is the *push-forward* `f_* N`: composition with `η` is a
bijection from the morphisms `E ⟶ E'` onto the morphisms `N ⟶ f^* E'`, so that `f_*` is left
adjoint to `f^*` at `N`.

See more: costello-tcft-calabi-yau p.23
See more: costello-tcft-calabi-yau p.7
Convention: the push-forward by its universal property, which determines it up to a unique isomorphism. -/
def IsPushforward (E : LeftModule.{w, v₂, u₂, v₃} R B) (η : N ⟶ (restrict f).obj E) : Prop :=
  ∀ E' : LeftModule.{w, v₂, u₂, v₃} R B,
    Function.Bijective fun g : E ⟶ E' => η ≫ (restrict f).map g

/-- The data `p : P ⟶ N`, `η : P ⟶ f^* E` exhibit `E` as the *left derived push-forward*
`Lf_* N`: `p` is a resolution of `N` by a flat module and `E` is the push-forward of `P`.

See more: costello-tcft-calabi-yau p.25
See more: costello-tcft-calabi-yau p.7
Convention: any flat resolution may be taken in place of the bar resolution, the values being quasi-isomorphic. -/
def IsDerivedPushforward {P : LeftModule.{w, v₁, u₁, v₃} R A} (p : P ⟶ N)
    (E : LeftModule.{w, v₂, u₂, v₃} R B) (η : P ⟶ (restrict f).obj E) : Prop :=
  IsFlat P ∧ quasiIso p ∧ IsPushforward f E η

/-- A quasi-isomorphism of `B` acts on the values of a module by a quasi-isomorphism. -/
theorem isHomologyIso_act (E : LeftModule.{w, v₂, u₂, v₃} R B) {b b' : B} {g : b ⟶ b'}
    (hg : closedDegZero B g)
    (hq : ChainDGCategory.quasiIso B (⟨g, hg⟩ : (⟨b⟩ : ZeroCycleCategory B) ⟶ ⟨b'⟩)) :
    IsHomologyIso (E.d b) (E.d b') (E.act g) := by
  have comm : ∀ {c c' : B} {h : c ⟶ c'}, closedDegZero B h → ∀ x,
      E.act h (E.d c x) = E.d c' (E.act h x) := by
    intro c c' h hh x
    rw [E.d_act x hh.1, hh.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero,
      one_smul]
  have homotopic : ∀ {c : B} (k : c ⟶ c) (h : c ⟶ c), h ∈ homDeg c c 1 →
      ChainDGCategory.d c c h = k - 𝟙 c → ∀ x, E.d c x = 0 →
        E.act k x - x ∈ LinearMap.range (E.d c) := by
    intro c k h hh e x hx
    refine ⟨E.act h x, ?_⟩
    rw [E.d_act x hh, e, hx, map_zero, smul_zero, add_zero, map_sub, LinearMap.sub_apply,
      E.act_id]
  obtain ⟨g', hg', ⟨h₁, hh₁, e₁⟩, ⟨h₂, hh₂, e₂⟩⟩ := exists_inverse_of_quasiIso hg hq
  refine ⟨LinearMap.ext (comm hg), fun x hx hr => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := hr
    obtain ⟨t, ht⟩ := homotopic _ h₁ hh₁ e₁ x hx
    refine ⟨E.act g' y - t, ?_⟩
    rw [map_sub, ht, ← comm hg', hy, E.act_comp]
    abel
  · refine ⟨E.act g' z, by rw [← comm hg', hz, map_zero], ?_⟩
    obtain ⟨t, ht⟩ := homotopic _ h₂ hh₂ e₂ z hz
    refine ⟨-t, ?_⟩
    rw [map_neg, ht, E.act_comp]
    abel

variable {f}

/-- Restriction along an h-split functor keeps h-split modules h-split. -/
theorem IsHSplit.restrict (hf : f.IsHSplit) {E : LeftModule.{w, v₂, u₂, v₃} R B}
    (hE : IsHSplit E) : IsHSplit ((restrict f).obj E) :=
  fun a a' => (hE (f.obj a) (f.obj a')).comp (isHomologyIso_act E (f.μ_mem a a') (hf a a'))

end Modules

end ChainFactorization
