import Canon.CategoryTheory.Monoidal.Symmetric.Super

/-!
# The coend of a super fibre functor

The coend `H` of a functor `F` to super vector spaces is spanned by the classes `[φ ⊗ x]` of a
functional `φ` and a vector `x`, both homogeneous, in one value of `F`. Its product makes `H` a
supercommutative algebra.

* `AdditionalLemmas.SuperFiberFunctor.coendMul_comm`: `H` is supercommutative.
* `AdditionalLemmas.SuperFiberFunctor.coendMul_assoc`, `coendOne_mul`, `mul_coendOne`: `H` is an algebra.
* `AdditionalLemmas.SuperFiberFunctor.coendCounit_coendMul`: the counit is multiplicative.
-/

open CategoryTheory MonoidalCategory DirectSum TensorProduct

universe w v u

variable {k : Type w} [Field k]

noncomputable section

namespace AdditionalLemmas.SuperFiberFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor k C)

open Classical in
/-- The class of `φ ⊗ x` in the coend `H`. -/
def mk (X : C) : Module.Dual k (F.toFunctor.obj X) →ₗ[k] F.toFunctor.obj X →ₗ[k] F.Coend :=
  TensorProduct.curry (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X)

/-- The functional `x ⊗ y ↦ φ x * ψ y` on the value of `F` at `X ⊗ Y`. -/
def mulDual (X Y : C) : Module.Dual k (F.toFunctor.obj X) →ₗ[k] Module.Dual k (F.toFunctor.obj Y)
    →ₗ[k] Module.Dual k (F.toFunctor.obj (X ⊗ Y)) :=
  TensorProduct.curry ((Functor.OplaxMonoidal.δ F.toFunctor X Y).hom.dualMap ∘ₗ
    dualDistrib k (F.toFunctor.obj X) (F.toFunctor.obj Y))

/-- The vector `x ⊗ y` in the value of `F` at `X ⊗ Y`. -/
def mulVec (X Y : C) : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj Y →ₗ[k] F.toFunctor.obj (X ⊗ Y) :=
  TensorProduct.curry (Functor.LaxMonoidal.μ F.toFunctor X Y).hom

/-- The functional `φ ⊗ ψ` sends `x ⊗ y` to `φ x * ψ y`. -/
theorem mulDual_mulVec {X Y : C} (φ : Module.Dual k (F.toFunctor.obj X))
    (ψ : Module.Dual k (F.toFunctor.obj Y)) (x : F.toFunctor.obj X) (y : F.toFunctor.obj Y) :
    mulDual F X Y φ ψ (mulVec F X Y x y) = φ x * ψ y := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ[k] y)) (Functor.Monoidal.μ_δ F.toFunctor X Y)
  exact (congrArg (dualDistrib k _ _ (φ ⊗ₜ[k] ψ)) h).trans (dualDistrib_apply _ _ _ _)

/-- The component of degree `i` of a vector. -/
def proj (i : ZMod 2) (X : C) : F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X :=
  (F.grading X i).subtype ∘ₗ component k (ZMod 2) (fun j => F.grading X j) i ∘ₗ
      (decomposeLinearEquiv (F.grading X)).toLinearMap

/-- The product of two generators of `H`, with `ψ` split into its two components. -/
theorem coendMul_mk_aux (X Y : C) (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X)
    (ψ : Module.Dual k (F.toFunctor.obj Y)) (y : F.toFunctor.obj Y) :
    F.coendMul (mk F X φ x) (mk F Y ψ y) =
      mk F (X ⊗ Y) (mulDual F X Y φ (ψ ∘ₗ proj F 0 Y)) (mulVec F X Y x y) +
      mk F (X ⊗ Y) (mulDual F X Y (φ ∘ₗ superParity (F.grading X)) (ψ ∘ₗ proj F 1 Y))
        (mulVec F X Y (superParity (F.grading X) x) y) := by
  classical
  let B : (⨁ X, F.CoendSummand X) →ₗ[k] (⨁ Y, F.CoendSummand Y) →ₗ[k] F.Coend :=
    toModule k C _ fun X' => (toModule k C _ fun Y' =>
        (TensorProduct.curry ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand (X' ⊗ Y')) ∘ₗ
          TensorProduct.map ((Functor.OplaxMonoidal.δ F.toFunctor X' Y').hom.dualMap ∘ₗ
            dualDistrib k (F.toFunctor.obj X') (F.toFunctor.obj Y'))
            (Functor.LaxMonoidal.μ F.toFunctor X' Y').hom ∘ₗ
          (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)).flip).flip
  have hB (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X)
      (ψ : Module.Dual k (F.toFunctor.obj Y)) : B (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))
      (lof k C F.CoendSummand Y (ψ ⊗ₜ[k] y)) =
        mk F (X ⊗ Y) (mulDual F X Y φ ψ) (mulVec F X Y x y) := by
    simp only [B]
    rw [toModule_lof, LinearMap.flip_apply, toModule_lof, LinearMap.flip_apply, curry_apply]
    rfl
  let P (i : ZMod 2) : (⨁ X, F.CoendSummand X) →ₗ[k] (⨁ X, F.CoendSummand X) :=
    toModule k C _ fun X => lof k C F.CoendSummand X ∘ₗ (proj F i X).dualMap.rTensor _
  let A : (⨁ X, F.CoendSummand X) →ₗ[k] (⨁ X, F.CoendSummand X) :=
    toModule k C _ fun X => lof k C F.CoendSummand X ∘ₗ
      TensorProduct.map (superParity (F.grading X)).dualMap (superParity (F.grading X))
  have e : F.coendMul (mk F X φ x) (mk F Y ψ y) =
      B (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) (P 0 (lof k C F.CoendSummand Y (ψ ⊗ₜ[k] y))) +
      B (A (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) (P 1 (lof k C F.CoendSummand Y (ψ ⊗ₜ[k] y))) :=
    rfl
  simp only [e, P, A, toModule_lof, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul]
  rw [hB, hB]
  rfl

/-- The two degrees. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- A vector of degree `i` is its own component of degree `i`. -/
theorem proj_of_mem {X : C} {i : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i) :
    proj F i X x = x := decompose_of_mem_same _ hx

/-- The other component of a homogeneous vector vanishes. -/
theorem proj_of_mem_ne {X : C} {i j : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i)
    (hij : i ≠ j) : proj F j X x = 0 := decompose_of_mem_ne _ hx hij

/-- Two linear maps on a value of `F` agree if they agree on the homogeneous vectors. -/
theorem hom_ext {X : C} {N : Type*} [AddCommGroup N] [Module k N]
    {f g : F.toFunctor.obj X →ₗ[k] N} (h : ∀ i, ∀ x ∈ F.grading X i, f x = g x) : f = g :=
  LinearMap.ext fun x => Decomposition.inductionOn (F.grading X) (by simp)
    (fun {i} y => h i y y.2) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) x

/-- Two linear maps on the value of `F` at `X ⊗ Y` agree if they agree on the products of
homogeneous vectors. -/
theorem hom_ext₂ {X Y : C} {N : Type*} [AddCommGroup N] [Module k N]
    {f g : F.toFunctor.obj (X ⊗ Y) →ₗ[k] N} (h : ∀ i, ∀ x ∈ F.grading X i, ∀ j, ∀ y ∈ F.grading Y j,
      f (mulVec F X Y x y) = g (mulVec F X Y x y)) : f = g := by
  have h1 : f ∘ₗ (Functor.LaxMonoidal.μ F.toFunctor X Y).hom =
      g ∘ₗ (Functor.LaxMonoidal.μ F.toFunctor X Y).hom :=
    TensorProduct.ext (hom_ext F fun i x hx => hom_ext F fun j y hy => h i x hx j y hy)
  ext z
  have h2 := congrArg (fun f => f.hom z) (Functor.Monoidal.δ_μ F.toFunctor X Y)
  have h3 := LinearMap.congr_fun h1 ((Functor.OplaxMonoidal.δ F.toFunctor X Y).hom z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h2 h3
  rwa [h2] at h3

/-- A vector is the sum of its two components. -/
theorem proj_zero_add_proj_one (X : C) : proj F 0 X + proj F 1 X = LinearMap.id :=
  hom_ext F fun i x hx => by
    rcases zmod_two_cases i with rfl | rfl
    · rw [LinearMap.add_apply, proj_of_mem F hx, proj_of_mem_ne F hx (by decide), add_zero,
        LinearMap.id_apply]
    · rw [LinearMap.add_apply, proj_of_mem F hx, proj_of_mem_ne F hx (by decide), zero_add,
        LinearMap.id_apply]

/-- A functional of degree `i` is one that vanishes on the vectors of degree `i + 1`. -/
def dualGrading (X : C) (i : ZMod 2) : Submodule k (Module.Dual k (F.toFunctor.obj X)) :=
  (F.grading X (i + 1)).dualAnnihilator

/-- A functional of degree `i` vanishes on the vectors of another degree. -/
theorem dual_apply {X : C} {i j : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X j) (hij : i ≠ j) :
    φ x = 0 :=
  (Submodule.mem_dualAnnihilator φ).1 hφ x
    (by rwa [(by decide : ∀ i j : ZMod 2, i ≠ j → i + 1 = j) i j hij])

/-- The component of degree `i` of a functional has degree `i`. -/
theorem comp_proj_mem {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (i : ZMod 2) :
    φ ∘ₗ proj F i X ∈ dualGrading F X i :=
  (Submodule.mem_dualAnnihilator _).2 fun x hx => by
    rw [LinearMap.comp_apply, proj_of_mem_ne F hx ((by decide : ∀ i : ZMod 2, i + 1 ≠ i) i),
      map_zero]

/-- The components of a homogeneous functional. -/
theorem comp_proj {X : C} {i : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) (j : ZMod 2) : φ ∘ₗ proj F j X = if j = i then φ else 0 :=
  hom_ext F fun l x hx => by
    rw [LinearMap.comp_apply]
    rcases eq_or_ne l j with rfl | hlj
    · rw [proj_of_mem F hx]
      split_ifs with h
      · rfl
      · exact dual_apply F hφ hx (Ne.symm h)
    · rw [proj_of_mem_ne F hx hlj, map_zero]
      split_ifs with h
      · subst h
        exact (dual_apply F hφ hx (Ne.symm hlj)).symm
      · rfl

/-- The parity of a vector space acts on a functional of degree `i` by `(-1) ^ i`. -/
theorem comp_superParity {X : C} {i : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) : φ ∘ₗ superParity (F.grading X) = (-1 : k) ^ i.val • φ := by
  have : superParity (F.grading X) = proj F 0 X - proj F 1 X := rfl
  rw [this, LinearMap.comp_sub, comp_proj F hφ, comp_proj F hφ]
  rcases zmod_two_cases i with rfl | rfl
  · simp
  · rw [if_neg (by decide), if_pos rfl, zero_sub, show (1 : ZMod 2).val = 1 from rfl, pow_one]
    exact (neg_one_smul k φ).symm

/-- The parity of a vector space acts on a vector of degree `i` by `(-1) ^ i`. -/
theorem superParity_of_mem {X : C} {i : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i) :
    superParity (F.grading X) x = (-1 : k) ^ i.val • x := by
  have : superParity (F.grading X) = proj F 0 X - proj F 1 X := rfl
  rw [this, LinearMap.sub_apply]
  rcases zmod_two_cases i with rfl | rfl <;> rw [proj_of_mem F hx, proj_of_mem_ne F hx (by decide)]
    <;> simp [show (1 : ZMod 2).val = 1 from rfl]

/-- The product of `H` on homogeneous generators. -/
theorem coendMul_mk {X Y : C} {i i' j : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i')
    {ψ : Module.Dual k (F.toFunctor.obj Y)} (hψ : ψ ∈ dualGrading F Y j) (y : F.toFunctor.obj Y) :
    F.coendMul (mk F X φ x) (mk F Y ψ y) = (-1 : k) ^ (j.val * (i + i').val) •
      mk F (X ⊗ Y) (mulDual F X Y φ ψ) (mulVec F X Y x y) := by
  rw [coendMul_mk_aux, comp_proj F hψ, comp_proj F hψ, comp_superParity F hφ,
    superParity_of_mem F hx]
  rcases zmod_two_cases j with rfl | rfl
  · rw [if_pos rfl, if_neg (by decide)]
    simp
  · rw [if_pos rfl, if_neg (by decide)]
    simp only [map_zero, LinearMap.zero_apply, zero_add, map_smul, LinearMap.smul_apply, smul_smul,
      ← pow_add]
    congr 1
    exact neg_one_pow_congr ((by decide : ∀ i i' : ZMod 2,
      Even (i'.val + i.val) ↔ Even ((1 : ZMod 2).val * (i + i').val)) i i')

/-- The relation of the coend. -/
theorem mk_map {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Y))
    (x : F.toFunctor.obj X) :
    mk F Y φ ((F.toFunctor.map f).hom x) = mk F X (φ ∘ₗ (F.toFunctor.map f).hom) x :=
  ((Submodule.Quotient.eq F.coendRel).2 (Submodule.subset_span ⟨X, Y, f, φ, x, rfl⟩)).symm

/-- The braiding sends `x ⊗ y` to `± y ⊗ x`, with the Koszul sign. -/
theorem map_braiding {X Y : C} {i j : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i)
    {y : F.toFunctor.obj Y} (hy : y ∈ F.grading Y j) :
    (F.toFunctor.map (β_ X Y).hom).hom (mulVec F X Y x y) =
      (-1 : k) ^ (i.val * j.val) • mulVec F Y X y x := F.map_braiding X Y i j x y hx hy

/-- The braiding sends `ψ ⊗ φ` to `± φ ⊗ ψ`, with the Koszul sign. -/
theorem mulDual_comp_braiding {X Y : C} {i j : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {ψ : Module.Dual k (F.toFunctor.obj Y)}
    (hψ : ψ ∈ dualGrading F Y j) : mulDual F Y X ψ φ ∘ₗ (F.toFunctor.map (β_ X Y).hom).hom =
      (-1 : k) ^ (i.val * j.val) • mulDual F X Y φ ψ :=
  hom_ext₂ F fun i' x hx j' y hy => by
    rw [LinearMap.comp_apply, map_braiding F hx hy, map_smul, LinearMap.smul_apply, mulDual_mulVec,
      mulDual_mulVec, mul_comm (ψ y)]
    rcases eq_or_ne i i' with rfl | hi
    · rcases eq_or_ne j j' with rfl | hj
      · rfl
      · rw [dual_apply F hψ hy hj, mul_zero, smul_zero, smul_zero]
    · rw [dual_apply F hφ hx hi, zero_mul, smul_zero, smul_zero]

/-- The product of `H` is supercommutative on homogeneous generators. -/
theorem coendMul_mk_comm {X Y : C} {i i' j j' : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i')
    {ψ : Module.Dual k (F.toFunctor.obj Y)} (hψ : ψ ∈ dualGrading F Y j) {y : F.toFunctor.obj Y}
    (hy : y ∈ F.grading Y j') : F.coendMul (mk F X φ x) (mk F Y ψ y) =
      (-1 : k) ^ ((i + i').val * (j + j').val) • F.coendMul (mk F Y ψ y) (mk F X φ x) := by
  have h : (-1 : k) ^ (i'.val * j'.val) • mk F (Y ⊗ X) (mulDual F Y X ψ φ) (mulVec F Y X y x) =
      (-1 : k) ^ (i.val * j.val) • mk F (X ⊗ Y) (mulDual F X Y φ ψ) (mulVec F X Y x y) := by
    rw [← map_smul, ← map_braiding F hx hy, mk_map, mulDual_comp_braiding F hφ hψ, map_smul,
      LinearMap.smul_apply]
  have h' : mk F (Y ⊗ X) (mulDual F Y X ψ φ) (mulVec F Y X y x) = (-1 : k) ^ (i'.val * j'.val) •
      (-1 : k) ^ (i.val * j.val) • mk F (X ⊗ Y) (mulDual F X Y φ ψ) (mulVec F X Y x y) := by
    rw [← h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [coendMul_mk F hφ hx hψ, coendMul_mk F hψ hy hφ, h', smul_smul, smul_smul, smul_smul,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1
  exact neg_one_pow_congr ((by decide : ∀ i i' j j' : ZMod 2, Even (j.val * (i + i').val) ↔
    Even ((i + i').val * (j + j').val + i.val * (j + j').val + i'.val * j'.val + i.val * j.val))
      i i' j j')

/-- Two linear maps on `H` agree if they agree on the homogeneous generators. -/
theorem coend_ext {N : Type*} [AddCommGroup N] [Module k N] {f g : F.Coend →ₗ[k] N}
    (h : ∀ (X : C) (i i' : ZMod 2), ∀ φ ∈ dualGrading F X i, ∀ x ∈ F.grading X i',
      f (mk F X φ x) = g (mk F X φ x)) : f = g := by
  classical
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun X =>
    TensorProduct.ext' fun φ x => ?_)
  change f (mk F X φ x) = g (mk F X φ x)
  have hX (i : ZMod 2) (φ) (hφ : φ ∈ dualGrading F X i) : f ∘ₗ mk F X φ = g ∘ₗ mk F X φ :=
    hom_ext F fun i' x hx => h X i i' φ hφ x hx
  have h0 := LinearMap.congr_fun (hX 0 _ (comp_proj_mem F φ 0)) x
  have h1 := LinearMap.congr_fun (hX 1 _ (comp_proj_mem F φ 1)) x
  have hφ : φ = φ ∘ₗ proj F 0 X + φ ∘ₗ proj F 1 X := by
    rw [← LinearMap.comp_add, proj_zero_add_proj_one, LinearMap.comp_id]
  simp only [LinearMap.comp_apply] at h0 h1
  rw [hφ, map_add, LinearMap.add_apply, map_add, map_add, h0, h1]

/-- The parity `z` acts on a homogeneous generator of `H` by the sign of its degree. -/
theorem adParity_mk {X : C} {i i' : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i') :
    F.adParity (mk F X φ x) = (-1 : k) ^ (i + i').val • mk F X φ x := by
  classical
  have h : F.adParity (mk F X φ x) =
      mk F X (φ ∘ₗ superParity (F.grading X)) (superParity (F.grading X) x) := by
    have e : F.adParity (mk F X φ x) = F.coendRel.mkQ ((toModule k C _ fun X =>
        lof k C F.CoendSummand X ∘ₗ TensorProduct.map (superParity (F.grading X)).dualMap
          (superParity (F.grading X))) (lof k C F.CoendSummand X (φ ⊗ₜ[k] x))) := rfl
    rw [e, toModule_lof]
    rfl
  rw [h, comp_superParity F hφ, superParity_of_mem F hx, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, ← pow_add]
  congr 1
  exact neg_one_pow_congr ((by decide : ∀ i i' : ZMod 2,
    Even (i'.val + i.val) ↔ Even (i + i').val) i i')

/-- A homogeneous generator `[φ ⊗ x]` of `H` has the degree `|φ| + |x|`. -/
theorem mk_mem {X : C} {i i' : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i') :
    mk F X φ x ∈ F.coendGrading (i + i') :=
  Module.End.mem_eigenspace_iff.2 (adParity_mk F hφ hx)

/-- Twice a Koszul sign is a sum of products of parities. -/
theorem two_smul_sign {M : Type*} [AddCommGroup M] [Module k M] (s t : ZMod 2) (c : M) :
    (2 : k) • (-1 : k) ^ (s.val * t.val) • c = c + (-1 : k) ^ s.val • c + (-1 : k) ^ t.val • c -
      (-1 : k) ^ t.val • (-1 : k) ^ s.val • c := by
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] <;> module

/-- `H` is supercommutative: `a b = (-1) ^ (|a| |b|) b a`. -/
theorem coendMul_comm (h2 : (2 : k) ≠ 0) {i j : ZMod 2} {a b : F.Coend} (ha : a ∈ F.coendGrading i)
    (hb : b ∈ F.coendGrading j) :
    F.coendMul a b = (-1 : k) ^ (i.val * j.val) • F.coendMul b a := by
  have key : (2 : k) • F.coendMul = F.coendMul.flip + F.coendMul.flip.compl₁₂ F.adParity .id +
      F.coendMul.flip.compl₁₂ .id F.adParity - F.coendMul.flip.compl₁₂ F.adParity F.adParity :=
    coend_ext F fun X i i' φ hφ x hx => coend_ext F fun Y j j' ψ hψ y hy => by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.id_apply, adParity_mk F hφ hx,
        adParity_mk F hψ hy, coendMul_mk_comm F hφ hx hψ hy, map_smul, two_smul_sign]
  have := LinearMap.congr_fun₂ key a b
  rw [SuperFiberFunctor.coendGrading, Module.End.mem_eigenspace_iff] at ha hb
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.id_apply, ha, hb, map_smul,
    ← two_smul_sign] at this
  exact smul_right_injective _ h2 this

/-- Degrees of vectors add up in a product. -/
theorem mulVec_mem {X Y : C} {i j : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i)
    {y : F.toFunctor.obj Y} (hy : y ∈ F.grading Y j) :
    mulVec F X Y x y ∈ F.grading (X ⊗ Y) (i + j) := F.μ_mem X Y i j x y hx hy

/-- Degrees of functionals add up in a product. -/
theorem mulDual_mem {X Y : C} {i j : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {ψ : Module.Dual k (F.toFunctor.obj Y)}
    (hψ : ψ ∈ dualGrading F Y j) : mulDual F X Y φ ψ ∈ dualGrading F (X ⊗ Y) (i + j) := by
  refine (Submodule.mem_dualAnnihilator _).2 fun z hz => ?_
  have h : mulDual F X Y φ ψ ∘ₗ proj F (i + j + 1) (X ⊗ Y) = 0 :=
    hom_ext₂ F fun i' x hx j' y hy => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      rcases eq_or_ne (i' + j') (i + j + 1) with hij | hij
      · rw [← hij, proj_of_mem F (mulVec_mem F hx hy), mulDual_mulVec]
        rcases eq_or_ne i i' with rfl | hi
        · rw [dual_apply F hψ hy (by
            rintro rfl
            exact (by decide : ∀ i j : ZMod 2, i + j ≠ i + j + 1) i j hij), mul_zero]
        · rw [dual_apply F hφ hx hi, zero_mul]
      · rw [proj_of_mem_ne F (mulVec_mem F hx hy) hij, map_zero]
  have hz' := LinearMap.congr_fun h z
  rwa [LinearMap.comp_apply, proj_of_mem F hz] at hz'

/-- The associator moves the brackets of a product of three vectors. -/
theorem map_associator {X Y Z : C} (x : F.toFunctor.obj X) (y : F.toFunctor.obj Y)
    (z : F.toFunctor.obj Z) : (F.toFunctor.map (α_ X Y Z).hom).hom
      (mulVec F (X ⊗ Y) Z (mulVec F X Y x y) z) = mulVec F X (Y ⊗ Z) x (mulVec F Y Z y z) :=
  congrArg (fun f => f.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (Functor.LaxMonoidal.associativity F.toFunctor X Y Z)

/-- The associator moves the brackets of a product of three functionals. -/
theorem mulDual_comp_associator {X Y Z : C} (φ : Module.Dual k (F.toFunctor.obj X))
    (ψ : Module.Dual k (F.toFunctor.obj Y)) (χ : Module.Dual k (F.toFunctor.obj Z)) :
    mulDual F X (Y ⊗ Z) φ (mulDual F Y Z ψ χ) ∘ₗ (F.toFunctor.map (α_ X Y Z).hom).hom =
      mulDual F (X ⊗ Y) Z (mulDual F X Y φ ψ) χ :=
  hom_ext₂ F fun _ w _ _ z _ => by
    have h : (mulDual F X (Y ⊗ Z) φ (mulDual F Y Z ψ χ) ∘ₗ
        (F.toFunctor.map (α_ X Y Z).hom).hom) ∘ₗ (mulVec F (X ⊗ Y) Z).flip z =
        mulDual F (X ⊗ Y) Z (mulDual F X Y φ ψ) χ ∘ₗ (mulVec F (X ⊗ Y) Z).flip z :=
      hom_ext₂ F fun _ x _ _ y _ => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_associator, mulDual_mulVec,
          mul_assoc]
    exact LinearMap.congr_fun h w

/-- The product of `H` is associative on homogeneous generators. -/
theorem coendMul_mk_assoc {X Y Z : C} {i i' j j' l : ZMod 2}
    {φ : Module.Dual k (F.toFunctor.obj X)} (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X}
    (hx : x ∈ F.grading X i') {ψ : Module.Dual k (F.toFunctor.obj Y)} (hψ : ψ ∈ dualGrading F Y j)
    {y : F.toFunctor.obj Y} (hy : y ∈ F.grading Y j') {χ : Module.Dual k (F.toFunctor.obj Z)}
    (hχ : χ ∈ dualGrading F Z l) (z : F.toFunctor.obj Z) :
    F.coendMul (F.coendMul (mk F X φ x) (mk F Y ψ y)) (mk F Z χ z) =
      F.coendMul (mk F X φ x) (F.coendMul (mk F Y ψ y) (mk F Z χ z)) := by
  rw [coendMul_mk F hφ hx hψ, coendMul_mk F hψ hy hχ, map_smul, map_smul, LinearMap.smul_apply,
    coendMul_mk F (mulDual_mem F hφ hψ) (mulVec_mem F hx hy) hχ,
    coendMul_mk F hφ hx (mulDual_mem F hψ hχ), ← map_associator, mk_map, mulDual_comp_associator,
    smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 1
  exact neg_one_pow_congr ((by decide : ∀ i i' j j' l : ZMod 2,
    Even (j.val * (i + i').val + l.val * (i + j + (i' + j')).val) ↔
      Even (l.val * (j + j').val + (j + l).val * (i + i').val)) i i' j j' l)

/-- The product of `H` is associative. -/
theorem coendMul_assoc (a b c : F.Coend) :
    F.coendMul (F.coendMul a b) c = F.coendMul a (F.coendMul b c) := by
  have h1 (b c : F.Coend) : F.coendMul.flip c ∘ₗ F.coendMul.flip b =
      F.coendMul.flip (F.coendMul b c) := coend_ext F fun X i i' φ hφ x hx => by
    have h2 (c : F.Coend) : F.coendMul.flip c ∘ₗ F.coendMul (mk F X φ x) =
        F.coendMul (mk F X φ x) ∘ₗ F.coendMul.flip c := coend_ext F fun Y j j' ψ hψ y hy => by
      have h3 : F.coendMul (F.coendMul (mk F X φ x) (mk F Y ψ y)) =
          F.coendMul (mk F X φ x) ∘ₗ F.coendMul (mk F Y ψ y) :=
        coend_ext F fun Z l l' χ hχ z _ => coendMul_mk_assoc F hφ hx hψ hy hχ z
      exact LinearMap.congr_fun h3 c
    exact LinearMap.congr_fun (h2 c) b
  exact LinearMap.congr_fun (h1 b c) a

/-- The functional on the value of `F` at the unit object. -/
def unitDual : Module.Dual k (F.toFunctor.obj (𝟙_ C)) := (Functor.OplaxMonoidal.η F.toFunctor).hom

/-- The vector `1` in the value of `F` at the unit object. -/
def unitVec : F.toFunctor.obj (𝟙_ C) := (Functor.LaxMonoidal.ε F.toFunctor).hom (1 : k)

/-- The unit of `H` is the class of the unit functional and the unit vector. -/
theorem coendOne_eq : F.coendOne = mk F (𝟙_ C) (unitDual F) (unitVec F) := rfl

/-- The unit functional is `1` on the unit vector. -/
theorem unitDual_unitVec : unitDual F (unitVec F) = 1 :=
  congrArg (fun f => f.hom (1 : k)) (Functor.Monoidal.ε_η F.toFunctor)

/-- The unit vector is even. -/
theorem unitVec_mem : unitVec F ∈ F.grading (𝟙_ C) 0 := F.ε_mem

/-- The value of `F` at the unit object is the line of the unit vector. -/
theorem unitDual_smul_unitVec (x : F.toFunctor.obj (𝟙_ C)) : unitDual F x • unitVec F = x := by
  have h := congrArg (fun f => f.hom x) (Functor.Monoidal.η_ε F.toFunctor)
  have h' : (Functor.LaxMonoidal.ε F.toFunctor).hom (unitDual F x) = x := h
  conv_rhs => rw [← h', ← mul_one (unitDual F x), ← smul_eq_mul, map_smul]
  rfl

/-- The unit functional is even. -/
theorem unitDual_mem : unitDual F ∈ dualGrading F (𝟙_ C) 0 :=
  (Submodule.mem_dualAnnihilator _).2 fun x hx => by
    have h := proj_of_mem_ne F hx (by decide : (0 + 1 : ZMod 2) ≠ 0)
    rw [← unitDual_smul_unitVec F x, map_smul, proj_of_mem F (unitVec_mem F)] at h
    have h' := congrArg (unitDual F) h
    rwa [map_smul, unitDual_unitVec, map_zero, smul_eq_mul, mul_one] at h'

/-- The left unitor sends `1 ⊗ x` to `x`. -/
theorem map_leftUnitor {X : C} (x : F.toFunctor.obj X) :
    (F.toFunctor.map (λ_ X).hom).hom (mulVec F (𝟙_ C) X (unitVec F) x) = x :=
  (congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] x))
    (Functor.LaxMonoidal.left_unitality F.toFunctor X)).symm.trans (one_smul k x)

/-- The right unitor sends `x ⊗ 1` to `x`. -/
theorem map_rightUnitor {X : C} (x : F.toFunctor.obj X) :
    (F.toFunctor.map (ρ_ X).hom).hom (mulVec F X (𝟙_ C) x (unitVec F)) = x :=
  (congrArg (fun f => f.hom (x ⊗ₜ[k] (1 : k)))
    (Functor.LaxMonoidal.right_unitality F.toFunctor X)).symm.trans (one_smul k x)

/-- The left unitor takes a functional `φ` to `1 ⊗ φ`. -/
theorem comp_leftUnitor {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) :
    φ ∘ₗ (F.toFunctor.map (λ_ X).hom).hom = mulDual F (𝟙_ C) X (unitDual F) φ :=
  hom_ext₂ F fun _ c _ _ x _ => by
    rw [← unitDual_smul_unitVec F c, map_smul, LinearMap.smul_apply, map_smul, map_smul,
      LinearMap.comp_apply, map_leftUnitor, mulDual_mulVec, unitDual_unitVec, one_mul]

/-- The right unitor takes a functional `φ` to `φ ⊗ 1`. -/
theorem comp_rightUnitor {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) :
    φ ∘ₗ (F.toFunctor.map (ρ_ X).hom).hom = mulDual F X (𝟙_ C) φ (unitDual F) :=
  hom_ext₂ F fun _ x _ _ c _ => by
    rw [← unitDual_smul_unitVec F c, map_smul, map_smul, map_smul,
      LinearMap.comp_apply, map_rightUnitor, mulDual_mulVec, unitDual_unitVec, mul_one]

/-- The unit of `H` is a left unit. -/
theorem coendOne_mul (a : F.Coend) : F.coendMul F.coendOne a = a :=
  LinearMap.congr_fun (coend_ext F (g := .id) fun X i i' φ hφ x hx => by
    rw [coendOne_eq, coendMul_mk F (unitDual_mem F) (unitVec_mem F) hφ, ← comp_leftUnitor, ← mk_map,
      map_leftUnitor, LinearMap.id_apply]
    simp) a

/-- The unit of `H` is a right unit. -/
theorem mul_coendOne (a : F.Coend) : F.coendMul a F.coendOne = a :=
  LinearMap.congr_fun (f := F.coendMul.flip F.coendOne) (coend_ext F (g := .id)
    fun X i i' φ hφ x hx => by
      rw [LinearMap.flip_apply, coendOne_eq, coendMul_mk F hφ hx (unitDual_mem F),
        ← comp_rightUnitor, ← mk_map, map_rightUnitor, LinearMap.id_apply]
      simp) a

/-- The counit of `H` is the evaluation of functionals. -/
theorem coendCounit_mk {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    F.coendCounit (mk F X φ x) = φ x := by
  classical
  have e : F.coendCounit (mk F X φ x) = toModule k C k (fun X => contractLeft k (F.toFunctor.obj X))
      (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) := rfl
  rw [e, toModule_lof, contractLeft_apply]

/-- The counit of `H` is multiplicative. -/
theorem coendCounit_coendMul (a b : F.Coend) :
    F.coendCounit (F.coendMul a b) = F.coendCounit a * F.coendCounit b := by
  have key : F.coendMul.compr₂ F.coendCounit =
      (LinearMap.mul k k).compl₁₂ F.coendCounit F.coendCounit :=
    coend_ext F fun X i i' φ hφ x hx => coend_ext F fun Y j j' ψ hψ y hy => by
      rw [LinearMap.compr₂_apply, coendMul_mk F hφ hx hψ, map_smul, LinearMap.compl₁₂_apply,
        coendCounit_mk, coendCounit_mk, coendCounit_mk, mulDual_mulVec, LinearMap.mul_apply']
      rcases eq_or_ne i i' with rfl | hi
      · rw [(by decide : ∀ i : ZMod 2, i + i = 0) i, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      · rw [dual_apply F hφ hx hi, zero_mul, smul_zero]
  exact LinearMap.congr_fun₂ key a b

end AdditionalLemmas.SuperFiberFunctor
