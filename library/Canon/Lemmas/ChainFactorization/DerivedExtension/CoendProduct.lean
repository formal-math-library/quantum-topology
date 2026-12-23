/-
Products on tensor products over a dg symmetric monoidal category.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BaseChange
import Canon.Lemmas.ChainFactorization.DerivedExtension.SplitProduct

/-!
# Products on tensor products over a dg category

A pairing of contravariant dg functors `X`, `X'` with values in `X''` consists of chain maps
`X a ⊗ X' a' ⟶ X'' (a ⊗ a')`.  With the pairing of a left module `M` it gives a product
`(X ⊗_A M) ⊗ (X' ⊗_A M) ⟶ X'' ⊗_A M`, where `(x ⊗ m) (x' ⊗ m')` is
`(-1) ^ (|m| |x'|) x x' ⊗ m m'`.

## Main definitions

* `ChainFactorization.DerivedExtension.Pairing`: pairings.
* `ChainFactorization.DerivedExtension.Pairing.coendMul`: the product.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- A *pairing* of contravariant dg functors: chain maps `X a ⊗ X' a' ⟶ X'' (a ⊗ a')` that are
natural in `a` and `a'`. -/
structure Pairing (X X' X'' : ContravariantFunctor.{u, u, u, u} R A) where
  /-- The product of two elements. -/
  mul : ∀ a a' : A, X.obj a →ₗ[R] X'.obj a' →ₗ[R] X''.obj (tensorObj a a')
  mul_mem : ∀ {a a' : A} {p q : ℤ} {x : X.obj a} {y : X'.obj a'}, x ∈ X.deg a p → y ∈ X'.deg a' q →
    mul a a' x y ∈ X''.deg (tensorObj a a') (p + q)
  d_mul : ∀ {a a' : A} {p : ℤ} {x : X.obj a} (y : X'.obj a'), x ∈ X.deg a p →
    X''.d _ (mul a a' x y) = mul a a' (X.d a x) y + koszul R p • mul a a' x (X'.d a' y)
  mul_act : ∀ {a b a' b' : A} {p q : ℤ} {φ : a ⟶ b} (ψ : a' ⟶ b') (x : X.obj b) {y : X'.obj b'},
    φ ∈ homDeg a b p → y ∈ X'.deg b' q → mul a a' (X.act φ x) (X'.act ψ y) =
      koszul R (p * q) • X''.act (tensorHom φ ψ) (mul b b' x y)

variable {X X' X'' : ContravariantFunctor.{u, u, u, u} R A} (π : Pairing X X' X'')
  (M : LeftModule.{u, u, u, u} R A)

namespace Pairing

/-- The product of two pairs. -/
def pairMul (a a' : A) (x : X.obj a) (m : M.obj a) :
    X'.obj a' →ₗ[R] M.obj a' →ₗ[R] coendModule X'' M :=
  LinearMap.mk₂ R (fun y n =>
      coendClass X'' M (tensorObj a a') (π.mul a a' x y)
          (M.μ a a' (evenPart (ofFamily M.toComplexFamily a) m ⊗ₜ n)) +
        coendClass X'' M (tensorObj a a') (π.mul a a' x ((ofFamily X'.toComplexFamily a').sign y))
          (M.μ a a' (oddPart (ofFamily M.toComplexFamily a) m ⊗ₜ n)))
    (fun y y' n => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c y n => by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun y n n' => by simp only [TensorProduct.tmul_add, map_add]; abel)
    (fun c y n => by simp only [TensorProduct.tmul_smul, map_smul, smul_add])

variable {M}

theorem pairMul_apply {a a' : A} (x : X.obj a) {p q : ℤ} {m : M.obj a} {y : X'.obj a'}
    (hm : m ∈ M.deg a p) (hy : y ∈ X'.deg a' q) (n : M.obj a') :
    π.pairMul M a a' x m y n = koszul R (p * q) •
      coendClass X'' M (tensorObj a a') (π.mul a a' x y) (M.μ a a' (m ⊗ₜ n)) := by
  simp only [pairMul, LinearMap.mk₂_apply, evenPart, oddPart,
    scale_apply (ofFamily M.toComplexFamily a) _ hm,
    sign_apply (ofFamily X'.toComplexFamily a') hy]
  by_cases h : Even p
  · rw [if_pos h, if_pos h, koszul_congr (m := p * q) (n := 0) (by simpa using h.mul_right q)]
    simp [koszul]
  · rw [if_neg h, if_neg h, koszul_congr (R := R) (m := p * q) (n := q) (by
      rw [Int.not_even_iff_odd] at h
      rw [show p * q - q = (p - 1) * q by ring]
      exact (h.sub_odd odd_one).mul_right q)]
    simp

variable (M) in
/-- The product of a pair and a class. -/
def pairRight (a a' : A) :
    X.obj a →ₗ[R] M.obj a →ₗ[R] X'.obj a' →ₗ[R] M.obj a' →ₗ[R] coendModule X'' M :=
  LinearMap.mk₂ R (π.pairMul M a a')
    (fun x x' m => LinearMap.ext₂ fun y n => by
      simp only [pairMul, LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; abel)
    (fun c x m => LinearMap.ext₂ fun y n => by
      simp only [pairMul, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_add])
    (fun x m m' => LinearMap.ext₂ fun y n => by
      simp only [pairMul, LinearMap.mk₂_apply, map_add, TensorProduct.add_tmul,
        LinearMap.add_apply]; abel)
    (fun c x m => LinearMap.ext₂ fun y n => by
      simp only [pairMul, LinearMap.mk₂_apply, map_smul, ← TensorProduct.smul_tmul',
        LinearMap.smul_apply, smul_add])

theorem pairRight_apply {a a' : A} (x : X.obj a) {p q : ℤ} {m : M.obj a} {y : X'.obj a'}
    (hm : m ∈ M.deg a p) (hy : y ∈ X'.deg a' q) (n : M.obj a') :
    π.pairRight M a a' x m y n = koszul R (p * q) •
      coendClass X'' M (tensorObj a a') (π.mul a a' x y) (M.μ a a' (m ⊗ₜ n)) :=
  π.pairMul_apply x hm hy n

/-- The product respects the relations in the second factor. -/
theorem pairRight_act_right {a a' c : A} (x : X.obj a) (m : M.obj a) (ψ : a' ⟶ c) (y : X'.obj c)
    (n : M.obj a') :
    π.pairRight M a a' x m (X'.act ψ y) n = π.pairRight M a c x m y (M.act ψ n) := by
  refine (ofFamily M.toComplexFamily a).induction (P := fun m =>
    π.pairRight M a a' x m (X'.act ψ y) n = π.pairRight M a c x m y (M.act ψ n)) (by simp)
    (fun {p m} hm => ?_) (fun m m' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) m
  refine (ofFamily X'.toComplexFamily c).induction (P := fun y =>
    π.pairRight M a a' x m (X'.act ψ y) n = π.pairRight M a c x m y (M.act ψ n)) (by simp)
    (fun {q y} hy => ?_) (fun y y' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) y
  refine (GComplex.hom a' c).induction (P := fun ψ =>
    π.pairRight M a a' x m (X'.act ψ y) n = π.pairRight M a c x m y (M.act ψ n)) (by simp)
    (fun {r ψ} hψ => ?_) (fun ψ ψ' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) ψ
  have h₁ := π.mul_act (φ := 𝟙 a) ψ x (id_mem a) hy
  have h₂ := M.μ_act (φ := 𝟙 a) (ψ := ψ) n hm hψ
  rw [X.act_id, zero_mul] at h₁
  rw [M.act_id] at h₂
  rw [π.pairRight_apply x hm (X'.act_mem hψ hy), π.pairRight_apply x hm hy, h₁, h₂,
    negOnePow_smul (R := R), map_smul, LinearMap.smul_apply, map_smul, coendClass_act, smul_smul,
    smul_smul, ← koszul_add, ← koszul_add]
  congr 1
  exact koszul_congr ⟨0, by ring⟩

/-- The product respects the relations in the first factor. -/
theorem pairRight_act_left {a a' c : A} (φ : a ⟶ c) (x : X.obj c) (m : M.obj a) (y : X'.obj a')
    (n : M.obj a') :
    π.pairRight M a a' (X.act φ x) m y n = π.pairRight M c a' x (M.act φ m) y n := by
  refine (ofFamily M.toComplexFamily a).induction (P := fun m =>
    π.pairRight M a a' (X.act φ x) m y n = π.pairRight M c a' x (M.act φ m) y n) (by simp)
    (fun {p m} hm => ?_) (fun m m' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) m
  refine (ofFamily X'.toComplexFamily a').induction (P := fun y =>
    π.pairRight M a a' (X.act φ x) m y n = π.pairRight M c a' x (M.act φ m) y n) (by simp)
    (fun {q y} hy => ?_) (fun y y' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) y
  refine (GComplex.hom a c).induction (P := fun φ =>
    π.pairRight M a a' (X.act φ x) m y n = π.pairRight M c a' x (M.act φ m) y n) (by simp)
    (fun {r φ} hφ => ?_) (fun φ φ' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) φ
  have h₁ := π.mul_act (𝟙 a') x hφ hy
  have h₂ := M.μ_act (φ := φ) (ψ := 𝟙 a') n hm (id_mem a')
  rw [X'.act_id] at h₁
  rw [M.act_id, mul_zero, Int.negOnePow_zero, one_smul] at h₂
  rw [π.pairRight_apply _ hm hy, π.pairRight_apply x (M.act_mem hφ hm) hy, h₁, h₂, map_smul,
    LinearMap.smul_apply, coendClass_act, smul_smul, ← koszul_add]
  congr 1
  exact koszul_congr ⟨0, by ring⟩

variable (M) in
/-- The product of a pair with a class. -/
def coendMulPair (a : A) (x : X.obj a) (m : M.obj a) : coendModule X' M →ₗ[R] coendModule X'' M :=
  coendDesc (fun a' => π.pairRight M a a' x m) fun ψ y n => π.pairRight_act_right x m ψ y n

theorem coendMulPair_coendClass {a a' : A} (x : X.obj a) (m : M.obj a) (y : X'.obj a')
    (n : M.obj a') :
    π.coendMulPair M a x m (coendClass X' M a' y n) = π.pairRight M a a' x m y n :=
  coendDesc_coendClass _ (fun ψ y n => π.pairRight_act_right x m ψ y n) a' y n

variable (M) in
/-- The product of a pair with a class, linear in the pair. -/
def coendMulLeft (a : A) : X.obj a →ₗ[R] M.obj a →ₗ[R] coendModule X' M →ₗ[R] coendModule X'' M :=
  LinearMap.mk₂ R (π.coendMulPair M a)
    (fun x x' m => coend_hom_ext fun a' q y _ n => by
      simp only [LinearMap.add_apply, coendMulPair_coendClass, map_add])
    (fun c x m => coend_hom_ext fun a' q y _ n => by
      simp only [LinearMap.smul_apply, coendMulPair_coendClass, map_smul])
    (fun x m m' => coend_hom_ext fun a' q y _ n => by
      simp only [LinearMap.add_apply, coendMulPair_coendClass, map_add])
    (fun c x m => coend_hom_ext fun a' q y _ n => by
      simp only [LinearMap.smul_apply, coendMulPair_coendClass, map_smul])

theorem coendMulLeft_act {a b : A} (φ : a ⟶ b) (x : X.obj b) (m : M.obj a) :
    π.coendMulLeft M a (X.act φ x) m = π.coendMulLeft M b x (M.act φ m) :=
  coend_hom_ext fun a' q y _ n => by
    simp only [coendMulLeft, LinearMap.mk₂_apply, coendMulPair_coendClass, pairRight_act_left]

variable (M) in
/-- **The product** `(X ⊗_A M) ⊗ (X' ⊗_A M) ⟶ X'' ⊗_A M`. -/
def coendMul : coendModule X M →ₗ[R] coendModule X' M →ₗ[R] coendModule X'' M :=
  coendDesc (π.coendMulLeft M) π.coendMulLeft_act

theorem coendMul_coendClass {a a' : A} (x : X.obj a) {p q : ℤ} {m : M.obj a} {y : X'.obj a'}
    (hm : m ∈ M.deg a p) (hy : y ∈ X'.deg a' q) (n : M.obj a') :
    π.coendMul M (coendClass X M a x m) (coendClass X' M a' y n) = koszul R (p * q) •
      coendClass X'' M (tensorObj a a') (π.mul a a' x y) (M.μ a a' (m ⊗ₜ n)) := by
  rw [coendMul, coendDesc_coendClass _ π.coendMulLeft_act, coendMulLeft, LinearMap.mk₂_apply,
    coendMulPair_coendClass, π.pairRight_apply x hm hy]

/-- The product is a chain map. -/
theorem d_coendMul {p : ℤ} {z : coendModule X M} (hz : z ∈ coendDeg X M p)
    (z' : coendModule X' M) :
    coendD X'' M (π.coendMul M z z') =
      π.coendMul M (coendD X M z) z' + koszul R p • π.coendMul M z (coendD X' M z') := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add z w _ _ h h' => simp only [map_add, LinearMap.add_apply, smul_add, h, h']; abel
  | smul c z _ h =>
    simp only [map_smul, LinearMap.smul_apply, smul_add, h, smul_comm (koszul R p) c]
  | mem z hz =>
    obtain ⟨a, i, j, x, m, hx, hm, hn, rfl⟩ := hz
    refine LinearMap.congr_fun (coend_hom_ext
      (f := coendD X'' M ∘ₗ π.coendMul M (coendClass X M a x m))
      (g := π.coendMul M (coendD X M (coendClass X M a x m)) +
        koszul R p • (π.coendMul M (coendClass X M a x m) ∘ₗ coendD X' M))
      fun a' q y hy n => ?_) z'
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      coendD_coendClass X M hx, coendD_coendClass X' M hy, negOnePow_smul (R := R), map_add,
      map_smul, π.coendMul_coendClass _ hm hy, π.coendMul_coendClass _ (M.d_mem hm) hy,
      π.coendMul_coendClass _ hm (X'.d_mem hy), coendD_coendClass X'' M (π.mul_mem hx hy),
      π.d_mul y hx, M.d_μ n hm, smul_add, smul_smul]
    have e₁ : koszul R (j * q) * koszul R i = koszul R p * koszul R (j * (q - 1)) := by
      rw [← koszul_add, ← koszul_add]
      exact koszul_congr ⟨0, by rw [← hn]; ring⟩
    have e₂ : koszul R (j * q) * koszul R (i + q) = koszul R i * koszul R ((j - 1) * q) := by
      rw [← koszul_add, ← koszul_add]
      exact koszul_congr ⟨q, by ring⟩
    have e₃ : koszul R (j * q) * (koszul R (i + q) * koszul R j) =
        koszul R p * (koszul R q * koszul R (j * q)) := by
      simp only [← koszul_add]
      exact koszul_congr ⟨0, by rw [← hn]; ring⟩
    rw [e₁, e₂, e₃]
    abel

end Pairing

/-- The tensor product over `A`, as a complex. -/
@[reducible]
def coendComplex (X : ContravariantFunctor.{u, u, u, u} R A) (M : LeftModule.{u, u, u, u} R A) :
    GComplex.{u, u} R where
  carrier := ModuleCat.of R (coendModule X M)
  deg := coendDeg X M
  decomposition := (coendTensor X M).decomposition PUnit.unit
  d := coendD X M
  d_mem h := (coendTensor X M).d_mem (a := PUnit.unit) h
  d_d z := (coendTensor X M).d_d (a := PUnit.unit) z

namespace Pairing

theorem isChainProduct_coendMul : IsChainProduct (coendComplex X M) (coendComplex X' M)
    (coendComplex X'' M) (π.coendMul M) :=
  isChainProduct_of_leibniz fun z' hz => π.d_coendMul hz z'

/-- The product on tensor products with `M` is a quasi-isomorphism. -/
def IsSplit : Prop :=
  IsSplitProduct (coendComplex X M) (coendComplex X' M) (coendComplex X'' M) (π.coendMul M)

variable {M} {B : Type u} [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)
  {Y Y' Y'' : ContravariantFunctor.{u, u, u, u} R B} (ρ : Pairing Y Y' Y'')
  {N : LeftModule.{u, u, u, u} R B}

/-- The maps of tensor products over a functor respect products. -/
theorem coendChange_coendMul {r : ContravariantFunctor.Hom X (precomp f Y)}
    {r' : ContravariantFunctor.Hom X' (precomp f Y')}
    {r'' : ContravariantFunctor.Hom X'' (precomp f Y'')}
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      Y''.act (s.ν a a') (ρ.mul (f.obj a) (f.obj a') (r.app a x) (r'.app a' x')))
    (φ : M ⟶ (restrict f).obj N) (z : coendModule X M) (z' : coendModule X' M) :
    coendChange r'' φ (π.coendMul M z z') =
      ρ.coendMul N (coendChange r φ z) (coendChange r' φ z') := by
  refine coend_induction X M (C := fun z => coendChange r'' φ (π.coendMul M z z') =
    ρ.coendMul N (coendChange r φ z) (coendChange r' φ z')) (by simp) (fun {a p q x m} _ hm => ?_)
    (fun z w hz hw => by simp only [map_add, LinearMap.add_apply, hz, hw]) z
  refine LinearMap.congr_fun (coend_hom_ext
    (f := coendChange r'' φ ∘ₗ π.coendMul M (coendClass X M a x m))
    (g := ρ.coendMul N (coendChange r φ (coendClass X M a x m)) ∘ₗ coendChange r' φ)
    fun a' p' x' hx' m' => ?_) z'
  simp only [LinearMap.comp_apply, π.coendMul_coendClass x hm hx', map_smul,
    coendChange_coendClass, ρ.coendMul_coendClass _ (underApp_mem φ hm) (r'.app_mem hx'), h,
    underApp_μ]
  rw [coendClass_act, ← N.act_comp, s.μ_ν, N.act_id]

omit s in
/-- The maps of tensor products over one category respect products. -/
theorem coendMap_coendMul {Z Z' Z'' : ContravariantFunctor.{u, u, u, u} R A} (σ : Pairing Z Z' Z'')
    {r : ContravariantFunctor.Hom X Z} {r' : ContravariantFunctor.Hom X' Z'}
    {r'' : ContravariantFunctor.Hom X'' Z''}
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      σ.mul a a' (r.app a x) (r'.app a' x')) (z : coendModule X M) (z' : coendModule X' M) :
    coendMap M r'' (π.coendMul M z z') = σ.coendMul M (coendMap M r z) (coendMap M r' z') := by
  refine coend_induction X M (C := fun z => coendMap M r'' (π.coendMul M z z') =
    σ.coendMul M (coendMap M r z) (coendMap M r' z')) (by simp) (fun {a p q x m} _ hm => ?_)
    (fun z w hz hw => by simp only [map_add, LinearMap.add_apply, hz, hw]) z
  refine LinearMap.congr_fun (coend_hom_ext
    (f := coendMap M r'' ∘ₗ π.coendMul M (coendClass X M a x m))
    (g := σ.coendMul M (coendMap M r (coendClass X M a x m)) ∘ₗ coendMap M r')
    fun a' p' x' hx' m' => ?_) z'
  simp only [LinearMap.comp_apply, π.coendMul_coendClass x hm hx', map_smul,
    coendMap_coendClass, σ.coendMul_coendClass _ hm (r'.app_mem hx'), h]

end Pairing

theorem coendMap_mem {Z : ContravariantFunctor.{u, u, u, u} R A} (r : ContravariantFunctor.Hom X Z)
    {n : ℤ} {z : coendModule X M} (hz : z ∈ coendDeg X M n) : coendMap M r z ∈ coendDeg Z M n := by
  refine (Submodule.span_le.2 ?_ : coendDeg X M n ≤ (coendDeg Z M n).comap (coendMap M r)) hz
  rintro _ ⟨a, p, q, x, y, hx, hy, hn, rfl⟩
  exact Submodule.subset_span ⟨a, p, q, _, _, r.app_mem hx, hy, hn, coendMap_coendClass r a x y⟩

section HomFunctor

variable {B : Type u} [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)

/-- The pairing of the functors `a ↦ B(f a, b)` given by the tensor product of morphisms. -/
def homPairing (b b' : B) :
    Pairing (homFunctor f b) (homFunctor f b') (homFunctor f (tensorObj b b')) where
  mul a a' := LinearMap.mk₂ R (fun g g' => s.ν a a' ≫ tensorHom g g') (by simp) (by simp) (by simp)
    (by simp)
  mul_mem {a a' p q g g'} hg hg' := by
    have := comp_mem (s.ν_mem a a').1 (tensorHom_mem hg hg')
    rwa [zero_add] at this
  d_mul {a a' p g} g' hg := by
    refine (GComplex.hom (f.obj a') b').induction (P := fun g' =>
      ChainDGCategory.d _ _ (s.ν a a' ≫ tensorHom g g') = s.ν a a' ≫ tensorHom (d _ _ g) g' +
        koszul R p • (s.ν a a' ≫ tensorHom g (d _ _ g'))) (by simp) (fun {q g'} hg' => ?_)
      (fun g' h' e e' => by
        simp only [map_add, Preadditive.comp_add, smul_add, e, e']; abel) g'
    rw [d_comp _ (tensorHom_mem hg hg'), (s.ν_mem a a').2, Limits.zero_comp, smul_zero, add_zero,
      d_tensorHom _ hg, negOnePow_smul (R := R), Preadditive.comp_add, Linear.comp_smul]
  mul_act {a c a' c' p q φ} ψ g {g'} hφ hg' := by
    show s.ν a a' ≫ tensorHom (f.map φ ≫ g) (f.map ψ ≫ g') =
      koszul R (p * q) • (f.map (tensorHom φ ψ) ≫ s.ν c c' ≫ tensorHom g g')
    have h := tensorHom_comp g (f.map ψ) (f.map_mem hφ) hg'
    rw [← Category.assoc (f.map _), ← s.natural, Category.assoc, h, negOnePow_smul (R := R),
      Linear.comp_smul, smul_smul, koszul_self, one_smul]

end HomFunctor

end ChainFactorization.DerivedExtension
