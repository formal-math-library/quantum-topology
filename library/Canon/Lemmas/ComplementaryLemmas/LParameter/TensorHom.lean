import Canon.Lemmas.Links2.GroupFunctor.TensorEnd

/-!
# Tensor products of linear maps after a base change

Let `V` and `W` be modules over a commutative ring `k` and `R` a commutative `k`-algebra.  Linear
maps from `R ⊗ V` and from `R ⊗ W` have a tensor product over `R`, a map from `R ⊗ (V ⊗ W)`.

* `ComplementaryLemmas.LParameter.homMul f g`: the tensor product of two such maps.
* `ComplementaryLemmas.LParameter.homMul_natural`: it commutes with maps of algebras and with endomorphisms
  when both factors do.
-/

universe u

open TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas.LParameter

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  {V W V' W' V'' W'' : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W'] [AddCommGroup V''] [Module k V'']
  [AddCommGroup W''] [Module k W'']

/-- The tensor product over `R` of two linear maps, as a map out of `R ⊗ (V ⊗ W)`. -/
def homMul (f : R ⊗[k] V →ₗ[R] R ⊗[k] V') (g : R ⊗[k] W →ₗ[R] R ⊗[k] W') :
    R ⊗[k] (V ⊗[k] W) →ₗ[R] R ⊗[k] (V' ⊗[k] W') :=
  (AlgebraTensorModule.distribBaseChange k R V' W').symm.toLinearMap ∘ₗ
    TensorProduct.map f g ∘ₗ (AlgebraTensorModule.distribBaseChange k R V W).toLinearMap

theorem homMul_baseMul (f : R ⊗[k] V →ₗ[R] R ⊗[k] V') (g : R ⊗[k] W →ₗ[R] R ⊗[k] W')
    (x : R ⊗[k] V) (y : R ⊗[k] W) : homMul f g (baseMul x y) = baseMul (f x) (g y) :=
  congrArg
    (fun t => (AlgebraTensorModule.distribBaseChange k R V' W').symm (TensorProduct.map f g t))
    ((AlgebraTensorModule.distribBaseChange k R V W).apply_symm_apply (x ⊗ₜ[R] y))

/-- An additive statement holds on `R ⊗ (V ⊗ W)` when it holds on the products of elements. -/
theorem baseMul_induction {p : R ⊗[k] (V ⊗[k] W) → Prop} (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hm : ∀ x y, p (baseMul x y)) (t : R ⊗[k] (V ⊗[k] W)) :
    p t := by
  induction t using TensorProduct.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | tmul r t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [tmul_zero]; exact hz
    | add x y hx hy => rw [tmul_add]; exact ha _ _ hx hy
    | tmul v w =>
      have h := hm (r ⊗ₜ v) (1 ⊗ₜ w)
      rwa [baseMul_tmul, mul_one] at h

theorem homMul_id : homMul (LinearMap.id : R ⊗[k] V →ₗ[R] R ⊗[k] V)
    (LinearMap.id : R ⊗[k] W →ₗ[R] R ⊗[k] W) = LinearMap.id :=
  hom_ext_baseMul fun x y => homMul_baseMul _ _ x y

theorem homMul_comp (f : R ⊗[k] V →ₗ[R] R ⊗[k] V') (f' : R ⊗[k] V' →ₗ[R] R ⊗[k] V'')
    (g : R ⊗[k] W →ₗ[R] R ⊗[k] W') (g' : R ⊗[k] W' →ₗ[R] R ⊗[k] W'') :
    homMul f' g' ∘ₗ homMul f g = homMul (f' ∘ₗ f) (g' ∘ₗ g) :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, homMul_baseMul, homMul_baseMul, homMul_baseMul]
    rfl

theorem homMul_baseChange (f : V →ₗ[k] V') (g : W →ₗ[k] W') :
    homMul (f.baseChange R) (g.baseChange R) = (TensorProduct.map f g).baseChange R :=
  hom_ext_baseMul fun x y => by rw [homMul_baseMul, baseChange_map_baseMul]

variable {U U' : Type u} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']

theorem homMul_assoc (f : R ⊗[k] V →ₗ[R] R ⊗[k] V') (g : R ⊗[k] W →ₗ[R] R ⊗[k] W')
    (h : R ⊗[k] U →ₗ[R] R ⊗[k] U') :
    (TensorProduct.assoc k V' W' U').toLinearMap.baseChange R ∘ₗ homMul (homMul f g) h =
      homMul f (homMul g h) ∘ₗ (TensorProduct.assoc k V W U).toLinearMap.baseChange R :=
  hom_ext_baseMul fun t z => by
    induction t using baseMul_induction with
    | hz => simp only [map_zero, LinearMap.zero_apply]
    | ha v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]
    | hm x y =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, homMul_baseMul, homMul_baseMul,
        baseChange_assoc_baseMul, baseChange_assoc_baseMul, homMul_baseMul, homMul_baseMul]

theorem homMul_lid (g : R ⊗[k] W →ₗ[R] R ⊗[k] W') :
    (TensorProduct.lid k W').toLinearMap.baseChange R ∘ₗ homMul LinearMap.id g =
      g ∘ₗ (TensorProduct.lid k W).toLinearMap.baseChange R :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, homMul_baseMul, baseChange_lid_baseMul,
      baseChange_lid_baseMul, map_smul, LinearMap.id_apply]

theorem homMul_rid (f : R ⊗[k] V →ₗ[R] R ⊗[k] V') :
    (TensorProduct.rid k V').toLinearMap.baseChange R ∘ₗ homMul f LinearMap.id =
      f ∘ₗ (TensorProduct.rid k V).toLinearMap.baseChange R :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, homMul_baseMul, baseChange_rid_baseMul,
      baseChange_rid_baseMul, map_smul, LinearMap.id_apply]

/-- Maps that commute with actions and with a map of algebras have a tensor product that does. -/
theorem homMul_natural {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    {f : R ⊗[k] V →ₗ[R] R ⊗[k] V'} {f' : S ⊗[k] V →ₗ[S] S ⊗[k] V'}
    {g : R ⊗[k] W →ₗ[R] R ⊗[k] W'} {g' : S ⊗[k] W →ₗ[S] S ⊗[k] W'}
    {a : Module.End S (S ⊗[k] V)} {a' : Module.End S (S ⊗[k] V')}
    {b : Module.End S (S ⊗[k] W)} {b' : Module.End S (S ⊗[k] W')}
    (hf : ∀ v, f' (a (φ.toLinearMap.rTensor V v)) = a' (φ.toLinearMap.rTensor V' (f v)))
    (hg : ∀ w, g' (b (φ.toLinearMap.rTensor W w)) = b' (φ.toLinearMap.rTensor W' (g w)))
    (t : R ⊗[k] (V ⊗[k] W)) :
    homMul f' g' (endMul a b (φ.toLinearMap.rTensor (V ⊗[k] W) t)) =
      endMul a' b' (φ.toLinearMap.rTensor (V' ⊗[k] W') (homMul f g t)) := by
  induction t using baseMul_induction with
  | hz => simp only [map_zero]
  | ha v w hv hw => simp only [map_add, hv, hw]
  | hm v w =>
    rw [rTensor_baseMul, homMul_baseMul, rTensor_baseMul, endMul_baseMul, endMul_baseMul,
      homMul_baseMul, hf, hg]

/-- A map of algebras is semilinear on the base changes of a module. -/
theorem rTensor_smul {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (r : R)
    (x : R ⊗[k] V) : φ.toLinearMap.rTensor V (r • x) = φ r • φ.toLinearMap.rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul s v => exact congrArg (· ⊗ₜ v) (map_mul φ r s)

/-- A map of algebras commutes with the base changes of a linear map. -/
theorem baseChange_rTensor {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (f : V →ₗ[k] V')
    (x : R ⊗[k] V) : f.baseChange S (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V' (f.baseChange R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rfl

end ComplementaryLemmas.LParameter
