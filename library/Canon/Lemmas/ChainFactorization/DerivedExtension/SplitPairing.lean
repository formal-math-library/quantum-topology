/-
Push-forwards that are split up to homology, from the pairings of right modules.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.CoendProduct

/-!
# Split pairings along functors

Over a field, the product on tensor products `X ⊗_A M` stays a quasi-isomorphism when `X` and `M`
are replaced by quasi-isomorphic ones, over the same category or over one that a quasi-isomorphism
joins to it.  For the functors `a ↦ B(f a, b)` the product is that of the push-forward.

## Main results

* `ChainFactorization.DerivedExtension.Pairing.isSplit_iff_of_hom`,
  `ChainFactorization.DerivedExtension.Pairing.isSplit_iff_of_functor`.
* `ChainFactorization.DerivedExtension.isSplit_homPairing_iff`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open StatementNotions.OpenModuli (IsQuasiFullyFaithful)
open scoped TensorProduct

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (s : Splitting f)
  {X X' X'' Z Z' Z'' : ContravariantFunctor.{u, u, u, u} R A} {π : Pairing X X' X''}
  {M : LeftModule.{u, u, u, u} R A}

/-- A split pairing stays split when its functors are replaced by quasi-isomorphic ones. -/
theorem Pairing.isSplit_iff_of_hom {σ : Pairing Z Z' Z''} (hM : IsFlat M)
    {r : ContravariantFunctor.Hom X Z} {r' : ContravariantFunctor.Hom X' Z'}
    {r'' : ContravariantFunctor.Hom X'' Z''}
    (hr : ∀ a, IsHomologyIso (X.d a) (Z.d a) (r.app a))
    (hr' : ∀ a, IsHomologyIso (X'.d a) (Z'.d a) (r'.app a))
    (hr'' : ∀ a, IsHomologyIso (X''.d a) (Z''.d a) (r''.app a))
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      σ.mul a a' (r.app a x) (r'.app a' x')) : π.IsSplit M ↔ σ.IsSplit M :=
  isSplitProduct_iff (π.isChainProduct_coendMul M) (σ.isChainProduct_coendMul M) (hM _ _ r hr)
    (coendMap_mem M r) (hM _ _ r' hr') (hM _ _ r'' hr'') (π.coendMap_coendMul σ h)

/-- A split pairing stays split along a functor that is onto on objects and a quasi-isomorphism on
complexes of morphisms, when the functors and the modules are quasi-isomorphic over it. -/
theorem Pairing.isSplit_iff_of_functor {Y Y' Y'' : ContravariantFunctor.{u, u, u, u} R B}
    {ρ : Pairing Y Y' Y''} {N : LeftModule.{u, u, u, u} R B} (hobj : Function.Surjective f.obj)
    (hf : IsQuasiFullyFaithful f) (hM : IsFlat M) (hN : IsFlat N)
    {r : ContravariantFunctor.Hom X (precomp f Y)} {r' : ContravariantFunctor.Hom X' (precomp f Y')}
    {r'' : ContravariantFunctor.Hom X'' (precomp f Y'')}
    (hr : ∀ a, IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a))
    (hr' : ∀ a, IsHomologyIso (X'.d a) (Y'.d (f.obj a)) (r'.app a))
    (hr'' : ∀ a, IsHomologyIso (X''.d a) (Y''.d (f.obj a)) (r''.app a))
    (h : ∀ a a' x x', r''.app (tensorObj a a') (π.mul a a' x x') =
      Y''.act (s.ν a a') (ρ.mul (f.obj a) (f.obj a') (r.app a x) (r'.app a' x')))
    {φ : M ⟶ (restrict f).obj N} (hφ : quasiIso φ) : π.IsSplit M ↔ ρ.IsSplit N :=
  isSplitProduct_iff (π.isChainProduct_coendMul M) (ρ.isChainProduct_coendMul N)
    (isHomologyIso_coendChange s hobj hf hM hN hr hφ) (coendChange_mem r φ)
    (isHomologyIso_coendChange s hobj hf hM hN hr' hφ)
    (isHomologyIso_coendChange s hobj hf hM hN hr'' hφ) (π.coendChange_coendMul s ρ h φ)

/-- The identification of a tensor product with the value of a push-forward keeps degrees. -/
theorem coendToInduced_mem {b : B} {n : ℤ} {z : coendModule (homFunctor f b) M}
    (hz : z ∈ coendDeg (homFunctor f b) M n) :
    coendToInduced f M b z ∈ (inducedComplex f (RelMorphisms.top R A) M b).deg n := by
  refine (Submodule.span_le.2 ?_ : coendDeg (homFunctor f b) M n ≤
    ((inducedComplex f (RelMorphisms.top R A) M b).deg n).comap (coendToInduced f M b)) hz
  rintro _ ⟨a, p, q, g, x, hg, hx, hn, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coendToInduced_class]
  exact inducedClass_mem f _ M b hg hx hn

/-- The comparison map of a push-forward is a quasi-isomorphism when the product on the tensor
products with the functors `a ↦ B(f a, b)` is. -/
theorem isSplit_homPairing_iff (b b' : B) : (homPairing s b b').IsSplit M ↔
    IsHomologyIso
      (tensorD (inducedModule s (RelMorphisms.top R A) M).toComplexFamily
        (inducedModule s (RelMorphisms.top R A) M).toComplexFamily b b')
      ((inducedModule s (RelMorphisms.top R A) M).d (tensorObj b b'))
      ((inducedModule s (RelMorphisms.top R A) M).μ b b') := by
  have hT : ∀ b : B, IsHomologyIso (coendD (homFunctor f b) M)
      (inducedComplex f (RelMorphisms.top R A) M b).d (coendToInduced f M b) := fun b =>
    IsHomologyIso.of_bijective (LinearMap.ext (coendToInduced_coendD M b))
      (bijective_coendToInduced M b)
  refine isSplitProduct_iff ((homPairing s b b').isChainProduct_coendMul M)
    (D := inducedComplex f (RelMorphisms.top R A) M b)
    (D' := inducedComplex f (RelMorphisms.top R A) M b')
    (D'' := inducedComplex f (RelMorphisms.top R A) M (tensorObj b b'))
    (ν := inducedMul s (RelMorphisms.top R A) M b b')
    (isChainProduct_of_leibniz fun y hx => d_inducedMul s (RelMorphisms.top R A) M hx y)
    (hT b) coendToInduced_mem (hT b') (hT _) fun z z' => ?_
  refine coend_induction (homFunctor f b) M (C := fun z =>
    coendToInduced f M _ ((homPairing s b b').coendMul M z z') = inducedMul s _ M b b'
      (coendToInduced f M b z) (coendToInduced f M b' z')) (by simp) (fun {a p q g x} _ hx => ?_)
    (fun z w hz hw => by simp only [map_add, LinearMap.add_apply, hz, hw]) z
  refine LinearMap.congr_fun (coend_hom_ext
    (f := coendToInduced f M _ ∘ₗ
      (homPairing s b b').coendMul M (coendClass (homFunctor f b) M a g x))
    (g := inducedMul s _ M b b' (coendToInduced f M b (coendClass (homFunctor f b) M a g x)) ∘ₗ
      coendToInduced f M b') fun a' p' g' hg' y => ?_) z'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendToInduced_class, coendToInduced_class,
    inducedMul_class s _ M g hx hg', (homPairing s b b').coendMul_coendClass g hx hg', map_smul,
    coendToInduced_class]
  rfl

end ChainFactorization.DerivedExtension
