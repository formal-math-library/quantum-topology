import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Semi
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Star.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.LinearAlgebra.TensorProduct.Basis

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

universe w v' v u

/-- The property of an `R`-semimodule, for `R` a commutative rig, of being isomorphic to `Rᵏ` for
some `k` (the ⸢vector spaces⸣ over a rig; `k = 0` gives the zero module).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-free-modules-over-a-commutative-semiring. -/
def SemimoduleCat.IsFinFree (R : Type u) [CommSemiring R] : ObjectProperty (SemimoduleCat.{v} R) :=
  fun M => ∃ k : ℕ, Nonempty (M ≃ₗ[R] (Fin k → R))

/-- `Vect` over a commutative rig `R`: the full subcategory of `R`-semimodules isomorphic to some
`Rᵏ`, with all `R`-linear maps between them.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-free-modules-over-a-commutative-semiring. -/
abbrev FinFreeSemimoduleCat (R : Type u) [CommSemiring R] : Type (u + 1) :=
  (SemimoduleCat.IsFinFree R : ObjectProperty (SemimoduleCat.{u} R)).FullSubcategory

/-- The rig `R` itself is free of rank one. -/
theorem SemimoduleCat.isFinFree_tensorUnit (R : Type u) [CommSemiring R] :
    SemimoduleCat.IsFinFree.{u} R (𝟙_ (SemimoduleCat.{u} R)) :=
  ⟨1, ⟨(LinearEquiv.funUnique (Fin 1) R R).symm⟩⟩

/-- `Rᵏ ⊗ Rᵐ ≅ R^{km}`: the tensor product of two free modules of finite rank is one. -/
theorem SemimoduleCat.isFinFree_tensor {R : Type u} [CommSemiring R] {M N : SemimoduleCat.{u} R}
    (hM : SemimoduleCat.IsFinFree R M) (hN : SemimoduleCat.IsFinFree R N) :
    SemimoduleCat.IsFinFree R (M ⊗ N) := by
  obtain ⟨a, ⟨e⟩⟩ := hM
  obtain ⟨b, ⟨f⟩⟩ := hN
  refine ⟨a * b, ⟨?_⟩⟩
  let B := ((Pi.basisFun R (Fin a)).map e.symm).tensorProduct ((Pi.basisFun R (Fin b)).map f.symm)
  exact B.equivFun ≪≫ₗ LinearEquiv.funCongrLeft R R finProdFinEquiv.symm

/-- `Rᵏ × Rᵐ ≅ R^{k+m}`: the product of two free modules of finite rank is one. -/
theorem SemimoduleCat.isFinFree_prod {R : Type u} [CommSemiring R] {M N : SemimoduleCat.{u} R}
    (hM : SemimoduleCat.IsFinFree R M) (hN : SemimoduleCat.IsFinFree R N) :
    SemimoduleCat.IsFinFree R (SemimoduleCat.of R (M × N)) := by
  obtain ⟨a, ⟨e⟩⟩ := hM
  obtain ⟨b, ⟨f⟩⟩ := hN
  exact ⟨a + b, ⟨e.prodCongr f ≪≫ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm ≪≫ₗ
    LinearEquiv.funCongrLeft R R finSumFinEquiv.symm⟩⟩

/-- The zero module `R⁰` is free of rank zero. -/
theorem SemimoduleCat.isFinFree_zero (R : Type u) [CommSemiring R] :
    SemimoduleCat.IsFinFree R (SemimoduleCat.of R (Fin 0 → R)) :=
  ⟨0, ⟨LinearEquiv.refl _ _⟩⟩

/-- `Vect` is closed under the tensor product `⊗` of `SemimoduleCat R`: `𝟙 = R ≅ R¹` and
`Rᵏ ⊗ Rᵐ ≅ R^{km}`; so `FinFreeSemimoduleCat R` is a full symmetric monoidal subcategory.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-free-modules-over-a-commutative-semiring. -/
instance SemimoduleCat.isMonoidal_isFinFree (R : Type u) [CommSemiring R] :
    (SemimoduleCat.IsFinFree.{u} R).IsMonoidal where
  prop_unit := SemimoduleCat.isFinFree_tensorUnit R
  prop_tensor := fun _ _ hM hN => SemimoduleCat.isFinFree_tensor hM hN

open CategoryTheory Limits in
/-- The direct sum `⊕` of `Vect`: `FinFreeSemimoduleCat R` has finite coproducts, the binary one
being `M × N` with its inclusions (`Rᵏ × Rᵐ ≅ R^{k+m}`) and the initial object `R⁰ = 0`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.29,
  prose.
Catalogue: qt-def-free-modules-over-a-commutative-semiring. -/
instance FinFreeSemimoduleCat.hasFiniteCoproducts (R : Type u) [CommSemiring R] :
    HasFiniteCoproducts (FinFreeSemimoduleCat R) := by
  have : ∀ {M N : FinFreeSemimoduleCat R}, HasColimit (pair M N) := fun {M N} => by
    refine HasColimit.mk ⟨BinaryCofan.mk (P := ⟨SemimoduleCat.of R (M.obj × N.obj),
        SemimoduleCat.isFinFree_prod M.property N.property⟩)
      (ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inl R M.obj N.obj)))
      (ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inr R M.obj N.obj))),
      BinaryCofan.IsColimit.mk _ (fun f g => ObjectProperty.homMk
        (SemimoduleCat.ofHom (LinearMap.coprod f.hom.hom g.hom.hom))) ?_ ?_ ?_⟩
    · intro _ f g
      ext1
      exact SemimoduleCat.hom_ext (LinearMap.coprod_inl _ _)
    · intro _ f g
      ext1
      exact SemimoduleCat.hom_ext (LinearMap.coprod_inr _ _)
    · intro _ f g m h₁ h₂
      ext1
      apply SemimoduleCat.hom_ext
      apply LinearMap.prod_ext
      · exact (congrArg (fun φ => φ.hom.hom) h₁).trans
          (LinearMap.coprod_inl f.hom.hom g.hom.hom).symm
      · exact (congrArg (fun φ => φ.hom.hom) h₂).trans
          (LinearMap.coprod_inr f.hom.hom g.hom.hom).symm
  have : HasBinaryCoproducts (FinFreeSemimoduleCat R) := hasBinaryCoproducts_of_hasColimit_pair _
  have : HasInitial (FinFreeSemimoduleCat R) :=
    IsInitial.hasInitial (X := ⟨SemimoduleCat.of R (Fin 0 → R), SemimoduleCat.isFinFree_zero R⟩)
      (IsInitial.ofUniqueHom (fun _ => 0) (fun _ _ => by ext x; exact x.elim0))
  exact hasFiniteCoproducts_of_has_binary_and_initial

namespace KV2Vect

variable {k : Type u} [Field k]

/-- The dual `V* = hom(V, Vect)` of a 2-vector space: the category of additive `k`-linear functors
`V ⥤ Vect` (1-morphisms `X ⟶ 1` of `KV2Vect k`) and natural transformations.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
Catalogue: qt-def-dual-v-and-conjugate-v-bar-of-a-2-vector-space. -/
abbrev Dual (X : KV2Vect k) : Type (u + 1) := Hom X ⟨1⟩

/-- The additive structure of the dual `V*`: natural transformations between additive functors
`V ⥤ Vect` are added componentwise.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
Catalogue: qt-def-dual-v-and-conjugate-v-bar-of-a-2-vector-space. -/
instance preadditiveDual (X : KV2Vect k) : Preadditive X.Dual where
  homGroup F G := inferInstanceAs (AddCommGroup (F.functor ⟶ G.functor))
  add_comp P Q R f f' g := Preadditive.add_comp P.functor Q.functor R.functor f f' g
  comp_add P Q R f g g' := Preadditive.comp_add P.functor Q.functor R.functor f g g'

/-- The `k`-linear structure of the dual `V*`: natural transformations are scaled componentwise.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
Catalogue: qt-def-dual-v-and-conjugate-v-bar-of-a-2-vector-space. -/
instance linearDual (X : KV2Vect k) : Linear k X.Dual where
  homModule F G := inferInstanceAs (Module k (F.functor ⟶ G.functor))
  smul_comp P Q R r f g := Linear.smul_comp P.functor Q.functor R.functor r f g
  comp_smul P Q R f r g := Linear.comp_smul P.functor Q.functor R.functor f r g

/-- The conjugate `V̄ = Vᵒᵖ` of a 2-vector space: its underlying category with all morphisms
reversed.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
Catalogue: qt-def-dual-v-and-conjugate-v-bar-of-a-2-vector-space. -/
abbrev Conjugate (X : KV2Vect k) : Type (u + 1) := X.Carrierᵒᵖ

end KV2Vect

/-- The `R`-linear structure of the opposite of an `R`-linear category, `r • f.op = (r • f).op`;
it makes the conjugate `V̄ = Vᵒᵖ` of a 2-vector space `k`-linear.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
Catalogue: qt-def-dual-v-and-conjugate-v-bar-of-a-2-vector-space. -/
instance CategoryTheory.Linear.opposite {R : Type w} [Semiring R] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] : Linear R Cᵒᵖ where
  homModule A B := Equiv.module R (opEquiv A B)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

/-- The conjugate `V̄` of a module `V` over a commutative star-rig (`ℂ` in the sources): the same
additive monoid, with `c` acting on `V̄` as `star c` acts on `V`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2, prose,
  before Remark 3.3.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose,
  before Definition 6.30.
Catalogue: qt-def-conjugate-vector-space. -/
def Module.Conjugate (V : Type w) : Type w := V

namespace Module.Conjugate

/-- The additive monoid of `V̄`, that of `V`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2, prose,
  before Remark 3.3.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose,
  before Definition 6.30.
Catalogue: qt-def-conjugate-vector-space. -/
instance {V : Type w} [AddCommMonoid V] : AddCommMonoid (Module.Conjugate V) :=
  inferInstanceAs (AddCommMonoid V)

/-- The additive group of `V̄`, that of `V` (for `V` an additive group, e.g. a vector space); its
additive monoid is the instance above, so the module structure below is found over it.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2, prose,
  before Remark 3.3.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose,
  before Definition 6.30.
Catalogue: qt-def-conjugate-vector-space. -/
instance {V : Type w} [AddCommGroup V] : AddCommGroup (Module.Conjugate V) :=
  inferInstanceAs (AddCommGroup V)

variable {R : Type u} {V : Type w} [AddCommMonoid V]

/-- The scalar action on `V̄`: `c • v̄ = (star c • v)‾`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2, prose,
  before Remark 3.3.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose,
  before Definition 6.30.
Catalogue: qt-def-conjugate-vector-space. -/
instance [CommSemiring R] [StarRing R] [Module R V] : Module R (Module.Conjugate V) :=
  Module.compHom V (starRingEnd R)

/-- The identity of underlying additive monoids `V ≃+ V̄`, `v ↦ v̄` (conjugate-linear).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §8, p.30,
  prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2, prose,
  before Remark 3.3.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §6.3, prose,
  before Definition 6.30.
Catalogue: qt-def-conjugate-vector-space. -/
def toConjugate : V ≃+ Module.Conjugate V := AddEquiv.refl V

end Module.Conjugate
