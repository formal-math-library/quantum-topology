import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The tensor product of free modules of finite rank over a rig preserves direct sums

Let `R` be a commutative rig and let `Vect` be the category of `R`-modules isomorphic to some
`Rᵏ`.  The direct sum `M × N` with its two inclusions is a coproduct in `Vect`, the module `R⁰`
is initial, and for every object `X` the functor `X ⊗ -` carries both to a coproduct and to an
initial object: a linear map out of `X ⊗ (M × N)` is the sum of its restrictions along the two
projections.  No additive inverses are used.  Hence `X ⊗ -` preserves finite coproducts: in
`Vect` the tensor product distributes over the direct sum.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace FinFreeSemimoduleCat

variable {R : Type u} [CommSemiring R]

/-- The direct sum of two free modules of finite rank, as an object of `Vect`. -/
def prod (M N : FinFreeSemimoduleCat R) : FinFreeSemimoduleCat R :=
  ⟨SemimoduleCat.of R (M.obj × N.obj), SemimoduleCat.isFinFree_prod M.property N.property⟩

/-- The inclusion of the first summand. -/
def prodInl (M N : FinFreeSemimoduleCat R) : M ⟶ prod M N :=
  ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inl R M.obj N.obj))

/-- The inclusion of the second summand. -/
def prodInr (M N : FinFreeSemimoduleCat R) : N ⟶ prod M N :=
  ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inr R M.obj N.obj))

/-- The direct sum with its two inclusions is a coproduct. -/
def isColimitProdCofan (M N : FinFreeSemimoduleCat R) :
    IsColimit (BinaryCofan.mk (prodInl M N) (prodInr M N)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => ObjectProperty.homMk (SemimoduleCat.ofHom
      (LinearMap.coprod f.hom.hom g.hom.hom)))
    (fun f g => by
      ext1
      exact SemimoduleCat.hom_ext (LinearMap.coprod_inl _ _))
    (fun f g => by
      ext1
      exact SemimoduleCat.hom_ext (LinearMap.coprod_inr _ _))
    (fun {W} f g m h₁ h₂ => by
      subst h₁ h₂
      ext1
      apply SemimoduleCat.hom_ext
      refine LinearMap.ext fun p => ?_
      let F : M.obj × N.obj →ₗ[R] W.obj := m.hom.hom
      change F p = F (p.1, 0) + F (0, p.2)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl)

/-- The product with `X` carries the two inclusions of a direct sum to a coproduct: a linear
map out of `X ⊗ (M × N)` is the sum of its two restrictions. -/
def isColimitWhiskerLeftProdCofan (X M N : FinFreeSemimoduleCat R) :
    IsColimit (BinaryCofan.mk (X ◁ prodInl M N) (X ◁ prodInr M N)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => ObjectProperty.homMk (SemimoduleCat.ofHom
      (f.hom.hom ∘ₗ LinearMap.lTensor X.obj (LinearMap.fst R M.obj N.obj) +
        g.hom.hom ∘ₗ LinearMap.lTensor X.obj (LinearMap.snd R M.obj N.obj))))
    (fun {W} f g => by
      ext1
      apply SemimoduleCat.hom_ext
      refine TensorProduct.ext' fun x a => ?_
      let F : TensorProduct R X.obj M.obj →ₗ[R] W.obj := f.hom.hom
      let G : TensorProduct R X.obj N.obj →ₗ[R] W.obj := g.hom.hom
      change F (x ⊗ₜ[R] a) + G (x ⊗ₜ[R] 0) = F (x ⊗ₜ[R] a)
      rw [TensorProduct.tmul_zero, map_zero, add_zero])
    (fun {W} f g => by
      ext1
      apply SemimoduleCat.hom_ext
      refine TensorProduct.ext' fun x b => ?_
      let F : TensorProduct R X.obj M.obj →ₗ[R] W.obj := f.hom.hom
      let G : TensorProduct R X.obj N.obj →ₗ[R] W.obj := g.hom.hom
      change F (x ⊗ₜ[R] 0) + G (x ⊗ₜ[R] b) = G (x ⊗ₜ[R] b)
      rw [TensorProduct.tmul_zero, map_zero, zero_add])
    (fun {W} f g m h₁ h₂ => by
      subst h₁ h₂
      ext1
      apply SemimoduleCat.hom_ext
      refine TensorProduct.ext' fun x p => ?_
      let F : TensorProduct R X.obj (M.obj × N.obj) →ₗ[R] W.obj := m.hom.hom
      change F (x ⊗ₜ[R] p) = F (x ⊗ₜ[R] (p.1, 0)) + F (x ⊗ₜ[R] (0, p.2))
      rw [← map_add, ← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl)

/-- The module `R⁰`, as an object of `Vect`. -/
def zero : FinFreeSemimoduleCat R :=
  ⟨SemimoduleCat.of R (Fin 0 → R), SemimoduleCat.isFinFree_zero R⟩

/-- The module `R⁰` is initial. -/
def isInitialZero : IsInitial (zero : FinFreeSemimoduleCat R) :=
  IsInitial.ofUniqueHom (fun _ => ObjectProperty.homMk (SemimoduleCat.ofHom 0)) (fun W m => by
    ext1
    apply SemimoduleCat.hom_ext
    refine LinearMap.ext fun (x : Fin 0 → R) => ?_
    let F : (Fin 0 → R) →ₗ[R] W.obj := m.hom.hom
    change F x = 0
    rw [Subsingleton.elim x 0, map_zero])

/-- The product of any object with `R⁰` is initial. -/
def isInitialTensorZero (X : FinFreeSemimoduleCat R) :
    IsInitial (X ⊗ (zero : FinFreeSemimoduleCat R)) :=
  IsInitial.ofUniqueHom (fun _ => ObjectProperty.homMk (SemimoduleCat.ofHom 0)) (fun W m => by
    ext1
    apply SemimoduleCat.hom_ext
    refine TensorProduct.ext' fun x (i : Fin 0 → R) => ?_
    let F : TensorProduct R X.obj (Fin 0 → R) →ₗ[R] W.obj := m.hom.hom
    change F (x ⊗ₜ[R] i) = 0
    rw [Subsingleton.elim i 0, TensorProduct.tmul_zero, map_zero])

/-- In `Vect` over a commutative rig the tensor product with a fixed object on the left
preserves finite coproducts. -/
instance preservesFiniteCoproducts_tensorLeft (X : FinFreeSemimoduleCat R) :
    PreservesFiniteCoproducts (tensorLeft X) := by
  have h₂ : PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft X) :=
    ⟨fun {K} =>
      have : PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) (tensorLeft X) :=
        preservesColimit_of_preserves_colimit_cocone (isColimitProdCofan _ _)
          ((isColimitMapCoconeBinaryCofanEquiv (tensorLeft X) _ _).symm
            (isColimitWhiskerLeftProdCofan X _ _))
      preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have h₀ : PreservesColimit (Functor.empty.{0} _) (tensorLeft X) :=
    preservesColimit_of_preserves_colimit_cocone isInitialZero
      ((isColimitMapCoconeEmptyCoconeEquiv (tensorLeft X) zero).symm (isInitialTensorZero X))
  have h₀' := preservesColimitsOfShape_pempty_of_preservesInitial (tensorLeft X)
  exact ⟨fun n => preservesShape_fin_of_preserves_binary_and_initial (tensorLeft X) n⟩

end FinFreeSemimoduleCat
