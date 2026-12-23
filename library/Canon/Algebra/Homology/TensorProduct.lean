import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Koszul signs for graded objects and chain complexes

Let `x` have degree `p` and `y` have degree `q`, with degrees in `ℤ`. The tensor product of two
chain complexes has differential `d (x ⊗ y) = dx ⊗ y + (-1) ^ p • x ⊗ dy`, and the exchange of
factors, for complexes as for graded objects, takes `x ⊗ y` to `(-1) ^ (p * q) • y ⊗ x` (Weibel,
*An introduction to homological algebra*, 1.2.5 and 2.7.1). Mathlib builds total complexes of
bicomplexes from a choice of signs. Here that choice is made for `ComplexShape.down ℤ`, and we
derive the signed symmetries, the tensor product and Hom complexes with a complex of abelian
groups, and the cellular chain complex of an interval.

## Main definitions

* `CategoryTheory.GradedObject.Monoidal.koszulBraiding`: exchange of factors, with its sign, for
  graded objects.
* `ChainComplex.koszulBraiding`: the same for chain complexes of modules.
* `ChainComplex.tensorInt`, `ChainComplex.homInt`: the complexes `M ⊗_ℤ A` and `Hom_ℤ(A, M)`.
* `ChainComplex.interval`: the cellular complex `ℤ ⟶ ℤ²` of an interval.
-/

universe u

open CategoryTheory
open Limits MonoidalCategory

open scoped TensorProduct

namespace CategoryTheory

/-- Abelian groups graded by `ℤ`, where an abelian group is taken to be a `ℤ`-module. -/
abbrev GradedAddCommGrp : Type 1 := GradedObject ℤ (ModuleCat.{0} ℤ)

namespace GradedObject.Monoidal

variable {D : Type*} [Category D]
  [MonoidalCategory D] [Preadditive D]

variable {V W : GradedObject ℤ D}
  [HasTensor V W] [HasTensor W V]

/-- The map `V ⊗ W ⟶ W ⊗ V` of graded objects assembled from maps `V p ⊗ W q ⟶ W q ⊗ V p`, each
multiplied by the sign `(-1) ^ (p * q)`. -/
noncomputable def signedSwap
    (s : ∀ p q, V p ⊗ W q ⟶ W q ⊗ V p) : tensorObj V W ⟶ tensorObj W V :=
  fun _ => tensorObjDesc fun p q hpq =>
    (p * q).negOnePow • (s p q ≫ ιTensorObj W V q p _ ((add_comm q p).trans hpq))

lemma signedSwap_comp_signedSwap
    (s : ∀ p q, V p ⊗ W q ⟶ W q ⊗ V p) (t : ∀ q p, W q ⊗ V p ⟶ V p ⊗ W q)
    (hst : ∀ p q, s p q ≫ t q p = 𝟙 _) :
    signedSwap s ≫ signedSwap t = 𝟙 (tensorObj V W) := by
  refine funext fun _ => tensorObj_ext _ _ fun p q _ => ?_
  simp [signedSwap, smul_smul, mul_comm q p, reassoc_of% hst p q]

/-- The symmetry `A ⊗ B ≅ B ⊗ A` of graded objects with the Koszul sign: in bidegree `(p, q)` it
is `(-1) ^ (p * q)` times the braiding of the underlying category. -/
noncomputable def koszulBraiding
    [BraidedCategory D] (A B : GradedObject ℤ D)
    [HasTensor A B] [HasTensor B A] :
    tensorObj A B ≅ tensorObj B A where
  hom := signedSwap fun p q => (β_ (A p) (B q)).hom
  inv := signedSwap fun q p => (β_ (A p) (B q)).inv
  hom_inv_id := signedSwap_comp_signedSwap _ _ fun p q => (β_ (A p) (B q)).hom_inv_id
  inv_hom_id := signedSwap_comp_signedSwap _ _ fun q p => (β_ (A p) (B q)).inv_hom_id

end GradedObject.Monoidal

end CategoryTheory

namespace ComplexShape

/-- The signs of a tensor product of chain complexes: when the first factor has degree `p`, the
differential of the second is multiplied by `(-1) ^ p`. -/
instance tensorSignsDownInt :
    (ComplexShape.down ℤ).TensorSigns where
  ε' := .mk' Int.negOnePow Int.negOnePow_add
  rel_add a b c hab := by
    have hab' : b + 1 = a := hab
    change b + c + 1 = a + c
    rw [← hab', add_right_comm]
  add_rel a b c hab := by
    have hab' : b + 1 = a := hab
    change c + b + 1 = c + a
    rw [← hab', add_assoc]
  ε'_succ a b hab := by
    obtain rfl : b + 1 = a := hab
    have sign : b.negOnePow = -(b + 1).negOnePow := by
      rw [b.negOnePow_succ, neg_neg]
    exact sign

/-- The sign `(-1) ^ (p * q)` in bidegree `(p, q)` makes the exchange of the two factors
compatible with the differentials of the tensor products of chain complexes. -/
instance totalComplexShapeSymmetryDownInt : TotalComplexShapeSymmetry
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  symm a b := add_comm b a
  σ a b := (a * b).negOnePow
  σ_ε₁ {a a'} haa b := by
    obtain rfl : a' + 1 = a := haa
    have sign : ((a' + 1) * b).negOnePow * 1 = b.negOnePow * (a' * b).negOnePow :=
      calc ((a' + 1) * b).negOnePow * 1
          = (a' * b + b).negOnePow := by rw [mul_one, add_one_mul]
        _ = (a' * b).negOnePow * b.negOnePow := Int.negOnePow_add _ _
        _ = b.negOnePow * (a' * b).negOnePow := mul_comm _ _
    exact sign
  σ_ε₂ a {b b'} hbb := by
    obtain rfl : b' + 1 = b := hbb
    have sign : (a * (b' + 1)).negOnePow * a.negOnePow = 1 * (a * b').negOnePow :=
      calc (a * (b' + 1)).negOnePow * a.negOnePow
          = (a * b').negOnePow * (a.negOnePow * a.negOnePow) := by
            rw [mul_add_one, Int.negOnePow_add, mul_assoc]
        _ = 1 * (a * b').negOnePow := by
            rw [Int.units_mul_self, mul_one, one_mul]
    exact sign

end ComplexShape

namespace ChainComplex

section Braiding

variable {S : Type u} [CommRing S]

/-- The braidings `K_p ⊗ L_q ≅ L_q ⊗ K_p` of modules, taken together as an isomorphism of
bicomplexes. No sign enters at this stage. -/
noncomputable def tensorBicomplexBraiding (K L : ChainComplex (ModuleCat.{u} S) ℤ) :
    (((curriedTensor (ModuleCat.{u} S)).mapBifunctorHomologicalComplex
        _ _).obj K).obj L ≅
      (((curriedTensor (ModuleCat.{u} S)).flip.mapBifunctorHomologicalComplex (ComplexShape.down ℤ)
        (ComplexShape.down ℤ)).obj K).obj L :=
  HomologicalComplex.Hom.isoOfComponents (fun p =>
      HomologicalComplex.Hom.isoOfComponents (fun q => β_ (K.X p) (L.X q)) fun q q' _ =>
        (BraidedCategory.braiding_naturality_right (K.X p) (L.d q q')).symm)
    fun p p' _ => by
      ext q : 1
      exact (BraidedCategory.braiding_naturality_left (K.d p p') (L.X q)).symm

/-- For chain complexes of modules over a commutative ring, the symmetry `K ⊗ L ≅ L ⊗ K` with the
Koszul sign. -/
noncomputable def koszulBraiding (K L : ChainComplex (ModuleCat.{u} S) ℤ) :
    HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K :=
  HomologicalComplex₂.total.mapIso
      (tensorBicomplexBraiding K L) (ComplexShape.down ℤ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso L K
      (curriedTensor (ModuleCat.{u} S)) (ComplexShape.down ℤ)

end Braiding

section Integral

open TensorProduct

variable (S : Type u) [Ring S]

/-- The tensor product `N ⊗_ℤ G` of an `S`-module and an abelian group, as a functor of both.
The ring `S` acts through `N`. -/
@[simps]
noncomputable def tensorIntBifunctor :
    ModuleCat.{u} S ⥤ ModuleCat.{u} ℤ ⥤ ModuleCat.{u} S where
  obj N :=
    { obj := fun G => ModuleCat.of S (N ⊗[ℤ] G)
      map := fun g => ModuleCat.ofHom (AlgebraTensorModule.lTensor S N g.hom)
      map_id := fun _ => by
        ext : 1
        simp
      map_comp := fun _ _ => by
        ext : 1
        refine AlgebraTensorModule.ext (fun _ _ => rfl) }
  map h :=
    { app := fun _ => ModuleCat.ofHom (AlgebraTensorModule.map h.hom LinearMap.id)
      naturality := fun _ _ _ => by
        ext : 1
        refine AlgebraTensorModule.ext (fun _ _ => rfl) }
  map_id _ := by
    ext : 3
    simp
  map_comp _ _ := by
    ext : 3
    refine AlgebraTensorModule.ext (fun _ _ => rfl)

instance : Functor.PreservesZeroMorphisms (tensorIntBifunctor S) where
  map_zero _ _ := by
    ext : 3
    refine AlgebraTensorModule.ext (fun _ _ => zero_tmul _ _)

instance (N : ModuleCat.{u} S) :
    Functor.PreservesZeroMorphisms ((tensorIntBifunctor S).obj N) where
  map_zero _ _ := by
    ext : 1
    refine AlgebraTensorModule.ext (fun _ _ => tmul_zero _ _)

variable {S}

/-- For a complex `M` of `S`-modules and a complex `A` of abelian groups, the complex of
`S`-modules `M ⊗_ℤ A`. -/
noncomputable def tensorInt
    (M : ChainComplex (ModuleCat.{u} S) ℤ) (A : ChainComplex (ModuleCat.{u} ℤ) ℤ) :
    ChainComplex (ModuleCat.{u} S) ℤ :=
  HomologicalComplex.mapBifunctor M A
    (tensorIntBifunctor S) (ComplexShape.down ℤ)

variable (A : ChainComplex (ModuleCat.{u} ℤ) ℤ)
variable (M : ChainComplex (ModuleCat.{u} S) ℤ)

/-- The elements of degree `m` in `Hom_ℤ(A, M)`: an additive map `A_p →+ M_q` for every pair
`(p, q)` with `p + m = q`. -/
abbrev homIntX (m : ℤ) : Type u :=
  ∀ pq : {pq : ℤ × ℤ // pq.1 + m = pq.2}, A.X pq.1.1 →+ M.X pq.1.2

/-- The differential of `Hom_ℤ(A, M)` out of degree `m + 1`, which takes `g` to
`d ∘ g - (-1) ^ (m + 1) • (g ∘ d)`. -/
noncomputable def homIntD (m : ℤ) :
    homIntX A M (m + 1) →ₗ[S] homIntX A M m where
  toFun g pq :=
    (M.d (pq.1.2 + 1) pq.1.2).hom.toAddMonoidHom.comp
        (g ⟨(pq.1.1, pq.1.2 + 1), by have := pq.2; omega⟩) -
      ((m + 1).negOnePow : ℤ) • (g ⟨(pq.1.1 - 1, pq.1.2), by have := pq.2; omega⟩).comp
        (A.d pq.1.1 (pq.1.1 - 1)).hom.toAddMonoidHom
  map_add' g g' := by
    ext pq z
    simp only [Pi.add_apply, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      map_add, smul_add, add_sub_add_comm]
  map_smul' s g := by
    ext pq z
    simp only [Pi.smul_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      map_smul, RingHom.id_apply, smul_sub, smul_comm s]

/-- The complex of `S`-modules `Hom_ℤ(A, M)`, with terms `homIntX` and differentials `homIntD`. -/
noncomputable def homInt :
    ChainComplex (ModuleCat.{u} S) ℤ :=
  ChainComplex.of
    (fun k => ModuleCat.of S (homIntX A M k))
    (fun k => ModuleCat.ofHom (homIntD A M k))
    fun _ => by
      ext g ⟨⟨a, b⟩, hab⟩ z
      have ddM : ∀ i j (y : M.X i), (M.d j b).hom ((M.d i j).hom y) = 0 := fun i j y => by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
        rfl
      have ddA : ∀ i j (y : A.X a), (A.d i j).hom ((A.d a i).hom y) = 0 := fun i j y => by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
        rfl
      simp [homIntD, Int.negOnePow_succ, ddM, ddA]
      rfl

end Integral

/-- The cellular chain complex of an interval. Degree `0` is `ℤ²`, with one generator for each end
point, degree `1` is `ℤ`, generated by the edge, and the boundary of the edge is the first end
point minus the second. -/
noncomputable def interval :
    ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  HomologicalComplex.double
    (X₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) (X₁ := ModuleCat.of ℤ (ULift.{u} (Fin 2 → ℤ)))
    (ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.pi ![LinearMap.id, -LinearMap.id] ∘ₗ
        ULift.moduleEquiv.toLinearMap))
    (show ComplexShape.Rel (ComplexShape.down ℤ) 1 0 from zero_add 1)

end ChainComplex
