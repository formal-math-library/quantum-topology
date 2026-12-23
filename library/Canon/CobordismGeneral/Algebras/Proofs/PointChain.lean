import Canon.CobordismGeneral.Algebras.Proofs.Small
import Canon.CobordismGeneral.Algebras.Proofs.Vertex

/-!
# The chains of an algebra

An algebra of countable dimension is isomorphic to one carried by a subspace of `ℕ →₀ k`, so it
gives a chain all of whose carriers are that subspace and all of whose compositions are the
multiplication.  With no steps this is the object of the algebra; the maps between two chains
with no steps are the isomorphisms of their algebras.

## Main definitions and results

* `CobordismGeneral.Algebras.constChain A hA p`: the constant chain of `p` steps at `A`.
* `CobordismGeneral.Algebras.constChainEquiv`: its algebra at every vertex is `A`.
* `CobordismGeneral.Algebras.pointIso`: an isomorphism of algebras gives one of the chains with
  no steps.
-/

open CategoryTheory Simplicial Opposite Morita
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

section Const

variable (A : Alg2.{0} k) (hA : Module.rank k A.carrier ≤ ℵ₀)

/-- The multiplication of an algebra, moved to its carrier inside `ℕ →₀ k`. -/
def carrierMul :
    carrierOf k A.carrier hA →ₗ[k] carrierOf k A.carrier hA →ₗ[k] carrierOf k A.carrier hA :=
  ((LinearMap.mul k A.carrier).compl₁₂ (carrierEquiv k A.carrier hA).symm.toLinearMap
    (carrierEquiv k A.carrier hA).symm.toLinearMap).compr₂
      (carrierEquiv k A.carrier hA).toLinearMap

/-- The moved multiplication. -/
theorem carrierMul_apply (x y : carrierOf k A.carrier hA) :
    carrierMul A hA x y = carrierEquiv k A.carrier hA
      ((carrierEquiv k A.carrier hA).symm x * (carrierEquiv k A.carrier hA).symm y) :=
  rfl

/-- The moved unit is neutral on the left. -/
theorem carrierMul_one_left (x : carrierOf k A.carrier hA) :
    carrierMul A hA (carrierEquiv k A.carrier hA 1) x = x := by
  simp [carrierMul_apply]

/-- The moved unit is neutral on the right. -/
theorem carrierMul_one_right (x : carrierOf k A.carrier hA) :
    carrierMul A hA x (carrierEquiv k A.carrier hA 1) = x := by
  simp [carrierMul_apply]

/-- The moved multiplication is associative. -/
theorem carrierMul_assoc (x y z : carrierOf k A.carrier hA) :
    carrierMul A hA (carrierMul A hA x y) z = carrierMul A hA x (carrierMul A hA y z) := by
  simp [carrierMul_apply, mul_assoc]

/-- The moved multiplication presents the tensor product of the algebra with itself over
itself. -/
theorem isBalanced_carrierMul :
    IsBalanced (k := k) (M := carrierOf k A.carrier hA) (A := carrierOf k A.carrier hA)
      (N := carrierOf k A.carrier hA) (L := carrierOf k A.carrier hA)
      (carrierMul A hA) (carrierMul A hA) (carrierMul A hA) :=
  isBalanced_of_left_unit (k := k) (A := carrierOf k A.carrier hA)
    (N := carrierOf k A.carrier hA)
    (carrierMul A hA) (carrierMul A hA) (carrierEquiv k A.carrier hA 1)
    (carrierMul_one_left A hA) (carrierMul_one_left A hA) (carrierMul_assoc A hA)

/-- The chain of `p` steps constant at an algebra of countable dimension. -/
def constChain (p : ℕ) : Chain k p where
  car _ _ _ := carrierOf k A.carrier hA
  one _ := carrierEquiv k A.carrier hA 1
  comp _ _ := carrierMul A hA
  one_comp _ := carrierMul_one_left A hA
  comp_one _ := carrierMul_one_right A hA
  assoc _ _ _ := carrierMul_assoc A hA
  balanced _ _ := isBalanced_carrierMul A hA

/-- The algebra at a vertex of the constant chain at `A` is isomorphic to `A`. -/
def constChainEquiv {p : ℕ} (i : Fin (p + 1)) :
    A.carrier ≃ₐ[k] ((constChain A hA p).vertexAlg i).carrier :=
  AlgEquiv.ofLinearEquiv (carrierEquiv k A.carrier hA) rfl fun a b => by
    refine Eq.trans ?_ (carrierMul_apply A hA (carrierEquiv k A.carrier hA a)
      (carrierEquiv k A.carrier hA b)).symm
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl

end Const

/-- The algebra at a vertex of a chain has countable dimension. -/
theorem Chain.rank_vertexAlg_le {p : ℕ} (C : Chain k p) (i : Fin (p + 1)) :
    Module.rank k (C.vertexAlg i).carrier ≤ ℵ₀ :=
  rank_le_aleph0_of_linearEquiv (rank_carrier_le (C.car i i le_rfl))
    { toFun := fun x => (x : (C.vertexAlg i).carrier)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A map of chains with no steps given by an isomorphism of their algebras. -/
def pointHom {C D : Chain k 0} (e : (C.vertexAlg 0).carrier ≃ₐ[k] (D.vertexAlg 0).carrier) :
    C ⟶ D where
  app {i j} hij := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact
      { toFun := fun x => e x
        map_add' := fun x y => map_add e x y
        map_smul' := fun c x => map_smul e c x }
  map_one i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact map_one e
  map_comp {i j l} hij hjl x y := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    exact e.map_mul' x y
  bijective i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact e.bijective

/-- Two maps of chains with no steps that agree on the algebra are equal. -/
theorem point_hom_ext {C D : Chain k 0} {f g : C ⟶ D}
    (h : ∀ x, Chain.Hom.app f (le_refl (0 : Fin 1)) x = Chain.Hom.app g (le_refl (0 : Fin 1)) x) :
    f = g :=
  Chain.hom_ext fun i j _ x => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact h x

/-- An isomorphism of algebras gives an isomorphism of the chains with no steps. -/
def pointIso {C D : Chain k 0} (e : (C.vertexAlg 0).carrier ≃ₐ[k] (D.vertexAlg 0).carrier) :
    C ≅ D where
  hom := pointHom e
  inv := pointHom e.symm
  hom_inv_id := point_hom_ext fun x => e.symm_apply_apply x
  inv_hom_id := point_hom_ext fun x => e.apply_symm_apply x

end CobordismGeneral.Algebras
