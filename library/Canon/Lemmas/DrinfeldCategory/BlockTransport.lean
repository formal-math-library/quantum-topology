import Canon.Lemmas.DrinfeldCategory.BlockTwist
import Canon.Lemmas.Hadic.RMatrixProduct
import Canon.Lemmas.Hadic.TensorSquareMap
import Canon.Lemmas.Hadic.Transport

/-!
# Transport of coproducts and R-matrices along maps glued over the blocks of a Lie algebra

Let `π a` be a block family of endomorphisms of a Lie algebra `g`, and let an algebra `N` over
`k⟦X⟧` receive homomorphisms `j a : M a → N`.  Suppose that homomorphisms `ψ : N → U(g)[[ℏ]]` and
`ψ' a : M a → U(g)[[ℏ]]` are related by `ψ ∘ j a = U(π a) ∘ ψ' a`, where `U(π a)` acts on the
coefficients of series.  Then the structure of `N` carried to `U(g)[[ℏ]]` along `ψ` is computed
from the structures of the `M a` carried along the `ψ' a`, through block products:

* `UniversalEnvelopingAlgebra.tensorSquare_completedTensorMap_of_comp_eq`: an element of
  `M a ⊗̂ M a`, carried along `ψ ∘ j a`, is the image in the block `a` of the element carried
  along `ψ' a`;
* `UniversalEnvelopingAlgebra.tensorSquare_comul_eq_blockProdUnits_conj`: if `ψ' a` carries the
  coproduct of `M a` to `x ↦ F a · Δ₀(x) · (F a)⁻¹`, then `ψ` carries a coproduct of `N` that
  restricts to those of the `M a` to `x ↦ F · Δ₀(x) · F⁻¹` for the block product `F` of the
  `F a`;
* `UniversalEnvelopingAlgebra.tensorSquare_list_prod_eq_blockProdUnits_conj`: if `ψ' a` carries
  an element `R a` to `(F a)₂₁ · exp(ℏ t_a / 2) · (F a)⁻¹`, then `ψ` carries the product of the
  images of the `R a` in `N ⊗̂ N` to `F₂₁ · exp(ℏ t / 2) · F⁻¹`, with `t` the sum of the images
  `(π a ⊗ π a)(t a)`.
-/

open scoped TensorProduct

open PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Single

variable {N M : Type*} [Ring N] [Algebra k⟦X⟧ N] [Ring M] [Algebra k⟦X⟧ M]

/-- Let `ψ : N → U(g)[[ℏ]]`, `j : M → N` and `ψ' : M → U(g)[[ℏ]]` be homomorphisms with
`ψ ∘ j = U(φ) ∘ ψ'` for an endomorphism `φ` of `g`.  An element of `M ⊗̂ M` carried to
`(U(g) ⊗ U(g))[[ℏ]]` along `ψ ∘ j` is the image under `φ` of the element carried along `ψ'`. -/
theorem tensorSquare_completedTensorMap_of_comp_eq (φ : g →ₗ⁅k⁆ g) (j : M →ₐ[k⟦X⟧] N)
    (ψ : N →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (ψ' : M →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (hψ : ∀ x, ψ (j x) = Hadic.FormalSeries.map (lift k ((ι k).comp φ)) (ψ' x))
    (z : Hadic.completedTensor k M M) :
    Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ ψ (Hadic.completedTensorMap k j j z)) =
      Hadic.FormalSeries.map (mapOn k (Fin 2) φ)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ' ψ' z)) := by
  have e : ψ.comp j = (Hadic.FormalSeries.map (lift k ((ι k).comp φ))).comp ψ' :=
    AlgHom.ext hψ
  rw [Hadic.completedTensorMap_completedTensorMap_eq k e e z]
  exact Hadic.FormalSeries.tensorSquare_completedTensorMap_map _ (mapOn k (Fin 2) φ)
    (fun i a => mapOn_single k (Fin 2) φ i a) _

end Single

section Block

variable {A : Type*} [Fintype A] [DecidableEq A] {π : A → g →ₗ⁅k⁆ g}
  {N : Type*} [Ring N] [Algebra k⟦X⟧ N] {M : A → Type*} [∀ a, Ring (M a)]
  [∀ a, Algebra k⟦X⟧ (M a)]

/-- **The coproduct carried along a map glued over the blocks.**  Let `ψ : N → U(g)[[ℏ]]` and
`ψ' a : M a → U(g)[[ℏ]]` be homomorphisms with `ψ ∘ j a = U(π a) ∘ ψ' a` for homomorphisms
`j a : M a → N` that are compatible with coproducts `Δ` of `N` and `Δ a` of `M a` and whose
images generate `N`, in the sense that two homomorphisms from `N` to `(U(g) ⊗ U(g))[[ℏ]]` that
agree on them are equal.  If every `ψ' a` carries `Δ a` to `x ↦ F a · Δ₀(x) · (F a)⁻¹`, then
`ψ` carries `Δ` to `x ↦ F · Δ₀(x) · F⁻¹`, where `F` is the block product of the `F a`. -/
theorem tensorSquare_comul_eq_blockProdUnits_conj (hπ : LieAlgebra.IsBlockFamily π)
    (ΔN : N →ₐ[k⟦X⟧] Hadic.completedTensor k N N)
    (Δ : ∀ a, M a →ₐ[k⟦X⟧] Hadic.completedTensor k (M a) (M a)) (j : ∀ a, M a →ₐ[k⟦X⟧] N)
    (hΔ : ∀ a x, ΔN (j a x) = Hadic.completedTensorMap k (j a) (j a) (Δ a x))
    (hext : ∀ f₁ f₂ : N →ₐ[k⟦X⟧]
        Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      (∀ a x, f₁ (j a x) = f₂ (j a x)) → f₁ = f₂)
    (ψ : N →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (ψ' : ∀ a, M a →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (hψ : ∀ a x, ψ (j a x) = Hadic.FormalSeries.map (lift k ((ι k).comp (π a))) (ψ' a x))
    (F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ a x, Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k (ψ' a) (ψ' a) (Δ a x))) =
      (F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries (ψ' a x)) *
        (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (x : N) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ ψ (ΔN x))) =
      ((blockProdUnits hπ 2 F :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries (ψ x)) *
        (((blockProdUnits hπ 2 F)⁻¹ :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  -- conjugation by the block product, as a unit of the algebra of formal series
  let u : (Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
    Units.map ((Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).symm : _ →* _)
      (blockProdUnits hπ 2 F)
  have key : (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).comp
        ((Hadic.completedTensorMap k ψ ψ).comp ΔN) =
      (Hadic.unitConj u).comp ((Hadic.FormalSeries.map (comul k g)).comp ψ) := by
    refine hext _ _ fun a y => ?_
    apply Hadic.FormalSeries.toPowerSeries.injective
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hΔ,
      tensorSquare_completedTensorMap_of_comp_eq (π a) (j a) ψ (ψ' a) (hψ a),
      Hadic.FormalSeries.toPowerSeries_map, hF, ← blockProdUnits_mul_map_comul_mul_inv hπ F a,
      AlgHom.comp_apply, AlgHom.comp_apply, Hadic.unitConj_apply, hψ, map_mul, map_mul,
      Hadic.FormalSeries.toPowerSeries_map, Hadic.FormalSeries.toPowerSeries_map]
    rfl
  have h := congrArg Hadic.FormalSeries.toPowerSeries (AlgHom.congr_fun key x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    Hadic.unitConj_apply, map_mul, map_mul, Hadic.FormalSeries.toPowerSeries_map] at h
  exact h

/-- **The R-matrix carried along a map glued over the blocks.**  Let `ψ : N → U(g)[[ℏ]]` and
`ψ' a : M a → U(g)[[ℏ]]` be homomorphisms with `ψ ∘ j a = U(π a) ∘ ψ' a` for homomorphisms
`j a : M a → N`.  If every `ψ' a` carries an element `R a` of `M a ⊗̂ M a` to
`(F a)₂₁ · exp(ℏ t_a / 2) · (F a)⁻¹`, then `ψ` carries the product of the elements
`(j a ⊗̂ j a)(R a)`, over a list without duplicates of all the `a`, to
`F₂₁ · exp(ℏ t / 2) · F⁻¹`, where `F` is the block product of the `F a` and `t` is the sum of
the images `(π a ⊗ π a)(t a)`. -/
theorem tensorSquare_list_prod_eq_blockProdUnits_conj [Algebra ℚ k]
    (hπ : LieAlgebra.IsBlockFamily π) (j : ∀ a, M a →ₐ[k⟦X⟧] N)
    (ψ : N →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (ψ' : ∀ a, M a →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (hψ : ∀ a x, ψ (j a x) = Hadic.FormalSeries.map (lift k ((ι k).comp (π a))) (ψ' a x))
    (F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (t : A → g ⊗[k] g) (R : ∀ a, Hadic.completedTensor k (M a) (M a))
    (hR : ∀ a, Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k (ψ' a) (ψ' a) (R a))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g (t a) *
        (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (l : List A) (hl : l.Nodup) (hl' : ∀ a, a ∈ l) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ ψ
            (l.map fun a => Hadic.completedTensorMap k (j a) (j a) (R a)).prod)) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          ((blockProdUnits hπ 2 F :
            (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g (∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a)) *
        (((blockProdUnits hπ 2 F)⁻¹ :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have hfac : ∀ a, Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ ψ (Hadic.completedTensorMap k (j a) (j a) (R a)))) =
      PowerSeries.map (mapOn k (Fin 2) (π a)).toRingHom
        (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            (F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          expHalf k g (t a) *
          (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := fun a => by
    rw [tensorSquare_completedTensorMap_of_comp_eq (π a) (j a) ψ (ψ' a) (hψ a),
      Hadic.FormalSeries.toPowerSeries_map, hR]
  have huniv : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (hl' a)
  rw [map_swap_blockProdUnits_mul_expHalf_mul_inv, blockProd_apply,
    Hadic.map_list_map_prod (Hadic.completedTensorMap k ψ ψ),
    Hadic.map_list_map_prod (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)),
    Hadic.map_list_map_prod (Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
    List.map_congr_left fun a _ => hfac a]
  have hcomm : (l.toFinset : Set A).Pairwise (Function.onFun Commute fun a =>
      PowerSeries.map (mapOn k (Fin 2) (π a)).toRingHom
        (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            (F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          expHalf k g (t a) *
          (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))) :=
    fun a _ b _ hab => map_mapOn_commute_map_mapOn k (Fin 2) (hπ.lie_eq_zero a b hab) _ _
  exact (Finset.noncommProd_toFinset l _ hcomm hl).symm.trans
    (Finset.noncommProd_congr huniv (fun _ _ => rfl) hcomm)

end Block

end UniversalEnvelopingAlgebra
