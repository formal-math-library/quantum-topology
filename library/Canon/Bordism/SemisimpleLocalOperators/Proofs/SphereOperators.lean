/-
The sphere algebra acts on the spaces of the closed manifolds with a band.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.TubeProduct
import Canon.Bordism.SemisimpleLocalOperators.Proofs.TubeTrace
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra
import Mathlib.LinearAlgebra.Trace

/-!
# The operators of the sphere algebra

Let `K` be a closed oriented `3`-manifold with a band `ℝ × S² → K`.  The product of `K` with an
interval without a tube around a sphere of the band is a bordism from `S² × S¹` to
`K ⊔ K.reverse`, so every vector of the space of `S² × S¹` gives an endomorphism of the space of
`K`.

## Main results

* `RefinedNotions.exists_tubeOperator`: the product of the sphere algebra goes to the composition, and
  the exterior of the tube in `K × S¹` gives the trace.
-/

open Set Function BordismB Module HandleCalculus.RoundAlgebra CategoryTheory MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

universe u

namespace RefinedNotions

section Algebra

variable {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k)) {K K' Y : ClosedOrientedManifold 3}
  (ev : K' ⊗ K ⟶ 𝟙_ (ClosedOrientedManifold 3))

/-- The pairing of a morphism `K' ⊔ K → ∅` in a theory. -/
def pairing : Z.obj K' →ₗ[k] Module.Dual k (Z.obj K) :=
  (TensorProduct.mk k (Z.obj K') (Z.obj K)).compr₂
    ((η Z.toFunctor).hom ∘ₗ (Z.map ev).hom ∘ₗ (μ Z.toFunctor K' K).hom)

/-- The pairing as a value of the theory. -/
theorem ε_pairing (b : Z.obj K') (c : Z.obj K) :
    (ε Z.toFunctor).hom (pairing Z ev b c) =
      (Z.map ev).hom ((μ Z.toFunctor K' K).hom (b ⊗ₜ[k] c)) :=
  congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold 3)) ⟶ _ => φ.hom
    ((Z.map ev).hom ((μ Z.toFunctor K' K).hom (b ⊗ₜ[k] c)))) (Functor.Monoidal.η_ε Z.toFunctor)

/-- The endomorphism of the space of `K` which a vector of the space of `K ⊔ K'` gives by the
pairing. -/
def operator : Z.obj (K ⊗ K') →ₗ[k] Module.End k (Z.obj K) :=
  dualTensorHom k (Z.obj K) (Z.obj K) ∘ₗ LinearMap.rTensor (Z.obj K) (pairing Z ev) ∘ₗ
    (δ Z.toFunctor K' K).hom ∘ₗ (Z.map (β_ K K').hom).hom

/-- The endomorphism of a product. -/
theorem operator_μ (a : Z.obj K) (b : Z.obj K') :
    operator Z ev ((μ Z.toFunctor K K').hom (a ⊗ₜ[k] b)) =
      dualTensorHom k (Z.obj K) (Z.obj K) (pairing Z ev b ⊗ₜ[k] a) := by
  have h : (δ Z.toFunctor K' K).hom ((μ Z.toFunctor K' K).hom (b ⊗ₜ[k] a)) = b ⊗ₜ[k] a :=
    congrArg (fun φ : Z.obj K' ⊗ Z.obj K ⟶ Z.obj K' ⊗ Z.obj K => φ.hom (b ⊗ₜ[k] a))
      (Functor.Monoidal.μ_δ Z.toFunctor K' K)
  simp only [operator, LinearMap.comp_apply, TQFT.map_braiding_μ_apply, h, LinearMap.rTensor_tmul]

/-- Every vector of a disjoint union is a sum of products. -/
theorem induction_μ {p : Z.obj (K ⊗ K') → Prop} (x : Z.obj (K ⊗ K')) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (tmul : ∀ a b, p ((μ Z.toFunctor K K').hom (a ⊗ₜ[k] b))) : p x := by
  have h : (μ Z.toFunctor K K').hom ((δ Z.toFunctor K K').hom x) = x :=
    congrArg (fun φ : Z.obj (K ⊗ K') ⟶ Z.obj (K ⊗ K') => φ.hom x)
      (Functor.Monoidal.δ_μ Z.toFunctor K K')
  rw [← h]
  generalize (δ Z.toFunctor K K').hom x = t
  induction t using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul a b => exact tmul a b
  | add s t hs ht =>
    rw [map_add]
    exact add _ _ hs ht

/-- The trace of the endomorphism is the value of the pairing. -/
theorem ε_trace_operator (x : Z.obj (K ⊗ K')) :
    (ε Z.toFunctor).hom (LinearMap.trace k _ (operator Z ev x)) =
      (Z.map ((β_ K K').hom ≫ ev)).hom x := by
  have : Module.Finite k (Z.obj K) := TQFT.finite_obj Z K
  refine induction_μ Z (p := fun x => (ε Z.toFunctor).hom (LinearMap.trace k _ (operator Z ev x)) =
      (Z.map ((β_ K K').hom ≫ ev)).hom x) x (by simp only [map_zero])
    (fun x y hx hy => by simp only [map_add, hx, hy]) fun a b => ?_
  rw [operator_μ, LinearMap.trace_eq_contract_apply, contractLeft_apply, map_comp_apply,
    TQFT.map_braiding_μ_apply, ε_pairing]

/-- The morphism which pairs the second part of the first pair with the first part of the second
pair. -/
abbrev joining : (K ⊗ K') ⊗ (K ⊗ K') ⟶ K ⊗ K' :=
  (α_ (K ⊗ K') K K').inv ≫ ((α_ K K' K).hom ≫ K ◁ ev ≫ (ρ_ K).hom) ▷ K'

/-- Joining two pairs composes the endomorphisms. -/
theorem operator_joining (x y : Z.obj (K ⊗ K')) :
    operator Z ev ((Z.map (joining ev)).hom
      ((μ Z.toFunctor (K ⊗ K') (K ⊗ K')).hom (x ⊗ₜ[k] y))) = operator Z ev x * operator Z ev y := by
  refine induction_μ Z (p := fun x => operator Z ev ((Z.map (joining ev)).hom
      ((μ Z.toFunctor (K ⊗ K') (K ⊗ K')).hom (x ⊗ₜ[k] y))) = operator Z ev x * operator Z ev y) x
    (by simp only [map_zero, TensorProduct.zero_tmul, zero_mul])
    (fun x y hx hy => by simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy])
      fun a b => ?_
  refine induction_μ Z (p := fun y => operator Z ev ((Z.map (joining ev)).hom
      ((μ Z.toFunctor (K ⊗ K') (K ⊗ K')).hom
        ((μ Z.toFunctor K K').hom (a ⊗ₜ[k] b) ⊗ₜ[k] y))) =
          operator Z ev ((μ Z.toFunctor K K').hom (a ⊗ₜ[k] b)) * operator Z ev y) y
    (by simp only [map_zero, TensorProduct.tmul_zero, mul_zero])
    (fun x y hx hy => by simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy])
      fun c d => ?_
  rw [map_comp_apply, map_inv_apply Z (α_ (K ⊗ K') K K') (TQFT.map_associator_μ_apply Z _ c d),
    map_whiskerRight_pair, map_comp_apply, map_comp_apply, TQFT.map_associator_μ_apply,
    TQFT.map_whiskerLeft_μ_apply, ← ε_pairing, TQFT.map_rightUnitor_μ_apply, operator_μ,
    operator_μ, operator_μ]
  ext w
  simp [dualTensorHom_apply, smul_smul, mul_comm]

/-- A morphism which turns a product into a pair of joined pairs gives a multiplicative family of
endomorphisms. -/
theorem operator_product {p : Y ⊗ Y ⟶ Y} {t : Y ⟶ K ⊗ K'} (h : p ≫ t = (t ⊗ₘ t) ≫ joining ev)
    (x y : Z.obj Y) :
    operator Z ev ((Z.map t).hom (product Z p x y)) =
      operator Z ev ((Z.map t).hom x) * operator Z ev ((Z.map t).hom y) := by
  rw [← operator_joining, ← TQFT.map_tensorHom_μ_apply, ← map_comp_apply, ← h, map_comp_apply]
  rfl

/-- The class of the bordism which joins two pairs. -/
theorem mk_joinPairs (K : ClosedOrientedManifold 3) :
    (Hom.mk (joinPairs K) : (K ⊗ K.reverse) ⊗ (K ⊗ K.reverse) ⟶ K ⊗ K.reverse) =
      joining (Hom.mk (cylinder K).bendOut : K.reverse ⊗ K ⟶ 𝟙_ (ClosedOrientedManifold 3)) := by
  have h₁ : (α_ K K.reverse K).hom ▷ K.reverse = Hom.ofDiffeo _ _ :=
    Hom.ofDiffeo_tensor_ofDiffeo _ _ _ (preserves_refl K.reverse)
  have h₂ : (ρ_ K).hom ▷ K.reverse = Hom.ofDiffeo _ _ :=
    Hom.ofDiffeo_tensor_ofDiffeo _ _ _ (preserves_refl K.reverse)
  rw [joining, comp_whiskerRight, comp_whiskerRight,
    ← Category.assoc ((α_ K K.reverse K).hom ▷ K.reverse), ← Category.assoc, h₁, h₂]
  exact (Hom.mk_comp_ofDiffeo _ _ _).symm.trans (congrArg (fun t => Hom.comp t _)
    ((Hom.ofDiffeo_comp_mk _ _ _).symm.trans (congrArg (Hom.comp _)
      (Hom.ofDiffeo_comp_mk _ _ _).symm)))

end Algebra

open scoped Manifold ContDiff

/-- **The sphere algebra acts on the space of a closed manifold with a band**, and the exterior of
the tube gives the trace. -/
theorem exists_tubeOperator {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k))
    {Y K : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι)
    {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier} (hβ : IsSphereBand K β) :
    ∃ T : Z.obj Y →ₗ[k] Module.End k (Z.obj K),
      (∀ x y, T (product Z (Hom.mk P : Y ⊗ Y ⟶ Y) x y) = T x * T y) ∧
      ∀ (C : BordismB Y (ClosedOrientedManifold.empty 3)) (κ : C.carrier → K.carrier × Circle),
        IsTubeExterior β C e κ → ∀ v,
        (Z.map (Hom.mk C : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom v =
          (ε Z.toFunctor).hom (LinearMap.trace k _ (T v)) := by
  obtain ⟨T, hT⟩ := exists_forall_isTubeStrip hβ he
  obtain ⟨U, hU, hUr⟩ := exists_comp_pants hβ (realises_sphereTimesPants he hP) hT
  obtain ⟨U', hU', hUr'⟩ := exists_comp_joinPairs hT
  refine ⟨operator Z (Hom.mk (cylinder K).bendOut :
    K.reverse ⊗ K ⟶ 𝟙_ (ClosedOrientedManifold 3)) ∘ₗ
      (Z.map (Hom.mk T : Y ⟶ K ⊗ K.reverse)).hom, operator_product Z _ ?_, fun C κ hC v => ?_⟩
  · rw [← mk_joinPairs]
    exact hU.trans ((hUr.mk_eq_mk hUr').trans hU'.symm)
  · obtain ⟨σ, hσ, hσr, hσ1⟩ := exists_ball_round le_rfl (0 : EuclideanSpace ℝ (Fin 2)) one_pos
    have h1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → σ v = v := fun v hv => by
      simp [hσ1 v hv, hom]
    have h2 : IsTubeStrip β he (-2) 2 id T := (hT (-2) 2 σ hσ fun v => abs_lt.1
      ((PiLp.norm_apply_le (σ v) 1).trans_lt (by simpa using hσr (mem_range_self v)))).congr
        (by rw [image_congr fun v hv => h1 v (mem_ball_zero_iff.1 hv).le]; rfl)
        (funext fun y => congrArg _ (congrFun ((tubeModel he).boundary_congr fun v hv => h1 v hv.le)
          y)) rfl
    rw [mk_tubeExterior he h2 hC, map_comp_apply, ← ε_trace_operator]
    rfl

end RefinedNotions
