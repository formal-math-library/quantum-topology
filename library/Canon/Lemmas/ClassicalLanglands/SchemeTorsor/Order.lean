/-
Trivialised torsors over affine schemes as torsor orders.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.ModelEquivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointEmbedding

/-!
# Trivialised torsors and torsor orders

Let `S → K` be injective. A torsor on `Spec S` with a section over `Spec K` has an order inside
the functions `K ⊗ H`; this identifies such pairs up to isomorphism with torsor orders, naturally
in `S → K`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsOrderOf`: a subalgebra is the order of a trivialised torsor.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_isOrderOf`, `AlgebraicGeometry.SchemeTorsor.IsOrderOf.unique`:
  there is exactly one order.
* `AlgebraicGeometry.SchemeTorsor.exists_iso_iff`: isomorphic means the same order.
* `AlgebraicGeometry.SchemeTorsor.exists_isOrderOf_of_isTorsorOrder`: every order occurs.
* `AlgebraicGeometry.SchemeTorsor.IsOrderOf.pullback`: the order of an inverse image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits HopfAlgebra
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]

variable (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of S)).asOver (Spec (.of k))))
  (s : (Spec (.of K)).asOver (Spec (.of k)) ⟶ P.tot)

/-- A subalgebra of `K ⊗ H` is the **order of a trivialised torsor**: the image of a model under
the embedding of the point. -/
def IsOrderOf (T : Subalgebra S (K ⊗[k] H)) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra S A) (_ : IsScalarTower k S A)
    (ρ : RightComodule k H A) (hρ : ρ.IsAlgebraCoaction)
    (e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))) (h : IsModel P hρ e) (x : A →ₐ[k] K)
    (hx : ∀ r, x (algebraMap S A r) = algebraMap S K r),
    algHomEquivSpec x ≫ e.inv = s ∧ hρ.pointOrder x hx h.isTorsor.isInvariantOver = T

variable {P s}

/-- A trivialised torsor has an order. -/
theorem exists_isOrderOf (hs : s ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S K)) :
    ∃ T, IsOrderOf P s T := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h⟩ := P.exists_isModel
  let x : A →ₐ[k] K := algHomEquivSpec.symm (s ≫ e.hom)
  have hxs : algHomEquivSpec x ≫ e.inv = s := by simp [x]
  have hx : x.comp (IsScalarTower.toAlgHom k S A) = IsScalarTower.toAlgHom k S K := by
    apply algHomEquivSpec.injective
    rw [algHomEquivSpec_comp, ← h.inv_proj, ← Category.assoc, hxs, hs]
  exact ⟨_, A, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hρ, e, h, x,
    DFunLike.congr_fun hx, hxs, rfl⟩

variable [FaithfulSMul S K] {T : Subalgebra S (K ⊗[k] H)}

/-- The order of a trivialised torsor is a torsor order. -/
theorem IsOrderOf.isTorsorOrder (hT : IsOrderOf P s T) : IsTorsorOrder T := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h, x, hx, -, rfl⟩ := hT
  exact h.isTorsor.isTorsorOrder_pointOrder x hx

variable {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of S)).asOver (Spec (.of k)))}
  {s' : (Spec (.of K)).asOver (Spec (.of k)) ⟶ Q.tot} {T' : Subalgebra S (K ⊗[k] H)}

omit [FaithfulSMul S K] in
/-- Isomorphic trivialised torsors have the same order. -/
theorem IsOrderOf.eq_of_iso (hT : IsOrderOf P s T) (hT' : IsOrderOf Q s' T') (i : P ≅ Q)
    (hi : s ≫ i.hom.hom = s') : T' = T := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h, x, hx, hxs, rfl⟩ := hT
  obtain ⟨A', _, _, _, _, ρ', hρ', e', h', x', hx', hxs', rfl⟩ := hT'
  let j : P.tot ≅ Q.tot := ⟨i.hom.hom, i.inv.hom,
    by rw [← comp_hom, i.hom_inv_id, id_hom], by rw [← comp_hom, i.inv_hom_id, id_hom]⟩
  let φ : A' →ₐ[k] A := algHomEquivSpec.symm (e.inv ≫ j.hom ≫ e'.hom)
  let φ' : A →ₐ[k] A' := algHomEquivSpec.symm (e'.inv ≫ j.inv ≫ e.hom)
  let f : A' ≃ₐ[k] A := AlgEquiv.ofAlgHom φ φ'
    (algHomEquivSpec.injective (by rw [algHomEquivSpec_comp]; simp [φ, φ']))
    (algHomEquivSpec.injective (by rw [algHomEquivSpec_comp]; simp [φ, φ']))
  refine h.isTorsor.pointOrder_eq_of_equiv x h'.isTorsor hx hx' f ?_ ?_
  · exact h.isEquivariant_of_act_comp h' φ i.hom.hom (by simp [φ, j]) i.hom.act_hom
  · refine algHomEquivSpec_inv_injective (e := e') ?_
    rw [hxs', ← hi, ← hxs, algHomEquivSpec_comp, show f.toAlgHom = φ from rfl]
    simp [φ, j]

omit [FaithfulSMul S K] in
/-- A trivialised torsor has only one order. -/
theorem IsOrderOf.unique {T' : Subalgebra S (K ⊗[k] H)} (hT : IsOrderOf P s T)
    (hT' : IsOrderOf P s T') : T' = T :=
  hT.eq_of_iso hT' (Iso.refl P) (Category.comp_id _)

/-- **Trivialised torsors are isomorphic exactly when their orders agree.** -/
theorem exists_iso_iff (hT : IsOrderOf P s T) (hT' : IsOrderOf Q s' T') :
    (∃ i : P ≅ Q, s ≫ i.hom.hom = s') ↔ T' = T := by
  refine ⟨fun ⟨i, hi⟩ ↦ hT.eq_of_iso hT' i hi, fun e₀ ↦ ?_⟩
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h, x, hx, hxs, rfl⟩ := hT
  obtain ⟨A', _, _, _, _, ρ', hρ', e', h', x', hx', hxs', rfl⟩ := hT'
  obtain ⟨f, hfS, hf, hfx⟩ := h.isTorsor.exists_equiv_of_pointOrder_eq x hx h'.isTorsor hx' e₀
  refine ⟨h.isoOfEquivariant h' f hfS hf, ?_⟩
  rw [← hxs, ← hxs', ← hfx, algHomEquivSpec_comp]
  simp [IsModel.isoOfEquivariant, IsModel.specIsoOfAlgEquiv]

/-- **Every torsor order is the order of a trivialised torsor.** -/
theorem exists_isOrderOf_of_isTorsorOrder {ν : H →ₗ[k] k} (hν : RightComodule.IsNormalizedIntegral ν)
    [Algebra.FinitePresentation k H] (hT : IsTorsorOrder T) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S)).asOver (Spec (.of k)))) (s : (Spec (.of K)).asOver (Spec (.of k)) ⟶ P.tot),
      s ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S K) ∧ IsOrderOf P s T := by
  have h := hT.isTorsor_action hν
  have := h.finitePresentation
  refine ⟨ofAlgebra hT.isAlgebraCoaction_action h, algHomEquivSpec (IsTorsorOrder.point T), ?_,
    T, inferInstance, inferInstance, inferInstance, inferInstance, hT.action,
    hT.isAlgebraCoaction_action, Iso.refl _, isModel_ofAlgebra _ h, IsTorsorOrder.point T,
    IsTorsorOrder.point_algebraMap T, Category.comp_id _, hT.pointOrder_point hν⟩
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun r ↦ ?_))
  exact IsTorsorOrder.point_algebraMap T r

variable {S' K' : Type u} [CommRing S'] [Algebra k S'] [CommRing K'] [Algebra k K'] [Algebra S' K']
  [IsScalarTower k S' K'] [FaithfulSMul S' K'] (φ : S →ₐ[k] S') (ψ : K →ₐ[k] K')

/-- **The order of an inverse image** is generated over the new base by the image of the order. -/
theorem IsOrderOf.pullback
    (hT : IsOrderOf P s T) {ν : H →ₗ[k] k} (hν : RightComodule.IsNormalizedIntegral ν)
    (s₁ : (Spec (.of K')).asOver (Spec (.of k)) ⟶ (P.pullback (algHomEquivSpec φ)).tot)
    (hs₁ : s₁ ≫ P.pullbackFst (algHomEquivSpec φ) = algHomEquivSpec ψ ≫ s)
    (hs₁' : s₁ ≫ (P.pullback (algHomEquivSpec φ)).proj =
      algHomEquivSpec (IsScalarTower.toAlgHom k S' K')) :
    IsOrderOf (P.pullback (algHomEquivSpec φ)) s₁ (Algebra.adjoin S'
      (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H)))) := by
  obtain ⟨T', hT'⟩ := exists_isOrderOf hs₁'
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h, x, hx, hxs, rfl⟩ := hT
  obtain ⟨A', _, _, _, _, ρ', hρ', e', h', x', hx', hxs', rfl⟩ := id hT'
  let f : A →ₐ[k] A' := algHomEquivSpec.symm
    (e'.inv ≫ P.pullbackFst (algHomEquivSpec φ) ≫ e.hom)
  have hf : ρ.IsEquivariant ρ' f.toLinearMap :=
    h'.isEquivariant_of_act_comp h f (P.pullbackFst (algHomEquivSpec φ)) (by simp [f])
      (P.act_pullbackFst _)
  have hfx : x'.comp f = ψ.comp x := by
    apply algHomEquivSpec_inv_injective (e := e)
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hxs, ← hs₁,
      ← hxs']
    simp [f]
  have himage : ∀ a, Algebra.TensorProduct.map ψ (AlgHom.id k H) (hρ.pointEmbedding x a) =
      hρ'.pointEmbedding x' (f a) := fun a ↦ by
    rw [hρ.pointEmbedding_apply, hρ'.pointEmbedding_apply,
      show ρ'.coact (f a) = _ from (hf.apply a).symm]
    induction ρ.coact a using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [show x' (f b) = ψ (x b) from DFunLike.congr_fun hfx b]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [IsTorsorOrder.adjoin_map_eq (h.isTorsor.isTorsorOrder_pointOrder x hx) ψ hT'.isTorsorOrder hν
    (by rintro _ ⟨a, rfl⟩; exact ⟨f a, (himage a).symm⟩)]
  exact hT'

end AlgebraicGeometry.SchemeTorsor
