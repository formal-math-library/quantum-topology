/-
The product of two affine torsors over one base.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.InvariantTheory.Comodule.Functoriality
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor

/-!
# The product of two affine torsors

Let `G` and `G'` be affine groups.  The fibre product of a `G`-torsor and a `G'`-torsor over one
base is a torsor under `G × G'`.

## Main definitions

* `HopfAlgebra.AffineTorsor.prod`: the product of two torsors.
* `HopfAlgebra.AffineTorsor.Hom.prod`: the product of two maps of torsors.
-/

noncomputable section

open Algebra.TensorProduct Coalgebra TensorProduct FDComod RightComodule
open RightComodule.IsAlgebraCoaction

universe u

namespace Algebra.TensorProduct

variable {k R R' A A' E E' : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] [CommRing A']
  [Algebra k A'] [Algebra R' A'] [IsScalarTower k R' A'] [CommRing E] [Algebra k E] [Algebra R E]
  [CommRing E'] [Algebra k E'] [Algebra R' E'] {ψ : R →ₐ[k] R'} {f : A →ₐ[k] A'} {g : E →ₐ[k] E'}
  (hf : ∀ r, f (algebraMap R A r) = algebraMap R' A' (ψ r))
  (hg : ∀ r, g (algebraMap R E r) = algebraMap R' E' (ψ r))

/-- The tensor product of two maps of algebras over one map of the bases. -/
def mapOver : A ⊗[R] E →ₐ[k] A' ⊗[R'] E' :=
  { mapRingHom ψ.toRingHom f.toRingHom g.toRingHom (RingHom.ext hf) (RingHom.ext hg) with
    commutes' := fun c ↦ (mapRingHom_tmul _ _ _ _ _ (algebraMap k A c) (1 : E)).trans
      (congrArg₂ (· ⊗ₜ ·) (f.commutes c) (map_one g)) }

/-- The tensor product of two maps on pure tensors. -/
theorem mapOver_tmul (a : A) (e : E) : mapOver hf hg (a ⊗ₜ[R] e) = f a ⊗ₜ[R'] g e :=
  mapRingHom_tmul ψ.toRingHom f.toRingHom g.toRingHom (RingHom.ext hf) (RingHom.ext hg) a e

end Algebra.TensorProduct

namespace RightComodule.IsAlgebraCoaction

variable {k H K R A E : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  {P : RightComodule k H A} {Q : RightComodule k K E}

/-- An action along a homomorphism of groups is one by algebra maps. -/
theorem isAlgebraCoaction_corestrict (hP : P.IsAlgebraCoaction) (π : H →ₐc[k] K) :
    (P.corestrict π.toCoalgHom).IsAlgebraCoaction :=
  let ρ := (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] K)).comp hP.algHom
  ⟨map_one ρ, map_mul ρ⟩

omit [Algebra k R] [IsScalarTower k R A] in
/-- An action along a homomorphism of groups fixes the base. -/
theorem _root_.RightComodule.IsInvariantOver.corestrict (hR : P.IsInvariantOver R)
    (π : H →ₐc[k] K) : (P.corestrict π.toCoalgHom).IsInvariantOver R := fun r ↦ by
  rw [mem_invariants]
  refine (congrArg (π.toCoalgHom.toLinearMap.lTensor A) (mem_invariants.1 (hR r))).trans ?_
  exact congrArg (algebraMap R A r ⊗ₜ[k] ·) (map_one π)

/-- The shear map on functions of the first point. -/
theorem relShear_tmul_one (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) (a : A) :
    hP.relShear hR (a ⊗ₜ 1) = a ⊗ₜ 1 := by
  rw [relShear_tmul, hP.coact_one, mul_one]

/-- The shear map on functions of the second point. -/
theorem relShear_one_tmul (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) (a : A) :
    hP.relShear hR (1 ⊗ₜ a) = P.coact a := by
  rw [relShear_tmul, ← Algebra.TensorProduct.one_def, one_mul]

variable (hP : P.IsAlgebraCoaction) (hPR : P.IsInvariantOver R) (hQ : Q.IsAlgebraCoaction)
  (hQR : Q.IsInvariantOver R)

/-- The action of a product of groups on the fibre product of two actions. -/
def relProd : RightComodule k (H ⊗[k] K) (A ⊗[R] E) :=
  (hP.isAlgebraCoaction_corestrict (includeLeftBialgHom k H K)).relTensor (hPR.corestrict _)
    (hQ.isAlgebraCoaction_corestrict (includeRightBialgHom k H K)) (hQR.corestrict _)

/-- The action on functions of the first factor. -/
theorem relProd_coact_tmul_one (a : A) : (hP.relProd hPR hQ hQR).coact (a ⊗ₜ 1) =
    Algebra.TensorProduct.map
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).restrictScalars k)
      (includeLeftBialgHom k H K : H →ₐ[k] H ⊗[k] K) (P.coact a) := by
  refine (relTensorAlgHom_tmul_one _ _ _ _ a).trans ?_
  show LinearMap.rTensor _ _ (LinearMap.lTensor _ _ (P.coact a)) = _
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x h => rfl

/-- The action on functions of the second factor. -/
theorem relProd_coact_one_tmul (e : E) : (hP.relProd hPR hQ hQR).coact (1 ⊗ₜ e) =
    Algebra.TensorProduct.map
      ((Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E).restrictScalars k)
      (includeRightBialgHom k H K : K →ₐ[k] H ⊗[k] K) (Q.coact e) := by
  refine (relTensorAlgHom_one_tmul _ _ _ _ e).trans ?_
  show LinearMap.rTensor _ _ (LinearMap.lTensor _ _ (Q.coact e)) = _
  induction Q.coact e using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x h => rfl

/-- The action of a product of groups is one by algebra maps. -/
theorem isAlgebraCoaction_relProd : (hP.relProd hPR hQ hQR).IsAlgebraCoaction :=
  isAlgebraCoaction_relTensor _ _ _ _

/-- The action of a product of groups fixes the base. -/
theorem isInvariantOver_relProd : (hP.relProd hPR hQ hQR).IsInvariantOver R :=
  isInvariantOver_relTensor _ _ _ _

/-- Maps that are equivariant on both factors are equivariant on the product. -/
theorem isEquivariant_relProd {R' A' E' : Type u} [CommRing R'] [Algebra k R'] [CommRing A']
    [Algebra k A'] [Algebra R' A'] [IsScalarTower k R' A'] [CommRing E'] [Algebra k E']
    [Algebra R' E'] [IsScalarTower k R' E'] {P' : RightComodule k H A'} {Q' : RightComodule k K E'}
    (hP' : P'.IsAlgebraCoaction) (hPR' : P'.IsInvariantOver R') (hQ' : Q'.IsAlgebraCoaction)
    (hQR' : Q'.IsInvariantOver R') {f : A →ₐ[k] A'} {g : E →ₐ[k] E'}
    (hf : P.IsEquivariant P' f.toLinearMap) (hg : Q.IsEquivariant Q' g.toLinearMap)
    {F : A ⊗[R] E →ₐ[k] A' ⊗[R'] E'} (hF : ∀ a e, F (a ⊗ₜ e) = f a ⊗ₜ g e) :
    (hP.relProd hPR hQ hQR).IsEquivariant (hP'.relProd hPR' hQ' hQR') F.toLinearMap := by
  refine (isEquivariant_iff_algHom (hP.isAlgebraCoaction_relProd hPR hQ hQR)
    (hP'.isAlgebraCoaction_relProd hPR' hQ' hQR')).2 (algHom_relTensor_ext (fun a ↦ ?_) fun e ↦ ?_)
  · simp only [AlgHom.comp_apply, algHom_apply, relProd_coact_tmul_one, hF, map_one]
    have h : P'.coact (f a) = _ := (hf.apply a).symm
    rw [h]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x h => simp [hF]
  · simp only [AlgHom.comp_apply, algHom_apply, relProd_coact_one_tmul, hF, map_one]
    have h : Q'.coact (g e) = _ := (hg.apply e).symm
    rw [h]
    induction Q.coact e using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x h => simp [hF]

/-- **The product of two torsors is a torsor** under the product of the groups. -/
theorem IsTorsor.relProd {hP : P.IsAlgebraCoaction} {hQ : Q.IsAlgebraCoaction} (h : hP.IsTorsor R)
    (h' : hQ.IsTorsor R) :
    (hP.isAlgebraCoaction_relProd h.isInvariantOver hQ h'.isInvariantOver).IsTorsor R := by
  refine ⟨hP.isInvariantOver_relProd _ hQ _, ?_, ?_⟩
  · have := h.faithfullyFlat
    have := h'.faithfullyFlat
    exact .trans R A (A ⊗[R] E)
  · let e₁ := Algebra.TensorProduct.tensorTensorTensorComm R R R R A E A E
    let e₂ := Algebra.TensorProduct.tensorTensorTensorComm k k R R A H E K
    have key : (hP.isAlgebraCoaction_relProd h.isInvariantOver hQ h'.isInvariantOver).relShear
        (hP.isInvariantOver_relProd _ hQ _) =
        e₂.toAlgHom.comp ((Algebra.TensorProduct.map (hP.relShear h.isInvariantOver)
          (hQ.relShear h'.isInvariantOver)).comp e₁.toAlgHom) := by
      have hAE := hP.isAlgebraCoaction_relProd h.isInvariantOver hQ h'.isInvariantOver
      refine Algebra.TensorProduct.ext (Algebra.TensorProduct.ext ?_ ?_)
        (Algebra.TensorProduct.ext ?_ ?_) <;> refine AlgHom.ext fun a ↦ ?_
      · refine (relShear_tmul _ _ (a ⊗ₜ 1) 1).trans ?_
        show _ = e₂ (hP.relShear _ (a ⊗ₜ 1) ⊗ₜ hQ.relShear _ (1 ⊗ₜ 1))
        rw [hAE.coact_one, mul_one, relShear_tmul_one, relShear_tmul_one]
        rfl
      · refine (relShear_tmul _ _ (1 ⊗ₜ a) 1).trans ?_
        show _ = e₂ (hP.relShear _ (1 ⊗ₜ 1) ⊗ₜ hQ.relShear _ (a ⊗ₜ 1))
        rw [hAE.coact_one, mul_one, relShear_tmul_one, relShear_tmul_one]
        rfl
      · refine (relShear_tmul _ _ 1 (a ⊗ₜ 1)).trans ?_
        show _ = e₂ (hP.relShear _ (1 ⊗ₜ a) ⊗ₜ hQ.relShear _ (1 ⊗ₜ 1))
        rw [relProd_coact_tmul_one, ← Algebra.TensorProduct.one_def, one_mul, relShear_one_tmul,
          relShear_tmul_one]
        induction P.coact a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.add_tmul]
        | tmul x h => rfl
      · refine (relShear_tmul _ _ 1 (1 ⊗ₜ a)).trans ?_
        show _ = e₂ (hP.relShear _ (1 ⊗ₜ 1) ⊗ₜ hQ.relShear _ (1 ⊗ₜ a))
        rw [relProd_coact_one_tmul, ← Algebra.TensorProduct.one_def, one_mul, relShear_tmul_one,
          relShear_one_tmul]
        induction Q.coact a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.tmul_add]
        | tmul x h => rfl
    rw [key]
    exact e₂.bijective.comp ((Algebra.TensorProduct.map_bijective h.bijective_relShear
      h'.bijective_relShear).comp e₁.bijective)

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra.AffineTorsor

variable {k H K B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- **The product of two torsors** over one base, a torsor under the product of the groups. -/
def prod (U : AffineTorsor k H B) (V : AffineTorsor k K B) : AffineTorsor k (H ⊗[k] K) B where
  A := U.A ⊗[B] V.A
  coaction := U.isAlgebraCoaction.relProd U.isTorsor.isInvariantOver V.isAlgebraCoaction
    V.isTorsor.isInvariantOver
  isAlgebraCoaction := U.isAlgebraCoaction.isAlgebraCoaction_relProd _ _ _
  isTorsor := U.isTorsor.relProd V.isTorsor

/-- The coaction of a product on functions of the first factor. -/
theorem prod_coact_tmul_one (U : AffineTorsor k H B) (V : AffineTorsor k K B) (a : U.A) :
    (U.prod V).coaction.coact (a ⊗ₜ[B] (1 : V.A)) = Algebra.TensorProduct.map
      ((Algebra.TensorProduct.includeLeft : U.A →ₐ[B] U.A ⊗[B] V.A).restrictScalars k)
      (includeLeftBialgHom k H K : H →ₐ[k] H ⊗[k] K) (U.coaction.coact a) :=
  relProd_coact_tmul_one U.isAlgebraCoaction U.isTorsor.isInvariantOver V.isAlgebraCoaction
    V.isTorsor.isInvariantOver a

/-- The coaction of a product on functions of the second factor. -/
theorem prod_coact_one_tmul (U : AffineTorsor k H B) (V : AffineTorsor k K B) (b : V.A) :
    (U.prod V).coaction.coact ((1 : U.A) ⊗ₜ[B] b) = Algebra.TensorProduct.map
      ((Algebra.TensorProduct.includeRight : V.A →ₐ[B] U.A ⊗[B] V.A).restrictScalars k)
      (includeRightBialgHom k H K : K →ₐ[k] H ⊗[k] K) (V.coaction.coact b) :=
  relProd_coact_one_tmul U.isAlgebraCoaction U.isTorsor.isInvariantOver V.isAlgebraCoaction
    V.isTorsor.isInvariantOver b

variable {ψ : B →ₐ[k] B'} {U : AffineTorsor k H B} {U' : AffineTorsor k H B'}
  {V : AffineTorsor k K B} {V' : AffineTorsor k K B'}

/-- The product of two maps of torsors. -/
def Hom.prod (f : Hom ψ U U') (g : Hom ψ V V') : Hom ψ (U.prod V) (U'.prod V') where
  toAlgHom := mapOver f.map_algebraMap g.map_algebraMap
  isEquivariant := isEquivariant_relProd U.isAlgebraCoaction U.isTorsor.isInvariantOver
    V.isAlgebraCoaction V.isTorsor.isInvariantOver U'.isAlgebraCoaction U'.isTorsor.isInvariantOver
    V'.isAlgebraCoaction V'.isTorsor.isInvariantOver f.isEquivariant g.isEquivariant
    (mapOver_tmul _ _)
  map_algebraMap b := (mapOver_tmul _ _ (algebraMap B U.A b) (1 : V.A)).trans
    (congrArg₂ (· ⊗ₜ ·) (f.map_algebraMap b) (map_one g.toAlgHom))

/-- The product of two maps of torsors on pure tensors. -/
theorem Hom.prod_tmul (f : Hom ψ U U') (g : Hom ψ V V') (a : U.A) (b : V.A) :
    (f.prod g).toAlgHom (a ⊗ₜ[B] b : U.A ⊗[B] V.A) = f.toAlgHom a ⊗ₜ[B'] g.toAlgHom b :=
  mapOver_tmul f.map_algebraMap g.map_algebraMap a b

/-- The product of the identities. -/
theorem Hom.prod_id (U : AffineTorsor k H B) (V : AffineTorsor k K B) :
    (Hom.id U).prod (Hom.id V) = Hom.id (U.prod V) :=
  Hom.ext (algHom_relTensor_ext (fun a ↦ Hom.prod_tmul (.id U) (.id V) a 1)
    fun b ↦ Hom.prod_tmul (.id U) (.id V) 1 b)

/-- Products of maps of torsors compose. -/
theorem Hom.prod_comp {B'' : Type u} [CommRing B''] [Algebra k B''] {ψ' : B' →ₐ[k] B''}
    {χ : B →ₐ[k] B''} (h : ∀ b, χ b = ψ' (ψ b)) {U'' : AffineTorsor k H B''}
    {V'' : AffineTorsor k K B''} (f : Hom ψ U U') (g : Hom ψ V V') (f' : Hom ψ' U' U'')
    (g' : Hom ψ' V' V'') : (f'.comp f h).prod (g'.comp g h) = (f'.prod g').comp (f.prod g) h := by
  have key (a : U.A) (b : V.A) : ((f'.comp f h).prod (g'.comp g h)).toAlgHom (a ⊗ₜ[B] b) =
      (f'.prod g').toAlgHom ((f.prod g).toAlgHom (a ⊗ₜ[B] b)) := by
    rw [Hom.prod_tmul, Hom.prod_tmul, Hom.prod_tmul]
    rfl
  exact Hom.ext (algHom_relTensor_ext (fun a ↦ key a 1) fun b ↦ key 1 b)

end HopfAlgebra.AffineTorsor
