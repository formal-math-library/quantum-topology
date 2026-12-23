/-
An arc and an algebra commuting with a bigger arc.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleFaithful
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.VonNeumann.SpatialTensor.SplitExtension

/-!
# Split arcs in any representation on the circle

On a vacuum representation an arc inside a bigger one and the complement of the bigger one are
split, and the latter is the commutant of the bigger one. So in every representation on the circle
an arc and an algebra that commutes with a bigger arc represent their spatial tensor product
normally, whether or not the algebra comes from the net.

## Main results

* `ConformalNet.Net.CircleRep.exists_rep_tensor_commutant`: the representation.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- **Split arcs.** In any representation on the circle an arc and an algebra that commutes with a
bigger arc represent their spatial tensor product normally. -/
theorem exists_rep_tensor_commutant (hA : A.IsConformal) (hC : C.IsVacuum) (C' : CircleRep A)
    {M : VonNeumannAlgebra C'.space} {L K : Interval} (hL : L.hi - L.lo < 4)
    (hK : K.hi - K.lo < 4) (h₁ : K.lo < L.lo) (h₂ : L.hi < K.hi)
    (hM : ∀ m ∈ M, ∀ x, Commute m (C'.act K hK x)) :
    ∃ f : (spatialTensor (A.alg L).alg M).toStarSubalgebra →⋆ₐ[ℂ] (C'.space →L[ℂ] C'.space),
      IsNormalMap (fun z => f z) ∧ (∀ x, f (leftFactor _ x) = C'.act L hL x) ∧
        ∀ m, f (rightFactor _ m) = m := by
  rcases subsingleton_or_nontrivial (A.alg L).space with hsub | hnt
  · have h10 : (1 : (A.alg L).Elements) = 0 :=
      Subtype.ext (ContinuousLinearMap.ext fun v => hsub.elim _ _)
    have hG : ∀ v : C'.space, v = 0 := fun v => by
      have h := congrArg (fun x => C'.act L hL x v) h10
      rwa [_root_.map_one, _root_.map_zero, one_apply_eq_self, zero_apply] at h
    let W : C'.space →ₗᵢ[ℂ] HilbertTensor (A.alg L).space C'.space :=
      ⟨0, fun v => by rw [hG v, map_zero, norm_zero, norm_zero]⟩
    obtain ⟨f, hfn, -⟩ := exists_rep_of_isometry (M := spatialTensor (A.alg L).alg M) le_rfl
      (spatialTensor (A.alg L).alg M).toStarSubalgebra.subtype (isNormalMap_subtype _) W
      fun s hs => ⟨⟨s, subset_generated _ hs⟩, rfl,
        fun v => ⟨⟨0, by rw [hG v, map_zero, map_zero]⟩, ⟨0, by rw [hG v, map_zero, map_zero]⟩⟩⟩
    exact ⟨f, hfn, fun x => ContinuousLinearMap.ext fun v => (hG _).trans (hG _).symm,
      fun m => ContinuousLinearMap.ext fun v => (hG _).trans (hG _).symm⟩
  let Kc : Interval := ⟨K.hi, K.lo + 4, by linarith⟩
  have hKc : Kc.hi - Kc.lo < 4 := by show K.lo + 4 - K.hi < 4; linarith [K.lt]
  let toR : NormalStarAlgHom (A.alg K).alg (C.algebra K hK) :=
    IsNormalMap.toRange (C.act K hK) (C.act_normal K hK)
  let toRc : NormalStarAlgHom (A.alg Kc).alg (C.algebra Kc hKc) :=
    IsNormalMap.toRange (C.act Kc hKc) (C.act_normal Kc hKc)
  obtain ⟨σ, hσl, -⟩ := toR.exists_inverse
    ⟨fun a b h => hC.act_injective hA K hK (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
  obtain ⟨σc, -, hσc⟩ := toRc.exists_inverse
    ⟨fun a b h => hC.act_injective hA Kc hKc (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
  obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := C.exists_rep_spatialTensor hA hL hKc
    (show L.hi < K.hi from h₂) (show K.lo + 4 < L.lo + 4 by linarith)
  have hcomm : (C.algebra K hK).commutant = C.algebra Kc hKc :=
    hC.commutant_algebra hA hK hKc rfl rfl
  let ρc : NormalStarAlgHom (C.algebra K hK).commutant (A.alg Kc).alg :=
    σc.comp (NormalStarAlgHom.ofRep (C.algebra K hK).commutant.toStarSubalgebra.subtype
      (isNormalMap_subtype _) fun y => hcomm.le y.2)
  obtain ⟨Ψ, hΨl, hΨr⟩ := NormalStarAlgHom.exists_tensor (NormalStarAlgHom.id (A.alg L).alg) ρc
  let i : Interval.Emb L K := Interval.Emb.incl h₁.le h₂.le
  obtain ⟨f, hfn, hfl, hfr⟩ := exists_rep_spatialTensor_of_split (M := M)
    (Φ.comp Ψ.toStarAlgHom) (hΦ.comp Ψ) (fun x => toR (A.map i x))
    (fun x => ((congrArg Φ (hΨl x)).trans (hΦl x)).trans (C.act_incl hL hK i (fun _ => rfl) x).symm)
    (fun y => ((congrArg Φ (hΨr y)).trans (hΦr _)).trans
      (congrArg Subtype.val (congrArg
        (fun g : NormalStarAlgHom (C.algebra Kc hKc) (C.algebra Kc hKc) => g ⟨y.1, hcomm.le y.2⟩)
        hσc)))
    ((C'.act K hK).comp σ.toStarAlgHom) ((C'.act_normal K hK).comp σ)
    fun m hm z => hM m hm (σ z)
  refine ⟨f, hfn, fun x => (hfl x).trans ?_, hfr⟩
  show C'.act K hK (σ (toR (A.map i x))) = _
  rw [show σ (toR (A.map i x)) = A.map i x from
    congrArg (fun g : NormalStarAlgHom (A.alg K).alg (A.alg K).alg => g (A.map i x)) hσl]
  exact C'.act_incl hL hK i (fun _ => rfl) x

end Net.CircleRep

end ConformalNet
