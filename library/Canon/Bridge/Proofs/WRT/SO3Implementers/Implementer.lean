/-
Implementers of mapping classes on the space of a splitting at an odd prime level.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Generation
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.WRT.SO3Implementers.CurveOperator
import Canon.Bridge.Proofs.WRT.SO3Implementers.OddTwistPolynomial
import Canon.Bridge.Proofs.WRT.SO3Implementers.Twist
import Canon.Lemmas.Skein.ChebyshevFrobenius.DisjointCommute
import Canon.WRT.BHMVSpace
import Canon.Surface.MappingClassGroup

/-!
# Implementers of twists and of all mapping classes

At a primitive `2r`-th root of unity with `r = 2m + 1` the twist polynomial in the operator of a
curve of a Humphries system implements the twist about that curve: it commutes with the curves
off it and carries a curve crossing it once to its image, and these curves generate the skein
algebra.  Twists generate, so every mapping class has an implementer; and for prime `r` the
operators of the curves are polynomials in implementers, so an invariant subspace is trivial.

## Main results

* `WRT.HeegaardSplitting.intertwines_iff`: implementers in terms of skeins.
* `WRT.HeegaardSplitting.exists_twist_implementer`: the twist polynomial implements a twist.
* `WRT.HeegaardSplitting.exists_implementer`: every mapping class has an implementer.
* `WRT.HeegaardSplitting.eq_smul_of_implementer`: implementers agree up to a scalar.
* `WRT.HeegaardSplitting.eq_bot_or_eq_top_of_implementers`: irreducibility at a prime.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff
open Skein

namespace WRT.HeegaardSplitting

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (s : HeegaardSplitting o g) {A : ℂˣ}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
  (hρ : ∀ x, ρ x = skeinOperator s ℂ A x)

/-- The automorphism `T` carries the operator of every framed link of `S × ℝ` to that of its
image under `f × id`: it is an implementer of `f`. -/
def Intertwines (s : HeegaardSplitting o g) (A : ℂˣ) (f : Surface.diffeoGroup o (∅ : Set S))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) : Prop :=
  ∀ L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
    (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) →
      T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L) =
        skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L') ∘ₗ T.toLinearMap

include hρ in
/-- An implementer carries the operator of every skein to that of its image, and conversely. -/
theorem intertwines_iff (f : Surface.diffeoGroup o (∅ : Set S))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    Intertwines s A f T ↔
      ∀ x, T.toLinearMap * ρ x = ρ (diffeoAct f x) * T.toLinearMap := by
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  have hi := (f : S ≃ₜ S).injective.prodMap (injective_id (α := ℝ))
  have hs := preserves_prodMap_id_of_contMDiff hf f.2.1.1.2.2
  have hact : ∀ L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) →
      diffeoAct (R := ℂ) (A := A) f (SkeinModule.mk (thickenedOrientation o) ℂ A L) =
        SkeinModule.mk (thickenedOrientation o) ℂ A L' := fun L L' h => by
    show SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) ℂ A
      (Prod.map (f : S ≃ₜ S) id) _ = _
    rw [SkeinModule.map_mk (contMDiff_prodMap_id hf) hi hs]
    exact congrArg _ (SetLike.coe_injective
      ((FramedLink.coe_map (contMDiff_prodMap_id hf) hi hs L).trans h.symm))
  constructor
  · intro hT
    let lhs : Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A) :=
      (LinearMap.mulLeft ℂ T.toLinearMap).comp ρ.toLinearMap
    let rhs : Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A) :=
      (LinearMap.mulRight ℂ T.toLinearMap).comp (ρ.toLinearMap.comp (diffeoAct f).toLinearMap)
    suffices h : lhs = rhs from fun x => LinearMap.congr_fun h x
    refine SkeinModule.hom_ext _ ℂ A fun L => ?_
    have hL' := hact L (L.map (Prod.map (f : S ≃ₜ S) id))
      (FramedLink.coe_map (contMDiff_prodMap_id hf) hi hs L)
    have hcoe := FramedLink.coe_map (contMDiff_prodMap_id hf) hi hs L
    show T.toLinearMap * ρ _ = ρ (diffeoAct f _) * T.toLinearMap
    rw [hL', hρ, hρ]
    exact hT L _ hcoe
  · intro h L L' hLL'
    rw [← hρ, ← hρ, ← hact L L' hLL']
    exact h _

include hρ in
/-- The identity is an implementer of one, composites of composites, inverses of inverses. -/
private theorem exists_implementer_of_closure {G : Set (Surface.Mod o (∅ : Set S))}
    (hG : Subgroup.closure G = ⊤)
    (h : ∀ φ ∈ G, ∀ f : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
        ∃ T, Intertwines s A f T)
    (f : Surface.diffeoGroup o (∅ : Set S)) : ∃ T, Intertwines s A f T := by
  suffices key : ∀ φ : Surface.Mod o (∅ : Set S), ∀ f : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
        ∃ T, Intertwines s A f T from key _ f rfl
  intro φ
  refine Subgroup.closure_induction (p := fun φ _ => ∀ f : Surface.diffeoGroup o (∅ : Set S),
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
      ∃ T, Intertwines s A f T) h ?_ ?_ ?_ (hG ▸ Subgroup.mem_top φ)
  · intro f hf
    refine ⟨LinearEquiv.refl ℂ _, (s.intertwines_iff hρ f _).2 fun x => ?_⟩
    rw [diffeoAct_eq_of_mk_eq (h := (1 : Surface.diffeoGroup o (∅ : Set S)))
      (hf.trans (QuotientGroup.mk_one _).symm), diffeoAct_one]
    rfl
  · intro φ ψ _ _ hφ hψ f hf
    obtain ⟨f₁, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨f₂, rfl⟩ := QuotientGroup.mk_surjective ψ
    obtain ⟨T₁, h₁⟩ := hφ f₁ rfl
    obtain ⟨T₂, h₂⟩ := hψ f₂ rfl
    rw [s.intertwines_iff hρ] at h₁ h₂
    refine ⟨T₂.trans T₁, (s.intertwines_iff hρ f _).2 fun x => ?_⟩
    rw [diffeoAct_eq_of_mk_eq (h := f₁ * f₂) hf, diffeoAct_mul,
      show (T₂.trans T₁).toLinearMap = T₁.toLinearMap * T₂.toLinearMap from rfl,
      mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  · intro φ _ hφ f hf
    obtain ⟨T, hT⟩ := hφ f⁻¹ (by rw [QuotientGroup.mk_inv, hf, inv_inv])
    rw [s.intertwines_iff hρ] at hT
    refine ⟨T.symm, (s.intertwines_iff hρ f _).2 fun x => ?_⟩
    have h1 := hT (diffeoAct f x)
    rw [← diffeoAct_mul, inv_mul_cancel, diffeoAct_one] at h1
    have hl : T.symm.toLinearMap * T.toLinearMap = 1 := LinearMap.ext T.symm_apply_apply
    have hr : T.toLinearMap * T.symm.toLinearMap = 1 := LinearMap.ext T.apply_symm_apply
    calc T.symm.toLinearMap * ρ x
        = T.symm.toLinearMap * (ρ x * T.toLinearMap) * T.symm.toLinearMap := by
          rw [mul_assoc, mul_assoc, hr, mul_one]
      _ = ρ (diffeoAct f x) * T.symm.toLinearMap := by
          rw [← h1, ← mul_assoc, hl, one_mul]

/-- A map that commutes with all operators is a scalar. -/
private theorem exists_eq_smul_of_commute (hsurj : Surjective ρ)
    (C : Module.End ℂ (BHMVSpace s ℂ A)) (hC : ∀ x, C * ρ x = ρ x * C) :
    ∃ c : ℂ, ∀ v, C v = c • v := by
  have hcen : C ∈ Subalgebra.center ℂ (Module.End ℂ (BHMVSpace s ℂ A)) :=
    Subalgebra.mem_center_iff.2 fun b => by
      obtain ⟨x, rfl⟩ := hsurj b
      exact (hC x).symm
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hcen
  obtain ⟨c, hc⟩ := hcen
  exact ⟨c, fun v => by rw [← hc]; rfl⟩

include hρ in
/-- Two implementers of the same mapping class differ by a scalar. -/
theorem eq_smul_of_implementer (hsurj : Surjective ρ)
    {f : Surface.diffeoGroup o (∅ : Set S)} {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hT : Intertwines s A f T) (hT' : Intertwines s A f T') :
    ∃ c : ℂ, ∀ v, T' v = c • T v := by
  rw [s.intertwines_iff hρ] at hT hT'
  obtain ⟨c, hc⟩ := s.exists_eq_smul_of_commute hsurj (T.symm.toLinearMap * T'.toLinearMap)
    fun x => by
    have hl : T.symm.toLinearMap * T.toLinearMap = 1 := LinearMap.ext T.symm_apply_apply
    have hr : T.toLinearMap * T.symm.toLinearMap = 1 := LinearMap.ext T.apply_symm_apply
    calc T.symm.toLinearMap * T'.toLinearMap * ρ x
        = T.symm.toLinearMap * (ρ (diffeoAct f x) * T'.toLinearMap) := by rw [mul_assoc, hT' x]
      _ = T.symm.toLinearMap * (ρ (diffeoAct f x) * T.toLinearMap) *
            (T.symm.toLinearMap * T'.toLinearMap) := by
          simp only [mul_assoc]
          rw [← mul_assoc T.toLinearMap T.symm.toLinearMap, hr, one_mul]
      _ = ρ x * (T.symm.toLinearMap * T'.toLinearMap) := by
          simp only [← hT x, ← mul_assoc, hl, one_mul]
  exact ⟨c, fun v => by rw [← map_smul, ← hc v]; exact (T.apply_symm_apply (T' v)).symm⟩

/-- At a primitive root of order `2r` with `r ≥ 3` the difference `A² - A⁻²` is invertible. -/
theorem isUnit_sq_sub_inv_sq {m : ℕ} (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) :
    IsUnit ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero, Units.val_inv_eq_inv_val, inv_pow]
  intro h
  refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  nth_rw 1 [h]
  exact inv_mul_cancel₀ (pow_ne_zero _ A.ne_zero)

variable [CompactSpace S] {m : ℕ} {c : ℕ → Set S}

include hρ in
/-- **The twist polynomial implements the twist.**  -/
theorem exists_twist_implementer_eq (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
    (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
      (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    {i : ℕ} (hi : i ∈ Surface.humphriesIndices g) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ (c i) φ) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, Intertwines s A f T ∧
      T.toLinearMap =
        aeval (ρ (curveClass o ℂ A (c i))) (Canon.Skein.oddTwistPolynomial A m) := by
  obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
  obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
  rw [ha] at hS hC
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  set x := ρ (curveClass o ℂ A (c i))
  obtain ⟨u, hu⟩ := Canon.Skein.isUnit_aeval_oddTwistPolynomial hA' hS hC
  let T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A := LinearMap.GeneralLinearGroup.toLinearEquiv u
  have hTu : T.toLinearMap = aeval x (Canon.Skein.oddTwistPolynomial A m) := hu
  refine ⟨T, (s.intertwines_iff hρ f T).2 fun y => ?_, hTu⟩
  rw [hTu]
  refine Canon.Skein.mul_map_eq_map_mul_of_mem_adjoin ρ (ρ.comp (diffeoAct f)) ?_
    (htop ▸ Algebra.mem_top (x := y))
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨b, hb⟩ := (hsm j hj).exists_simpleClosedCurve
  show _ * ρ (curveClass o ℂ A (c j)) = ρ (diffeoAct f (curveClass o ℂ A (c j))) * _
  rw [← hb]
  rw [← ha] at hφ
  have hcomm : Commute x (ρ (curveClass o ℂ A b.range)) →
      diffeoAct f (curveClass o ℂ A b.range) = curveClass o ℂ A b.range →
      aeval x (Canon.Skein.oddTwistPolynomial A m) * ρ (curveClass o ℂ A b.range) =
        ρ (diffeoAct f (curveClass o ℂ A b.range)) *
          aeval x (Canon.Skein.oddTwistPolynomial A m) := fun hxy hfix => by
    rw [hfix]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton ℂ x) hxy.symm).symm.eq
  rcases eq_or_ne i j with rfl | hij
  · exact hcomm (by rw [hb]) (diffeoAct_twist_eq_self (.inl (ha.trans hb.symm)) hφ hf)
  by_cases hmeet : Surface.humphriesMeets i j
  · have h1 : Surface.CrossOnce a.range b.range := by
      rw [ha, hb]; exact hc.crossOnce i hi j hj hmeet
    have hd := isUnit_sq_sub_inv_sq hm hA
    obtain ⟨e₁, e₃⟩ := diffeoAct_twist_crossOnce h1 hd hφ hf
    have e₁' := congrArg ρ e₁
    have e₃' := congrArg ρ e₃
    simp only [map_sub, map_smul, map_mul, ha] at e₁' e₃'
    exact Canon.Skein.aeval_oddTwistPolynomial_mul hA' hS hC hm e₁' e₃'
  · have hdis : Disjoint a.range b.range := by rw [ha, hb]; exact hc.disjoint i hi j hj hij hmeet
    exact hcomm (by
      show Commute (ρ (curveClass o ℂ A (c i))) (ρ (curveClass o ℂ A b.range))
      rw [← ha]
      obtain ⟨L, hL⟩ := exists_framedLink_curve b
      rw [curveClass_eq_mk_of_coe_eq (o := o) (R := ℂ) (A := A) hL]
      refine (KCF.commute_curveClass_mk_of_disjoint_fst o A
        (fun _ _ => BoundarylessManifold.isInteriorPoint) L (hdis.mono_right ?_)).map ρ
      rw [hL, fst_image_prod _ (nonempty_Icc.2 (by norm_num))])
      (diffeoAct_twist_eq_self (.inr hdis) hφ hf)

include hρ in
/-- A twist has an implementer, which determines the operator of the curve when `2m + 1` is
prime. -/
theorem exists_twist_implementer (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
    (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
      (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    {i : ℕ} (hi : i ∈ Surface.humphriesIndices g) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ (c i) φ) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, Intertwines s A f T ∧
      ((2 * m + 1).Prime → ∃ P : ℂ[X], aeval T.toLinearMap P = ρ (curveClass o ℂ A (c i))) := by
  obtain ⟨T, hT, hpol⟩ := s.exists_twist_implementer_eq hρ hm hA hc hsm htop hi hφ hf
  refine ⟨T, hT, fun hp => ?_⟩
  obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
  obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
  rw [ha] at hS hC
  obtain ⟨P, hP⟩ := Canon.Skein.exists_aeval_oddTwistPolynomial
    (IsPrimitiveRoot.coe_units_iff.1 hA) hS hC hp
  exact ⟨P, by rw [hpol]; exact hP⟩

variable (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hc : Surface.IsHumphriesSystem g c)
  (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
  (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
    (Surface.humphriesIndices g : Set ℕ)) = ⊤)
  {τ : ℕ → Surface.Mod o (∅ : Set S)}
  (hτ : ∀ i ∈ Surface.humphriesIndices g, Surface.IsDehnTwist o ∅ (c i) (τ i))
include hρ hm hA hc hsm htop hτ

/-- **Every mapping class has an implementer** if the twists of the Humphries system generate. -/
theorem exists_implementer
    (hgen : Subgroup.closure (τ '' (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    (f : Surface.diffeoGroup o (∅ : Set S)) : ∃ T, Intertwines s A f T :=
  s.exists_implementer_of_closure hρ hgen (fun _ ⟨i, hi, e⟩ _ hf' =>
    (s.exists_twist_implementer hρ hm hA hc hsm htop hi (hτ i hi) (hf'.trans e.symm)).imp
      fun _ h => h.1) f

/-- **Irreducibility at a prime.**  A subspace which all implementers map onto itself is zero or
the whole space. -/
theorem eq_bot_or_eq_top_of_implementers (hsurj : Surjective ρ) (hp : (2 * m + 1).Prime)
    (W : Submodule ℂ (BHMVSpace s ℂ A))
    (hW : ∀ f T, Intertwines s A f T → W.map T.toLinearMap = W) :
    W = ⊥ ∨ W = ⊤ := by
  let B : Subalgebra ℂ (Module.End ℂ (BHMVSpace s ℂ A)) :=
    { carrier := {T | ∀ w ∈ W, T w ∈ W}
      mul_mem' := fun {a b} ha hb w hw => ha _ (hb w hw)
      add_mem' := fun {a b} ha hb w hw => W.add_mem (ha w hw) (hb w hw)
      algebraMap_mem' := fun r w hw => W.smul_mem r hw }
  have hB : (⊤ : Subalgebra ℂ (Skein.SkeinAlgebra o ℂ A)) ≤ B.comap ρ := by
    rw [← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (τ i)
    obtain ⟨T, hT, hpol⟩ := s.exists_twist_implementer hρ hm hA hc hsm htop hi (hτ i hi) hf
    obtain ⟨P, hP⟩ := hpol hp
    show ρ _ ∈ B
    rw [← hP]
    refine Algebra.adjoin_le ?_ (aeval_mem_adjoin_singleton ℂ T.toLinearMap)
    rintro _ rfl w hw
    rw [← hW f T hT]
    exact Submodule.mem_map_of_mem hw
  refine or_iff_not_imp_left.2 fun hne => eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (BHMVSpace s ℂ A), φ v ≠ 0 :=
    not_forall.1 fun h => hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨x, hx⟩ := hsurj ((φ v)⁻¹ • φ.smulRight w)
  have h : ρ x v ∈ W := hB (Algebra.mem_top (x := x)) v hv
  rw [hx] at h
  simpa [hφ] using h

end WRT.HeegaardSplitting

end
