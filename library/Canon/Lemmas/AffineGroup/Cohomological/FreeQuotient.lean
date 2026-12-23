import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.AffineGroup.Torsor.Basic
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Free actions with a total integral

A total integral `φ` gives a projection `a ↦ ∑ φ (S a₁) a₀` of a comodule algebra `A` onto its
invariants `B`, linear over them.  If the action is free, the values of the shear map expand every
element by this projection, so `A` is a projective `B`-module and `Spec A → Spec B` is a torsor.

## Main results

* `RightComodule.IsAlgebraCoaction.integralProjection`: the projection.
* `RightComodule.IsAlgebraCoaction.isTorsor_invariantSubalgebra_of_isTotalIntegral`: the torsor.
* `RightComodule.IsAlgebraCoaction.surjective_shear_of_isEquivariant`: freeness pulls back along
  equivariant maps.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- In a commutative Hopf algebra, `∑ (1 ⊗ g₁) Δ (S g₂) = S g ⊗ 1`. -/
theorem sum_tmul_mul_comul_antipode {ι : Type*} {s : Finset ι} {l r : ι → H} {g : H}
    (hg : comul (R := k) g = ∑ i ∈ s, l i ⊗ₜ r i) :
    ∑ i ∈ s, ((1 : H) ⊗ₜ[k] l i) * comul (HopfAlgebra.antipode k (r i)) =
      HopfAlgebra.antipode k g ⊗ₜ 1 := by
  let W : H ⊗[k] H →ₐ[k] H ⊗[k] H := (Algebra.TensorProduct.comm k H H).toAlgHom.comp
    (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k H) (HopfAlgebra.antipodeAlgHom k H))
  have hW : ∀ g : H, W (comul g) = comul (HopfAlgebra.antipode k g) := fun g ↦ by
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset (comul (R := k) g)
    rw [Hopf.comul_antipode_eq_sum _ _ _ ht, ht, map_sum]
    simp [W]
  have := congrArg W (sum_antipode_tmul_mul_comul hg)
  simp only [map_sum, map_mul, hW] at this
  simpa [W, antipode_antipode_of_commRing] using this

/-- The contraction `a ⊗ g ↦ a φ (S g)`. -/
def antipodeContraction (φ : H →ₗ[k] A) : A ⊗[k] H →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (φ ∘ₗ HopfAlgebra.antipode k).lTensor A

/-- The contraction of a pure tensor. -/
@[simp]
theorem antipodeContraction_tmul (φ : H →ₗ[k] A) (a : A) (g : H) :
    antipodeContraction φ (a ⊗ₜ g) = a * φ (HopfAlgebra.antipode k g) := by
  simp [antipodeContraction]

/-- The contraction is linear over the algebra. -/
theorem antipodeContraction_mul (φ : H →ₗ[k] A) (a : A) (z : A ⊗[k] H) :
    antipodeContraction φ ((a ⊗ₜ 1) * z) = a * antipodeContraction φ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x g => simp [mul_assoc]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- The map `x ↦ ∑ x₀ φ (S x₁)` of a total integral takes invariant values. -/
theorem antipodeContraction_coact_mem_invariants (hP : P.IsAlgebraCoaction) {φ : H →ₗ[k] A}
    (hφ : P.IsTotalIntegral φ) (x : A) :
    antipodeContraction φ (P.coact x) ∈ P.invariants := by
  let G : H ⊗[k] H →ₗ[k] H ⊗[k] H := LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map (TensorProduct.mk k H H 1) (comul (R := k) ∘ₗ HopfAlgebra.antipode k)
  have hG : ∀ g : H, G (comul g) = HopfAlgebra.antipode k g ⊗ₜ 1 := fun g ↦ by
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (comul (R := k) g)
    rw [← sum_tmul_mul_comul_antipode hs, hs, map_sum]
    simp [G]
  let Ξ : A ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] H := LinearMap.mul' k (A ⊗[k] H) ∘ₗ
    TensorProduct.map ((TensorProduct.mk k A H).flip 1) (φ.rTensor H ∘ₗ G)
  have hc : ∀ (c : H) (z : H ⊗[k] H),
      φ.rTensor H ((1 ⊗ₜ c) * z) = (1 ⊗ₜ c) * φ.rTensor H z := fun c z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul u v => simp
  have hT : ∀ w, P.coact (antipodeContraction φ w) =
      Ξ (TensorProduct.assoc k A H H (P.coact.rTensor H w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a g =>
      have hφS : P.coact (φ (HopfAlgebra.antipode k g)) =
          φ.rTensor H (comul (HopfAlgebra.antipode k g)) :=
        (hφ.1.apply _).symm
      rw [antipodeContraction_tmul, hP.coact_mul, hφS, LinearMap.rTensor_tmul]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_mul, add_tmul, map_add, hx, hy]
      | tmul y c => simp [Ξ, G, hc, ← mul_assoc]
  rw [mem_invariants, hT, P.assoc_rTensor_coact]
  induction P.coact x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul y g => simp [Ξ, hG]

namespace IsAlgebraCoaction

variable {A' : Type*} [CommRing A'] [Algebra k A'] {P' : RightComodule k H A'}
  (hP : P.IsAlgebraCoaction) {φ : H →ₗ[k] A}

/-- An action mapping equivariantly to a free one is free. -/
theorem surjective_shear_of_isEquivariant (hP' : P'.IsAlgebraCoaction)
    (hfree : Function.Surjective hP.shear) (f : A →ₐ[k] A')
    (hf : P.IsEquivariant P' f.toLinearMap) : Function.Surjective hP'.shear := by
  refine hP'.surjective_shear_of_adjoin (s := Set.univ) (Algebra.adjoin_univ k H) fun h _ ↦ ?_
  obtain ⟨z, hz⟩ := hfree (1 ⊗ₜ h)
  obtain ⟨L, rfl⟩ := TensorProduct.exists_finset z
  refine ⟨∑ p ∈ L, f p.1 ⊗ₜ f p.2, ?_⟩
  have := congrArg (Algebra.TensorProduct.map f (AlgHom.id k H)) hz
  simp only [map_sum, shear_tmul, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_one] at this
  rw [map_sum, ← this]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [shear_tmul]
  exact congrArg _ (hf.apply p.2).symm

/-- The projection onto the invariants given by a total integral. -/
def integralProjection (hφ : P.IsTotalIntegral φ) :
    A →ₗ[hP.invariantSubalgebra] hP.invariantSubalgebra where
  toFun a := ⟨antipodeContraction φ (P.coact a), antipodeContraction_coact_mem_invariants hP hφ a⟩
  map_add' a a' := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' b a := Subtype.ext <| by
    show antipodeContraction φ (P.coact ((b : A) * a)) = (b : A) * antipodeContraction φ (P.coact a)
    rw [hP.coact_mul, mem_invariants.1 b.2, antipodeContraction_mul]

/-- The projection is the contraction of the coaction. -/
@[simp]
theorem coe_integralProjection (hφ : P.IsTotalIntegral φ) (a : A) :
    (hP.integralProjection hφ a : A) = antipodeContraction φ (P.coact a) :=
  rfl

/-- The projection fixes one. -/
theorem integralProjection_one (hφ : P.IsTotalIntegral φ) : hP.integralProjection hφ 1 = 1 :=
  Subtype.ext <| by
    rw [coe_integralProjection, hP.coact_one, Algebra.TensorProduct.one_def,
      antipodeContraction_tmul, HopfAlgebra.antipode_one, hφ.2, mul_one]
    rfl

/-- The coefficients of the coaction in a basis of the Hopf algebra, linear over the invariants. -/
def coactCoords {ι : Type*} (e : Module.Basis ι k H) : A →ₗ[hP.invariantSubalgebra] (ι →₀ A) :=
  ((Algebra.TensorProduct.basis A e).repr.toLinearMap.restrictScalars hP.invariantSubalgebra) ∘ₗ
    hP.invariantAlgHom.toLinearMap

/-- A coefficient is a contraction of the coaction. -/
theorem coactCoords_apply {ι : Type*} (e : Module.Basis ι k H) (a : A) (i : ι) :
    hP.coactCoords e a i = TensorProduct.rid k A ((e.coord i).lTensor A (P.coact a)) := by
  show (Algebra.TensorProduct.basis A e).repr (P.coact a) i = _
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul x g => simp [Algebra.smul_def, mul_comm]

/-- The coaction of a coefficient. -/
theorem coact_coactCoords {ι : Type*} (e : Module.Basis ι k H) (a : A) (i : ι) :
    P.coact (hP.coactCoords e a i) = ((TensorProduct.rid k H).toLinearMap ∘ₗ
      (e.coord i).lTensor H ∘ₗ comul (R := k) (A := H)).lTensor A (P.coact a) := by
  have h : ∀ v : A ⊗[k] H, P.coact (TensorProduct.rid k A ((e.coord i).lTensor A v)) =
      ((TensorProduct.rid k H).toLinearMap ∘ₗ (e.coord i).lTensor H).lTensor A
        (TensorProduct.assoc k A H H (P.coact.rTensor H v)) := fun v ↦ by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x g =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      induction P.coact x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, add_tmul, map_add, hx, hy]
      | tmul y c => simp
  rw [coactCoords_apply, h, P.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply]
  rfl

/-- For a free action a total integral expands every element: with
`∑ (uₗ ⊗ 1) ρ (vₗ) = 1 ⊗ S eᵢ` one has `a = ∑ R (vₗ aᵢ) uₗ`. -/
theorem sum_integralProjection_smul (hφ : P.IsTotalIntegral φ) {ι : Type*}
    (e : Module.Basis ι k H) {L : ι → Finset (A × A)}
    (hL : ∀ i, ∑ l ∈ L i, (l.1 ⊗ₜ[k] (1 : H)) * P.coact l.2 = 1 ⊗ₜ HopfAlgebra.antipode k (e i))
    (a : A) :
    ((hP.coactCoords e a).sum fun i y ↦
      ∑ l ∈ L i, hP.integralProjection hφ (l.2 * y) • l.1) = a := by
  let σ : A ⊗[k] H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.lift hP.algHom
    (Algebra.TensorProduct.includeRight.comp (HopfAlgebra.antipodeAlgHom k H))
    fun _ _ ↦ Commute.all _ _
  have hσ : σ (P.coact a) = a ⊗ₜ 1 := by
    let Ψ : A ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] H :=
      (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H).lTensor A
    have h₁ : ∀ w : A ⊗[k] H,
        σ w = Ψ (TensorProduct.assoc k A H H (P.coact.rTensor H w)) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x g =>
        simp only [σ, Algebra.TensorProduct.lift_tmul, algHom_apply, AlgHom.comp_apply,
          LinearMap.rTensor_tmul]
        induction P.coact x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_mul, add_tmul, map_add, hx, hy]
        | tmul y c => simp [Ψ]
    rw [h₁, P.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc,
      HopfAlgebra.mul_antipode_lTensor_comul]
    conv_rhs => rw [← P.rid_lTensor_counit_coact a]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    | tmul y c => simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  have hsum : P.coact a = (hP.coactCoords e a).sum fun i y ↦ y ⊗ₜ[k] e i := by
    conv_lhs => rw [← (Algebra.TensorProduct.basis A e).linearCombination_repr (P.coact a),
      Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coactCoords, smul_tmul']
  conv_rhs => rw [show a = antipodeContraction φ (a ⊗ₜ[k] (1 : H)) by simp [hφ.2], ← hσ, hsum,
    map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  beta_reduce
  have : σ (hP.coactCoords e a i ⊗ₜ[k] e i) =
      P.coact (hP.coactCoords e a i) * (1 ⊗ₜ HopfAlgebra.antipode k (e i)) := by
    simp [σ]
  rw [this, ← hL, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  show (hP.integralProjection hφ (l.2 * hP.coactCoords e a i) : A) * l.1 = _
  rw [coe_integralProjection, hP.coact_mul, mul_left_comm, antipodeContraction_mul,
    mul_comm (P.coact l.2), mul_comm l.1]

/-- The shear map of a free action with a total integral is bijective. -/
theorem bijective_shear_of_isTotalIntegral (hφ : P.IsTotalIntegral φ)
    (hfree : Function.Surjective hP.shear) : Function.Bijective hP.shear := by
  classical
  let e := Module.Basis.ofVectorSpace k H
  choose z hz using fun i ↦ hfree (1 ⊗ₜ HopfAlgebra.antipode k (e i))
  choose L hL using fun i ↦ TensorProduct.exists_finset (z i)
  have hLS : ∀ i, ∑ l ∈ L i, (l.1 ⊗ₜ[k] (1 : H)) * P.coact l.2 =
      1 ⊗ₜ HopfAlgebra.antipode k (e i) := fun i ↦ by simp [← hz i, hL i]
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, hfree⟩
  obtain ⟨U, rfl⟩ := TensorProduct.exists_finset w
  let Φ := fun i ↦ ((TensorProduct.rid k H).toLinearMap ∘ₗ (e.coord i).lTensor H ∘ₗ
    comul (R := k) (A := H)).lTensor A
  have hlin : ∀ i (x : A) (v : A ⊗[k] H), Φ i ((x ⊗ₜ 1) * v) = (x ⊗ₜ 1) * Φ i v := fun i x v ↦ by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
    | tmul a g => simp [Φ]
  have hterm : ∀ i b (p : A × A),
      p.1 * (hP.integralProjection hφ (b * hP.coactCoords e p.2 i) : A) =
        antipodeContraction φ (P.coact b * Φ i (hP.shear (p.1 ⊗ₜ p.2))) := fun i b p ↦ by
    rw [shear_tmul, hlin, mul_left_comm, antipodeContraction_mul, coe_integralProjection,
      hP.coact_mul, coact_coactCoords]
  have hzero : ∀ i b,
      ∑ p ∈ U, p.1 * (hP.integralProjection hφ (b * hP.coactCoords e p.2 i) : A) = 0 :=
    fun i b ↦ by
      simp only [hterm]
      rw [← map_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, hw, map_zero, mul_zero, map_zero]
  let I := U.biUnion fun p ↦ (hP.coactCoords e p.2).support
  calc ∑ p ∈ U, p.1 ⊗ₜ[hP.invariantSubalgebra] p.2
      = ∑ p ∈ U, ∑ i ∈ I, ∑ l ∈ L i,
          (hP.integralProjection hφ (l.2 * hP.coactCoords e p.2 i) • p.1) ⊗ₜ l.1 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' : ∑ i ∈ I, ∑ l ∈ L i,
            hP.integralProjection hφ (l.2 * hP.coactCoords e p.2 i) • l.1 = p.2 := by
          have hsub : (hP.coactCoords e p.2).support ⊆ I := fun i hi ↦
            Finset.mem_biUnion.2 ⟨p, hp, hi⟩
          refine Eq.trans ?_ (hP.sum_integralProjection_smul hφ e hLS p.2)
          clear_value I
          refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
          rw [Finsupp.notMem_support_iff.1 hi]
          simp only [mul_zero, map_zero, zero_smul, Finset.sum_const_zero]
        conv_lhs => rw [← hp']
        simp only [tmul_sum, smul_tmul]
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← sum_tmul, show ∑ p ∈ U,
          hP.integralProjection hφ (l.2 * hP.coactCoords e p.2 i) • p.1 = 0 from ?_, zero_tmul]
        rw [← hzero i l.2]
        exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- The algebra of a free action with a total integral is projective over its invariants. -/
theorem projective_of_isTotalIntegral (hφ : P.IsTotalIntegral φ)
    (hfree : Function.Surjective hP.shear) : Module.Projective hP.invariantSubalgebra A := by
  classical
  let e := Module.Basis.ofVectorSpace k H
  choose z hz using fun i ↦ hfree (1 ⊗ₜ HopfAlgebra.antipode k (e i))
  choose L hL using fun i ↦ TensorProduct.exists_finset (z i)
  have hLS : ∀ i, ∑ l ∈ L i, (l.1 ⊗ₜ[k] (1 : H)) * P.coact l.2 =
      1 ⊗ₜ HopfAlgebra.antipode k (e i) := fun i ↦ by simp [← hz i, hL i]
  refine ⟨⟨Finsupp.lsum hP.invariantSubalgebra (fun i ↦ ∑ l ∈ L i,
    Finsupp.lsingle l.1 ∘ₗ hP.integralProjection hφ ∘ₗ
      LinearMap.mulLeft hP.invariantSubalgebra l.2) ∘ₗ hP.coactCoords e, fun a ↦ ?_⟩⟩
  rw [LinearMap.comp_apply, Finsupp.lsum_apply, map_finsuppSum]
  refine Eq.trans ?_ (hP.sum_integralProjection_smul hφ e hLS a)
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [LinearMap.sum_apply, map_sum, Finsupp.linearCombination_single]

/-- A free action with a total integral makes an affine scheme a torsor over the spectrum of the
invariants. -/
theorem isTorsor_invariantSubalgebra_of_isTotalIntegral (hφ : P.IsTotalIntegral φ)
    (hfree : Function.Surjective hP.shear) : hP.IsTorsor hP.invariantSubalgebra := by
  have := hP.projective_of_isTotalIntegral hφ hfree
  refine ⟨fun b ↦ b.2, ?_, ?_⟩
  · refine Module.FaithfullyFlat.iff_flat_and_lTensor_faithful _ _ |>.2
      ⟨inferInstance, fun N _ _ hN ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    refine nontrivial_of_ne ((1 : A) ⊗ₜ[hP.invariantSubalgebra] n) 0 fun h ↦ hn ?_
    simpa [hP.integralProjection_one hφ] using
      congrArg (fun w ↦ TensorProduct.lid hP.invariantSubalgebra N
        ((hP.integralProjection hφ).rTensor N w)) h
  · convert hP.bijective_shear_of_isTotalIntegral hφ hfree using 1
    funext w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact (hP.relShear_tmul _ a b).trans (hP.shear_tmul a b).symm
    | add x y hx hy => simp only [map_add, hx, hy]

end IsAlgebraCoaction

end RightComodule
