/-
Averaging maps of comodule algebras with a normalised integral.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.LinearCombination

/-!
# Averaging

Let `μ` be a normalised integral on a commutative Hopf algebra `H`, as for a linearly reductive
group `G`.  A linear map `f` between comodules averages to the equivariant map
`x ↦ ∑ f(x₀)₀ μ(f(x₀)₁ S x₁)`.  If `f` is a map of algebras and is equivariant modulo a square
zero ideal, then its average is again a map of algebras.

## Main results

* `RightComodule.coact_twistedReynolds`: the covariance of `m ↦ ∑ m₀ μ(m₁ u)` in `u`.
* `RightComodule.isEquivariant_averageMap`: averages are equivariant.
* `RightComodule.IsAlgebraCoaction.exists_equivariant_algHom_of_lift`: an equivariant algebra map lifts
  along a square-zero surjection as soon as an algebra map does.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra

namespace RightComodule

section Linear

variable {k H M N N' : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M]
  [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']

/-- `m ↦ ∑ m₀ μ(m₁ u)`, the Reynolds operator twisted by `u`. -/
def twistedReynolds (P : RightComodule k H M) (μ : H →ₗ[k] k) : H →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun u m ↦ P.reynolds (μ ∘ₗ LinearMap.mulRight k u) m)
    (fun u u' m ↦ by
      simp only [reynolds_apply]
      induction P.coact m with
      | zero => simp
      | tmul a b => simp [mul_add, add_smul]
      | add z z' hz hz' => simp only [map_add, hz, hz']; abel)
    (fun c u m ↦ by
      simp only [reynolds_apply]
      induction P.coact m with
      | zero => simp
      | tmul a b => simp [mul_smul]
      | add z z' hz hz' => simp only [map_add, hz, hz', smul_add])
    (fun u m m' ↦ by simp only [map_add])
    fun c u m ↦ by simp only [map_smul]

/-- The twisted Reynolds operator at an element. -/
theorem twistedReynolds_apply (P : RightComodule k H M) (μ : H →ₗ[k] k) (u : H) (m : M) :
    P.twistedReynolds μ u m =
      TensorProduct.rid k M ((μ ∘ₗ LinearMap.mulRight k u).lTensor M (P.coact m)) :=
  rfl

/-- An equivariant map commutes with the twisted Reynolds operators. -/
theorem IsEquivariant.twistedReynolds_apply {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) (μ : H →ₗ[k] k) (u : H) (m : M) :
    f (P.twistedReynolds μ u m) = Q.twistedReynolds μ u (f m) :=
  hf.reynolds_apply (μ ∘ₗ LinearMap.mulRight k u) m

/-- For an invariant functional, `∑ h₁ μ(h₂ u) = ∑ μ(h u₂) S u₁`. -/
theorem IsNormalizedIntegral.contract_mul {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {ι : Type*} {s : Finset ι} {l r : ι → H} {u : H}
    (hu : comul (R := k) u = ∑ i ∈ s, l i ⊗ₜ r i) (h : H) :
    TensorProduct.rid k H ((μ ∘ₗ LinearMap.mulRight k u).lTensor H (comul h)) =
      ∑ i ∈ s, μ (h * r i) • antipode k (l i) := by
  let T : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ μ.lTensor H
  have hTmul : ∀ (a : H) (z : H ⊗[k] H), T ((a ⊗ₜ 1) * z) = a * T z := fun a z ↦ by
    induction z with
    | zero => simp
    | tmul b c => simp [T]
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
  have hTu : ∀ z : H ⊗[k] H, T (z * (1 ⊗ₜ u)) =
      TensorProduct.rid k H ((μ ∘ₗ LinearMap.mulRight k u).lTensor H z) := fun z ↦ by
    induction z with
    | zero => simp
    | tmul b c => simp [T]
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz']
  rw [← hTu, ← sum_antipode_tmul_mul_comul hu, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, hTmul, ← Bialgebra.comul_mul,
    show T (comul (h * r i)) = μ (h * r i) • (1 : H) from hμ.contract _]
  simp

/-- The covariance of the twisted Reynolds operator. -/
theorem coact_twistedReynolds (P : RightComodule k H M) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {ι : Type*} {s : Finset ι} {l r : ι → H} {u : H}
    (hu : comul (R := k) u = ∑ i ∈ s, l i ⊗ₜ r i) (m : M) :
    P.coact (P.twistedReynolds μ u m) =
      ∑ i ∈ s, P.twistedReynolds μ (r i) m ⊗ₜ antipode k (l i) := by
  simp only [twistedReynolds_apply]
  rw [← rid_lTensor_rTensor, rid_lTensor_tensor, assoc_rTensor_coact,
    ← LinearMap.lTensor_comp_apply]
  induction P.coact m with
  | zero => simp
  | tmul x h =>
    simp [hμ.contract_mul hu h, tmul_sum, tmul_smul, ← smul_tmul']
  | add z z' hz hz' => simp only [map_add, hz, hz', add_tmul, Finset.sum_add_distrib]

/-- The bilinear map `(x, h) ↦ ∑ f(x)₀ μ(f(x)₁ S h)`. -/
def averageForm (Q : RightComodule k H N) (μ : H →ₗ[k] k) (f : M →ₗ[k] N) :
    M ⊗[k] H →ₗ[k] N :=
  TensorProduct.lift ((Q.twistedReynolds μ ∘ₗ antipode k).flip ∘ₗ f)

/-- The averaging form on a pure tensor. -/
@[simp]
theorem averageForm_tmul (Q : RightComodule k H N) (μ : H →ₗ[k] k) (f : M →ₗ[k] N) (x : M)
    (h : H) : Q.averageForm μ f (x ⊗ₜ h) = Q.twistedReynolds μ (antipode k h) (f x) := by
  simp [averageForm]

/-- The average `x ↦ ∑ f(x₀)₀ μ(f(x₀)₁ S x₁)` of a linear map between comodules. -/
def averageMap (P : RightComodule k H M) (Q : RightComodule k H N) (μ : H →ₗ[k] k)
    (f : M →ₗ[k] N) : M →ₗ[k] N :=
  Q.averageForm μ f ∘ₗ P.coact

/-- The average of a linear map is equivariant. -/
theorem isEquivariant_averageMap (P : RightComodule k H M) (Q : RightComodule k H N)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (f : M →ₗ[k] N) :
    P.IsEquivariant Q (P.averageMap Q μ f) := by
  have key : ∀ z : M ⊗[k] H, Q.coact (Q.averageForm μ f z) =
      (Q.averageForm μ f).rTensor H
        ((TensorProduct.assoc k M H H).symm ((comul (R := k)).lTensor M z)) := by
    intro z
    induction z with
    | zero => simp
    | tmul x h =>
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset (comul (R := k) h)
      rw [averageForm_tmul, Q.coact_twistedReynolds hμ
        (Hopf.comul_antipode_eq_sum s Prod.fst Prod.snd hs)]
      simp [hs, tmul_sum, antipode_antipode_of_commRing]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  refine LinearMap.ext fun m ↦ ?_
  simp only [averageMap, LinearMap.comp_apply, key, ← P.assoc_rTensor_coact,
    LinearEquiv.symm_apply_apply, LinearMap.rTensor_comp_apply]

/-- An equivariant map commutes with averaging. -/
theorem IsEquivariant.averageMap_comp {P : RightComodule k H M} {Q : RightComodule k H N}
    {Q' : RightComodule k H N'} {g : N →ₗ[k] N'} (hg : Q.IsEquivariant Q' g) (μ : H →ₗ[k] k)
    (f : M →ₗ[k] N) : g ∘ₗ P.averageMap Q μ f = P.averageMap Q' μ (g ∘ₗ f) := by
  rw [averageMap, averageMap, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun x h ↦ by simp [hg.twistedReynolds_apply]

/-- An equivariant map is its own average. -/
theorem IsEquivariant.averageMap_eq {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    P.averageMap Q μ f = f := by
  let φ : H ⊗[k] H →ₗ[k] k := μ ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H
  have key : ∀ z : M ⊗[k] H, P.averageForm μ LinearMap.id z =
      TensorProduct.rid k M
        (φ.lTensor M (TensorProduct.assoc k M H H (P.coact.rTensor H z))) := by
    intro z
    induction z with
    | zero => simp
    | tmul x h =>
      rw [averageForm_tmul, LinearMap.id_apply, RightComodule.twistedReynolds_apply,
        LinearMap.rTensor_tmul]
      induction P.coact x with
      | zero => simp
      | tmul a b => simp [φ]
      | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hid : P.averageMap P μ LinearMap.id = LinearMap.id := by
    refine LinearMap.ext fun m ↦ ?_
    have hφ : φ ∘ₗ (comul (R := k) (A := H)) = counit := LinearMap.ext fun h ↦ by
      simp [φ, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, hμ.map_one]
    rw [averageMap, LinearMap.comp_apply, key, P.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply,
      hφ]
    exact P.rid_lTensor_counit_coact m
  rw [← LinearMap.comp_id f, ← hf.averageMap_comp, hid]

end Linear

namespace IsAlgebraCoaction

variable {k H R A B B' : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [CommRing A] [CommRing B] [CommRing B'] [Algebra k R] [Algebra k A] [Algebra k B] [Algebra k B']
  [Algebra R A] [Algebra R B] [Algebra R B'] [IsScalarTower k R A] [IsScalarTower k R B]
  [IsScalarTower k R B']
  {P : RightComodule k H A} {Q : RightComodule k H B} {Q' : RightComodule k H B'}

/-- An equivariant algebra map into the quotient of a comodule algebra by a square-zero ideal
lifts to an equivariant algebra map once it lifts to some algebra map. -/
theorem exists_equivariant_algHom_of_lift (hP : P.IsAlgebraCoaction)
    (hQ : Q.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hPR : ∀ r : R, algebraMap R A r ∈ P.invariants)
    (hQR : ∀ r : R, algebraMap R B r ∈ Q.invariants)
    (π : B →ₐ[R] B') (hπ : Q.IsEquivariant Q' (π.restrictScalars k).toLinearMap)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (f₀ : A →ₐ[R] B)
    (hf : P.IsEquivariant Q' ((π.comp f₀).restrictScalars k).toLinearMap) :
    ∃ f : A →ₐ[R] B, P.IsEquivariant Q (f.restrictScalars k).toLinearMap ∧
      π.comp f = π.comp f₀ := by
  let g : A →ₗ[k] B := (f₀.restrictScalars k).toLinearMap
  let F : A →ₗ[k] B := P.averageMap Q μ g
  have hπF : ∀ a, π (F a) = π (f₀ a) := fun a ↦ by
    exact LinearMap.congr_fun ((hπ.averageMap_comp μ g).trans (hf.averageMap_eq hμ)) a
  -- `T ∘ Φ` is the average, for an algebra map `Φ`.
  let T : B ⊗[k] H →ₗ[k] B := (TensorProduct.rid k B).toLinearMap ∘ₗ μ.lTensor B
  have hT1 : ∀ b, T (b ⊗ₜ 1) = b := fun b ↦ by simp [T, hμ.map_one]
  have hTmul : ∀ (b : B) (z : B ⊗[k] H), T ((b ⊗ₜ 1) * z) = b * T z := fun b z ↦ by
    induction z with
    | zero => simp
    | tmul c h => simp [T]
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
  let Ψ : A ⊗[k] H →ₐ[k] B ⊗[k] H :=
    Algebra.TensorProduct.lift (hQ.algHom.comp (f₀.restrictScalars k))
      (Algebra.TensorProduct.includeRight.comp (antipodeAlgHom k H)) fun _ _ ↦ Commute.all _ _
  have hΨ : ∀ z, T (Ψ z) = Q.averageForm μ g z := fun z ↦ by
    induction z with
    | zero => simp
    | tmul x h =>
      simp only [Ψ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, algHom_apply,
        averageForm_tmul, twistedReynolds_apply, AlgHom.restrictScalars_apply]
      change T (Q.coact (f₀ x) * ((1 : B) ⊗ₜ antipode k h)) =
        TensorProduct.rid k B ((μ ∘ₗ LinearMap.mulRight k (antipode k h)).lTensor B
          (Q.coact (f₀ x)))
      induction Q.coact (f₀ x) with
      | zero => simp
      | tmul a b => simp [T]
      | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']
    | add z z' hz hz' => simp only [map_add, hz, hz']
  let Φ : A →ₐ[k] B ⊗[k] H := Ψ.comp hP.algHom
  have hF : ∀ a, F a = T (Φ a) := fun a ↦ (hΨ _).symm
  -- `Φ` is `F ⊗ 1` modulo the kernel, whose elements multiply to zero.
  let πk : B →ₗ[k] B' := (π.restrictScalars k).toLinearMap
  have hex : Function.Exact (LinearMap.ker πk).subtype πk :=
    LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hexH : Function.Exact ((LinearMap.ker πk).subtype.rTensor H) (πk.rTensor H) :=
    Module.Flat.rTensor_exact H hex
  have hmap : ∀ y z, πk.rTensor H y = 0 → πk.rTensor H z = 0 → y * z = 0 := by
    intro y z hy hz
    obtain ⟨y, rfl⟩ := (hexH y).mp hy
    obtain ⟨z, rfl⟩ := (hexH z).mp hz
    clear hy hz
    induction y with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, add_mul, hy, hy', add_zero]
    | tmul a b =>
      induction z with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, mul_add, hz, hz', add_zero]
      | tmul c d =>
        have : (a : B) * c ∈ RingHom.ker π.toRingHom ^ 2 :=
          pow_two (RingHom.ker π.toRingHom) ▸ Ideal.mul_mem_mul a.2 c.2
        rw [hsq, Ideal.mem_bot] at this
        simp [this]
  have hred : ∀ a, πk.rTensor H (Φ a) = π (f₀ a) ⊗ₜ 1 := by
    intro a
    have h1 : ∀ z, πk.rTensor H (Ψ z) =
        LinearMap.lTensor B' (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H)
          (TensorProduct.assoc k B' H H ((Q'.coact ∘ₗ πk ∘ₗ g).rTensor H z)) := by
      intro z
      induction z with
      | zero => simp
      | tmul x h =>
        simp only [Ψ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, algHom_apply,
          LinearMap.rTensor_tmul, LinearMap.comp_apply]
        change πk.rTensor H (Q.coact (f₀ x) * ((1 : B) ⊗ₜ antipode k h)) = _
        rw [show Q'.coact (πk (g x)) = πk.rTensor H (Q.coact (f₀ x)) from (hπ.apply _).symm]
        induction Q.coact (f₀ x) with
        | zero => simp
        | tmul c d => simp
        | add y y' hy hy' => simp only [add_mul, map_add, add_tmul, hy, hy']
      | add z z' hz hz' => simp only [map_add, hz, hz']
    have h2 : Q'.coact ∘ₗ πk ∘ₗ g = (πk ∘ₗ g).rTensor H ∘ₗ P.coact := hf.symm
    show πk.rTensor H (Ψ (P.coact a)) = _
    rw [h1, h2, LinearMap.rTensor_comp_apply]
    have h3 : ∀ w : (A ⊗[k] H) ⊗[k] H,
        TensorProduct.assoc k B' H H (((πk ∘ₗ g).rTensor H).rTensor H w) =
          (πk ∘ₗ g).rTensor (H ⊗[k] H) (TensorProduct.assoc k A H H w) := fun w ↦ by
      induction w with
      | zero => simp
      | tmul y h =>
        induction y with
        | zero => simp
        | tmul c d => simp
        | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
      | add w w' hw hw' => simp only [map_add, hw, hw']
    rw [h3, P.assoc_rTensor_coact]
    have h4 : ∀ h : H, (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H) (comul h) =
        counit (R := k) h • (1 : H) := fun h ↦ by
      simp [mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← P.rid_lTensor_counit_coact a]
    induction P.coact a with
    | zero => simp
    | tmul c d =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, h4, LinearMap.comp_apply,
        tmul_smul, smul_tmul', TensorProduct.rid_tmul]
      congr 1
      exact (map_smul (πk ∘ₗ g) _ c).symm
    | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
  let d : A → B ⊗[k] H := fun a ↦ Φ a - F a ⊗ₜ 1
  have hd : ∀ a, πk.rTensor H (d a) = 0 := fun a ↦ by
    rw [map_sub, hred, LinearMap.rTensor_tmul]
    exact sub_eq_zero.mpr (by rw [show πk (F a) = π (f₀ a) from hπF a])
  have hTd : ∀ a, T (d a) = 0 := fun a ↦ by rw [map_sub, ← hF, hT1, sub_self]
  have hFmul : ∀ a b, F (a * b) = F a * F b := fun a b ↦ by
    have hab : Φ (a * b) = (F a ⊗ₜ 1) * (F b ⊗ₜ 1) + (F a ⊗ₜ 1) * d b + (F b ⊗ₜ 1) * d a := by
      rw [map_mul]
      have := hmap _ _ (hd a) (hd b)
      simp only [d] at this ⊢
      linear_combination this
    rw [hF, hab, map_add, map_add, hTmul, hTmul, hTmul, hTd, hTd, hT1, mul_zero, mul_zero,
      add_zero, add_zero]
  have hFR : ∀ r, F (algebraMap R A r) = algebraMap R B r := fun r ↦ by
    rw [hF]
    show T (Ψ (P.coact (algebraMap R A r))) = _
    rw [mem_invariants.mp (hPR r)]
    simp [Ψ, mem_invariants.mp (hQR r), T, hμ.map_one]
  refine ⟨{ toFun := F
            map_one' := by simpa using hFR 1
            map_mul' := hFmul
            map_zero' := map_zero F
            map_add' := map_add F
            commutes' := hFR }, ?_, AlgHom.ext hπF⟩
  exact P.isEquivariant_averageMap Q hμ g

end IsAlgebraCoaction

end RightComodule
