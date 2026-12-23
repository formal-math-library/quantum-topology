/-
Braidings for some of the simple roots, and their composition over orthogonal sets of roots.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.CartanSwap

/-!
# Partial braidings

A partial braiding of `M` and `N` for a set `J` of simple roots is a map `M ⊗ N → N ⊗ M` that
commutes with `𝔥` and the generators of `J` and is the Cartan swap on the tensors whose first
factor is killed by the `E j`, `j` in `J`. For orthogonal sets `J`, `J'` partial braidings `f`, `g`
give the partial braiding `f ∘ cartanUnswap ∘ g` of their union.

## Main results

* `DefectTQFT.FockRosly.IsPartialBraiding.union`
* `DefectTQFT.FockRosly.exists_isPartialBraiding_univ`
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (M N : HadicWeightRep Λ B α)

/-- A map `M ⊗ N → N ⊗ M` is a braiding for the simple roots in `J`. -/
structure IsPartialBraiding (J : Set ι) (f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M) : Prop where
  /-- It commutes with the Cartan subalgebra. -/
  comm_H : ∀ x, f ∘ₗ tensorH M N x = tensorH N M x ∘ₗ f
  /-- It commutes with the `E j`. -/
  comm_E : ∀ j ∈ J, f ∘ₗ tensorE M N j = tensorE N M j ∘ₗ f
  /-- It commutes with the `F j`. -/
  comm_F : ∀ j ∈ J, f ∘ₗ tensorF M N j = tensorF N M j ∘ₗ f
  /-- It is the Cartan swap on the tensors with a singular first factor. -/
  apply_singular : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
    IsSingular M J v → w ∈ weightSpace N.H m →
      f (v ⊗ₜ[ℂ⟦X⟧] w) = cartanSwap M N (v ⊗ₜ[ℂ⟦X⟧] w)

variable {M N}

omit [DecidableEq ι] in
/-- Orthogonal simple roots are different. -/
theorem ne_of_orth {j k : ι} (h : B (α j) (α k) = 0) : j ≠ k := by
  rintro rfl
  exact IsCartanForm.root_self_ne_zero (B := B) j h

omit [DecidableEq ι] in
/-- Orthogonality of simple roots is symmetric. -/
theorem orth_symm {j k : ι} (h : B (α j) (α k) = 0) : B (α k) (α j) = 0 := by
  rw [(IsCartanForm.isSymm (B := B) (α := α)).eq]
  exact h

omit [DecidableEq ι] in
/-- Orthogonal simple roots pair to zero. -/
theorem pairing_eq_zero {j k : ι} (h : B (α j) (α k) = 0) : pairing B (α j) (α k) = 0 := by
  rw [pairing, h, orth_symm h, add_zero, zero_div]

/-- The quantum Serre element with exponent one is the commutator. -/
theorem qSerre_one {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (q : ℂ⟦X⟧ˣ) (x y : A) :
    qSerre ℂ⟦X⟧ q 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

section Operators

variable (M)
variable {j k : ι} (h : B (α j) (α k) = 0)
include h

/-- The `E` of orthogonal roots commute. -/
theorem commute_E_E : Commute (M.E j) (M.E k) := by
  have h1 := M.serre_E j k (ne_of_orth h) 1 (by simp [pairing_eq_zero h])
  rw [qSerre_one] at h1
  exact sub_eq_zero.1 h1

/-- The `F` of orthogonal roots commute. -/
theorem commute_F_F : Commute (M.F j) (M.F k) := by
  have h1 := M.serre_F j k (ne_of_orth h) 1 (by simp [pairing_eq_zero h])
  rw [qSerre_one] at h1
  exact sub_eq_zero.1 h1

/-- An `E` and an `F` of different roots commute. -/
theorem commute_E_F : Commute (M.E j) (M.F k) :=
  LinearMap.ext fun x => E_F_comm_apply M (ne_of_orth h) x

/-- A `K` commutes with the `E` of an orthogonal root. -/
theorem commute_K_E : Commute (M.K (α j)) (M.E k) := by
  have h1 := K_mul_E M (α j) k
  rwa [pairing_comm, pairing_eq_zero h, hadicPow_zero, Units.val_one, one_smul] at h1

/-- A `K⁻¹` commutes with the `E` of an orthogonal root. -/
theorem commute_Kinv_E : Commute (M.K (-α j)) (M.E k) := by
  have h1 := K_mul_E M (-α j) k
  rwa [pairing_neg_right, pairing_comm, pairing_eq_zero h, neg_zero, hadicPow_zero, Units.val_one,
    one_smul] at h1

/-- A `K` commutes with the `F` of an orthogonal root. -/
theorem commute_K_F : Commute (M.K (α j)) (M.F k) := by
  have h1 := K_mul_F M (α j) k
  rwa [pairing_comm, pairing_eq_zero h, neg_zero, hadicPow_zero, Units.val_one, one_smul] at h1

/-- A `K⁻¹` commutes with the `F` of an orthogonal root. -/
theorem commute_Kinv_F : Commute (M.K (-α j)) (M.F k) := by
  have h1 := K_mul_F M (-α j) k
  rwa [pairing_neg_right, pairing_comm, pairing_eq_zero h, neg_zero, neg_zero, hadicPow_zero,
    Units.val_one, one_smul] at h1

end Operators

/-- Sums of two tensor products of operators commute when the factors do. -/
theorem commute_map_add {a c a' c' : Module.End ℂ⟦X⟧ M.M} {b d b' d' : Module.End ℂ⟦X⟧ N.M}
    (haa : Commute a a') (hac : Commute a c') (hca : Commute c a') (hcc : Commute c c')
    (hbb : Commute b b') (hbd : Commute b d') (hdb : Commute d b') (hdd : Commute d d') :
    Commute (TensorProduct.map a b + TensorProduct.map c d)
      (TensorProduct.map a' b' + TensorProduct.map c' d') := by
  have key : ∀ {a a' : Module.End ℂ⟦X⟧ M.M} {b b' : Module.End ℂ⟦X⟧ N.M},
      Commute a a' → Commute b b' →
        Commute (TensorProduct.map a b) (TensorProduct.map a' b') := fun {a a' b b'} h h' => by
    change _ * _ = _ * _
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h.eq, h'.eq]
  exact ((key haa hbb).add_right (key hac hbd)).add_left ((key hca hdb).add_right (key hcc hdd))

section Coproducts

variable (M N) {j k : ι} (h : B (α k) (α j) = 0)
include h

/-- The coproduct of `E k` commutes with that of an orthogonal `F j`. -/
theorem commute_tensorE_tensorF : Commute (tensorE M N k) (tensorF M N j) :=
  commute_map_add (commute_E_F M h) (commute_Kinv_E M (orth_symm h)).symm (Commute.one_left _)
    (Commute.one_left _) (Commute.one_right _) (commute_K_F N h) (Commute.one_right _)
    (commute_E_F N h)

/-- The coproduct of `F k` commutes with that of an orthogonal `F j`. -/
theorem commute_tensorF_tensorF : Commute (tensorF M N k) (tensorF M N j) :=
  commute_map_add (commute_F_F M h) (commute_Kinv_F M (orth_symm h)).symm (commute_Kinv_F M h)
    (K_mul_K M _ _) (Commute.one_left _) (Commute.one_left _) (Commute.one_right _)
    (commute_F_F N h)

/-- The coproduct of `E k` commutes with that at `q⁻¹` of an orthogonal `F j`. -/
theorem commute_tensorE_tensorFInv : Commute (tensorE M N k) (tensorFInv M N j) :=
  commute_map_add (commute_E_F M h) (commute_K_E M (orth_symm h)).symm (Commute.one_left _)
    (Commute.one_left _) (Commute.one_right _) (commute_K_F N h) (Commute.one_right _)
    (commute_E_F N h)

/-- The coproduct of `F k` commutes with that at `q⁻¹` of an orthogonal `F j`. -/
theorem commute_tensorF_tensorFInv : Commute (tensorF M N k) (tensorFInv M N j) :=
  commute_map_add (commute_F_F M h) (commute_K_F M (orth_symm h)).symm (commute_Kinv_F M h)
    (K_mul_K M _ _) (Commute.one_left _) (Commute.one_left _) (Commute.one_right _)
    (commute_F_F N h)

/-- The coproduct at `q⁻¹` of `E k` commutes with that of an orthogonal `F j`. -/
theorem commute_tensorEInv_tensorF : Commute (tensorEInv M N k) (tensorF M N j) :=
  commute_map_add (commute_E_F M h) (commute_Kinv_E M (orth_symm h)).symm (Commute.one_left _)
    (Commute.one_left _) (Commute.one_right _) (commute_Kinv_F N h) (Commute.one_right _)
    (commute_E_F N h)

/-- The coproduct at `q⁻¹` of `F k` commutes with that of an orthogonal `F j`. -/
theorem commute_tensorFInv_tensorF : Commute (tensorFInv M N k) (tensorF M N j) :=
  commute_map_add (commute_F_F M h) (commute_Kinv_F M (orth_symm h)).symm (commute_K_F M h)
    (K_mul_K M _ _) (Commute.one_left _) (Commute.one_left _) (Commute.one_right _)
    (commute_F_F N h)

end Coproducts

namespace IsPartialBraiding

variable {J J' : Set ι} {f g : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M}

/-- A partial braiding is the Cartan swap on a singular weight vector times any vector. -/
theorem apply_singular_any (hf : IsPartialBraiding M N J f) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hs : IsSingular M J v) (w : N.M) :
    f (v ⊗ₜ[ℂ⟦X⟧] w) = cartanSwap M N (v ⊗ₜ[ℂ⟦X⟧] w) :=
  LinearMap.congr_fun
    (ext_of_iSup_weightSpace N.iSup_weightSpace (f := f ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v)
      (g := cartanSwap M N ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v)
      fun m w hw => hf.apply_singular l m v w hv hs hw) w

/-- A partial braiding intertwines two operators that commute with the coproducts of the `F j` as
soon as it does so on the tensors with a singular first factor. -/
theorem comp_eq_of_commute (hf : IsPartialBraiding M N J f)
    {A : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)} {A' : Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M)}
    (hA : ∀ j ∈ J, Commute A (tensorF M N j)) (hA' : ∀ j ∈ J, Commute A' (tensorF N M j))
    (hs : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      IsSingular M J v → w ∈ weightSpace N.H m →
        f (A (v ⊗ₜ[ℂ⟦X⟧] w)) = A' (cartanSwap M N (v ⊗ₜ[ℂ⟦X⟧] w))) :
    f ∘ₗ A = A' ∘ₗ f := by
  refine ext_of_singular J (T := fun j => tensorF N M j) (fun j hj => LinearMap.ext fun z => ?_)
    (fun j hj => LinearMap.ext fun z => ?_) fun l m v w hv hsv hw => ?_
  · have h1 := LinearMap.congr_fun (hA j hj).eq z
    simp only [Module.End.mul_apply] at h1
    simp only [LinearMap.comp_apply, h1]
    exact LinearMap.congr_fun (hf.comm_F j hj) _
  · simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun (hf.comm_F j hj) z
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    exact LinearMap.congr_fun (hA' j hj).eq _
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hs l m v w hv hsv hw,
      hf.apply_singular l m v w hv hsv hw]

/-- Conjugated by the Cartan swap, an operator that commutes with the coproduct at `q⁻¹` of `F j`
commutes with the coproduct of `F j`. -/
theorem commute_conj_cartanSwap {A : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)} {j : ι}
    (hA : Commute A (tensorFInv M N j)) :
    Commute (cartanSwap M N ∘ₗ A ∘ₗ cartanUnswap M N) (tensorF N M j) := by
  refine LinearMap.ext fun z => ?_
  have h1 := LinearMap.congr_fun (cartanSwap_comp_tensorFInv M N j) (cartanUnswap M N z)
  have h2 := LinearMap.congr_fun (cartanSwap_comp_tensorFInv M N j) (A (cartanUnswap M N z))
  have h3 := LinearMap.congr_fun hA.eq (cartanUnswap M N z)
  simp only [LinearMap.comp_apply, cartanSwap_cartanUnswap, Module.End.mul_apply] at h1 h2 h3
  simp only [Module.End.mul_apply, LinearMap.comp_apply, ← h1, cartanUnswap_cartanSwap, h3, h2]

/-- For orthogonal sets of roots, `g` a partial braiding of `J'` and `A` an operator of a root in
`J`, the composite of `g` with the inverse Cartan swap commutes with `A`. -/
theorem unswap_comp_comm (hg : IsPartialBraiding M N J' g)
    {A : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)} (hA : ∀ j ∈ J', Commute A (tensorF M N j))
    (hA' : ∀ j ∈ J', Commute A (tensorFInv M N j))
    (hs : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      IsSingular M J' v → w ∈ weightSpace N.H m →
        g (A (v ⊗ₜ[ℂ⟦X⟧] w)) = cartanSwap M N (A (v ⊗ₜ[ℂ⟦X⟧] w)))
    (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    cartanUnswap M N (g (A z)) = A (cartanUnswap M N (g z)) := by
  have h := hg.comp_eq_of_commute (A' := cartanSwap M N ∘ₗ A ∘ₗ cartanUnswap M N) hA
    (fun j hj => commute_conj_cartanSwap (hA' j hj))
    (fun l m v w hv hsv hw => by simp [hs l m v w hv hsv hw])
  have h1 := LinearMap.congr_fun h z
  simp only [LinearMap.comp_apply] at h1
  rw [h1, cartanUnswap_cartanSwap]

/-- For orthogonal sets of roots, `f` a partial braiding of `J` and `A`, `A'` the operators of a
root in `J'` that the Cartan swap exchanges, the composite of the inverse Cartan swap with `f`
commutes with `A'`. -/
theorem comp_unswap_comm (hf : IsPartialBraiding M N J f)
    {A : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)} {A' : Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M)}
    (hAA' : cartanSwap M N ∘ₗ A = A' ∘ₗ cartanSwap M N)
    (hA : ∀ j ∈ J, Commute A (tensorF M N j)) (hA' : ∀ j ∈ J, Commute A' (tensorF N M j))
    (hs : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      IsSingular M J v → w ∈ weightSpace N.H m →
        f (A (v ⊗ₜ[ℂ⟦X⟧] w)) = cartanSwap M N (A (v ⊗ₜ[ℂ⟦X⟧] w)))
    (z : N.M ⊗[ℂ⟦X⟧] M.M) :
    f (cartanUnswap M N (A' z)) = A' (f (cartanUnswap M N z)) := by
  have h := hf.comp_eq_of_commute hA hA'
    (fun l m v w hv hsv hw => (hs l m v w hv hsv hw).trans (LinearMap.congr_fun hAA' _))
  have h1 := LinearMap.congr_fun hAA' (cartanUnswap M N z)
  simp only [LinearMap.comp_apply, cartanSwap_cartanUnswap] at h1
  rw [← h1, cartanUnswap_cartanSwap]
  exact LinearMap.congr_fun h _

/-- A weight vector killed by some of the `E` stays so under the `E` of an orthogonal root. -/
theorem isSingular_E {k : ι} (h : ∀ j ∈ J, B (α j) (α k) = 0) {v : M.M} (hs : IsSingular M J v) :
    IsSingular M J (M.E k v) := fun j hj => by
  rw [← Module.End.mul_apply, (commute_E_E M (h j hj)).eq, Module.End.mul_apply, hs j hj, map_zero]

/-- A weight vector killed by some of the `E` stays so under the `F` of an orthogonal root. -/
theorem isSingular_F {k : ι} (h : ∀ j ∈ J, B (α j) (α k) = 0) {v : M.M} (hs : IsSingular M J v) :
    IsSingular M J (M.F k v) := fun j hj => by
  rw [← Module.End.mul_apply, (commute_E_F M (h j hj)).eq, Module.End.mul_apply, hs j hj, map_zero]

variable (hf : IsPartialBraiding M N J f) {k : ι} (h : ∀ j ∈ J, B (α j) (α k) = 0)
include hf h

/-- On singular tensors a partial braiding is the Cartan swap also after the coproduct of an
orthogonal `E`, or after that at `q⁻¹`. -/
theorem apply_map_E {l : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M} (hv : v ∈ weightSpace M.H l)
    (hs : IsSingular M J v) (μ : Module.Dual ℂ 𝔥) :
    f ((TensorProduct.map (M.E k) (N.K μ) + TensorProduct.map 1 (N.E k) :
        Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) (v ⊗ₜ[ℂ⟦X⟧] w)) =
      cartanSwap M N
        ((TensorProduct.map (M.E k) (N.K μ) + TensorProduct.map 1 (N.E k) :
        Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) (v ⊗ₜ[ℂ⟦X⟧] w)) := by
  simp only [LinearMap.add_apply, map_tmul, Module.End.one_apply, map_add,
    hf.apply_singular_any (E_mem_weightSpace M k hv) (isSingular_E h hs),
    hf.apply_singular_any hv hs]

/-- On singular tensors a partial braiding is the Cartan swap also after the coproduct of an
orthogonal `F`, or after that at `q⁻¹`. -/
theorem apply_map_F {l : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M} (hv : v ∈ weightSpace M.H l)
    (hs : IsSingular M J v) (μ : Module.Dual ℂ 𝔥) :
    f ((TensorProduct.map (M.F k) 1 + TensorProduct.map (M.K μ) (N.F k) :
        Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) (v ⊗ₜ[ℂ⟦X⟧] w)) =
      cartanSwap M N
        ((TensorProduct.map (M.F k) 1 + TensorProduct.map (M.K μ) (N.F k) :
        Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) (v ⊗ₜ[ℂ⟦X⟧] w)) := by
  simp only [LinearMap.add_apply, map_tmul, Module.End.one_apply, map_add, M.K_apply μ l v hv,
    ← smul_tmul', map_smul,
    hf.apply_singular_any (F_mem_weightSpace M k hv) (isSingular_F h hs),
    hf.apply_singular_any hv hs]

omit h in
/-- **Partial braidings compose over orthogonal sets of roots.** -/
theorem union (hg : IsPartialBraiding M N J' g) (horth : ∀ j ∈ J, ∀ j' ∈ J', B (α j) (α j') = 0) :
    IsPartialBraiding M N (J ∪ J') (f ∘ₗ cartanUnswap M N ∘ₗ g) := by
  have horth' : ∀ j' ∈ J', ∀ j ∈ J, B (α j') (α j) = 0 := fun j' hj' j hj =>
    orth_symm (horth j hj j' hj')
  constructor
  · intro x
    refine LinearMap.ext fun z => ?_
    have h1 := LinearMap.congr_fun (cartanSwap_comp_tensorH M N x) (cartanUnswap M N (g z))
    have h2 := LinearMap.congr_fun (hg.comm_H x) z
    simp only [LinearMap.comp_apply, cartanSwap_cartanUnswap] at h1 h2
    simp only [LinearMap.comp_apply]
    rw [h2, ← h1, cartanUnswap_cartanSwap]
    exact LinearMap.congr_fun (hf.comm_H x) _
  · rintro k (hk | hk) <;> refine LinearMap.ext fun z => ?_ <;> simp only [LinearMap.comp_apply]
    · rw [hg.unswap_comp_comm (fun j hj => commute_tensorE_tensorF M N (horth k hk j hj))
        (fun j hj => commute_tensorE_tensorFInv M N (horth k hk j hj))
        (fun l m v w hv hs _ => hg.apply_map_E (fun j hj => horth' j hj k hk) hv hs _)]
      exact LinearMap.congr_fun (hf.comm_E k hk) _
    · have h2 := LinearMap.congr_fun (hg.comm_E k hk) z
      simp only [LinearMap.comp_apply] at h2
      rw [h2]
      exact hf.comp_unswap_comm (cartanSwap_comp_tensorEInv M N k)
        (fun j hj => commute_tensorEInv_tensorF M N (horth' k hk j hj))
        (fun j hj => commute_tensorE_tensorF N M (horth' k hk j hj))
        (fun l m v w hv hs _ => hf.apply_map_E (fun j hj => horth j hj k hk) hv hs _) _
  · rintro k (hk | hk) <;> refine LinearMap.ext fun z => ?_ <;> simp only [LinearMap.comp_apply]
    · rw [hg.unswap_comp_comm (fun j hj => commute_tensorF_tensorF M N (horth k hk j hj))
        (fun j hj => commute_tensorF_tensorFInv M N (horth k hk j hj))
        (fun l m v w hv hs _ => hg.apply_map_F (fun j hj => horth' j hj k hk) hv hs _)]
      exact LinearMap.congr_fun (hf.comm_F k hk) _
    · have h2 := LinearMap.congr_fun (hg.comm_F k hk) z
      simp only [LinearMap.comp_apply] at h2
      rw [h2]
      exact hf.comp_unswap_comm (cartanSwap_comp_tensorFInv M N k)
        (fun j hj => commute_tensorFInv_tensorF M N (horth' k hk j hj))
        (fun j hj => commute_tensorF_tensorF N M (horth' k hk j hj))
        (fun l m v w hv hs _ => hf.apply_map_F (fun j hj => horth j hj k hk) hv hs _) _
  · intro l m v w hv hs hw
    simp only [LinearMap.comp_apply,
      hg.apply_singular l m v w hv (fun j hj => hs j (Or.inr hj)) hw, cartanUnswap_cartanSwap,
      hf.apply_singular l m v w hv (fun j hj => hs j (Or.inl hj)) hw]

end IsPartialBraiding

variable (M N)

/-- The Cartan swap is the braiding of no roots. -/
theorem isPartialBraiding_empty : IsPartialBraiding M N ∅ (cartanSwap M N) where
  comm_H := cartanSwap_comp_tensorH M N
  comm_E _ h := absurd h (Set.notMem_empty _)
  comm_F _ h := absurd h (Set.notMem_empty _)
  apply_singular _ _ _ _ _ _ _ := rfl

/-- **Partial braidings of orthogonal classes of simple roots give a braiding of all of them.** -/
theorem exists_isPartialBraiding_univ [Finite ι] {κ : Type*} (cls : ι → κ)
    (horth : ∀ j k, cls j ≠ cls k → B (α j) (α k) = 0)
    (h : ∀ c, ∃ f, IsPartialBraiding M N {i | cls i = c} f) :
    ∃ f, IsPartialBraiding M N Set.univ f := by
  classical
  suffices key : ∀ s : Finset κ, ∃ f, IsPartialBraiding M N {i | cls i ∈ s} f by
    obtain ⟨f, hf⟩ := key (Set.finite_range cls).toFinset
    have he : {i | cls i ∈ (Set.finite_range cls).toFinset} = (Set.univ : Set ι) := by
      ext i
      simp
    exact ⟨f, he ▸ hf⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using isPartialBraiding_empty M N⟩
  | insert c s hc ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨f, hf⟩ := h c
    have he : {i | cls i ∈ insert c s} = {i | cls i = c} ∪ {i | cls i ∈ s} := by
      ext i
      simp
    refine ⟨_, he ▸ hf.union hg fun j hj k hk => horth j k fun e => hc ?_⟩
    change cls j = c at hj
    change cls k ∈ s at hk
    rwa [← hj, e]

end DefectTQFT.FockRosly
