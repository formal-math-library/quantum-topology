/-
Maps on tensor products of h-adic weight representations are determined by highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration
import Canon.Lemmas.QuantumGroup.HadicWeightRepInverse
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# Maps determined by their values on highest weight vectors

A linear map on the tensor product of two weight representations that intertwines the coproducts
of the `F i`, `i` in a set `J` of simple roots, is determined by its values on the tensors `v ⊗ w`
with `v` a weight vector killed by the `E i`, `i` in `J`. If it also intertwines the coproducts of
all the `E i` it is determined by those with `w` killed by all the `F i` as well.

## Main definitions

* `DefectTQFT.FockRosly.restrictRoots`: a weight representation read for some of the simple roots.
* `DefectTQFT.FockRosly.chevalleyFlip`: a weight representation read through the Chevalley
  involution, which exchanges `E` with `F` and negates the weights.

## Main results

* `DefectTQFT.FockRosly.ext_of_singular`
* `DefectTQFT.FockRosly.ext_of_singular_cosingular`
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [hΛ : Fact (∀ i, α i ∈ Λ)]

/-- Some of the simple roots of a Cartan form are simple roots of a Cartan form. -/
theorem isCartanForm_comp {κ : Type*} {σ : κ → ι} (hσ : Function.Injective σ) :
    IsCartanForm B (α ∘ σ) where
  isSymm := IsCartanForm.isSymm (α := α)
  linearIndependent := (IsCartanForm.linearIndependent (B := B)).comp σ hσ
  root_self_ne_zero i := IsCartanForm.root_self_ne_zero (B := B) (σ i)
  exists_coroot i := IsCartanForm.exists_coroot (B := B) (σ i)
  cartan_nonpos i j h := IsCartanForm.cartan_nonpos (B := B) (σ i) (σ j) (hσ.ne h)

omit [IsCartanForm B α] in
/-- Some of the simple roots are allowed weights. -/
theorem fact_comp {κ : Type*} (σ : κ → ι) : Fact (∀ i, (α ∘ σ) i ∈ Λ) :=
  ⟨fun i => hΛ.out (σ i)⟩

variable [DecidableEq ι]

/-- A weight representation read for the simple roots `α ∘ σ` only. -/
def restrictRoots {κ : Type*} [DecidableEq κ] {σ : κ → ι} (hσ : Function.Injective σ)
    [IsCartanForm B (α ∘ σ)] [Fact (∀ i, (α ∘ σ) i ∈ Λ)] (M : HadicWeightRep Λ B α) :
    HadicWeightRep Λ B (α ∘ σ) where
  M := M.M
  H := M.H
  E i := M.E (σ i)
  F i := M.F (σ i)
  K := M.K
  iSup_weightSpace := M.iSup_weightSpace
  mem_of_weightSpace_ne_bot := M.mem_of_weightSpace_ne_bot
  K_apply := M.K_apply
  lie_H_E x i := M.lie_H_E x (σ i)
  lie_H_F x i := M.lie_H_F x (σ i)
  lie_E_F i j := by
    simpa only [Function.comp_apply, hσ.eq_iff] using M.lie_E_F (σ i) (σ j)
  serre_E i j h n hn := M.serre_E (σ i) (σ j) (hσ.ne h) n hn
  serre_F i j h n hn := M.serre_F (σ i) (σ j) (hσ.ne h) n hn

/-- The Chevalley involution negates the weights. -/
theorem weightSpace_neg_H {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (H : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ M) (l : Module.Dual ℂ 𝔥) :
    weightSpace ⇑(-H) l = weightSpace ⇑H (-l) := by
  ext v
  simp only [mem_weightSpace, LinearMap.neg_apply, map_neg, neg_smul]
  exact forall_congr' fun x => neg_eq_iff_eq_neg

/-- A weight representation read through the Chevalley involution `x ↦ -x`, `E i ↔ F i`. -/
def chevalleyFlip (M : HadicWeightRep Λ B α) : HadicWeightRep Λ B α where
  M := M.M
  H := -M.H
  E := M.F
  F := M.E
  K μ := M.K (-μ)
  iSup_weightSpace := eq_top_iff.2 (M.iSup_weightSpace.ge.trans (iSup_le fun l =>
    le_iSup_of_le (-l) (by rw [weightSpace_neg_H, neg_neg])))
  mem_of_weightSpace_ne_bot l hl := by
    rw [weightSpace_neg_H] at hl
    exact neg_mem_iff.1 (M.mem_of_weightSpace_ne_bot (-l) hl)
  K_apply μ l v hv := by
    rw [weightSpace_neg_H] at hv
    rw [M.K_apply (-μ) (-l) v hv, pairing_neg_left, pairing_neg_right, neg_neg]
  lie_H_E x i := by
    have h := M.lie_H_F x i
    rw [LinearMap.neg_apply, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h,
      neg_neg]
  lie_H_F x i := by
    have h := M.lie_H_E x i
    rw [LinearMap.neg_apply, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h]
  lie_E_F i j := by
    have h := M.lie_E_F j i
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl] at h ⊢
      rw [neg_neg, ← neg_sub (M.E i * M.F i), smul_neg, h, neg_sub]
    · rw [if_neg hij.symm] at h
      rw [if_neg hij]
      refine smul_eq_zero_of_right _ ?_
      rw [← neg_sub, neg_eq_zero]
      exact (smul_eq_zero.1 h).resolve_left (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) j)
  serre_E := M.serre_F
  serre_F := M.serre_E

variable (M N : HadicWeightRep Λ B α)

/-- The vector `v` is killed by the `E j`, `j` in `J`. -/
def IsSingular (J : Set ι) (v : M.M) : Prop :=
  ∀ j ∈ J, M.E j v = 0

/-- The weight vectors killed by the `E j`, `j` in `J`, generate under the `F j`, `j` in `J`. -/
theorem span_singular_eq_top (J : Set ι) :
    Submodule.span ℂ⟦X⟧ {u | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M) (js : List ι),
      v ∈ weightSpace M.H l ∧ IsSingular M J v ∧ (∀ j ∈ js, j ∈ J) ∧
        u = (js.map M.F).prod v} = ⊤ := by
  have := isCartanForm_comp (B := B) (α := α) (Subtype.val_injective (p := (· ∈ J)))
  have := fact_comp (Λ := Λ) (α := α) (Subtype.val (p := (· ∈ J)))
  have hgen := highestSpan_eq_top
    (restrictRoots (Subtype.val_injective (p := (· ∈ J))) M)
  rw [highestSpan] at hgen
  refine eq_top_iff.2 (hgen.ge.trans (Submodule.span_mono ?_))
  rintro u ⟨l, v, js, hv, hE, rfl⟩
  refine ⟨l, v, js.map Subtype.val, hv, fun j hj => hE ⟨j, hj⟩, ?_, ?_⟩
  · rintro j hj
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hj
    exact x.2
  · rw [List.map_map]
    rfl

/-- The weight vectors killed by all the `F i` generate under the `E i`. -/
theorem span_cosingular_eq_top :
    Submodule.span ℂ⟦X⟧ {u | ∃ (l : Module.Dual ℂ 𝔥) (w : M.M) (js : List ι),
      w ∈ weightSpace M.H l ∧ (∀ i, M.F i w = 0) ∧ u = (js.map M.E).prod w} = ⊤ := by
  have hgen := highestSpan_eq_top (chevalleyFlip M)
  rw [highestSpan] at hgen
  refine eq_top_iff.2 (hgen.ge.trans (Submodule.span_mono ?_))
  rintro u ⟨l, w, js, hw, hF, rfl⟩
  refine ⟨-l, w, js, ?_, hF, rfl⟩
  rw [← weightSpace_neg_H]
  exact hw

variable {M N}

/-- A property of weight vectors that holds of those killed by the `E j`, `j` in `J`, and passes
from a vector to its image under these `F j`, holds on a spanning set. -/
theorem induction_singular (J : Set ι) {p : Module.Dual ℂ 𝔥 → M.M → Prop}
    (base : ∀ l, ∀ v ∈ weightSpace M.H l, IsSingular M J v → p l v)
    (step : ∀ j ∈ J, ∀ l, ∀ v ∈ weightSpace M.H l, p l v → p (l - α j) (M.F j v)) :
    Submodule.span ℂ⟦X⟧ {u | ∃ l, u ∈ weightSpace M.H l ∧ p l u} = ⊤ := by
  refine eq_top_iff.2 ((span_singular_eq_top M J).ge.trans (Submodule.span_mono ?_))
  rintro u ⟨l, v, js, hv, hs, hjs, rfl⟩
  suffices h : p (l - (js.map α).sum) ((js.map M.F).prod v) from
    ⟨_, prod_F_mem_weightSpace M js hv, h⟩
  induction js with
  | nil => simpa using base l v hv hs
  | cons j js ih =>
    have h' := step j (hjs j (by simp)) _ _ (prod_F_mem_weightSpace M js hv)
      (ih fun i hi => hjs i (by simp [hi]))
    rwa [List.map_cons, List.map_cons, List.sum_cons, add_comm, ← sub_sub, List.prod_cons,
      Module.End.mul_apply]

/-- A property of weight vectors that holds of those killed by all the `F i` and passes from a
vector to its image under the `E i` holds on a spanning set. -/
theorem induction_cosingular {p : Module.Dual ℂ 𝔥 → M.M → Prop}
    (base : ∀ l, ∀ v ∈ weightSpace M.H l, (∀ i, M.F i v = 0) → p l v)
    (step : ∀ i l, ∀ v ∈ weightSpace M.H l, p l v → p (l + α i) (M.E i v)) :
    Submodule.span ℂ⟦X⟧ {u | ∃ l, u ∈ weightSpace M.H l ∧ p l u} = ⊤ := by
  refine eq_top_iff.2 ((span_cosingular_eq_top M).ge.trans (Submodule.span_mono ?_))
  rintro u ⟨l, v, js, hv, hs, rfl⟩
  suffices h : ∃ l', (js.map M.E).prod v ∈ weightSpace M.H l' ∧ p l' ((js.map M.E).prod v) from h
  induction js with
  | nil => exact ⟨l, by simpa using hv, by simpa using base l v hv hs⟩
  | cons j js ih =>
    obtain ⟨l', h1, h2⟩ := ih
    refine ⟨l' + α j, ?_⟩
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact ⟨E_mem_weightSpace M j h1, step j l' _ h1 h2⟩

/-- The coproduct of `F i` on a tensor of a weight vector and a vector. -/
theorem tensorF_tmul (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (w : N.M) : tensorF M N i (v ⊗ₜ[ℂ⟦X⟧] w) =
      M.F i v ⊗ₜ[ℂ⟦X⟧] w +
        (hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) • (v ⊗ₜ[ℂ⟦X⟧] N.F i w) := by
  simp [tensorF, M.K_apply _ l v hv, smul_tmul']

/-- The coproduct of `E i` on a tensor of a vector and a weight vector. -/
theorem tensorE_tmul (i : ι) (v : M.M) {m : Module.Dual ℂ 𝔥} {w : N.M}
    (hw : w ∈ weightSpace N.H m) : tensorE M N i (v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B m (α i)) : ℂ⟦X⟧) • (M.E i v ⊗ₜ[ℂ⟦X⟧] w) + v ⊗ₜ[ℂ⟦X⟧] N.E i w := by
  simp [tensorE, N.K_apply _ m w hw, tmul_smul]

/-- **A map that intertwines the coproducts of the `F j`, `j` in `J`, is determined by its values on
the tensors whose first factor is killed by the `E j`, `j` in `J`.** -/
theorem ext_of_singular {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P] (J : Set ι)
    {f g : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] P} {T : ι → Module.End ℂ⟦X⟧ P}
    (hf : ∀ j ∈ J, f ∘ₗ tensorF M N j = T j ∘ₗ f) (hg : ∀ j ∈ J, g ∘ₗ tensorF M N j = T j ∘ₗ g)
    (h : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      IsSingular M J v → w ∈ weightSpace N.H m → f (v ⊗ₜ[ℂ⟦X⟧] w) = g (v ⊗ₜ[ℂ⟦X⟧] w)) :
    f = g := by
  have hsp := induction_singular (M := M) J
    (p := fun _ u => ∀ w : N.M, f (u ⊗ₜ[ℂ⟦X⟧] w) = g (u ⊗ₜ[ℂ⟦X⟧] w))
    (fun l v hv hs w => LinearMap.congr_fun
      (ext_of_iSup_weightSpace N.iSup_weightSpace
        (f := f ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v) (g := g ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v)
        fun m w hw => h l m v w hv hs hw) w)
    (fun j hj l v hv hp w => by
      have h1 := LinearMap.congr_fun (hf j hj) (v ⊗ₜ[ℂ⟦X⟧] w)
      have h2 := LinearMap.congr_fun (hg j hj) (v ⊗ₜ[ℂ⟦X⟧] w)
      simp only [LinearMap.comp_apply, tensorF_tmul j hv, map_add, map_smul] at h1 h2
      rw [hp w, hp, ← h2] at h1
      exact add_right_cancel h1)
  refine TensorProduct.ext (LinearMap.ext_on hsp ?_)
  rintro u ⟨l, -, hu⟩
  exact LinearMap.ext hu

/-- **A map that intertwines the coproducts of all the `E i` and `F i` is determined by its values
on the tensors of a vector killed by the `E i` and a vector killed by the `F i`.** -/
theorem ext_of_singular_cosingular {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    {f g : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] P} {T U : ι → Module.End ℂ⟦X⟧ P}
    (hf : ∀ j, f ∘ₗ tensorF M N j = T j ∘ₗ f) (hg : ∀ j, g ∘ₗ tensorF M N j = T j ∘ₗ g)
    (hfE : ∀ j, f ∘ₗ tensorE M N j = U j ∘ₗ f) (hgE : ∀ j, g ∘ₗ tensorE M N j = U j ∘ₗ g)
    (h : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m → (∀ i, N.F i w = 0) →
        f (v ⊗ₜ[ℂ⟦X⟧] w) = g (v ⊗ₜ[ℂ⟦X⟧] w)) :
    f = g := by
  refine ext_of_singular Set.univ (fun j _ => hf j) (fun j _ => hg j) fun l m v w hv hs hw => ?_
  have hsp := induction_cosingular (M := N)
    (p := fun _ u => f (v ⊗ₜ[ℂ⟦X⟧] u) = g (v ⊗ₜ[ℂ⟦X⟧] u))
    (fun m' u hu hF => h l m' v u hv (fun i => hs i trivial) hu hF)
    (fun i m' u hu hp => by
      have h1 := LinearMap.congr_fun (hfE i) (v ⊗ₜ[ℂ⟦X⟧] u)
      have h2 := LinearMap.congr_fun (hgE i) (v ⊗ₜ[ℂ⟦X⟧] u)
      simp only [LinearMap.comp_apply, tensorE_tmul i v hu, hs i trivial, zero_tmul, smul_zero,
        zero_add] at h1 h2
      rw [h1, h2, hp])
  exact LinearMap.congr_fun (LinearMap.ext_on hsp (f := f ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v)
    (g := g ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v) fun u hu => hu.choose_spec.2) w

end DefectTQFT.FockRosly
