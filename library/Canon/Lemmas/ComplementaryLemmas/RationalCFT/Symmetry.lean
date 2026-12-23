import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Diagonal

/-!
# Symmetries of diagonal rational conformal field theories

The characters of a finite group act on the sectors `M_i ⊗ M̄_i` of a diagonal theory: an inner
symmetry. The exchange of the two factors of the product of a theory with itself is an outer one.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalCFT

/-- The action of the group of signs by an involution. -/
def ofInvolution {A : Type*} [Monoid A] (σ : A) (h : σ * σ = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else σ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h]

namespace Chiral

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

/-- Multiplication of the states in the sectors `M_i ⊗ M̄_i` by characters of a group. -/
def phases [Finite ι] (S : Chiral ι M) {G : Type*} [Group G] [Finite G] (χ : ι → G →* ℂˣ) : S.theory.Symmetry G where
  ρ :=
    { toFun g := LinearMap.pi fun i => (χ i g : ℂ) • LinearMap.proj i
      map_one' := LinearMap.ext fun f => funext fun i => by simp
      map_mul' g h := LinearMap.ext fun f => funext fun i => by simp [mul_smul] }
  perm := 1
  perm_vacuum _ := rfl
  fusion_perm _ _ _ _ := rfl
  map_sector g i j := by
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨f, hf, rfl⟩ l hl
      exact (congrArg ((χ l g : ℂ) • ·) (hf l hl)).trans (smul_zero _)
    · refine ⟨fun i => ((χ i g)⁻¹ : ℂˣ) • f i, fun l hl => ?_, funext fun l => ?_⟩
      · exact (congrArg _ (hf l hl)).trans (smul_zero _)
      · exact smul_inv_smul (χ l g) (f l)
  commute_virasoro g b n := LinearMap.ext fun f => funext fun i =>
    (map_smul (S.mode b n i) (χ i g : ℂ) (f i)).symm

/-- The exchange of the two factors, on states. -/
def swap : Module.End ℂ (∀ p : ι × ι, (M p.1 ⊗[ℂ] M p.2) ⊗[ℂ] (M p.1 ⊗[ℂ] M p.2)) :=
  LinearMap.pi fun p => TensorProduct.map (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap
    (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap ∘ₗ LinearMap.proj p.swap

/-- The exchange is an involution. -/
theorem swap_mul_swap : swap (M := M) * swap = 1 := LinearMap.ext fun f => funext fun p => by
  change TensorProduct.map (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap
    (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap
      (TensorProduct.map (TensorProduct.comm ℂ (M p.1) (M p.2)).toLinearMap
        (TensorProduct.comm ℂ (M p.1) (M p.2)).toLinearMap (f p)) = f p
  have h : (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ (M p.1) (M p.2)).toLinearMap = LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h, TensorProduct.map_id, LinearMap.id_apply]

/-- The exchange of the factors maps the sector of `(p, q)` to the sector with both pairs exchanged. -/
theorem swap_mem {p q : ι × ι} {f : ∀ p : ι × ι, (M p.1 ⊗[ℂ] M p.2) ⊗[ℂ] (M p.1 ⊗[ℂ] M p.2)}
    (hf : f ∈ sector (M := fun p : ι × ι => M p.1 ⊗[ℂ] M p.2) (p, q)) :
    swap f ∈ sector (M := fun p : ι × ι => M p.1 ⊗[ℂ] M p.2) (p.swap, q.swap) := fun r hr => by
  have h : f r.swap = 0 := hf r.swap fun h => hr (by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl)
  exact (congrArg _ h).trans (map_zero _)

/-- The exchange of the factors commutes with the Virasoro modes. -/
theorem swap_mode [Finite ι] (S : Chiral ι M) (b : Bool) (n : ℤ) (p : ι × ι) :
    TensorProduct.map (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap
      (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap ∘ₗ (S.prod S).mode b n p.swap =
    (S.prod S).mode b n p ∘ₗ TensorProduct.map (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap
      (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap := by
  have h : (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap ∘ₗ (S.prod S).L p.swap n =
      (S.prod S).L p n ∘ₗ (TensorProduct.comm ℂ (M p.2) (M p.1)).toLinearMap :=
    TensorProduct.ext' fun x y => by
      change TensorProduct.comm ℂ (M p.2) (M p.1) (S.L p.2 n x ⊗ₜ y + x ⊗ₜ S.L p.1 n y) =
        S.L p.1 n y ⊗ₜ x + y ⊗ₜ S.L p.2 n x
      rw [map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]
  cases b
  · change TensorProduct.map _ _ ∘ₗ ((S.prod S).L p.swap n).rTensor _ =
      ((S.prod S).L p n).rTensor _ ∘ₗ TensorProduct.map _ _
    rw [LinearMap.map_comp_rTensor, LinearMap.rTensor_comp_map, h]
  · change TensorProduct.map _ _ ∘ₗ ((S.prod S).L p.swap n).lTensor _ =
      ((S.prod S).L p n).lTensor _ ∘ₗ TensorProduct.map _ _
    rw [LinearMap.map_comp_lTensor, LinearMap.lTensor_comp_map, h]

/-- The exchange of the two factors is a symmetry of the product of a theory with itself. -/
def swapSymmetry [Finite ι] (S : Chiral ι M) : (S.prod S).theory.Symmetry ℤˣ where
  ρ := ofInvolution swap swap_mul_swap
  perm := ofInvolution (Equiv.prodComm ι ι) (Equiv.ext fun _ => rfl)
  perm_vacuum u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  fusion_perm u p q r := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exact mul_comm _ _
  map_sector u p q := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Submodule.map_id _
    · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf => swap_mem hf) fun f hf => ?_
      exact ⟨swap f, swap_mem hf, LinearMap.congr_fun swap_mul_swap f⟩
  commute_virasoro u b n := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Commute.one_left _
    · exact LinearMap.ext fun f => funext fun p => LinearMap.congr_fun (S.swap_mode b n p) (f p.swap)

end Chiral

end ComplementaryLemmas.RationalCFT
