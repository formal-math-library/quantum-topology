/-
Gradings of products and of equalizers of linear maps.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms

/-!
# Gradings of products and equalizers

## Main results

* `CategoryTheory.isInternal_prod`: products of graded modules are graded.
* `CategoryTheory.isInternal_eqLocus`: equalizers of linear maps that keep degrees are graded.
-/

namespace CategoryTheory

open DirectSum

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If a linear map `F` sends `𝒮 n` to `ℳ n`, it vanishes on the elements of `𝒮 n` that are sums of
elements of other degrees. -/
theorem map_eq_zero_of_iSup (𝒮 : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) [Decomposition 𝒩]
    (F : M →ₗ[R] N) (hF : ∀ n, 𝒮 n ≤ (𝒩 n).comap F) {n : ℤ} {x : M} (hx : x ∈ 𝒮 n)
    (hx' : x ∈ ⨆ m ≠ n, 𝒮 m) : F x = 0 :=
  Submodule.disjoint_def.1 (iSupIndep_def.1 (Decomposition.isInternal 𝒩).submodule_iSupIndep n) _
    (hF n hx) ((iSup₂_le fun m hm _ hx => Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem hm (hF m hx)) :
        ⨆ m ≠ n, 𝒮 m ≤ (⨆ m ≠ n, 𝒩 m).comap F) hx')

variable (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) [Decomposition ℳ] [Decomposition 𝒩]

theorem isInternal_prod : IsInternal fun n => (ℳ n).prod (𝒩 n) := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun n =>
    Submodule.disjoint_def.2 fun x hx hx' => Prod.ext
      (map_eq_zero_of_iSup (fun n => (ℳ n).prod (𝒩 n)) ℳ (LinearMap.fst R M N)
        (fun _ _ => And.left) hx hx')
      (map_eq_zero_of_iSup (fun n => (ℳ n).prod (𝒩 n)) 𝒩 (LinearMap.snd R M N)
        (fun _ _ => And.right) hx hx'))
    (eq_top_iff.2 fun x _ => ?_)
  have h₁ (m : M) : (m, (0 : N)) ∈ ⨆ n, (ℳ n).prod (𝒩 n) := by
    induction m using Decomposition.inductionOn (ℳ := ℳ) with
    | zero => exact zero_mem _
    | add m m' hm hm' => simpa using add_mem hm hm'
    | homogeneous m => exact Submodule.mem_iSup_of_mem _ ⟨m.2, zero_mem _⟩
  have h₂ (m : N) : ((0 : M), m) ∈ ⨆ n, (ℳ n).prod (𝒩 n) := by
    induction m using Decomposition.inductionOn (ℳ := 𝒩) with
    | zero => exact zero_mem _
    | add m m' hm hm' => simpa using add_mem hm hm'
    | homogeneous m => exact Submodule.mem_iSup_of_mem _ ⟨zero_mem _, m.2⟩
  simpa using add_mem (h₁ x.1) (h₂ x.2)

variable {ℳ 𝒩}

theorem isInternal_eqLocus {F G : M →ₗ[R] N} (hF : ∀ n, ∀ x ∈ ℳ n, F x ∈ 𝒩 n)
    (hG : ∀ n, ∀ x ∈ ℳ n, G x ∈ 𝒩 n) :
    IsInternal fun n => (ℳ n).comap (LinearMap.eqLocus F G).subtype := by
  classical
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun n =>
    Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext
      (map_eq_zero_of_iSup _ ℳ _ (fun _ => le_rfl) hx hx')) (eq_top_iff.2 fun x _ => ?_)
  have h (n : ℤ) : F (decompose ℳ x.1 n) = G (decompose ℳ x.1 n) := by
    rw [ChainDGCategory.decompose_map F (hF _ _), ChainDGCategory.decompose_map G (hG _ _), x.2]
  have hx : x = ∑ n ∈ (decompose ℳ x.1).support, ⟨decompose ℳ x.1 n, h n⟩ :=
    Subtype.ext ((sum_support_decompose ℳ x.1).symm.trans (by simp))
  rw [hx]
  exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n (decompose ℳ x.1 n).2

end CategoryTheory
