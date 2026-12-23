/-
The tensor product of filtrations respects maps, associativity, units and symmetry.
-/
import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule

/-!
# The tensor product of filtered vector spaces

The tensor filtration `FilteredPhiNModule.tensorFil` of two filtrations indexed by the integers is
functorial, and the associativity, unit and symmetry isomorphisms of the tensor product carry the
filtrations onto each other. So filtered vector spaces form a symmetric monoidal category.

* `ComplementaryLemmas.FilteredTensor.map_tensorFil_le`: the tensor product of filtered maps is filtered.
* `ComplementaryLemmas.FilteredTensor.map_assoc_tensorFil`: associativity.
* `ComplementaryLemmas.FilteredTensor.map_lid_tensorFil`, `ComplementaryLemmas.FilteredTensor.map_rid_tensorFil`:
  units.
* `ComplementaryLemmas.FilteredTensor.map_comm_tensorFil`: symmetry.
-/

open TensorProduct

namespace ComplementaryLemmas.FilteredTensor

open FilteredPhiNModule

variable {K V V' V'' W W' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup V''] [Module K V''] [AddCommGroup W] [Module K W] [AddCommGroup W']
  [Module K W'] {F : ℤ → Submodule K V} {F' : ℤ → Submodule K V'} {F'' : ℤ → Submodule K V''}
  {G : ℤ → Submodule K W} {G' : ℤ → Submodule K W'}

/-- A tensor of elements of two steps lies in the step of the sum. -/
theorem tmul_mem {a b i : ℤ} (h : a + b = i) {x : V} {y : V'} (hx : x ∈ F a) (hy : y ∈ F' b) :
    x ⊗ₜ[K] y ∈ tensorFil F F' i := by
  refine Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ hx ?_)
  rwa [← h, add_sub_cancel_left]

/-- A submodule contains a step of the tensor filtration if it contains the tensors. -/
theorem tensorFil_le {i : ℤ} {N : Submodule K (V ⊗[K] V')}
    (h : ∀ a b : ℤ, a + b = i → ∀ x ∈ F a, ∀ y ∈ F' b, x ⊗ₜ[K] y ∈ N) : tensorFil F F' i ≤ N :=
  iSup_le fun a => Submodule.map₂_le.2 fun x hx y hy => h a (i - a) (by omega) x hx y hy

/-- **The tensor product of filtered maps is filtered.** -/
theorem map_tensorFil_le {f : V →ₗ[K] W} {g : V' →ₗ[K] W'} (hf : ∀ i, (F i).map f ≤ G i)
    (hg : ∀ i, (F' i).map g ≤ G' i) (i : ℤ) :
    (tensorFil F F' i).map (TensorProduct.map f g) ≤ tensorFil G G' i :=
  Submodule.map_le_iff_le_comap.2 <| tensorFil_le fun a b h x hx y hy => by
    rw [Submodule.mem_comap, map_tmul]
    exact tmul_mem h (hf a ⟨x, hx, rfl⟩) (hg b ⟨y, hy, rfl⟩)

/-- **The associativity isomorphism carries one threefold tensor filtration onto the other.** -/
theorem map_assoc_tensorFil (i : ℤ) :
    (tensorFil (tensorFil F F') F'' i).map (TensorProduct.assoc K V V' V'').toLinearMap =
      tensorFil F (tensorFil F' F'') i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 <| tensorFil_le fun a c h u hu z hz => ?_)
    (tensorFil_le fun a b h x hx u hu => ?_)
  · have : tensorFil F F' a ≤ ((tensorFil F (tensorFil F' F'') i).comap
        (TensorProduct.assoc K V V' V'').toLinearMap).comap ((TensorProduct.mk K _ _).flip z) :=
      tensorFil_le fun p q hpq x hx y hy => by
        change x ⊗ₜ[K] (y ⊗ₜ[K] z) ∈ tensorFil F (tensorFil F' F'') i
        exact tmul_mem (by omega : p + (q + c) = i) hx (tmul_mem rfl hy hz)
    exact this hu
  · have : tensorFil F' F'' b ≤ ((tensorFil (tensorFil F F') F'' i).map
        (TensorProduct.assoc K V V' V'').toLinearMap).comap (TensorProduct.mk K _ _ x) :=
      tensorFil_le fun p q hpq y hy z hz =>
        ⟨(x ⊗ₜ[K] y) ⊗ₜ[K] z, tmul_mem (by omega : a + p + q = i) (tmul_mem rfl hx hy) hz, rfl⟩
    exact this hu

/-- **The unit isomorphism carries the filtration of the tensor product with the unit onto the given
one.** -/
theorem map_lid_tensorFil (hF : Antitone F) (i : ℤ) :
    (tensorFil unitFil F i).map (TensorProduct.lid K V).toLinearMap = F i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 <| tensorFil_le fun a b h x hx y hy => ?_)
    fun y hy => ⟨1 ⊗ₜ y, tmul_mem (zero_add i) ?_ hy, ?_⟩
  · change x • y ∈ F i
    by_cases ha : a ≤ 0
    · exact (F i).smul_mem x (hF (by omega) hy)
    · rw [unitFil, if_neg ha, Submodule.mem_bot] at hx
      rw [hx, zero_smul]
      exact zero_mem _
  · rw [unitFil, if_pos le_rfl]
    trivial
  · exact one_smul K y

/-- **The symmetry carries one tensor filtration onto the other.** -/
theorem map_comm_tensorFil (i : ℤ) :
    (tensorFil F F' i).map (TensorProduct.comm K V V').toLinearMap = tensorFil F' F i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 <| tensorFil_le fun a b h x hx y hy => ?_)
    (tensorFil_le fun a b h x hx y hy => ⟨y ⊗ₜ x, tmul_mem (by omega : b + a = i) hy hx, rfl⟩)
  exact tmul_mem (by omega : b + a = i) hy hx

/-- **The unit isomorphism on the other side.** -/
theorem map_rid_tensorFil (hF : Antitone F) (i : ℤ) :
    (tensorFil F unitFil i).map (TensorProduct.rid K V).toLinearMap = F i := by
  have h : (TensorProduct.rid K V).toLinearMap =
      (TensorProduct.lid K V).toLinearMap ∘ₗ (TensorProduct.comm K V K).toLinearMap := by
    ext
    simp
  rw [h, Submodule.map_comp, map_comm_tensorFil, map_lid_tensorFil hF]

end ComplementaryLemmas.FilteredTensor
