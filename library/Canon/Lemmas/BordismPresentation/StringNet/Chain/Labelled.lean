/-
Decompositions whose 2-cells lie in labelled triangles.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Rigid

/-!
# Decompositions with labelled triangles

The 2-cells of a decomposition of a surface lie in triangles, which meet in their common sides.  The
darts are labelled by the vertices of the triangles.  Then the path along a dart lies in its side,
and two such decompositions have the same triangle on the left of a side, when the paths of one of
them run along the sides.

## Main definitions

* `BordismPresentation.StringNets.IsLabelled`: the labels of the darts.

## Main results

* `BordismPresentation.StringNets.IsLabelled.exists_param`: two paths along one side.
* `BordismPresentation.StringNets.IsLabelled.snd_snd_eq`: the triangle on the left of a side.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {D' V' E' F' : Type t} [Finite D']
  {M' : CombinatorialMapB D' V' E' F'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {U : Type*} [DecidableEq U] {s : Finset U → Set S} {ℓ : D → U × U × U} {ℓ' : D' → U × U × U}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}

/-- The 2-cells of a decomposition lie in triangles `s {a, b, c}`.  The dart `x` with the label
`(a, b, c)` belongs to the side from `a` to `b`. -/
structure IsLabelled (Δ : CellDecomposition σ M base) (s : Finset U → Set S) (ℓ : D → U × U × U) :
    Prop where
  ne : ∀ x, (ℓ x).1 ≠ (ℓ x).2.1
  next_apply : ∀ x, ℓ ((M.rot⁻¹ * M.flip) x) = ((ℓ x).2.1, (ℓ x).2.2, (ℓ x).1)
  flip_fst : ∀ x, (ℓ (M.flip x)).1 = (ℓ x).2.1
  flip_ne : ∀ x, (ℓ (M.flip x)).2.2 ≠ (ℓ x).2.2
  cell_subset : ∀ x, Δ.cell (M.face x) '' unitSquare ⊆ s {(ℓ x).1, (ℓ x).2.1, (ℓ x).2.2}

namespace IsLabelled

variable (h : IsLabelled Δ s ℓ) (hs : ∀ t t', s t ∩ s t' ⊆ s (t ∩ t'))
include h

theorem flip_snd (x : D) : (ℓ (M.flip x)).2.1 = (ℓ x).1 := by
  rw [← h.flip_fst, M.flip_flip]

theorem ne₂₃ (x : D) : (ℓ x).2.1 ≠ (ℓ x).2.2 := by
  have := h.ne ((M.rot⁻¹ * M.flip) x)
  rwa [h.next_apply] at this

theorem ne₃₁ (x : D) : (ℓ x).2.2 ≠ (ℓ x).1 := by
  have := h.ne₂₃ ((M.rot⁻¹ * M.flip) x)
  rwa [h.next_apply] at this

include hs

/-- A path lies in its side. -/
theorem arc_mem (x : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Δ.arc x t ∈ s {(ℓ x).1, (ℓ x).2.1} := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₁ := h.cell_subset (M.flip x) (arc_mem_cell Δ (M.flip x) ht')
  rw [Δ.arc_flip x _ ht', sub_sub_cancel, h.flip_fst, h.flip_snd] at h₁
  convert hs _ _ ⟨h.cell_subset x (arc_mem_cell Δ x ht), h₁⟩ using 2
  have h₂ := h.flip_ne x
  have h₃ := h.ne₂₃ x
  have h₄ := h.ne₃₁ x
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
  grind

/-- A path starts at the first vertex of its side. -/
theorem arc_zero_mem (x : D) : Δ.arc x 0 ∈ s {(ℓ x).1} := by
  obtain ⟨y, rfl⟩ := (M.rot⁻¹ * M.flip).surjective x
  have h₁ := h.arc_mem hs y (right_mem_Icc.2 zero_le_one)
  have h₂ := h.arc_mem hs ((M.rot⁻¹ * M.flip) y) (left_mem_Icc.2 zero_le_one)
  have e : Δ.arc y 1 = Δ.arc ((M.rot⁻¹ * M.flip) y) 0 := by
    rw [arc_one, Δ.arc_zero]
    exact congrArg Δ.point
      ((congrArg M.vert (M.rot.apply_symm_apply _).symm).trans (M.vert_rot_eq _))
  rw [e] at h₁
  convert hs _ _ ⟨h₁, h₂⟩ using 2
  have h₃ := h.ne y
  have h₄ := h.ne₂₃ y
  have h₅ := h.ne₃₁ y
  rw [h.next_apply]
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
  grind

variable (h₀ : s ∅ = ∅)
include h₀

theorem arc_injOn (x : D) : InjOn (Δ.arc x) (Icc 0 1) := by
  refine arc_injOn_Icc Δ fun e => ?_
  have h₂ := h.arc_zero_mem hs (M.flip x)
  rw [Δ.arc_zero, ← e, ← Δ.arc_zero, h.flip_fst] at h₂
  have h₃ := hs _ _ ⟨h.arc_zero_mem hs x, h₂⟩
  rw [Finset.singleton_inter_of_notMem (by simpa using h.ne x), h₀] at h₃
  exact h₃

variable [T2Space S] (h₁ : ∀ x, (s {(ℓ x).1}).Subsingleton)
  (ha : ∀ x, s {(ℓ x).1, (ℓ x).2.1} ⊆ Δ.arc x '' Icc 0 1) (h' : IsLabelled Δ' s ℓ') {x : D}
  {x' : D'}
include h₁ ha h'

/-- Two paths along one side differ in their speed alone. -/
theorem exists_param (e₁ : (ℓ' x').1 = (ℓ x).1) (e₂ : (ℓ' x').2.1 = (ℓ x).2.1) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x (φ t) = Δ'.arc x' t := by
  refine exists_param_of_mapsTo (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLPath x).1)
    (h.arc_injOn hs h₀ x) (continuousOn_iff_continuous_domRestrict.2 (Δ'.isPLPath x').1)
    (h'.arc_injOn hs h₀ x') (fun t ht => ha x ?_) (h₁ x ?_ (h.arc_zero_mem hs x))
  · rw [← e₁, ← e₂]
    exact h'.arc_mem hs x' ht
  · rw [← e₁]
    exact h'.arc_zero_mem hs x'

/-- **The triangle on the left of a side** is the same for both decompositions. -/
theorem snd_snd_eq (he : ∀ x', ∃ x, (ℓ' x').1 = (ℓ x).1 ∧ (ℓ' x').2.1 = (ℓ x).2.1)
    (e₁ : (ℓ' x').1 = (ℓ x).1) (e₂ : (ℓ' x').2.1 = (ℓ x).2.1) : (ℓ' x').2.2 = (ℓ x).2.2 := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsk : Δ'.skeleton ⊆ Δ.skeleton := by
    have harc : ∀ x', Δ'.arc x' '' Icc 0 1 ⊆ Δ.skeleton := fun x' => by
      obtain ⟨x, e₁, e₂⟩ := he x'
      rintro _ ⟨t, ht, rfl⟩
      refine .inr (mem_iUnion.2 ⟨x, ha x ?_⟩)
      rw [← e₁, ← e₂]
      exact h'.arc_mem hs x' ht
    refine union_subset ?_ (iUnion_subset harc)
    rintro _ ⟨v, rfl⟩
    obtain ⟨x', rfl⟩ := M'.vert_surjective v
    exact harc x' ⟨0, left_mem_Icc.2 zero_le_one, Δ'.arc_zero x'⟩
  obtain ⟨φ, hφ0, -, hφc, hφI, hφ⟩ := h.exists_param hs h₀ h₁ ha h' e₁ e₂
  have hφ1 : φ 1 = 1 := h.arc_injOn hs h₀ x (hφI hI1) hI1 (h₁ (M.flip x) (by
    have := h'.arc_zero_mem hs (M'.flip x')
    rwa [h'.flip_fst, e₂, Δ'.arc_zero, ← arc_one, ← hφ 1 hI1, ← h.flip_fst] at this) (by
    have := h.arc_zero_mem hs (M.flip x)
    rwa [Δ.arc_zero, ← arc_one] at this))
  obtain ⟨ψ, hψ0, hψm, hψc, hψI, hψ⟩ := exists_param_of_mapsTo
    (continuousOn_iff_continuous_domRestrict.2 (Δ'.isPLPath x').1) (h'.arc_injOn hs h₀ x')
    (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLPath x).1) (h.arc_injOn hs h₀ x)
    (fun t ht => arc_image_subset (Δ := Δ') (Δ' := Δ) hφ0 hφ1 hφc hφ (mem_image_of_mem _ ht))
    ((hφ 0 (left_mem_Icc.2 zero_le_one)).symm.trans (by rw [hφ0])).symm
  have hsub := cell_image_subset hsk hψ0 hψm hψc hψI hψ
  by_contra hne
  have hz : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine Δ.cell_notMem (M.face x) _ hz (.inr (mem_iUnion.2 ⟨x, ha x ?_⟩))
  have h₂ := h'.cell_subset x' (image_mono openUnitSquare_subset (hsub ⟨_, hz, rfl⟩))
  rw [e₁, e₂] at h₂
  convert hs _ _ ⟨h.cell_subset x ⟨_, openUnitSquare_subset hz, rfl⟩, h₂⟩ using 2
  have h₃ := h.ne x
  have h₄ := h.ne₂₃ x
  have h₅ := h.ne₃₁ x
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
  grind

end IsLabelled

end BordismPresentation.StringNets
