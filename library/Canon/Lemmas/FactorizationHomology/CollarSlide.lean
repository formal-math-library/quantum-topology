/-
Sliding along the collar of a map to the interval whose collar is a product.
-/
import Canon.Lemmas.FactorizationHomology.ComponentsPushout
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sliding along a collar

Let `f` be a continuous real function on a space `M` and let `φ` identify the collar
`f ⁻¹' (-1, 1)` with the product of the level set `f ⁻¹' {0}` and the open interval `(-1, 1)`,
with `f` as the second coordinate.  A function `ρ` on the line then moves the points of the
collar along the lines of the product: the point with coordinates `(m, t)` goes to the point
with coordinates `(m, ρ t)` when `ρ t` lies in the open interval, and all other points stay
where they are (`FactorizationHomology.collarSlide φ ρ`).

## Main results

* `FactorizationHomology.bijective_connectedComponentsMap_of_mk_eq`: a criterion for a
  continuous map to be a bijection on connected components.
* `FactorizationHomology.continuousOn_collarSlide`: sliding by a continuous function is
  continuous where the function keeps the collar in the collar or fixes an open set of
  heights.
* `FactorizationHomology.mk_collarSlide_eq`: a point and the point it slides to have the same
  connected component in the preimage of every interval that contains both heights.
* `FactorizationHomology.bijective_connectedComponentsMap_of_collarSlide`: the inclusion of
  the preimage of an interval in the preimage of a larger one is a bijection on connected
  components when the larger interval can be slid into the smaller one.
* `FactorizationHomology.nonempty_homeomorph_preimage_of_collarSlide`: two functions that undo
  each other give a homeomorphism between preimages.
-/

open Set Topology

namespace FactorizationHomology

/-- A continuous map induces a bijection on connected components as soon as there is a
continuous map back such that both composites send every point to a point of its connected
component. -/
theorem bijective_connectedComponentsMap_of_mk_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {i : X → Y} (hi : Continuous i) {r : Y → X} (hr : Continuous r)
    (h1 : ∀ x, ConnectedComponents.mk (r (i x)) = ConnectedComponents.mk x)
    (h2 : ∀ y, ConnectedComponents.mk (i (r y)) = ConnectedComponents.mk y) :
    Function.Bijective hi.connectedComponentsMap := by
  constructor
  · intro c c' h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
    have h' := congrArg hr.connectedComponentsMap h
    simp only [Continuous.connectedComponentsMap_mk] at h'
    rw [← h1 x, ← h1 x', h']
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk (r y), (hi.connectedComponentsMap_mk (r y)).trans (h2 y)⟩

variable {M : Type*} [TopologicalSpace M] {f : C(M, ℝ)}

open Classical in
/-- Sliding along the collar.  Let `φ` identify the collar `f ⁻¹' (-1, 1)` with the product of
the level set over `0` and the open interval, and let `ρ` be a function on the line.  A point
`x` of the collar with `ρ (f x)` in the open interval is moved, along the line of the product
through it, to the point of height `ρ (f x)`; all other points stay where they are. -/
noncomputable def collarSlide
    (φ : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × Ioo (-1 : ℝ) 1) (ρ : ℝ → ℝ) (x : M) : M :=
  if h : f x ∈ Ioo (-1 : ℝ) 1 ∧ ρ (f x) ∈ Ioo (-1 : ℝ) 1 then
    (φ.symm ((φ ⟨x, h.1⟩).1, ⟨ρ (f x), h.2⟩) : f ⁻¹' Ioo (-1 : ℝ) 1)
  else x

variable (φ : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × Ioo (-1 : ℝ) 1) (ρ : ℝ → ℝ)

/-- A point outside the collar is not moved by sliding. -/
theorem collarSlide_of_notMem {x : M} (h : f x ∉ Ioo (-1 : ℝ) 1) : collarSlide φ ρ x = x :=
  dif_neg fun h' => h h'.1

/-- The formula for sliding a point of the collar. -/
theorem collarSlide_of_mem {x : M} (h1 : f x ∈ Ioo (-1 : ℝ) 1) (h2 : ρ (f x) ∈ Ioo (-1 : ℝ) 1) :
    collarSlide φ ρ x = (φ.symm ((φ ⟨x, h1⟩).1, ⟨ρ (f x), h2⟩) : f ⁻¹' Ioo (-1 : ℝ) 1) :=
  dif_pos ⟨h1, h2⟩

/-- Sliding by a continuous function is continuous on the part of the collar where it moves
points along the collar. -/
theorem continuousOn_collarSlide_collar (hρ : Continuous ρ) :
    ContinuousOn (collarSlide φ ρ) (f ⁻¹' (Ioo (-1 : ℝ) 1 ∩ ρ ⁻¹' Ioo (-1 : ℝ) 1)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (f ⁻¹' (Ioo (-1 : ℝ) 1 ∩ ρ ⁻¹' Ioo (-1 : ℝ) 1)).domRestrict (collarSlide φ ρ) =
      fun x => ((φ.symm ((φ ⟨x.1, x.2.1⟩).1, ⟨ρ (f x.1), x.2.2⟩) : f ⁻¹' Ioo (-1 : ℝ) 1) : M) :=
    funext fun x => collarSlide_of_mem φ ρ x.2.1 x.2.2
  rw [h]
  refine continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.prodMk ?_ ?_))
  · exact continuous_fst.comp (φ.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  · exact Continuous.subtype_mk (hρ.comp (f.continuous.comp continuous_subtype_val)) _

variable {φ} (hφ : ∀ x, ((φ x).2 : ℝ) = f x)
include hφ

/-- The point of the collar with given coordinates has the second coordinate as its height. -/
theorem apply_coe_symm_eq_snd (p : (f ⁻¹' {(0 : ℝ)}) × Ioo (-1 : ℝ) 1) :
    f (φ.symm p : f ⁻¹' Ioo (-1 : ℝ) 1) = p.2 := by
  rw [← hφ (φ.symm p), Homeomorph.apply_symm_apply]

/-- Sliding changes the height of a point of the collar by the given function. -/
theorem apply_collarSlide {x : M} (h1 : f x ∈ Ioo (-1 : ℝ) 1)
    (h2 : ρ (f x) ∈ Ioo (-1 : ℝ) 1) : f (collarSlide φ ρ x) = ρ (f x) := by
  rw [collarSlide_of_mem φ ρ h1 h2, apply_coe_symm_eq_snd hφ]

/-- Sliding does not move a point whose height is fixed by the function. -/
theorem collarSlide_of_apply_eq {x : M} (h : ρ (f x) = f x) : collarSlide φ ρ x = x := by
  by_cases h1 : f x ∈ Ioo (-1 : ℝ) 1
  · have h2 : ρ (f x) ∈ Ioo (-1 : ℝ) 1 := by
      rw [h]
      exact h1
    rw [collarSlide_of_mem φ ρ h1 h2]
    have : ((φ ⟨x, h1⟩).1, (⟨ρ (f x), h2⟩ : Ioo (-1 : ℝ) 1)) = φ ⟨x, h1⟩ :=
      Prod.ext rfl (Subtype.ext (h.trans (hφ ⟨x, h1⟩).symm))
    rw [this, Homeomorph.symm_apply_apply]
  · exact collarSlide_of_notMem φ ρ h1

/-- Sliding back: if `σ` undoes `ρ` at the height of a point of the collar, then sliding by `σ`
undoes sliding by `ρ` at this point. -/
theorem collarSlide_collarSlide {σ : ℝ → ℝ} {x : M} (h1 : f x ∈ Ioo (-1 : ℝ) 1)
    (h2 : ρ (f x) ∈ Ioo (-1 : ℝ) 1) (h3 : σ (ρ (f x)) = f x) :
    collarSlide φ σ (collarSlide φ ρ x) = x := by
  have hy : f (collarSlide φ ρ x) = ρ (f x) := apply_collarSlide ρ hφ h1 h2
  have hy1 : f (collarSlide φ ρ x) ∈ Ioo (-1 : ℝ) 1 := hy ▸ h2
  have hy2 : σ (f (collarSlide φ ρ x)) ∈ Ioo (-1 : ℝ) 1 := by
    rw [hy, h3]
    exact h1
  rw [collarSlide_of_mem φ σ hy1 hy2]
  have e1 : (⟨collarSlide φ ρ x, hy1⟩ : f ⁻¹' Ioo (-1 : ℝ) 1) =
      φ.symm ((φ ⟨x, h1⟩).1, ⟨ρ (f x), h2⟩) :=
    Subtype.ext (collarSlide_of_mem φ ρ h1 h2)
  have e2 : ((φ ⟨collarSlide φ ρ x, hy1⟩).1,
      (⟨σ (f (collarSlide φ ρ x)), hy2⟩ : Ioo (-1 : ℝ) 1)) = φ ⟨x, h1⟩ := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [e1, Homeomorph.apply_symm_apply]
    · change σ (f (collarSlide φ ρ x)) = ((φ ⟨x, h1⟩).2 : ℝ)
      rw [hy, h3, hφ]
  rw [e2, Homeomorph.symm_apply_apply]

/-- Sliding is continuous over a set of heights that the function fixes. -/
theorem continuousOn_collarSlide_of_eq {W : Set ℝ} (hW : ∀ t ∈ W, ρ t = t) :
    ContinuousOn (collarSlide φ ρ) (f ⁻¹' W) :=
  continuousOn_id.congr fun _ hx => collarSlide_of_apply_eq ρ hφ (hW _ hx)

/-- Sliding by a continuous function is continuous over a set of heights each of which either
lies in an open set of heights that the function fixes, or lies in the open interval and is
sent into it. -/
theorem continuousOn_collarSlide (hρ : Continuous ρ) {W J : Set ℝ} (hWo : IsOpen W)
    (hW : ∀ t ∈ W, ρ t = t) (hJ : ∀ t ∈ J, t ∉ W → t ∈ Ioo (-1 : ℝ) 1 ∧ ρ t ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (collarSlide φ ρ) (f ⁻¹' J) := by
  refine ((continuousOn_collarSlide_collar φ ρ hρ).union_of_isOpen
    (continuousOn_collarSlide_of_eq ρ hφ hW) ?_ (hWo.preimage f.continuous)).mono ?_
  · exact (isOpen_Ioo.inter (isOpen_Ioo.preimage hρ)).preimage f.continuous
  · intro x hx
    by_cases hxW : f x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (hJ _ hx hxW)

/-- A point and the point it slides to have the same connected component in the preimage of
every interval that contains the heights of both. -/
theorem mk_collarSlide_eq {J : Set ℝ} (hJ : J.OrdConnected) {x : M} (hx : f x ∈ J)
    (hy : f (collarSlide φ ρ x) ∈ J) :
    ConnectedComponents.mk (⟨collarSlide φ ρ x, hy⟩ : f ⁻¹' J) =
      ConnectedComponents.mk ⟨x, hx⟩ := by
  by_cases h : f x ∈ Ioo (-1 : ℝ) 1 ∧ ρ (f x) ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨h1, h2⟩ := h
    have hy' : ρ (f x) ∈ J := by
      rw [← apply_collarSlide ρ hφ h1 h2]
      exact hy
    have hK : uIcc (f x) (ρ (f x)) ⊆ J ∩ Ioo (-1 : ℝ) 1 := fun s hs =>
      ⟨hJ.uIcc_subset hx hy' hs, ordConnected_Ioo.uIcc_subset h1 h2 hs⟩
    let γ : uIcc (f x) (ρ (f x)) → f ⁻¹' J := fun s =>
      ⟨(φ.symm ((φ ⟨x, h1⟩).1, ⟨s.1, (hK s.2).2⟩) : f ⁻¹' Ioo (-1 : ℝ) 1), by
        rw [mem_preimage, apply_coe_symm_eq_snd hφ]
        exact (hK s.2).1⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp
        (Continuous.prodMk continuous_const ?_))) _
      exact Continuous.subtype_mk continuous_subtype_val _
    have hc : IsPreconnected (range γ) := by
      have : PreconnectedSpace (uIcc (f x) (ρ (f x))) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
      exact isPreconnected_range hγ
    refine connectedComponents_mk_eq_of_isPreconnected hc ⟨⟨ρ (f x), right_mem_uIcc⟩, ?_⟩
      ⟨⟨f x, left_mem_uIcc⟩, ?_⟩
    · exact Subtype.ext (collarSlide_of_mem φ ρ h1 h2).symm
    · refine Subtype.ext ?_
      have : ((φ ⟨x, h1⟩).1, (⟨f x, h1⟩ : Ioo (-1 : ℝ) 1)) = φ ⟨x, h1⟩ :=
        Prod.ext rfl (Subtype.ext (hφ ⟨x, h1⟩).symm)
      change ((φ.symm ((φ ⟨x, h1⟩).1, (⟨f x, h1⟩ : Ioo (-1 : ℝ) 1)) :
        f ⁻¹' Ioo (-1 : ℝ) 1) : M) = x
      rw [this, Homeomorph.symm_apply_apply]
  · congr 1
    exact Subtype.ext (dif_neg h)

/-- Let `J' ⊆ J` be intervals and let `κ` be a continuous function that sends `J` into `J'`,
fixes an open set of heights, and sends every other height of `J` from the open interval
`(-1, 1)` into it.  Then sliding by `κ` shows that the inclusion of the preimage of `J'` in the
preimage of `J` is a bijection on connected components. -/
theorem bijective_connectedComponentsMap_of_collarSlide {J J' : Set ℝ} (hJ : J.OrdConnected)
    (hJ' : J'.OrdConnected) (hJJ : J' ⊆ J) {κ : ℝ → ℝ} (hκ : Continuous κ) {W : Set ℝ}
    (hWo : IsOpen W) (hW : ∀ t ∈ W, κ t = t)
    (hκJ : ∀ t ∈ J, t ∉ W → t ∈ Ioo (-1 : ℝ) 1 ∧ κ t ∈ Ioo (-1 : ℝ) 1)
    (hκJ' : ∀ t ∈ J, κ t ∈ J') (h : f ⁻¹' J' ⊆ f ⁻¹' J) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap := by
  have hm : ∀ x, f x ∈ J → f (collarSlide φ κ x) ∈ J' := fun x hx => by
    by_cases hxW : f x ∈ W
    · rw [collarSlide_of_apply_eq κ hφ (hW _ hxW), ← hW _ hxW]
      exact hκJ' _ hx
    · obtain ⟨h1, h2⟩ := hκJ _ hx hxW
      rw [apply_collarSlide κ hφ h1 h2]
      exact hκJ' _ hx
  have hc := continuousOn_collarSlide κ hφ hκ hWo hW hκJ
  let r : f ⁻¹' J → f ⁻¹' J' := fun y => ⟨collarSlide φ κ y.1, hm y.1 y.2⟩
  have hr : Continuous r :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc) _
  refine bijective_connectedComponentsMap_of_mk_eq (continuous_inclusion h) hr
    (fun x => ?_) (fun y => ?_)
  · exact mk_collarSlide_eq κ hφ hJ' x.2 (hm x.1 (hJJ x.2))
  · exact mk_collarSlide_eq κ hφ hJ y.2 (hJJ (hm y.1 y.2))

/-- Two functions on the line that undo each other between two sets of heights give, by
sliding, a homeomorphism between the preimages of the two sets. -/
theorem nonempty_homeomorph_preimage_of_collarSlide {ρ σ : ℝ → ℝ} {S S' : Set ℝ}
    (hρc : ContinuousOn (collarSlide φ ρ) (f ⁻¹' S))
    (hσc : ContinuousOn (collarSlide φ σ) (f ⁻¹' S'))
    (hρ : ∀ t ∈ S, t ∈ Ioo (-1 : ℝ) 1 → ρ t ∈ Ioo (-1 : ℝ) 1 ∧ ρ t ∈ S' ∧ σ (ρ t) = t)
    (hσ : ∀ t ∈ S', t ∈ Ioo (-1 : ℝ) 1 → σ t ∈ Ioo (-1 : ℝ) 1 ∧ σ t ∈ S ∧ ρ (σ t) = t)
    (hend : ∀ t, t ∉ Ioo (-1 : ℝ) 1 → (t ∈ S ↔ t ∈ S')) :
    Nonempty (f ⁻¹' S ≃ₜ f ⁻¹' S') := by
  have m1 : ∀ x, f x ∈ S → f (collarSlide φ ρ x) ∈ S' := fun x hx => by
    by_cases h : f x ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨h2, h3, -⟩ := hρ _ hx h
      rw [apply_collarSlide ρ hφ h h2]
      exact h3
    · rw [collarSlide_of_notMem φ ρ h]
      exact (hend _ h).1 hx
  have m2 : ∀ x, f x ∈ S' → f (collarSlide φ σ x) ∈ S := fun x hx => by
    by_cases h : f x ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨h2, h3, -⟩ := hσ _ hx h
      rw [apply_collarSlide σ hφ h h2]
      exact h3
    · rw [collarSlide_of_notMem φ σ h]
      exact (hend _ h).2 hx
  have l : ∀ x, f x ∈ S → collarSlide φ σ (collarSlide φ ρ x) = x := fun x hx => by
    by_cases h : f x ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨h2, -, h4⟩ := hρ _ hx h
      exact collarSlide_collarSlide ρ hφ h h2 h4
    · rw [collarSlide_of_notMem φ ρ h, collarSlide_of_notMem φ σ h]
  have r : ∀ x, f x ∈ S' → collarSlide φ ρ (collarSlide φ σ x) = x := fun x hx => by
    by_cases h : f x ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨h2, -, h4⟩ := hσ _ hx h
      exact collarSlide_collarSlide σ hφ h h2 h4
    · rw [collarSlide_of_notMem φ σ h, collarSlide_of_notMem φ ρ h]
  exact ⟨
    { toFun := fun x => ⟨collarSlide φ ρ x.1, m1 x.1 x.2⟩
      invFun := fun y => ⟨collarSlide φ σ y.1, m2 y.1 y.2⟩
      left_inv := fun x => Subtype.ext (l x.1 x.2)
      right_inv := fun y => Subtype.ext (r y.1 y.2)
      continuous_toFun := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hρc) _
      continuous_invFun :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hσc) _ }⟩

end FactorizationHomology
