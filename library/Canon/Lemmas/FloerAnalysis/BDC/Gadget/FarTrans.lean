/-
Deleting crossings in steps, and deleting crossings of the mirror.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteCode
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror

/-!
# Deleting crossings in steps and in the mirror

Deleting crossings and then some of those left is deleting all of them at once, and deleting
crossings commutes with the mirror.  Kept corners at the basepoint stay at the basepoint.

## Main results

* `FloerAnalysis.Gadget.deleteEdge_deleteEdge`: deleting twice is deleting once.
* `FloerAnalysis.Gadget.deleteEdge_mirror`: deleting commutes with the mirror.
* `FloerAnalysis.Gadget.mem_deleteBase_of_mem`: kept corners of the basepoint.
* `FloerAnalysis.Gadget.deleteBase_mirror`: the basepoint of the mirror.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m m' m'' g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {hc : IsDartCode edge circ}

/-- Skipping more crossings: the first crossing of a smaller set in front of a dart is the first
one of the larger set, or lies in front of that one. -/
theorem far_of_subset {K K' : Set (Fin m)} (hK : MeetsCircles circ K)
    (hK' : MeetsCircles circ K') (hsub : K' ⊆ K) (u : Fin m × ZMod 4) :
    ((far hc K u).1 ∈ K' → far hc K' u = far hc K u) ∧
      ((far hc K u).1 ∉ K' → far hc K' u = far hc K' (turn (far hc K u))) := by
  refine line_induction (hc := hc) (motive := fun u =>
    ((far hc K u).1 ∈ K' → far hc K' u = far hc K u) ∧
      ((far hc K u).1 ∉ K' → far hc K' u = far hc K' (turn (far hc K u)))) hK
    (fun u h => ?_) (fun u h ih => ?_) u
  · rw [far_eq h]
    exact ⟨far_eq, fun h' => by rw [← east_eq hc, far_east hK' h']⟩
  · rw [← far_east hK h, ← far_east hK' fun h' => h (hsub h')]
    exact ih

/-- Skipping more crossings does not see the place on a line. -/
theorem far_last_of_subset {K K' : Set (Fin m)} (hK : MeetsCircles circ K)
    (hK' : MeetsCircles circ K') (hsub : K' ⊆ K) (u : Fin m × ZMod 4) :
    far hc K' (last hc K u) = far hc K' u := by
  refine line_induction (hc := hc) (motive := fun u =>
    far hc K' (last hc K u) = far hc K' u) hK (fun u h => by rw [last_eq h]) (fun u h ih => ?_) u
  rw [last_east hK h, far_east hK' fun h' => h (hsub h')] at ih
  exact ih

/-- The start of a line for more skipped crossings is that of the start of the shorter line. -/
theorem start_of_subset {K K' : Set (Fin m)} (hK : MeetsCircles circ K)
    (hK' : MeetsCircles circ K') (hsub : K' ⊆ K) (u : Fin m × ZMod 4) :
    start hc K' (start hc K u) = start hc K' u := by
  rw [← far_edge hK' (start hc K u), ← far_edge hK,
    show edge (far hc K (edge u)) = last hc K (edge u) from hc.edge_edge _,
    far_last_of_subset hK hK' hsub, far_edge hK']

/-- A set of kept crossings meets the circles of the whole code when a smaller one does so in the
code without the others. -/
theorem meetsCircles_comp {e : Fin m' → Fin m} {e₂ : Fin m'' → Fin m'}
    (hR : MeetsCircles circ (Set.range e))
    (hR₂ : MeetsCircles (fun p => circ (e p.1, p.2)) (Set.range e₂)) :
    MeetsCircles circ (Set.range (e ∘ e₂)) := by
  intro b p
  obtain ⟨q, ⟨q', rfl⟩, hq⟩ := hR b p
  obtain ⟨r, ⟨r', rfl⟩, hr⟩ := hR₂ b q'
  exact ⟨_, ⟨r', rfl⟩, hr.trans hq⟩

/-- The circles of the code without some crossings meet what meets those of the whole code. -/
theorem meetsCircles_of_comp {e : Fin m' → Fin m} {e₂ : Fin m'' → Fin m'}
    (hR : MeetsCircles circ (Set.range (e ∘ e₂))) :
    MeetsCircles (fun p => circ (e p.1, p.2)) (Set.range e₂) := by
  intro b p
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hR b (e p)
  exact ⟨_, ⟨r, rfl⟩, hr⟩

section Comp

variable {e : Fin m' → Fin m} {e₂ : Fin m'' → Fin m'} (hR : MeetsCircles circ (Set.range e))
  (he : Injective e) (hR₂ : MeetsCircles (fun p => circ (e p.1, p.2)) (Set.range e₂))

include hR₂

/-- The arcs that skip crossings of the code without some crossings skip those as well. -/
theorem liftDart_far (u : Fin m' × ZMod 4) :
    liftDart e (far (isDartCode_deleteEdge (hc := hc) e hR he) (Set.range e₂) u) =
      far hc (Set.range (e ∘ e₂)) (liftDart e u) := by
  have hsub : Set.range (e ∘ e₂) ⊆ Set.range e := Set.range_comp_subset_range e₂ e
  have hmem : ∀ p : Fin m', e p ∈ Set.range (e ∘ e₂) ↔ p ∈ Set.range e₂ := fun p => by
    rw [Set.range_comp, he.mem_set_image]
  have hR₁₂ := meetsCircles_comp hR hR₂
  set hc₁ := isDartCode_deleteEdge (hc := hc) e hR he
  refine line_induction (hc := hc₁) (motive := fun u =>
    liftDart e (far hc₁ (Set.range e₂) u) = far hc (Set.range (e ∘ e₂)) (liftDart e u)) hR₂
    (fun u h => ?_) (fun u h ih => ?_) u
  all_goals
    have hl : liftDart e (deleteEdge e hR (hc := hc) u) = far hc (Set.range e) (liftDart e u) :=
      lift_deleteEdge e hR u
    have hfar := far_of_subset (hc := hc) hR hR₁₂ hsub (liftDart e u)
    rw [← hl] at hfar
  · rw [far_eq h]
    exact (hfar.1 ((hmem _).2 h)).symm
  · rw [← far_east hR₂ h, ih, east_eq]
    exact (hfar.2 fun h' => h ((hmem _).1 h')).symm

/-- The starts of the lines of the code without some crossings. -/
theorem liftDart_start (u : Fin m' × ZMod 4) :
    liftDart e (start (isDartCode_deleteEdge (hc := hc) e hR he) (Set.range e₂) u) =
      start hc (Set.range (e ∘ e₂)) (liftDart e u) := by
  have hR₁₂ := meetsCircles_comp hR hR₂
  have hsub : Set.range (e ∘ e₂) ⊆ Set.range e := Set.range_comp_subset_range e₂ e
  rw [← far_edge hR₂, liftDart_far hR he hR₂,
    show liftDart e (deleteEdge e hR (hc := hc) u) = far hc (Set.range e) (liftDart e u) from
      lift_deleteEdge e hR u,
    show far hc (Set.range e) (liftDart e u) = edge (last hc (Set.range e) (liftDart e u)) from rfl,
    far_edge hR₁₂, ← start_of_subset hR hR₁₂ hsub,
    start_last hR, start_of_mem (show (liftDart e u).1 ∈ Set.range e from ⟨u.1, rfl⟩)]

/-- **Deleting twice is deleting once.** -/
theorem deleteEdge_deleteEdge (he₂ : Injective e₂) (d : Fin m'' × ZMod 4) :
    deleteEdge e₂ hR₂ (hc := isDartCode_deleteEdge (hc := hc) e hR he) d =
      deleteEdge (e ∘ e₂) (meetsCircles_comp hR hR₂) (hc := hc) d := by
  refine liftDart_injective (he.comp he₂) ?_
  have h := lift_deleteEdge (hc := isDartCode_deleteEdge (hc := hc) e hR he) e₂ hR₂ d
  have h' := congrArg (liftDart e) h
  rw [liftDart_far hR he hR₂] at h'
  exact h'.trans (lift_deleteEdge (hc := hc) (e ∘ e₂) (meetsCircles_comp hR hR₂) d).symm

end Comp

/-! ### The mirror -/

theorem liftDart_mirrorEnd (e : Fin m' → Fin m) (d : Fin m' × ZMod 4) :
    liftDart e (mirrorEnd d) = mirrorEnd (liftDart e d) :=
  rfl

theorem liftDart_mirrorCorner (e : Fin m' → Fin m) (d : Fin m' × ZMod 4) :
    liftDart e (mirrorCorner d) = mirrorCorner (liftDart e d) :=
  rfl

/-- Skipping crossings commutes with the mirror. -/
theorem far_mirror {K : Set (Fin m)} (hK : MeetsCircles circ K) (u : Fin m × ZMod 4) :
    far (isDartCode_mirror hc) K u = mirrorEnd (far hc K (mirrorEnd u)) := by
  refine line_induction (hc := isDartCode_mirror hc) (motive := fun u =>
    far (isDartCode_mirror hc) K u = mirrorEnd (far hc K (mirrorEnd u))) hK
    (fun u h => ?_) (fun u h ih => ?_) u
  · rw [far_eq h, far_eq (show (edge (mirrorEnd u)).1 ∈ K from h)]
    rfl
  · have e1 : (codeMap (isDartCode_mirror hc)).east u =
        mirrorEnd ((codeMap hc).east (mirrorEnd u)) := by
      rw [CodeDarts.codeMap_east, CodeDarts.codeMap_east, ← step_mirrorEdge, mirrorEnd_mirrorEnd]
    rw [← far_east hK h, ih, e1, mirrorEnd_mirrorEnd,
      far_east hK (show (edge (mirrorEnd u)).1 ∉ K from h)]

/-- The starts of lines commute with the mirror. -/
theorem start_mirror {K : Set (Fin m)} (hK : MeetsCircles circ K) (u : Fin m × ZMod 4) :
    start (isDartCode_mirror hc) K u = mirrorEnd (start hc K (mirrorEnd u)) := by
  rw [← far_edge hK, far_mirror (hc := hc) hK, mirrorEdge, mirrorEnd_mirrorEnd, far_edge hK]

/-- **Deleting crossings commutes with the mirror.** -/
theorem deleteEdge_mirror {e : Fin m' → Fin m} (hR : MeetsCircles circ (Set.range e))
    (he : Injective e) :
    deleteEdge e hR (hc := isDartCode_mirror hc) = mirrorEdge (deleteEdge e hR (hc := hc)) := by
  funext d
  refine liftDart_injective he ?_
  refine (lift_deleteEdge (hc := isDartCode_mirror hc) e hR d).trans ?_
  rw [far_mirror (hc := hc) hR, mirrorEdge, liftDart_mirrorEnd]
  exact congrArg mirrorEnd (lift_deleteEdge (hc := hc) e hR (mirrorEnd d)).symm

/-! ### The basepoint -/

variable {P : Finset (Fin m × ZMod 4)} {e : Fin m' → Fin m}

/-- **Kept corners at the basepoint lie at the new basepoint.** -/
theorem mem_deleteBase_of_mem (hR : MeetsCircles circ (Set.range e))
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) {d : Fin m' × ZMod 4} (h : liftDart e d ∈ P) :
    d ∈ deleteBase hc e P := by
  classical
  cases hcol : endColour d
  · have hx : endColour (facePrev edge (liftDart e d)) = true := by
      rw [endColour_facePrev hc, endColour_liftDart, hcol]
      rfl
    refine mem_filter.2 ⟨mem_univ _, _, (hsat _).1 (by rwa [faceNext_facePrev hc]), hx, 1, ?_⟩
    have hk : (edge (facePrev edge (liftDart e d))).1 ∈ Set.range e := by
      rw [facePrev, hc.edge_edge]
      exact ⟨d.1, rfl⟩
    rw [iterate_one, skipNext, last_start hR, last_eq hk, faceNext_facePrev hc]
  · exact mem_filter.2 ⟨mem_univ _, _, h, hcol, 0, start_of_mem ⟨d.1, rfl⟩⟩

/-- The regions of the mirror at the basepoint. -/
theorem faceNext_mem_mirrorBase (hc : IsDartCode edge circ)
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (d : Fin m × ZMod 4) :
    faceNext (mirrorEdge edge) d ∈ mirrorBase P ↔ d ∈ mirrorBase P := by
  obtain ⟨c, rfl⟩ : ∃ c, d = mirrorCorner (faceNext edge c) :=
    ⟨facePrev edge (mirrorCorner d), by rw [faceNext_facePrev hc, mirrorCorner_mirrorCorner]⟩
  rw [faceNext_mirrorEdge hc.edge_edge, mem_mirrorBase, mem_mirrorBase,
    mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner, hsat]

/-- **The basepoint of the mirror without some crossings** is the mirror of that of the code. -/
theorem deleteBase_mirror (hR : MeetsCircles circ (Set.range e)) (he : Injective e)
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    deleteBase (isDartCode_mirror hc) e (mirrorBase P) = mirrorBase (deleteBase hc e P) := by
  have hc' := isDartCode_deleteEdge (hc := hc) e hR he
  have hinj := liftDart_injective he
  set f := faceNext (deleteEdge e hR (hc := hc)) with hf
  have key : ∀ x : Fin m × ZMod 4, endColour x = true → ∀ a : Fin m' × ZMod 4,
      liftDart e a = start hc (Set.range e) x →
        start (isDartCode_mirror hc) (Set.range e) (mirrorCorner (faceNext edge x)) =
          liftDart e (mirrorCorner (f a)) := by
    intro x _ a ha
    have e1 : mirrorEnd (mirrorCorner (faceNext edge x)) = edge x := by
      refine Prod.ext rfl ?_
      show -(-((edge x).2 - 1) - 1) = (edge x).2
      ring
    have e2 : far hc (Set.range e) (liftDart e a) = start hc (Set.range e) (edge x) := by
      rw [ha, far_start hR, ← far_edge hR, hc.edge_edge]
    rw [start_mirror (hc := hc) hR, e1, liftDart_mirrorCorner, hf, liftDart_faceNext, skipNext,
      ← e2]
    refine Prod.ext rfl ?_
    show -(far hc (Set.range e) (liftDart e a)).2 =
      -((far hc (Set.range e) (liftDart e a)).2 - 1) - 1
    ring
  have hcolour : ∀ x, endColour (mirrorCorner (faceNext edge x)) = endColour x := fun x => by
    rw [← endColour_mirrorEnd, ← hc.colour_edge x]
    refine congrArg endColour (Prod.ext rfl ?_)
    show -(-((edge x).2 - 1) - 1) = (edge x).2
    ring
  have hface : ∀ a, f a ∈ faceOf (deleteEdge e hR (hc := hc)) a := fun _ =>
    (mem_faceOf_iff hc'.edge_edge).2 ⟨1, rfl⟩
  ext d
  rw [mem_mirrorBase, mem_deleteBase_iff (hc := hc) hR he,
    mem_deleteBase_iff (hc := isDartCode_mirror hc) hR he, deleteEdge_mirror (hc := hc) hR he]
  constructor
  · rintro ⟨w, hw, hcol, a, ha, hd⟩
    obtain ⟨x, rfl⟩ : ∃ x, mirrorCorner (faceNext edge x) = w :=
      ⟨facePrev edge (mirrorCorner w), by rw [faceNext_facePrev hc, mirrorCorner_mirrorCorner]⟩
    have hcol' : endColour x = true := (hcolour x).symm.trans hcol
    obtain ⟨a₀, ha₀⟩ := exists_liftDart_eq (start_mem (hc := hc) hR x)
    refine ⟨x, (hsat x).1 (by rwa [mem_mirrorBase, mirrorCorner_mirrorCorner] at hw), hcol', a₀,
      ha₀, ?_⟩
    rw [key x hcol' a₀ ha₀] at ha
    rw [hinj ha, faceOf_mirrorEdge hc'.edge_edge, mem_image_mirrorCorner] at hd
    rwa [CodeDarts.faceOf_eq_of_mem hc'.edge_edge (hface a₀)] at hd
  · rintro ⟨x, hx, hcol, a, ha, hd⟩
    refine ⟨mirrorCorner (faceNext edge x), ?_, ?_, mirrorCorner (f a), (key x hcol a ha).symm, ?_⟩
    · rw [mem_mirrorBase, mirrorCorner_mirrorCorner, hsat]
      exact hx
    · exact (hcolour x).trans hcol
    · rw [faceOf_mirrorEdge hc'.edge_edge, mem_image_mirrorCorner,
        CodeDarts.faceOf_eq_of_mem hc'.edge_edge (hface a)]
      exact hd

end FloerAnalysis.Gadget
