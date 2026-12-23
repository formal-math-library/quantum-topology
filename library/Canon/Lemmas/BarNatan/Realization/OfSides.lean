/-
A frame with the right winding numbers on its sides shows the record.
-/
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.Realization.SideValue
import Canon.Lemmas.BarNatan.RelabelOfMap

/-!
# Plane records from the sides of the parts

If sides with the same region have the same winding numbers, then the regions of the record are
those of the diagram of the frame.

## Main results

* `AdditionalLemmas.isPlaneRecord_of_sideValue`.
-/

open BarNatan OrientedTangleDiagram Set

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-- Every region lies on a side. -/
theorem region_surjective : Function.Surjective (region (X := X)) := by
  refine X.toTangleDiagram.surjective_of_covers region ⟨none, rfl⟩ (fun x => ?_) fun l r hr => ?_
  · exact ⟨some (Sum.inl (dartOf x)), congrArg X.region (inr_dartOf x)⟩
  · rw [← mk_left_other, Sym2.mem_iff] at hr
    rcases hr with rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The winding numbers on a side are those of a region of the plane. -/
theorem sideValue_mem (σ : Side X) : sideValue F σ ∈ F.partData.values := by
  rcases σ with _ | d | ⟨l, b⟩
  · exact mem_insert _ _
  · exact F.partData.sideValue_mem d
  · exact F.partData.rightValue_mem (F.partData.isSimple_free l 0)
      (by rcases b with _ | _ <;> norm_num)

/-- The region on the left of a closed curve without crossings, in the record of the frame. -/
private theorem left_ofFrame (l : Fin X.arcs.loops) :
    (X.ofFrame F).left l = X.frameRegion F (sideValue_mem (some (Sum.inr (l, true)))) := by
  have h1 := F.partData.rightValue_free l
  have h2 : ∀ {v w} (hv : v ∈ F.partData.values) (hw : w ∈ F.partData.values), v = w →
      X.frameRegion F hw = X.frameRegion F hv := by rintro v _ hv hw rfl; rfl
  simp only [ofFrame]
  split_ifs with h3
  exacts [h2 _ _ (h1.trans (if_pos h3)), h2 _ _ (h1.trans (if_neg h3))]

/-- **If sides with the same region have the same winding numbers, the frame shows the record.** -/
theorem isPlaneRecord_of_sideValue
    (h : ∀ σ τ : Side X, region σ = region τ → sideValue F σ = sideValue F τ) :
    X.IsPlaneRecord F := by
  classical
  rw [isPlaneRecord_iff]
  let g : Fin X.regions → Fin (X.ofFrame F).regions := fun r =>
    X.frameRegion F (sideValue_mem (F := F) (Function.surjInv region_surjective r))
  have hg : ∀ σ, g (region σ) = X.frameRegion F (sideValue_mem (F := F) σ) := fun σ =>
    congrArg (X.frameRegionEquiv F)
      (Subtype.ext (h _ _ (Function.surjInv_eq region_surjective _)))
  have hx : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) ([] : List Bool).length,
      TangleDiagram.relabel (Equiv.refl _) (fun _ => 0) x = x := fun x => by
    rcases x with q | ⟨c, p⟩
    · rfl
    · simp [TangleDiagram.relabel]
  refine isRelabelling_of_map (fun x => ?_) (fun c => ?_) (fun x => ?_) g (fun x => ?_) ?_
    (fun l => ?_) fun l => ?_
  · exact (congrArg _ (hx x)).trans (hx _).symm
  · show X.oddOver c = (X.oddOver c != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3))
    simp
  · exact congrArg _ (hx x)
  · refine (congrArg _ (hx x)).trans (Eq.trans ?_ (congrArg g (congrArg X.region (inr_dartOf x))))
    exact (hg (some (Sum.inl (dartOf x)))).symm
  · exact (hg none).symm
  · have h1 := F.partData.rightValue_free_pair l 0 (s := -1) (by norm_num)
    rw [neg_neg] at h1
    have h2 : ∀ {v w v' w'} (hv : v ∈ F.partData.values) (hw : w ∈ F.partData.values)
        (hv' : v' ∈ F.partData.values) (hw' : w' ∈ F.partData.values), s(v, w) = s(v', w') →
        s(X.frameRegion F hv, X.frameRegion F hw) = s(X.frameRegion F hv', X.frameRegion F hw') :=
      fun hv hw hv' hw' e => by
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, Sym2.eq_swap]
    refine (h2 _ _ (sideValue_mem (some (Sum.inr (l, true))))
      (sideValue_mem (some (Sum.inr (l, false)))) h1.symm).trans ?_
    rw [← hg, ← hg]
    exact congrArg (Sym2.map g) (mk_left_other l)
  · exact (left_ofFrame l).trans (hg (some (Sum.inr (l, true)))).symm

end AdditionalLemmas

end
