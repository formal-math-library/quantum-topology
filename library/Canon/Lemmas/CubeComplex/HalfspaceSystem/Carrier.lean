/-
The carrier of a hyperplane is convex.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Graph

/-!
# Convexity of carriers

The carrier of a hyperplane consists of the vertices next to it. Every vertex of a geodesic
between two vertices of the carrier is again next to the hyperplane.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} {X : HalfspaceSystem V P}

/-- A step is carried along a path whose hyperplanes all cross its own. -/
theorem IsPath.exists_step_parallel {v u : V} {p : P} {m : List P} (hm : X.IsPath v m u)
    (hcr : ∀ q ∈ m, X.Crosses p q) {w : V} (hw : X.Step v p w) : ∃ x, X.Step u p x := by
  induction hm generalizing w with
  | nil => exact ⟨w, hw⟩
  | cons hs _ ih =>
    obtain ⟨x, -, hx⟩ := exists_step_square hw.symm hs (hcr _ List.mem_cons_self)
    exact ih (fun q hq => hcr q (List.mem_cons_of_mem _ hq)) hx.symm

/-- The vertices of a geodesic inside one side of a hyperplane with both ends next to it are next
to it. -/
theorem exists_step_of_geodesic_same_side {v v' w w' u : V} {p : P} {l₁ l₂ : List P}
    (hv : X.Step v p w) (hv' : X.Step v' p w') (hside : X.side p v = X.side p v')
    (h₁ : X.IsPath v l₁ u) (h₂ : X.IsPath u l₂ v') (hnd : (l₁ ++ l₂).Nodup) :
    ∃ x, X.Step u p x :=
  h₁.exists_step_parallel
    (fun _ hq => crosses_of_carrier hv hv' hside (h₁.append h₂) hnd (List.mem_append_left _ hq)) hv

/-- **Convexity of the carrier**: every vertex of a geodesic between two vertices next to a
hyperplane is next to it. -/
theorem exists_step_of_geodesic {v v' w w' u : V} {p : P} {l₁ l₂ : List P}
    (hv : X.Step v p w) (hv' : X.Step v' p w') (h₁ : X.IsPath v l₁ u) (h₂ : X.IsPath u l₂ v')
    (hnd : (l₁ ++ l₂).Nodup) : ∃ x, X.Step u p x := by
  classical
  obtain ⟨hd₁, hd₂, hdisj⟩ := List.nodup_append.1 hnd
  by_cases hp₁ : p ∈ l₁
  · -- past the hyperplane: go back from the far end
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hp₁
    obtain ⟨c, -, hc⟩ := h₁.split
    cases hc with
    | @cons _ d _ _ _ hcd hd =>
      have hpl₂ : p ∉ l₂ := fun h => hdisj p hp₁ p h rfl
      have hpb : p ∉ b := (List.nodup_cons.1 (List.nodup_append.1 hd₁).2.1).1
      refine exists_step_of_geodesic_same_side hcd.symm hv'
        ((hd.append h₂).side_eq_of_notMem (by simp [hpb, hpl₂])) hd h₂ ?_
      exact hnd.sublist ((((List.sublist_cons_self p b).trans
        (List.sublist_append_right a _))).append_right l₂)
  by_cases hp₂ : p ∈ l₂
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hp₂
    obtain ⟨c, ha, hc⟩ := h₂.split
    cases hc with
    | @cons _ d _ _ _ hcd hd =>
      have hpa : p ∉ a := fun h => (List.nodup_append.1 hd₂).2.2 p h p List.mem_cons_self rfl
      refine exists_step_of_geodesic_same_side hv hcd
        ((h₁.append ha).side_eq_of_notMem (by simp [hp₁, hpa])) h₁ ha ?_
      exact hnd.sublist ((List.sublist_append_left a _).append_left l₁)
  exact exists_step_of_geodesic_same_side hv hv'
    ((h₁.append h₂).side_eq_of_notMem (by simp [hp₁, hp₂])) h₁ h₂ hnd

/-- Every vertex of a geodesic walk between two vertices next to a hyperplane is next to it. -/
theorem exists_step_of_mem_support {v v' w w' u : V} {p : P} (hv : X.Step v p w)
    (hv' : X.Step v' p w') (q : X.graph.Walk v v') (hq : q.length = X.graph.dist v v')
    (hu : u ∈ q.support) : ∃ x, X.Step u p x := by
  obtain ⟨l, -, hnd, hsupp⟩ := exists_nodup_isPath_of_geodesic q hq
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsupp u hu
  exact exists_step_of_geodesic hv hv' h₁ h₂ hnd

end CubeComplex.HalfspaceSystem
