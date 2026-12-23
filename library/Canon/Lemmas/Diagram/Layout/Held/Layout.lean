/-
Layouts of frames some of whose arcs are held in a region of the plane.
-/
import Canon.Lemmas.Diagram.Layout.ArcUpdate
import Canon.Lemmas.Diagram.Layout.Held.Basic
import Canon.Lemmas.Diagram.Layout.Motion

/-!
# Layouts with held arcs

In a frame some arcs are held: they lie in a closed region of the plane and only serve to close the
other ones to circles.  In a layout with held arcs the other arcs are drawn off the region, and are
stacked as in a layout.  Such a layout is spatial off the held arcs, and an isotopy of the plane
that moves nothing in the region carries it through such layouts.

## Main definitions and results

* `Diagram.Layout.Frame.held`: the parameters of the held arcs, ends included.
* `Diagram.Layout.IsLayoutOff`: a layout with held arcs.
* `Diagram.Layout.IsLayoutOff.isSpatialOff`, `Diagram.Layout.IsLayoutOff.joinedOff_comp_isotopy`.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {k : ℕ}

/-- The parameters on the arcs of `H`, the ends of the arcs included. -/
def Frame.held (F : Frame k) (H : Finset F.Arc) : Set (CirclePoint k) :=
  {x | ∃ e ∈ H, F.OnStretch e (F.start e) (F.stop e) x}

/-- A layout whose arcs in `H` are held in the region `O`: the projection shows the crossings and
has no other double points at the prohibited parameters; off the held arcs it is immersed, free arcs
are embedded and stacked by their ranks; the held arcs are exactly the part in the region, and near
them the height is zero. -/
structure IsLayoutOff (F : Frame k) (H : Finset F.Arc) (O : Set (EuclideanSpace ℝ (Fin 2))) (η : ℝ)
    (rank : F.Arc → ℕ) (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ) : Prop
    extends IsProjection F η p where
  /-- The height is smooth. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (z i)
  /-- The height is periodic. -/
  periodic_height : ∀ i, Function.Periodic (z i) (2 * Real.pi)
  /-- The over branch is higher. -/
  over_higher : ∀ c, z (F.under c).1 (F.under c).2 < z (F.over c).1 (F.over c).2
  /-- The projection is immersed off the held arcs. -/
  immersed_off : ∀ x ∉ F.held H, deriv (p x.1) x.2 ≠ 0
  /-- An arc that is not held has no double point with itself. -/
  embedded : ∀ e ∉ H, ∀ x y, F.InArc e x → F.InArc e y → p x.1 x.2 = p y.1 y.2 → SamePoint x y
  /-- Where two free arcs that are not held meet the one of higher rank is higher. -/
  stacked : ∀ e ∉ H, ∀ e' ∉ H, ∀ x y, e ∉ F.tree → e' ∉ F.tree → F.InArc e x → F.InArc e' y →
    p x.1 x.2 = p y.1 y.2 → e ≠ e' →
      rank e < rank e' ∧ z x.1 x.2 < z y.1 y.2 ∨ rank e' < rank e ∧ z y.1 y.2 < z x.1 x.2
  /-- The held arcs are the part in the region. -/
  mem_iff : ∀ x, p x.1 x.2 ∈ O ↔ x ∈ F.held H
  /-- Near the held arcs the height is zero. -/
  flat : ∀ x ∈ F.held H, ∀ᶠ t in 𝓝 x.2, z x.1 t = 0

variable {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))} {η η' : ℝ}
  {rank : F.Arc → ℕ} {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin k → ℝ → ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 2))}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- Belonging to a held arc depends only on the point of the circles. -/
theorem Frame.held_congr {x y : CirclePoint k} (h : SamePoint x y) (hy : y ∈ F.held H) :
    x ∈ F.held H :=
  hy.imp fun _ he => ⟨he.1, he.2.congr h⟩

/-- The interior of an arc that is not held contains no point of a held arc. -/
theorem Frame.InArc.notMem_held {e : F.Arc} {x : CirclePoint k} (hx : F.InArc e x) (he : e ∉ H) :
    x ∉ F.held H := fun ⟨_, ha, h⟩ => he (hx.eq_of_onStretch h ▸ ha)

/-- The interior of a held arc consists of held points. -/
theorem Frame.InArc.mem_held {e : F.Arc} {x : CirclePoint k} (hx : F.InArc e x) (he : e ∈ H) :
    x ∈ F.held H := ⟨e, he, hx.1, hx.2.imp fun _ hn => ⟨hn.1.le, hn.2.le⟩⟩

/-- A point that is not held lies inside an arc that is not held, or is a node. -/
theorem Frame.exists_inArc_or_isNode_of_notMem_held {x : CirclePoint k} (hx : x ∉ F.held H) :
    (∃ e ∉ H, F.InArc e x) ∨ F.IsNode x :=
  (Frame.exists_inArc_or_isNode x).imp_left fun ⟨e, he⟩ => ⟨e, fun h => hx (he.mem_held h), he⟩

namespace IsLayoutOff

/-- A layout with held arcs lifts to curves that are embedded off the held arcs. -/
theorem isSpatialOff (h : IsLayoutOff F H O η rank p z) : IsSpatialOff (F.held H) O p z where
  contDiff_proj := h.contDiff
  contDiff_height := h.contDiff_height
  periodic_proj := h.periodic
  periodic_height := h.periodic_height
  immersed x hx e := absurd e (h.immersed_off x hx)
  injective x hx y hy e e' := by
    have key : ∀ x y : CirclePoint k, F.Prohibited η x → p x.1 x.2 = p y.1 y.2 →
        z x.1 x.2 = z y.1 y.2 → SamePoint x y := by
      intro x y hx e e'
      refine (h.unique x y hx e).resolve_right ?_
      rintro ⟨c, h1⟩
      have h0 := h.over_higher c
      rcases h1 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
        rw [hx'.apply_eq h.periodic_height, hy'.apply_eq h.periodic_height] at e' <;> linarith
    by_cases hxP : F.Prohibited η x
    · exact key x y hxP e e'
    by_cases hyP : F.Prohibited η y
    · exact (key y x hyP e.symm e'.symm).symm
    obtain ⟨a, haH, ha⟩ := (Frame.exists_inArc_or_isNode_of_notMem_held hx).resolve_right fun hn =>
      hxP (hn.prohibited h.margin.1.le)
    obtain ⟨b, hbH, hb⟩ := (Frame.exists_inArc_or_isNode_of_notMem_held hy).resolve_right fun hn =>
      hyP (hn.prohibited h.margin.1.le)
    by_cases hab : a = b
    · subst hab
      exact h.embedded a haH x y ha hb e
    · rcases h.stacked a haH b hbH x y (fun ht => hxP (ha.prohibited ht))
        (fun ht => hyP (hb.prohibited ht)) ha hb e hab with ⟨-, hz⟩ | ⟨-, hz⟩ <;> linarith
  above x hx hO := absurd ((h.mem_iff x).1 hO) hx

/-- The margin of a layout may be made smaller. -/
theorem mono (h : IsLayoutOff F H O η rank p z) (h0 : 0 < η') (hle : η' ≤ η) :
    IsLayoutOff F H O η' rank p z :=
  { h with toIsProjection := h.toIsProjection.mono h0 hle }

/-- An isotopy of the plane that moves nothing in the region carries a layout with held arcs to one
with the same heights. -/
theorem comp_isotopy (h : IsLayoutOff F H O η rank p z) (hφ : CompactFamily.IsIsotopy C φ)
    (hC : C ⊆ Oᶜ) (s : ℝ) : IsLayoutOff F H O η rank (fun i t => φ s (p i t)) z where
  toIsProjection := h.toIsProjection.comp_isotopy hφ s
  contDiff_height := h.contDiff_height
  periodic_height := h.periodic_height
  over_higher := h.over_higher
  immersed_off x hx := deriv_comp_isotopy_ne_zero hφ (h.contDiff _) s (h.immersed_off x hx)
  embedded a ha x y hx hy e := h.embedded a ha x y hx hy ((hφ.bijective s).1 e)
  stacked a ha b hb x y ha' hb' hx hy e :=
    h.stacked a ha b hb x y ha' hb' hx hy ((hφ.bijective s).1 e)
  mem_iff x := by
    rw [← h.mem_iff]
    by_cases hx : p x.1 x.2 ∈ C
    · exact iff_of_false (hC (hφ.apply_mem hx)) (hC hx)
    · rw [hφ.eq_self s _ hx]
  flat := h.flat

/-- A layout with held arcs is joined to its image under the end of an isotopy that moves nothing in
the region. -/
theorem joinedOff_comp_isotopy (h : IsLayoutOff F H O η rank p z) (hφ : CompactFamily.IsIsotopy C φ)
    (hC : C ⊆ Oᶜ) : JoinedOff (F.held H) O p z (fun i t => φ 1 (p i t)) z :=
  joinedOff_of_family (P := fun s i t => φ s (p i t)) (Z := fun _ => z)
    (fun i => hφ.contDiff.comp (contDiff_fst.prodMk ((h.contDiff i).comp contDiff_snd)))
    (fun i => (h.contDiff_height i).comp contDiff_snd)
    (fun s => (h.comp_isotopy hφ hC s).isSpatialOff)
    (fun x hx => by
      have hx' : p x.1 x.2 ∉ C := fun hm => hC hm ((h.mem_iff x).2 hx)
      have hev : ∀ᶠ v in 𝓝 (p x.1 x.2), v ∉ C := hφ.isCompact.isClosed.isOpen_compl.mem_nhds hx'
      filter_upwards [(h.contDiff x.1).continuous.continuousAt.eventually hev] with t ht s
      exact ⟨hφ.eq_self s _ ht, rfl⟩)
    ⟨funext fun i => funext fun t => hφ.zero (p i t), rfl⟩ ⟨rfl, rfl⟩

end IsLayoutOff

end Diagram.Layout
