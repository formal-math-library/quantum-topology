/-
A drawn surface mapped into itself off its boundary.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Regions

/-!
# The push of a drawn surface

The push off the boundary, read in the drawn surface, maps the surface one to one and continuously
onto what the band leaves, straight up in each chart of the band.  Whatever is drawn on the surface
is drawn again after the push, locally finitely if it was so.

## Main definitions and results

* `FinePattern.Drawing.pushMap`, `FinePattern.Drawing.pushMap_bandChart`.
* `FinePattern.Drawing.image_pushMap`, `FinePattern.Drawing.continuousOn_pushMap`,
  `FinePattern.Drawing.injOn_pushMap`.
* `FinePattern.Drawing.pushed`: a drawing on the surface, pushed.
-/

universe u v w

noncomputable section

open Set Topology

namespace FinePattern.Drawing

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X} {W : Type*} [TopologicalSpace W] (D : Drawing (cliques G) W)
  (B : Collar G b σ)

/-- The push read in the drawn surface. -/
def pushMap (z : W) : W := (D.shrink B).map (Function.invFunOn D.map (body (cliques G)) z)

/-- At the point of a weight it is the point of the pushed weight. -/
theorem pushMap_map {y : V → ℝ} (hy : y ∈ body (cliques G)) :
    D.pushMap B (D.map y) = (D.shrink B).map y :=
  congrArg (D.shrink B).map (D.injOn.leftInvOn_invFunOn hy)

/-- It goes onto the pushed surface. -/
theorem image_pushMap : D.pushMap B '' D.support = (D.shrink B).support := by
  rw [support, support, image_image]
  exact image_congr fun y hy => D.pushMap_map B hy

/-- It keeps the surface. -/
theorem mapsTo_pushMap : MapsTo (D.pushMap B) D.support D.support := by
  rintro _ ⟨y, hy, rfl⟩
  rw [D.pushMap_map B hy]
  exact mem_image_of_mem _ (B.mapsTo_shrink hy)

/-- **It is one to one.** -/
theorem injOn_pushMap : InjOn (D.pushMap B) D.support := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
  rw [D.pushMap_map B hy, D.pushMap_map B hy'] at h
  rw [(D.shrink B).injOn hy hy' h]

/-- **It is continuous.** -/
theorem continuousOn_pushMap [T2Space W] (h : D.LocallyFiniteCells) :
    ContinuousOn (D.pushMap B) D.support := by
  rw [D.support_eq, biUnion_eq_iUnion]
  exact h.continuousOn_iUnion (fun t => (D.isCompact_cell t.2).isClosed) fun t =>
    continuousOn_image_of_comp (isCompact_weights _) (D.continuousOn _ t.2)
      (((D.shrink B).continuousOn _ t.2).congr fun y hy =>
        D.pushMap_map B (weights_subset_body t.2 hy))

/-- **In the chart of the band it goes straight up.** -/
theorem pushMap_bandChart (x : X) (r : ℝ) :
    D.pushMap B (D.bandChart B x (r, 0)) = D.bandChart B x (r, 1) := by
  have hz : (Int.fract r, (0 : ℝ) / 2) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by norm_num, by norm_num⟩
  refine (D.pushMap_map B (B.square_mem_body _ hz)).trans (congrArg D.map ?_)
  show B.shrink (B.square _ (Int.fract r, (0 : ℝ) / 2)) = _
  rw [B.shrink_square hz]
  simp [pushLevel, Collar.strip]

variable {V' : Type v} {K : Set (Finset V')} (E : Drawing K W) (hE : E.support ⊆ D.support)
  [T2Space W] (h : D.LocallyFiniteCells)

/-- **A drawing on the surface, pushed.** -/
def pushed : Drawing K W where
  map := D.pushMap B ∘ E.map
  continuousOn t ht := (D.continuousOn_pushMap B h).comp (E.continuousOn t ht) fun _ hy =>
    hE (E.cell_subset_support ht (mem_image_of_mem _ hy))
  injOn := (D.injOn_pushMap B).comp E.injOn fun _ hy => hE (mem_image_of_mem _ hy)

/-- The cells are pushed. -/
theorem cell_pushed (t : Finset V') : (D.pushed B E hE h).cell t = D.pushMap B '' E.cell t := by
  rw [cell, cell, ← image_comp]
  rfl

/-- The drawn set is pushed. -/
theorem support_pushed : (D.pushed B E hE h).support = D.pushMap B '' E.support := by
  rw [support, support, ← image_comp]
  rfl

/-- **Local finiteness stays.** -/
theorem LocallyFiniteCells.pushed (hEf : E.LocallyFiniteCells) :
    (D.pushed B E hE h).LocallyFiniteCells := fun w => by
  obtain ⟨U, hU, hfin⟩ := h.shrink B w
  refine ⟨U, hU, (hEf.finite_nonempty_inter_compact
    (hfin.isCompact_biUnion fun t _ => D.isCompact_cell t.2)).subset ?_⟩
  rintro t ⟨_, ⟨y, hy, rfl⟩, hyU⟩
  obtain ⟨a, ha, hay⟩ := hE (E.cell_subset_support t.2 (mem_image_of_mem _ hy))
  obtain ⟨s, hs, has⟩ := mem_iUnion₂.1 ha
  refine ⟨E.map y, mem_image_of_mem _ hy,
    mem_iUnion₂.2 ⟨⟨s, hs⟩, ⟨_, ⟨a, has, ?_⟩, hyU⟩, a, has, hay⟩⟩
  show (D.shrink B).map a = D.pushMap B (E.map y)
  rw [← hay, D.pushMap_map B ha]

end FinePattern.Drawing

end
