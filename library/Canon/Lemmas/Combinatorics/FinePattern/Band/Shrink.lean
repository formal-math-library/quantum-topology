/-
A drawn surface pushed off its boundary.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Cover
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic

/-!
# Pushing off the boundary

In every square of the band the level `s` goes to `(1 + s) / 2` and the rest of the surface stays
fixed.  The image is the part that is at most three quarters on the boundary, what is cut off is
the band below the level one half, and a drawing composed with the push is again a drawing.  The
vertex at a position goes to the point on the edge to its chosen vertex with three quarters at the
position, and that edge goes into itself.

## Main definitions and results

* `FinePattern.Collar.shrink`, `FinePattern.Collar.shrink_square`.
* `FinePattern.Collar.mapsTo_shrink`, `FinePattern.Collar.injOn_shrink`,
  `FinePattern.Collar.image_shrink_body`.
* `FinePattern.Collar.shrink_left`: the edge to a chosen vertex.
* `FinePattern.Drawing.shrink`: a drawing pushed off the boundary.
-/

universe u w

noncomputable section

open Set Topology

namespace FinePattern

/-- A function is continuous on the image of a compact set if it is so composed with the map onto
it. -/
theorem continuousOn_image_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space B] {f : A → B} {g : B → C} {K : Set A} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hgf : ContinuousOn (g ∘ f) K) : ContinuousOn g (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  obtain ⟨Z, hZ, hZK⟩ := continuousOn_iff_isClosed.1 hgf T hT
  refine ⟨f '' (Z ∩ K), ((hK.inter_left hZ).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  rw [← hZK, inter_eq_self_of_subset_left (image_mono inter_subset_right)]
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    exact ⟨a, ⟨hy, ha⟩, rfl⟩
  · rintro ⟨a, ⟨ha, haK⟩, rfl⟩
    exact ⟨ha, a, haK, rfl⟩

/-- The next level. -/
def pushLevel (z : ℝ × ℝ) : ℝ × ℝ := (z.1, (1 + z.2) / 2)

theorem pushLevel_mem {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    pushLevel z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨hz.1, by simp only [pushLevel]; linarith [hz.2.1], by simp only [pushLevel]; linarith [hz.2.2]⟩

namespace Collar

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X} (B : Collar G b σ)

open scoped Classical in
/-- **The push off the boundary.** -/
def shrink (y : V → ℝ) : V → ℝ :=
  if h : ∃ x, ∃ z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, B.square x z = y then
    B.square h.choose (pushLevel h.choose_spec.choose)
  else y

/-- On the band it raises the level. -/
theorem shrink_square {x : X} {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    B.shrink (B.square x z) = B.square x (pushLevel z) := by
  have h : ∃ x', ∃ z' ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, B.square x' z' = B.square x z :=
    ⟨x, z, hz, rfl⟩
  rw [shrink, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  refine (B.square_eq_iff _ (pushLevel_mem hz') (pushLevel_mem hz)).2 ?_
  rcases (B.square_eq_iff _ hz' hz).1 he with ⟨hx, e⟩ | ⟨hx, e₁, e₂, e₃⟩ | ⟨hx, e₁, e₂, e₃⟩
  · exact .inl ⟨hx, congrArg pushLevel e⟩
  · exact .inr (.inl ⟨hx, e₁, e₂, congrArg (fun s : ℝ => (1 + s) / 2) e₃⟩)
  · exact .inr (.inr ⟨hx, e₁, e₂, congrArg (fun s : ℝ => (1 + s) / 2) e₃⟩)

/-- Off the band it fixes all points. -/
theorem shrink_of_le {y : V → ℝ} (hy : boundaryWeight b y ≤ 1 / 2) : B.shrink y = y := by
  by_cases h : ∃ x, ∃ z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, B.square x z = y
  · obtain ⟨x, z, hz, rfl⟩ := h
    rw [B.boundaryWeight_square x hz] at hy
    rw [B.shrink_square hz, show pushLevel z = z from Prod.ext rfl (by
      simp only [pushLevel]; linarith [hz.2.2])]
  · exact dif_neg h

/-- A point of the surface is pushed along its square or is fixed. -/
theorem shrink_cases {y : V → ℝ} (hy : y ∈ body (cliques G)) :
    (∃ x, ∃ z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, B.square x z = y ∧
        B.shrink y = B.square x (pushLevel z)) ∨
      boundaryWeight b y < 1 / 2 ∧ B.shrink y = y := by
  rcases lt_or_ge (boundaryWeight b y) (1 / 2) with h | h
  · exact .inr ⟨h, B.shrink_of_le h.le⟩
  · obtain ⟨x, z, hz, rfl⟩ := B.exists_square_eq hy h
    exact .inl ⟨x, z, hz, rfl, B.shrink_square hz⟩

/-- The push keeps the surface. -/
theorem mapsTo_shrink : MapsTo B.shrink (body (cliques G)) (body (cliques G)) := fun y hy => by
  rcases B.shrink_cases hy with ⟨x, z, hz, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact B.square_mem_body x (pushLevel_mem hz)
  · exact hy

/-- **The push is one to one.** -/
theorem injOn_shrink : InjOn B.shrink (body (cliques G)) := by
  intro y hy y' hy' h
  rcases B.shrink_cases hy with ⟨x, z, hz, rfl, e⟩ | ⟨hb, e⟩ <;>
    rcases B.shrink_cases hy' with ⟨x', z', hz', rfl, e'⟩ | ⟨hb', e'⟩ <;> rw [e, e'] at h
  · refine (B.square_eq_iff x hz hz').2 ?_
    rcases (B.square_eq_iff x (pushLevel_mem hz) (pushLevel_mem hz')).1 h with
      ⟨hx, e⟩ | ⟨hx, e₁, e₂, e₃⟩ | ⟨hx, e₁, e₂, e₃⟩
    · simp only [pushLevel, Prod.mk.injEq] at e
      exact .inl ⟨hx, Prod.ext e.1 (by linarith [e.2])⟩
    · simp only [pushLevel] at e₁ e₂ e₃
      exact .inr (.inl ⟨hx, e₁, e₂, by linarith⟩)
    · simp only [pushLevel] at e₁ e₂ e₃
      exact .inr (.inr ⟨hx, e₁, e₂, by linarith⟩)
  · rw [← h, B.boundaryWeight_square x (pushLevel_mem hz)] at hb'
    simp only [pushLevel] at hb'
    linarith [hz.2.2]
  · rw [h, B.boundaryWeight_square x' (pushLevel_mem hz')] at hb
    simp only [pushLevel] at hb
    linarith [hz'.2.2]
  · exact h

/-- **Its image** is the surface without the band below the level one half. -/
theorem image_shrink_body :
    B.shrink '' body (cliques G) = {y ∈ body (cliques G) | boundaryWeight b y ≤ 3 / 4} := by
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨B.mapsTo_shrink hy, ?_⟩
    rcases B.shrink_cases hy with ⟨x, z, hz, -, e⟩ | ⟨hb, e⟩ <;> rw [e]
    · rw [B.boundaryWeight_square x (pushLevel_mem hz)]
      simp only [pushLevel]
      linarith [hz.2.1]
    · linarith
  · rintro ⟨hy, hb⟩
    rcases le_total (boundaryWeight b y) (1 / 2) with h | h
    · exact ⟨y, hy, B.shrink_of_le h⟩
    obtain ⟨x, z, hz, rfl⟩ := B.exists_square_eq hy h
    rw [B.boundaryWeight_square x hz] at hb
    have hw : (z.1, 2 * z.2 - 1) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hz.1, by linarith, by linarith [hz.2.2]⟩
    refine ⟨_, B.square_mem_body x hw, (B.shrink_square hw).trans ?_⟩
    congr 1
    exact Prod.ext rfl (by simp only [pushLevel]; ring)

/-- **The surface is the pushed surface and the band.** -/
theorem mem_image_shrink_or_band {y : V → ℝ} (hy : y ∈ body (cliques G)) :
    y ∈ B.shrink '' body (cliques G) ∨
      ∃ x, ∃ z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, z.2 < 1 / 2 ∧ B.square x z = y := by
  rcases le_or_gt (boundaryWeight b y) (3 / 4) with h | h
  · exact .inl (B.image_shrink_body.symm ▸ ⟨hy, h⟩)
  · obtain ⟨x, z, hz, rfl⟩ := B.exists_square_eq hy (by linarith)
    rw [B.boundaryWeight_square x hz] at h
    exact .inr ⟨x, z, hz, by linarith, rfl⟩

/-- **On the edge to a chosen vertex** the part at the boundary goes up that edge. -/
theorem shrink_left (x : X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.shrink ((1 - s / 2) • Pi.single (b x) (1 : ℝ) + (s / 2) • Pi.single (B.chosen x) 1) =
      (1 - (1 + s) / 4) • Pi.single (b x) (1 : ℝ) + ((1 + s) / 4) • Pi.single (B.chosen x) 1 := by
  have hs' : (1 + s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← B.square_left x hs, B.shrink_square ⟨⟨le_rfl, zero_le_one⟩, hs⟩, pushLevel,
    B.square_left x hs', show (1 + s) / 2 / 2 = (1 + s) / 4 by ring]

/-- The vertex at a position goes inside the edge to its chosen vertex. -/
theorem shrink_vertex (x : X) :
    B.shrink (Pi.single (b x) 1) =
      (3 / 4 : ℝ) • Pi.single (b x) (1 : ℝ) + (1 / 4 : ℝ) • Pi.single (B.chosen x) 1 := by
  have h := B.shrink_left x (s := 0) ⟨le_rfl, zero_le_one⟩
  norm_num at h
  exact h

/-- **The push is continuous where a map is composed with it**: a map continuous on each simplex
is so after the push. -/
theorem continuousOn_comp_shrink {Y : Type*} [TopologicalSpace Y] {f : (V → ℝ) → Y}
    (hf : ∀ t ∈ simplices (cliques G), ContinuousOn f (weights t)) {t : Finset V}
    (ht : t ∈ simplices (cliques G)) : ContinuousOn (f ∘ B.shrink) (weights t) := by
  have hX : {x | b x ∈ t ∨ b (σ x) ∈ t}.Finite :=
    (t.finite_toSet.preimage B.induced.injective.injOn).union
      ((t.finite_toSet.preimage B.induced.injective.injOn).preimage σ.injective.injOn)
  have : Finite {x | b x ∈ t ∨ b (σ x) ∈ t} := hX.to_subtype
  set A := weights t ∩ boundaryWeight b ⁻¹' Iic (1 / 2) with hA
  have hAc : IsClosed A :=
    (continuousOn_boundaryWeight b t).preimage_isClosed_of_isClosed (isClosed_weights t) isClosed_Iic
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcl : ∀ x : {x | b x ∈ t ∨ b (σ x) ∈ t},
      IsClosed (B.square x '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := fun x =>
    (hI.image_of_continuousOn (B.continuousOn_square x)).isClosed
  have hsq : ∀ x, ContinuousOn (f ∘ B.square x) (Icc 0 1 ×ˢ Icc (0 : ℝ) 1) := fun x => by
    set S := {s ∈ ((B.squareVertices x).powerset : Set (Finset V)) | s ∈ simplices (cliques G)}
    have hS : S.Finite := (Finset.finite_toSet _).subset fun s hs => hs.1
    have := hS.to_subtype
    refine ((locallyFinite_of_finite fun s : S => weights (s : Finset V)).continuousOn_iUnion
      (fun s => isClosed_weights _) fun s => hf _ s.2.2).comp (B.continuousOn_square x)
      fun z hz => ?_
    obtain ⟨s, hs, hsub, hm⟩ := B.square_carrier x hz
    exact mem_iUnion.2 ⟨⟨s, Finset.mem_powerset.2 hsub, hs⟩, hm⟩
  have hpush : ∀ x : {x | b x ∈ t ∨ b (σ x) ∈ t},
      ContinuousOn (f ∘ B.shrink) (B.square x '' (Icc 0 1 ×ˢ Icc (0 : ℝ) 1)) := fun x =>
    continuousOn_image_of_comp hI (B.continuousOn_square x)
      (((hsq x).comp (show Continuous pushLevel by unfold pushLevel; fun_prop).continuousOn
        fun z hz => pushLevel_mem hz).congr fun z hz => congrArg f (B.shrink_square hz))
  refine (((ContinuousOn.congr ((hf t ht).mono inter_subset_left) fun y hy =>
    congrArg f (B.shrink_of_le hy.2) : ContinuousOn (f ∘ B.shrink) A).union_of_isClosed
    ((locallyFinite_of_finite _).continuousOn_iUnion hcl hpush) hAc
    ((locallyFinite_of_finite _).isClosed_iUnion hcl))).mono fun y hy => ?_
  rcases le_total (boundaryWeight b y) (1 / 2) with h | h
  · exact .inl ⟨hy, h⟩
  · obtain ⟨x, z, hz, rfl⟩ := B.exists_square_eq (weights_subset_body ht hy) h
    exact .inr (mem_iUnion.2 ⟨⟨x, B.end_mem_of_square_mem x hz hy⟩, z, hz, rfl⟩)

end Collar

/-- **A drawing pushed off the boundary.** -/
def Drawing.shrink {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Type*}
    [TopologicalSpace W] (D : Drawing (cliques G) W) {X : Type w} {b : X → V} {σ : Equiv.Perm X}
    (B : Collar G b σ) : Drawing (cliques G) W where
  map := D.map ∘ B.shrink
  continuousOn _ ht := B.continuousOn_comp_shrink D.continuousOn ht
  injOn := D.injOn.comp B.injOn_shrink B.mapsTo_shrink

end FinePattern

end
