/-
Chains of moves inside a disc give tangle maps.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.SmallMoves
import Canon.Lemmas.FloerLinks.TangleMaps.Composite

/-!
# Moves inside a disc give tangle maps

A chain of cuts, joins and moves of corners inside a disc has a tangle map in the disc, with the
class of a map of traces of an isotopy that takes every plain point to the free arc on which the
map of points of the chain has it.

## Main definitions

* `FloerLinks.InnerMoves.IsTraced`: a tangle map with the class of traces of an isotopy.

## Main results

* `FloerLinks.InnerMoves.exists_isTraced_path`: paths of positions have such maps.
* `FloerLinks.InnerMoves.InnerChain.exists_isTraced`: **chains have such maps.**
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink SmallMove TraceMatching TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A tangle map in the disc has the class of a map of traces of the isotopy, and where all
crossings lie outside the disc it is a flat map with a piece carried by the isotopy. -/
def IsTraced (N : ℕ) (U : Set (ℝ × ℝ)) (m : ℕ) (D D' : DrawnDiagram) (ω : PlaneIsotopy) : Prop :=
  ∃ (f F : GradedChainMap N D D' 0) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
    IsTangleMap U m f ∧ IsTraceMap ω σ F ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f =
        FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) F ∧
      (D.numCrossings = m → IsCarriedPiece U D D' ω f)

/-- **Composites**, if the middle reaches the rim at ends alone. -/
theorem IsTraced.trans {ψ χ : PlaneIsotopy} (h : IsTraced N U m D D' ψ)
    (h' : IsTraced N U m D' D'' χ) (hrim : TouchesRimAtEnds D' U) :
    ∃ ω : PlaneIsotopy,
      (∀ x, ω.toFun 1 x = χ.toFun 1 (ψ.toFun 1 x)) ∧ IsTraced N U m D D'' ω := by
  obtain ⟨f, F, σ, hf, hF, hfF, hfp⟩ := h
  obtain ⟨g, G, τ, hg, hG, hgG, hgp⟩ := h'
  obtain ⟨ω, hω, H, hH, e⟩ := hF.trans hG
  refine ⟨ω, hω, FoamKom.compose f g, H, _, hf.compose hg hrim, hH, ?_,
    fun hm => (hfp hm).compose (hgp ((Fin.equiv_iff_eq.1 ⟨σ⟩).symm.trans hm)) hω hrim⟩
  rw [e, ← hfF, ← hgG]
  exact FoamKom.homMk_compose (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) (Z := ⟨D''⟩) f g

/-- Standing still is traced. -/
theorem isTraced_refl (hA : AgreeOutside D D U m) (N : ℕ) :
    IsTraced N U m D D PlaneIsotopy.refl := by
  have h : IsSegmentSubdivision D D id (Equiv.refl _) :=
    ⟨fun _ => left_mem_segment ℝ _ _, fun _ => right_mem_segment ℝ _ _,
      fun _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩, fun a => ⟨a, rfl, rfl⟩, fun a => ⟨a, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨f, hf, hF⟩ := exists_cut_map hA h N
  exact ⟨f, f, _, hf, hF, rfl, fun hm => isCarriedPiece_cut (hm ▸ hA) h hF⟩

/-- **Paths of positions are traced**, plain segments going to those of the same number. -/
theorem exists_isTraced_path (T : ℝ → Fin D.numEdges → ℝ × ℝ)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition D (T t)) (hcont : ContinuousOn T (Icc 0 1))
    (hA : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      AgreeOutside (reposition D (T 0) (hT 0 (left_mem_Icc.2 zero_le_one)))
        (reposition D (T t) (hT t ht)) U m)
    (hrim : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), TouchesRimAtEnds (reposition D (T t) (hT t ht)) U)
    (N : ℕ) :
    ∃ ω : PlaneIsotopy, IsTraced N U m (reposition D (T 0) (hT 0 (left_mem_Icc.2 zero_le_one)))
        (reposition D (T 1) (hT 1 (right_mem_Icc.2 zero_le_one))) ω ∧
      ∀ e, D.IsPlain e → MapsTo (ω.toFun 1) (movedSegment D (T 0) e) (movedSegment D (T 1) e) := by
  let R : ℝ → ℝ → Prop := fun x y => ∀ (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1),
    ∃ ω : PlaneIsotopy,
      IsTraced N U m (reposition D (T x) (hT x hx)) (reposition D (T y) (hT y hy)) ω ∧
      ∀ e, D.IsPlain e → MapsTo (ω.toFun 1) (movedSegment D (T x) e) (movedSegment D (T y) e)
  have htrans : ∀ x y z, y ∈ Icc (0 : ℝ) 1 → R x y → R y z → R x z := by
    intro x y z hy h h' hx hz
    obtain ⟨ψ, hψ, hψ'⟩ := h hx hy
    obtain ⟨χ, hχ, hχ'⟩ := h' hy hz
    obtain ⟨ω, hω, hωt⟩ := hψ.trans hχ (hrim y hy)
    refine ⟨ω, hωt, fun e he p hp => ?_⟩
    rw [hω]
    exact hχ' e he (hψ' e he hp)
  refine (isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1) (fun x y => R x y ∧ R y x)
    (fun x hx => ?_) (fun x y z _ hy _ h h' => ⟨htrans x y z hy h.1 h'.1,
      htrans z y x hy h'.2 h.2⟩) (fun x y _ _ h => ⟨h.2, h.1⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨η, hη, hmove⟩ := exists_small_move (hT x hx)
    ((hA x hx).symm.trans (hA x hx)) (hrim x hx) N
  filter_upwards [hcont x hx (Metric.ball_mem_nhds (T x) hη), self_mem_nhdsWithin] with y hy hyI
  have hd : ∀ e, ‖T y e - T x e‖ < η := fun e =>
    (norm_le_pi_norm (T y - T x) e).trans_lt (mem_ball_iff_norm.1 hy)
  have h0 : ∀ e, ‖T x e - T x e‖ < η := fun e => by simpa using hη
  have hAx := (hA x hx).symm.trans (hA x hx)
  have hAy := (hA x hx).symm.trans (hA y hyI)
  refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩
  · obtain ⟨f, ψ, hf, hF, hm, hp⟩ := hmove _ _ (hT x hx) (hT y hyI) h0 hd hAx hAy
    exact ⟨ψ, ⟨f, f, _, hf, hF, rfl, hp⟩, hm⟩
  · obtain ⟨f, ψ, hf, hF, hm, hp⟩ := hmove _ _ (hT y hyI) (hT x hx) hd h0 hAy hAx
    exact ⟨ψ, ⟨f, f, _, hf, hF, rfl, hp⟩, hm⟩

/-- The free points of a subdivided diagram are those of the diagram. -/
theorem freeSupport_of_isSegmentSubdivision {p : Fin D'.numEdges → Fin D.numEdges}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : IsSegmentSubdivision D D' p σ) :
    diagramSupport D = diagramSupport D' ∧ freeSupport D = freeSupport D' := by
  have hplain : plainSupport D = plainSupport D' := (image_id _).symm.trans h.carriesDiagram.2.2.1
  have hsupp : diagramSupport D = diagramSupport D' := by
    refine Subset.antisymm (fun x hx => ?_)
      (iUnion_subset fun e => (h.segment_subset e).trans (subset_iUnion_of_subset (p e) Subset.rfl))
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    by_cases hp : D.IsPlain a
    · obtain ⟨e, -, he⟩ := mem_iUnion₂.1 (hplain.subset (mem_iUnion₂.2 ⟨a, hp, ha⟩))
      exact mem_iUnion.2 ⟨e, he⟩
    · obtain ⟨e, rfl, -⟩ := h.exists_first a
      obtain ⟨ht, hh⟩ := h.whole_of_not_isPlain hp
      exact mem_iUnion.2 ⟨e, by rwa [ht, hh]⟩
  refine ⟨hsupp, Set.ext fun x => and_congr (by rw [hsupp]) ⟨fun hx c' hc => ?_, fun hx c hc => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    refine hx c ?_
    unfold Placement.IsCrossPoint at hc ⊢
    rwa [(h.over c).2.1, (h.over c).2.2, (h.under c).2.1, (h.under c).2.2] at hc
  · refine hx (σ c) ?_
    unfold Placement.IsCrossPoint at hc ⊢
    rwa [(h.over c).2.1, (h.over c).2.2, (h.under c).2.1, (h.under c).2.2]

/-- Cutting in a disc keeps the rim reached at ends alone. -/
theorem touchesRimAtEnds_cut {p : Fin D'.numEdges → Fin D.numEdges}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hA : AgreeOutside D D' U m)
    (h : IsSegmentSubdivision D D' p σ) (hrim : TouchesRimAtEnds D U) :
    TouchesRimAtEnds D' U := by
  intro e he
  have hpe := (inDisc_parent_iff hA h e).2 he
  have hend : ∀ v ∈ segment ℝ (D.tail (p e)) (D.head (p e)), v ∉ interior U →
      v = D.tail (p e) ∧ (∃ e', ¬InDisc D' U e' ∧ D'.head e' = v) ∨
        v = D.head (p e) ∧ ∃ e', ¬InDisc D' U e' ∧ D'.tail e' = v := fun v hv hvU => by
    rw [← convexHull_pair] at hv
    have hmem := mem_of_mem_convexHull_of_notMem_interior hA.1
      (insert_subset hpe.1 (singleton_subset_iff.2 hpe.2)) hv hvU
    rcases hmem with rfl | hv'
    · obtain ⟨f, hf, hh⟩ := (hrim _ hpe).1.resolve_left hvU
      obtain ⟨f', hf', -, hh'⟩ := hA.exists_not_inDisc hf
      exact .inl ⟨rfl, f', hf', hh'.symm.trans hh⟩
    · obtain rfl := mem_singleton_iff.1 hv'
      obtain ⟨f, hf, hh⟩ := (hrim _ hpe).2.resolve_left hvU
      obtain ⟨f', hf', hh', -⟩ := hA.exists_not_inDisc hf
      exact .inr ⟨rfl, f', hf', hh'.symm.trans hh⟩
  refine ⟨or_iff_not_imp_left.2 fun ht => ?_, or_iff_not_imp_left.2 fun hh => ?_⟩
  · rcases hend _ (h.tail_mem e) ht with ⟨-, hex⟩ | ⟨-, f, hf, hfe⟩
    exacts [hex, absurd he (D'.tail_injective hfe ▸ hf)]
  · rcases hend _ (h.head_mem e) hh with ⟨-, f, hf, hfe⟩ | ⟨-, hex⟩
    exacts [absurd he (D'.head_injective hfe ▸ hf), hex]

/-- Joining again in a disc keeps the rim reached at ends alone. -/
theorem touchesRimAtEnds_uncut {p : Fin D.numEdges → Fin D'.numEdges}
    {σ : Fin D'.numCrossings ≃ Fin D.numCrossings} (hA : AgreeOutside D D' U m)
    (h : IsSegmentSubdivision D' D p σ) (hrim : TouchesRimAtEnds D U) :
    TouchesRimAtEnds D' U := by
  intro e he
  obtain ⟨f, rfl, ht⟩ := h.exists_first e
  obtain ⟨g, hg, hh⟩ := h.exists_last (p f)
  refine ⟨((hrim f ((inDisc_parent_iff hA.symm h f).1 he)).1).imp (ht ▸ ·) ?_,
    ((hrim g ((inDisc_parent_iff hA.symm h g).1 (hg.symm ▸ he))).2).imp (hh ▸ ·) ?_⟩
  · rintro ⟨k, hk, hke⟩
    obtain ⟨k', hk', -, h'⟩ := hA.exists_not_inDisc hk
    exact ⟨k', hk', h'.symm.trans (hke.trans ht)⟩
  · rintro ⟨k, hk, hke⟩
    obtain ⟨k', hk', h', -⟩ := hA.exists_not_inDisc hk
    exact ⟨k', hk', h'.symm.trans (hke.trans hh)⟩

/-- Plain points of the start are free at the end of a cut or join. -/
theorem joinedIn_of_freeSupport_eq (h : freeSupport D = freeSupport D') {x : ℝ × ℝ}
    (hx : x ∈ plainSupport D) :
    JoinedIn (freeSupport D') (PlaneIsotopy.refl.toFun 1 x) (id x) := by
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  exact JoinedIn.refl (h ▸ ⟨mem_iUnion.2 ⟨e, hxe⟩, fun c hc => by
    obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint c
    obtain rfl := Placement.crossPoint_unique hc hp
    exact (mem_ends_of_isPlain he (not_isPlain (.inl rfl)) hxe hp.1).elim h₁ h₂⟩)

/-- **Chains of moves inside a disc have tangle maps that follow them.** -/
theorem InnerChain.exists_isTraced {s : ℝ × ℝ → ℝ × ℝ} (h : InnerChain U m D D' s)
    (hA : AgreeOutside D D U m) (hrim : TouchesRimAtEnds D U) (N : ℕ) :
    AgreeOutside D D' U m ∧ TouchesRimAtEnds D' U ∧
      (ContinuousOn s (freeSupport D) ∧ MapsTo s (freeSupport D) (freeSupport D')) ∧
      ∃ ω : PlaneIsotopy, IsTraced N U m D D' ω ∧
        ∀ x ∈ plainSupport D, JoinedIn (freeSupport D') (ω.toFun 1 x) (s x) := by
  induction h with
  | refl D =>
    exact ⟨hA, hrim, ⟨continuousOn_id, mapsTo_id _⟩, _, isTraced_refl hA N,
      fun x hx => joinedIn_of_freeSupport_eq rfl hx⟩
  | cut hA' _ _ hs =>
    obtain ⟨f, hf, hF⟩ := exists_cut_map hA' hs N
    obtain ⟨-, hfree⟩ := freeSupport_of_isSegmentSubdivision hs
    exact ⟨hA', touchesRimAtEnds_cut hA' hs hrim, ⟨continuousOn_id, hfree ▸ mapsTo_id _⟩, _,
      ⟨f, f, _, hf, hF, rfl, fun hm => isCarriedPiece_cut (hm ▸ hA') hs hF⟩,
      fun x hx => joinedIn_of_freeSupport_eq hfree hx⟩
  | @uncut D₁ D₂ p σ hA' _ _ hs =>
    obtain ⟨f, hf, hF⟩ := exists_uncut_map hA'.symm hs N
    obtain ⟨-, hfree⟩ := freeSupport_of_isSegmentSubdivision hs
    exact ⟨hA', touchesRimAtEnds_uncut hA' hs hrim, ⟨continuousOn_id, hfree.symm ▸ mapsTo_id _⟩, _,
      ⟨f, f, _, hf, hF, rfl, fun hm => isCarriedPiece_uncut
        ((Fin.equiv_iff_eq.1 ⟨σ⟩).trans hm ▸ hA'.symm) hs hF⟩,
      fun x hx => joinedIn_of_freeSupport_eq hfree.symm hx⟩
  | @move D₀ T hT s hapart hcont hagree hrim' hslide hmaps =>
    obtain ⟨ω, hω, hseg⟩ := exists_isTraced_path T hT hcont hagree hrim' N
    refine ⟨hagree 1 (right_mem_Icc.2 zero_le_one), hrim' 1 (right_mem_Icc.2 zero_le_one),
      ⟨hslide.1.mono fun y hy => hy.1, hslide.2⟩, ω, hω, fun x hx => ?_⟩
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    have h₁ : movedSegment D₀ (T 1) e ⊆
        freeSupport (reposition D₀ (T 1) (hT 1 (right_mem_Icc.2 zero_le_one))) :=
      fun y hy => ⟨mem_iUnion.2 ⟨e, hy⟩, fun c hc => by
        obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint c
        obtain rfl := Placement.crossPoint_unique hc hp
        exact (mem_ends_of_isPlain (D := reposition D₀ (T 1) (hT 1 (right_mem_Icc.2 zero_le_one)))
          he (not_isPlain (.inl rfl)) hy hp.1).elim h₁ h₂⟩
    exact ((convex_segment _ _).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩ |>.joinedIn _ (hseg e he hxe) _ (hmaps e hxe)).mono h₁
  | @trans D₁ D₂ D₃ s₁ s₂ _ _ ih ih' =>
    obtain ⟨hA₁₂, hrim₂, hs₁, ψ, hψ, hψf⟩ := ih hA hrim
    obtain ⟨hA₂₃, hrim₃, hs₂, χ, hχ, hχf⟩ := ih' (hA₁₂.symm.trans hA₁₂) hrim₂
    obtain ⟨ω, hω, hωt⟩ := hψ.trans hχ hrim₂
    refine ⟨hA₁₂.trans hA₂₃, hrim₃, ⟨hs₂.1.comp hs₁.1 hs₁.2, hs₂.2.comp hs₁.2⟩, ω, hωt,
      fun x hx => ?_⟩
    rw [hω]
    obtain ⟨-, F, σ, -, hF, -⟩ := hψ
    refine (hχf _ (hF.plain.subset ⟨x, hx, rfl⟩)).trans ?_
    obtain ⟨p, hp⟩ := hψf x hx
    exact ⟨p.map' (hs₂.1.mono (range_subset_iff.2 hp)), fun t => hs₂.2 (hp t)⟩

end FloerLinks.InnerMoves

end
