import Canon.Lemmas.Export.Knot.ProjectionPaths
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Tangle.PlaneDiagram

/-!
# The code of a tangle drawn in its projection

The paths, directions and free loops of `Canon.Lemmas.Export.Knot.ProjectionPaths`, collected for
a diagram code read off a tangle, with the over and under branches and the positions of the ends.
In the crossing data of a plane diagram no two tangent lines occur in both orders, and the diagram
lies in the strip between the bottom and the top of the box.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Export

open TangleB

variable {a b k l : ℕ} {P : PD a b} {o : P.Orientation} {T : TangleB k l}

/-- A code read off the projection of a tangle is drawn in it: points of the darts, paths along
the arcs leaving the crossings in four directions, of which those of the front strand are the
front tangents of the plane diagram, and one loop for each free circle, together the whole image;
the paths meet only at the crossings. -/
theorem exists_drawing_of_presents (h : P.Presents o T) :
    ∃ (pos : P.Dart → ℝ × ℝ) (dir : P.Dart → ℝ × ℝ) (path : P.Dart → ℝ → ℝ × ℝ)
      (loop : Fin P.loops → Set (ℝ × ℝ)),
      (∀ x : P.Crossing × ZMod 4, pos (Sum.inl x) = pos (Sum.inl (x.1, 0))) ∧
      BijOn (fun c => pos (Sum.inl (c, 0))) univ T.crossings ∧
      Function.Injective (fun p => pos (Sum.inr p)) ∧
      (∀ p, pos (Sum.inr p) ∉ T.crossings) ∧
      (∀ d, Continuous (path d)) ∧ (∀ d, path d 0 = pos d) ∧
      (∀ d s, path (P.edge d) s = path d (1 - s)) ∧
      (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, path d s ∉ T.crossings ∧ ∀ p, path d s ≠ pos (Sum.inr p)) ∧
      (∀ d e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, path d s = path e t →
        (d = e ∧ s = t) ∨ (d = P.edge e ∧ s = 1 - t)) ∧
      (∀ d, ∃ r : ℝ, 0 < r ∧ HasDerivWithinAt (path d) (r • dir d) (Ici 0) 0) ∧
      (∀ x : P.Crossing × ZMod 4,
        0 < det2 (dir (Sum.inl x)) (dir (Sum.inl (x.1, x.2 + 1))) ∧
          dir (Sum.inl (x.1, x.2 + 2)) = -dir (Sum.inl x) ∧
          (P.isOver x = true → (pos (Sum.inl x), dir (Sum.inl x), dir (Sum.inl (x.1, x.2 + 1))) ∈
            (T.planeDiagram h.1).2)) ∧
      (∀ i, IsClosed (loop i) ∧ IsConnected (loop i) ∧ Disjoint (loop i) T.crossings ∧
        (∃ j, loop i = range fun t => proj (T.circle j t)) ∧
        Disjoint (loop i) (⋃ d, path d '' Icc (0 : ℝ) 1)) ∧
      Pairwise (fun i j => Disjoint (loop i) (loop j)) ∧
      (⋃ d, path d '' Icc (0 : ℝ) 1) ∪ (⋃ i, loop i) = proj '' T.carrier ∧
      (∀ i : Fin a, (pos (Sum.inr (Sum.inl i))).2 = 0) ∧
      (∀ i : Fin b, (pos (Sum.inr (Sum.inr i))).2 = T.height) ∧
      StrictMono (fun i : Fin a => (pos (Sum.inr (Sum.inl i))).1) ∧
      StrictMono (fun i : Fin b => (pos (Sum.inr (Sum.inr i))).1) ∧
      (∀ p, ∃ e, pos (Sum.inr p) = proj (T.endPoint e) ∧
        (T.endPoint e).2.2 = Sum.elim (fun _ => 0) (fun _ => T.height) p) ∧
      ∀ e, ∃ p, pos (Sum.inr p) = proj (T.endPoint e) := by
  obtain ⟨comp, par, hm'⟩ := h.2
  have hm : P.toRaw.IsMarking o.toRaw T comp par := hm'
  obtain ⟨δ, hδ⟩ := exists_isRunTimes hm
  have hcard := hm.2.2.2.2.2.2.2.2.2.2.2.2.2
  let e : Fin P.loops ≃ {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} :=
    (Finite.equivFinOfCardEq hcard.symm).symm
  refine ⟨fun d => proj (RawPD.markPoint (P := P.toRaw) T comp par d),
    RawPD.markDir (P := P.toRaw) o.toRaw T comp par,
    codePath o.toRaw T comp par δ, fun i => freeLoop T (e i),
    hm.proj_markPoint_eq, hm.2.2.2.2.2.1, fun p q hpq => ?_,
    hm.proj_markPoint_inr_notMem_crossings, fun d => continuous_codePath (P := P.toRaw) d,
    hδ.codePath_zero,
    fun d s => codePath_edge (P := P.toRaw) d s, fun d s hs => hδ.codePath_notMem hm d hs,
    fun d d' s hs t ht he => hδ.codePath_injective hm hs ht he, hδ.hasDerivWithinAt_codePath,
    fun x => ⟨hm.det2_markDir_rot_pos h.1 x, hm.markDir_opp x, fun hx => ?_⟩,
    fun i => ⟨(isClosed_and_isConnected_freeLoop _).1, (isClosed_and_isConnected_freeLoop _).2,
      disjoint_freeLoop_crossings _, ⟨(e i).1, rfl⟩, ?_⟩,
    fun i j hij => pairwise_disjoint_freeLoop (e.injective.ne hij), ?_, fun i => ?_, fun i => ?_,
    hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1, fun p => ?_, fun e' => ?_⟩
  · have h' := eq_of_proj_eq_of_notMem (hm.markPoint_mem_carrier _) (hm.markPoint_mem_carrier _)
      hpq (hm.proj_markPoint_inr_notMem_crossings p)
    obtain ⟨e₁, -, -, ho₁, he₁, -⟩ := hm.exists_endPoint p
    obtain ⟨e₂, -, -, ho₂, he₂, -⟩ := hm.exists_endPoint q
    have : e₁ = e₂ := T.endPoint_injective (he₁.symm.trans (h'.trans he₂))
    exact Sum.inr_injective (hm.eq_of_markPoint_eq h' (by rw [ho₁, ho₂, this]))
  · have hd : ∀ d, ∃ r : ℝ, r ≠ 0 ∧ RawPD.markDir o.toRaw T comp par d =
        r • proj (deriv (T.curve (comp d)) (par d)) := fun d =>
      ⟨if o.toRaw.out d = true then 1 else -1, by split_ifs <;> norm_num,
        RawPD.markDir_eq_smul _ _ _ _ d⟩
    refine ⟨_, hm.markPoint_mem_jets (Sum.inl x), _,
      hm.markPoint_mem_jets (Sum.inl (x.1, x.2 + 1)), (hm.isOver_iff x).1 hx, rfl, hd _, hd _⟩
  · refine disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨d, s, hs, rfl⟩ := mem_iUnion.1 hq'
    exact hδ.codePath_notMem_freeLoop hm (e i) d hs hq
  · refine subset_antisymm (union_subset (iUnion_subset fun d => ?_) (iUnion_subset fun i => ?_))
      fun q hq => ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hδ.codePath_mem hm d hs
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem _
        (curve_mem_carrier_of_mem_familyDomain T (x := Sum.inr (e i).1) (t := t) (mem_univ _))
    · rcases hδ.exists_codePath_eq hm h.1 hq with ⟨d, s, hs, rfl⟩ | ⟨j, hj⟩
      · exact .inl (mem_iUnion.2 ⟨d, mem_image_of_mem _ hs⟩)
      · exact .inr (mem_iUnion.2 ⟨e.symm j, by rwa [Equiv.apply_symm_apply]⟩)
  · obtain ⟨e', -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inl i)
    exact (congrArg (fun q => (proj q).2) he).trans hz
  · obtain ⟨e', -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inr i)
    exact (congrArg (fun q => (proj q).2) he).trans hz
  · obtain ⟨e', -, -, -, he, hz⟩ := hm.exists_endPoint p
    exact ⟨e', congrArg proj he, hz⟩
  · rcases (T.endPoint_mem_endLines e').2.2.2 with hz | hz
    · obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.1 _ hz
      exact ⟨Sum.inl i, congrArg proj hi⟩
    · obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 _ hz
      exact ⟨Sum.inr i, congrArg proj hi⟩

/-- The crossing data of a generic projection do not hold two transversal tangents in both
orders: at a double point one branch is in front. -/
theorem notMem_planeDiagram_swap (hT : T.HasGenericProjection) {c v w : ℝ × ℝ}
    (hvw : det2 v w ≠ 0) (h : (c, v, w) ∈ (T.planeDiagram hT).2) :
    (c, w, v) ∉ (T.planeDiagram hT).2 := by
  obtain ⟨j, hj, j', hj', hf, hc, ⟨r, -, hv⟩, -⟩ := h
  rintro ⟨k, hk, k', hk', hg, hc', ⟨r', -, hw⟩, -⟩
  have hjm : ∀ {i : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, i ∈ T.jets → i.1 ∈ T.carrier := fun hi => by
    rw [carrier_eq_image_jets]; exact ⟨_, hi, rfl⟩
  dsimp only at hc hc' hv hw
  have hne : j.1 ≠ j'.1 := fun e => hf.2.ne (by rw [e])
  have hkj : k.1 = j.1 := by
    rcases hT.2.2 j.1 (hjm hj) j'.1 (hjm hj') k.1 (hjm hk) hf.1
      (hf.1.symm.trans (hc.symm.trans hc')) with e | e | e
    · exact absurd e hne
    · have h1 : k'.1 = j.1 := by
        rcases hT.2.2 j.1 (hjm hj) j'.1 (hjm hj') k'.1 (hjm hk') hf.1
          (hf.1.symm.trans (hc.symm.trans (hc'.trans hg.1))) with e' | e' | e'
        · exact absurd e' hne
        · exact absurd (e.symm.trans e') fun h => hg.2.ne (by rw [h])
        · exact e'.symm
      have := hg.2
      rw [h1, ← e] at this
      exact absurd this hf.2.le.not_gt
    · exact e.symm
  rw [snd_eq_of_mem_jets hk hj hkj] at hw
  exact hvw (by rw [hv, hw]; simp [det2]; ring)

/-- An end whose pair with the next one counterclockwise is in the crossing data lies on the strand
in front. -/
theorem isOver_of_mem_planeDiagram (hT : T.HasGenericProjection)
    {pos : P.Dart → ℝ × ℝ} {dir : P.Crossing × ZMod 4 → ℝ × ℝ}
    (hpos : ∀ x : P.Crossing × ZMod 4, pos (Sum.inl x) = pos (Sum.inl (x.1, 0)))
    (hdir : ∀ x : P.Crossing × ZMod 4, 0 < det2 (dir x) (dir (x.1, x.2 + 1)) ∧
      dir (x.1, x.2 + 2) = -dir x ∧ (P.isOver x = true →
        (pos (Sum.inl x), dir x, dir (x.1, x.2 + 1)) ∈ (T.planeDiagram hT).2))
    {x : P.Crossing × ZMod 4}
    (hx : (pos (Sum.inl x), dir x, dir (x.1, x.2 + 1)) ∈ (T.planeDiagram hT).2) :
    P.isOver x = true := by
  by_contra hne
  have hover : P.isOver (x.1, x.2 + 1) = true := by
    have h : ∀ (i : ZMod 4) (v : Bool), (decide (i = 1 ∨ i = 3) == v) = false →
        (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = true := by decide
    exact h x.2 _ (Bool.eq_false_iff.2 hne)
  have h' := (hdir (x.1, x.2 + 1)).2.2 hover
  rw [show pos (Sum.inl (x.1, x.2 + 1)) = pos (Sum.inl x) from (hpos _).trans (hpos x).symm,
    show x.2 + 1 + 1 = x.2 + 2 by ring, (hdir x).2.1] at h'
  refine notMem_planeDiagram_swap hT (w := -dir x) ?_ h' ?_
  · have := (hdir x).1
    simp [det2] at this ⊢
    linarith
  · obtain ⟨j, hj, j', hj', hf, hc, ⟨r, hr, hv⟩, hw⟩ := hx
    exact ⟨j, hj, j', hj', hf, hc, ⟨-r, neg_ne_zero.2 hr, by rw [neg_smul, ← hv]⟩, hw⟩

/-- The projected image of a tangle lies strictly between the bottom and the top of its box,
except at the projected end points of its arcs. -/
theorem proj_mem_Ioo_or_end (T : TangleB k l) {q : ℝ × ℝ} (hq : q ∈ proj '' T.carrier) :
    q.2 ∈ Ioo 0 T.height ∨ ∃ (i : Fin k) (t : ℝ), (t = 0 ∨ t = 1) ∧ proj (T.arc i t) = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  simp only [TangleB.carrier, mem_union, mem_iUnion, mem_image, mem_range] at hp
  rcases hp with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · by_cases h0 : t = 0
    · exact Or.inr ⟨i, t, Or.inl h0, rfl⟩
    by_cases h1 : t = 1
    · exact Or.inr ⟨i, t, Or.inr h1, rfl⟩
    exact Or.inl (T.arc_mem_openBox i t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩).2.2.2.2
  · exact Or.inl (T.circle_snd_snd_mem_Ioo j t)

end Export
