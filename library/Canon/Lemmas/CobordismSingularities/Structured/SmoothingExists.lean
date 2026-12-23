import Canon.Lemmas.CobordismSingularities.Structured.Cone.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.LinkValues
import Canon.Lemmas.CobordismSingularities.Structured.MovedTuple

/-!
# Every frame has a smoothing

The fibre of any singularity datum at a frame, its body coordinates moved among those that a
multiplied bordism leaves free, is a smoothing over a vertex.  So forgetting the smoothing reaches
every vertex of the singular simplices of the space of frames.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isSmoothing_movedFibre`: the moved fibre.
* `CobordismSingularities.StructuredSingularityDatum.exists_smoothFrames_vertex`: every frame
  lifts.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1)) (α : X.TopFrame)

/-- The vectors of the fibre at the base point of a frame, moved among the free coordinates. -/
noncomputable def movedFibre : SmoothingGraph k 0 := fun j =>
  {w | (α.proj, w.1.2) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ∧
    w.2 = (linkEmb k k w.1.2.1, linkEmb k k w.1.2.2)}

/-- An identification of a wall inside a fibre takes vectors of the fibre to vectors of it. -/
theorem mem_linkVectors_of_mem_frameWalls (i : Fin k) (j : Fin ((i : ℕ) + 1)) {w : WallGraph n 0}
    (hw : w ∈ X.toStructuredShape.frameWalls (Fin.last k) α i j) :
    (α.proj, (w.1.1.1.1, w.1.1.2.1)) ∈ X.toStructuredShape.linkVectors (Fin.last k) i.succ ∧
      (α.proj, w.2) ∈ X.toStructuredShape.linkVectors (Fin.last k)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  have h := X.isLink (Fin.last k) α
  obtain ⟨ι, hι, -, -, hproj, -⟩ := h.2.2.1 i j 0
  rw [show X.toStructuredShape.frameWalls (Fin.last k) α i j = _ from hι] at hw
  obtain ⟨q, ⟨zS, hzS, zE, hzE, hpe, rfl⟩, rfl⟩ := hw
  obtain ⟨ε, -, hε, hcol⟩ := h.2.2.2.1 i j 0
  obtain ⟨⟨e, b, ⟨x, u⟩⟩, y⟩ := zE
  obtain ⟨⟨zP, zV⟩, ⟨xS, uS⟩⟩ := zS
  obtain rfl : x = xS := hpe
  have hr0 := (hproj _ ⟨_, hzS, _, hzE, rfl, rfl⟩).2.2
  have hl := hzS
  obtain ⟨hbox, -, b₁, v₁, -, hl⟩ := hl
  obtain ⟨y₀, hy₀⟩ := X.exists_link_value i.castSucc j hzE 0 uS
  have hz₀ := (hcol ((((ι ((zP, zV), e)).1, zP.2), ((ι ((zP, zV), e)).2, zV.2)), y₀) (by
      exact lt_of_eq_of_lt hr0.1 (hε _ hbox))).2
    ⟨_, hzS, _, hy₀, ι ((zP, zV), e), hι.symm.subset ⟨_, ⟨_, hzS, _, hzE, rfl, rfl⟩, rfl⟩, 0, 0,
      le_rfl, rfl, by simp, by simp, rfl⟩
  obtain ⟨-, -, b₂, v₂, -, hl₂⟩ := hz₀
  exact ⟨⟨_, hl, rfl⟩, ⟨_, hl₂, rfl⟩⟩

/-- The moved fibre read through the frame is the fibre read through it, moved. -/
theorem smoothedCylinder_movedFibre (j : Fin (k + 1)) :
    X.smoothedCylinder (fun _ => α) (X.movedFibre α) j =
      moveGraph k '' X.toStructuredShape.frameCylinder (Fin.last k) α j := by
  ext z
  constructor
  · rintro ⟨hb, hh, e, ⟨-, he⟩, b, v, hv, hl⟩
    refine ⟨(((e.1, z.1.1.2), (e.2, z.1.2.2)), z.2),
      ⟨linkIntervalsOver_zero n k ▸ hb, hh, b, v, hv, hl⟩, ?_⟩
    dsimp only at he
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst he :).symm rfl)
      (Prod.ext (congrArg Prod.snd he :).symm rfl)) rfl
  · rintro ⟨y, ⟨hb, hh, b, v, hv, hl⟩, rfl⟩
    refine ⟨(linkIntervalsOver_zero n k).symm ▸ hb, hh, (y.1.1.1, y.1.2.1),
      ⟨⟨_, hl, rfl⟩, rfl⟩, b, v, hv, hl⟩

/-- The walls inside the moved fibre are those inside the fibre, moved. -/
theorem smoothedWalls_movedFibre (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.smoothedWalls (fun _ => α) (X.movedFibre α) i j =
      moveWall k '' X.toStructuredShape.frameWalls (Fin.last k) α i j := by
  ext w
  constructor
  · rintro ⟨hb, hh, eS, e, ⟨-, hS⟩, hW, ⟨-, he⟩⟩
    refine ⟨((((eS.1, w.1.1.1.2), (eS.2, w.1.1.2.2)), w.1.2), e),
      ⟨linkIntervalsOver_zero n k ▸ hb, hh, hW⟩, ?_⟩
    dsimp only at hS he
    exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hS :).symm rfl)
      (Prod.ext (congrArg Prod.snd hS :).symm rfl)) rfl) he.symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := X.mem_linkVectors_of_mem_frameWalls α i j hy
    exact ⟨(linkIntervalsOver_zero n k).symm ▸ hy.1, hy.2.1, (y.1.1.1.1, y.1.1.2.1), y.2,
      ⟨h1, rfl⟩, hy.2.2, ⟨h2, rfl⟩⟩

/-- **The fibre at a frame, moved, is a smoothing.** -/
theorem isSmoothing_movedFibre :
    X.IsSmoothing (ContinuousMap.const (ExtSimplex 0) α) (X.movedFibre α) := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨r₀, σ, -, hσ⟩ := (X.isLink (Fin.last k) α).1 j
    have hbound : ∀ q, (α.proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
        ∀ p, r₀ ≤ p → q.1 p = 0 ∧ q.2 p = 0 := by
      intro q hq p hp
      obtain ⟨⟨⟨e, b, ⟨x, u⟩⟩, y⟩, hl, he⟩ := hq
      obtain rfl : x = α.proj := congrArg Prod.fst he
      obtain rfl : e = q := congrArg Prod.snd he
      obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n k
      have hz := (X.mem_frameCylinder_iff (Fin.last k) j α (ht (ExtSimplex.vertex 0)) hh e b
        (α.basis.repr u) y).2 ((α.basis.repr.symm_apply_apply u).symm ▸ hl)
      obtain ⟨F, -, -, hG⟩ := (hσ 0).2.2
      obtain ⟨q', hq'⟩ := hG.subset hz
      have h1 : extendZero r₀ q'.1.1.1 = e.1 := congrArg (fun z => z.1.1.1) hq'
      have h2 : extendZero r₀ q'.1.2.1 = e.2 := congrArg (fun z => z.1.2.1) hq'
      simp [← h1, ← h2, extendZero, Nat.not_lt.2 hp]
    obtain ⟨r', A, -, hA⟩ := exists_linkEmb_restrict (k := k) (i := k) le_rfl r₀ 0
    refine ⟨fun p => (linkEmb k k p.2.1, linkEmb k k p.2.2), ?_, ?_, ?_, fun p _ q =>
      ⟨linkEmb_eq_zero (fun a h => bodySlot_ne_linkCoord k q a h.symm) _,
        linkEmb_eq_zero (fun a h => bodySlot_ne_linkCoord k q a h.symm) _⟩,
      fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r₀, r', fun _ e => A e + 0,
        isSmoothFamily_add A continuousOn_const, fun p hp _ => ?_⟩⟩
    · ext w
      exact ⟨fun h => ⟨w.1, h.1, Prod.ext rfl h.2.symm⟩, fun ⟨p, hp, e⟩ => e ▸ ⟨hp, rfl⟩⟩
    · exact (((continuous_linkEmb le_rfl).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_linkEmb le_rfl).comp (continuous_snd.comp continuous_snd))).continuousOn
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.fst h :) (Prod.ext
        (linkEmb_injective le_rfl (congrArg (fun t => t.2.1) h :))
        (linkEmb_injective le_rfl (congrArg (fun t => t.2.2) h :)))
    · have h1 : extendZero r₀ (fun i : Fin r₀ => p.2.1 i) = p.2.1 :=
        extendZero_restrict fun q hq => (hbound _ hp q hq).1
      have h2 : extendZero r₀ (fun i : Fin r₀ => p.2.2 i) = p.2.2 :=
        extendZero_restrict fun q hq => (hbound _ hp q hq).2
      refine ⟨fun i : Fin r₀ => p.2.1 i, fun i : Fin r₀ => p.2.2 i, (Prod.ext h1 h2).symm, ?_⟩
      simp only [add_zero]
      rw [A.fderiv, hA, hA, h1, h2]
  · have hc : (fun j (_ : Fin 1) =>
        X.smoothedCylinder (ContinuousMap.const (ExtSimplex 0) α) (X.movedFibre α) j) =
        fun j _ => moveGraph k '' X.toStructuredShape.frameCylinder (Fin.last k) α j :=
      funext fun j => funext fun _ => X.smoothedCylinder_movedFibre α j
    have hw : (fun i j (_ : Fin 1) =>
        X.smoothedWalls (ContinuousMap.const (ExtSimplex 0) α) (X.movedFibre α) i j) =
        fun i j _ => moveWall k '' X.toStructuredShape.frameWalls (Fin.last k) α i j :=
      funext fun i => funext fun j => funext fun _ => X.smoothedWalls_movedFibre α i j
    rw [hc, hw, linkIntervalsOver_zero]
    exact ((X.isLink (Fin.last k) α).isTuple (X.isDatumShape.truncate _)).move

/-- **Every frame lifts.**  Forgetting the smoothings reaches every vertex of the singular
simplices of the space of frames, for every datum. -/
theorem exists_smoothFrames_vertex (a : X.singularFrames.obj (op ⦋0⦌)) :
    ∃ p : X.smoothFrames _⦋0⦌, X.forgetSmoothing.app (op ⦋0⦌) p = a := by
  let β : C(ExtSimplex 0, X.TopFrame) := a
  have hβ : β = ContinuousMap.const (ExtSimplex 0) (β (ExtSimplex.vertex 0)) :=
    ContinuousMap.ext fun s => congrArg β (Subsingleton.elim (α := ExtSimplex 0) _ _)
  exact ⟨⟨(_, _), X.isSmoothing_movedFibre (β (ExtSimplex.vertex 0))⟩, hβ.symm⟩

end CobordismSingularities.StructuredSingularityDatum
