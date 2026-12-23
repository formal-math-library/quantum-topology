/-
Moving one arc of a tangle of the punctured surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Bridge.Proofs.Skein.Marked.EdgePush

/-!
# Moving one arc

A smooth family of framed arcs in the thickened surface which starts at one arc of a tangle, keeps
off the other components and keeps its ends on their boundary edges, at heights different from
those of the other ends there, is an isotopy to the tangle with the last arc of the family.

## Main definitions and results

* `Skein.MarkedBridge.IsArcMove`: such a family.
* `Skein.MarkedBridge.IsArcMove.exists_isIsotopic`: the isotopy.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- Points of one boundary edge of the punctured surface lie on one edge of the surface without
its marked points. -/
theorem mem_connectedComponentIn_of_sameBoundaryEdge {x y : S.punctured}
    (h : SameBoundaryEdge x y) :
    (y : S.carrier) ∈ connectedComponentIn (S.boundary \ (S.marked : Set S.carrier)) x := by
  have hx : x ∈ (𝓡∂ 2).boundary S.punctured := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  refine (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨y, h, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
    (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) x hz), z.2⟩

variable (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs)

/-- The height of an end while the arc `i` is moved by `Φ`. -/
def movedHeight (Φ : ℝ × ℝ → FramedPoint S.carrier) (u : ℝ) (q : α.End) : ℝ :=
  if q.1 = i then (Φ (u, endTime q.2)).proj.2 else (α.endPoint q).proj.2

/-- A family of framed arcs which moves the arc `i` through arcs of tangles. -/
structure IsArcMove (Φ : ℝ × ℝ → FramedPoint S.carrier) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Φ (Icc 0 1 ×ˢ Icc 0 1)
  start : ∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = inclPoint (α.arc i t)
  injOn : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun t => (Φ (u, t)).proj) (Icc 0 1)
  off : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (Φ (u, t)).proj ∉ otherSet α i
  interior : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    (𝓡∂ 2).IsInteriorPoint (Φ (u, t)).proj.1
  end_mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, (Φ (u, endTime b)).proj.1 ∈
    connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
      ((α.endPoint (i, b)).proj.1 : S.carrier)
  end_height : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b q, q ≠ (i, b) →
    ((α.endPoint q).proj.1 : S.carrier) ∈
      connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
        ((α.endPoint (i, b)).proj.1 : S.carrier) →
      (Φ (u, endTime b)).proj.2 ≠ movedHeight α i Φ u q
  transverse : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b,
    (arcVelocity (fun t => (Φ (u, t)).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun t => (Φ (u, t)).proj) t, (Φ (u, t)).vector]
  vertical : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, ∃ c > (0 : ℝ), (Φ (u, endTime b)).vector = (0, c)

variable {α i}

/-- The moved arc at a clamped time and parameter, over the punctured surface. -/
def IsArcMove.lifted {Φ : ℝ × ℝ → FramedPoint S.carrier} (h : IsArcMove α i Φ)
    (hb : S.BoundaryMarked) (p : ℝ × ℝ) : FramedPoint S.punctured :=
  openPoint (Φ (projIcc (0 : ℝ) 1 zero_le_one p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)) <| by
    obtain ⟨u, hu⟩ := projIcc (0 : ℝ) 1 zero_le_one p.1
    obtain ⟨t, ht⟩ := projIcc (0 : ℝ) 1 zero_le_one p.2
    rcases ht.1.eq_or_lt with rfl | h0
    · exact (connectedComponentIn_subset _ _ (h.end_mem u hu false)).2
    rcases ht.2.eq_or_lt with rfl | h1
    · exact (connectedComponentIn_subset _ _ (h.end_mem u hu true)).2
    exact fun hm => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hb hm)
      (h.interior u hu t ⟨h0, h1⟩)

variable {Φ : ℝ × ℝ → FramedPoint S.carrier}

theorem IsArcMove.inclPoint_lifted (h : IsArcMove α i Φ) (hb : S.BoundaryMarked) {u t : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    inclPoint (h.lifted hb (u, t)) = Φ (u, t) := by
  rw [lifted, inclPoint_openPoint, projIcc_of_mem _ hu, projIcc_of_mem _ ht]

/-- At every time of a move there is a tangle. -/
theorem IsArcMove.isTangleBand (h : IsArcMove α i Φ) (hb : S.BoundaryMarked) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleBand α.loop fun j t => if j = i then h.lifted hb (u, t) else α.arc j t := by
  set A : Fin α.numArcs → ℝ → FramedPoint S.punctured := fun j t =>
    if j = i then h.lifted hb (u, t) else α.arc j t
  have hself : A i = fun t => h.lifted hb (u, t) := funext fun t => if_pos rfl
  have hne : ∀ {j}, j ≠ i → A j = α.arc j := fun hj => funext fun t => if_neg hj
  have hpr : ∀ t ∈ Icc (0 : ℝ) 1, inclMap S.punctured (A i t).proj = (Φ (u, t)).proj :=
    fun t ht => by
      rw [hself]
      exact congrArg Bundle.TotalSpace.proj (h.inclPoint_lifted hb hu ht)
  have hsmooth : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (A i) (Icc 0 1) := by
    rw [hself]
    refine contMDiffOn_of_inclPoint (ContMDiffOn.congr ?_ fun t ht => h.inclPoint_lifted hb hu ht)
    exact h.smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨hu, ht⟩
  have hvec : ∀ t ∈ Icc (0 : ℝ) 1, (A i t).vector = (Φ (u, t)).vector := fun t ht => by
    rw [hself]
    exact congrArg FramedPoint.vector (h.inclPoint_lifted hb hu ht)
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => (A i t).proj) t =
      arcVelocity (fun t => (Φ (u, t)).proj) t := fun t ht => by
    have hd : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => (A i t).proj) (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn hsmooth) t
          ht).mdifferentiableWithinAt (by simp)
    rw [← arcVelocity_inclMap ht hd]
    simp only [arcVelocity]
    rw [mfderivWithin_congr (fun s hs => hpr s hs) (hpr t ht)]
    rfl
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, inclMap S.punctured (A i t).proj ∉ otherSet α i :=
    fun t ht => by rw [hpr t ht]; exact h.off u hu t ht
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, (A i t).height ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    by_contra hh
    exact hoff t ht (Or.inr ⟨trivial, hh⟩)
  have hother : ∀ {j}, j ≠ i → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (A i t).proj ≠ (α.arc j s).proj := fun {j} hj s hs t ht e => hoff t ht
    (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, s, hs, congrArg (inclMap S.punctured) e.symm⟩)))
  refine ⟨α.isTangleBand.loops, fun j => ?_, fun j k s hs t ht e => ?_, fun k j s t ht e => ?_,
    α.isTangleBand.loop_height, fun j t ht => ?_, α.isTangleBand.loop_interior,
    fun j t ht => ?_, fun j b => ?_, fun j b => ?_, fun j t ht => ?_, fun j b => ?_,
    fun p q hpq he e => ?_⟩
  · by_cases hj : j = i
    · subst j; exact hsmooth
    · show ContMDiffOn _ _ _ (A j) _
      rw [hne hj]; exact α.isTangleBand.smooth j
  · change (A j s).proj = (A k t).proj at e
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j k
      refine ⟨rfl, h.injOn u hu hs ht ?_⟩
      simpa only [hpr s hs, hpr t ht] using congrArg (inclMap S.punctured) e
    · subst j
      rw [hne hk] at e
      exact absurd e (hother hk t ht s hs)
    · subst k
      rw [hne hj] at e
      exact absurd e.symm (hother hj s hs t ht)
    · rw [hne hj, hne hk] at e
      exact α.isTangleBand.injective j k s hs t ht e
  · change (α.loop k s).proj = (A j t).proj at e
    by_cases hj : j = i
    · subst j
      exact hoff t ht (Or.inl (Or.inl (mem_iUnion.2 ⟨k, s, congrArg (inclMap S.punctured) e⟩)))
    · rw [hne hj] at e
      exact α.isTangleBand.disjoint k j s t ht e
  · by_cases hj : j = i
    · subst j; exact hheight t ht
    · show (A j t).height ∈ _
      rw [hne hj]; exact α.isTangleBand.arc_height j t ht
  · by_cases hj : j = i
    · subst j
      refine (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 ?_
      have e : ((A i t).proj.1 : S.carrier) = (Φ (u, t)).proj.1 :=
        congrArg Prod.fst (hpr t (Ioo_subset_Icc_self ht))
      show (𝓡∂ 2).IsInteriorPoint ((A i t).proj.1 : S.carrier)
      rw [e]
      exact h.interior u hu t ht
    · show (𝓡∂ 2).IsInteriorPoint (A j t).proj.1
      rw [hne hj]; exact α.isTangleBand.arc_interior j t ht
  · by_cases hj : j = i
    · subst j
      refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
      have e : ((A i (endTime b)).proj.1 : S.carrier) = (Φ (u, endTime b)).proj.1 :=
        congrArg Prod.fst (hpr _ (endTime_mem_Icc b))
      show (𝓡∂ 2).IsBoundaryPoint ((A i (endTime b)).proj.1 : S.carrier)
      rw [e]
      exact (connectedComponentIn_subset _ _ (h.end_mem u hu b)).1
    · show (𝓡∂ 2).IsBoundaryPoint (A j _).proj.1
      rw [hne hj]; exact α.isTangleBand.end_boundary j b
  · by_cases hj : j = i
    · subst j
      show (arcVelocity (fun t => (A i t).proj) (endTime b)).1 0 ≠ 0
      rw [hvel _ (endTime_mem_Icc b)]; exact h.transverse u hu b
    · show (arcVelocity (fun t => (A j t).proj) (endTime b)).1 0 ≠ 0
      rw [hne hj]; exact α.isTangleBand.transverse j b
  · by_cases hj : j = i
    · subst j
      show LinearIndependent ℝ ![arcVelocity (fun t => (A i t).proj) t, (A i t).vector]
      rw [hvel t ht, hvec t ht]; exact h.independent u hu t ht
    · show LinearIndependent ℝ ![arcVelocity (fun t => (A j t).proj) t, (A j t).vector]
      rw [hne hj]; exact α.isTangleBand.independent j t ht
  · by_cases hj : j = i
    · subst j
      show ∃ c > (0 : ℝ), (A i _).vector = (0, c)
      rw [hvec _ (endTime_mem_Icc b)]; exact h.vertical u hu b
    · show ∃ c > (0 : ℝ), (A j _).vector = (0, c)
      rw [hne hj]; exact α.isTangleBand.vertical j b
  · -- two ends on one edge differ in height
    have hht : ∀ r : Fin α.numArcs × Bool,
        (A r.1 (endTime r.2)).height = movedHeight α i Φ u r := fun r => by
      by_cases hr : r.1 = i
      · rw [movedHeight, if_pos hr, hr]
        exact congrArg Prod.snd (hpr _ (endTime_mem_Icc r.2))
      · rw [movedHeight, if_neg hr, hne hr]
        rfl
    have hcomp : ∀ r : Fin α.numArcs × Bool,
        connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
            ((A r.1 (endTime r.2)).proj.1 : S.carrier) =
          connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
            ((α.endPoint r).proj.1 : S.carrier) := fun r => by
      rcases r with ⟨j, b⟩
      by_cases hr : j = i
      · subst j
        have e1 : ((A i (endTime b)).proj.1 : S.carrier) = (Φ (u, endTime b)).proj.1 :=
          congrArg Prod.fst (hpr _ (endTime_mem_Icc b))
        show connectedComponentIn _ ((A i (endTime b)).proj.1 : S.carrier) = _
        rw [e1, connectedComponentIn_eq (h.end_mem u hu b)]
      · show connectedComponentIn _ ((A j (endTime b)).proj.1 : S.carrier) = _
        rw [hne hr]
        rfl
    have hb' : ∀ r : Fin α.numArcs × Bool, ((α.endPoint r).proj.1 : S.carrier) ∈
        S.boundary \ (S.marked : Set S.carrier) := fun r =>
      ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary r.1 r.2),
        (α.endPoint r).proj.1.2⟩
    have hcc : ((α.endPoint q).proj.1 : S.carrier) ∈ connectedComponentIn
        (S.boundary \ (S.marked : Set S.carrier)) ((α.endPoint p).proj.1 : S.carrier) := by
      have h1 : ((A q.1 (endTime q.2)).proj.1 : S.carrier) ∈ connectedComponentIn
          (S.boundary \ (S.marked : Set S.carrier)) ((A p.1 (endTime p.2)).proj.1 : S.carrier) :=
        mem_connectedComponentIn_of_sameBoundaryEdge he
      rw [← hcomp p, connectedComponentIn_eq h1, hcomp q]
      exact mem_connectedComponentIn (hb' q)
    change (A p.1 (endTime p.2)).height = (A q.1 (endTime q.2)).height at e
    rw [hht, hht] at e
    obtain ⟨pj, pb⟩ := p
    obtain ⟨qj, qb⟩ := q
    by_cases hp : pj = i
    · subst pj
      refine h.end_height u hu pb (qj, qb) hpq.symm hcc ?_
      rwa [movedHeight, if_pos rfl] at e
    by_cases hq : qj = i
    · subst qj
      refine h.end_height u hu qb (pj, pb) hpq ?_ ?_
      · rw [← connectedComponentIn_eq hcc]
        exact mem_connectedComponentIn (hb' (pj, pb))
      · rw [movedHeight.eq_def α i Φ u (i, qb), if_pos rfl] at e
        exact e.symm
    · rw [movedHeight, if_neg hp, movedHeight, if_neg hq] at e
      exact α.isTangleBand.heights_ne (pj, pb) (qj, qb) hpq
        (sameBoundaryEdge_of_mem_connectedComponentIn hcc) e

/-- **A move of one arc is an isotopy.** -/
theorem IsArcMove.exists_isIsotopic (h : IsArcMove α i Φ) (hb : S.BoundaryMarked) :
    ∃ (arc : Fin α.numArcs → ℝ → FramedPoint S.punctured) (hband : IsTangleBand α.loop arc),
      α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩ ∧
      (S.IsLink α → S.IsLink ⟨⟨α.numLoops, α.numArcs, α.loop, arc, hband⟩, α.state⟩) ∧
      (∀ j, j ≠ i → arc j = α.arc j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, inclPoint (arc i t) = Φ (1, t) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let A : Fin α.numArcs → ℝ → FramedPoint S.punctured := fun j t =>
    if j = i then h.lifted hb (1, t) else α.arc j t
  have hA : ∀ j, j ≠ i → A j = α.arc j := fun j hj => funext fun t => if_neg hj
  have hAi : ∀ t ∈ Icc (0 : ℝ) 1, inclPoint (A i t) = Φ (1, t) := fun t ht => by
    simp only [A, if_pos rfl]
    exact h.inclPoint_lifted hb ⟨zero_le_one, le_rfl⟩ ht
  refine ⟨A, h.isTangleBand hb ⟨zero_le_one, le_rfl⟩, .rel _ _ ⟨Equiv.refl _, fun _ => false,
    ⟨Equiv.refl _, fun _ => false, fun k p => α.loop k p.2,
      fun j p => if j = i then h.lifted hb (σ p.1, p.2) else α.arc j p.2,
      fun k => (α.isTangleBand.loops.smooth k).comp (contMDiff_iff_contDiff.2 contDiff_snd),
      fun j => ?_, fun s => h.isTangleBand hb (hσ s), fun _ _ => rfl, fun j t ht => ?_,
      fun _ _ => rfl, fun j t ht => ?_⟩, fun j b => by simp⟩, fun hl => ⟨hl.1, ?_⟩, hA, hAi⟩
  · by_cases hj : j = i
    · subst j
      simp only [if_true]
      refine contMDiffOn_of_inclPoint (ContMDiffOn.congr ?_
        fun p hp => h.inclPoint_lifted hb (hσ p.1) hp.2)
      exact h.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contMDiff.contMDiffOn fun p hp => ⟨hσ p.1, hp.2⟩
    · simp only [if_neg hj]
      exact (α.isTangleBand.smooth j).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn
        fun p hp => hp.2
  · by_cases hj : j = i
    · subst j
      simp only [if_true]
      refine injective_inclPoint ?_
      rw [h.inclPoint_lifted hb (hσ 0) ht, show σ 0 = 0 from Real.smoothTransition.zero,
        h.start t ht]
    · simp only [if_neg hj]
  · show _ = A j t
    simp [A, σ]
  · intro p
    obtain ⟨q, hq, hmem⟩ := hl.2 p
    refine ⟨q, hq, ?_⟩
    rcases p with ⟨j, b⟩
    show q ∈ connectedComponentIn S.boundary ((A j (endTime b)).proj.1 : S.carrier)
    by_cases hj : j = i
    · subst j
      have e : ((A i (endTime b)).proj.1 : S.carrier) = (Φ (1, endTime b)).proj.1 :=
        congrArg (fun z => z.proj.1) (hAi _ (endTime_mem_Icc b))
      have hm := connectedComponentIn_mono _ (sdiff_subset (t := (S.marked : Set S.carrier)))
        (h.end_mem 1 ⟨zero_le_one, le_rfl⟩ b)
      rw [e, ← connectedComponentIn_eq hm]
      exact hmem
    · rw [hA j hj]
      exact hmem

end Skein.MarkedBridge
