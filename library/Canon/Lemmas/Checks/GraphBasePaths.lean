/-
The elements of the fundamental group on the edges and circles of a graph in a space determine the
map of the graph up to homotopy.
-/
import Canon.Lemmas.Skein.GraphResolution.BasedGraph
import Canon.Skein.SLnWeb.Trace

/-!
# Graphs in a space up to homotopy and their labels

The paths `Skein.GraphRep.BasePaths` from the base point to the vertices and circles of a graph in
a space put an element of the fundamental group on every edge and every circle.  The source moves
all vertices to the base point by a homotopy and reads these labels off the resulting map.  Here it
is proved that this is what the paths do, and that the labels describe the map up to homotopy.

## Main results

* `Checks.GraphBasePaths.homotopic_atBase`: the map of the graph is homotopic to the map that sends
  every vertex to the base point and runs along loops with the given labels.
* `Checks.GraphBasePaths.homotopic_iff`: two maps of a graph to a path connected space are
  homotopic exactly when they have the same labels for suitable paths.
-/

universe u

open unitInterval FundamentalGroup

namespace Checks.GraphBasePaths

open Skein SikoraGraph

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The left side of a square followed by the top is homotopic to the bottom followed by the right
side. -/
theorem homotopic_of_square {a b c d : X} (S : C(I × I, X)) {L : Path a b} {T : Path b d}
    {B : Path a c} {R : Path c d} (hL : ∀ t, S (0, t) = L t) (hT : ∀ s, S (s, 1) = T s)
    (hB : ∀ s, S (s, 0) = B s) (hR : ∀ t, S (1, t) = R t) :
    (L.trans T).Homotopic (B.trans R) := by
  obtain rfl : S (0, 0) = a := (hL 0).trans L.source
  obtain rfl : S (0, 1) = b := (hL 1).trans L.target
  obtain rfl : S (1, 0) = c := (hB 1).trans B.target
  obtain rfl : S (1, 1) = d := (hT 1).trans T.target
  let p : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have h : (((Path.refl 0).prod p).trans (p.prod (Path.refl 1))).Homotopic
      ((p.prod (Path.refl 0)).trans ((Path.refl 1).prod p)) :=
    homotopic_of_fst_snd _ _ (homotopic_of_unitInterval _ _) (homotopic_of_unitInterval _ _)
  have h' := Path.Homotopic.map h S
  rw [Path.map_trans, Path.map_trans] at h'
  convert h' using 2
  · exact Path.ext (funext fun t => (hL t).symm)
  · exact Path.ext (funext fun t => (hT t).symm)
  · exact Path.ext (funext fun t => (hB t).symm)
  · exact Path.ext (funext fun t => (hR t).symm)

/-- The loop with a square between its middle part and its ends. -/
theorem concatMk_eq_of_square {a b c d : X} {A : Path x₀ a} {B : Path x₀ b} {p : Path a b}
    {q : Path c d} {r : Path a c} {s : Path b d} (h : (p.trans s).Homotopic (r.trans q)) :
    Concat.mk ((A.trans p).trans B.symm) =
      Concat.mk (((A.trans r).trans q).trans (B.trans s).symm) := by
  have h' := Path.Homotopic.Quotient.eq.2 h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
  refine congrArg (fun x => MulOpposite.op (fromPath x)) ?_
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc _ (.mk q), ← h', Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (.mk s), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {D : SikoraGraph} {hD : D.IsGn n} {f g : C(D.Realization, X)}

/-- A homotopy carries chosen paths to chosen paths with the same labels. -/
theorem exists_basePaths (h : f.Homotopic g) (α : (⟨D, hD, f⟩ : GraphRep X n).BasePaths x₀) :
    ∃ β : (⟨D, hD, g⟩ : GraphRep X n).BasePaths x₀,
      (∀ e, GraphRep.edgeClass ⟨D, hD, f⟩ α e = GraphRep.edgeClass ⟨D, hD, g⟩ β e) ∧
        ∀ l, GraphRep.circleClass ⟨D, hD, f⟩ α l = GraphRep.circleClass ⟨D, hD, g⟩ β l := by
  obtain ⟨H⟩ := h
  have hS (c : D.E ⊕ D.L) : Continuous fun p : I × I => H (p.1, D.cellPoint c p.2) :=
    H.continuous.comp (continuous_fst.prodMk ((continuous_cellPoint c).comp continuous_snd))
  refine ⟨⟨fun v => (α.vertex v).trans (H.evalAt (D.vertex v)),
    fun l => (α.circle l).trans (H.evalAt (D.cellPoint (.inr l) 0))⟩,
    fun e => concatMk_eq_of_square (homotopic_of_square ⟨_, hS (.inl e)⟩ (fun t => ?_) (fun s => ?_)
      (fun s => ?_) fun t => ?_),
    fun l => concatMk_eq_of_square (homotopic_of_square ⟨_, hS (.inr l)⟩ (fun t => ?_) (fun s => ?_)
      (fun s => ?_) fun t => ?_)⟩
  · exact H.apply_zero _
  · exact congrArg (fun z => H (s, z)) (Quot.sound (Glue.tgt e))
  · exact congrArg (fun z => H (s, z)) (Quot.sound (Glue.src e))
  · exact H.apply_one _
  · exact H.apply_zero _
  · exact congrArg (fun z => H (s, z)) (Quot.sound (Glue.loop l)).symm
  · rfl
  · exact H.apply_one _

/-- Loops whose classes are conjugate are homotopic through closed curves. -/
theorem loopHomotopic_of_isConj {q q' : Path x₀ x₀} (h : IsConj (Concat.mk q) (Concat.mk q')) :
    LoopHomotopic q.toContinuousMap q'.toContinuousMap := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine (LoopHomotopic.conj (loopRep c) q).symm.trans (LoopHomotopic.of_homotopic
    (homotopic_of_concatMk_eq ?_))
  rw [← hc, ← Concat.mk_mul_mk, ← Concat.mk_mul_mk, ← Concat.inv_mk, concatMk_loopRep, mul_assoc]

/-- **The labels of a graph are read off a homotopic map that sends all vertices to the base
point**: every edge of this map is a loop with the label of the edge, every circle a loop with a
conjugate of the label of the circle. -/
theorem homotopic_atBase (α : (⟨D, hD, f⟩ : GraphRep X n).BasePaths x₀) {p : D.E → Path x₀ x₀}
    {q : D.L → Path x₀ x₀} (hp : ∀ e, Concat.mk (p e) = GraphRep.edgeClass ⟨D, hD, f⟩ α e)
    (hq : ∀ l, IsConj (Concat.mk (q l)) (GraphRep.circleClass ⟨D, hD, f⟩ α l)) :
    f.Homotopic (D.atBase p q) := by
  refine (homotopic_slide f (fun v => (α.vertex v).toContinuousMap)
    fun v => (α.vertex v).target).symm.trans (homotopic_of_cells _ _ (fun v => (α.vertex v).source)
      (fun e => ?_) fun l => ?_)
  · refine ⟨x₀, x₀, (α.vertex (D.src e)).trans ((GraphRep.edgePath ⟨D, hD, f⟩ e).trans
      (α.vertex (D.tgt e)).symm), p e, homotopic_of_concatMk_eq ((hp e).trans ?_).symm, fun u => ?_,
      fun u => rfl⟩
    · exact congrArg (fun x => MulOpposite.op (fromPath x))
        (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_assoc _ _ _))
    · exact trans_congr_apply (fun _ => rfl)
        (trans_congr_apply (fun _ => rfl) (symm_congr_apply fun _ => rfl)) u
  · refine ⟨(GraphRep.circlePath ⟨D, hD, f⟩ l).toContinuousMap, (q l).toContinuousMap, ?_,
      fun u => rfl, fun u => rfl⟩
    refine (LoopHomotopic.conj (α.circle l) _).symm.trans (loopHomotopic_of_isConj ?_)
    refine IsConj.trans (b := GraphRep.circleClass ⟨D, hD, f⟩ α l) ?_ (hq l).symm
    rw [isConj_iff]
    refine ⟨1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    exact congrArg (fun x => MulOpposite.op (fromPath x))
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_assoc _ _ _).symm)

/-- **The homotopy class of a graph in a path connected space is described by its labels**: two
maps of a graph are homotopic exactly when, for suitable paths, the labels of the edges agree and
those of the circles are conjugate. -/
theorem homotopic_iff [PathConnectedSpace X] (hD : D.IsGn n) : f.Homotopic g ↔
    ∃ (α : (⟨D, hD, f⟩ : GraphRep X n).BasePaths x₀) (β : (⟨D, hD, g⟩ : GraphRep X n).BasePaths x₀),
      (∀ e, GraphRep.edgeClass ⟨D, hD, f⟩ α e = GraphRep.edgeClass ⟨D, hD, g⟩ β e) ∧
        ∀ l, IsConj (GraphRep.circleClass ⟨D, hD, f⟩ α l)
          (GraphRep.circleClass ⟨D, hD, g⟩ β l) := by
  refine ⟨fun h => ?_, fun ⟨α, β, hE, hL⟩ => ?_⟩
  · let α : (⟨D, hD, f⟩ : GraphRep X n).BasePaths x₀ :=
      ⟨fun _ => PathConnectedSpace.somePath _ _, fun _ => PathConnectedSpace.somePath _ _⟩
    obtain ⟨β, hE, hL⟩ := exists_basePaths h α
    exact ⟨α, β, hE, fun l => hL l ▸ IsConj.refl _⟩
  · have hq l := concatMk_loopRep (GraphRep.circleClass ⟨D, hD, f⟩ α l)
    exact (homotopic_atBase α (fun e => concatMk_loopRep _) fun l => by rw [hq]).trans
      (homotopic_atBase β (fun e => (concatMk_loopRep _).trans (hE e))
        fun l => by rw [hq]; exact hL l).symm

end Checks.GraphBasePaths
