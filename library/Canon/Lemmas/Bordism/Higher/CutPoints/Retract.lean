import Canon.Lemmas.Bordism.Higher.CutPoints.Change
import Canon.Lemmas.Bordism.Higher.CutPoints.SpreadCuts
import Canon.Lemmas.Bordism.Higher.CutPoints.Transport

/-!
# Framed bordisms in boxes bent out to closed manifolds

The lines that bend `ℝ` into the sides of an open box pull the framed bordisms in the box back to
closed framed manifolds.  These are cut transversally within the distance one of the cut points that
go to the middles of the intervals, and bounded.  The same holds for bordisms with boundary.

## Main definitions

* `HigherBord.CutData.ofBox I G`: the closed manifolds with their cut points.

## Main results

* `HigherBord.StableStrTuple.isClosed_ofBox`, `HigherBord.StableStrTuple.isWide_ofBox`: the closed
  manifolds of a tuple of framed bordisms.
* `HigherBord.StableFrBdryTuple.hasWideBoundary_ofBox`: the manifolds with boundary of a tuple of
  framed bordisms with boundary theory.
* `HigherBord.CutData.toBox_ofBox`, `HigherBord.CutData.ofBox_toBox`: the composites with the
  restriction to boxes.
-/

open Bundle CobordismProgram CobordismProgram.Fold

namespace HigherBord

noncomputable section

variable {n d l l' m : ℕ} {k : Fin d → ℕ}

/-- The framed bordisms `G` in the box of the intervals `I`, pulled back along the lines bent into
the box, with the cut points of the intervals. -/
def CutData.ofBox (I : ∀ i, IntSimplex (k i) l) (G : Fin m → Set (FrGraph n d l)) :
    CutData n d m k l where
  cut i := (I i).midCuts
  graph β := timeGraph (spreadMap I fun _ => 1) (spreadRate I fun _ => 1) ⁻¹' G β

/-- Pulling back over all times. -/
theorem timePull_univ {X F : Type} {E : X → Type} {φ φ' : Fin d → ℝ → ExtSimplex l → ℝ}
    (G : Set (GraphInf F E d l)) : timePull φ φ' Set.univ G = timeGraph φ φ' ⁻¹' G :=
  Set.ext fun _ => iff_of_eq (true_and _)

/-- A point at distance at most one from a cut point is bent into the interval. -/
theorem le_spreadMap_one_and_le {I : ∀ i, IntSimplex (k i) l} {i : Fin d} {j : Fin (k i + 1)}
    {x : ℝ} {s : ExtSimplex l} (h : |x - (I i).midCuts.t j s| ≤ 1) :
    (I i).a j s ≤ spreadMap I (fun _ => 1) i x s ∧
      spreadMap I (fun _ => 1) i x s ≤ (I i).b j s := by
  have hI := (I i).spread_one
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨le_spreadMap ?_, spreadMap_le ?_⟩
  · rw [hI]
    exact sub_le_iff_le_add.2 (by linarith)
  · rw [hI]
    exact sub_le_iff_le_add'.1 h2

namespace StableStrTuple

variable (q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l)

/-- The manifolds of a tuple of framed bordisms are submersed onto the coordinates from `i` on at
the points at distance at most one from a cut point. -/
theorem isCutAt_ofBox {β : Fin m} {i : Fin d} {j : Fin (k i + 1)} {z : FrGraph n d l}
    (hz : z ∈ (CutData.ofBox q.1.1 q.1.2).graph β)
    (h : |z.1.1.2.1 i - (q.1.1 i).midCuts.t j z.1.1.2.2| ≤ 1) :
    GraphInf.IsCutAt ((CutData.ofBox q.1.1 q.1.2).graph β) i z.1.1 := by
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨ha, hb⟩ := le_spreadMap_one_and_le h
  exact GraphInf.IsCutAt.preimage_timeGraph
    (fun i t s => ((isTimeChange_spreadMap q.1.1 fun _ => 1).pos i t s).ne')
    ((exists_strSimplex_iff.1 (hr β)).2.2.2 i j _ hz ha hb)

/-- The manifolds of a tuple of framed bordisms are cut within the distance one of the cut points,
and bounded. -/
theorem isWide_ofBox : (CutData.ofBox q.1.1 q.1.2).IsWide 1 where
  isCutAt β i z hz hi := by
    obtain ⟨-, j, hj⟩ := hi
    exact q.isCutAt_ofBox hz hj
  bounded := by
    obtain ⟨r, hr⟩ := q.2.1
    choose C hC using fun β => (exists_strSimplex_iff.1 (hr β)).2.2.1
    refine ⟨∑ β, |C β|, fun β z hz _ a => (hC β _ hz a).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun β => |C β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)

/-- The manifolds of a tuple of framed bordisms are closed. -/
theorem isClosed_ofBox : (CutData.ofBox q.1.1 q.1.2).IsClosed where
  isFamily β := by
    obtain ⟨r, hr⟩ := q.2.1
    have h := (exists_strSimplex_iff.1 (hr β)).1.timePull
      (isTimeChange_spreadMap q.1.1 fun _ => 1) isOpen_univ fun x _ => timeBase_spreadMap_one_mem x
    rwa [timePull_univ] at h
  exists_support := by
    obtain ⟨r, hr⟩ := q.2.1
    exact ⟨r, fun β z hz => (exists_strSimplex_iff.1 (hr β)).2.1 (timeGraph _ _ z) hz⟩
  disjoint β β' hβ := by
    have h := disjoint_support_timePull (φ := spreadMap q.1.1 fun _ => 1)
      (φ' := spreadRate q.1.1 fun _ => 1) (Ω := Set.univ) (q.2.2 hβ)
    rwa [timePull_univ, timePull_univ] at h
  isCutAt β i z hz h := by
    obtain ⟨j, hj⟩ := h
    exact q.isCutAt_ofBox hz ((abs_eq_zero.2 (sub_eq_zero.2 hj)).trans_le zero_le_one)

end StableStrTuple

/-- **The manifolds with boundary of a tuple of framed bordisms with boundary theory.** -/
theorem StableFrBdryTuple.hasWideBoundary_ofBox (p : StableFrBdryTuple n d m k l) :
    (CutData.ofBox p.1.1.1 p.1.1.2).HasWideBoundary 1 := by
  obtain ⟨⟨⟨I, G⟩, ⟨⟨I', G'⟩, hq⟩, hI, htr, hG⟩, hp⟩ := p
  obtain rfl : I' = I := hI
  have hφ := isTimeChange_spreadMap I' fun _ => 1
  have hwall : ∀ β i j, ∀ z ∈ (CutData.ofBox I' G').graph β, z.1.1.1 0 = 0 →
      |z.1.1.2.1 i - (I' i).midCuts.t j z.1.1.2.2| ≤ 1 →
        GraphInf.IsCrossingAt ((CutData.ofBox I' G').graph β) i z.1.1 := fun β i j z hz h0 hj => by
    obtain ⟨ha, hb⟩ := le_spreadMap_one_and_le hj
    exact GraphInf.IsCrossingAt.preimage_timeGraph (fun i t s => (hφ.pos i t s).ne')
      ((htr β).2 i j _ hz h0 ha hb)
  refine ⟨⟨CutData.ofBox I' G', ⟨StableStrTuple.isClosed_ofBox ⟨(I', G'), hq⟩, rfl, fun β => ?_,
    fun β z hz h0 => ?_, fun β i z hz h0 h => ?_⟩, StableStrTuple.isWide_ofBox ⟨(I', G'), hq⟩,
      fun β i z hz h0 h => ?_⟩, fun β z hz h0 => hp β (timeGraph _ _ z) hz h0⟩
  · exact congrArg (timeGraph _ _ ⁻¹' ·) (hG β)
  · obtain ⟨w, hw, hp, hne⟩ := (htr β).1 _ hz h0
    obtain ⟨z', hz', hzw, h1, -⟩ := hφ.exists_timeGraph_eq z hp
    exact ⟨z', by rwa [← hzw] at hw, hz', by rwa [h1]⟩
  · obtain ⟨j, hj⟩ := h
    exact hwall β i j z hz h0 ((abs_eq_zero.2 (sub_eq_zero.2 hj)).trans_le zero_le_one)
  · obtain ⟨-, j, hj⟩ := h
    exact hwall β i j z hz h0 hj

namespace CutData

/-- Bending out is compatible with maps of extended simplices. -/
theorem ofBox_spatial (f : Fin (l' + 1) → Fin (l + 1)) (I : ∀ i, IntSimplex (k i) l)
    (G : Fin m → Set (FrGraph n d l)) :
    (ofBox I G).spatial f = ofBox (fun i => (I i).spatial f) fun β => GraphInf.map f ⁻¹' G β :=
  CutData.ext rfl (funext fun β => Set.ext fun z =>
    iff_of_eq (congrArg (· ∈ G β) (map_timeGraph_spread f z).symm))

/-- The part of the closed manifolds over the box about the cut points. -/
theorem toBox_ofBox (I : ∀ i, IntSimplex (k i) l) (G : Fin m → Set (FrGraph n d l)) :
    (ofBox I G).toBox one_pos = (fun i => (I i).spread fun _ => 1, fun β => timePull
      (spreadMap I fun _ => 1) (spreadRate I fun _ => 1)
        (boxFamily fun i => (I i).spread fun _ => 1) (G β)) := by
  have h : (fun i => (I i).spread fun _ => 1) = fun i => (I i).midCuts.widen one_pos :=
    funext fun i => (I i).spread_one
  rw [h]
  exact Prod.ext rfl (funext fun β => Set.inter_comm _ _)

/-- The manifolds of a part over the box. -/
theorem ofBox_toBox (p : CutData n d m k l) :
    ofBox (p.toBox one_pos).1 (p.toBox one_pos).2 =
      p.change (spreadMap (fun i => (p.cut i).widen one_pos) fun _ => 1)
        (spreadRate (fun i => (p.cut i).widen one_pos) fun _ => 1)
          fun i => (p.cut i).spread fun _ => 1 :=
  CutData.ext (funext fun _ => CutSimplex.spread_one.symm) (funext fun _ => Set.ext fun z =>
    and_iff_left (timeBase_spreadMap_one_mem z.1.1.2))

end CutData

end

end HigherBord
