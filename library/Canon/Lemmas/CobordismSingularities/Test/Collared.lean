import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Exact collars and supports of bordisms with free boundary

A framed bordism with free boundary has an exact collar when, within some positive continuous
width over the boxes, it is the product of its free boundary with the first coordinate of `ℝ^∞`:
times and the other positions do not change along that coordinate, and the frame is the frame of
the boundary followed by the unit vector of that coordinate.  Its boundary is supported on the
even positions when its points and tangent vectors vanish at all odd positions.

## Main definitions

* `CobordismSingularities.Test.wallTriple`: the triple of the boundary under a triple of the
  collar.
* `CobordismSingularities.Test.IsCollared I G`: exact collars.
* `CobordismSingularities.Test.IsWallSupported G`: supports on the even positions.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram
  CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n d l l' : ℕ} {k : Fin d → ℕ}

/-- The triple of the boundary under a triple of an exact collar: the first coordinates of the
point and of the vector and the last coordinate of the value are set to zero. -/
def wallTriple (z : FrGraph n d l) : FrGraph n d l :=
  (((Function.update z.1.1.1 0 0, z.1.1.2), (Function.update z.1.2.1 0 0, z.1.2.2)),
    TotalSpace.mk' _ PUnit.unit
      (frameCoord z - EuclideanSpace.single (Fin.last n) (frameCoord z (Fin.last n))))

/-- The graph has an exact collar of some positive continuous width over the boxes. -/
def IsCollared (I : ∀ i : Fin d, IntSimplex (k i) l) (G : Set (FrGraph n d l)) : Prop :=
  ∃ ε : (Fin d → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
    (∀ q ∈ boxFamily I, 0 < ε q) ∧
      ∀ z : FrGraph n d l, z.1.1.2 ∈ boxFamily I → z.1.1.1 0 < ε z.1.1.2 →
        (z ∈ G ↔ 0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last n) ∧ wallTriple z ∈ G)

/-- The boundary of the graph and its tangent vectors vanish at the odd positions. -/
def IsWallSupported (G : Set (FrGraph n d l)) : Prop :=
  ∀ z ∈ G, z.1.1.1 0 = 0 → ∀ i : ℕ, i % 2 = 1 →
    z.1.1.1 i = 0 ∧ (z.1.2.1 0 = 0 → z.1.2.1 i = 0)

/-- Exact collars are kept by changes of parameters. -/
theorem IsCollared.preimage_map {I : ∀ i : Fin d, IntSimplex (k i) l} {G : Set (FrGraph n d l)}
    (h : IsCollared I G) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsCollared (fun i => (I i).spatial f) (GraphInf.map f ⁻¹' G) := by
  obtain ⟨ε, hε, hpos, hG⟩ := h
  refine ⟨fun q => ε (q.1, ExtSimplex.map f q.2), hε.comp
    (continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)).continuousOn
      fun q hq => hq, fun q hq => hpos _ hq, fun z hz hlt => ?_⟩
  exact hG (GraphInf.map f z) hz hlt

/-- Exact collars are kept by cutting down to selected intervals and by unions of parts. -/
theorem IsCollared.iUnion_inter_box {m : ℕ} {I : ∀ i : Fin d, IntSimplex (k i) l}
    {k' : Fin d → ℕ} {J : ∀ i : Fin d, IntSimplex (k' i) l} {G : Fin m → Set (FrGraph n d l)}
    (h : ∀ β, IsCollared I (G β)) (hJ : boxFamily J ⊆ boxFamily I) (S : Set (Fin m)) :
    IsCollared J ((⋃ β ∈ S, G β) ∩ {z | z.1.1.2 ∈ boxFamily J}) := by
  choose ε hε hpos hG using h
  classical
  let ι := Option {β // β ∈ S}
  let e : ι → (Fin d → ℝ) × ExtSimplex l → ℝ := fun o => o.elim (fun _ => 1) fun β => ε β.1
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine ⟨fun q => Finset.univ.inf' hne fun o => e o q,
    ContinuousOn.finset_inf'_apply hne fun o _ => ?_, fun q hq => ?_, fun z hz hlt => ?_⟩
  · rcases o with - | β
    · exact continuousOn_const
    · exact (hε β.1).mono hJ
  · refine (Finset.lt_inf'_iff hne).2 fun o _ => ?_
    rcases o with - | β
    · exact one_pos
    · exact hpos β.1 q (hJ hq)
  · have hlt' : ∀ β ∈ S, z.1.1.1 0 < ε β z.1.1.2 := fun β hβ =>
      (Finset.lt_inf'_iff hne).1 hlt (some ⟨β, hβ⟩) (Finset.mem_univ _)
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨⟨β, hβ, hzG⟩, -⟩
      obtain ⟨h0, hv, hw⟩ := (hG β z (hJ hz) (hlt' β hβ)).1 hzG
      exact ⟨h0, hv, ⟨β, hβ, hw⟩, hz⟩
    · rintro ⟨h0, hv, ⟨β, hβ, hw⟩, -⟩
      exact ⟨⟨β, hβ, (hG β z (hJ hz) (hlt' β hβ)).2 ⟨h0, hv, hw⟩⟩, hz⟩

end CobordismSingularities.Test
