/-
Every diagram without struts has a realisation in every cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Family
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryCollar
import Canon.Lemmas.FurtherTheory.ClasperFission.FissionFamily
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedClasper
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Opposite

/-!
# Existence of realisations

The vertices of a diagram without struts become small Y-claspers in a collar, read on the unfolded
plane. The leaf of a leg goes round the curve of its colour in a level of its own, and the two
leaves of an edge between vertices are linked in a box. There the claspers are joined to a graph
clasper of the shape of the diagram. The cores of its annuli run clockwise if it is seen from the
other side. Fission makes a realisation of it.

## Main results

* `FiniteTypeFoundations.exists_isThickening_of_collar`: a diagram without struts is thickened in a
  given collar.
* `FiniteTypeFoundations.exists_isTopologicalRealisation`: a diagram without struts has a
  topological realisation.
* `FiniteTypeFoundations.exists_isRealisation`: it has a realisation.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Unfolding

variable {g f n m : ℕ} {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}

/-- The core of a leaf at a leg goes to the curve of its colour, the circles beside it to the
same height. -/
private theorem unfoldPoint_leg {a : Fin n × Fin 3} {l : Fin m}
    (hl : D.pair (Sum.inl a) = Sum.inr l) (N : ℂ) (s t : ℝ) :
    (∀ r ∈ Icc (1 : ℝ) (3 / 2), ((route N s a.2 (portGoal D col a)).map
      (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I))).1 = legHeight l) ∧
    unfoldPoint g f ((route N s a.2 (portGoal D col a)).map
        (0, (26 / 5 : ℝ) - ((1 : ℝ) : ℂ) * Complex.exp (t * Complex.I))).2 =
      colourCurve (col l) t := by
  rcases portGoal_leg (col := col) hl with ⟨i, hc, e⟩ | ⟨j, hc, e⟩ <;> rw [e]
  · refine ⟨fun r hr => by rw [topGoal_circle i (legHeight_ge l) hr.1 hr.2 rfl t], ?_⟩
    rw [topGoal_circle i (legHeight_ge l) le_rfl (by norm_num)
      (show (1 : ℝ) = 4 / 5 + 1 / 5 by norm_num) t, hc]
    obtain ⟨h1, h2⟩ := unfolding_topCircle (f := f) i t
    refine Subtype.ext ?_
    simp only [Complex.ofReal_one, one_mul]
    rw [coe_unfoldPoint (topRing_subset i h1)]
    exact h2
  · refine ⟨fun r hr => by rw [bottomGoal_circle j (legHeight_ge l) hr.1 hr.2 rfl t], ?_⟩
    rw [bottomGoal_circle j (legHeight_ge l) le_rfl (by norm_num)
      (show (1 : ℝ) = 4 / 5 + 1 / 5 by norm_num) t, hc]
    obtain ⟨h1, h2⟩ := unfolding_bottomCircle (g := g) j t
    refine Subtype.ext ?_
    simp only [Complex.ofReal_one, one_mul]
    rw [coe_unfoldPoint (bottomRing_subset j h1)]
    exact h2

/-- The circles beside the core of a leaf at a leg of the colour of a bottom handle lie on the tube
of this handle. -/
private theorem unfoldPoint_bottomLeg {a : Fin n × Fin 3} {l : Fin m}
    (hl : D.pair (Sum.inl a) = Sum.inr l) {j : Fin f} (hj : col l = .inr j) (N : ℂ) (s t : ℝ)
    {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) :
    ∃ q : standardSurface f, coreDistSq f j q = (1 / 12) ^ 2 ∧
      unfoldPoint g f ((route N s a.2 (portGoal D col a)).map
        (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I))).2 = modelBottom g f q := by
  obtain ⟨i, hi, -⟩ | ⟨k, hk, e⟩ := portGoal_leg (col := col) hl
  · simp [hi] at hj
  obtain rfl : k = j := Sum.inr_injective (hk.symm.trans hj)
  rw [e, bottomGoal_circle k (legHeight_ge l) hr.1 hr.2 rfl t]
  set ζ := bottomCentre k + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
    (((4 / 5 + r / 5 : ℝ) : ℂ) * Complex.exp (-t * Complex.I))
  have hn : ‖bottomCoord k ζ‖ = (4 / 5 + r / 5) / 16 := by
    rw [bottomCoord_bottomCentre, norm_mul, RCLike.norm_conj, norm_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
        (by norm_num), Real.norm_of_nonneg (by linarith [hr.1])]
    ring
  have h1 : 1 / 24 < ‖bottomCoord k ζ‖ := by linarith [hr.1]
  have h2 : ‖bottomCoord k ζ‖ < 1 / 12 := by linarith [hr.2]
  refine ⟨⟨_, bottomPoint_mem h1 (by linarith)⟩, coreDistSq_bottomPoint h1 h2, Subtype.ext ?_⟩
  rw [coe_unfoldPoint (bottomRing_subset k ⟨by linarith [hr.1], by linarith⟩),
    unfolding_bottom (show ‖bottomCoord k ζ‖ < 11 / 50 by linarith)]
  rfl

end FiniteTypeFoundations.Unfolding

namespace FiniteTypeFoundations

open Unfolding

/-- In a given collar of a cobordism a graph clasper thickens a given diagram without struts.  The
cores of its annuli run counterclockwise along the curves of the colours, and the annulus at a leg
with the colour of a bottom handle lies in the tube of this handle. -/
theorem exists_isThickening_of_collar {g f n m : ℕ} {M : Cobordism g f}
    {c : modelSurface g f × ℝ → M.carrier}
    (hc : IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c))
    (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f) (hD : D.LegsOnVertices) :
    ∃ (P : M.InteriorPiece)
      (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (node : Fin n ≃ Fin C.numNodes) (leaf : Fin m ≃ Fin C.numLeaves)
      (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃
        Fin C.numEdges × Bool)
      (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier)
      (d : Fin m → ℝ), C.numDiskLeaves = 0 ∧
      Clasper.IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false)
        χ ∧
      (∀ x, (ends (halfEdgePlace node leaf x)).1 = (ends (halfEdgePlace node leaf (D.pair x))).1) ∧
      Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
      (∀ l, IsPushOff P c (d l) (fun t => colourCurve (col l) (-t)) (χ (.inl (leaf l)))) ∧
      ∀ l j, col l = .inr j → ∀ t : ℝ, ∀ r ∈ Icc (1 : ℝ) (3 / 2), ∃ q : standardSurface f,
        coreDistSq f j q = (1 / 12) ^ 2 ∧
          P.map (χ (.inl (leaf l)) (0, (r : ℂ) * Complex.exp (-(t * Complex.I)))) =
            c (modelBottom g f q, d l) := by
  obtain ⟨P, lvl, J, hlvl, hlvlmem, hJ, hJi, hJo, hPJ⟩ := exists_unfoldedPiece M hc
  obtain ⟨S, ends', χ, leafAt, φ, hY, hdis, hatlas, hbij, hslot, hcircle, hballs, hball⟩ :=
    exists_placedFamily D col hJ hJi hJo
  obtain ⟨C, node, leaf, ends, ψ, hC, hψ, hplace, hleg, -⟩ :=
    FurtherTheory.ClasperFusion.exists_fusedClasper hD hY hdis hatlas hbij hslot
      (fun _ _ _ _ _ _ _ _ hne => hballs hne) fun a b hab hpair => by
    obtain ⟨h1, h2, -, h3, h4, -, -, h5⟩ := hball a b hab hpair
    refine ⟨h1, h2, h3, h4, fun t => ?_⟩
    simpa [show (4 / 5 + 5⁻¹ : ℝ) = 1 by norm_num] using h5 t 1 (by norm_num)
  have key : ∀ (l : Fin m) (t : ℝ), ∃ a : Fin n × Fin 3, D.pair (.inl a) = .inr l ∧
      ∀ r ∈ Icc (1 : ℝ) (3 / 2),
        P.map (ψ (.inl (leaf l)) (0, (r : ℂ) * Complex.exp (-(t * Complex.I)))) =
          c (unfoldPoint g f ((route (rowNode n a.1) (rowSize n) a.2 (portGoal D col a)).map
            (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp ((-t : ℝ) * Complex.I))).2,
              lvl (legHeight l)) := fun l t => by
    obtain ⟨⟨v, i⟩, hl⟩ := hD l
    have hl : D.pair (.inl (v, i)) = .inr l := by rw [← hl, D.pair_pair]
    refine ⟨(v, i), hl, fun r hr => ?_⟩
    obtain ⟨p, hin, hp, e⟩ := hcircle (v, i) (-t) r hr
    rw [← neg_mul, ← Complex.ofReal_neg,
      hleg v i l hl (FurtherTheory.ClasperFusion.mem_stdAnnulus hr (-t))]
    refine (congrArg P.map e).trans ?_
    rw [hPJ _ hin, ← hp, (unfoldPoint_leg (col := col) hl (rowNode n v) (rowSize n) (-t)).1 r hr]
  refine ⟨P, C, node, leaf, ends, ψ, fun l => lvl (legHeight l), hC, hψ, hplace,
    fun l l' e => ?_, fun l => hlvlmem _, fun l t => ?_, fun l j hj t r hr => ?_⟩
  · by_contra hne
    have := legHeight_dist hne
    rw [hlvl e, sub_self, abs_zero] at this
    norm_num at this
  · obtain ⟨a, hl, key⟩ := key l t
    refine ⟨?_, fun r hr => ⟨(_, _), ⟨mem_univ _, mem_singleton _⟩, (key r hr).symm⟩⟩
    have := key 1 ⟨le_rfl, by norm_num⟩
    rwa [(unfoldPoint_leg (col := col) hl (rowNode n a.1) (rowSize n) (-t)).2, Complex.ofReal_one,
      one_mul] at this
  · obtain ⟨a, hl, key⟩ := key l t
    obtain ⟨q, hq, e⟩ :=
      unfoldPoint_bottomLeg (col := col) hl hj (rowNode n a.1) (rowSize n) (-t) hr
    exact ⟨q, hq, (key r hr).trans (by rw [e])⟩

/-- **Existence of topological realisations**: in every cobordism a graph clasper thickens a given
diagram without struts whose legs are coloured by the handles. -/
theorem exists_isTopologicalRealisation {g f n m : ℕ} (M : Cobordism g f)
    (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f)
    (hD : D.LegsOnVertices) :
    ∃ (P : M.InteriorPiece)
      (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsTopologicalRealisation D col P C := by
  obtain ⟨c, hc, hc0⟩ := M.exists_collar
  have hD' := FurtherTheory.legsOnVertices_oppositeOrder hD
  obtain ⟨P, C, node, leaf, ends, χ, d, h0, hat, he, hdi, hd, hpush, -⟩ :=
    exists_isThickening_of_collar hc (FurtherTheory.oppositeOrder D) col hD'
  obtain ⟨-, h0, node, leaf, ends, χ, c, d, hat, he, hc, hc0, hdi, hd, hpush⟩ :=
    FurtherTheory.isThickening_oppositeOrder_iff.1
      ⟨hD', h0, node, leaf, ends, χ, c, d, hat, he, hc, hc0, hdi, hd, hpush⟩
  exact ⟨P, C, node, ends, χ, hD, h0, hat, leaf, c, d, he, hc, hc0, hdi, hd, by simpa using hpush⟩

/-- **Existence of realisations**: a diagram without struts whose legs are coloured by the
handles has a realisation in every cobordism. -/
theorem exists_isRealisation {g f n m : ℕ} (M : Cobordism g f)
    (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f)
    (hD : D.LegsOnVertices) :
    ∃ (P : M.InteriorPiece)
      (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation D col P S := by
  obtain ⟨P, C, node, ends, χ, hC⟩ := exists_isTopologicalRealisation M D col hD
  obtain ⟨S, hS⟩ := FurtherTheory.ClasperFission.exists_isFissionFamily_of_isRealisationAtlas hC
  exact ⟨P, S, C, node, ends, χ, hC, hS⟩

end FiniteTypeFoundations
