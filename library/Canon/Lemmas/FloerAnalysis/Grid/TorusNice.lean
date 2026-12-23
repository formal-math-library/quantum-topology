/-
Every region of the pointed diagram of a grid diagram is a square.
-/
import Canon.Lemmas.FloerAnalysis.Grid.CellDomain
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FurtherNotions.BoundaryCrossing
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Grid diagrams are nice

Every region of a grid on the torus is an open disc with four corners, so the diagram of a grid
diagram is nice with respect to its basepoints (Manolescu, Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Grid.isPolygonRegion_openSquare`: every open square is a square region.
* `FloerAnalysis.Grid.isNiceDiagram_torusDiagram`: the diagram is nice.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer Metric

variable {n : ℕ}

/-- An open square of the grid is an open disc. -/
theorem nonempty_openSquare_homeomorph_ball (hn : n ≠ 0) (i j : Fin n) :
    Nonempty (openSquare n i j ≃ₜ ball (0 : ℂ) 1) := by
  set s := Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1)
  have hsub : s ⊆ Ico 0 (n : ℝ) ×ˢ Ico 0 (n : ℝ) := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨⟨(Nat.cast_nonneg _).trans ha.1.le, ha.2.trans_le hi⟩,
      ⟨(Nat.cast_nonneg _).trans hb.1.le, hb.2.trans_le hj⟩⟩
  have hemb : Topology.IsOpenEmbedding (s.domRestrict (gridPoint n)) :=
    .of_continuous_injective_isOpenMap (continuous_gridPoint.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (gridPoint_injOn (hsub a.2) (hsub b.2) h))
      ((isOpenMap_gridPoint hn).comp (isOpen_Ioo.prod isOpen_Ioo).isOpenMap_subtype_val)
  let f := Complex.equivRealProdCLM.symm.toHomeomorph
  set t := f '' s
  have ht : IsOpen t := f.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hconv : Convex ℝ t :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image
      (Complex.equivRealProdCLM.symm.toLinearEquiv : ℝ × ℝ →ₗ[ℝ] ℂ)
  have hne : (interior t).Nonempty := by
    rw [ht.interior_eq]
    exact ⟨_, ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hb : Bornology.IsBounded t :=
    (((isCompact_Icc.prod isCompact_Icc).image f.continuous).isBounded).subset
      (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨h, hh, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [ht.interior_eq] at hh
  exact ⟨((hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict]; rfl))).symm.trans (f.image s)).trans
    ((h.image t).trans (Homeomorph.setCongr hh))⟩

/-- The middle of a quarter of a chart lies in it. -/
private theorem quadrantPoint_mem_cornerSet (c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ)
    (k : ZMod 4) : quadrantPoint c k ∈ cornerSet c k := by
  refine ⟨(1 + Complex.I) / 2 * Complex.I ^ k.val, ?_, rfl⟩
  have hI : Complex.I ^ k.val * (-Complex.I) ^ k.val = 1 := by rw [← mul_pow]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_def,
      Real.sqrt_lt' one_pos]
    norm_num [Complex.normSq_apply]
  · rw [mul_assoc, hI]; norm_num
  · rw [mul_assoc, hI]; norm_num

/-- **Every open square of a grid is a square region.** -/
theorem isPolygonRegion_openSquare (hn : 2 ≤ n) (a b : Fin n) :
    Manifold3.IsPolygonRegion (univ : Set AngleTorus) (Manifold3.circleSet (horizontal n))
      (Manifold3.circleSet (vertical n)) 4 (openSquare n a b) := by
  have hn0 : n ≠ 0 := by omega
  set A := Manifold3.circleSet (horizontal n)
  set B := Manifold3.circleSet (vertical n)
  have hreg : connectedComponentIn ((univ : Set AngleTorus) \ (A ∪ B)) (squareCentre n a b) =
      openSquare n a b := by
    rw [← compl_eq_univ_sdiff]
    exact connectedComponentIn_eq_openSquare hn0 (squareCentre_mem_openSquare a b)
  refine Manifold3.isPolygonRegion_iff_forall.2 ⟨⟨_, ⟨trivial, squareCentre_notMem a b⟩,
    hreg.symm⟩, nonempty_openSquare_homeomorph_ball hn0 a b, fun p hp => ?_, fun c hc => ?_⟩
  · obtain ⟨i, j, rfl⟩ := exists_eq_gridPoint hp.1 hp.2
    exact exists_isCrossingChart_gridPoint i j
  have hX : ∀ p : ↥(A ∩ B), IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) p := fun p =>
    isCrossing_iff.2 (exists_eq_gridPoint p.2.1 p.2.2)
  have hmem : ∀ p, IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) p → p ∈ A ∩ B := by
    rintro p ⟨e, he⟩
    have h0 := he.2.2 0 (mem_ball_self one_pos)
    rw [he.2.1] at h0
    exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  let E : {p // IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) p} ≃ ↥(A ∩ B) :=
    Equiv.subtypeEquivRight fun p => ⟨hmem p, fun hp => hX ⟨p, hp⟩⟩
  have hc₀ : ∀ p : ↥(A ∩ B), Manifold3.IsCrossingChart (univ : Set AngleTorus) A B p
      (crossingChart (E.symm p).2) := fun p => Classical.choose_spec (E.symm p).2
  rw [Manifold3.encard_corner_eq ⟨_, hreg.symm⟩ hc hc₀]
  have hset : {d : ↥(A ∩ B) × ZMod 4 |
      cornerSet (crossingChart (E.symm d.1).2) d.2 ⊆ openSquare n a b} =
      (E.prodCongr (Equiv.refl (ZMod 4))) '' {e : {p // IsCrossing
        (fun k => range (horizontal n k)) (fun k => range (vertical n k)) p} × ZMod 4 |
        quadrantPoint (crossingChart e.1.2) e.2 ∈ openSquare n a b} := by
    rw [Equiv.image_eq_preimage_symm]
    ext ⟨p, k⟩
    refine ⟨fun h => h (quadrantPoint_mem_cornerSet _ k), fun h => ?_⟩
    simp only [mem_ofPred_eq, ← hreg]
    refine ((hc₀ p).cornerSet_subset_iff k _).2 ⟨_, quadrantPoint_mem_cornerSet _ k, ?_⟩
    rw [hreg]
    exact h
  have hfin := cornerCount_openSquare hn a b
  rw [FurtherNotions.cornerCount_eq_ncard_crossings] at hfin
  rw [hset, (Equiv.injective _).encard_image, ← Set.Finite.cast_ncard_eq
    (Set.finite_of_ncard_ne_zero (by rw [hfin]; norm_num)), hfin]

/-- **The diagram of a grid diagram is nice.** -/
theorem isNiceDiagram_torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Manifold3.IsNiceDiagram (univ : Set AngleTorus) (horizontal n) (vertical n)
      (range (whitePoint G)) := by
  intro y hy _
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hy.2
  right
  rw [← compl_eq_univ_sdiff, connectedComponentIn_eq_openSquare hn hij]
  exact isPolygonRegion_openSquare hn2 i j

end FloerAnalysis.Grid
