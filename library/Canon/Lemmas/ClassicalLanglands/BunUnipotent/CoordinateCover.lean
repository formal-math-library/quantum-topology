import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# Torsors of a split torus on two charts with a coordinate

Let two open subsets cover a smooth projective connected curve.  A rational function with poles
outside the first one and zeros outside the second one has its regular locus in the first one, and
that of its inverse in the second one.  So a torsor of a split torus has sections on the two charts
of a coordinate.

## Main results

* `ClassicalLanglands.Picard.exists_twoChartCover_le`: the charts of a coordinate may be chosen in
  two open subsets which cover the curve.
* `BunUnipotent.exists_coordinateTwoCharts`: **torsors of a split torus** have sections on them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.SplitTorus

/-- **The charts of a coordinate lie in two given open subsets** which cover the curve. -/
theorem ClassicalLanglands.Picard.exists_twoChartCover_le {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {U V : X.Opens} [Nonempty U]
    [Nonempty V] (h : U ⊔ V = ⊤) : ∃ C : TwoChartCover f, C.U₀ ≤ U ∧ C.U₁ ≤ V := by
  classical
  have := CurveBridge.isIntegral f
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨a₀, ha₀⟩ := exists_isClosed_singleton f
  let a : closedPoints X := ⟨a₀, ha₀⟩
  have hfin (W : X.Opens) [Nonempty W] : {x : closedPoints X | x.1 ∉ W}.Finite :=
    ((finite_compl_of_nonempty f W (‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)).preimage
      Subtype.val_injective.injOn).subset fun x hx => ⟨trivial, hx⟩
  obtain ⟨t, ht0, ht⟩ := exists_ord_eq f (insert a ((hfin U).toFinset ∪ (hfin V).toFinset))
    fun x => if x.1 ∉ U then -1 else 1
  have hU {x : closedPoints X} (hx : x.1 ∉ U) : ord (toPlace f x) t = -1 :=
    (ht x (Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hfin U).mem_toFinset.2 hx)))).trans
      (if_pos hx)
  have hV {x : closedPoints X} (hx : x.1 ∉ V) : ord (toPlace f x) t = 1 :=
    (ht x (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hfin V).mem_toFinset.2 hx)))).trans
      (if_neg fun hx' => (h.ge (Set.mem_univ x.1)).elim hx' hx)
  have htr : Transcendental k t := fun h => by
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible k
      (minpoly.irreducible h.isIntegral))
    have := ht a (Finset.mem_insert_self _ _)
    rw [← hc, ord_algebraMap] at this
    split_ifs at this
    omega
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff f htr
  have hgen (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.2).2
      (by simpa using ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)
  refine ⟨C, fun x hx => ?_, fun x hx => ?_⟩ <;>
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
  · exact hgen U
  · by_contra hxU
    have := (mem_ring_iff _ ht0).1 ((hC₀ ⟨x, hcl⟩).1 hx)
    rw [hU (x := ⟨x, hcl⟩) hxU] at this
    omega
  · exact hgen V
  · by_contra hxV
    have := (mem_ring_iff _ (inv_ne_zero ht0)).1 ((hC₁ ⟨x, hcl⟩).1 hx)
    rw [ord_inv, hV (x := ⟨x, hcl⟩) hxV] at this
    omega

namespace BunUnipotent

variable {k X : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **A torsor of a split torus on a curve is trivial on the two charts of a coordinate**: its
regular locus and that of its inverse. -/
theorem exists_coordinateTwoCharts (F : SchemeTorsor (scheme k X) C) :
    ∃ (D : TwoChartCover C.hom) (c : TwoCharts X C F (chartAlg C.hom D.U₀) (chartAlg C.hom D.U₁)
        (chartAlg C.hom (D.U₀ ⊓ D.U₁)) (chartAlgRes C.hom inf_le_left)
        (chartAlgRes C.hom inf_le_right)),
      c.chart₀ = chartι D.isAffineOpen₀ ∧ c.chart₁ = chartι D.isAffineOpen₁ := by
  have := CurveBridge.isIntegral C.hom
  obtain ⟨U₀, U₁, h₀, h₁, hcov, -, ⟨x⟩, c, hc₀, hc₁⟩ := exists_curveTwoCharts F
  have : Nonempty U₀ := ⟨⟨x.1, x.2.1⟩⟩
  have : Nonempty U₁ := ⟨⟨x.1, x.2.2⟩⟩
  obtain ⟨D, hD₀, hD₁⟩ := Picard.exists_twoChartCover_le C.hom hcov
  exact ⟨D, exists_twoCharts_of_sections D.isAffineOpen₀ D.isAffineOpen₁
    (D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t) D.sup_eq_top
    (s₀ := chartRes hD₀ ≫ c.sect₀) (s₁ := chartRes hD₁ ≫ c.sect₁)
    ((congrArg (chartRes hD₀ ≫ ·) (c.sect₀_proj.trans hc₀)).trans
      (chartRes_chartι h₀ D.isAffineOpen₀ hD₀))
    ((congrArg (chartRes hD₁ ≫ ·) (c.sect₁_proj.trans hc₁)).trans
      (chartRes_chartι h₁ D.isAffineOpen₁ hD₁))⟩

end BunUnipotent
