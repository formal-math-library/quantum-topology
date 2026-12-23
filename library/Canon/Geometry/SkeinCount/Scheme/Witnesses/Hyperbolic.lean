/-
The scheme of a hyperbolic crossing.
-/
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Hyperbolic
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Wall
import Canon.Geometry.SkeinCount.Witnesses.HyperbolicTypes
import Canon.Lemmas.SkeinCount.Hyperbolic.Crossed

/-!
# The scheme of a hyperbolic crossing

## Main results

* `AdditionalLemmas.Hyperbolic.isAdequate_crossing`: a pair of discs which pass through each other, with
  the disc into which it is smoothed, is an adequate scheme.
* `AdditionalLemmas.Hyperbolic.not_isAdequate_unglued`: without the latter it is not.
-/

open Set Filter Topology SkeinsOnBranes SkeinsOnBranes.Hyperbolic SkeinsOnBranes.Torus
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Hyperbolic

open Classical in
theorem topologicalType_snd {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h : ∀ q ∈ u.nodes, ¬ q.IsDiag) :
    u.topologicalType.2 = Nat.card (Quot u.IsBoundaryStep) := by
  show _ + (u.nodes.filter Sym2.IsDiag).card = _
  rw [Finset.filter_false_of_mem h, Finset.card_empty, add_zero]

theorem topologicalType_smoothed (g : Ici (0 : ℝ)) : (smoothed g).topologicalType = (1, 1) := by
  refine Prod.ext (smoothedEuler_smoothed g) ?_
  rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
  · rw [smoothed_of_eq hg.symm]
    refine (topologicalType_snd fun q hq h => ?_).trans card_quot_nodal
    rw [Finset.mem_singleton.1 hq] at h
    exact Sum.inl_ne_inr (Sym2.mk_isDiag_iff.1 h)
  · rw [smoothed_of_pos hg]
    exact congrArg₂ (· + ·) (card_quot_smoothing _) rfl

/-- The pairs of discs and the discs into which they are smoothed, as maps at a wall. -/
def wall : WallFamily brane curveClass where
  curve := curve
  eq_of_isomorphic := eq_of_isomorphic
  hasCurveTopology := hasCurveTopology_curve
  isCurveAt := isCurveAt_curve
  nodes_eq_empty_iff _ := nodes_curve_eq_empty_iff
  isEmbedded _ h h' := isEmbedded_curve h (nodes_curve_eq_empty_iff.2 h')
  isomorphic_normalisation := (show curve (Wall.half 0) = nodal from if_pos (max_self 0)) ▸
    isomorphic_normalisation_nodal
  exists_isomorphic _ _ h := exists_isomorphic h
  topologicalType_inl _ := rfl
  topologicalType_half _ := (topologicalType_smoothed _).trans (topologicalType_smoothed _).symm

theorem isCrossed_wall : wall.IsCrossed := fun hγ => .inl <| by
  have h := isHyperbolicCrossing 1 0 hγ
  rw [Units.val_one, Int.cast_one, Wall.weight_one] at h
  exact h

/-- The path through a hyperbolic crossing is generic. -/
theorem isGenericPath_crossing {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    crossing.scheme.IsGenericPath (fun _ _ => 1) (Cylinder.affinePath a b) :=
  WallFamily.isGenericPath isCrossed_wall ha hb

/-- **A hyperbolic crossing is adequate**: a pair of discs whose boundaries pass through each other
at the parameter zero, and the disc into which it is then smoothed, all of weight one. -/
theorem isAdequate_crossing : crossing.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 :=
  WallFamily.isAdequate isCrossed_wall

/-- **Without the smoothings the crossing is not adequate**: gluing fails. -/
theorem not_isAdequate_unglued {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → unglued.Point → ℤ) : ¬ unglued.scheme.IsAdequate P w := by
  intro h
  obtain ⟨γ, hγ⟩ := h.exists_path _ ha _ hb
  let g : ℝ → ℝ := γ.extend
  have hg : Continuous g := γ.continuous_extend
  obtain ⟨t₀, ht₀⟩ : ∃ t, g t = 0 := by
    refine mem_range_of_exists_le_of_exists_ge hg ⟨0, ?_⟩ ⟨1, ?_⟩
    · rw [show g 0 = -1 from γ.extend_zero]
      norm_num
    · rw [show g 1 = 1 from γ.extend_one]
      norm_num
  -- at each zero the pair that meets is a crossing
  let q (t : ℝ) (ht : g t = 0) : unglued.scheme.over g :=
    ⟨(t, unglued.point (Sum.inl 0)), mem_image_of_mem _ (.inl (congrArg Sum.inl ht.symm))⟩
  have hmap : unglued.map (unglued.point (Sum.inl 0)) = branches 0 := unglued.map_point _
  have hinj : ¬ (branches 0).IsEmbedded := fun h' =>
    Sum.inl_ne_inr (h'.2.1 (branches_eq_iff.2 (.inr ⟨rfl, rfl⟩) :
      (branches 0).toFun (Sum.inl pole) = (branches 0).toFun (Sum.inr pole)))
  have hcross (t : ℝ) (ht : g t = 0) : q t ht ∈ unglued.scheme.crossings g :=
    ⟨(congrArg (fun u : NodalMap _ _ => u.nodes = ∅) hmap).mpr rfl, fun h' =>
      hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp h'.1)⟩
  have hfin := hγ.finite (branches 0).topologicalType
  rcases hγ.crossing _ (hcross t₀ ht₀) with h' | h' | h'
  · obtain ⟨-, -, -, p, p', -, -, -, -, -, a, b, Ωa, Ωb, T, W, e, k, U, Φ, -, hb0, -, hbc, -, -, hk,
      -, -, hT⟩ := h'
    have hk0 : e • k t₀ = 0 := by rw [hk.2.2.2.2.1, smul_zero]
    have hbt (t : ℝ) (ht : t ∈ T) (h0 : 0 ≤ e • k t) : b t ∈ unglued.scheme.moduli (g t) :=
      ((hT t ht).2.1.symm.subset ⟨rfl, h0⟩).2
    have hsmooth (t : ℝ) (q : ℝ ⊕ Ici (0 : ℝ)) (hq : q = Sum.inl t ∨ q = Wall.half 0 ∧ t = 0)
        (hq' : q ∈ range Sum.inr) : t = 0 := by
      rcases hq with rfl | ⟨-, h⟩
      exacts [absurd hq' (by simp), h]
    -- the nodal curve is a smoothing, and so are the curves near it
    have h0 : b t₀ ∈ unglued.point '' range Sum.inr := by
      obtain ⟨c, hc, hbc⟩ := hbt t₀ hk.2.1 hk0.ge
      refine ⟨c, ?_, hbc⟩
      rcases hc with rfl | ⟨rfl, -⟩
      · obtain ⟨e, -, -, he⟩ := hb0
        obtain ⟨x, hx, -⟩ := he.symm.subset (Finset.mem_coe.2 (Finset.mem_singleton_self _))
        have hx' : (unglued.map (b t₀)).nodes.Nonempty := ⟨x, hx⟩
        rw [← hbc, show unglued.map (unglued.point (Sum.inl (g t₀))) = branches (g t₀) from
          unglued.map_point _] at hx'
        exact absurd hx' Finset.not_nonempty_empty
      · exact mem_range_self _
    have hev : ∀ᶠ t in 𝓝[{t | 0 ≤ e • k t}] t₀, b t ∈ unglued.point '' range Sum.inr :=
      hbc.eventually_mem ((unglued.isOpenEmbedding_point.isOpenMap _ isOpen_range_inr).mem_nhds h0)
    -- so the pair meets at infinitely many times
    let F : Set ℝ := (fun q => q.1.1) '' {q ∈ unglued.scheme.criticalPoints g ∪
      unglued.scheme.crossings g | (unglued.map q.1.2).topologicalType =
        (branches 0).topologicalType}
    have hF : (F \ {t₀})ᶜ ∈ 𝓝 t₀ :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨t, ht, hkt⟩ : ∃ t, (t ∈ T ∧ t ∉ F \ {t₀} ∧
        (0 ≤ e • k t → b t ∈ unglued.point '' range Sum.inr)) ∧ 0 < e • k t := by
      refine ((Wall.isTimeChange_smul hk e).frequently_pos.and_eventually ?_).exists.imp
        fun t ht => ht.symm
      filter_upwards [hk.1.mem_nhds hk.2.1, hF, eventually_nhdsWithin_iff.1 hev]
        with t h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨hT', hn, hr⟩ := ht
    obtain ⟨c, hc, hcb⟩ := hbt t hT' hkt.le
    have hgt : g t = 0 := hsmooth _ c hc (by
      obtain ⟨c', hc', h⟩ := hr hkt.le
      rwa [← unglued.point_injective (h.trans hcb.symm)])
    refine hn ⟨⟨q t hgt, ⟨.inr (hcross t hgt), congrArg NodalMap.topologicalType hmap⟩, rfl⟩, ?_⟩
    rintro rfl
    exact hkt.ne' hk0
  · exact hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp h'.1)
  · exact hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp
      (h'.elim (fun h => h.1) fun h => h.1))

end AdditionalLemmas.Hyperbolic
