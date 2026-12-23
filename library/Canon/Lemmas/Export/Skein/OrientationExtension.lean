/-
An orientation of a surface minus finitely many points extends to the surface.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.TopManifold.PuncturedNeighbourhood

/-!
# Orientations across finitely many points

A point of a surface, inner or on the boundary, has arbitrarily small neighbourhoods which stay
preconnected without it.  Read in the chart at the point, an orientation of the rest is constant
on such a neighbourhood, so it extends to the point.

## Main results

* `Export.exists_nhds_isPreconnected_diff`: the neighbourhoods.
* `Export.exists_restrictOpens_eq_of_finite_compl`: the extension.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Every point of a surface has small neighbourhoods that stay preconnected without it. -/
theorem exists_nhds_isPreconnected_diff (p : S) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ N ⊆ W, N ∈ 𝓝 p ∧ IsPreconnected (N \ {p}) := by
  by_cases hp : (𝓡∂ 2).IsBoundaryPoint p
  · refine TopManifold.exists_nhds_isPreconnected_diff_singleton (n := 2)
      ⟨chartAt _ p, mem_chart_source _ p, ?_⟩ hW
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_extChartAt_source p)).1 hp
  · obtain ⟨N, hN, hpN, hNW, hN'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
      (I := 𝓡∂ 2) (by rw [← Module.finrank_eq_rank]; norm_num)
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hp) hW
    exact ⟨N, hNW, hN.mem_nhds hpN, hN'⟩

/-- The change of coordinates between two preferred charts, as a linear equivalence. -/
def coordEquiv {x p : S} (hx : x ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hx0 : x ∈ (extChartAt (𝓡∂ 2) p).source := by rwa [extChartAt_source]
  have hxx : x ∈ (extChartAt (𝓡∂ 2) x).source := mem_extChartAt_source x
  (ContinuousLinearEquiv.equivOfInverse (tangentCoordChange (𝓡∂ 2) x p x)
    (tangentCoordChange (𝓡∂ 2) p x x)
    (fun _ => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx))
    (fun _ => (tangentCoordChange_comp ⟨⟨hx0, hxx⟩, hx0⟩).trans
      (tangentCoordChange_self hx0))).toLinearEquiv

/-- **An orientation of a surface minus finitely many points extends to the surface.** -/
theorem exists_restrictOpens_eq_of_finite_compl [T2Space S] (U : TopologicalSpace.Opens S)
    (hU : (U : Set S)ᶜ.Finite) (o : Manifold.Orientation (𝓡∂ 2) U) :
    ∃ o' : Manifold.Orientation (𝓡∂ 2) S, o'.restrictOpens U = o := by
  classical
  set ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  set V := EuclideanSpace ℝ (Fin 2)
  have hW : ∀ p : S, (chartAt (EuclideanHalfSpace 2) p).source ∩ ((U : Set S)ᶜ \ {p})ᶜ ∈ 𝓝 p :=
    fun p => ((chartAt (EuclideanHalfSpace 2) p).open_source.inter
      ((hU.subset sdiff_subset).isClosed.isOpen_compl)).mem_nhds
      ⟨mem_chart_source _ p, fun h => h.2 rfl⟩
  choose N hNW hN hpre using fun p : S => exists_nhds_isPreconnected_diff p (hW p)
  -- the orientation near a point, read in the chart at the point
  let v : U → _root_.Orientation ℝ V ι := o.toFun
  let g : ∀ p : S, ∀ x : U, _root_.Orientation ℝ V ι := fun p x =>
    if hx : (x : S) ∈ (chartAt (EuclideanHalfSpace 2) p).source then
      _root_.Orientation.map ι (coordEquiv hx) (v x) else v x
  have hg : ∀ p : S, ∀ x : U, (x : S) ∈ (chartAt (EuclideanHalfSpace 2) p).source →
      ∀ᶠ y in 𝓝 x, g p y = g p x := fun p x hx => by
    have hsrc : ∀ᶠ y : U in 𝓝 x, (y : S) ∈ (chartAt (EuclideanHalfSpace 2) p).source ∧
        (y : S) ∈ (chartAt (EuclideanHalfSpace 2) (x : S)).source :=
      continuous_subtype_val.continuousAt.eventually
        (inter_mem ((chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds hx)
          ((chartAt (EuclideanHalfSpace 2) (x : S)).open_source.mem_nhds (mem_chart_source _ _)))
    have hc : ContinuousAt (fun y : U => tangentCoordChange (𝓡∂ 2) (x : S) p (y : S)) x := by
      refine ContinuousAt.comp (f := Subtype.val) ?_ continuous_subtype_val.continuousAt
      refine (continuousOn_tangentCoordChange (x : S) p).continuousAt (inter_mem ?_ ?_) <;>
        refine (isOpen_extChartAt_source _).mem_nhds ?_
      · exact mem_extChartAt_source _
      · rwa [extChartAt_source]
    have hcarry : ∀ᶠ y : U in 𝓝 x, Manifold.CarriesOrientation (v x) (g p x)
        (tangentCoordChange (𝓡∂ 2) (x : S) p (y : S)) := by
      refine hc.eventually (Manifold.CarriesOrientation.eventually ⟨coordEquiv hx, fun v => rfl,
        (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_⟩)
      simp only [g, dif_pos hx]
      rfl
    filter_upwards [hsrc, hcarry, o.locally_const x] with y ⟨hy, hy'⟩ hy'' ⟨A, hA, hAo⟩
    obtain ⟨B, hB, hBo⟩ := hy''
    rw [← hBo, Manifold.Orientation.reindex_finCongr_self]
    simp only [g, dif_pos hy]
    let A' : V ≃ₗ[ℝ] V := A
    rw [show v x = _root_.Orientation.map ι A' (v y) from hAo.symm]
    refine (congrArg (fun L => _root_.Orientation.map ι L (v y))
      (LinearEquiv.ext fun u => ?_ : coordEquiv hy = A'.trans B)).trans
      (Manifold.Orientation.map_trans_apply _ _ _)
    show tangentCoordChange (𝓡∂ 2) (y : S) p (y : S) u = B (A u)
    refine Eq.trans ?_ (hB _).symm
    refine Eq.trans ?_ (congrArg (tangentCoordChange (𝓡∂ 2) (x : S) p (y : S))
      ((hA u).trans (DFunLike.congr_fun (Manifold.tangentCoordChange_opens U y x) u))).symm
    exact (tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩, by rwa [extChartAt_source]⟩).symm
  -- it is constant on the chosen neighbourhood without the point
  have hconst : ∀ p : S, ∀ x y : U, (x : S) ∈ N p \ {p} → (y : S) ∈ N p \ {p} →
      g p x = g p y := fun p x y hx hy => by
    have hsub : N p \ {p} ⊆ range (Subtype.val : U → S) := fun z hz =>
      ⟨⟨z, by_contra fun h => (hNW p hz.1).2 ⟨h, hz.2⟩⟩, rfl⟩
    have hK : IsPreconnected (Subtype.val ⁻¹' (N p \ {p}) : Set U) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert hpre p
      exact Set.image_preimage_eq_of_subset hsub
    set O : Set U := Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 2) p).source
    have hopen : ∀ P : _root_.Orientation ℝ V ι → Prop, IsOpen {z ∈ O | P (g p z)} := fun P =>
      isOpen_iff_eventually.2 fun z hz => (((chartAt (EuclideanHalfSpace 2) p).open_source.preimage
        continuous_subtype_val).mem_nhds hz.1 |> eventually_iff.2).and (hg p z hz.1) |>.mono
          fun z' hz' => ⟨hz'.1, hz'.2.symm ▸ hz.2⟩
    refine (hK.subset_left_of_subset_union (hopen (· = g p y)) (hopen fun w => ¬ w = g p y) ?_
      (fun z hz => ?_) ⟨y, hy, (hNW p hy.1).1, rfl⟩ hx).2
    · exact disjoint_left.2 fun z h1 h2 => h2.2 h1.2
    · by_cases h : g p z = g p y
      exacts [.inl ⟨(hNW p hz.1).1, h⟩, .inr ⟨(hNW p hz.1).1, h⟩]
  -- the value at a point
  have hvalue : ∀ p : S, ∃ w : _root_.Orientation ℝ V ι,
      (∀ hp : p ∈ U, w = o.toFun ⟨p, hp⟩) ∧
        (p ∉ U → ∀ x : U, (x : S) ∈ N p \ {p} → g p x = w) := fun p => by
    by_cases hp : p ∈ U
    · exact ⟨o.toFun ⟨p, hp⟩, fun _ => rfl, fun h => absurd hp h⟩
    by_cases hne : ∃ x : U, (x : S) ∈ N p \ {p}
    · exact ⟨g p hne.choose, fun h => absurd h hp,
        fun _ x hx => hconst p x _ hx hne.choose_spec⟩
    · exact ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.reindex ℝ V
        (finCongr finrank_euclideanSpace_fin.symm), fun h => absurd h hp,
        fun _ x hx => absurd ⟨x, hx⟩ hne⟩
  choose w hwU hwp using hvalue
  refine ⟨⟨w, fun p => ?_⟩, Manifold.Orientation.ext fun x => hwU (x : S) x.2⟩
  by_cases hp : p ∈ U
  · have h := (U.2.isOpenMap_subtype_val).image_mem_nhds
      (Filter.inter_mem (o.locally_const ⟨p, hp⟩) univ_mem)
    filter_upwards [h] with q hq
    obtain ⟨y, ⟨⟨A, hA, hAo⟩, -⟩, rfl⟩ := hq
    refine ⟨A, fun v => (hA v).trans ?_, ?_⟩
    · rw [Manifold.tangentCoordChange_opens]
    · rw [hwU _ y.2, hwU p hp]
      exact hAo
  · filter_upwards [hN p] with q hq
    by_cases hqp : q = p
    · subst hqp
      exact ⟨LinearEquiv.refl ℝ V, fun u =>
          (tangentCoordChange_self (I := 𝓡∂ 2) (v := (u : V)) (mem_extChartAt_source q)).symm,
        Manifold.Orientation.map_refl_apply (V := V) _⟩
    · have hqU : q ∈ U := by_contra fun h => (hNW p hq).2 ⟨h, hqp⟩
      refine ⟨coordEquiv (hNW p hq).1, fun v => rfl, ?_⟩
      rw [hwU q hqU, ← hwp p hp ⟨q, hqU⟩ ⟨hq, hqp⟩]
      simp only [g, dif_pos (hNW p hq).1]
      rfl

end Export

end
