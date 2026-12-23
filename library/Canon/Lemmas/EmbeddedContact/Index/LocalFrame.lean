/-
Local frames of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder

/-!
# Local frames of the contact planes

## Main results

* `EmbeddedContact.exists_localFrame`: near every point the contact planes have a section without
  zeros.
* `EmbeddedContact.hasSectionOrder_zeroSign`: the order of a section at a transverse zero.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Local frames**: a section of the contact planes which is smooth near a point, without a zero
there. -/
theorem exists_localFrame (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (y : M) :
    ∃ φ : (x : M) → TangentSpace (𝓡 3) x, (∀ x, α x (fun _ => φ x) = 0) ∧ φ y ≠ 0 ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, φ x⟩ : TangentBundle (𝓡 3) M))
        (chartAt (EuclideanSpace ℝ (Fin 3)) y).source := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1
    (A.toLinearMap.ker_ne_bot_of_finrank_lt (by rw [h.finrank_eq]; simp))
  let φ (x : M) : EuclideanSpace ℝ (Fin 3) := J x (tangentCoordChange (𝓡 3) y x x v)
  refine ⟨φ, fun x => hJ.2.2.1 x _, fun h0 => hv0 ?_, ?_⟩
  · have h1 : tangentCoordChange (𝓡 3) y y y v = v :=
      tangentCoordChange_self (mem_extChartAt_source y)
    have h2 : J y v = 0 := (congrArg (J y) h1).symm.trans h0
    exact neg_eq_zero.1 ((h.structure_structure v hv).symm.trans
      ((congrArg (J y) h2).trans (map_zero _)))
  · refine ((trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3))
      y).contMDiffOn_section_iff (chartAt _ y).open_source subset_rfl).2 ?_
    have h1 := (hJ.1 y).clm_apply (contDiffOn_const (c := v))
    refine (h1.contMDiffOn.comp (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := y))
      fun x hx => (extChartAt (𝓡 3) y).map_source (by rwa [extChartAt_source])).congr fun x hx => ?_
    have h2 : (extChartAt (𝓡 3) y).symm (extChartAt (𝓡 3) y x) = x :=
      (extChartAt (𝓡 3) y).left_inv (by rwa [extChartAt_source])
    exact (congrArg (fun x => tangentCoordChange (𝓡 3) x y x
      (J x (tangentCoordChange (𝓡 3) y x x v))) h2).symm

/-- The order of a section at a transverse zero is its sign. -/
theorem hasSectionOrder_zeroSign {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f : D → M}
    {s : D → EuclideanSpace ℝ (Fin 3)} {z : D} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hs : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z')
    (h0 : s z = 0) (hz : zeroSign α f s z ≠ 0) :
    HasSectionOrder α J f s z (zeroSign α f s z) := by
  obtain ⟨φ, hφk, hφ0, hφ⟩ := exists_localFrame hα hJ (f z)
  have hopen := (chartAt (EuclideanSpace ℝ (Fin 3)) (f z)).open_source
  have hsrc := mem_chart_source (EuclideanSpace ℝ (Fin 3)) (f z)
  have hf : ∀ᶠ z' in 𝓝 z, ContinuousAt f z' :=
    hs.mono fun z' h => ((FiberBundle.continuousAt_totalSpace _ _).1 h.continuousAt).1
  refine ⟨φ, fun y hy => ⟨hφk y, hy ▸ hφ0⟩, .of_forall hφk,
    hφ.contMDiffAt (hopen.mem_nhds hsrc), ?_⟩
  refine (hasOrder_zeroSign hα hJ (w := fun z => φ (f z)) ?_ hφ0 hs h0 hz).congr
    (.of_forall fun ζ => frameCoord_eq ..)
  filter_upwards [hf, hf.self_of_nhds (hopen.mem_nhds hsrc)] with z' hz' h
  exact ⟨(hφ.contMDiffAt (hopen.mem_nhds h)).continuousAt.comp (f := f) hz', hφk _⟩

/-- A transverse zero is isolated. -/
theorem eventually_ne_zero_of_zeroSign_ne_zero {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {f : D → M} {s : D → EuclideanSpace ℝ (Fin 3)} {z : D} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hs : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z')
    (h0 : s z = 0) (hz : zeroSign α f s z ≠ 0) : ∀ᶠ z' in 𝓝[≠] z, s z' ≠ 0 := by
  obtain ⟨φ, -, -, -, h⟩ := hasSectionOrder_zeroSign hα hJ hs h0 hz
  set e := chartAt ℂ z
  filter_upwards [(tendsto_chartAt z).eventually h.eventually_ne_zero,
    nhdsWithin_le_nhds (e.open_source.mem_nhds (mem_chart_source ℂ z))] with z' h2 hz' h3
  rw [e.left_inv hz', h3, frameCoord_eq] at h2
  exact h2 (map_zero _)

end EmbeddedContact
