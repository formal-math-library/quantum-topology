/-
A vertex whose legs miss finitely many points.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# Replacements missing finitely many points

The vertex which replaces the part of a graph in a piece can be placed so that neither it nor its
legs meet given finitely many points, provided the old crossings with the frontier miss them.

## Main results

* `BordismPresentation.StringNets.exists_starPoint_avoid`: the place of the vertex.
* `BordismPresentation.StringNets.exists_starReplace_avoid`: the replaced graph.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- In a nonempty open set there is a point off finitely many lines. -/
theorem exists_mem_notMem_lines {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) {ι : Type*}
    (I : Set ι) (hI : I.Finite) (x u : ι → ℂ) (hu : ∀ i ∈ I, u i ≠ 0) :
    ∃ z ∈ O, ∀ i ∈ I, ∀ s : ℝ, z ≠ x i + s • u i := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨a, ha⟩ := (hI.image fun i => (u i).im / (u i).re).exists_notMem
  set d : ℂ := ⟨1, a⟩ with hd
  have hda : ∀ i ∈ I, (u i).im - a * (u i).re ≠ 0 := fun i hi e => by
    by_cases h0 : (u i).re = 0
    · exact hu i hi (Complex.ext h0 (by simpa [h0] using e))
    · exact ha ⟨i, hi, by field_simp; linarith⟩
  -- on the line through `z₀` in the direction `d` each given line leaves out one time
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, z₀ + t • d ∈ O ∧ ∀ i ∈ I, ∀ s : ℝ, z₀ + t • d ≠ x i + s • u i := by
    refine (((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z₀
      (by simp)).eventually (hO.mem_nhds hz₀)).filter_mono nhdsWithin_le_nhds |>.and
        ((eventually_all_finite hI).2 fun i hi => ?_)
    set t₀ := ((z₀ - x i).im * (u i).re - (z₀ - x i).re * (u i).im) /
      ((u i).im - a * (u i).re) with ht₀
    have : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ t₀ := by
      rcases eq_or_ne t₀ 0 with e | e
      · exact eventually_mem_nhdsWithin.mono fun t ht => e.symm ▸ ht
      · exact (eventually_ne_nhds e.symm).filter_mono nhdsWithin_le_nhds
    refine this.mono fun t ht s e => ht ?_
    have e₁ := congrArg Complex.re e
    have e₂ := congrArg Complex.im e
    simp [hd] at e₁ e₂
    rw [ht₀, eq_div_iff (hda i hi), Complex.sub_re, Complex.sub_im]
    linear_combination (u i).im * e₁ - (u i).re * e₂
  obtain ⟨t, ht, ht'⟩ := hev.exists
  exact ⟨_, ht, ht'⟩

/-- **A place for a vertex**: off given finitely many points, with straight legs to given points
that miss them too. -/
theorem exists_starPoint_avoid {Q : Set ℂ} (hne : (interior Q).Nonempty) {F q : Set ℂ}
    (hF : F.Finite) (hq : q.Finite) (hqF : Disjoint q F) :
    ∃ z ∈ interior Q, z ∉ F ∧ ∀ x ∈ q, Disjoint (segment ℝ z x) F := by
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w₀ hw₀
  obtain ⟨z, ⟨hz, hzF⟩, hlines⟩ := exists_mem_notMem_lines
    (O := interior Q \ F) (isOpen_interior.sdiff hF.isClosed)
    ((((infinite_of_mem_nhds w₀ (isOpen_interior.mem_nhds hw₀)).sdiff hF)).nonempty)
    (q ×ˢ F) (hq.prod hF) Prod.fst (fun p => p.2 - p.1)
    (fun p hp => sub_ne_zero.2 fun e => disjoint_left.1 hqF hp.1 (e ▸ hp.2))
  refine ⟨z, hz, hzF, fun x hx => disjoint_left.2 fun w hw hwF => ?_⟩
  rw [segment_eq_image'] at hw
  obtain ⟨t, -, rfl⟩ := hw
  have ht : 1 - t ≠ 0 := fun e =>
    disjoint_left.1 hqF hx (by simpa [(sub_eq_zero.1 e).symm] using hwF)
  refine hlines (x, z + t • (x - z)) ⟨hx, hwF⟩ (1 - t)⁻¹ ?_
  rw [show z + t • (x - z) - x = (1 - t) • (z - x) by module, smul_smul, inv_mul_cancel₀ ht,
    one_smul, add_sub_cancel]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {L : List (Leg C)}

/-- **Star replacement missing finitely many points.** -/
theorem exists_starReplace_avoid (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) {P : Set S}
    (hP : P.Finite) (hPL : ∀ x ∈ L, h x.point ∉ P) (c' : 𝟙_ C ⟶ legsObj L) :
    ∃ (G' : ColouredGraph C σ U) (v : Fin G'.numVertices) (z : ℂ),
      G.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
        HasValue G'.toGraphData h unitSquare L c' ∧
        G'.IsStar h unitSquare v z (L.map Leg.point) ∧
        Disjoint (G'.support ∩ h '' unitSquare) P := by
  obtain ⟨z, hz, hzF, hseg⟩ := exists_starPoint_avoid (Q := unitSquare)
    (F := unitSquare ∩ h ⁻¹' P) ⟨_, squareCentre_mem_interior⟩
    (Finite.of_finite_image (hP.subset (by rintro _ ⟨w, hw, rfl⟩; exact hw.2))
      (hd.injOn.mono inter_subset_left))
    (L.map Leg.point).finite_toSet (disjoint_left.2 fun x hx hxF => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hPL a ha hxF.2)
  obtain ⟨G', v, ha, hv', hs⟩ := exists_starReplace G hd hv (interior_unitSquare ▸ hz) c'
  refine ⟨G', v, z, ha, hv', hs, disjoint_left.2 ?_⟩
  obtain ⟨hm, hfr, -, hvz, -, huniq, hedge⟩ := hs
  rintro y ⟨hy | hy, hyQ⟩ hyP
  · obtain ⟨w, rfl⟩ := hy
    rw [huniq w hyQ, hvz] at hyP
    exact hzF ⟨interior_subset hm, hyP⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, w, hw, hwe⟩ := hedge e t ht hyQ
    exact disjoint_left.1 (hseg x hx) hw
      ⟨isPiece_unitSquare.segment_subset hm (hfr x hx) hw, by simpa [hwe] using hyP⟩

end BordismPresentation.StringNets
