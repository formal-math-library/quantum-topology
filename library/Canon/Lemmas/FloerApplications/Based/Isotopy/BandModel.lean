/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Waves in bands, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ISO.BandModel`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {D : BasedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v : Fin 3 → ℝ × ℝ}

/-- Three waves `v` in the bands `G` round circles whose witness with the lower circles is `Q`:
the coefficients are small and in general position, and each graph crosses the lower circles,
off the other two. -/
structure IsBandModel (D : BasedDiagram) (z Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (v : Fin 3 → ℝ × ℝ) : Prop where
  /-- The bands avoid the marked points and the witness. -/
  bands : IsBandFamily (range D.w ∪ z ∪ Q) G
  /-- The witness is finite. -/
  finite : Q.Finite
  /-- The waves stay in the strip. -/
  small : ∀ l, |(v l).1| + |(v l).2| < 1
  /-- The three coefficient vectors are not on a line. -/
  independent : (v 1 - v 0).1 * (v 2 - v 0).2 - (v 1 - v 0).2 * (v 2 - v 0).1 ≠ 0
  /-- Each graph crosses the lower circles. -/
  crosses : ∀ l, CurveFamily.Crosses D.lower (bandCurve G (v l))
  /-- No lower circle passes through a common point of two graphs. -/
  no_triple : ∀ l l', l ≠ l' →
    circleSet D.lower ∩ circleSet (bandCurve G (v l)) ∩ circleSet (bandCurve G (v l')) = ∅
  /-- The cores can be circles of a diagram. -/
  core : IsDiagramFamily D (bandCurve G 0)
  /-- The witness works for the lower circles and the cores. -/
  witness : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0)

namespace IsBandModel

variable (h : IsBandModel D z Q G v)
include h

/-- Three distinct waves are in general position in any order. -/
theorem det_ne_zero {l l' l'' : Fin 3} (h1 : l ≠ l') (h2 : l' ≠ l'') (h3 : l ≠ l'') :
    (v l - v l'').1 * (v l' - v l'').2 - (v l - v l'').2 * (v l' - v l'').1 ≠ 0 := by
  have hi := h.independent
  simp only [Prod.fst_sub, Prod.snd_sub, ne_eq] at hi ⊢
  intro h0
  apply hi
  fin_cases l <;> fin_cases l' <;> fin_cases l'' <;> simp at h1 h2 h3 h0 <;>
    linarith

/-- Two of the waves differ. -/
theorem wave_ne {l l' : Fin 3} (hl : l ≠ l') : v l ≠ v l' := fun e => by
  obtain ⟨l'', h2, h3⟩ : ∃ l'', l' ≠ l'' ∧ l ≠ l'' := by
    fin_cases l <;> fin_cases l' <;> simp at hl <;> decide
  exact h.det_ne_zero hl h2 h3 (by rw [e]; ring)

/-- The graphs are isotopic to the cores off the marked points and the witness. -/
theorem isotopy (l : Fin 3) : IsSmoothCircleIsotopy (range D.w ∪ z ∪ Q) (bandCurve G 0)
    (bandCurve G (v l)) :=
  h.bands.isSmoothCircleIsotopy_bandCurve (by simp) (h.small l)

/-- Each family of graphs can be the circles of a diagram. -/
theorem isDiagramFamily (l : Fin 3) : IsDiagramFamily D (bandCurve G (v l)) := by
  have hs := h.bands.isCircleSystem_waveGraph (h.small l)
  refine h.core.move (finite_range D.w).isClosed subset_rfl (isSmoothCircleIsotopy_mono
    (h.isotopy l) (subset_union_left.trans subset_union_left))
    hs.isSmoothEmbedding_circleDescent fun i j hij => ?_
  simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

/-- The witness works for the lower circles and each family of graphs. -/
theorem isCircleWitness (l : Fin 3) :
    IsCircleWitness (range D.w) Q D.lower (bandCurve G (v l)) :=
  h.witness.move ((finite_range D.w).union h.finite).isClosed subset_rfl
    (isSmoothCircleIsotopy_mono (h.isotopy l)
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right))

/-- Two families of graphs cross. -/
theorem crosses_graphs {l l' : Fin 3} (hl : l ≠ l') :
    CurveFamily.Crosses (bandCurve G (v l)) (bandCurve G (v l')) := fun i j s t hst =>
  (h.bands.isTransverse_waveGraph (h.small l) (h.small l') (h.wave_ne hl)).velocity_circleDescent
    (h.bands.isCircleSystem_waveGraph (h.small l)) (h.bands.isCircleSystem_waveGraph (h.small l'))
    i j s t hst

/-- No point is on three of the graphs. -/
theorem no_triple_graphs {l l' l'' : Fin 3} (h1 : l ≠ l') (h2 : l' ≠ l'') (h3 : l ≠ l'') :
    circleSet (bandCurve G (v l)) ∩ circleSet (bandCurve G (v l')) ∩
      circleSet (bandCurve G (v l'')) = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => h.det_ne_zero h1 h2 h3 ?_
  simp only [circleSet, mem_iUnion, h.bands.range_bandCurve, mem_range] at hx hx' hx''
  obtain ⟨i, s, rfl⟩ := hx
  obtain ⟨j, t, ht⟩ := hx'
  obtain ⟨k, u, hu⟩ := hx''
  obtain ⟨-, -, e1⟩ := h.bands.exists_eq_of_mem (h.small l'') (h.small l) hu
  obtain ⟨-, ⟨m, rfl⟩, e2⟩ := h.bands.exists_eq_of_mem (h.small l'') (h.small l') (hu.trans ht.symm)
  obtain ⟨-, ⟨m', hm'⟩, -⟩ := h.bands.exists_eq_of_mem (h.small l') (h.small l) ht
  rw [hm', (periodic_wave _).int_mul m'] at e2
  refine det_eq_zero_of_wave_eq_zero (t := s) ?_ ?_
  · rw [wave_sub] at e1 ⊢
    linarith
  · rw [wave_sub] at e2 ⊢
    linarith

end IsBandModel

/-- **The quadruple of a band model**: the lower circles and the three families of graphs. -/
abbrev bandQuadruple (h : IsBandModel D z Q G v) : MultiDiagram 4 where
  two_le := by norm_num
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := Fin.cases D.lower fun l => bandCurve G (v l)
  w := D.w
  curve_isSmoothEmbedding i m := by
    cases i using Fin.cases with
    | zero => exact D.lower_isSmoothEmbedding m
    | succ l => exact (h.isDiagramFamily l).isSmoothEmbedding m
  curve_disjoint i := by
    cases i using Fin.cases with
    | zero => exact D.lower_disjoint
    | succ l => exact (h.isDiagramFamily l).disjoint
  transverse i j hij := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l' => exact h.crosses l'
    | succ l =>
      cases j using Fin.cases with
      | zero => exact crosses_swap (h.crosses l)
      | succ l' => exact h.crosses_graphs (fun e => hij (congrArg Fin.succ e))
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => ?_
    have hm : ∀ {c : Fin D.d → Circle → D.Surface} {r : Fin D.d}, x ∈ range (c r) →
        x ∈ circleSet c := fun hr => mem_iUnion.2 ⟨_, hr⟩
    replace hx := hm hx
    replace hx' := hm hx'
    replace hx'' := hm hx''
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hij rfl
      | succ a =>
        cases l using Fin.cases with
        | zero => exact hil rfl
        | succ b =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hjl (congrArg Fin.succ e)) x ⟨⟨hx, hx'⟩, hx''⟩
    | succ a =>
      cases j using Fin.cases with
      | zero =>
        cases l using Fin.cases with
        | zero => exact hjl rfl
        | succ b =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hil (congrArg Fin.succ e)) x ⟨⟨hx', hx⟩, hx''⟩
      | succ b =>
        cases l using Fin.cases with
        | zero =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hij (congrArg Fin.succ e)) x ⟨⟨hx'', hx⟩, hx'⟩
        | succ c =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple_graphs (fun e => hij (congrArg Fin.succ e))
              (fun e => hjl (congrArg Fin.succ e)) fun e => hil (congrArg Fin.succ e)) x
            ⟨⟨hx, hx'⟩, hx''⟩
  w_injective := D.w_injective
  w_notMem m i := by
    cases i using Fin.cases with
    | zero => exact fun hm => D.w_notMem m (Or.inl hm)
    | succ l => exact (h.isDiagramFamily l).w_notMem m
  component i := by
    cases i using Fin.cases with
    | zero => exact D.lower_component
    | succ l => exact (h.isDiagramFamily l).component

/-- A diagram family is one when given by other smooth circles with the same point sets. -/
theorem IsDiagramFamily.of_range_eq {c b : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (h : ∀ i, range (b i) = range (c i)) : IsDiagramFamily D b := by
  have hu : circleSet b = circleSet c := iUnion_congr h
  refine ⟨hb, fun i j hij => ?_, fun k => by rw [hu]; exact hc.w_notMem k, fun p hp => ?_⟩
  · show Disjoint (range (b i)) (range (b j))
    rw [h, h]; exact hc.disjoint hij
  · rw [hu] at hp ⊢
    exact hc.component p hp

/-- The top generator of two of the waves of a band quadruple. -/
def bandTop (h : IsBandModel D z Q G v) (l l' : Fin 3) :
    (bandQuadruple h).Generator l.succ l'.succ :=
  ⟨SymmetricProductSpace.mk (topPoint G (v l) (v l')),
    ⟨_, fun k => (topPoint_mem h.bands (v l) (v l') k).1, rfl⟩,
    ⟨_, fun k => (topPoint_mem h.bands (v l) (v l') k).2, rfl⟩⟩

end FarFloer.Based.Isotopy

end
