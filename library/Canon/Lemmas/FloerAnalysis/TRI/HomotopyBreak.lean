/-
Sequences of triangles along a path of families without limit.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BrokenConfigurations
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak

/-!
# The breaking along a path of families

Let a path of families over the triangle, continuous in the space of families and with the same
paths at the vertices, have no triangles in `w`-free classes of index below minus one.  For a
sequence of times with a limit and triangles of a `w`-free class of index zero at these times a
subsequence converges, or it breaks into a disc of index one at a vertex and a triangle of index
minus one at the limit time (Ozsváth and Szabó, proof of Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasIndexBound_of_mem_path`: the bound on the index.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_tendsto_or_breaking_path`: the alternative.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hpab : D.HasPositiveDiscs i j Jab) (hpbc : D.HasPositiveDiscs j l Jbc)
  (hpac : D.HasPositiveDiscs i l Jac)
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
  (hlow : ∀ τ p q m (c : D.TriClass (i := i) (j := j) (l := l) p q m),
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c).Nonempty → IsWFreeTriangle D.w c → ∀ ν : ℤ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν → -1 ≤ ν)

include hij hjl hil hH hlow

/-- A triangle of the path bounds the index of its class below by minus one. -/
theorem hasIndexBound_of_mem_path {τ : ℝ} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {c : D.TriClass x y v}
    (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) c).Nonempty) : D.HasIndexBound c (-1) := by
  obtain ⟨u, hu⟩ := id hne
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c
  exact ⟨fun o n hn => (Δ.multiplicity_nonneg_of_triangle (hH τ) hu
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem o)) hn).1,
    fun hfree => ⟨μ, hμ, hlow τ x y v c hne hfree μ hμ⟩⟩

include hab hbc hac hpab hpbc hpac in
/-- **Along a path a sequence breaks once.**  Times with a limit `s` and triangles of a `w`-free
class `k` of index zero at these times have a subsequence that converges in the pairs of `k`, or
one that is near a configuration of `k` at the time `s`, in the coordinates of its vertex. -/
theorem exists_subseq_tendsto_or_breaking_path (hadm : D.IsAdmissible) (hHc : Continuous H)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hfree : IsWFreeTriangle D.w k)
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
    (w : ℕ → pathModuli H k) {s : ℝ} (hs : Tendsto (fun n => (w n).1.1) atTop (𝓝 s)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 p)) ∨
    ∃ t : D.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) (-1)
        (fun _ _ _ c => ↥(pathModuli H c)) x y v,
      D.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) (-1)
          (fun _ _ _ c => ↥(pathModuli H c)) t = k ∧
        D.breakingPoint (fun _ _ _ _ a => a.1.1) t = s ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearVertex
            (fun r t' => D.breakingPoint (fun _ _ _ _ a => a.1.2) t
              (vertexReading (D.breakingVertex t) r t'))
            (fun r t' => D.breakingDisc t (GLUB.stripPointIn r t')) ε
            fun r t' => (w (φ n)).1.2 (vertexReading (D.breakingVertex t) r t') := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hJ : Tendsto (fun n => H (w n).1.1) atTop (𝓝 (H s)) := (hHc.tendsto s).comp hs
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_tendsto G hadm hij hjl hil hab hbc hac
    (fun n => hH (w n).1.1) (hH s) hJ x y v
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil
    (fun n => hH (w n).1.1) (hH s) hJ G (fun _ => hab) (fun _ => hbc) (fun _ => hac) hab hbc hac
    (u := fun n => (w n).1.2) (fun n => (w n).2) (fun _ => hfree) he
    (fun n => hA n k hfree _ (w n).2)
  have hB := fun {p q m} {c : D.TriClass p q m}
      (h : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) c).Nonempty) =>
    Δ.hasIndexBound_of_mem_path hij hjl hil hH hlow h
  have hu₀ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) k
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun n => (w n).2)
    (fun z hz => ((hH s).2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hab.1 hbc.1 hac.1 he h₁ h₂ h₃
    (fun b p q m c => D.HasIndexBound c ((b : ℤ) - 1))
    (fun p q m c h => by simpa using hB h)
    (fun b p p' q m d c hd hc => by
      simpa using Δ.hasIndexBound_spliceFirst hij hjl hil hab hpab hd hc)
    (fun b p q q' m d c hd hc => by
      simpa using Δ.hasIndexBound_spliceSecond hij hjl hil hbc hpbc hd hc)
    (fun b p q m m' d c hd hc => by
      simpa using Δ.hasIndexBound_spliceThird hij hjl hil hac hpac hd hc)
    (fun b hb => by
      obtain ⟨ν, hν, hle⟩ := hb.2 hfree
      obtain rfl : ν = 0 := hu₀.unique hν hk
      omega)
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, hne, hsp, hnear⟩
  · exact Or.inl ⟨⟨(s, U), hU⟩, φ, hφ,
      tendsto_subtype_rng.2 ((hs.comp hφ.tendsto_atTop).prodMk_nhds hlim)⟩
  · subst hsp
    obtain ⟨hd, hc⟩ := Δ.isWFree_of_spliceFirst hij hab hw' (hB ⟨U, hU⟩).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB ⟨U, hU⟩).2 hc
    obtain ⟨ρ, hρ1, hρ⟩ := hpab _ _ d w' hw'
      (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) hne) hd
    have hsum : ρ + ν = 0 := hu₀.unique (Polygon.isTriangleIndex_spliceFirst
      (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hρ hν) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : D.DiscPoints Jab x q := ⟨⟨d, hd, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨.inl (.inl ⟨q, O, ⟨⟨c, hc, hν, trivial⟩, ⟨(s, U), hU⟩⟩⟩), rfl, rfl, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (Duality.halfTurn w') (Duality.halfTurn (D.discRep O)) from
        Duality.isTranslate_halfTurn (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
          show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · subst hsp
    obtain ⟨hd, hc⟩ := Δ.isWFree_of_spliceSecond hjl hbc hw' (hB ⟨U, hU⟩).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB ⟨U, hU⟩).2 hc
    obtain ⟨ρ, hρ1, hρ⟩ := hpbc _ _ d w' hw'
      (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) hne) hd
    have hsum : ρ + ν = 0 := hu₀.unique (Polygon.isTriangleIndex_spliceSecond
      (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hρ hν) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : D.DiscPoints Jbc y q := ⟨⟨d, hd, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨.inl (.inr ⟨q, O, ⟨⟨c, hc, hν, trivial⟩, ⟨(s, U), hU⟩⟩⟩), rfl, rfl, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show IsTranslate (Duality.halfTurn w') (Duality.halfTurn (D.discRep O)) from
        Duality.isTranslate_halfTurn (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
          show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _))
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ← hτ, GLUB.translate_stripPointIn]
    exact hm
  · subst hsp
    obtain ⟨hd, hc⟩ := Δ.isWFree_of_spliceThird hil hac hw' (hB ⟨U, hU⟩).1 hfree
    obtain ⟨ν, hν, hν0⟩ := (hB ⟨U, hU⟩).2 hc
    obtain ⟨ρ, hρ1, hρ⟩ := hpac _ _ d w' hw'
      (exists_apply_ne_apply (Or.inl hw'.2.choose.1) hne) hd
    have hsum : ν + ρ = 0 := hu₀.unique (Polygon.isTriangleIndex_spliceThird
      (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) hν hρ) hk
    obtain rfl : ν = -1 := by omega
    obtain rfl : ρ = 1 := by omega
    let O : D.DiscPoints Jac q v := ⟨⟨d, hd, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨.inr ⟨q, ⟨⟨c, hc, hν, trivial⟩, ⟨(s, U), hU⟩⟩, O⟩, rfl, rfl, φ, hφ,
      fun ε hε => ?_⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
      (show D.discRep O ∈ {w'' | IsTranslate w' w''} from
        show D.discRep O ∈ (O.2 : Set _) from by rw [(D.discRep_spec O).2]; exact IsTranslate.refl _)
    filter_upwards [hnear τ ε hε] with m hm
    simp only [MultiDiagram.breakingVertex, MultiDiagram.breakingPoint, MultiDiagram.breakingDisc,
      ← hτ, GLUB.translate_stripPointIn]
    exact hm

end FloerAnalysis.MultiAnalyticData
