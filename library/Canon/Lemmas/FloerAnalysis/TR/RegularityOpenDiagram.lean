/-
Regularity persists in the pieces of the discs of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiagramPieces
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpen
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# Regularity is open on a pointed diagram

Along converging paths and converging discs of the pieces the generators are eventually those of
the limit, the sections in a chart family of the limit converge, and so does the linearisation.
So, the linearisations being Fredholm, discs near a regular one are regular.

## Main results

* `FloerAnalysis.TR.eventually_isDisc_of_tendsto`: the generators are eventually constant.
* `FloerAnalysis.TR.isRegularityOpen_diagramPiece`, `FloerAnalysis.TR.hasOpenRegularity`:
  regularity persists.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {D : PointedDiagram} {A : AnalyticData D} {ι : Type*} {l : Filter ι}

/-- Discs converging to a disc from `x` to `y` eventually go from `x` to `y`: there are only
finitely many generators. -/
theorem eventually_isDisc_of_tendsto {J : ι → A.PathsOf} {J₀ : A.PathsOf} {x y : D.Generator}
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ i, ∃ x y : D.Generator, IsDisc A (J i) x y (u i)) (h₀ : IsDisc A J₀ x y u₀)
    (hlim : Tendsto u l (𝓝 u₀)) : ∀ᶠ i in l, IsDisc A (J i) x y (u i) := by
  obtain ⟨N, e, T⟩ := A.toNearlySymmetricData.exists_isStripTarget
  have hfin : (lowerTorus D ∩ upperTorus D).Finite := inter_comm (upperTorus D) _ ▸ T.finite_inter
  have key : ∀ (z : D.Generator) (w : closedBall (0 : ℂ) 1), u₀ w = z.1 →
      (∀ i, ∃ z' : D.Generator, u i w = z'.1) → ∀ᶠ i in l, u i w = z.1 := by
    intro z w hz hw
    have ht : Tendsto (fun i => u i w) l (𝓝 z.1) :=
      hz ▸ ((ContinuousEvalConst.continuous_eval_const w).tendsto u₀).comp hlim
    filter_upwards [ht.eventually ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (show z.1 ∈ ((lowerTorus D ∩ upperTorus D) \ {z.1})ᶜ from fun h => h.2 rfl))] with i hi
    obtain ⟨z', hz'⟩ := hw i
    rw [hz'] at hi ⊢
    by_contra hne
    exact hi ⟨z'.2, hne⟩
  choose a b hab using hu
  filter_upwards [key x ⟨-Complex.I, by simp⟩ (h₀.1.1 _ rfl) fun i => ⟨a i, (hab i).1.1 _ rfl⟩,
    key y ⟨Complex.I, by simp⟩ (h₀.1.2.1 _ rfl) fun i => ⟨b i, (hab i).1.2.1 _ rfl⟩] with i hx hy
  obtain rfl : a i = x := Subtype.ext (((hab i).1.1 _ rfl).symm.trans hx)
  obtain rfl : b i = y := Subtype.ext (((hab i).1.2.1 _ rfl).symm.trans hy)
  exact hab i

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regularity persists near a regular disc**, along converging paths. -/
theorem eventually_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p)
    (hends : ∀ (J : A.PathsOf) (x y : D.Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), IsDisc A J x y v →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧ HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    {J : ι → A.PathsOf} {J₀ : A.PathsOf} (hJ : Tendsto J l (𝓝 J₀)) {x y : D.Generator}
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ᶠ i in l, IsDisc A (J i) x y (u i)) (h₀ : IsDisc A J₀ x y u₀)
    (hlim : Tendsto u l (𝓝 u₀))
    (hreg : IsRegularDisc p J₀.1 (lowerTorus D) (upperTorus D) x.1 y.1 u₀) :
    ∀ᶠ i in l, IsRegularDisc p (J i).1 (lowerTorus D) (upperTorus D) x.1 y.1 (u i) := by
  classical
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ₀, hξ₀, -, hsurj⟩ := hreg
  have hex : ∀ᶠ i in l, ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ (u i) := by
    filter_upwards [(hJ.prodMk_nhds hlim).eventually
      (eventually_exists_section_mem hΦ hp hp' hindex h₀ hξ₀ (fun J' v hv => hends J' x y v hv)
        univ_mem), hu] with i hi hd
    exact (hi hd).1
  set ξ : ι → StripSections D.d p := fun i =>
    if h : ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ (u i) then h.choose else ξ₀
  have hξ : ∀ᶠ i in l, IsSectionOf Φ ρ (ξ i) (u i) := hex.mono fun i h => by
    simp only [ξ, dif_pos h]
    exact h.choose_spec
  have ht := tendsto_section_of_tendsto_disc hΦ hp hp' hindex h₀ hξ₀ hJ hlim hu hξ
  have hsc := fun J' : A.PathsOf => isStripCoeff_const hΦ (EuclideanSpace ℝ (Fin 0)) J'
  obtain ⟨hfred, -⟩ := hindex J₀ x y u₀ h₀ Φ Ψ V W ρ R hΦ ξ₀ hξ₀
  filter_upwards [hu, hξ, eventually_surjective_linearisation (J := fun i => (J i).1) hp hp' hΦ
    (fun i => (J i).2.1) J₀.2.1 (fun i => hsc (J i)) (hsc J₀)
    ((continuous_subtype_val.tendsto J₀).comp hJ) hξ₀.1 ht hfred hsurj] with i hd hs hsurj'
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ i, hs,
    IsDisc.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J i) hΦ hd hs, hsurj'⟩

/-- **Regularity is open on every piece.** -/
theorem isRegularityOpen_diagramPiece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p)
    (hends : ∀ (J : A.PathsOf) (x y : D.Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), IsDisc A J x y v →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧ HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (e : SymmetricProductSpace D.Surface D.d → W) (k : ℕ) :
    IsRegularityOpen (diagramPiece A e k) (IsRegularPieceDisc A p) := by
  rintro J J₀ hJ u u₀ hu - hlim ⟨x, y, h₀, hreg⟩
  have hd := eventually_isDisc_of_tendsto (fun n => exists_isDisc_of_mem_diagramPiece (hu n)) h₀
    hlim
  filter_upwards [hd, eventually_isRegularDisc hp hp' hindex hends hJ hd h₀ hlim hreg] with n h₁ h₂
  exact ⟨x, y, h₁, h₂⟩

/-- Regularity is open in the pieces of a diagram whose discs are smooth and have linearisations
of the index. -/
theorem hasOpenRegularity (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p)
    (hsmooth : HasSmoothDiscs A) : HasOpenRegularity A p :=
  fun e _ k => isRegularityOpen_diagramPiece hp hp' hindex (fun J x y => hsmooth x y J) e k

end FloerAnalysis.TR
