/-
Every admissible diagram has band models about its upper circles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness

/-!
# Small translates of the upper circles

An admissible diagram has a finite witness, and bands round its upper circles that avoid it and
the basepoints.  In sheared bands some graph of a quarter of the sine crosses the lower circles
transversally, so band models with cores on the upper circles exist for every small third wave.

## Main results

* `FloerAnalysis.Link.exists_bandModel_upper`: the models.
-/

open Set Function Manifold3 HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}

/-- **Band models about the upper circles** of an admissible diagram. -/
theorem exists_bandModel_upper (hD : D.IsAdmissible) :
    ∃ (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ),
      0 < r ∧ 0 < η₀ ∧ Real.sin φ ≠ 0 ∧
      (∀ i, range (bandCurve G 0 i) = range (D.upper i)) ∧
      ∀ η ∈ Ioo 0 η₀, IsBandModel D ((∅ : Finset D.Surface) : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] := by
  obtain ⟨Q, hQ, hwit⟩ := exists_isCircleWitness hD
  set K : Set D.Surface := range D.w ∪ ((∅ : Finset D.Surface) : Set D.Surface) ∪ Q with hKdef
  have hK : IsClosed K :=
    (((finite_range D.w).union (Finset.finite_toSet _)).union hQ).isClosed
  have hbQ : range D.w ∪ Q ⊆ K := union_subset
    (subset_union_left.trans subset_union_left) subset_union_right
  have hdisj : Disjoint K (circleSet D.upper) := by
    have := hwit.1.mono_right (subset_union_right (s := circleSet D.lower))
    simpa [hKdef] using this
  set γ : Fin D.d → ℝ → D.Surface := fun i => D.upper i ∘ Circle.exp
  have hγ : IsCircleSystem K γ := isCircleSystem_comp_exp D.upper_isSmoothEmbedding
    D.upper_disjoint fun i =>
      (hdisj.mono_right (subset_iUnion (fun j => range (D.upper j)) i)).symm
  set α : Fin D.d → ℝ → D.Surface := fun i => D.lower i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp D.lower_isSmoothEmbedding
    D.lower_disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Fin D.d → Circle → D.Surface) i, range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  have htr : IsTransverse α γ :=
    isTransverse_comp_exp D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding D.crosses
  obtain ⟨G₀, hG₀, hG00, hG₀K, hG₀d⟩ := exists_isBand hγ.contMDiff hγ.periodic
    hγ.velocity_ne_zero hγ.injective hγ.disjoint hK fun i =>
      disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hγ.notMem i θ
  obtain ⟨H, hs, -⟩ := IsBandFamily.exists_steps ⟨hG₀, hG₀d, hG₀K⟩
    (show (0 : ℝ) < 1 / 4 by norm_num) (fun j => hα.contMDiff j)
    (fun i => isSmallGraph_core (by norm_num) fun θ => (hG00 i θ).symm)
    (fun i => isSmallGraph_core (by norm_num) fun θ => (hG00 i θ).symm) htr htr
  obtain ⟨G, hG, hG0, hG1, hGα⟩ := hs.exists_bands
  have hγu : (fun i => Manifold.circleDescent (γ i)) = D.upper := funext fun i =>
    Manifold.circleDescent_comp_exp (D.upper i)
  have hup : IsDiagramFamily D (fun i => Manifold.circleDescent (γ i)) := by
    rw [hγu]
    exact isDiagramFamily_upper D
  have hH : IsDiagramFamily D fun i => Manifold.circleDescent (H i) :=
    hup.move hK (subset_union_left.trans subset_union_left)
      (hs.isSmoothCircleIsotopy (by norm_num))
      (fun i => hs.system_right.isSmoothEmbedding_circleDescent i) fun i j hij => by
        simpa only [Manifold.range_circleDescent (hs.system_right.periodic _)] using
          hs.system_right.disjoint hij
  have hHx : CurveFamily.Crosses D.lower fun i => Manifold.circleDescent (H i) := by
    intro i j s u hsu
    have := hs.transverse_right.velocity_circleDescent hα hs.system_right i j s u
      (by simpa [α, Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, Manifold.circleDescent_comp_exp] using this
  have h0 : ∀ i, range (D.upper i) = range fun t => G i (t, 0) := fun i =>
    (hexp D.upper i).symm.trans (hG0 i)
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel (isDiagramFamily_upper D) hH D.crosses hHx hQ
    hwit hG h0 (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
    (fun i => (Manifold.range_circleDescent (hs.system_right.periodic i)).trans (hG1 i))
    fun i t ht hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      obtain ⟨σ, hσ⟩ := (hexp D.lower j).ge hj
      exact hGα i j σ t ht hσ
  exact ⟨Q, G, 1 / 4, φ, η₀, by norm_num, hη₀, hφ,
    fun i => (hG.range_bandCurve_zero i).trans (h0 i).symm, hb⟩

end FloerAnalysis.Link
