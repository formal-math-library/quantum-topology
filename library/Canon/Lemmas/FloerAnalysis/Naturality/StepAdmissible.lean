/-
The pairs of families of an admissible triple, and the two diagrams of a triangle step.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr

/-!
# The diagrams of a triangle step

The triple of a triangle step is admissible for a `Spin^c` structure on its four-manifold.  So are
its pairs of families for the restrictions of this structure: the two diagrams of the step, and the
pair of equivalent families, where the restriction is torsion.

## Main results

* `FloerAnalysis.IsTriangleAdmissibleFor.isAdmissible_pair`,
  `FloerAnalysis.IsTriangleAdmissibleFor.isAdmissibleDiagram_pair`: the pairs of families.
* `FloerAnalysis.UpperTriangleStep.isAdmissibleFor`: for a change of the upper circles.
* `FloerAnalysis.LowerTriangleStep.isAdmissibleFor`: for a change of the lower circles.
-/

open scoped Manifold ContDiff
open Set Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {c' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface} {e : D.Surface ≃ₜ D'.Surface} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}

/-- Families with the same images on two surfaces that agree in the manifold have the same images
there. -/
theorem range_inclusion_comp_eq (he : D'.inclusion ∘ e = D.inclusion)
    (h : (range fun i => range (e ∘ c i)) = range (range ∘ c')) :
    (range fun i => range (D.inclusion ∘ c i)) = range fun i => range (D'.inclusion ∘ c' i) := by
  have := congrArg (image (image D'.inclusion)) h
  rw [← range_comp, ← range_comp] at this
  simpa only [Function.comp_def, ← range_comp, ← he] using this

/-- Admissibility of two families on one of the surfaces is that of the diagram of the same circles
on the other. -/
theorem isAdmissibleFor_of_range_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hB : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody)
    (he : D'.inclusion ∘ e = D.inclusion ∧ e D.basepoint = D'.basepoint)
    (hl : (range fun i => range (e ∘ a i)) = range (range ∘ D'.lower))
    (hu : (range fun i => range (e ∘ b i)) = range (range ∘ D'.upper))
    (h : ((-1 : ℤ) ∈ f.levels → IsStronglyAdmissible X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ a i) (fun i => D.inclusion ∘ b i) (D.inclusion D.basepoint) s) ∧
      ((-1 : ℤ) ∉ f.levels → IsWeaklyAdmissible X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ a i) (fun i => D.inclusion ∘ b i) (D.inclusion D.basepoint) s)) :
    D'.IsAdmissibleFor f s := by
  have hD' := D'.isDiagram.isPointed
  have hι := D.isDiagram.complexStructure.isEmbedding
  have := hι.t2Space
  have hemb : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}, IsCurveFamily c → ∀ i,
      IsEmbedding (D.inclusion ∘ c i) := fun hc i =>
    hι.comp ((hc.continuous i).isClosedEmbedding (hc.injective i)).isEmbedding
  have hdis : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}, IsCurveFamily c →
      Pairwise fun i j => Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j)) :=
    fun {c} hc i j hij => by
      simp only [range_comp D.inclusion]
      exact disjoint_image_of_injective hι.injective (hc.disjoint hij)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles (hdis ha) hD'.lower_disjoint
    (range_inclusion_comp_eq he.1 hl).symm
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_circles (hdis hb) hD'.upper_disjoint
    (range_inclusion_comp_eq he.1 hu).symm
  have hz : D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
    rw [← he.2, ← he.1, Function.comp_apply]
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [hB.1, hB.2, hz]
  exact ⟨fun hf => (h.1 hf).congr_range (hemb ha) hD'.lower_isEmbedding (hemb hb)
      hD'.upper_isEmbedding hτ hρ,
    fun hf => (h.2 hf).congr_range (hemb ha) hD'.lower_isEmbedding (hemb hb)
      hD'.upper_isEmbedding hτ hρ⟩

/-- **A pair of families of an admissible triple is admissible** for the restriction of the
structure.  Here `a'`, `b'`, `c'` are the three families in some order, so that every periodic
domain of the first two is a sum of doubly periodic domains. -/
theorem IsTriangleAdmissibleFor.isAdmissible_pair {K : CharacteristicVector a b c D.basepoint}
    (h : IsTriangleAdmissibleFor K f true) (hT : IsPointedTriple a b c D.basepoint)
    {a' b' c' : Fin (D.genus + 1 - 1) → Circle → D.Surface} (ha : IsCurveFamily a')
    (hb : IsCurveFamily b') (hc : IsCurveFamily c') (hoff : offTriple a b c = offTriple a' b' c')
    (hsum : ∀ P, IsDoublyPeriodicDomain a' b' D.basepoint P → ∃ P₁ P₂ P₃,
      IsDoublyPeriodicDomain a b D.basepoint P₁ ∧ IsDoublyPeriodicDomain b c D.basepoint P₂ ∧
        IsDoublyPeriodicDomain a c D.basepoint P₃ ∧ P = P₁ + P₂ + P₃)
    (hs : HasRestriction K a' b' s) :
    ((-1 : ℤ) ∈ f.levels → IsStronglyAdmissible X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ a' i) (fun i => D.inclusion ∘ b' i) (D.inclusion D.basepoint) s) ∧
    ((-1 : ℤ) ∉ f.levels → IsWeaklyAdmissible X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ a' i) (fun i => D.inclusion ∘ b' i) (D.inclusion D.basepoint) s) := by
  have key : ∀ φ k, IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (circleSet fun i => D.inclusion ∘ a' i) (circleSet fun i => D.inclusion ∘ b' i)
      {D.inclusion D.basepoint} φ → (∃ y ∈ (D.lowerBody ∩ D.upperBody) \
        (circleSet (fun i => D.inclusion ∘ a' i) ∪ circleSet fun i => D.inclusion ∘ b' i),
        φ y ≠ 0) → HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ a' i) (fun i => D.inclusion ∘ b' i) φ s k →
      ∃ P₁ P₂ P₃, IsDoublyPeriodicSum a b c D.basepoint (φ ∘ D.inclusion) P₁ P₂ P₃ ∧
        K P₁ + K P₂ + K P₃ = k := fun φ k hφ ⟨y, hy, hy0⟩ hk => by
    obtain ⟨p, hp, hpc, he⟩ := D.exists_notMem_circleSet ha hb hc hφ hy
    obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP⟩ := hsum _ (isDoublyPeriodicDomain_comp_inclusion hφ)
    have hp' : p ∈ D.inclusion '' offTriple a b c := by
      rw [hoff, offTriple, D.image_compl, image_union, image_union, ← circleSet_comp,
        ← circleSet_comp, ← circleSet_comp]
      exact ⟨hp.1, fun h' => h'.elim hp.2 hpc⟩
    obtain ⟨q, hq, rfl⟩ := hp'
    have hS : IsDoublyPeriodicSum a b c D.basepoint (φ ∘ D.inclusion) P₁ P₂ P₃ :=
      ⟨hP ▸ hT.isTriplyPeriodicDomain_sum h₁ h₂ h₃, ⟨q, hq, fun h0 => hy0 (he ▸ h0)⟩, h₁, h₂, h₃,
        hP⟩
    exact ⟨P₁, P₂, P₃, hS, by rw [← hS.map_eq hT, hs φ k hφ hk]⟩
  have hsub : ∀ q ∈ offTriple a b c, D.inclusion q ∈ (D.lowerBody ∩ D.upperBody) \
      (circleSet (fun i => D.inclusion ∘ a' i) ∪ circleSet fun i => D.inclusion ∘ b' i) :=
    fun q hq => by
      rw [circleSet_comp, circleSet_comp, ← image_union, ← D.image_compl]
      rw [hoff] at hq
      exact mem_image_of_mem _ fun h' => hq (.inl h')
  refine ⟨fun hf φ hφ hy n hn => ?_, fun hf φ hφ hy hn => ?_⟩
  · obtain ⟨P₁, P₂, P₃, hS, hk⟩ := key φ _ hφ hy hn
    exact (h.1 hf _ _ _ _ hS n hk).elim fun q hq => ⟨_, hsub q hq.1, hq.2⟩
  · obtain ⟨P₁, P₂, P₃, hS, hk⟩ := key φ _ hφ hy hn
    exact (h.2.1 hf _ _ _ _ hS hk).imp (fun ⟨q, hq⟩ => ⟨_, hsub q hq.1, hq.2⟩)
      fun ⟨q, hq⟩ => ⟨_, hsub q hq.1, hq.2⟩

/-- **The second and the third family of an admissible triple are admissible** where the structure
restricts to a torsion one. -/
theorem IsTriangleAdmissibleFor.isAdmissibleDiagram_pair
    {K : CharacteristicVector a b c D.basepoint} (h : IsTriangleAdmissibleFor K f true)
    (hT : IsPointedTriple a b c D.basepoint)
    (hK : IsTorsionOn K b c) : IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
      (fun i => D.inclusion ∘ b i) (fun i => D.inclusion ∘ c i) {D.inclusion D.basepoint} := by
  intro φ hφ h0 y hy
  obtain ⟨p, hp, hpa, he⟩ := D.exists_notMem_circleSet
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1) hφ hy
  have hP := isDoublyPeriodicDomain_comp_inclusion hφ
  have hoff : D.inclusion '' offTriple a b c = (D.lowerBody ∩ D.upperBody) \
      ((circleSet fun i => D.inclusion ∘ a i) ∪ (circleSet fun i => D.inclusion ∘ b i) ∪
        circleSet fun i => D.inclusion ∘ c i) := by
    rw [offTriple, D.image_compl, image_union, image_union, ← circleSet_comp, ← circleSet_comp,
      ← circleSet_comp]
  obtain ⟨q, hq, rfl⟩ := hoff.superset ⟨hp.1, fun h' =>
    h'.elim (fun h' => h'.elim hpa fun h' => hp.2 (.inl h')) fun h' => hp.2 (.inr h')⟩
  rw [← he]
  simpa using h.eq_zero_of_nonneg hT isDoublyPeriodicDomain_zero hP isDoublyPeriodicDomain_zero
    (by simp [K.map_zero, hK _ hP]) (fun r hr => by
      have := hoff.subset (mem_image_of_mem _ hr)
      simpa using h0 _ ⟨this.1, fun h' =>
        this.2 (h'.elim (fun h' => .inl (.inr h')) .inr)⟩) hq

/-- **Both diagrams of a change of the upper circles are admissible** for its structure. -/
theorem UpperTriangleStep.isAdmissibleFor (σ : UpperTriangleStep f s D J D' J') :
    D.IsAdmissibleFor f s ∧ D'.IsAdmissibleFor f s := by
  obtain ⟨⟨ha, hb, hc⟩, -⟩ := σ.isCurveFamily
  obtain ⟨K, h₁, h₂, -, h⟩ := σ.isAdmissible
  have h0 : ∀ {a b : Fin (D.genus + 1 - 1) → Circle → D.Surface},
    IsDoublyPeriodicDomain a b D.basepoint 0 := isDoublyPeriodicDomain_zero
  exact ⟨h.isAdmissible_pair σ.isPointedTriple ha hb hc rfl
      (fun P hP => ⟨P, 0, 0, hP, h0, h0, by simp⟩) h₁,
    isAdmissibleFor_of_range_eq ha hc σ.bodies_eq σ.inclusion_eq σ.lower_eq σ.upper_eq
      (h.isAdmissible_pair σ.isPointedTriple ha hc hb
        (by simp only [offTriple, union_right_comm]) (fun P hP => ⟨0, 0, P, h0, h0, hP, by simp⟩)
          h₂)⟩

/-- **Both diagrams of a change of the lower circles are admissible** for its structure. -/
theorem LowerTriangleStep.isAdmissibleFor (σ : LowerTriangleStep f s D J D' J') :
    D.IsAdmissibleFor f s ∧ D'.IsAdmissibleFor f s := by
  obtain ⟨⟨ha, hb, hc⟩, -⟩ := σ.isCurveFamily
  obtain ⟨K, h₁, h₂, -, h⟩ := σ.isAdmissible
  have h0 : ∀ {a b : Fin (D.genus + 1 - 1) → Circle → D.Surface},
    IsDoublyPeriodicDomain a b D.basepoint 0 := isDoublyPeriodicDomain_zero
  exact ⟨h.isAdmissible_pair σ.isPointedTriple.swap ha hb hc
      (by simp only [offTriple, union_comm (circleSet D.upper)])
      (fun P hP => ⟨P, 0, 0, hP.swap, h0, h0, by simp⟩) h₁,
    isAdmissibleFor_of_range_eq hc hb σ.bodies_eq σ.inclusion_eq σ.lower_eq σ.upper_eq
      (h.isAdmissible_pair σ.isPointedTriple.swap hc hb ha
        (by simp only [offTriple, union_comm, union_left_comm])
        (fun P hP => ⟨0, 0, P, h0, h0, hP.swap, by simp⟩) h₂)⟩

end FloerAnalysis
