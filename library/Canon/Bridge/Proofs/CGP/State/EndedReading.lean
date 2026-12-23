/-
The strands of a diagram with free ends at the places of the coupons.
-/
import Canon.Bridge.Proofs.CGP.State.EndedGraph

/-!
# The strands of diagrams with free ends

Away from the free ends every parameter of a strand, those at the coupons included, is the image
of a parameter of its ribbon, with the pushed directed velocity and vector.

## Main results

* `RibbonGraphB.Diagram.Realisation.exists_ribbon_ended_of_not_free`: the strands in the diagram.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram.Realisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}
  {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  (Λ : D.graph.Labelling κ Coupon) {n : ℕ} (ends : {b // D.graph.IsFree b} ≃ Fin n)
  (F : ∀ b, D.graph.IsFree b → D.EndFlow I ψ U b)
  (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
  (hout : ∀ b hb, ((F b hb).flow 0).proj ∉ ψ '' U)
  (hinj : ∀ b hb b' hb', ((F b hb).flow 0).proj = ((F b' hb').flow 0).proj → b = b')

omit [FiniteDimensional ℝ E] in
/-- **The strands in the diagram, up to the coupons**: a parameter of a strand is a free end or
at a parameter of its ribbon that is monotone in the direction, with a positive multiple of the
pushed directed velocity and with the pushed vector. -/
theorem exists_ribbon_ended_of_not_free (e : (R.ended Λ ends F hψ hU hout hinj).Strand) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧
      StrictMono (fun t => outward (D.graph.dir (R.endedRibbon Λ ends F hψ hU hout hinj e)) * σ t) ∧
      ∀ t ∈ (R.ended Λ ends F hψ hU hout hinj).domain e,
        (∃ i, ∃ b : Fin 2, ∃ k, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧
          (R.ended Λ ends F hψ hU hout hinj).endpoint (i, b) = Sum.inr k) ∨
        (t ∈ interior ((R.ended Λ ends F hψ hU hout hinj).domain e) →
          D.graph.annular (R.endedRibbon Λ ends F hψ hU hout hinj e) = true ∨
            σ t ∈ Ioo (0 : ℝ) 1) ∧
        (D.graph.annular (R.endedRibbon Λ ends F hψ hU hout hinj e) = true ∨
          σ t ∈ Icc (0 : ℝ) 1) ∧
        D.strand (R.endedRibbon Λ ends F hψ hU hout hinj e) (σ t) ∈ openCube ∧
        (R.ended Λ ends F hψ hU hout hinj).band e t = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
          ⟨D.strand (R.endedRibbon Λ ends F hψ hU hout hinj e) (σ t),
            R.endSide (R.endedRibbon Λ ends F hψ hU hout hinj e) (σ t)⟩ ∧
        ∃ k > (0 : ℝ), ((R.ended Λ ends F hψ hU hout hinj).velocity e t : E) =
          k • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
            (D.strand (R.endedRibbon Λ ends F hψ hU hout hinj e) (σ t))
            (D.dirVel (R.endedRibbon Λ ends F hψ hU hout hinj e) (σ t)) := by
  have hmono : ∀ d, StrictMono fun t => outward d * dirParam d t := fun d s t hst => by
    simp only [dirParam, outward]
    cases d <;> simp <;> linarith
  rcases e with i | i
  · have hr := (loopIndex D i).2
    have hmem : ∀ u, D.strand (loopIndex D i).1 u ∈ U ∧ D.strand (loopIndex D i).1 u ∈ openCube :=
      fun u => strand_mem_of_inter_openCube hU (Or.inl hr) fun e he => absurd he.1 (by simp [hr])
    refine ⟨dirParam (D.graph.dir (loopIndex D i).1), (contDiff_dirParam _).continuous, hmono _,
      fun t _ => Or.inr ⟨fun _ => Or.inl hr, Or.inl hr, (hmem _).2, ?_, 1, one_pos, ?_⟩⟩
    · show R.band I ψ (loopIndex D i).1 t = _
      rw [band]
      show _ = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ ⟨D.strand (loopIndex D i).1 _,
        R.endSide (loopIndex D i).1 _⟩
      rw [R.endSide_annular _ hr]
    · rw [one_smul]
      exact R.velocity_band hψ _ (hmem _).1 (uniqueMDiffWithinAt_univ 𝓘(ℝ))
  have hp := R.isEndedPath_endedEdge F hψ hU i
  refine ⟨fun t => dirParam (D.graph.dir (edgeIndex D i).1) (R.endedParam F hψ hU i t),
    (contDiff_dirParam _).continuous.comp hp.continuous, (hmono _).comp hp.strictMono,
    fun t ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  by_cases hfree : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) ∧
      D.graph.IsFree ((edgeIndex D i).1, finTwoEquiv b == D.graph.dir (edgeIndex D i).1)
  · obtain ⟨b, hb, hf⟩ := hfree
    refine Or.inl ?_
    rcases hk : endedEndpoint Λ ends (i, b) with x | k
    · have h := base_endedEndpoint Λ ends i b
      rw [hk, Sum.elim_inl] at h
      have hm := D.graph.legEnd_mem (portEquiv Λ x)
      rw [h] at hm
      exact absurd hm (hf.2 _ _)
    · exact ⟨i, b, k, rfl, hb, hk⟩
  refine Or.inr ?_
  rcases R.endedEdge_point F hψ hU i ht' with ⟨s, hs, hse, hg, -, hc⟩ | ⟨b, hb, htb, -⟩
  swap
  · exact absurd ⟨b, htb, hb⟩ hfree
  subst hse
  refine ⟨fun hi => ?_, Or.inr hs, hc, ?_⟩
  · have hi' : t ∈ Ioo (0 : ℝ) 1 := by rw [← interior_Icc]; exact hi
    exact Or.inr (dirParam_mem_Ioo
      ⟨hp.zero ▸ hp.strictMono hi'.1, hp.one ▸ hp.strictMono hi'.2⟩)
  by_cases hi : t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hd, hg', hv⟩ := hp.inside t hi
    exact ⟨hg', _, hd, hv⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le ht'.1 with h | h
    · exact ⟨0, by simp [← h]⟩
    · rcases eq_or_lt_of_le ht'.2 with h' | h'
      · exact ⟨1, by simp [h']⟩
      · exact absurd ⟨h, h'⟩ hi
  subst hb
  obtain ⟨hg', hv⟩ := hp.attached b fun h => hfree ⟨b, rfl, h⟩
  have hu : R.endedParam F hψ hU i ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp [hp.zero]
    · simp [hp.one]
  refine ⟨hg'.trans ?_, 1, one_pos, ?_⟩
  · show R.endBand (edgeIndex D i).1 I ψ ((b : ℕ) : ℝ) = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
      ⟨D.strand (edgeIndex D i).1 (dirParam _ (R.endedParam F hψ hU i ((b : ℕ) : ℝ))),
        R.endSide (edgeIndex D i).1 (dirParam _ (R.endedParam F hψ hU i ((b : ℕ) : ℝ)))⟩
    rw [hu]
    rfl
  · rw [one_smul]
    show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
      (D.strand (edgeIndex D i).1
        (dirParam _ (R.endedParam F hψ hU i ((b : ℕ) : ℝ)))) _
    beta_reduce
    rw [hu]
    exact hv

end RibbonGraphB.Diagram.Realisation

end
