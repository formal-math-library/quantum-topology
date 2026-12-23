import Canon.Bridge.Proofs.CGP.Graph.Embedded

/-!
# The strands of an embedded diagram

A strand of the embedded graph of a diagram is a ribbon of the diagram run in its direction. A
function of the parameter of a ribbon that has period one on an annulus takes one value at one
point.

## Main results

* `RibbonGraphB.Diagram.Realisation.velocity_embedded`: the velocities of the strands.
* `RibbonGraphB.Diagram.eq_apply_of_strand_eq`: one point, one value.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A parameter on a ribbon is valid when it lies in the interval or the ribbon is an annulus. -/
def IsParam (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : Prop :=
  D.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1

/-- A valid parameter has the values of one in the interval. -/
theorem exists_param (D : Diagram A B) {r : Fin D.graph.ribbons} {s : ℝ} (hs : D.IsParam r s) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ {β : Type} (f : ℝ → β),
      (D.graph.annular r = true → Function.Periodic f 1) → f s₀ = f s := by
  rcases hs with h | h
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun f hf => ?_⟩
    rw [Int.fract]
    simpa using ((hf h).int_mul ⌊s⌋).sub_eq (x := s)
  · exact ⟨s, h, fun _ _ => rfl⟩

/-- The velocity in the direction has period one on an annulus. -/
theorem periodic_dirVel (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : Function.Periodic (D.dirVel r) 1 := fun s => by
  rw [dirVel, dirVel, deriv_add_one_of_periodic (D.annular_periodic r hr).1]

/-- **One point has one ribbon and one value of every periodic function.** -/
theorem eq_apply_of_strand_eq (D : Diagram A B) {r r' : Fin D.graph.ribbons} {s t : ℝ}
    (hs : D.IsParam r s) (ht : D.IsParam r' t) (h : D.strand r s = D.strand r' t) :
    r = r' ∧ ∀ {β : Type} (f : ℝ → β), (D.graph.annular r = true → Function.Periodic f 1) →
      f s = f t := by
  obtain ⟨s₀, hs₀, hsf⟩ := D.exists_param hs
  obtain ⟨t₀, ht₀, htf⟩ := D.exists_param ht
  have h₀ : D.strand r s₀ = D.strand r' t₀ :=
    (hsf _ fun hr => (D.annular_periodic r hr).1).trans
      (h.trans (htf _ fun hr => (D.annular_periodic r' hr).1).symm)
  obtain ⟨rfl, h'⟩ := D.strand_injective r r' s₀ t₀ hs₀ ht₀ h₀
  refine ⟨rfl, fun f hf => ?_⟩
  rw [← hsf f hf, ← htf f hf]
  rcases h' with rfl | ⟨hr, habs⟩
  · rfl
  · rcases abs_cases (s₀ - t₀) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at habs
    · rw [show s₀ = t₀ + 1 by linarith, hf hr]
    · rw [show t₀ = s₀ + 1 by linarith, hf hr]

namespace Realisation

variable {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}
  {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  (Λ : D.graph.Labelling κ Coupon)
  (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (hfree : ∀ b, ¬ D.graph.IsFree b)

/-- The ribbon of a strand of the embedded diagram. -/
def strandRibbon : (R.embedded Λ hψ hU hfree).1.Strand → Fin D.graph.ribbons :=
  Sum.elim (fun i => (loopIndex D i).1) (fun i => (edgeIndex D i).1)

omit [FiniteDimensional ℝ E] in
/-- A strand of the embedded diagram is its ribbon in the manifold. -/
theorem band_embedded (e : (R.embedded Λ hψ hU hfree).1.Strand) (t : ℝ) :
    (R.embedded Λ hψ hU hfree).1.band e t = R.band I ψ (R.strandRibbon Λ hψ hU hfree e) t := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The core of a strand of the embedded diagram. -/
theorem curve_embedded (e : (R.embedded Λ hψ hU hfree).1.Strand) (t : ℝ) :
    (R.embedded Λ hψ hU hfree).1.curve e t =
      ψ (D.strand (R.strandRibbon Λ hψ hU hfree e)
        (dirParam (D.graph.dir (R.strandRibbon Λ hψ hU hfree e)) t)) := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The colour of a strand of the embedded diagram. -/
theorem strandColour_embedded (e : (R.embedded Λ hψ hU hfree).1.Strand) :
    (R.embedded Λ hψ hU hfree).1.strandColour e = Λ.col (R.strandRibbon Λ hψ hU hfree e) := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The parameters of a strand are valid on its ribbon. -/
theorem isParam_embedded {e : (R.embedded Λ hψ hU hfree).1.Strand} {t : ℝ}
    (ht : t ∈ (R.embedded Λ hψ hU hfree).1.domain e) :
    D.IsParam (R.strandRibbon Λ hψ hU hfree e)
      (dirParam (D.graph.dir (R.strandRibbon Λ hψ hU hfree e)) t) := by
  rcases e with i | i
  · exact Or.inl (loopIndex D i).2
  · exact Or.inr (dirParam_mem_Icc ht)

omit [FiniteDimensional ℝ E] in
/-- **The velocity of a strand of the embedded diagram.** -/
theorem velocity_embedded {e : (R.embedded Λ hψ hU hfree).1.Strand} {t : ℝ}
    (ht : t ∈ (R.embedded Λ hψ hU hfree).1.domain e) :
    ((R.embedded Λ hψ hU hfree).1.velocity e t : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
        (D.strand (R.strandRibbon Λ hψ hU hfree e)
          (dirParam (D.graph.dir (R.strandRibbon Λ hψ hU hfree e)) t))
        (D.dirVel (R.strandRibbon Λ hψ hU hfree e)
          (dirParam (D.graph.dir (R.strandRibbon Λ hψ hU hfree e)) t)) := by
  rcases e with i | i
  · exact R.velocity_band hψ (loopIndex D i).1
      (hU (D.strand_mem_support_or _ (Or.inl (loopIndex D i).2))) (uniqueMDiffWithinAt_univ 𝓘(ℝ))
  · exact R.velocity_band hψ (edgeIndex D i).1
      (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht))))
      ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)

omit [FiniteDimensional ℝ E] in
/-- Every parameter of a ribbon in the interval is one of a strand. -/
theorem exists_strand_embedded (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (e : (R.embedded Λ hψ hU hfree).1.Strand) (t : ℝ),
      t ∈ (R.embedded Λ hψ hU hfree).1.domain e ∧ R.strandRibbon Λ hψ hU hfree e = r ∧
        dirParam (D.graph.dir r) t = s := by
  cases ha : D.graph.annular r
  · refine ⟨Sum.inr ((edgeIndex D).symm ⟨r, ha⟩), dirParam (D.graph.dir r) s,
      dirParam_mem_Icc hs, ?_, dirParam_dirParam _ _⟩
    show ((edgeIndex D) _).1 = r
    rw [Equiv.apply_symm_apply]
  · refine ⟨Sum.inl ((loopIndex D).symm ⟨r, ha⟩), dirParam (D.graph.dir r) s, mem_univ _, ?_,
      dirParam_dirParam _ _⟩
    show ((loopIndex D) _).1 = r
    rw [Equiv.apply_symm_apply]

end Realisation

end Diagram

end RibbonGraphB

end
