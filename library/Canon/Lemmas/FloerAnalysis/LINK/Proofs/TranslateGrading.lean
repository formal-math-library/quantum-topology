/-
Maslov gradings on the translate pairs of a band quadruple.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LoopIndex
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.IsotopyModels

/-!
# The gradings of a translate

The top of two waves has periodic classes of all jumps and the greatest degree, so its pair has a
Maslov grading for any number of basepoints.  Classes pass along triangles of index zero at it
between the pairs with the lower circles, keeping index and multiplicities at the basepoints, so a
grading of one of these pairs gives one of the other.

## Main results

* `FloerAnalysis.Link.exists_maslov_of_topJoined`: the passage along triangles.
* `FloerAnalysis.Link.exists_maslov_bandTop`: the pair of the two waves.
-/

noncomputable section

open Set HeegaardFloer Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- The quadruple with its last two families interchanged. -/
abbrev MultiDiagram.swapLast (N : MultiDiagram 4) : MultiDiagram 4 where
  two_le := N.two_le
  genus := N.genus
  k := N.k
  d := N.d
  d_add_one := N.d_add_one
  d_pos := N.d_pos
  Surface := N.Surface
  isOfType := N.isOfType
  curve i := N.curve (Equiv.swap 2 3 i)
  w := N.w
  curve_isSmoothEmbedding _ := N.curve_isSmoothEmbedding _
  curve_disjoint _ := N.curve_disjoint _
  transverse _ _ h := N.transverse _ _ ((Equiv.swap 2 3).injective.ne h)
  no_triple_point _ _ _ h₁ h₂ h₃ := N.no_triple_point _ _ _ ((Equiv.swap 2 3).injective.ne h₁)
    ((Equiv.swap 2 3).injective.ne h₂) ((Equiv.swap 2 3).injective.ne h₃)
  w_injective := N.w_injective
  w_notMem m _ := N.w_notMem m _
  component _ := N.component _

namespace Link

/-- **The passage along triangles.**  If triangles of index zero at a generator with periodic
classes of all jumps join the generators of `(0, 1)` to those of `(0, 2)` bijectively, a rule on
the first pair gives one on the second. -/
theorem exists_maslov_of_topJoined {Q : MultiDiagram 4} {θ : Q.Generator 1 2}
    (hθ : HS.HasPrescribedJumps Q θ)
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (e : Q.Generator 0 1 ≃ Q.Generator 0 2) (he : ∀ x, HS.TopJoined Q K θ x (e x))
    {M : Q.Generator 0 1 → ℤ} (hM : IsMaslovRule (Q.pair 0 1 (by decide)) M) :
    IsMaslovRule (Q.pair 0 2 (by decide)) fun v => M (e.symm v) := by
  intro v v' φ μ nw hμ hn
  obtain ⟨x, rfl⟩ := e.surjective v
  obtain ⟨y, rfl⟩ := e.surjective v'
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨φ', f', hμ', hf', hw', -⟩ := (HS.passesClasses_of_topJoined hθ HS.isLevelSystem_empty
    (fun p hp => by simp at hp) (he x) (he y)).2 φ μ f hμ hf
  show M (e.symm (e x)) - M (e.symm (e y)) = maslovDifference μ nw
  rw [e.symm_apply_apply, e.symm_apply_apply]
  refine hM x y φ' μ nw hμ' fun i => (hf' _ ((Q.pair 0 1 (by decide)).w_notMem i) _).2 ?_
  rw [(hf _ ((Q.pair 0 2 (by decide)).w_notMem i) _).1 (hn i)]
  exact (hw' i).symm

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {u₀ u₁ u₂ : ℝ × ℝ}

/-- The last two waves of a band model may be interchanged. -/
theorem isBandModel_swap (h : IsBandModel D z Q G ![u₀, u₁, u₂]) :
    IsBandModel D z Q G ![u₀, u₂, u₁] := by
  have key : ∀ l : Fin 3, ![u₀, u₂, u₁] l = ![u₀, u₁, u₂] (Equiv.swap 1 2 l) := by
    intro l
    fin_cases l <;> simp [Equiv.swap_apply_of_ne_of_ne]
  refine
    { bands := h.bands, finite := h.finite, core := h.core, witness := h.witness
      small := fun l => key l ▸ h.small _
      crosses := fun l => key l ▸ h.crosses _
      no_triple := fun l l' hl => ?_
      independent := ?_ }
  · have := h.independent
    simp only [key]
    intro e
    apply this
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by
      decide, show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide] at e
    linarith
  · rw [key l, key l']
    exact h.no_triple _ _ fun e => hl ((Equiv.swap 1 2).injective e)

/-- The quadruple of the model with its last two waves interchanged. -/
theorem bandQuadruple_swap (h : IsBandModel D z Q G ![u₀, u₁, u₂]) :
    bandQuadruple (isBandModel_swap h) = (bandQuadruple h).swapLast := by
  unfold bandQuadruple MultiDiagram.swapLast
  simp only [MultiDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
  funext i
  fin_cases i
  exacts [(rfl : D.lower = D.lower), (rfl : bandCurve G u₀ = bandCurve G u₀),
    (rfl : bandCurve G u₂ = bandCurve G u₂), (rfl : bandCurve G u₁ = bandCurve G u₁)]

/-- The generators of the first and the last wave have periodic classes of all jumps. -/
theorem hasPrescribedJumps_swapLast (h : IsBandModel D z Q G ![u₀, u₁, u₂])
    (θ : (bandQuadruple h).Generator 1 3) : HS.HasPrescribedJumps (bandQuadruple h).swapLast θ :=
  (show ∀ θ' : (bandQuadruple h).swapLast.Generator 1 2, HS.HasPrescribedJumps _ θ' from
    bandQuadruple_swap h ▸ (isBandModel_swap h).hasPrescribedJumps) θ

/-- The top of the first and the last wave is of greatest degree. -/
theorem isTopOfDegree_swapLast (h : IsBandModel D z Q G ![u₀, u₁, u₂]) :
    MinusMoves.IsTopOfDegree (bandQuadruple h).swapLast (bandTop h 0 2) := fun y =>
  h.exists_class_from_bandTop 0 2 (by decide) y

/-- **The pair of two waves** has a Maslov rule with the top on top. -/
theorem exists_maslov_bandTop (h : IsBandModel D z Q G ![u₀, u₁, u₂]) :
    ∃ M : (bandQuadruple h).Generator 1 3 → ℤ,
      IsMaslovRule ((bandQuadruple h).pair 1 3 (by decide)) M ∧
        ∀ y, M y ≤ M (bandTop h 0 2) :=
  exists_grading_of_isTopOfDegree (hasPrescribedJumps_swapLast h _) (isTopOfDegree_swapLast h)

end Link

end FloerAnalysis

end
