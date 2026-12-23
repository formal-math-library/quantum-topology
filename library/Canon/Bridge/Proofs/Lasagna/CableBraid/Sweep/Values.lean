/-
One formal value from a pair stretch with nothing switched at the ends.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Symm
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Unswitched
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.Assembly
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.FormalValues

/-!
# One value of a sweep and the opposite one

A pair stretch between drawn links with nothing switched at the ends, where each switched end is
the drawn link itself, gives two cobordisms one formal value.  So two moving links with the same
ends, a birth, a death and evenly many passages between have one value.

## Main results

* `LinkCobordism.exists_isFormalValue_of_pairStretch`;
* `LinkCobordism.exists_isFormalValue_of_events`.
-/

noncomputable section

open Set CategoryTheory

namespace Canon

open LinkHomology BarNatan

/-- A switching of nothing whose link is the drawn one, component by component, has the drawing
as its drawing. -/
theorem LinkDiagram.Drawing.Switching.drawing_heq_self {D : LinkDiagram} {L : Link}
    {V : D.Drawing L} (S : V.Switching ∅ L) (hS : S.component = Equiv.refl _) :
    HEq S.drawing V :=
  heq_of_strand_eq D.switchSet_empty
    (fun x y h => by
      obtain rfl := eq_of_heq h
      show (S.component (V.strand (switchVisits ∅ x)).1, (V.strand (switchVisits ∅ x)).2) = _
      rw [hS]
      simp [switchVisits]
      rfl)
    fun k l h => by
      obtain rfl := eq_of_heq h
      show S.component (V.freeCircle k).1 = _
      rw [hS]
      rfl

namespace LinkCobordism

variable {L₀ L₁ : Link} {S S' T T' : LinkCobordism L₀ L₁}

/-- **A pair stretch over the whole time gives one value**, nothing being switched at the ends. -/
theorem exists_isFormalValue_of_pairStretch (hS : S.IsIsotopicRelBoundary T)
    (hS' : S'.IsIsotopicRelBoundary T') {D E : LinkDiagram} {V : D.Drawing L₀} {W : E.Drawing L₁}
    {N N' : Link} {P : V.Switching ∅ N} {Q : W.Switching ∅ N'} (hN : N = L₀) (hN' : N' = L₁)
    (hP : HEq P.component (Equiv.refl (Fin L₀.numComponents)))
    (hQ : HEq Q.component (Equiv.refl (Fin L₁.numComponents)))
    {odd : Fin D.numCrossings → Bool} {odd' : Fin E.numCrossings → Bool}
    (h : HasPairStretch T T' 0 1 P Q odd odd') :
    ∃ g, S.IsFormalValue V W g ∧ S'.IsFormalValue V W g := by
  subst hN hN'
  obtain ⟨V₂, W₂, J, J', φ, φ', hV, hW, -, -, -, -, hφ, hφ', hsign⟩ := h.exists_eq_or_eq_neg
  obtain rfl : V₂ = V := eq_of_heq (hV.trans (P.drawing_heq_self (eq_of_heq hP)))
  obtain rfl : W₂ = W := eq_of_heq (hW.trans (Q.drawing_heq_self (eq_of_heq hQ)))
  refine ⟨(toKobUpToSign ℤ).map φ, ⟨T, J, φ, hS, hφ, rfl⟩, T', J', φ', hS', hφ', ?_⟩
  rcases hsign with rfl | rfl
  · rfl
  · exact (Quotient.functor_map_eq_iff (signRel _) _ _).2 (.inr (by simp))

variable {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}
  {S S' T T' : LinkCobordism (F.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1))
    (F.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1))}

/-- **Two moving links with one shadow and a carried pair have one value**: cobordisms isotopic to
their surfaces, the moving links having the same ends, a birth, a death and evenly many passages
between, and nothing reversed outside. -/
theorem exists_isFormalValue_of_events (hS : S.IsIsotopicRelBoundary T)
    (hS' : S'.IsIsotopicRelBoundary T')
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) (he₁ : HEq e (Equiv.refl (Fin F.numComponents)))
    (h₀ : F'.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1) =
      F.link (left_mem_Icc.2 zero_le_one))
    (h₁ : F'.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1) =
      F.link (right_mem_Icc.2 zero_le_one))
    {ub ud : ℝ} {P : Finset ℝ} (hub : 0 < ub) (hbd : ub < ud)
    (hud : ud < 1) (hP : ∀ p ∈ P, p ∈ Ioo ub ud) (hPe : Even P.card)
    (hgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ ub → u ≠ ud → u ∉ P → (F.link hu).IsGeneric)
    (hbirth : ∀ δ > 0, ∃ t t', ub - δ < t ∧ t < ub ∧ ub < t' ∧ t' < ub + δ ∧
      HasContact T T' he t t')
    (hdeath : ∀ δ > 0, ∃ t t', ud - δ < t ∧ t < ud ∧ ud < t' ∧ t' < ud + δ ∧
      HasContact T T' he t t')
    (hpass : ∀ p ∈ P, ∀ δ > 0, ∃ t t', p - δ < t ∧ t < p ∧ p < t' ∧ t' < p + δ ∧
      HasPassage T T' he t t')
    (hfree : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u < ub ∨ ud < u → ∀ (D : LinkDiagram)
      (V : D.Drawing (F.link hu)), V.reversedCrossings (F'.link hu) e = ∅)
    {D₀ D₁ : LinkDiagram}
    (V₀ : D₀.Drawing (F.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1)))
    (V₁ : D₁.Drawing (F.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1))) :
    ∃ g, S.IsFormalValue V₀ V₁ g ∧ S'.IsFormalValue V₀ V₁ g := by
  obtain ⟨hV₀, hV₁, odd, odd', h⟩ := exists_hasPairStretch_unswitched hT hT' he hub hbd hud hP hPe
    hgen hbirth hdeath hpass hfree V₀ V₁
  exact exists_isFormalValue_of_pairStretch hS hS' h₀ h₁ he₁ he₁ h

end LinkCobordism

end Canon

end
