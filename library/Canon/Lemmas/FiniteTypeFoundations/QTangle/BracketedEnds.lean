import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.RenumberedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# Diagrams of framed tangles with given brackets on the ends

A framed tangle has a diagram with given brackets on its end points, and the integral of the
diagram depends only on the tangle up to isotopy and on the brackets.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_presents_unsigned`: diagrams exist.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.withNu_eq_of_unsigned`: their integrals
  agree.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.of_freeEndIsotopic`: isotopic tangles.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord TangleB
open Kontsevich (Level)

variable {X : Type} {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c}
  {D D' : QTangleDecomposition X}

/-- The boundary words of a diagram carry the signs of the tangle that it presents. -/
theorem Presents.boundarySigns_eq (hD : D.Presents e L) :
    boundarySigns D.top = L.topWord ∧ boundarySigns D.bottom = L.botWord := by
  obtain ⟨T, T₁, -, hdr, hR, F, hF, h0, h1⟩ := hD
  obtain ⟨z, hz⟩ := hdr.exists_isCut
  obtain ⟨-, hbot, htop⟩ := hz.isMorseWord
  have h := (isShifted_zero T).freeEndIsotopic_of_chain hR hF h0 h1 (isShifted_zero L)
  exact ⟨htop.symm.trans h.topWord_eq, hbot.symm.trans h.botWord_eq⟩

/-- **Every framed tangle has a diagram** with any brackets on its end points. -/
theorem exists_presents_unsigned (e : X ≃ Fin a ⊕ Fin c) (L : FramedTangleB a c)
    {u v : NonAssocWord Unit} (hu : u.length = L.topWord.length)
    (hv : v.length = L.botWord.length) :
    ∃ D : QTangleDecomposition X, D.Presents e L ∧ Level.unsigned D.top = u ∧
      Level.unsigned D.bottom = v := by
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  have key : ∀ {w : NonAssocWord Unit} {l : List Bool}, w.length = l.length →
      Level.unsigned (f w (l.map not)) = w ∧ boundarySigns (f w (l.map not)) = l :=
    fun {w l} h => by
    obtain ⟨h1, h2⟩ := hf w (l.map not) (by rw [List.length_map, h])
    exact ⟨h1, by simp [boundarySigns, h2, Function.comp_def]⟩
  obtain ⟨D, hD, ht, hb⟩ := exists_presents e L _ _ (key hu).2 (key hv).2
  exact ⟨D, hD, ht ▸ (key hu).1, hb ▸ (key hv).1⟩

/-- **Diagrams of one framed tangle with the same brackets have the same integral.** -/
theorem Presents.withNu_eq_of_unsigned [Fintype X] [DecidableEq X] {K : Type*} [Field K]
    [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ)
    (hG : IsGroupLike Φ) (hD : D.Presents e L) (hD' : D'.Presents e L)
    (ht : Level.unsigned D.top = Level.unsigned D'.top)
    (hb : Level.unsigned D.bottom = Level.unsigned D'.bottom) :
    completedChordsToJacobi K D.closed (D.withNu Φ D.numMinima) =
      completedChordsToJacobi K D.closed (D'.withNu Φ D'.numMinima) := by
  have hinj : ∀ {u v : NonAssocWord Bool}, boundarySigns u = boundarySigns v →
      Level.unsigned u = Level.unsigned v → u = v := fun {u v} h hu =>
    word_ext hu (List.map_injective_iff.2 Bool.not_injective h)
  exact hD.completedChordsToJacobi_withNu_eq hΦ hG hD'
    (hinj (hD.boundarySigns_eq.1.trans hD'.boundarySigns_eq.1.symm) ht)
    (hinj (hD.boundarySigns_eq.2.trans hD'.boundarySigns_eq.2.symm) hb) 0

/-- **A diagram presents the tangles isotopic to the tangle that it presents**, also when the ends
slide along their lines, if the ends of every component keep their places in the order. -/
theorem Presents.of_freeEndIsotopic {e : X ≃ Fin a ⊕ Fin 0} {L L' : FramedTangleB a 0}
    (hD : D.Presents e L) (h : L.FreeEndIsotopic L')
    (hm : L.toTangleB.EndsMatch L'.toTangleB (Equiv.refl _)) : D.Presents e L' := by
  obtain ⟨T, T₁, hb, hT, hR, F, hF, ⟨φ₀, ψ₀, h0⟩, φ₁, ψ₁, h1⟩ := id hD
  have hfree : T.FreeEndIsotopic L' := FramedTangleB.FreeEndIsotopic.trans
    ⟨T₁, hR, F, hF, ⟨1, 1, φ₀, ψ₀, h0⟩, ⟨1, 1, φ₁, ψ₁, h1⟩⟩ h
  obtain ⟨σ, τ, T₂, hR', hF'⟩ := exists_numbered_of_freeEndIsotopic hfree
  have hD' : D.Presents (e.trans (Equiv.sumCongr σ.symm τ.symm)) L' :=
    ⟨_, T₂, isBlackboard_renumbered hb, hT.renumbered σ τ, hR', hF'⟩
  have hσ : σ.symm = Equiv.refl _ := Equiv.ext fun i => by
    obtain ⟨t₁, r₁⟩ := hD.entryPlace_eq (x := e.symm (Sum.inl i)) (e.apply_symm_apply _)
    obtain ⟨t₂, r₂⟩ := hD'.entryPlace_eq (x := e.symm (Sum.inl i)) (i := σ.symm i) (by simp)
    exact (Prod.mk.inj (eq_of_endRank_eq L'.toTangleB (e' := (i, false))
      ((t₂.symm.trans t₁).trans (hm.1 (i, false)).symm)
      ((r₂.symm.trans r₁).trans (endRank_eq_of_endsMatch hm (i, false)).symm))).1
  rwa [hσ, Subsingleton.elim τ.symm (Equiv.refl _), Equiv.sumCongr_refl, Equiv.trans_refl] at hD'

/-- **A diagram presents every tangle to which a smooth family carries the tangle that it presents**,
after a rescaling of the box, every component to the component of the same number. -/
theorem Presents.of_isSmoothFamily {e : X ≃ Fin a ⊕ Fin 0} {L L₁ L' : FramedTangleB a 0}
    (hD : D.Presents e L) (hR : L.IsRescaling L₁) {F : ℝ → FramedTangleB a 0}
    (hF : FramedTangleB.IsSmoothFamily F) (h0 : IsNumberedReparam L₁ (F 0))
    (h1 : IsNumberedReparam (F 1) L') : D.Presents e L' := by
  obtain ⟨f, g, hfg, -⟩ := id hR
  obtain ⟨φ₀, ψ₀, h0'⟩ := id h0
  obtain ⟨φ₁, ψ₁, h1'⟩ := id h1
  exact hD.of_freeEndIsotopic ⟨L₁, hR, F, hF, ⟨1, 1, φ₀, ψ₀, h0'⟩, ⟨1, 1, φ₁, ψ₁, h1'⟩⟩
    ((((IsRescaling.endsMatch ⟨f, g, hfg⟩).trans (endsMatch_of_isNumberedReparam h0)).trans
      (hF.1.endsMatch 1)).trans (endsMatch_of_isNumberedReparam h1))

end FiniteTypeFoundations.QTangleDecomposition

end
