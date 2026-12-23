import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TGenusKernel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueUnique
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle

/-!
# Values of classes of Lagrangian cobordisms

Let the chords in degree one of every diagram of a surgery presentation read the linking numbers
of the presented tangle. Then a Kontsevich–LMO value of a diagram of a presentation of a
Lagrangian cobordism is the integral of its canonical lift, with the Schur complement of the
chords vanishing on the top arcs; if presentations and diagrams exist, every class has values.

## Main definitions and results

* `FiniteTypeFoundations.ReadsLinking Φ`: the hypothesis on degree one.
* `FiniteTypeFoundations.exists_linkingBlocks`, `FiniteTypeFoundations.exists_value_presentation`.
* `FiniteTypeFoundations.exists_isLMOValue`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The components of a diagram of a presentation: the arcs, numbered from the top left. -/
abbrev presentationComponents (g f k : ℕ) : ArcIndex g f ⊕ Fin k ≃ Fin (g + f) ⊕ Fin k :=
  Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))

/-- The chords in degree one of a diagram of a surgery presentation read the linking numbers: a
matrix whose block of the circles is their linking matrix and whose Schur complement is the
linking matrix of the presented tangle. -/
def ReadsLinking (Φ : CompletedChordAlgebra ℚ (Fin 3)) : Prop :=
  ∀ {g f k : ℕ} (T : BottomTopTangle g f) (S : FramedTangleB (g + f) k)
    (Lk : Matrix (Fin k) (Fin k) ℤ) (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)),
    IsSurgeryOn S T → IsCircleLinkingMatrix S Lk →
      D.Presents (presentationComponents g f k) S →
    ∃ (U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (C : Matrix (ArcIndex g f) (Fin k) ℤ),
      U.IsSymm ∧
      (∀ a b, TangleSpace.chordCount ℚ (skeletonKinds D.closed) a b
          ((D.integralNu Φ Sum.isRight).1 1) =
        (if a = b then (1 / 2 : ℚ) else 1) * ((fromBlocks U C Cᵀ Lk a b : ℤ) : ℚ)) ∧
      ∀ L, T.toCobordism.IsHomologyCube → Lk.det ≠ 0 → T.IsLinkingMatrix L →
        L.map ((↑) : ℤ → ℚ) = U.map (↑) -
          C.map ((↑) : ℤ → ℚ) * (Lk.map ((↑) : ℤ → ℚ))⁻¹ * (C.map ((↑) : ℤ → ℚ))ᵀ

/-- A diagram of a presentation has the circles of the link closed and no others. -/
theorem closed_of_presents {S : FramedTangleB (g + f) k}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (presentationComponents g f k) S) : D.closed = Sum.isRight := by
  obtain ⟨T, -, -, ⟨hc, -⟩, -⟩ := hD
  funext x
  rw [hc x]
  rcases x with x | x <;> rfl

variable {T : BottomTopTangle g f} {M : Cobordism g f} {S : FramedTangleB (g + f) k}
  {Lk : Matrix (Fin k) (Fin k) ℤ} {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}

/-- **The blocks of the chords** of a diagram of a presentation of a Lagrangian cobordism: their
Schur complement vanishes on the top arcs. -/
theorem exists_linkingBlocks (hlink : ReadsLinking Φ) (hM : M.IsLagrangian)
    (hc : T.toCobordism.IsHomologyCube) (hT : T.Presents M) (hS : IsSurgeryOn S T)
    (hLk : IsCircleLinkingMatrix S Lk) (hD : D.Presents (presentationComponents g f k) S)
    (hdet : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0) :
    ∃ (U : Matrix (ArcIndex g f) (ArcIndex g f) ℚ) (C : Matrix (ArcIndex g f) (Fin k) ℚ),
      U.IsSymm ∧
      (∀ a b, TangleSpace.chordCount ℚ (skeletonKinds D.closed) a b
          ((D.integralNu Φ Sum.isRight).1 1) =
        (if a = b then (1 / 2 : ℚ) else 1) * fromBlocks U C Cᵀ (Lk.map (↑)) a b) ∧
      ∀ i j, (U - C * (Lk.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ) (Sum.inl i) (Sum.inl j) = 0 := by
  obtain ⟨U, C, hU, h1, hL⟩ := hlink T S Lk D hS hLk hD
  obtain ⟨L, hTL, -⟩ := T.existsUnique_isLinkingMatrix hc
  refine ⟨U.map (↑), C.map (↑), hU.map _, fun a b => (h1 a b).trans ?_, fun i j => ?_⟩
  · rcases a with a | a <;> rcases b with b | b <;> rfl
  · have hdetZ : Lk.det ≠ 0 := fun h => hdet (by
      rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl,
        ← RingHom.map_det, h, map_zero])
    rw [← hL L hc hdetZ hTL, map_apply,
      hM.linkingMatrix_inl_inl ⟨T, hc, hT, hTL⟩ i j, Int.cast_zero]

/-- **The value computed from a diagram of a presentation** of a Lagrangian cobordism exists and
is top-substantial, whenever the linking matrix is symmetric and invertible. -/
theorem exists_value_presentation (hΦ : IsGroupLike Φ) (hlink : ReadsLinking Φ)
    (hM : M.IsLagrangian) (hc : T.toCobordism.IsHomologyCube) (hT : T.Presents M)
    (hS : IsSurgeryOn S T) (hLk : IsCircleLinkingMatrix S Lk) (hsymm : Lk.IsSymm)
    (hD : D.Presents (presentationComponents g f k) S)
    (hdet : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0) :
    ∃ z : TsA ℚ g f, IsSurgeryValue Φ D Lk z.1 := by
  obtain ⟨U, C, hU, h1, htop⟩ := exists_linkingBlocks hlink hM hc hT hS hLk hD hdet
  exact exists_isSurgeryValue hΦ hU hsymm hdet h1 htop

/-- **Every class of Lagrangian q-cobordisms has a value**, once presentations and diagrams
exist. -/
theorem exists_isLMOValue (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (hlink : ReadsLinking Φ)
    (hpres : ∀ {g f : ℕ} (T : BottomTopTangle g f), T.toCobordism.IsHomologyCube →
      ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
        (∀ M, T.Presents M → T'.Presents M) ∧
        ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
          IsSurgeryOn S T' ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧ Lk.det ≠ 0)
    (hdiag : ∀ {g f k : ℕ} (T : BottomTopTangle g f) (S : FramedTangleB (g + f) k),
      IsSurgeryOn S T → ∀ w v : NonAssocWord Unit, w.length = g → v.length = f →
        ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
          D.Presents (presentationComponents g f k) S ∧ D.top = bulletWord w ∧
            D.bottom = bulletWord v)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) (c : LagrangianClass g f) :
    ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z := by
  obtain ⟨M, hMc, hM⟩ := c.2
  obtain ⟨T, hc, hT⟩ := hM.exists_presents_isHomologyCube
  obtain ⟨T', hTT', hT', k, S, Lk, hS, hLk, hsymm, hdetZ⟩ := hpres T hc
  obtain ⟨D, hD, htop, hbot⟩ := hdiag T' S hS w v hw hv
  have hdet : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0 := by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  have hc' : T'.toCobordism.IsHomologyCube := hTT' ▸ hc
  obtain ⟨u, hu⟩ := exists_value_presentation hΦ hlink hM hc' (hT' M hT) hS hLk hsymm hD hdet
  exact ⟨_, ⟨hA, hΦ, hw, hv, c.2⟩, M, u, ⟨_, TKernel.tGenus_mem_topSubstantial
      (TKernel.isGaussianAlong_claspSeries hA hΦ) g⟩, hMc,
    ⟨T', hT' M hT, hc', k, S, Lk, D, ⟨hc', hS⟩, hLk, hD, htop, hbot, hu⟩, rfl, rfl⟩

end FiniteTypeFoundations

end
