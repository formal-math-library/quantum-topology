/-
Every symmetric matrix is realised by a presented class.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedWrithe
import Canon.Lemmas.FiniteTypeFoundations.QTangle.RenumberedPresents

/-!
# Realised classes

A tangle with standard ends and a given matrix of writhes is isotopic to one in normal form at
the faces.  Numbering the arcs and the circles of the latter as the isotopy carries them, the same
diagram presents it, so it has the same writhes and presents a class.

## Main results

* `FiniteTypeFoundations.HasStandardEnds.exists_presents_isPresentedClass`,
  `FiniteTypeFoundations.HasWrithe.exists_isPresentedClass`,
  `FiniteTypeFoundations.exists_hasWrithe_isPresentedClass`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

variable {a c g f k : ℕ}

/-- Renumbering both ends keeps a numbered change of parametrisation. -/
theorem IsNumberedReparam.renumbered {T T' : FramedTangleB a c} (h : IsNumberedReparam T T')
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) :
    IsNumberedReparam (FiniteTypeFoundations.renumbered T σ τ)
      (FiniteTypeFoundations.renumbered T' σ τ) := by
  obtain ⟨φ, ψ, ⟨hw, hh, hp, hq⟩, hA, hC⟩ := h
  exact ⟨fun i => φ (σ i), fun j => ψ (τ j), ⟨hw, hh, fun i => hp (σ i), fun j => hq (τ j)⟩,
    fun i => hA (σ i), fun j => hC (τ j)⟩

/-- Renumbering is a change of parametrisation, so an isotopy with free ends. -/
theorem freeEndIsotopic_renumbered (T : FramedTangleB a c) (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin c)) : T.FreeEndIsotopic (FiniteTypeFoundations.renumbered T σ τ) :=
  (show T.IsReparam (FiniteTypeFoundations.renumbered T σ τ) from
    ⟨σ.symm, τ.symm, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall rfl rfl
      (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ =>
        congrArg (T.arc · t) (σ.apply_symm_apply i)⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t =>
        congrArg (T.circle · t) (τ.apply_symm_apply j)⟩),
      fun i t _ => congrArg (T.arcFrame · t) (σ.apply_symm_apply i),
      fun j t => congrArg (T.circleFrame · t) (τ.apply_symm_apply j)⟩).fixedEndIsotopic
        |>.isotopic.freeEndIsotopic

/-- The diagram of a tangle presents the tangle with components numbered afresh. -/
theorem QTangleDecomposition.Presents.renumbered {X : Type} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {S : FramedTangleB a c} (hD : D.Presents e S)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) :
    D.Presents (e.trans (Equiv.sumCongr σ.symm τ.symm))
      (FiniteTypeFoundations.renumbered S σ τ) := by
  obtain ⟨T, T₁, hb, hT, ⟨u, v, ⟨hu, hv, hu0, huw, hv0, hvh, ha, hc⟩, hua, huc⟩, F,
    ⟨⟨hw, hh, hA, hC⟩, hFa, hFc⟩, h0, h1⟩ := hD
  exact ⟨_, FiniteTypeFoundations.renumbered T₁ σ τ, isBlackboard_renumbered hb,
    hT.renumbered σ τ, ⟨u, v, ⟨hu, hv, hu0, huw, hv0, hvh, fun i => ha (σ i),
      fun j => hc (τ j)⟩, fun i => hua (σ i), fun j => huc (τ j)⟩,
    fun s => FiniteTypeFoundations.renumbered (F s) σ τ,
    ⟨⟨hw, hh, fun i => hA _, fun j => hC _⟩, fun i => hFa _, fun j => hFc _⟩,
    h0.renumbered σ τ, h1.renumbered σ τ⟩

/-- **A diagram of a tangle with standard ends presents one isotopic to it with free ends which
presents a class.** -/
theorem HasStandardEnds.exists_presents_isPresentedClass {S : FramedTangleB (g + f) k}
    (hS : HasStandardEnds S) {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S) :
    ∃ (S' : FramedTangleB (g + f) k) (x : CobordismClass g f), HasStandardEnds S' ∧
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S' ∧
      IsPresentedClass S' x ∧ S.FreeEndIsotopic S' := by
  obtain ⟨N, hN, hv, hb⟩ := S.exists_fixedEndIsotopic_normal
  obtain ⟨π, hiso, hend⟩ := exists_renumber_fixedEndIsotopic hN
  obtain ⟨σ, τ, hσ, hD'⟩ := hD.exists_renumber hiso
  obtain rfl : σ = 1 := Equiv.ext fun i => ((renumberArcs N π).arc_injective (σ i) i 0 (by simp) 0
    (by simp) ((hσ i).trans (hend (i, false)).symm)).1
  have hw : (renumberArcs N π).width = S.width ∧ (renumberArcs N π).height = S.height := by
    obtain ⟨F, hF, -, h0, h1⟩ := hiso
    obtain ⟨σ₀, τ₀, φ₀, ψ₀, hv₀, -⟩ := h0
    obtain ⟨σ₁, τ₁, φ₁, ψ₁, hv₁, -⟩ := h1
    exact ⟨(hv₀.1.trans ((hF.1.width_eq 0 1).trans hv₁.1)).symm,
      (hv₀.2.1.trans ((hF.1.height_eq 0 1).trans hv₁.2.1)).symm⟩
  let S' := renumbered (renumberArcs N π) 1 τ
  have hS' : HasStandardEnds S' := fun a b => by
    rw [← hS a b]
    have e : S'.endPoint (finSumFinEquiv a, b) = S.endPoint (finSumFinEquiv a, b) := by
      rw [← hend]
      rfl
    simp only [boxToCube, e, show S'.width = _ from hw.1, show S'.height = _ from hw.2]
  obtain ⟨x, hx⟩ := hS'.exists_isPresentedClass (fun i => hv (π i)) fun i => hb (π i)
  refine ⟨S', x, hS', ?_, hx, ?_⟩
  · convert hD'.renumbered 1 τ using 1
    exact Equiv.ext fun y => by rcases y with y | y <;> simp [Equiv.Perm.one_def]
  · exact (FramedTangleB.IsotopicB.freeEndIsotopic
      ⟨S, FramedTangleB.IsRescaling.refl S, hiso⟩).trans (freeEndIsotopic_renumbered _ 1 τ)

/-- **A tangle with given writhes is isotopic to one with the same writhes that presents a
class.** -/
theorem HasWrithe.exists_isPresentedClass {S : FramedTangleB (g + f) k}
    {Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ} (hSQ : HasWrithe S Q) :
    ∃ (S' : FramedTangleB (g + f) k) (x : CobordismClass g f),
      HasWrithe S' Q ∧ IsPresentedClass S' x ∧ S.FreeEndIsotopic S' := by
  obtain ⟨hS, D, hD, hW⟩ := hSQ
  obtain ⟨S', x, hS', hD', hx, hi⟩ := hS.exists_presents_isPresentedClass hD
  exact ⟨S', x, ⟨hS', D, hD', hW⟩, hx, hi⟩

/-- **Every symmetric integer matrix gives the writhes of a tangle that presents a class.** -/
theorem exists_hasWrithe_isPresentedClass
    (Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ) (hQ : Q.IsSymm) :
    ∃ (S : FramedTangleB (g + f) k) (x : CobordismClass g f),
      HasWrithe S Q ∧ IsPresentedClass S x := by
  obtain ⟨S, hS⟩ := exists_hasWrithe Q hQ
  obtain ⟨S', x, hS', hx, -⟩ := hS.exists_isPresentedClass
  exact ⟨S', x, hS', hx⟩

end FiniteTypeFoundations

end
