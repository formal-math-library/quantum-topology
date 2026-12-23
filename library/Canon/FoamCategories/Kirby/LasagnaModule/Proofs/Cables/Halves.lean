/-
The values at halves of the Kirby colour as pieces of cabled homology.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Backward
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.DotMotion
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Forward

/-!
# Halves of the Kirby colour are pieces of cabled homology

The isomorphisms of the targets carry the relators of the halves and those of cabled homology into
one another, so the value at the halves of a parity is the piece of cabled homology at its class.

## Main results

* `FoamCat.KirbyColour.nonempty_halves_equiv_cabledPiece`: the comparison.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
  {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
  {Φ : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}

/-- **The value at the halves of a parity is the cabled homology at its class.** -/
theorem nonempty_halves_equiv_cabledPiece (hA : A.IsKhRTwo)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)
    (hF : A.IgnoresSweptFields T.toSphere) (hU : HasUniqueGeneratorShells A T) (hx : A.IsDot x)
    (hH : HasDottedHandles A T x) (hΦ : IsCablingFunctor A T Φ d)
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (a : Fin n → Fin 2) (p : ℤ × ℤ) :
    Nonempty (((Ψ ⋙ GradedObject.eval p).obj fun l => kirbyColourPart k (a l).val) ≃ₗ[k]
      ↥(CabledHomology.gradedPiece A T.toSphere (fun i => ((a i).val : ℤ))
        (p - d fun i => ((a i).val : ZMod 2)))) := by
  obtain ⟨η, hbirth, -, hdot⟩ := hΦ.exists_operatorIso hU hH
  have hα : ∀ l, ((a l).val : ℤ) = 0 ∨ ((a l).val : ℤ) = 1 := fun l => by
    have := (a l).isLt
    omega
  have hw : classWindings (fun i => ((a i).val : ℤ)) = fun l => (a l).val :=
    funext fun l => Int.natAbs_natCast _
  have hq : (p - d fun i => ((a i).val : ZMod 2)) =
      p - d fun l => (classWindings (fun i => ((a i).val : ℤ)) l : ZMod 2) := by rw [hw]
  obtain ⟨e, he⟩ := exists_indexIso hfac (Φ := Φ) hα hq η
  have hD := dotsAtTargets T hfac Even.zero x
  obtain ⟨E⟩ := nonempty_partsValue_equiv_cabledPiece Φ p hΨ e
    (fun z hz => pickedProj_mem_span_cableRelators hfac e hα hq η he hbirth hdot hF hU hH hD hΦ
      hA hx hz)
    fun y hy => pickedIncl_mem_span_cabledRelators hfac hF hU hx hD hα η hbirth hdot e he hy
  rw [hw] at E
  exact ⟨E.trans (LinearEquiv.ofEq _ _ (gradedPiece_eq_span_cableIndex A T.toSphere _ _).symm)⟩

end FoamCat.KirbyColour

end
