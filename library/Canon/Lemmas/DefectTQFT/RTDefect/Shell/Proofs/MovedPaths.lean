/-
Paths under a diffeomorphism that moves a row of punctures like a braid.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.MovedPaths
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap

/-!
# Paths and diffeomorphisms that move punctures like a braid

A diffeomorphism that moves a row of punctures like a braid acts on the paths between them like the
braid, in the sense of `HasRibbonBraid`.

## Main result

* `DefectTQFT.RTDefect.MovesLike.exists_path`
-/

open BordismB
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)
open scoped Topology

noncomputable section

namespace DefectTQFT.RTDefect

/-- **A diffeomorphism that moves a row of punctures like a braid** acts on loops around them like
the braid, and carries the paths straight to a puncture to the paths along its strand. -/
theorem MovesLike.exists_path {N : ℕ} (hN : 1 ≤ N) {β : BraidGroup N}
    {g : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier}
    (hg : MovesLike β g) :
    ∃ (G : C(Unmarked N, Unmarked N)) (ε : Path.Homotopic.Quotient (above N) (G (above N))),
      (∀ a, rowChart N (G a) = g (rowChart N a)) ∧
      (∀ w, ε.trans ((wordPath N w).map G) =
        (wordPath N (artinRepresentation N β w)).trans ε) ∧
      ∀ j : Fin N, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (a : Unmarked N) (γ : Path.Homotopic.Quotient (above N) a)
        (γ' : Path.Homotopic.Quotient (above N) (G a)),
          (a : OnePoint ℂ) = ((j + z : ℂ) : OnePoint ℂ) → 0 < z.im → IsOff γ → IsOff γ' →
            ε.trans (γ.map G) = (wordPath N (closedBraidLongitude.strand β j)).trans γ' := by
  obtain ⟨w, rfl, H, hbij, h0, h1, hnear⟩ := hg
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  obtain ⟨G, ε, hG, h⟩ := exists_path_of_isotopy hV (isBraidMap_exchangeWord hV w)
    (H := ⟨fun p => (rowChart N).symm (H (p.1, rowChart N p.2)), by fun_prop⟩)
    (fun t _ _ h => (rowChart N).injective ((hbij t).injective ((rowChart N).symm.injective h)))
    (fun x => (congrArg _ (h0 x)).trans ((rowChart N).symm_apply_apply _))
    fun j => (((rowChart N).continuous.tendsto _).eventually (hnear j)).mono fun x hx t =>
      congrArg (rowChart N).symm (hx t)
  exact ⟨G, ε, fun a => by rw [hG]; exact ((rowChart N).apply_symm_apply _).trans (h1 _), h⟩

end DefectTQFT.RTDefect
