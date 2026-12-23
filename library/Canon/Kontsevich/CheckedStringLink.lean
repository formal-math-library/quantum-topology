/-
The normalised Kontsevich integral of a pure tangle that the Århus integral uses.
-/
import Canon.Kontsevich.StringLink
import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The normalisation `Ž` of the Kontsevich integral of a string link

For a framed string link the Kontsevich integral is multiplied by the parallels of the element
`ν` of the unknot, which is the integral of the strands that close it up, and then a copy of `ν`
is joined to every strand.

## Main definitions

* `Kontsevich.parallelNu m`: the series `Δ_X ν` on `m` strands.
* `Kontsevich.checkedStringLinkIntegral T w`: the series `Ž(T)`.
-/

noncomputable section

namespace Kontsevich

open Jacobi

namespace checkedStringLinkIntegral

/-- The term of degree `d` of `ν`, the integral of the unknot with framing zero, on an oriented
interval. -/
def lineNu (d : ℕ) : TangleSpace ℂ (fun _ : Unit => SiteKind.interval) :=
  TangleSpace.connSum ℂ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl)
    (stringLinkIntegral.humpPower 1 d)
    (TangleSpace.of ℂ _ (TangleDiagram.empty Unit))

theorem lineNu_mem_degreePart (d : ℕ) :
    lineNu d ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.interval) d := by
  have h := TangleSpace.connSum_mem_degreePart ℂ (fun _ : Unit => SiteKind.interval) ()
    (Or.inl rfl) (stringLinkIntegral.humpPower_mem_degreePart 1 d)
    (TangleSpace.of_empty_mem_degreePart ℂ _)
  rwa [add_zero] at h

end checkedStringLinkIntegral

/-- The series `Δ_X ν` on `m` strands: the parallels of `ν`, the Kontsevich integral of the
unknot with framing zero, read on an oriented interval. It is the integral of the parallel
strands that close a pure tangle up to a link.

See more: bgrt-aarhus-integral-rational p.5
Convention: `ν` is `Z^fr(H)⁻¹` for the hump `H`, `Kontsevich.stringLinkIntegral.humpPower 1`, the normalised integral of the unknot; coefficients are complex. -/
def parallelNu (m : ℕ) :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.mk _ fun d =>
    ⟨parallelStrands ℂ m (checkedStringLinkIntegral.lineNu d),
      parallelStrands_mem_degreePart ℂ m (checkedStringLinkIntegral.lineNu_mem_degreePart d)⟩

/-- The normalised integral `Ž(T) = ν^{⊗X} · Δ_X ν · Z(T)` of a pure tangle `T`, that is a Morse
string link, whose strands have the framing numbers `w`, in the normalisation of Le, Murakami,
Murakami and Ohtsuki. The Kontsevich integral `Z(T)` is multiplied by `Δ_X ν`, the integral of the
closing strands, so that closing the strands up gives the integral of the closed link; then one
copy of `ν` is joined to every strand, as is done for the components of a link.

See more: bgrt-aarhus-integral-rational p.5
See more: bar-natan-lawrence-rational-surgery-formula p.40
See more: moffatt-aarhus-integral-mu p.9
Convention: domain: Morse pure tangles (`TangleB.IsStringLink`, top to bottom), their end points replacing a parenthesisation (Århus II p.4); other tangles of intervals are outside, the same formula as default; `w` the self-linking numbers; `Ž(L) = ν^{⊗X} Z(L)` of the closure, cut open, hence `Δ_X ν`; over `ℂ`. -/
def checkedStringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.mk _ fun d =>
    ⟨(List.finRange m).foldr (fun i y => stringLinkIntegral.normalize i 1 y)
      (fun e => GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w)) d, by
      induction List.finRange m generalizing d with
      | nil => exact GradedCompletion.component_mem _ _
      | cons i l ih => exact stringLinkIntegral.normalize_mem_degreePart i 1 ih d⟩

end Kontsevich

end
