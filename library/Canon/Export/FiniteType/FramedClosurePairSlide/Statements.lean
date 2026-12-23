/-
The handle slide over the last strand of a framed braid.
-/
import Canon.Bordism.Basic
import Canon.Braid.Pure
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Export.FiniteType.StrandInclusion
import Canon.Kirby.Moves
import Canon.Kirby.SlideFraming
import Canon.Kirby.Surgery

/-!
# A slide over the last strand

The component of the last but one strand slides over the component of the last strand, and the
class of the closed framed braid stays the same.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- Let `X` be a braid on `n + 1` strands beside a straight last strand, `u` a word on `n`
letters and `φ` integers at the `n + 2` strands. The outer loop of `u` sends the letter `i` to the
loop of the last strand around the strand `i`; the pair loop sends it to the loop of the strand
`n` around `i` followed by that of the last strand, so that the two run together. When `φ` is
constant on the components, the closure `L` of `X` times the outer loop, framed by `φ`, exists.
For every such `L` the closure of `X` times the pair loop times `σ_n ^ (2 * φ last)`, with the
framings that the slide of the component of the strand `n` over the last component gives, exists,
is Kirby equivalent to `L` and has the same closed oriented 3-manifolds by surgery.

Catalogue: qt-thm-w-export-closureclass-pairslide
Convention: positions and generators count from 0; the loop around the strand `i` is `Braid.PureBraidGroup.A`; the two components run along the braid, so the band respects both orientations; the class of a framed closure is its Kirby class; a labelling not constant on the components has no closure. -/
theorem framedBraidClosure_pairSlide (n : ℕ) (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    (φ : Fin (n + 2) → ℤ) :
    let outer : BraidGroup (n + 2) := strandInclusion (n + 1) X *
      FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))) u
    let pair : BraidGroup (n + 2) := strandInclusion (n + 1) X *
      FreeGroup.lift (fun i : Fin n =>
        strandInclusion (n + 1) (PureBraidGroup.A i.castSucc (Fin.last n)) *
          PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))) u *
      BraidGroup.σ (n := n + 2) ⟨n, by omega⟩ ^ (2 * φ (Fin.last (n + 1)))
    ((∀ p q, (BraidGroup.toPerm (n + 2) outer).SameCycle p q → φ p = φ q) →
      ∃ (m : ℕ) (g : Fin (n + 2) → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough outer g L.toLink ∧
           ∀ p, L.framing (g p) = φ p)) ∧
      ∀ (m : ℕ) (g : Fin (n + 2) → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough outer g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) →
          let ψ : Fin (n + 2) → ℤ :=
            Kirby.slideFraming L (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) ∘ g
          (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
              (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
            (IsBraidClosureThrough pair g' L'.toLink ∧
               ∀ p, L'.framing (g' p) = ψ p)) ∧
          (∀ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
              (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
            (IsBraidClosureThrough pair g' L'.toLink ∧
               ∀ p, L'.framing (g' p) = ψ p) → Kirby.Equivalent L' L) ∧
          ∀ M : BordismB.ClosedOrientedManifold 3,
            (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
                (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
              (IsBraidClosureThrough pair g' L'.toLink ∧
                 ∀ p, L'.framing (g' p) = ψ p) ∧
                Kirby.IsSurgery L' M.carrier M.orientation) ↔
              ∃ (m₁ : ℕ) (g₁ : Fin (n + 2) → Fin m₁)
                (L₁ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₁),
              (IsBraidClosureThrough outer g₁ L₁.toLink ∧
                 ∀ p, L₁.framing (g₁ p) = φ p) ∧
                Kirby.IsSurgery L₁ M.carrier M.orientation :=
  sorry

end Export
