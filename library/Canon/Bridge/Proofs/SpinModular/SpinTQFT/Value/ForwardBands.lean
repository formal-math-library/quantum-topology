/-
The forward formula in a connected manifold with the copies of bands.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandThreading
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Forward
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.SurgeryGluing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique

/-!
# The forward formula along bands

In a connected manifold the sum over the classes twisted on a link of their spin values, each
times the signs of the class on curves of frames along bands off the link, is the combination of
the invariants of the link with the copies of the bands by the coefficients of the fermion colour.

## Main results

* `Canon.SpinModular.IsSpinRoot.finsum_prod_sign_mul_eq_sum_copies`
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue)

variable {r : ℕ} {a : ℂˣ} {M : ClosedOrientedManifold 3}

/-- **The forward formula along bands.** -/
theorem IsSpinRoot.finsum_prod_sign_mul_eq_sum_copies [ConnectedSpace M.carrier]
    (ha : IsSpinRoot r a) (L : FramedLink (𝓡 3) M.carrier) {n : ℕ}
    {e : Fin n → ℝ × ℝ → M.carrier} (he : Skein.IsBandFamily (𝓡 3) e)
    (hd : ∀ c s u, |u| ≤ 1 → e c (s, u) ∉ L.image)
    {γ : Fin n → C(Circle, ↥(framesOver M.orientation L.imageᶜ))}
    (hγ : ∀ c, IsBandFrameCurve (bandCoreLink he) c
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver M.orientation L.imageᶜ), PositiveFrames M.orientation 3)).comp (γ c)))
    {z : OffClass M.orientation L.image → ℂ}
    (hz : ∀ s : OffClass M.orientation L.image, HasTurnValue (1 : ZMod 2) s → IsTwistedClass s →
      IsSpinPairValue r a M.orientation L (fun _ => X) (fun _ => 1) s (z s))
    (Ls : (Fin n → ℕ) → FramedLink (𝓡 3) M.carrier)
    (hLs : ∀ i, (Ls i).support = L.support ∪ ⋃ c, ⋃ j : Fin (i c),
      range (bandLongitude (𝓡 3) (e c) (copyHeight (i c) j)))
    (v : (Fin n → ℕ) → ℂ) (hv : ∀ i, M.IsPairValue (2 * r) a (Ls i) (v i)) :
    ∑ᶠ s ∈ {s : OffClass M.orientation L.image | HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s},
        (∏ c, paritySign (1 + s (closedCurveClass (γ c)))) * z s =
      ∑ i ∈ Fintype.piFinset fun _ => (fermionColour r).support,
        (∏ c, (fermionColour r).coeff (i c)) * v i := by
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact ha.primitive
  obtain ⟨F, τ, ψ, σ, hτ, g⟩ := exists_isSurgeryGluing M
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional hp hA hτ
  have hdis : Disjoint L.image (bandCoreLink he).image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨c, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact hd c t 0 (by simp) hx
  refine (ha.apply_fermionLoops_eq_sum hτ g hΦ hdis (fun _ => hasParity_X) hγ hz).symm.trans ?_
  refine Eq.trans (congrArg Φ
    (SkeinModule.threadEach_union_bandCoreLink L he hd hdis (fermionColour r) Ls hLs)) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, (hv i).eq_apply hp hA hτ g hΦ]

end Canon.SpinModular

end
