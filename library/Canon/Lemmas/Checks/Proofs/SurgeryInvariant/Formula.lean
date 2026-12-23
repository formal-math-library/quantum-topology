/-
The invariant of a 3-manifold with a framed link by surgery on a framed link of the 3-sphere.
-/
import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Bridge.Proofs.Export.TQFT.SphereBracket
import Canon.FoamCategories.Kirby.FramedTube

/-!
# The surgery formula for the invariants of pairs

Let `M` be the result of surgery on a framed link `L` of the 3-sphere, and let `b` be annuli beside
the solid tori of `L`.  The invariant of `M` with the framed link that `b` becomes in `M` is
`η ^ (1 + n(L)) κ ^ (-σ(L)) ⟨ω, …, ω, b⟩`, the last factor being a value of the Kauffman bracket in
the skein module of the 3-sphere.

## Main results

* `Checks.SurgeryInvariant.isPairValue_iff`
-/

open scoped Manifold ContDiff
open Metric Polynomial Skein WRT

noncomputable section

namespace Checks.SurgeryInvariant

/-- **The surgery formula for the invariants of pairs** (detcherry-kalfagianni-yang-tv-volume p. 7,
Definition 2.1).  Surgery on a framed link `L` of the 3-sphere, along a tube `T` that gives its
framings, carries the annuli `b` outside the tube to a framed link `Λ` in `M`.  The invariant of
`(M, Λ)` at a root of unity of order `2p` is `η ^ (1 + n(L)) κ ^ (-σ(L))` times the Kauffman bracket
of `b` together with `L` coloured by the Kirby colour. -/
theorem isPairValue_iff {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T) {M : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
    (hg : IsSurgeryAlong T M.orientation g) {l : ℕ}
    {b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : IsBandFamily (𝓡 3) b)
    (hbT : ∀ j q, |q.2| ≤ 1 → b j q ∉ T.closedTube) {Λ : FramedLink (𝓡 3) M.carrier}
    (hΛ : (Λ : Set M.carrier) = g '' bandSet b) {z : ℂ} :
    IsPairValue p A M.carrier M.orientation Λ z ↔
      z • SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅ =
        (eta p A ^ (1 + k) * kappa p A ^ (-L.surgerySignature)) •
          threadFamily (Manifold.sphereOrientation 3) A
            (Fin.append (fun _ : Fin l => (X : ℂ[X]))
              fun _ : Fin k => twistedColor A (levelColours p) 0)
            (Fin.append b fun i q => T.periodOne i (q.1, (q.2 : ℂ))) := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨Φ, hΦ, hΦb⟩ := Export.exists_surgeryPairFunctional_sphere hp hA T hT hg
  rw [← hΦb l b hb hbT Λ hΛ]
  refine ⟨fun h => by rw [hΦ Λ z h], fun h => ?_⟩
  obtain ⟨y, hy⟩ := exists_isPairValue M.toOther p A Λ
  rwa [Export.smul_mk_empty_sphere_injective A _ h, ← hΦ Λ y hy]

end Checks.SurgeryInvariant
