/-
The saddle that merges two like parallels of a cable, with its map.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FramedShells
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Saddle
import Canon.Lasagna.SphereProduct.Proofs.Exchange.SaddleEnd
import Canon.Lasagna.SphereProduct.Proofs.Exchange.SaddleExists
import Canon.Lasagna.SphereProduct.Proofs.LikePair.SaddleCover

/-!
# The saddle of two like parallels

Two like parallels of a component are merged at one of their two crossings.  The cobordism is given
at each time by equations, it is the surface of a diagram out of the cable, and the map of this
diagram does not see the exchange of the two parallels.

## Main results

* `StatementNotions.LikePair.exists_saddleSide`: the cobordism and the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Lasagna

noncomputable section

namespace StatementNotions.LikePair

variable {n m m' : ℕ} {q : Fin n → ℕ} {j : Fin n} {s b d a : ℝ} {ρ : ℝ → ℂ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

/-- **The saddle that merges two like parallels**: a cobordism with the points of the double cover,
and a diagram out of the cable over it whose map does not see the exchange of the two. -/
theorem exists_saddleSide {k : Type} [Field k] {A : Theory.{0} k 2}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T.toSphere l) (hq : q j = 2)
    {π : CablePerm ((q, 0) : (Fin n → ℕ) × (Fin n → ℕ))}
    (hπ : π.onStrands = Equiv.swap ⟨j, .inl ⟨0, by simp [hq]⟩⟩ ⟨j, .inl ⟨1, by simp [hq]⟩⟩)
    (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) (hd' : d < Real.pi) (ha0 : a ≠ 0)
    (ha : |a| < Real.pi / 4) (h0 : bump s b (b - 2 * d) = 0) (hρ : ContDiff ℝ ∞ ρ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d a θ) (hadd : ∀ θ, ρ (θ + 2 * Real.pi) = -ρ θ)
    (hX : IsFramedMirror (cable T.toSphere (q, 0)) X)
    (h : ∀ k, (∃ i ≠ j, ∃ x < q i, ∀ t, Y.mirror k t = T i (t, (copyRadius x : ℂ))) ∨
      ∀ t, Y.mirror k t = T j (2 * t, 7 / 12 + turnedRoot b d a ρ (2 * t)))
    (hrest : ∀ i ≠ j, ∀ x < q i, ∃ k, ∀ t, Y.mirror k t = T i (t, (copyRadius x : ℂ)))
    (hcurve : ∃ k, ∀ t, Y.mirror k t = T j (2 * t, 7 / 12 + turnedRoot b d a ρ (2 * t))) :
    ∃ S : Knot.LinkCobordism X Y, (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔
        Knot.stereoInv (Knot.mirrorMap x) ∈
          coverLevel T.toSphere (q, 0) j (saddleCover s b d a) t) ∧
      ∃ (J : SphereLink) (E : Diagram (fun _ : Unit => cable T.toSphere (q, 0)) J),
        IsFramedMirror J Y ∧ E.IsShellOf S ∧
          ∀ v, A.totalMap E (A.permMap (hfac (q, 0)) π v) = A.totalMap E v := by
  have hG := isBraidCover_saddleCover hs hs1 ha0 ha h0 hρ hsq hadd
  have hGs := contDiff_saddleCover hs hs1 (b := b) (d := d) (A := a)
  have hreg := fun (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) (θ : ℝ) (h : saddleCover s b d a (t, θ) = 0) =>
    surjective_fderiv_saddleCover hs hs1 hd hd' ha0 ha h0 h
  obtain ⟨S, hS⟩ := exists_saddleCobordism hq hG hGs hreg hX
    (mem_coverLevel_one_iff hG h hrest hcurve) (exists_forwards_of_curves hG.contDiff_root h)
  obtain ⟨J, E, hJ, hE, hEc⟩ := exists_saddleDiagram hq hG hGs hreg hX hS
  refine ⟨S, hS, J, E, hJ, hE, fun v => ?_⟩
  have key := Theory.totalMap_comp_permMap_of_isBraidCover hI hfac hG (c := (q, 0)) (σ := π) hq rfl
    (fun x hx => ?_) (fun x hx => ?_) E hE.1 hEc
  · exact DFunLike.congr_fun key v
  · obtain ⟨i, x | x⟩ := x
    · obtain rfl : i = j := hx
      obtain ⟨x, hx'⟩ := x
      have hx2 : x < 2 := hq ▸ hx'
      rw [hπ]
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
      · rw [Equiv.swap_apply_left]
        simp
      · rw [Equiv.swap_apply_right]
        simp
    · exact x.elim0
  · rw [hπ]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (congrArg Sigma.fst e))
      fun e => hx (congrArg Sigma.fst e)

end StatementNotions.LikePair

end
