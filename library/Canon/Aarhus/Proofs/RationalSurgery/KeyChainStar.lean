/-
The key chain is a star of meridians.
-/
import Canon.Aarhus.Proofs.RationalSurgery.TreeLink
import Canon.Lemmas.Knot.KeyChainRound
import Canon.Lemmas.Knot.MeridianKeys
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique

/-!
# The key chain is a star of meridians

Adding meridians to the unit circle one by one gives, up to isotopy, the key chain, so its
integrals and linking matrices are those of the star.

## Main results

* `Aarhus.IsTreeLink.of_isotopicB`: invariance under isotopy.
* `Aarhus.isTreeLink_keyChain`: the key chain.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open ChordDiagram Kontsevich Knot.MeridianKeys

/-- Being a tree link depends on the isotopy class alone. -/
theorem IsTreeLink.of_isotopicB {H : Space.Completed ℂ 2} {N : ℕ}
    {par : (j : Fin N) → Fin (j.val + 1)}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1)} (hL : IsTreeLink H par L)
    (h : L.IsotopicB L') : IsTreeLink H par L' := fun a => by
  refine ⟨?_, (linkingMatrix_toSphere_eq h a).trans (hL a).2⟩
  obtain ⟨D, hD, hDm⟩ := L'.exists_isotopic_isMorse
  rw [← (hL a).1, framedLinkIntegral_eq_finalFramedIntegral ⟨L', a⟩ hD hDm,
    framedLinkIntegral_eq_finalFramedIntegral ⟨L, a⟩ (h.trans hD) hDm]

variable (H : Space.Completed ℂ 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            Space.Completed.connectedSum (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
              (Space.Completed.graft i H (framedLinkIntegral L)))

include hI in
/-- Keys at any angles form a star. -/
theorem isTreeLink_keys :
    ∀ {m : ℕ} (θ : Fin m → ℝ) (hθ : Apart θ) (hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ)),
      IsTreeLink H (fun _ : Fin m => 0) (keys θ _ 0 hθ hr)
  | 0, θ, hθ, hr => by
    refine (isTreeLink_hump H _).of_isotopicB
      ((Invariance.unknot_isotopic_hump).symm.trans ?_)
    rw [show keys θ _ 0 hθ hr = Knot.unknot from Knot.Link.ext fun a t => by
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a
      rfl]
    exact Knot.Link.IsotopicB.refl _
  | m + 1, θ, hθ, hr => by
    set θ' : Fin (m + 1) → ℝ := fun i => θ i + -θ (Fin.last m)
    obtain ⟨r, c, hr', h, h', hmer⟩ :=
      exists_hasMeridian_keys (θ := θ') (hθ.add_const _) (by simp [θ'])
    have hK : IsTreeLink H (initTree fun _ : Fin (m + 1) => 0) (keys (Fin.init θ') _ 0 h h') :=
      isTreeLink_keys (Fin.init θ') h h'
    obtain ⟨L', L₂, hiso, hmer₂, hL₂⟩ := IsTreeLink.exists_succ H hI _ hK
    have h₂ : L₂.IsotopicB (keys θ' r c (hθ.add_const _) hr') :=
      hmer₂.isotopicB hiso.symm hmer
    refine hL₂.of_isotopicB (h₂.trans ?_)
    exact (isotopicB_radii (hθ.add_const _) hr' hr).trans
      (isotopicB_add_const hθ hr _).symm

include hI in
/-- **The key chain is a star.** -/
theorem isTreeLink_keyChain (n : ℕ) :
    IsTreeLink H (fun _ : Fin n => 0) (Knot.keyChain n) := by
  have hθ : Apart fun i : Fin n => 2 * Real.pi * (i : ℕ) / n := fun i j hij k hk =>
    hij (Knot.KeyChainRound.eq_of_angle_sub_eq (k := k) hk)
  have hr : IsSmall fun _ : Fin n => (1 / 2 : ℝ) := fun _ => by norm_num
  rw [keyChain_eq_keys n hθ hr]
  exact isTreeLink_keys H hI _ hθ hr

end Aarhus

end
