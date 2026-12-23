/-
The key chain is a chained link of unknots.
-/
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering
import Canon.Lemmas.Knot.KeyChainRound
import Canon.Lemmas.Knot.MeridianKeys
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.ChainedLink

/-!
# The key chain as a chained link

The keys of the key chain are meridians of its circle, so the key chain is the chained link of
unknots along a star.

## Main results

* `ChernSimons.SeifertStar.isChainedLink_keyChain`: the key chain is chained along a star.
* `ChernSimons.SeifertStar.isChainedLink_perm`: the components may be numbered in another way.
-/

open Metric Knot Knot.MeridianKeys
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SeifertStar

variable {n : ℕ}

/-- A chained link stays one under an isotopy. -/
theorem isChainedLink_of_isotopicB {G : SimpleGraph (Fin n)}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L'.IsotopicB L)
    (hL : Plumbing.IsChainedLink G L) : Plumbing.IsChainedLink G L' := by
  obtain ⟨hG, K, σ, hK, hstep⟩ := hL
  exact ⟨hG, K, σ, h.trans hK, hstep⟩

/-- A link of space with a meridian added is chained along the tree with a leaf added. -/
theorem isChainedLink_of_hasMeridian {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {j : Fin n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} (h : L.HasMeridian j L')
    {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin (n + 1))}
    (hL : Plumbing.IsChainedLink G L.toSphere) (hG' : G'.IsTree)
    (hadj : ∀ a b, G.Adj a b → G'.Adj a.castSucc b.castSucc)
    (hj : G'.Adj j.castSucc (Fin.last n)) : Plumbing.IsChainedLink G' L'.toSphere := by
  obtain ⟨hc, T, -, hm⟩ := h
  have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  have e : L'.toSphere = (T.squash (fun _ => 3) h3).withMeridianLink j := Link.ext fun a t => by
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [Tube.withMeridianLink_last, Tube.squash_apply, Tube.radialShrink_three_exp]
      exact hm t
    · rw [Tube.withMeridianLink_castSucc]
      exact congrArg stereoInv (hc a t)
  rw [e]
  exact FurtherTheorems.PlumbedSurgery.isChainedLink_withMeridianLink hL _ j hG' hadj hj

/-- The unit circle with meridian circles is the chained link of a star. -/
theorem isChainedLink_keys : ∀ {m : ℕ} {θ : Fin m → ℝ} (hθ : Apart θ)
    (hr : IsSmall fun _ : Fin m => (1 / 2 : ℝ)) {G : SimpleGraph (Fin (m + 1))},
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0)) →
      Plumbing.IsChainedLink G (keys θ _ 0 hθ hr).toSphere
  | 0, θ, hθ, hr, G, hG => by
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨.of_subsingleton, _, 1, .refl _, fun i => ⟨fun _ => ?_, fun h => absurd (by omega) h⟩⟩
    refine Link.IsotopicB.of_eq (Link.ext fun a t => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  | m + 1, θ, hθ, hr, G, hG => by
    obtain ⟨r, c, hr₁, h₁, h₂, hmer⟩ := exists_hasMeridian_keys
      (θ := fun i => θ i + -θ (Fin.last m)) (hθ.add_const _) (by simp)
    refine isChainedLink_of_isotopicB ((isotopicB_add_const hθ hr _).trans
      (isotopicB_radii (hθ.add_const _) hr hr₁)).toSphere
      (isChainedLink_of_hasMeridian hmer (isChainedLink_keys h₁ h₂ (G := G.comap Fin.castSucc)
        fun x y => ?_) (Plumbing.isTree_of_parent G (fun _ => 0) (fun x hx => by omega)
          fun x y => ?_) (fun _ _ h => h) ((hG _ _).2 ⟨?_, Or.inl rfl⟩))
    · rw [SimpleGraph.comap_adj, hG, Fin.castSucc_inj.ne, ← Fin.castSucc_zero, Fin.castSucc_inj,
        Fin.castSucc_inj]
    · rw [hG, ne_eq, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_zero]
      omega
    · exact (Fin.castSucc_lt_last _).ne

/-- **The key chain is the chained link of a star.** -/
theorem isChainedLink_keyChain {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0)) :
    Plumbing.IsChainedLink G (keyChain m).toSphere := by
  rw [keyChain_eq_keys m (fun i j hij k hk => hij (KeyChainRound.eq_of_angle_sub_eq (k := k) hk))
    fun _ => by norm_num]
  exact isChainedLink_keys _ _ hG

/-- The components of a chained link may be numbered in another way. -/
theorem isChainedLink_perm {G : SimpleGraph (Fin n)}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : Plumbing.IsChainedLink G L)
    (σ : Equiv.Perm (Fin n)) :
    Plumbing.IsChainedLink (G.comap σ) (L.sublink σ.toEmbedding) := by
  obtain ⟨hG, K, τ, hK, hstep⟩ := h
  refine ⟨(SimpleGraph.Iso.comap σ G).isTree_iff.2 hG, K.sublink σ.toEmbedding, τ.trans σ.symm,
    hK.sublink _, fun i => ?_⟩
  have hc : ∀ j, (K.sublink σ.toEmbedding).component ((τ.trans σ.symm) j) = K.component (τ j) :=
    fun j => Link.ext fun _ t => congrArg (fun x => K x t) (σ.apply_symm_apply (τ j))
  rw [hc]
  refine ⟨(hstep i).1, fun hi => ?_⟩
  obtain ⟨T, j, hj, hT⟩ := (hstep i).2 hi
  refine ⟨T.copy _ fun x t => congrArg (fun x => K x t) (σ.apply_symm_apply (τ _)), j, ?_, hT⟩
  simpa using hj

end ChernSimons.SeifertStar

end
