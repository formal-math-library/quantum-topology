/-
The outgoing ends under orientation-preserving diffeomorphisms of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The outgoing ends under diffeomorphisms of bordisms

An orientation-preserving diffeomorphism of bordisms which carries one outgoing end to the other
by a diffeomorphism of the closed manifolds preserves their orientations: by the uniqueness of
collars it may be taken to be the product of the half line with that diffeomorphism near the end.

## Main results

* `BordismB.preserves_of_outEnd_comp_eq`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {W : BordismB M N} {W' : BordismB M' N'}

/-- The map of the outgoing ends induced by an orientation-preserving diffeomorphism preserves
orientation. -/
theorem preserves_of_outEnd_comp_eq (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) (e : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (he : ∀ y, ψ (W.outEnd y) = W'.outEnd (e y)) :
    N.orientation.Preserves N'.orientation e := fun y => by
  -- the two collars of the end of `W'`
  let P := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e
  let c' : EuclideanHalfSpace 1 × N.carrier → W'.carrier := W'.outCollar ∘ P
  have hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c' := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier (P.isLocalDiffeomorph p)
      (W'.isLocalDiffeomorph_outCollar _)
  have : IsManifold (𝓡∂ (m + 1)) 1 W'.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Φ, ε, hε, hΦ, -, hΦo⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.outCollar) (c' := c')
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_outCollar) hc' (W'.injective_outCollar.comp P.injective) he
  have hΦW := hΦo W'.orientation
    (W'.orientation.comap c' (hc'.contMDiff.of_le (by simp)) fun p =>
      ((hc' p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (Manifold.Orientation.preserves_comap _ _ _ _)
  set p₀ : EuclideanHalfSpace 1 × N.carrier := (Manifold.halfLineMk 0, y)
  have hrev : (halfLine.prod N.orientation).PreservesAt (-W'.orientation) (Φ ∘ ψ ∘ W.outCollar)
      p₀ :=
    ((hψ.diffeomorph_trans hΦW) (W.outCollar p₀)).neg.comp (W.reverses_outCollar p₀)
      ((ψ.trans Φ).contMDiff.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_outCollar p₀).mdifferentiableAt (by simp))
  have hopen : ∀ᶠ p in 𝓝 p₀, Manifold.halfLineCoord p.1 < ε :=
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by simpa [p₀, Manifold.halfLineCoord_mk_of_nonneg le_rfl] using hε))
  have hP : (halfLine.prod N.orientation).PreservesAt (halfLine.prod N'.orientation)
      (Prod.map id e) p₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := W'.outCollar)
      (W'.reverses_outCollar _) (hrev.congr_of_eventuallyEq (hopen.mono fun p hp => hΦ p hp))
      ((W'.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      (P.contMDiff.mdifferentiable (by simp) _)
  rcases Manifold.Orientation.preservesAt_or_neg N.orientation N'.orientation
    (f := e) (x := y) (e.mfderivToContinuousLinearEquiv (by simp) y).bijective with h | h
  · exact h
  · have h' := Manifold.Orientation.PreservesAt.prodMap (p := p₀)
      (Manifold.Orientation.preservesAt_id halfLine p₀.1) h mdifferentiableAt_id
      (e.contMDiff.mdifferentiable (by simp) _)
    rw [Manifold.Orientation.prod_neg] at h'
    exact absurd h' hP.not_neg

end BordismB

end
