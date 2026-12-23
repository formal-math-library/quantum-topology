/-
Mapping tori of finite order diffeomorphisms of surfaces, transferred to the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.MappingTorus
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.Basic

/-!
# Mapping tori of finite order diffeomorphisms of surfaces in the other part of the library

The data of a mapping torus of a diffeomorphism of finite order of a closed oriented surface, in
any universe, gives the same data in the other part of the library, on copies of the two manifolds.

## Main results

* `Manifold3.IsMappingTorusQuotient.exists_finiteOrder_other`: the transferred data, with an
  orientation preserving diffeomorphism of the mapping tori.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A mapping torus of a diffeomorphism of finite order of a closed oriented surface of genus `g`
is diffeomorphic, preserving orientation, to a mapping torus of the other part of the library of such a
diffeomorphism. -/
theorem IsMappingTorusQuotient.exists_finiteOrder_other {oS : Manifold.Orientation (𝓡 2) S}
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) {f : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S} (hf : oS.Preserves oS f)
    {m : ℕ} (hm : ∀ x, f^[m] x = x) {o : Manifold.Orientation (𝓡 3) M} {p : S × ℝ → M}
    (hp : IsMappingTorusQuotient (𝓡 3) f p)
    (hpo : (oS.prod realLineOrientation).Preserves o p) :
    ∃ (T : Canon.ClosedOrientedManifold 2) (f' : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
      (N : Canon.ClosedOrientedManifold 3) (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier),
      Canon.IsSurfaceOfType g 0 T.carrier ∧
      Canon.IsOrientationPreserving T.orientation T.orientation f' ∧
      (f'.toEquiv : Equiv.Perm T.carrier) ^ m = 1 ∧
      o.Preserves (Manifold.Orientation.ofOther N.orientation) Ψ ∧
      Canon.IsMappingTorus N f' := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨T, Φ, hΦ⟩ :=
    oS.exists_closedOrientedManifold_other (m := 2) finrank_euclideanSpace_fin
  obtain ⟨N, Ψ, hΨ⟩ :=
    o.exists_closedOrientedManifold_other (m := 3) finrank_euclideanSpace_fin
  refine ⟨T, Φ.symm.trans (f.trans Φ), N, Ψ,
    (hS.of_homeomorph Φ.toHomeomorph).isSurfaceOfType_other, ?_,
    toEquiv_conj_pow_eq_one Φ hm, hΨ, hp.isMappingTorus_other hpo Φ hΦ Ψ hΨ⟩
  rw [← Manifold.Orientation.preserves_ofOther_iff]
  exact hΦ.diffeomorph_symm.diffeomorph_trans (hf.diffeomorph_trans hΦ)

end Manifold3
