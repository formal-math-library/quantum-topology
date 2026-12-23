import Canon.Geometry.Manifold.StructuredManifold.Site

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.TrialIndependenceOfD

/-- Two objects of `Man` that are both diffeomorphic to `ℝ^d` are isomorphic in `Man`. -/
def isoOfDiffeomorphicEuclidean {d : ℕ} {D D₀ : SmallSmoothManifoldCat}
    (hD : D.IsDiffeomorphicEuclidean d) (hD₀ : D₀.IsDiffeomorphicEuclidean d) : D ≅ D₀ :=
  let Φ := hD.some.trans hD₀.some.symm
  { hom := (⟨Φ, Φ.contMDiff⟩ : C^∞⟮𝓡 D.dim, D; 𝓡 D₀.dim, D₀⟯)
    inv := (⟨Φ.symm, Φ.symm.contMDiff⟩ : C^∞⟮𝓡 D₀.dim, D₀; 𝓡 D.dim, D⟯)
    hom_inv_id := ContMDiffMap.ext fun x => Φ.symm_apply_apply x
    inv_hom_id := ContMDiffMap.ext fun x => Φ.apply_symm_apply x }

/-- Independence of `D`: for any one object `D₀` of `Man` diffeomorphic to `ℝ^d`, a morphism `f`
of a structured site is a submersion with `d`-dimensional fibres iff the open embeddings
`a : V → X` over which `f` is `ι(D₀) × U → U → Y` (`U ∈ StCart`, `U → Y` an open embedding)
generate a covering sieve of `X`: the fibre of the local models may be fixed once.
Catalogue: qt-def-submersion-with-d-dimensional-fibers-in-stman. -/
theorem isSubmersion_iff_of_isDiffeomorphicEuclidean {S : StructuredManifoldSite} {d : ℕ}
    (D₀ : SmallSmoothManifoldCat) (hD₀ : D₀.IsDiffeomorphicEuclidean d) {X Y : S.C}
    (f : X ⟶ Y) :
    IsSubmersion d f ↔
      Sieve.generate (fun V (a : V ⟶ X) => StructuredManifoldSite.IsOpenEmbedding a ∧
        ∃ (U : S.C) (b : U ⟶ Y) (e : V ≅ S.embedding.obj D₀ ⨯ U),
          S.cartesian U ∧ StructuredManifoldSite.IsOpenEmbedding b ∧
            a ≫ f = e.hom ≫ prod.snd ≫ b) ∈ S.topology X := by
  unfold IsSubmersion
  refine Eq.to_iff (congrArg (fun R => Sieve.generate R ∈ S.topology X) ?_)
  funext V a
  refine propext (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨D, U, b, e, hD, hU, hb, h⟩
    refine ⟨U, b, e ≪≫ prod.mapIso (S.embedding.mapIso
      (isoOfDiffeomorphicEuclidean hD hD₀)) (Iso.refl U), hU, hb, ?_⟩
    rw [h]
    simp only [Iso.trans_hom, prod.mapIso_hom, Iso.refl_hom, Category.assoc, prod.map_snd_assoc,
      Category.id_comp]
  · rintro ⟨U, b, e, hU, hb, h⟩
    exact ⟨D₀, U, b, e, hD₀, hU, hb, h⟩

end StructuredManifoldSite.TrialIndependenceOfD
