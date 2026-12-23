/-
Diffeomorphism invariance of skein lasagna modules, and their value on the 4-ball: statements.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.SkeinModule
import Canon.Lasagna.Transport

/-!
# Invariance and the 4-ball

An orientation-preserving diffeomorphism induces an isomorphism of skein lasagna modules, and the
skein lasagna module of the 4-ball with a link in its boundary is the link homology of the link.
-/

open scoped Manifold ContDiff DirectSum
open Metric

namespace Lasagna

/-- **Diffeomorphism invariance of the skein lasagna module.**  Let `N ≥ 1`.  Functorial `gl_N`
Khovanov–Rozansky homology over `ℤ`, defined for links in boundaries of balls and for surfaces in
balls with sub-balls removed, exists.  Let `A` be it, or any other lasagna algebra over a
commutative ring `R`, let `W`, `W'` be oriented smooth 4-manifolds with framed oriented links `bd`,
`bd'` in their boundaries, and let `f : W → W'` be an orientation-preserving diffeomorphism that
carries `bd` to `bd'`.  Then every filling of `(W, bd)` has an image under `f`, and there is a
linear isomorphism of the skein lasagna modules that sends the class of each labelled filling to
the class of its image with the same labels and maps the part of each bidegree onto the part of the
same bidegree.

Catalogue: qt-thm-w-diffeomorphism-invariance-of-the-gl-n-skein-lasa

First proved or stated (we believe): Morrison, Walker, Wedrich (2019), Invariants of 4-manifolds from Khovanov-Rozansky link homology.
See more: mww-invariants-4-manifolds p.27
Convention: `KhR_N` is a lasagna algebra over `ℤ` with `FoamCat.IsFoamKhRAlgebra`; its existence is part of the claim, and the invariance is stated for every lasagna algebra over every commutative ring, so for `KhR_N`; links are framed and may be empty; compactness of the manifolds is not needed. -/
theorem skeinModule_diffeomorph_invariance {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ {R : Type} [CommRing R] (A : Theory.{0} R N) {W W' : Type} [TopologicalSpace W] [T2Space W]
      [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W']
      [T2Space W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W')
      (bd : OrientedFramedLink (𝓡∂ 4) W) (bd' : OrientedFramedLink (𝓡∂ 4) W')
      (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'), o.Preserves o' f → bd.IsMappedTo f bd' →
    ∃ Φ : SkeinModule A o bd ≃ₗ[R] SkeinModule A o' bd',
      (∀ p, Submodule.map (Φ : SkeinModule A o bd →ₗ[R] SkeinModule A o' bd')
          (SkeinModule.gradedPiece A o bd p) = SkeinModule.gradedPiece A o' bd' p) ∧
      (∀ F : LabelledFilling A o bd, ∃ G : Filling o' bd' F.link,
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface) ∧
      ∀ (F : LabelledFilling A o bd) (G : Filling o' bd' F.link),
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface →
        Φ (SkeinModule.mk F) =
          SkeinModule.mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩ :=
  sorry

/-- **The skein lasagna module of the 4-ball.**  Let `N ≥ 1`.  Functorial `gl_N`
Khovanov–Rozansky homology over `ℤ`, defined for links in boundaries of balls and for surfaces in
balls with sub-balls removed, exists.  Let `A` be one, let `(W, o)` be the unit 4-ball with
inclusion `j`, let `L` be a framed oriented link in `S³` and `bd` the same link in `∂W`.  For each
`0 < r < 1` there is a filling of `(W, bd)` with the ball of radius `r` and the product cylinder
over `L` outside it, and for each such filling `F` labelling its ball gives an isomorphism
from the link homology of `L` onto the skein lasagna module, carrying the part of each bidegree
onto the part of the same bidegree.

Catalogue: qt-thm-w-the-skein-lasagna-module-of-the-4-ball-is-khovan

First proved or stated (we believe): Morrison, Walker, Wedrich (2019), Invariants of 4-manifolds from Khovanov-Rozansky link homology.
See more: mww-invariants-4-manifolds p.28
Convention: `KhR_N` is a lasagna algebra over `ℤ` with `FoamCat.IsFoamKhRAlgebra`; its existence is part of the claim, and the isomorphism is stated for each one; links and surfaces are framed, the cylinder by the link's field scaled along rays. -/
theorem skeinModule_unitBall_eq_linkHomology {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A → ∀ {W : Type} [TopologicalSpace W]
      [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4)), IsUnitBall o j →
    ∀ (L : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (bd : OrientedFramedLink (𝓡∂ 4) W)
      (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))), bd.IsMappedTo j K →
      L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4))) K →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (D : Diagram (fun _ : Unit => L) L)
      (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial ∧
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) ∧
    ∀ (D : Diagram (fun _ : Unit => L) L) (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial →
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface →
      ∃ Φ : (⨁ p, A.space L p) ≃+ SkeinModule A o bd,
        (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
          SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
        ∀ p, Φ '' Set.range (DirectSum.of (fun p => A.space L p) p) =
          SkeinModule.gradedPiece A o bd p :=
  sorry

end Lasagna
