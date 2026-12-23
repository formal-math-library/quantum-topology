/-
Khovanov–Rozansky homology as a functor on links in boundaries of 4-balls: statement.
-/
import Canon.FoamCategories.Ball.Bigraded
import Canon.FoamCategories.Ball.Standard
import Canon.Knot.CobordismCategory
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.AlgebraicTopology.EulerCharacteristic

/-!
# Functoriality of Khovanov–Rozansky homology in boundaries of 4-balls

Khovanov–Rozansky homology of links of `ℝ³` extends to a functor on the category of linked
4-balls that is computed by the link in any chart of the boundary sphere and by the cobordism in
any product coordinates on the annulus.
-/

open scoped Manifold ContDiff DirectSum
open CategoryTheory

namespace FoamCat

/-- **Functoriality for links in boundaries of 4-balls.**  Let `2 ≤ N` and let `k` be a field of
characteristic zero.

* Morphisms of linked balls have composites, well defined up to equivalence.
* Every link of `ℝ³` has a picture, and its homology is read bijectively at each picture.  Every
  link cobordism has exactly one map; it keeps the homological degree, shifts the quantum degree
  by a fixed multiple of the Euler characteristic, is unchanged by isotopy relative to the
  boundary and respects stacking, the composition of the category of link cobordisms.
* There are a functor `F` to bigraded vector spaces and, for every chart of the boundary of a
  linked ball off one point, an isomorphism `Ψ` of the value of `F` with the homology of the link
  in that chart, which keeps both degrees, such that the following hold.
* Any two charts are joined by a path of charts, and along every path the isotopy of the link
  induces the comparison of the two isomorphisms.
* For every morphism there are product coordinates on the annulus, a point off the surface at all
  heights and a chart of the sphere minus that point; the bottom of the coordinates is positive for
  the boundary orientation of the inner ball, and all such choices give charts of the two
  boundaries and a link cobordism of `ℝ³`, whose map is that of the morphism under `F` read
  through `Ψ`.
* Every link of `ℝ³` lies in the boundary of a standard ball; with the point at infinity every
  link cobordism is placed in a shell, and `F` gives back its map.

As every link cobordism has exactly one map, each map named below is that one.

Catalogue: qt-thm-w-khovanovrozansky-gl-n-homology-is-functorial-for

First proved or stated (we believe): Morrison–Walker–Wedrich (2019), Invariants of 4-manifolds from Khovanov-Rozansky link homology.
See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.20
Convention: links are unframed, with writhe-corrected gradings; homology of a link of `ℝ³` and maps of cobordisms are read through the drawn pictures and movies; a chart is given by its inverse and a path of charts rests near both ends. -/
theorem exists_functor_ballCat {N : ℕ} (hN : 2 ≤ N) (k : Type) [Field k] [CharZero k] :
    (∀ (X Y Z : BallLink) (f : BallCobordism X Y) (g : BallCobordism Y Z),
      ∃ h : BallCobordism X Z, BallCobordism.IsComposite h f g) ∧
    (∀ (X Y Z : BallLink) (f f' : BallCobordism X Y) (g g' : BallCobordism Y Z)
      (h h' : BallCobordism X Z), f.Equivalent f' → g.Equivalent g' →
        BallCobordism.IsComposite h f g → BallCobordism.IsComposite h' f' g' → h.Equivalent h') ∧
    (∃ d : ℤ, ∀ (a b : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a)
      (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b),
      (Nonempty (LinkPicture L) ∧
        ∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := k) P)) ∧
      (∃ (X : BallLink) (φ : _) (l : LinkChart X) (h : a = X.numComponents),
        l.IsStandard φ ∧ ∀ i t, l.link (Fin.cast h i) t = L i t) ∧
      ∀ S : Knot.LinkCobordism L M, (∃ g, ∀ g', IsKhRMap N k S g' ↔ g' = g) ∧
        ∀ g, IsKhRMap N k S g →
          (∀ p, ∀ x ∈ LinkKhR.part L p, g x ∈ LinkKhR.part M
            (p + (0, d * AlgebraicTopology.eulerCharacteristic S.surface))) ∧
          (∀ S', S.IsotopicB S' → IsKhRMap N k S' g) ∧
          ∀ c P (T : Knot.LinkCobordism M P) (U : Knot.LinkCobordism L P) h,
            @CategoryStruct.comp Knot.LinkCob _ ⟨a, L⟩ ⟨b, M⟩ ⟨c, P⟩ (Quot.mk _ S) (Quot.mk _ T) =
              Quot.mk _ U →
            IsKhRMap N k T h → IsKhRMap N k U (h.comp g)) ∧
    ∃ (F : BallCat ⥤ BigradedModule k)
      (Ψ : ∀ (X : BallLink) (c : LinkChart X),
        (⨁ d, (F.obj ⟨X⟩).part d) ≃ₗ[k] LinkKhR N k c.link),
      (∀ (X : BallLink) (p : X.space) (ψ : EuclideanSpace ℝ (Fin 3) → X.space),
        X.IsChart p ψ → ∃ c : LinkChart X, c.point = p ∧ c.toFun = ψ) ∧
      (∀ (X : BallLink) (c : LinkChart X) (d : ℤ × ℤ) (m : (F.obj ⟨X⟩).part d),
        Ψ X c (DirectSum.lof k _ (fun d => (F.obj ⟨X⟩).part d) d m) ∈ LinkKhR.part c.link d) ∧
      (∀ (X : BallLink) (c c' : LinkChart X),
        (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
        ∀ q χ, BallLink.IsChartPath c c' q χ →
          (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
          ∀ φ : Knot.Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
            (∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ) ∧
            ∀ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ →
              IsKhRMap N k S ((Ψ X c').toLinearMap.comp (Ψ X c).symm.toLinearMap)) ∧
      (∀ (X Y : BallLink) (f : BallCobordism X Y),
        Exists f.IsAnnulusChart ∧ (∀ q, Exists (IsSphereChart q)) ∧
        ∀ Θ, f.IsAnnulusChart Θ →
          (∃ j, (∀ p, f.embedding (j p) = Θ (p, 0)) ∧
            (Manifold.sphereOrientation 3).IsBoundary j X.orientation) ∧
          (∃ q, ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
          ∀ q τ, IsSphereChart q τ → (∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) →
            ∃ (c : LinkChart X) (c' : LinkChart Y),
              f.embedding c.point = Θ (q, 0) ∧ (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧
              c'.point = Θ (q, 1) ∧ (∀ x, c'.toFun x = Θ (τ x, 1)) ∧
              (∃ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S) ∧
              ∀ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S →
                IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
                  ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap))) ∧
      ∀ (X Y : BallLink) (c : LinkChart X) (c' : LinkChart Y) (φ φ'),
        c.IsStandard φ → c'.IsStandard φ' → ∀ S : Knot.LinkCobordism c.link c'.link,
          (∃ f : BallCobordism X Y, f.IsStandard φ φ' S) ∧
          ∀ f : BallCobordism X Y, f.IsStandard φ φ' S →
            IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
              ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap)) :=
  sorry

end FoamCat
