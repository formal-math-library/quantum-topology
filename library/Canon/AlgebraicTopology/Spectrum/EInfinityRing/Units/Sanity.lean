import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Units

universe u w

open CategoryTheory Limits

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  [HasBinaryCoproducts (Spectrum.{u, w} A)] (S : SuspensionSpectrum.{u, 0, w} A (false : Bool))

/-- The free `𝕊`-algebra on a spectrum `V` has underlying spectrum `S ∨ V`.
Catalogue: ht-con-the-monad-s-v-s-v-and-the-equivalence-s-s-s-s. -/
theorem sphereMonad_obj (V : Spectrum.{u, w} A) : (sphereMonad S).obj V = (S.spectrum ⨿ V) :=
  rfl

/-- On the summand `S ∨ S` of `𝕊𝕊V = S ∨ S ∨ V`, the multiplication of `𝕊` is the fold map
`S ∨ S → S` followed by the inclusion of `S`.
Catalogue: ht-con-the-monad-s-v-s-v-and-the-equivalence-s-s-s-s. -/
theorem sphereMonad_μ_fold (V : Spectrum.{u, w} A) :
    coprod.map (𝟙 S.spectrum) (coprod.inl : S.spectrum ⟶ S.spectrum ⨿ V) ≫
        (sphereMonad S).μ.app V = codiag S.spectrum ≫ coprod.inl := by
  change coprod.map (𝟙 S.spectrum) coprod.inl ≫
    coprod.desc coprod.inl (𝟙 (S.spectrum ⨿ V)) = _
  apply coprod.hom_ext <;> simp

/-- A spectrum under the sphere, `s : S → V`, is the `𝕊`-algebra whose structure map
`S ∨ V → V` is `s` on `S` and the identity on `V`; for `V = S`, `s = id` it is the fold map.
Catalogue: ht-con-the-monad-s-v-s-v-and-the-equivalence-s-s-s-s. -/
theorem sphereMonad_algebra_sphere :
    (show (sphereMonad S).Algebra from
      (algebraEquivUnder S.spectrum).inverse.obj (Under.mk (𝟙 S.spectrum))).a =
      codiag S.spectrum := by
  rfl

end CoordinateFree.Spectrum
