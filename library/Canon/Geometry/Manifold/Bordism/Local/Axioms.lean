import Canon.Geometry.Manifold.Bordism.Local.Embedded

/-!
# Axioms for smooth symmetric monoidal `(∞,d)`-categories of bordisms

A bordism category assigns to every geometric structure, that is to every simplicial presheaf on
`FEmb_d`, an object of `C∞Cat⊗_{∞,d}`. It is functorial, preserves homotopy colimits, and on the
representable structures it gives the category of embedded bordisms.

A homotopy colimit is computed as the colimit of a projectively cofibrant diagram. A functor `F`
preserves homotopy colimits when it preserves weak equivalences and, for every projectively
cofibrant diagram `D` with colimit `c`, the map to `F c` from the colimit of a projectively
cofibrant replacement of `D ⋙ F` is a weak equivalence.

## Main definitions

* `CategoryTheory.SmoothMultisimplicialPresheaf.IsHomotopyCocontinuous`: preservation of homotopy
  colimits by a functor to `C∞Cat⊗_{∞,d}`.
* `StructuredManifoldSite.SmoothBordismCategory`: the axioms (A1)–(A3) of Grady–Pavlov.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf Simplicial

noncomputable section

namespace CategoryTheory

/-- A diagram is projectively cofibrant, for the cofibrations `cof`, when it lifts against the
morphisms of diagrams which at every object have the right lifting property against `cof`. -/
abbrev MorphismProperty.IsProjectivelyCofibrant {C : Type*} [Category C] (cof : MorphismProperty C)
    {J : Type*} [Category J] (D : J ⥤ C) : Prop :=
  ∀ ⦃X Y : J ⥤ C⦄ (p : X ⟶ Y), cof.rlp.functorCategory J p →
    ∀ a : D ⟶ Y, ∃ b : D ⟶ X, b ≫ p = a

/-- `F : C ⥤ C∞Cat⊗_{∞,d}` preserves homotopy colimits, for weak equivalences `W` and
cofibrations `cof` of `C`: it sends `W` to globular weak equivalences, and for a projectively
cofibrant small diagram `D` with colimit `c` and a projectively cofibrant `Q` with an objectwise
globular weak equivalence `η : Q ⟶ D ⋙ F`, the map `colim Q ⟶ F c` is a globular weak
equivalence. The cofibrations of `C∞Cat⊗_{∞,d}` are the monomorphisms. -/
def SmoothMultisimplicialPresheaf.IsHomotopyCocontinuous (d : ℕ) {C : Type*} [Category C]
    (W cof : MorphismProperty C) (F : C ⥤ SmoothMultisimplicialPresheaf (Fin d)) : Prop :=
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → globularWeakEquivalences d (F.map f)) ∧
    ∀ (J : Type) [SmallCategory J] (D : J ⥤ C) (c : Cocone D), IsColimit c →
      cof.IsProjectivelyCofibrant D →
      ∀ (Q : J ⥤ SmoothMultisimplicialPresheaf (Fin d)) (η : Q ⟶ D ⋙ F),
        (globularWeakEquivalences d).functorCategory J η →
        (injectiveCofibrations (SmoothMultisimplicialIndex (Fin d))).IsProjectivelyCofibrant Q →
        globularWeakEquivalences d (colimit.desc Q ((Cocone.precompose η).obj (F.mapCocone c)))

end CategoryTheory

namespace StructuredManifoldSite

variable (S : StructuredManifoldSite) (d : ℕ)

/-- A smooth symmetric monoidal `(∞,d)`-category of bordisms `S ↦ Bord^S_d`:
(A1) it is a functor of the geometric structure; (A2) it preserves homotopy colimits, geometric
structures carrying the injective model structure; (A3) restricted to the representable
structures `W → U` it is weakly equivalent, naturally, to the category `E_d` of embedded bordisms.

See more: grady-pavlov-extended-field-theories-local p.3; grady-pavlov-extended-field-theories-local p.3
Convention: `C∞Cat⊗_{∞,d}` is presented on `Cart × Γ × Δ^{×d}` with `Cart` carried into the site by `j`; homotopy colimits are colimits of projectively cofibrant diagrams; natural weak equivalence is isomorphism in the localization at the objectwise weak equivalences. -/
structure SmoothBordismCategory (j : S.CartesianEmbedding) where
  /-- (A1) The functor `S ↦ Bord^S_d`. -/
  toFunctor : S.GeometricStructure d ⥤ SmoothMultisimplicialPresheaf (Fin d)
  /-- (A2) It preserves homotopy colimits. -/
  isHomotopyCocontinuous : SmoothMultisimplicialPresheaf.IsHomotopyCocontinuous d
    (injectiveWeakEquivalences _) (injectiveCofibrations _) toFunctor
  /-- (A3) Its restriction to the representables is naturally equivalent to embedded bordisms. -/
  representable : Nonempty
    (((SmoothMultisimplicialPresheaf.globularWeakEquivalences d).functorCategory
      (S.FEmb d)).Q.obj (representableStructure S d ⋙ toFunctor) ≅
      ((SmoothMultisimplicialPresheaf.globularWeakEquivalences d).functorCategory
        (S.FEmb d)).Q.obj (j.embeddedBordisms d))

end StructuredManifoldSite

end
