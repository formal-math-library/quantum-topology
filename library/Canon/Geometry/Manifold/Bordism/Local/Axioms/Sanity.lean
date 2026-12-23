import Canon.Geometry.Manifold.Bordism.Local.Axioms
import Canon.Geometry.Manifold.Bordism.Local.Embedded.Sanity

/-!
# Tests for the axioms of bordism categories

For a diagram indexed by a discrete category the colimit clause gives preservation of coproducts,
for the empty one preservation of the initial object. The constant functor at the initial object
preserves homotopy colimits; the constant functor at a representable does not. For the site of
manifolds in dimension zero the constant functor at the initial object is not a bordism category,
because the embedded bordisms in the point are not weakly equivalent to the initial object.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial SimplicialPresheaf
open scoped Manifold ContDiff


namespace StructuredManifoldSite

open SmoothMultisimplicialPresheaf (globularWeakEquivalences IsHomotopyCocontinuous)

variable {S : StructuredManifoldSite} {d : ℕ}

/-- Isomorphisms are globular weak equivalences. -/
theorem globularWeakEquivalences_of_isIso {X Y : SmoothMultisimplicialPresheaf (Fin d)}
    (f : X ⟶ Y) [IsIso f] : globularWeakEquivalences d f :=
  SimplicialPresheaf.localWeakEquivalences_isIso _ f

namespace SmoothBordismCategorySanity

variable {J : Type} [SmallCategory J]

/-- A diagram of presheaves of simplicial sets on a discrete category is projectively
cofibrant. -/
theorem isProjectivelyCofibrant_discrete {I : Type} (D : Discrete I ⥤ J ⥤ SSet.{0}) :
    (injectiveCofibrations J).IsProjectivelyCofibrant D := by
  intro X Y p hp a
  have sq : ∀ i, CommSq (initial.to (X.obj i)) (initial.to (D.obj i)) (p.app i) (a.app i) :=
    fun i => ⟨initial.hom_ext _ _⟩
  have lift : ∀ i, ∃ b : D.obj i ⟶ X.obj i, b ≫ p.app i = a.app i := fun i => by
    have := hp i _ (injectiveCofibrations_initial_to (D.obj i))
    exact ⟨(sq i).lift, (sq i).fac_right⟩
  choose b hb using lift
  exact ⟨Discrete.natTrans b, NatTrans.ext (funext fun i => hb i)⟩

variable {C : Type*} [Category C] {W cof : MorphismProperty C}

/-- Example: the constant functor at the initial object preserves homotopy colimits. -/
theorem isHomotopyCocontinuous_const_initial :
    IsHomotopyCocontinuous d W cof ((Functor.const C).obj (⊥_ _)) := by
  refine ⟨fun _ _ _ _ => globularWeakEquivalences_of_isIso (𝟙 _),
    fun J _ D c _ _ Q η _ _ => ?_⟩
  have := isIso_desc_of_initial (fun i => by
      have := isIso_to_initial (η.app i)
      exact initialIsInitial.ofIso (asIso (η.app i)).symm)
    ((Cocone.precompose η).obj (((Functor.const C).obj (⊥_ _)).mapCocone c)) initialIsInitial
  exact globularWeakEquivalences_of_isIso _

/-- The colimit clause for a diagram on a discrete category: such a functor preserves coproducts
up to weak equivalence. -/
theorem weakEquivalence_coproduct {K : Type} [SmallCategory K]
    {F : (K ⥤ SSet.{0}) ⥤ SmoothMultisimplicialPresheaf (Fin d)}
    {W : MorphismProperty (K ⥤ SSet.{0})}
    (hF : IsHomotopyCocontinuous d W (injectiveCofibrations K) F) {I : Type}
    (D : Discrete I ⥤ K ⥤ SSet.{0}) (c : Cocone D) (hc : IsColimit c) :
    globularWeakEquivalences d (colimit.desc (D ⋙ F) (F.mapCocone c)) := by
  have h := hF.2 _ D c hc (isProjectivelyCofibrant_discrete D) (D ⋙ F) (𝟙 _)
    (fun i => globularWeakEquivalences_of_isIso (𝟙 _)) (isProjectivelyCofibrant_discrete _)
  rwa [show colimit.desc (D ⋙ F) ((Cocone.precompose (𝟙 _)).obj (F.mapCocone c)) =
    colimit.desc (D ⋙ F) (F.mapCocone c) from colimit.hom_ext fun i => by simp] at h

variable (d) in
/-- The representable at `(ℝ⁰, ⟨1⟩, [0])`. -/
abbrev generator : SmoothMultisimplicialPresheaf (Fin d) :=
  discreteCorepr (((op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1), op fun _ => ⦋0⦌) :
    SmoothMultisimplicialIndex (Fin d))

/-- The map from the initial object to the generator is no globular weak equivalence. -/
theorem not_weakEquivalence_initial_to_generator :
    ¬ globularWeakEquivalences d (initial.to (generator d)) :=
  SmoothDCategoryGlobularSanity.not_smooth_globularWeakEquivalences_initial_to d _ _

/-- Non-example: the constant functor at the generator does not preserve the colimit of the empty
diagram. -/
theorem not_isHomotopyCocontinuous_const_generator :
    ¬ IsHomotopyCocontinuous d (MorphismProperty.isomorphisms _) ⊥
      ((Functor.const (SmoothMultisimplicialPresheaf (Fin d))).obj (generator d)) := by
  intro h
  have h' := h.2 (Discrete PEmpty) (Functor.empty _) (asEmptyCocone (⊥_ _)) initialIsInitial
    (fun _ _ _ _ _ => ⟨{ app := fun i => i.as.elim }, NatTrans.ext (funext fun i => i.as.elim)⟩)
    (Functor.empty _) { app := fun i => i.as.elim } (fun i => i.as.elim)
    (isProjectivelyCofibrant_discrete _)
  have hI : IsInitial (colimit (Functor.empty (SmoothMultisimplicialPresheaf (Fin d)))) :=
    IsInitial.ofUniqueHom (fun Z => colimit.desc _ (asEmptyCocone Z))
      fun _ _ => colimit.hom_ext fun i => i.as.elim
  refine not_weakEquivalence_initial_to_generator (d := d) ?_
  intro Z hZ
  let c₀ := (Cocone.precompose ({ app := fun i => i.as.elim } : Functor.empty _ ⟶
    Functor.empty _ ⋙ (Functor.const (SmoothMultisimplicialPresheaf (Fin d))).obj (generator d))).obj
      (((Functor.const (SmoothMultisimplicialPresheaf (Fin d))).obj (generator d)).mapCocone (asEmptyCocone (⊥_ _)))
  have e : initial.to (generator d) =
      (initialIsInitial.uniqueUpToIso hI).hom ≫ colimit.desc _ c₀ := initial.hom_ext _ _
  rw [e]
  exact (SimplicialPresheaf.localWeakEquivalences_comp
    (globularWeakEquivalences_of_isIso (initialIsInitial.uniqueUpToIso hI).hom) h') Z hZ

/-- Example: the identity of `C∞Cat⊗_{∞,d}`, with no cofibrations, preserves homotopy colimits
for the isomorphisms. -/
theorem isHomotopyCocontinuous_id :
    IsHomotopyCocontinuous d (MorphismProperty.isomorphisms _) ⊥
      (𝟭 (SmoothMultisimplicialPresheaf (Fin d))) := by
  refine ⟨fun _ _ f hf => by
      have : IsIso f := hf
      exact globularWeakEquivalences_of_isIso f, fun J _ D c hc hD Q η _ _ => ?_⟩
  obtain ⟨b, -⟩ := hD (X := (Functor.const J).obj (⊥_ _)) (Y := (Functor.const J).obj (⊤_ _))
    { app := fun _ => terminal.from _ } (fun _ _ _ _ h => h.elim)
    { app := fun _ => terminal.from _ }
  have hDi : ∀ i, IsInitial (D.obj i) := fun i => by
    have := isIso_to_initial (b.app i)
    exact initialIsInitial.ofIso (asIso (b.app i)).symm
  have hQi : ∀ i, IsInitial (Q.obj i) := fun i => by
    have := isIso_to_initial (η.app i ≫ b.app i)
    exact initialIsInitial.ofIso (asIso (η.app i ≫ b.app i)).symm
  have hpt : IsInitial c.pt := IsInitial.ofUniqueHom
    (fun Z => hc.desc ⟨Z, { app := fun i => (hDi i).to Z
                            naturality := fun i _ _ => (hDi i).hom_ext _ _ }⟩)
    fun _ _ => hc.hom_ext fun i => (hDi i).hom_ext _ _
  have := isIso_desc_of_initial hQi ((Cocone.precompose η).obj ((𝟭 _).mapCocone c)) hpt
  exact globularWeakEquivalences_of_isIso _

/-- Weak equivalences matter: the identity does not send every map to a weak equivalence. -/
theorem not_isHomotopyCocontinuous_id_top :
    ¬ IsHomotopyCocontinuous d ⊤ ⊥ (𝟭 (SmoothMultisimplicialPresheaf (Fin d))) :=
  fun h => not_weakEquivalence_initial_to_generator (h.1 (initial.to (generator d)) trivial)

end SmoothBordismCategorySanity

open SmoothBordismCategorySanity

section

variable {j : S.CartesianEmbedding} (B : SmoothBordismCategory S d j)

/-- A bordism category sends injective weak equivalences of structures to globular ones. -/
theorem SmoothBordismCategory.map_weakEquivalence {F G : S.GeometricStructure d} (f : F ⟶ G)
    (hf : injectiveWeakEquivalences _ f) : globularWeakEquivalences d (B.toFunctor.map f) :=
  B.isHomotopyCocontinuous.1 f hf

/-- A bordism category turns coproducts of structures into coproducts up to weak equivalence;
for no structures, `Bord^∅` is weakly equivalent to the initial object. -/
theorem SmoothBordismCategory.weakEquivalence_coproduct {I : Type}
    (D : Discrete I ⥤ S.GeometricStructure d) (c : Cocone D) (hc : IsColimit c) :
    globularWeakEquivalences d (colimit.desc (D ⋙ B.toFunctor) (B.toFunctor.mapCocone c)) :=
  SmoothBordismCategorySanity.weakEquivalence_coproduct B.isHomotopyCocontinuous D c hc

end

namespace SmoothBordismCategorySanity

open EmbeddedBordismSanity

/-- Non-example: in dimension zero over manifolds no bordism category is the constant functor at
the initial object, although that functor preserves homotopy colimits. -/
theorem toFunctor_not_always_const_initial :
    ¬ ∀ (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding),
      ∃ B : SmoothBordismCategory S d j,
        Nonempty (B.toFunctor ≅ (Functor.const _).obj (⊥_ _)) := fun h => by
  obtain ⟨B, ⟨e⟩⟩ := h StructuredManifoldSite.ofMan 0 manEmbedding
  exact isEmpty_iso_const_initial.false
    (((globularWeakEquivalences 0).functorCategory _).Q.mapIso (Functor.isoWhiskerLeft _ e).symm ≪≫
      B.representable.some)

/-- Non-example: the extension of the embedded bordisms through the vertices of a structure
satisfies the normalisation, but it is no bordism category, as it does not preserve weak
equivalences. -/
theorem toFunctor_not_always_vertexExtension :
    ¬ ∀ (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding),
      ∃ B : SmoothBordismCategory S d j, B.toFunctor = vertexExtension S d j := fun h => by
  obtain ⟨B, hB⟩ := h StructuredManifoldSite.ofMan 0 manEmbedding
  exact not_weakEquivalences_vertexExtension_collapse
    (hB ▸ B.map_weakEquivalence _ injectiveWeakEquivalences_collapse)

end SmoothBordismCategorySanity

end StructuredManifoldSite

end
