/-
Tests of locality of fields: the maps along which fields are restricted, the fibre product
property spelled out, fields without symmetries, sigma models, flat bundles with their gauge
transformations, and systems of fields that are not local.
-/
import Canon.Bordism.FieldFibreProduct
import Canon.Bordism.OneDim.Duality
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.FieldGluing
import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.CategoryTheory.CategoricalPullbackComparison
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.Covering.TransportGluing
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Tests of `Unoriented.BordismB.IsFibreProductOfFields`

* The maps along which fields are restricted are smooth and injective
  (`isSmooth_restriction`, `injective_restriction`), and there are few of them: none goes from
  a bordism to a closed manifold (`isEmpty_restriction_bordism_closedManifold`), so fields on a
  closed manifold are never pulled back to a cylinder over it.  The two maps of any gluing of
  two bordisms in the sense of `Unoriented.BordismB.IsGluing` are among them
  (`IsGluing.restrictionMaps_left`), and restriction along a diffeomorphism of bordisms is an
  equivalence (`isEquivalence_restrictFields_isoOfDiffeomorph`).  The glue of a bordism and the
  cylinder over its outgoing end is diffeomorphic to the bordism
  (`exists_diffeomorph_glue_cylinder`).
* The fibre product property is spelled out in terms of fields and their symmetries
  (`isFibreProductOfFields_iff`); in particular a symmetry of a field on the glued bordism is
  determined by its restrictions (`hom_ext_of_isFibreProductOfFields`).
* The condition is the same for every gluing of the two bordisms
  (`isFibreProductOfFields_iff_of_isGluing`); a bordism is itself a gluing of the bordism and
  the cylinder over its outgoing end, which gives the condition for a cylinder glued on
  (`exists_isGluing_cylinder_isFibreProductOfFields_iff`).
* For fields without symmetries it is the fibre product of sets
  (`isFibreProductOfFields_typeToCat_iff`).
* Sigma models with continuous maps as fields are local at every gluing
  (`isFibreProductOfFields_sigmaModel`), and so are flat connections in holonomy form on
  oriented bordisms (`isFibreProductOfFields_pathTransports`).
* A global parameter, bilocal fields and embeddings in a target are not local
  (`not_isFibreProductOfFields_globalParameter`, `not_isFibreProductOfFields_bilocalFields`,
  `not_isFibreProductOfFields_embeddings`).
* Gauge theory: the flat bundles with the gauge transformations as morphisms, a groupoid on
  every manifold, are local at every gluing of oriented bordisms
  (`isFibreProductOfFields_flatBundles`): bundles on the two pieces are clutched along a gauge
  transformation of the common boundary, and gauge transformations glue.
* Symmetries count: the trivial bundles with their gauge transformations are local at a gluing
  exactly when every gauge transformation of the common boundary is a quotient of gauge
  transformations of the two pieces (`isFibreProductOfFields_trivialBundles_iff`).  They are local
  for two intervals side by side and when a cylinder is glued on, and they are not local for the
  circle cut into two intervals (`not_isFibreProductOfFields_trivialBundles_circle`).
-/

noncomputable section

namespace Unoriented

namespace BordismB

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Manifold ContDiff

variable {m : ℕ} {Y₀ Y₁ Y₂ : ClosedManifold m}

/-! ### The maps along which fields are restricted -/

/-- Every map along which fields are restricted is smooth. -/
theorem isSmooth_restriction {A B : Restriction m} (f : A ⟶ B) :
    Domain.IsSmooth A.obj B.obj f.hom :=
  Domain.isSmooth_of_restrictionMaps f.property

/-- Every map along which fields are restricted is injective. -/
theorem injective_restriction {A B : Restriction m} (f : A ⟶ B) : Function.Injective f.hom :=
  Domain.injective_of_restrictionMaps f.property

/-- **Few maps.**  No map along which fields are restricted goes from a bordism to a closed
manifold: fields on a closed manifold are not pulled back to a bordism, for instance along the
projection of a cylinder onto its base. -/
theorem isEmpty_restriction_bordism_closedManifold (X : BordismB Y₀ Y₁) (Y : ClosedManifold m) :
    IsEmpty (X.toRestriction ⟶ Y.toRestriction) := by
  refine ⟨fun f => ?_⟩
  have h := Domain.restrictionMaps_induction (m := m)
    (fun A B _ => A.isRight = true → B.isRight = true) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ h => h)
    (fun hf hg h => hg (hf h)) f.property rfl
  exact absurd h (by simp)

/-- **Diffeomorphisms.**  A diffeomorphism between two bordisms carries the fields of one to
the fields of the other: restriction along it is an equivalence of categories. -/
theorem isEquivalence_restrictFields_isoOfDiffeomorph (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    {Y₀' Y₁' : ClosedManifold m} {Z : BordismB Y₀ Y₁} {Z' : BordismB Y₀' Y₁'}
    (e : Z.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Z'.carrier) :
    (restrictFields F (isoOfDiffeomorph e).hom).IsEquivalence :=
  (Cat.equivOfIso (F.mapIso (isoOfDiffeomorph e).op)).isEquivalence_functor

/-- The two pieces cover the glued bordism. -/
theorem range_glueLeftHom_union_range_glueRightHom (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    Set.range (glueLeftHom X X').hom ∪ Set.range (glueRightHom X X').hom = Set.univ :=
  range_glueInl_union_range_glueInr X X'

/-- The two pieces meet in the glued bordism exactly along `Y₁`: a point of `X` and a point of
`X'` become equal exactly when they are the same point of `Y₁`, on the outgoing end of `X` and
on the incoming end of `X'`. -/
theorem glueLeftHom_eq_glueRightHom_iff (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) (x : X.carrier)
    (x' : X'.carrier) :
    (glueLeftHom X X').hom x = (glueRightHom X X').hom x' ↔
      ∃ y : Y₁.carrier, x = X.outEndHom.hom y ∧ x' = X'.inEndHom.hom y :=
  glueInl_eq_glueInr_iff X X' x x'

/-- The comparison of the glued bordism with any gluing `Z` of the two bordisms: a
diffeomorphism that carries the two pieces of the glued bordism to the two pieces of `Z`. -/
theorem IsGluing.exists_diffeomorph {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂}
    {Z : BordismB Y₀ Y₂} {j₁ : X.carrier → Z.carrier} {j₂ : X'.carrier → Z.carrier}
    (h : IsGluing X X' Z j₁ j₂) :
    ∃ e : (glue X X').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Z.carrier,
      (∀ x, e (glueInl X X' x) = j₁ x) ∧ ∀ x', e (glueInr X X' x') = j₂ x' := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := (isGluing_glue X X').exists_comparison h
  have hloc := (isGluing_glue X X').isLocalDiffeomorph_comparison h hψ₁ hψ₂
  have hbij := (isGluing_glue X X').bijective_comparison h hψ₁ hψ₂
  exact ⟨hloc.diffeomorphOfBijective hbij, hψ₁, hψ₂⟩

/-- The comparison of the glued bordism with any gluing `Z` of the two bordisms, as an
isomorphism of the category of the maps along which fields are restricted. -/
theorem IsGluing.exists_iso {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂} {Z : BordismB Y₀ Y₂}
    {j₁ : X.carrier → Z.carrier} {j₂ : X'.carrier → Z.carrier} (h : IsGluing X X' Z j₁ j₂) :
    ∃ Ψ : (glue X X').toRestriction ≅ Z.toRestriction,
      (glueLeftHom X X' ≫ Ψ.hom).hom = j₁ ∧ (glueRightHom X X' ≫ Ψ.hom).hom = j₂ := by
  obtain ⟨e, h₁, h₂⟩ := h.exists_diffeomorph
  exact ⟨isoOfDiffeomorph e, funext h₁, funext h₂⟩

/-- **Gluing a cylinder on.**  The glue of a bordism `X` and the cylinder over its outgoing end
is diffeomorphic to `X`, by a diffeomorphism along which the fields of `X` and of the glued
bordism correspond: in the smooth structure of the glued bordism the collar of `X` continues
smoothly through the seam into the cylinder. -/
theorem exists_diffeomorph_glue_cylinder (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    (X : BordismB Y₀ Y₁) :
    ∃ e : (glue X (cylinder Y₁)).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier,
      (restrictFields F (isoOfDiffeomorph e).hom).IsEquivalence := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder X
  obtain ⟨e, -, -⟩ := h.exists_diffeomorph
  exact ⟨e, isEquivalence_restrictFields_isoOfDiffeomorph F e⟩

/-- The map from the first piece into any gluing of two bordisms is a map along which fields
are restricted. -/
theorem IsGluing.restrictionMaps_left {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂}
    {Z : BordismB Y₀ Y₂} {j₁ : X.carrier → Z.carrier} {j₂ : X'.carrier → Z.carrier}
    (h : IsGluing X X' Z j₁ j₂) :
    Domain.restrictionMaps m (show X.toDomain ⟶ Z.toDomain from j₁) := by
  obtain ⟨Ψ, h₁, -⟩ := h.exists_iso
  rw [← h₁]
  exact (glueLeftHom X X' ≫ Ψ.hom).property

/-- The map from the second piece into any gluing of two bordisms is a map along which fields
are restricted. -/
theorem IsGluing.restrictionMaps_right {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂}
    {Z : BordismB Y₀ Y₂} {j₁ : X.carrier → Z.carrier} {j₂ : X'.carrier → Z.carrier}
    (h : IsGluing X X' Z j₁ j₂) :
    Domain.restrictionMaps m (show X'.toDomain ⟶ Z.toDomain from j₂) := by
  obtain ⟨Ψ, -, h₂⟩ := h.exists_iso
  rw [← h₂]
  exact (glueRightHom X X' ≫ Ψ.hom).property

/-! ### The fibre product property, spelled out -/

/-- The two restrictions to `Y₁` of a field `w` on the glued bordism, through `X` and through
`X'`, are the same field; this is the identity between them, as an isomorphism. -/
def seamIso (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) (w : F.obj (op (glue X X').toRestriction)) :
    (restrictFields F X.outEndHom).obj ((restrictFields F (glueLeftHom X X')).obj w) ≅
      (restrictFields F X'.inEndHom).obj ((restrictFields F (glueRightHom X X')).obj w) :=
  eqToIso (Functor.congr_obj (restrictFields_glue_comm F X X') w)

/-- Locality at a gluing, spelled out.  First, every pair of a field `a` on `X` and a field `b`
on `X'` with an isomorphism `φ` between their restrictions to `Y₁` comes from a field `w` on the
glued bordism: the restrictions of `w` are isomorphic to `a` and to `b`, compatibly with `φ`.
Secondly, every pair of morphisms between the restrictions of two fields `w` and `w'` on the
glued bordism which agree on `Y₁` comes from exactly one morphism from `w` to `w'`. -/
theorem isFibreProductOfFields_iff (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields F X X' ↔
      (∀ (a : F.obj (op X.toRestriction)) (b : F.obj (op X'.toRestriction))
          (φ : (restrictFields F X.outEndHom).obj a ≅ (restrictFields F X'.inEndHom).obj b),
          ∃ (w : F.obj (op (glue X X').toRestriction))
            (α : (restrictFields F (glueLeftHom X X')).obj w ≅ a)
            (β : (restrictFields F (glueRightHom X X')).obj w ≅ b),
            (restrictFields F X.outEndHom).map α.hom ≫ φ.hom =
              (seamIso F X X' w).hom ≫ (restrictFields F X'.inEndHom).map β.hom) ∧
      ∀ (w w' : F.obj (op (glue X X').toRestriction))
          (f : (restrictFields F (glueLeftHom X X')).obj w ⟶
            (restrictFields F (glueLeftHom X X')).obj w')
          (g : (restrictFields F (glueRightHom X X')).obj w ⟶
            (restrictFields F (glueRightHom X X')).obj w'),
          (restrictFields F X.outEndHom).map f ≫ (seamIso F X X' w').hom =
              (seamIso F X X' w).hom ≫ (restrictFields F X'.inEndHom).map g →
            ∃! h : w ⟶ w', (restrictFields F (glueLeftHom X X')).map h = f ∧
              (restrictFields F (glueRightHom X X')).map h = g := by
  unfold IsFibreProductOfFields
  rw [CategoricalPullback.CatCommSqOver.isEquivalence_comparison_iff]
  simp only [eqToIso.hom, eqToHom_app, seamIso]

/-- At a gluing where the fields are local, a morphism between two fields on the glued bordism
is determined by its restrictions to the two pieces. -/
theorem hom_ext_of_isFibreProductOfFields {F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}}
    {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂} (h : IsFibreProductOfFields F X X')
    {w w' : F.obj (op (glue X X').toRestriction)} {f g : w ⟶ w'}
    (h₁ : (restrictFields F (glueLeftHom X X')).map f =
      (restrictFields F (glueLeftHom X X')).map g)
    (h₂ : (restrictFields F (glueRightHom X X')).map f =
      (restrictFields F (glueRightHom X X')).map g) :
    f = g :=
  (CategoricalPullback.CatCommSqOver.faithful_comparison_iff _).1 h.faithful w w' f g h₁ h₂

/-- **Any gluing will do.**  Let the bordism `Z` with the maps `j₁` and `j₂` be a gluing of `X`
and `X'` along `Y₁` in the sense of `Unoriented.BordismB.IsGluing`.  Then the fields are local
at the gluing of `X` and `X'` exactly when restriction along `j₁` and `j₂` makes the fields on
`Z` the fibre product of the fields on `X` and on `X'` over the fields on `Y₁`: the condition
does not depend on the model of the glued bordism. -/
theorem isFibreProductOfFields_iff_of_isGluing (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂} {Z : BordismB Y₀ Y₂} {j₁ : X.carrier → Z.carrier}
    {j₂ : X'.carrier → Z.carrier} (h : IsGluing X X' Z j₁ j₂) :
    IsFibreProductOfFields F X X' ↔
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (restrictFields F X.outEndHom) (restrictFields F X'.inEndHom)
          (F.obj (op Z.toRestriction))).obj
        { fst := restrictFields F
            (⟨j₁, h.restrictionMaps_left⟩ : X.toRestriction ⟶ Z.toRestriction)
          snd := restrictFields F
            (⟨j₂, h.restrictionMaps_right⟩ : X'.toRestriction ⟶ Z.toRestriction)
          iso := eqToIso (by
            rw [← restrictFields_comp, ← restrictFields_comp]
            exact congrArg (restrictFields F)
              (WideSubcategory.hom_ext _ (funext h.seam))) }).IsEquivalence := by
  obtain ⟨Ψ, h₁, h₂⟩ := h.exists_iso
  let E := restrictFields F Ψ.hom
  have : E.IsEquivalence := (Cat.equivOfIso (F.mapIso Ψ.op)).isEquivalence_functor
  have h₁' : glueLeftHom X X' ≫ Ψ.hom = ⟨j₁, h.restrictionMaps_left⟩ :=
    WideSubcategory.hom_ext _ h₁
  have h₂' : glueRightHom X X' ≫ Ψ.hom = ⟨j₂, h.restrictionMaps_right⟩ :=
    WideSubcategory.hom_ext _ h₂
  unfold IsFibreProductOfFields
  refine (CategoricalPullback.CatCommSqOver.isEquivalence_comparison_iff_of_equivalence E _ _
    (eqToIso ?_) (eqToIso ?_) fun x => ?_).symm
  · exact (congrArg (restrictFields F) h₁'.symm).trans (restrictFields_comp F _ _)
  · exact (congrArg (restrictFields F) h₂'.symm).trans (restrictFields_comp F _ _)
  · simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

/-- **Gluing a cylinder on.**  A bordism `X` is itself a gluing of `X` and the cylinder over its
outgoing end, because in a glued bordism the collar of the first piece continues smoothly
through the seam into the second.  So the fields are local at the gluing of `X` and the
cylinder exactly when the fields on `X` itself are the fibre product of the fields on `X` and
the fields on the cylinder over the fields on `Y₁`, with restriction along the two maps of that
gluing as the projections. -/
theorem exists_isGluing_cylinder_isFibreProductOfFields_iff (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    (X : BordismB Y₀ Y₁) :
    ∃ (j₁ : X.carrier → X.carrier) (j₂ : (cylinder Y₁).carrier → X.carrier)
      (h : IsGluing X (cylinder Y₁) X j₁ j₂),
      IsFibreProductOfFields F X (cylinder Y₁) ↔
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
            (restrictFields F X.outEndHom) (restrictFields F (cylinder Y₁).inEndHom)
            (F.obj (op X.toRestriction))).obj
          { fst := restrictFields F
              (⟨j₁, h.restrictionMaps_left⟩ : X.toRestriction ⟶ X.toRestriction)
            snd := restrictFields F
              (⟨j₂, h.restrictionMaps_right⟩ : (cylinder Y₁).toRestriction ⟶ X.toRestriction)
            iso := eqToIso (by
              rw [← restrictFields_comp, ← restrictFields_comp]
              exact congrArg (restrictFields F)
                (WideSubcategory.hom_ext _ (funext h.seam))) }).IsEquivalence := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder X
  exact ⟨j₁, j₂, h, isFibreProductOfFields_iff_of_isGluing F h⟩

/-! ### Fields without symmetries -/

/-- For a system of fields without symmetries, given by the set of fields on every manifold,
locality at a gluing is the fibre product of sets: a field on `X` and a field on `X'` with the
same restriction to `Y₁` come from exactly one field on the glued bordism. -/
theorem isFibreProductOfFields_typeToCat_iff (S : (Restriction m)ᵒᵖ ⥤ Type u)
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields (S ⋙ typeToCat) X X' ↔
      ∀ (a : S.obj (op X.toRestriction)) (b : S.obj (op X'.toRestriction)),
        S.map X.outEndHom.op a = S.map X'.inEndHom.op b →
          ∃! w : S.obj (op (glue X X').toRestriction),
            S.map (glueLeftHom X X').op w = a ∧ S.map (glueRightHom X X').op w = b :=
  CategoricalPullback.CatCommSqOver.isEquivalence_comparison_discrete_iff _

/-- The sigma model with target the topological space `T`: the fields on a manifold are the
continuous maps from the manifold to `T`, without symmetries, and they restrict by
composition. -/
def sigmaModel (T : Type) [TopologicalSpace T] : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := C(A.unop.obj.carrier, T)
  map f := ↾fun φ => φ.comp (Restriction.toContinuousMap f.unop)

/-- **Sigma models are local.**  At every gluing of bordisms, the continuous maps on the glued
bordism are the pairs of continuous maps on the two pieces which agree on the common
boundary. -/
theorem isFibreProductOfFields_sigmaModel (T : Type) [TopologicalSpace T] (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields (sigmaModel T ⋙ typeToCat) X X' := by
  rw [isFibreProductOfFields_typeToCat_iff]
  intro (a : C(X.carrier, T)) (b : C(X'.carrier, T)) hab
  exact existsUnique_continuousMap_glue X X' a b hab

/-- Flat connections in holonomy form: a field on a manifold is a path transport with values in
the group `G`, which gives an element of `G` to every path, the product to a concatenation and
the same element to homotopic paths; path transports restrict by composition of paths with the
map. -/
def pathTransports (G : Type) [Group G] : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := PathTransport A.unop.obj.carrier G
  map f := ↾fun ρ => ρ.comap (Restriction.toContinuousMap f.unop)
  map_id _ := by ext ρ; exact PathTransport.ext' fun _ => rfl
  map_comp _ _ := by ext ρ; exact PathTransport.ext' fun _ => rfl

/-- **Flat connections are local.**  At every gluing of oriented bordisms, two path transports
on the two pieces with the same restriction to the common boundary come from exactly one path
transport on the glued bordism. -/
theorem isFibreProductOfFields_pathTransports (G : Type) [Group G]
    {M₀ M₁ M₂ : _root_.BordismB.ClosedOrientedManifold m} (X : _root_.BordismB M₀ M₁)
    (X' : _root_.BordismB M₁ M₂) :
    IsFibreProductOfFields (pathTransports G ⋙ typeToCat) X.forget X'.forget := by
  rw [isFibreProductOfFields_typeToCat_iff]
  intro a b hab
  exact (_root_.BordismB.isGluing_glue X X').existsUnique_pathTransport a b hab

/-! ### Systems of fields that are not local -/

/-- A global parameter: a field is one Boolean for the whole manifold, and nothing on the empty
manifold. -/
def globalParameter : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := Nonempty A.unop.obj.carrier → Bool
  map f := ↾fun φ h => φ (h.map f.unop.hom)

/-- **A global parameter is not a local field.**  Glue two bordisms along the empty manifold,
so that the glued bordism is their disjoint union, and let both be nonempty.  Then a parameter
on the first and another parameter on the second do not come from one parameter on the disjoint
union. -/
theorem not_isFibreProductOfFields_globalParameter
    (X : BordismB Y₀ (ClosedManifold.empty m)) (X' : BordismB (ClosedManifold.empty m) Y₂)
    [Nonempty Y₀.carrier] [Nonempty Y₂.carrier] :
    ¬ IsFibreProductOfFields (globalParameter ⋙ typeToCat) X X' := by
  rw [isFibreProductOfFields_typeToCat_iff]
  intro h
  obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := h (fun _ => true) (fun _ => false)
    (funext fun h => isEmptyElim h.some)
  obtain ⟨y₀⟩ := ‹Nonempty Y₀.carrier›
  obtain ⟨y₂⟩ := ‹Nonempty Y₂.carrier›
  have h₁ : w ⟨glueLeft X X' (X.inEnd y₀)⟩ = true := congrFun hw₁ ⟨X.inEnd y₀⟩
  have h₂ : w ⟨glueLeft X X' (X.inEnd y₀)⟩ = false := congrFun hw₂ ⟨X'.outEnd y₂⟩
  exact absurd (h₁.symm.trans h₂) (by decide)

/-- Bilocal fields: a field is a Boolean for every pair of points of the manifold. -/
def bilocalFields : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := A.unop.obj.carrier × A.unop.obj.carrier → Bool
  map f := ↾fun φ p => φ (f.unop.hom p.1, f.unop.hom p.2)

/-- **Bilocal fields are not local.**  Glue two nonempty bordisms along the empty manifold.  A
bilocal field on the disjoint union is not determined by its restrictions to the two pieces: it
also has values on the pairs of a point of the first and a point of the second. -/
theorem not_isFibreProductOfFields_bilocalFields
    (X : BordismB Y₀ (ClosedManifold.empty m)) (X' : BordismB (ClosedManifold.empty m) Y₂)
    [Nonempty Y₀.carrier] [Nonempty Y₂.carrier] :
    ¬ IsFibreProductOfFields (bilocalFields ⋙ typeToCat) X X' := by
  rw [isFibreProductOfFields_typeToCat_iff]
  intro h
  obtain ⟨y₀⟩ := ‹Nonempty Y₀.carrier›
  obtain ⟨y₂⟩ := ‹Nonempty Y₂.carrier›
  obtain ⟨w₁, hl₁, hr₁, hc₁⟩ := exists_bilocal_extension (X := X) (X' := X')
    (fun _ => false) (fun _ => false) false
  obtain ⟨w₂, hl₂, hr₂, hc₂⟩ := exists_bilocal_extension (X := X) (X' := X')
    (fun _ => false) (fun _ => false) true
  have hw := (h (fun _ => false) (fun _ => false) (funext fun p => isEmptyElim p.1)).unique
    (y₁ := w₁) (y₂ := w₂) ⟨funext hl₁, funext hr₁⟩ ⟨funext hl₂, funext hr₂⟩
  have := congrFun hw (glueLeft X X' (X.inEnd y₀), glueRight X X' (X'.outEnd y₂))
  rw [hc₁, hc₂] at this
  exact absurd this (by decide)

/-- Embeddings in a target: a field on a manifold is an injective continuous map from the
manifold to the space `T`.  Such fields restrict along the maps of `Restriction m`, which are
injective, and they do not pull back along arbitrary smooth maps. -/
def embeddings (T : Type) [TopologicalSpace T] : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := {φ : C(A.unop.obj.carrier, T) // Function.Injective φ}
  map f := ↾fun φ => ⟨φ.1.comp (Restriction.toContinuousMap f.unop),
    φ.2.comp (injective_restriction f.unop)⟩

/-- **Embeddings are not local.**  Glue two nonempty bordisms along the empty manifold.  Two
embeddings of the pieces in the product of the two pieces whose images meet do not come from an
embedding of the disjoint union. -/
theorem not_isFibreProductOfFields_embeddings
    (X : BordismB Y₀ (ClosedManifold.empty m)) (X' : BordismB (ClosedManifold.empty m) Y₂)
    [Nonempty Y₀.carrier] [Nonempty Y₂.carrier] :
    ¬ IsFibreProductOfFields (embeddings (X.carrier × X'.carrier) ⋙ typeToCat) X X' := by
  rw [isFibreProductOfFields_typeToCat_iff]
  intro h
  obtain ⟨y₀⟩ := ‹Nonempty Y₀.carrier›
  obtain ⟨y₂⟩ := ‹Nonempty Y₂.carrier›
  let x₀ : X.carrier := X.inEnd y₀
  let x₀' : X'.carrier := X'.outEnd y₂
  let a : {φ : C(X.carrier, X.carrier × X'.carrier) // Function.Injective φ} :=
    ⟨⟨fun x => (x, x₀'), continuous_id.prodMk continuous_const⟩,
      fun _ _ h => congrArg Prod.fst h⟩
  let b : {φ : C(X'.carrier, X.carrier × X'.carrier) // Function.Injective φ} :=
    ⟨⟨fun x' => (x₀, x'), continuous_const.prodMk continuous_id⟩,
      fun _ _ h => congrArg Prod.snd h⟩
  obtain ⟨⟨w, hw⟩, ⟨hw₁, hw₂⟩, -⟩ := h a b (Subtype.ext (ContinuousMap.ext fun y => isEmptyElim y))
  have e₁ : w (glueLeft X X' x₀) = (x₀, x₀') :=
    DFunLike.congr_fun (congrArg Subtype.val hw₁) x₀
  have e₂ : w (glueRight X X' x₀') = (x₀, x₀') :=
    DFunLike.congr_fun (congrArg Subtype.val hw₂) x₀'
  obtain ⟨y, -, -⟩ := (glueInl_eq_glueInr_iff X X' x₀ x₀').1 (hw (e₁.trans e₂.symm))
  exact isEmptyElim y

/-- Two intervals side by side: the first has both end points incoming, the second has both
end points outgoing, and they are glued along the empty manifold.  A global parameter is not
local there. -/
theorem not_isFibreProductOfFields_globalParameter_intervals :
    ¬ IsFibreProductOfFields (globalParameter ⋙ typeToCat) _root_.BordismB.evaluationInterval.forget
      (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget :=
  haveI : Nonempty
      (_root_.BordismB.positivePoint.sum _root_.BordismB.negativePoint).forget.carrier :=
    ⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0))⟩
  not_isFibreProductOfFields_globalParameter _ _

/-! ### Gauge theory: flat bundles and their gauge transformations -/

/-- The flat bundles on a space `A` with structure group `G`, in holonomy form: a flat bundle
with a point chosen in every fibre is a path transport on `A` with values in `G`. -/
def FlatBundle (A : Type) [TopologicalSpace A] (G : Type) [Group G] : Type :=
  PathTransport A G

/-- The groupoid of flat bundles and gauge transformations: a morphism from `ρ` to `ρ'` is a
gauge transformation, a function `h` from the space to the group which changes the points chosen
in the fibres and carries `ρ` to `ρ'`; the composite of two morphisms is their pointwise
product, and the inverse of a morphism is its pointwise inverse. -/
instance (A : Type) [TopologicalSpace A] (G : Type) [Group G] : Groupoid (FlatBundle A G) where
  Hom ρ ρ' := {h : A → G // PathTransport.gauge ρ h = ρ'}
  id ρ := ⟨fun _ => 1, PathTransport.gauge_one ρ⟩
  comp {ρ _ _} f g := ⟨fun x => f.1 x * g.1 x,
    (PathTransport.gauge_gauge (τ := ρ) f.1 g.1).symm.trans
      ((congrArg (fun τ : PathTransport A G => τ.gauge g.1) f.2).trans g.2)⟩
  id_comp _ := Subtype.ext (funext fun _ => one_mul _)
  comp_id _ := Subtype.ext (funext fun _ => mul_one _)
  assoc _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)
  inv {ρ _} f := ⟨fun x => (f.1 x)⁻¹,
    (congrArg (fun τ : PathTransport A G => τ.gauge fun x => (f.1 x)⁻¹) f.2).symm.trans
      ((PathTransport.gauge_gauge (τ := ρ) f.1 _).trans
        ((congrArg (PathTransport.gauge ρ) (funext fun x => mul_inv_cancel (f.1 x))).trans
          (PathTransport.gauge_one ρ)))⟩
  inv_comp _ := Subtype.ext (funext fun _ => inv_mul_cancel _)
  comp_inv _ := Subtype.ext (funext fun _ => mul_inv_cancel _)

/-- Gauge theory with flat bundles, a system of fields with symmetries: on every manifold the
groupoid of flat bundles and gauge transformations; both restrict by composition with the
map. -/
def flatBundles (G : Type) [Group G] : (Restriction m)ᵒᵖ ⥤ Cat.{0, 0} where
  obj A := Cat.of (FlatBundle A.unop.obj.carrier G)
  map {A B} f := Functor.toCatHom
    { obj := fun ρ => PathTransport.comap ρ (Restriction.toContinuousMap f.unop)
      map := fun {ρ ρ'} h => ⟨h.1 ∘ f.unop.hom, by
        have := congrArg (fun τ => PathTransport.comap τ (Restriction.toContinuousMap f.unop)) h.2
        exact this⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism of flat bundles that comes from an equality is the gauge transformation by the
constant function `1`. -/
theorem FlatBundle.eqToHom_val {A : Type} [TopologicalSpace A] {G : Type} [Group G]
    {ρ ρ' : FlatBundle A G} (h : ρ = ρ') : (eqToHom h).1 = fun _ => 1 := by
  cases h
  rfl

/-- **Flat bundles with their gauge transformations are local.**  At every gluing of oriented
bordisms, the groupoid of flat bundles on the glued bordism is the fibre product of the
groupoids of flat bundles on the two pieces over the groupoid of flat bundles on the common
boundary.  Here the isomorphism in a triple matters: two flat bundles on the pieces with a
gauge transformation between their restrictions to the boundary, which need not be equal, are
clutched to a flat bundle on the glued bordism; and two gauge transformations on the pieces
which agree on the boundary come from exactly one gauge transformation on the glued bordism. -/
theorem isFibreProductOfFields_flatBundles (G : Type) [Group G]
    {M₀ M₁ M₂ : _root_.BordismB.ClosedOrientedManifold m} (X : _root_.BordismB M₀ M₁)
    (X' : _root_.BordismB M₁ M₂) :
    IsFibreProductOfFields (flatBundles G) X.forget X'.forget := by
  rw [isFibreProductOfFields_iff]
  have hglue := fun (a : PathTransport X.carrier G) (b : PathTransport X'.carrier G) hab =>
    (_root_.BordismB.isGluing_glue X X').existsUnique_pathTransport a b hab
  have hseam : ∀ w, (seamIso (flatBundles G) X.forget X'.forget w).hom.1 = fun _ => 1 :=
    fun w => by
      simp only [seamIso, eqToIso.hom]
      exact FlatBundle.eqToHom_val _
  constructor
  · intro (a : PathTransport X.carrier G) (b : PathTransport X'.carrier G) φ
    let k : M₁.carrier → G := φ.hom.1
    have hk : (a.comap X.outEnd).gauge k = b.comap X'.inEnd := φ.hom.2
    have hinj : Function.Injective X'.inEnd := fun _ _ h =>
      (Prod.ext_iff.1 (X'.injective_inCollar h)).2
    let K : X'.carrier → G := Function.extend X'.inEnd k fun _ => 1
    have hK : ∀ y, K (X'.inEnd y) = k y := fun y => hinj.extend_apply k _ y
    have hb : (b.gauge fun x => (K x)⁻¹).gauge K = b := by
      rw [PathTransport.gauge_gauge]
      simp only [inv_mul_cancel]
      exact PathTransport.gauge_one b
    have hab : a.comap X.outEnd = (b.gauge fun x => (K x)⁻¹).comap X'.inEnd := by
      rw [PathTransport.comap_gauge, ← hk, PathTransport.gauge_gauge]
      refine (PathTransport.gauge_one _).symm.trans (congrArg _ (funext fun y => ?_))
      simp only [Function.comp_apply, hK, mul_inv_cancel]
    obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := hglue a _ hab
    let β₀ : @Iso (FlatBundle X'.carrier G) _ (b.gauge fun x => (K x)⁻¹) b :=
      ⟨⟨K, hb⟩, ⟨fun x => (K x)⁻¹, rfl⟩, Subtype.ext (funext fun x => mul_inv_cancel (K x)),
        Subtype.ext (funext fun x => inv_mul_cancel (K x))⟩
    let α₀ : @Iso (FlatBundle X.carrier G) _
        (w.comap (_root_.BordismB.isGluing_glue X X').left) a := eqToIso hw₁
    let β₁ : @Iso (FlatBundle X'.carrier G) _
        (w.comap (_root_.BordismB.isGluing_glue X X').right) (b.gauge fun x => (K x)⁻¹) :=
      eqToIso hw₂
    have e₁ : α₀.hom.1 = fun _ => 1 := FlatBundle.eqToHom_val (A := X.carrier) hw₁
    have e₂ : β₁.hom.1 = fun _ => 1 := FlatBundle.eqToHom_val (A := X'.carrier) hw₂
    refine ⟨w, α₀, β₁ ≪≫ β₀, Subtype.ext (funext fun (y : M₁.carrier) => ?_)⟩
    have e₃ := congrFun (hseam w) y
    change α₀.hom.1 (X.outEnd y) * k y =
      (seamIso (flatBundles G) X.forget X'.forget w).hom.1 y *
        (β₁.hom.1 (X'.inEnd y) * K (X'.inEnd y))
    rw [e₁, e₂, e₃]
    change (1 : G) * k y = 1 * (1 * K (X'.inEnd y))
    rw [hK y, one_mul, one_mul]
  · intro (w : PathTransport (_root_.BordismB.glue X X').carrier G)
      (w' : PathTransport (_root_.BordismB.glue X X').carrier G) f g hfg
    have hfg' : ∀ y : M₁.carrier, f.1 (X.outCollar (Manifold.halfLineMk 0, y)) =
        g.1 (X'.inCollar (Manifold.halfLineMk 0, y)) := fun y => by
      have := congrFun (congrArg Subtype.val hfg) y
      change f.1 (X.outEnd y) * (seamIso (flatBundles G) X.forget X'.forget w').hom.1 y =
        (seamIso (flatBundles G) X.forget X'.forget w).hom.1 y * g.1 (X'.inEnd y) at this
      have s₁ : (seamIso (flatBundles G) X.forget X'.forget w').hom.1 y = 1 :=
        congrFun (hseam w') y
      have s₂ : (seamIso (flatBundles G) X.forget X'.forget w).hom.1 y = 1 :=
        congrFun (hseam w) y
      calc f.1 (X.outEnd y)
          = f.1 (X.outEnd y) * (seamIso (flatBundles G) X.forget X'.forget w').hom.1 y := by
            rw [s₁, mul_one]
        _ = (seamIso (flatBundles G) X.forget X'.forget w).hom.1 y * g.1 (X'.inEnd y) := this
        _ = g.1 (X'.inEnd y) := by rw [s₂, one_mul]
    let H : (_root_.BordismB.glue X X').carrier → G := GluedSpace.desc f.1 g.1 hfg'
    have hH : w.gauge H = w' := by
      obtain ⟨u, -, huniq⟩ := hglue (w'.comap (_root_.BordismB.isGluing_glue X X').left)
        (w'.comap (_root_.BordismB.isGluing_glue X X').right) (by
          rw [← PathTransport.comap_comp, ← PathTransport.comap_comp]
          exact congrArg w'.comap (glueLeft_comp_outEnd X.forget X'.forget))
      exact (huniq (w.gauge H) ⟨f.2, g.2⟩).trans (huniq w' ⟨rfl, rfl⟩).symm
    refine ⟨⟨H, hH⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨H', hH'⟩ ⟨h₁, h₂⟩
    refine Subtype.ext (funext fun p => ?_)
    rcases exists_glueLeft_or_glueRight X.forget X'.forget p with ⟨x, rfl⟩ | ⟨x', rfl⟩
    · exact congrFun (congrArg Subtype.val h₁) x
    · exact congrFun (congrArg Subtype.val h₂) x'

/-! ### Symmetries count: trivial bundles and their gauge transformations -/

/-- The trivial principal bundles with structure group `G`: on every manifold there is one
field, the trivial bundle, and its symmetries are the gauge transformations, the continuous maps
from the manifold to `G`; the composite of two symmetries is their pointwise product. -/
def trivialBundles (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (Restriction m)ᵒᵖ ⥤ Cat.{0, 0} where
  obj A := Cat.of (SingleObj C(A.unop.obj.carrier, G))
  map f :=
    (SingleObj.mapHom _ _
      (ContinuousMap.compMonoidHom' (Restriction.toContinuousMap f.unop))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

section TrivialBundles

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Clutching.**  The trivial bundles are local at a gluing exactly when every gauge
transformation `φ` of the common boundary `Y₁` is the quotient of the restrictions of a gauge
transformation `b` of `X'` and a gauge transformation `a` of `X`.  The triple of the trivial
bundles on `X` and on `X'` with the isomorphism `φ` on `Y₁` is the bundle on the glued bordism
clutched by `φ`, and it is trivial exactly when `φ` is such a quotient.  The symmetries
themselves always glue. -/
theorem isFibreProductOfFields_trivialBundles_iff (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields (trivialBundles G) X X' ↔
      ∀ φ : C(Y₁.carrier, G), ∃ (a : C(X.carrier, G)) (b : C(X'.carrier, G)),
        ∀ y, φ y = b (X'.inEnd y) * (a (X.outEnd y))⁻¹ := by
  rw [isFibreProductOfFields_iff]
  have hseam : ∀ w, (seamIso (trivialBundles G) X X' w).hom = (1 : C(Y₁.carrier, G)) := by
    intro w
    simp only [seamIso, eqToIso.hom]
    rfl
  constructor
  · rintro ⟨h, -⟩ φ
    let φ' : SingleObj.star C(Y₁.carrier, G) ≅ SingleObj.star C(Y₁.carrier, G) :=
      ⟨φ, (φ⁻¹ : C(Y₁.carrier, G)), inv_mul_cancel φ, mul_inv_cancel φ⟩
    obtain ⟨w, α, β, hαβ⟩ := h (SingleObj.star _) (SingleObj.star _) φ'
    rw [hseam] at hαβ
    let a : C(X.carrier, G) := α.hom
    let b : C(X'.carrier, G) := β.hom
    have hab : φ * a.comp X.outEnd = b.comp X'.inEnd * 1 := hαβ
    refine ⟨a, b, fun y => ?_⟩
    have := DFunLike.congr_fun hab y
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, mul_one] at this
    rw [← this, mul_inv_cancel_right]
  · intro h
    refine ⟨fun _ _ φ => ?_, fun _ _ f g hfg => ?_⟩
    · let φ₀ : C(Y₁.carrier, G) := φ.hom
      obtain ⟨a, b, hab⟩ := h φ₀
      let α : SingleObj.star C(X.carrier, G) ≅ SingleObj.star C(X.carrier, G) :=
        ⟨a, (a⁻¹ : C(X.carrier, G)), inv_mul_cancel a, mul_inv_cancel a⟩
      let β : SingleObj.star C(X'.carrier, G) ≅ SingleObj.star C(X'.carrier, G) :=
        ⟨b, (b⁻¹ : C(X'.carrier, G)), inv_mul_cancel b, mul_inv_cancel b⟩
      refine ⟨SingleObj.star C((glue X X').carrier, G), α, β, ?_⟩
      let σ : C(Y₁.carrier, G) :=
        (seamIso (trivialBundles G) X X' (SingleObj.star C((glue X X').carrier, G))).hom
      have hσ : σ = 1 := hseam _
      show φ₀ * a.comp X.outEnd = b.comp X'.inEnd * σ
      rw [hσ]
      refine ContinuousMap.ext fun y => ?_
      simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, mul_one, hab y,
        inv_mul_cancel_right]
    · rw [hseam, hseam] at hfg
      let f₀ : C(X.carrier, G) := f
      let g₀ : C(X'.carrier, G) := g
      have hfg' : 1 * f₀.comp X.outEnd = g₀.comp X'.inEnd * 1 := hfg
      rw [one_mul, mul_one] at hfg'
      exact existsUnique_continuousMap_glue X X' f₀ g₀ hfg'

/-- The trivial bundles are local at a gluing along the empty manifold: on a disjoint union,
a gauge transformation is a pair of gauge transformations. -/
theorem isFibreProductOfFields_trivialBundles_of_isEmpty [IsEmpty Y₁.carrier]
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields (trivialBundles G) X X' :=
  (isFibreProductOfFields_trivialBundles_iff G X X').2 fun _ => ⟨1, 1, fun y => isEmptyElim y⟩

/-- The trivial bundles are local when a cylinder is glued on: a gauge transformation of the
common boundary extends over the cylinder. -/
theorem isFibreProductOfFields_trivialBundles_cylinder (X : BordismB Y₀ Y₁) :
    IsFibreProductOfFields (trivialBundles G) X (cylinder Y₁) :=
  (isFibreProductOfFields_trivialBundles_iff G X (cylinder Y₁)).2 fun φ =>
    ⟨1, φ.comp ⟨fun p : Set.Icc (0 : ℝ) 1 × Y₁.carrier => p.2, continuous_snd⟩, fun y => by
      simp only [ContinuousMap.one_apply, inv_one, mul_one]
      rfl⟩

/-- **The circle cut into two intervals.**  The interval with both end points outgoing and the
interval with both end points incoming glue to a circle.  For a discrete group `G` with more
than one element, the trivial bundles are not local at this gluing: a gauge transformation of
an interval is constant, so the gauge transformation of the two end points with the values `1`
and `g ≠ 1` is no quotient of gauge transformations of the intervals.  It clutches the two
trivial bundles to a non-trivial bundle on the circle. -/
theorem not_isFibreProductOfFields_trivialBundles_circle [DiscreteTopology G] [Nontrivial G] :
    ¬ IsFibreProductOfFields (trivialBundles G)
      (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget
      _root_.BordismB.evaluationInterval.forget := by
  rw [isFibreProductOfFields_trivialBundles_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let p : EuclideanSpace ℝ (Fin 0) := 0
  obtain ⟨a, b, hab⟩ := h ⟨Sum.elim (fun _ => 1) (fun _ => g),
    Continuous.sumElim continuous_const continuous_const⟩
  have hpt : ConnectedSpace _root_.BordismB.positivePoint.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have hconn : PreconnectedSpace (_root_.BordismB.cylinder _root_.BordismB.positivePoint).carrier :=
    (_root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint).toPreconnectedSpace
  have ha : a ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.outEnd
        (Sum.inl p)) =
      a ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.outEnd (Sum.inr p)) :=
    PreconnectedSpace.constant hconn a.continuous
  have hb : b (_root_.BordismB.evaluationInterval.inEnd (Sum.inl p)) =
      b (_root_.BordismB.evaluationInterval.inEnd (Sum.inr p)) :=
    PreconnectedSpace.constant hconn b.continuous
  have h₁ := hab (Sum.inl p)
  have h₂ := hab (Sum.inr p)
  change _ = b (_root_.BordismB.evaluationInterval.inEnd (Sum.inl p)) *
    (a ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.outEnd (Sum.inl p)))⁻¹
    at h₁
  change _ = b (_root_.BordismB.evaluationInterval.inEnd (Sum.inr p)) *
    (a ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.outEnd (Sum.inr p)))⁻¹
    at h₂
  rw [← ha, ← hb, ← h₁] at h₂
  exact hg h₂

/-- Side by side, the same two intervals glue along the empty manifold to two intervals, and
there the trivial bundles are local. -/
theorem isFibreProductOfFields_trivialBundles_intervals :
    IsFibreProductOfFields (trivialBundles G) _root_.BordismB.evaluationInterval.forget
      (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget :=
  haveI : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  isFibreProductOfFields_trivialBundles_of_isEmpty G _ _

end TrivialBundles

end BordismB

end Unoriented

end
