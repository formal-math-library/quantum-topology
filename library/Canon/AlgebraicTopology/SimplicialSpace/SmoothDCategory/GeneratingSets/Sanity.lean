import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.GeneratingSets
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular.Structured
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.Lemmas.SimplicialPresheaf.CoverLocal
import Canon.Models.RepresentableRetract
import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.Geometry.Manifold.StructuredManifold.StructuredSite.Sanity
import Canon.Lemmas.Manifold.StructuredPlaneCover

/-!
# Tests for the generating sets `S_Δ`, `S_Γ` and `S_StCart`

The three sets are tested through their local objects among the levelwise discrete presheaves. A
Γ-set, pulled back to `S × Γ × Δ^ι`, is local for `S_Γ` exactly when it is special: the Γ-set of
subsets is, the empty Γ-set and the Γ-set of underlying sets are not. A simplicial set, placed
in one simplicial direction, is local for `S_Δ` exactly when its simplices compose uniquely and
it receives only constant maps from the nerve of the walking isomorphism: the nerve of a partial
order is, the nerve of the groupoid with two isomorphic objects and the union of two edges of a
triangle are not. A presheaf of sets on `S`, pulled back to `S × Γ × Δ^ι`, is local for the third
set exactly when it satisfies the sheaf condition for every covering: the functions on the
subsets of a type are, a constant presheaf with two values is not where the empty family covers.
For the cartesian spaces, the three sets are the sets of the smooth multiple structure, up to
the local objects for `S_Δ`.

For a site of structured manifolds the generating sets are tested on the smooth manifolds: the
three half planes `0 < x`, `x < 1` and `x < 0` are a good open cover of the plane, while the empty
family is none and neither is the cover by the region below a parabola, a half plane and the
plane, whose first two members meet in two pieces; a good open cover is covering for the topology
of the site; the functions on the points form a local presheaf and those with at most two of three
values do not; with no simplicial direction the first set is empty.
-/

noncomputable section

namespace CategoryTheory.MultisimplicialPresheaf

open Limits MonoidalCategory Opposite Simplicial

variable {S : Type} [SmallCategory S] (ι : Type) (J : Precoverage S)

section Gamma

/-- Members: `Y_c ⊠ t_{κ,ℓ}` lies in `S_Γ`, for every object `c` of `S × Δ^ι`. -/
theorem segalLocalizer_mem_gammaGenerators (c : Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) (κ ℓ : ℕ) :
    (generatorTriple ι J).2.1
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (GammaObject.segalLocalizer κ ℓ)))) :=
  MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (GammaObject.segalLocalizer κ ℓ),
      Or.inl (MorphismProperty.ofHoms.mk ((κ, ℓ) : ℕ × ℕ))⟩⟩ :
      (Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom})

/-- Members: `Y_c ⊠ τ` lies in `S_Γ`, for every object `c` of `S × Δ^ι`. -/
theorem initial_mem_gammaGenerators (c : Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) :
    (generatorTriple ι J).2.1
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))))) :=
  MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (initial.to (GammaObject.representable.obj (op (FinPointed.of 0)))),
      Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
      (Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom})

/-- Local objects, sufficiency: a special Γ-set `G` (the Segal maps `G⟨κ+ℓ⟩ → G⟨κ⟩ × G⟨ℓ⟩` are
bijections and `G⟨0⟩` is a point), seen on `S × Γ × Δ^ι`, is a fibrant local object for `S_Γ`. -/
theorem isLocal_gammaGenerators_ofGammaSet (G : GammaObject Type)
    (h₁ : ∀ κ ℓ : ℕ, Function.Bijective fun g : G.obj (FinPointed.of (κ + ℓ)) =>
      (G.map (FinPointed.collapseLeft κ ℓ) g, G.map (FinPointed.collapseRight κ ℓ) g))
    (h₀ : Nonempty (Unique (G.obj (FinPointed.of 0)))) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1 (DiscretePresheaf.ofGammaSet S ι G) := by
  have := DiscretePresheaf.full_splitMiddle Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  have := DiscretePresheaf.essSurj_splitMiddle Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  refine ⟨DiscretePresheaf.injectiveFibrations_disc _, fun A B s hs => ?_⟩
  exact DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_of_externalProducts
    ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.snd _ _)
    (Prod.snd _ _ ⋙ G) GammaObject.localizingMaps
    (fun _ _ _ s hs => DiscretePresheaf.bijective_comp_of_gammaLocalizingMaps G h₁ h₀ s hs) s hs

/-- Local objects: when `S` has an object, a Γ-set `G`, seen on `S × Γ × Δ^ι`, is a fibrant
local object for `S_Γ` exactly when it is special: the Segal maps `G⟨κ+ℓ⟩ → G⟨κ⟩ × G⟨ℓ⟩` are
bijections and `G⟨0⟩` is a point. -/
theorem isLocal_gammaGenerators_ofGammaSet_iff [Nonempty S] (G : GammaObject Type) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1 (DiscretePresheaf.ofGammaSet S ι G) ↔
      (∀ κ ℓ : ℕ, Function.Bijective fun g : G.obj (FinPointed.of (κ + ℓ)) =>
        (G.map (FinPointed.collapseLeft κ ℓ) g, G.map (FinPointed.collapseRight κ ℓ) g)) ∧
        Nonempty (Unique (G.obj (FinPointed.of 0))) := by
  have := DiscretePresheaf.full_splitMiddle Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  have := DiscretePresheaf.essSurj_splitMiddle Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  refine ⟨fun hZ => ?_, fun h => isLocal_gammaGenerators_ofGammaSet ι J G h.1 h.2⟩
  obtain ⟨V⟩ := ‹Nonempty S›
  refine (DiscretePresheaf.bijective_comp_gammaLocalizingMaps_iff G).1 fun A B s hs => ?_
  exact (DiscretePresheaf.bijective_whiskerLeft_extReprMap_comp_iff
    ((op V, op fun _ => ⦋0⦌) : Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ)
    (Prod.snd (Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) FinPointed ⋙ G)
    ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.snd _ _) s).1
    ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (hZ.2 _ (MorphismProperty.ofHoms.mk
        (⟨(op V, op fun _ => ⦋0⦌), ⟨Arrow.mk s, hs⟩⟩ :
          (Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ) ×
            {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom}))))

/-- Example: the Γ-set of subsets `⟨k⟩ ↦ 𝒫{1, …, k}` (the Γ-set of the commutative monoid of
truth values under `or`), seen on `S × Γ × Δ^ι`, is a fibrant local object for `S_Γ`. -/
theorem isLocal_gammaGenerators_subsetGamma :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1
      (DiscretePresheaf.ofGammaSet S ι DiscretePresheaf.subsetGamma) :=
  isLocal_gammaGenerators_ofGammaSet ι J _ DiscretePresheaf.bijective_subsetGamma_collapse
    DiscretePresheaf.nonempty_unique_subsetGamma_zero

/-- Non-example (`τ`): the empty presheaf is not local for `S_Γ`, although its Segal maps
`∅ → ∅ × ∅` are bijections: its value at `⟨0⟩` is empty and not a point. -/
theorem not_isLocal_gammaGenerators_empty [Nonempty S] :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1
      (DiscretePresheaf.ofGammaSet S ι ((Functor.const FinPointed).obj PEmpty)) := fun h =>
  ((isLocal_gammaGenerators_ofGammaSet_iff ι J _).1 h).2.elim fun u => PEmpty.elim u.default

/-- Non-example (`τ`): the constant presheaf at a two-element set is not local for `S_Γ`: its
value at `⟨0⟩` is not a point. -/
theorem not_isLocal_gammaGenerators_const_bool [Nonempty S] :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1
      (DiscretePresheaf.ofGammaSet S ι ((Functor.const FinPointed).obj Bool)) := fun h =>
  ((isLocal_gammaGenerators_ofGammaSet_iff ι J _).1 h).2.elim fun u =>
    Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

/-- Non-example (`t_{1,1}`): the Γ-set of underlying sets `⟨k⟩ ↦ {∗, 1, …, k}`, represented by
`⟨1⟩`, is not local for `S_Γ`, although its value at `⟨0⟩` is a point: its Segal map
`{∗, 1, 2} → {∗, 1} × {∗, 1}` is not a bijection. -/
theorem not_isLocal_gammaGenerators_pointedGamma [Nonempty S] :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).2.1
      (DiscretePresheaf.ofGammaSet S ι DiscretePresheaf.pointedGamma) := fun h =>
  DiscretePresheaf.not_bijective_pointedGamma_collapse
    (((isLocal_gammaGenerators_ofGammaSet_iff ι J _).1 h).1 1 1)

/-- For `S` the cartesian spaces, `S_Γ` is the set `S_Γ` of the smooth multiple structure. -/
theorem gammaGenerators_cartesianSpace :
    (generatorTriple ι CartesianSpace.goodOpenCover).2.1 =
      SmoothMultisimplicialPresheaf.gammaLocalizers ι :=
  rfl

end Gamma

section Delta

/-- Members: `Y_c ⊠ φ_{a,b}`, with `φ_{a,b}` placed in the `k`th direction, lies in `S_Δ`, for
every object `c` of `S × Γ × Δ^{ι ∖ {k}}`. -/
theorem deltaSegalLocalizer_mem_deltaGenerators (k : ι)
    (c : (Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) (a b : ℕ) :
    (generatorTriple ι J).1
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (SimplicialPresheaf.deltaSegalLocalizer a b)))) :=
  (MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (SimplicialPresheaf.deltaSegalLocalizer a b),
      Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ))⟩⟩ :
      ((Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
          SimplicialPresheaf.completeSegalMaps f.hom})⟩

/-- Members: `Y_c ⊠ x`, with the completeness map `x : E ⟶ Y_[0]` placed in the `k`th
direction, lies in `S_Δ`, for every object `c` of `S × Γ × Δ^{ι ∖ {k}}`. -/
theorem completenessMap_mem_deltaGenerators (k : ι)
    (c : (Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) :
    (generatorTriple ι J).1
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap))) :=
  (MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk SimplicialPresheaf.completenessMap,
      Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
      ((Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
          SimplicialPresheaf.completeSegalMaps f.hom})⟩

/-- With no simplicial direction (`d = 0`), `S_Δ` is empty. -/
theorem deltaGenerators_eq_bot [IsEmpty ι] : (generatorTriple ι J).1 = ⊥ := by
  ext X Y f
  exact ⟨fun hf => ((MorphismProperty.iSup_iff _ _).1 hf).elim fun k _ => isEmptyElim k,
    fun hf => hf.elim⟩

/-- The completeness map seen by a simplicial set `K`, made a levelwise discrete Δ-space:
precomposition with `x : E ⟶ Y_[0]` is a bijection on maps exactly when every map of simplicial
sets from the nerve of the walking isomorphism to `K` factors through the point, in exactly one
way. -/
theorem bijective_completenessMap_comp_iff (K : SSet.{0}) :
    Function.Bijective (fun ψ : SimplicialPresheaf.discrete.obj Δ[0] ⟶
        K ⋙ Functor.const SimplexCategoryᵒᵖ => SimplicialPresheaf.completenessMap ≫ ψ) ↔
      Function.Bijective fun v : Δ[0] ⟶ K =>
        SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v :=
  DiscretePresheaf.bijective_whiskerRight_comp_iff _ _

/-- Local objects, sufficiency: a simplicial set `K` whose simplices compose uniquely (every
`a`-simplex and `b`-simplex, the last vertex of the first being the first vertex of the second,
are the two ends of exactly one `(a + b)`-simplex) and which receives only constant maps from
the nerve of the walking isomorphism, placed in the `k`th direction of `S × Γ × Δ^ι`, is a
fibrant local object for `S_Δ`. -/
theorem isLocal_deltaGenerators_ofSimplicialSet (k : ι) (K : SSet.{0})
    (hseg : ∀ (a b : ℕ) (p : K _⦋a⦌) (q : K _⦋b⦌),
      K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
        K.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
      ∃! z : K _⦋a + b⦌, K.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
        K.map (SimplexCategory.subinterval a b le_rfl).op z = q)
    (hcomp : Function.Bijective fun v : Δ[0] ⟶ K =>
      SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).1
      (DiscretePresheaf.ofSimplicialSet (Sᵒᵖ × FinPointed) k K) := by
  refine DiscretePresheaf.isLocal_iSup_directionProducts k K
    SimplicialPresheaf.completeSegalMaps ?_ ?_
  · rintro A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact (DiscretePresheaf.bijective_comp_deltaSegalLocalizer_iff K a b).2 (hseg a b)
    · exact (bijective_completenessMap_comp_iff K).2 hcomp
  · rintro T A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact DiscretePresheaf.bijective_comp_deltaSegalLocalizer_const T a b
    · exact DiscretePresheaf.bijective_comp_discrete_from_coherentIso_const T

/-- Local objects: when `S` has an object, a simplicial set `K`, placed in the `k`th direction
of `S × Γ × Δ^ι`, is a fibrant local object for `S_Δ` exactly when it is a complete Segal
object: its simplices compose uniquely, and every map from the nerve of the walking isomorphism
to `K` factors through the point, in exactly one way. -/
theorem isLocal_deltaGenerators_ofSimplicialSet_iff [Nonempty S] (k : ι) (K : SSet.{0}) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).1
        (DiscretePresheaf.ofSimplicialSet (Sᵒᵖ × FinPointed) k K) ↔
      (∀ (a b : ℕ) (p : K _⦋a⦌) (q : K _⦋b⦌),
        K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          K.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : K _⦋a + b⦌, K.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          K.map (SimplexCategory.subinterval a b le_rfl).op z = q) ∧
        Function.Bijective fun v : Δ[0] ⟶ K =>
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := by
  refine ⟨fun hZ => ?_, fun h => isLocal_deltaGenerators_ofSimplicialSet ι J k K h.1 h.2⟩
  obtain ⟨V⟩ := ‹Nonempty S›
  have : Nonempty (Sᵒᵖ × FinPointed) := ⟨(op V, FinPointed.of 0)⟩
  have key := DiscretePresheaf.bijective_comp_of_isLocal_iSup_directionProducts k K
    SimplicialPresheaf.completeSegalMaps hZ
  exact ⟨fun a b => (DiscretePresheaf.bijective_comp_deltaSegalLocalizer_iff K a b).1
      (key _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))),
    (bijective_completenessMap_comp_iff K).1 (key _ (Or.inr (MorphismProperty.ofHoms.mk ())))⟩

/-- Example: the nerve of a partial order `P`, placed in the `k`th direction of `S × Γ × Δ^ι`,
is a fibrant local object for `S_Δ`: chains compose, and an isomorphism of a partial order is an
identity. For `P = {0 ≤ 1}` this is the walking arrow. -/
theorem isLocal_deltaGenerators_nerve (k : ι) (P : Type) [PartialOrder P] :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).1
      (DiscretePresheaf.ofSimplicialSet (Sᵒᵖ × FinPointed) k
        (DiscretePresheaf.relNerve fun x y : P => x ≤ y)) :=
  isLocal_deltaGenerators_ofSimplicialSet ι J k _
    (DiscretePresheaf.relNerve_existsUnique_filler fun _ _ _ => le_trans)
    (DiscretePresheaf.bijective_from_coherentIso_comp_relNerve fun _ _ => le_antisymm)

/-- Example: every constant presheaf, levelwise discrete, is a fibrant local object for
`S_Δ`. -/
theorem isLocal_deltaGenerators_const (T : Type) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).1
      ((Functor.const ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ)).obj T ⋙
        Functor.const SimplexCategoryᵒᵖ) := by
  refine DiscretePresheaf.isLocal_iSup_directionProducts_const _ ι T
    SimplicialPresheaf.completeSegalMaps ?_
  rintro A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
  · exact DiscretePresheaf.bijective_comp_deltaSegalLocalizer_const T a b
  · exact DiscretePresheaf.bijective_comp_discrete_from_coherentIso_const T

/-- Non-example (completeness): the nerve of the groupoid with two objects and exactly one
morphism between any two of them (the chains of the relation on the truth values that always
holds), placed in the `k`th direction, is not local for `S_Δ`, although its simplices compose
uniquely: the walking isomorphism maps to it without being constant. -/
theorem not_isLocal_deltaGenerators_chaotic [Nonempty S] (k : ι) :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).1
      (DiscretePresheaf.ofSimplicialSet (Sᵒᵖ × FinPointed) k
        (DiscretePresheaf.relNerve fun _ _ : Bool => True)) := fun h =>
  DiscretePresheaf.not_bijective_from_coherentIso_comp_relNerve_top
    ((isLocal_deltaGenerators_ofSimplicialSet_iff ι J k _).1 h).2

/-- Non-example (Segal maps): the union of the two edges `0 → 1` and `1 → 2` of the triangle
(the chains of the relation `i ≤ j ≤ i + 1` on `{0, 1, 2}`), placed in the `k`th direction, is
not local for `S_Δ`, although it receives only constant maps from the nerve of the walking
isomorphism: the two edges have no composite. -/
theorem not_isLocal_deltaGenerators_steps [Nonempty S] (k : ι) :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).1
      (DiscretePresheaf.ofSimplicialSet (Sᵒᵖ × FinPointed) k
        (DiscretePresheaf.relNerve DiscretePresheaf.stepRel)) := fun h =>
  DiscretePresheaf.not_relNerve_stepRel_filler
    (((isLocal_deltaGenerators_ofSimplicialSet_iff ι J k _).1 h).1 1 1)

end Delta

section Cech

open CategoryTheory.Presheaf CategoryTheory.Presheaf.CechSanity DiscretePresheaf

variable {I : Type} {U : I → S} {V : S} (f : ∀ i, U i ⟶ V) (F : Sᵒᵖ ⥤ Type)

/-- The vertex over `W` of the Čech nerve of the family `f` given by a member `i` and a map
`g : W ⟶ U i`. -/
def cechVertex {W : S} (i : I) (g : W ⟶ U i) : ((cechNerve f).obj (op W)).obj (op ⦋0⦌) :=
  simplex f ⟨fun _ => ⟨i, g⟩, fun _ _ => rfl⟩

/-- Every vertex of the Čech nerve over `W` is given by a member and a map from `W` to it. -/
theorem exists_cechVertex {W : S} (y : ((cechNerve f).obj (op W)).obj (op ⦋0⦌)) :
    ∃ (i : I) (g : W ⟶ U i), y = cechVertex f i g := by
  obtain ⟨p, rfl⟩ := (simplex_bijective f W 0).2 y
  refine ⟨(p.1 0).1, (p.1 0).2, congrArg (simplex f) (Subtype.ext (funext fun k => ?_))⟩
  rw [Fin.fin_one_eq_zero k]

/-- Restriction along `h : W' ⟶ W` precomposes the map of a vertex with `h`. -/
theorem map_cechVertex {W W' : S} (h : W' ⟶ W) (i : I) (g : W ⟶ U i) :
    ((cechNerve f).map h.op).app (op ⦋0⦌) (cechVertex f i g) = cechVertex f i (h ≫ g) :=
  map_simplex f h _

/-- Two maps `g : W ⟶ U i` and `h : W ⟶ U j` that agree over `V` are the two ends of an edge of
the Čech nerve over `W`. -/
theorem exists_cechEdge {W : S} {i j : I} (g : W ⟶ U i) (h : W ⟶ U j)
    (hgh : g ≫ f i = h ≫ f j) :
    ∃ e : ((cechNerve f).obj (op W)).obj (op ⦋1⦌),
      ((cechNerve f).obj (op W)).δ 1 e = cechVertex f i g ∧
        ((cechNerve f).obj (op W)).δ 0 e = cechVertex f j h := by
  have hp : ∀ k l : Fin 2, ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) k).2 ≫
      f ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) k).1 =
      ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) l).2 ≫
        f ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) l).1 := by
    intro k l
    fin_cases k <;> fin_cases l
    · rfl
    · exact hgh
    · exact hgh.symm
    · rfl
  refine ⟨simplex f ⟨![⟨i, g⟩, ⟨j, h⟩], hp⟩, ?_, ?_⟩
  · rw [δ_simplex]
    exact congrArg (simplex f) (Subtype.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl))
  · rw [δ_simplex]
    exact congrArg (simplex f) (Subtype.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl))

variable {f F}

/-- The family of elements of a map `φ` from the Čech nerve to a levelwise discrete presheaf:
the value of `φ` at the vertex of the member `i` over `U i` itself. -/
def cechFamily (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ) (i : I) :
    F.obj (op (U i)) :=
  (φ.app (op (U i))).app (op ⦋0⦌) (cechVertex f i (𝟙 (U i)))

/-- A map from the Čech nerve to a levelwise discrete presheaf sends the vertex of `g : W ⟶ U i`
to the restriction along `g` of the element of its family at `i`. -/
theorem app_cechVertex (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ) {W : S} (i : I)
    (g : W ⟶ U i) :
    (φ.app (op W)).app (op ⦋0⦌) (cechVertex f i g) = F.map g.op (cechFamily φ i) := by
  have h := congrArg (fun τ => τ.app (op ⦋0⦌) (cechVertex f i (𝟙 (U i)))) (φ.naturality g.op)
  have e := map_cechVertex f g i (𝟙 (U i))
  rw [Category.comp_id] at e
  rw [← e]
  exact h

/-- A map from the Čech nerve to a levelwise discrete presheaf is determined by its family. -/
theorem cechHom_ext {φ φ' : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ}
    (h : ∀ i, cechFamily φ i = cechFamily φ' i) : φ = φ' := by
  ext W : 2
  refine hom_ext_vertices fun y => ?_
  obtain ⟨i, g, rfl⟩ := exists_cechVertex f y
  exact (app_cechVertex φ i g).trans ((congrArg _ (h i)).trans (app_cechVertex φ' i g).symm)

/-- The family of a map from the Čech nerve to a levelwise discrete presheaf is compatible: its
elements at `i` and at `j` have the same restriction along maps `g : W ⟶ U i` and `h : W ⟶ U j`
that agree over `V`. -/
theorem cechFamily_compatible (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ)
    {W : S} {i j : I} (g : W ⟶ U i) (h : W ⟶ U j) (hgh : g ≫ f i = h ≫ f j) :
    F.map g.op (cechFamily φ i) = F.map h.op (cechFamily φ j) := by
  obtain ⟨e, h1, h0⟩ := exists_cechEdge f g h hgh
  rw [← app_cechVertex φ i g, ← app_cechVertex φ j h, ← h1, ← h0]
  exact (app_map (φ.app (op W)) (SimplexCategory.δ 1).op e).trans
    (app_map (φ.app (op W)) (SimplexCategory.δ 0).op e).symm

variable (f F)

/-- The value at a vertex of the Čech nerve of a family of elements `x i ∈ F(U i)`: the vertex of
`g : W ⟶ U i` goes to the restriction of `x i` along `g`. -/
def cechValue (x : ∀ i, F.obj (op (U i))) (W : S)
    (y : ((cechNerve f).obj (op W)).obj (op ⦋0⦌)) : F.obj (op W) :=
  F.map (((Equiv.ofBijective _ (simplex_bijective f W 0)).symm y).1 0).2.op
    (x (((Equiv.ofBijective _ (simplex_bijective f W 0)).symm y).1 0).1)

theorem cechValue_simplex (x : ∀ i, F.obj (op (U i))) {W : S} (q : Tuple f W 0) :
    cechValue f F x W (simplex f q) = F.map (q.1 0).2.op (x (q.1 0).1) := by
  unfold cechValue
  rw [Equiv.ofBijective_symm_apply_apply]

theorem cechValue_cechVertex (x : ∀ i, F.obj (op (U i))) {W : S} (i : I) (g : W ⟶ U i) :
    cechValue f F x W (cechVertex f i g) = F.map g.op (x i) :=
  cechValue_simplex f F x _

/-- The map of a compatible family, over one object `W`: the map of simplicial sets that sends
the vertex of `g : W ⟶ U i` to the restriction of `x i` along `g`. -/
def cechHomOfFamilyApp (x : ∀ i, F.obj (op (U i)))
    (hx : ∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
      F.map g.op (x i) = F.map h.op (x j)) (W : S) :
    (cechNerve f).obj (op W) ⟶ disc (F.obj (op W)) :=
  homOfVertices (Y := (cechNerve f).obj (op W)) (T := F.obj (op W)) (cechValue f F x W) <| by
    intro e
    obtain ⟨p, rfl⟩ := (simplex_bijective f W 1).2 e
    exact (congrArg (cechValue f F x W) (δ_simplex f 0 p)).trans
      ((cechValue_simplex f F x _).trans ((hx W _ _ _ _ (p.2 _ _)).trans
        ((cechValue_simplex f F x _).symm.trans
          (congrArg (cechValue f F x W) (δ_simplex f 1 p)).symm)))

theorem cechHomOfFamilyApp_cechVertex (x : ∀ i, F.obj (op (U i)))
    (hx : ∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
      F.map g.op (x i) = F.map h.op (x j)) {W : S} (i : I) (g : W ⟶ U i) :
    (cechHomOfFamilyApp f F x hx W).app (op ⦋0⦌) (cechVertex f i g) = F.map g.op (x i) :=
  (homOfVertices_app_zero _ _ _).trans (cechValue_cechVertex f F x i g)

/-- A compatible family of elements `x i ∈ F(U i)` as a map from the Čech nerve to `F`, made
levelwise discrete. -/
def cechHomOfFamily (x : ∀ i, F.obj (op (U i)))
    (hx : ∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
      F.map g.op (x i) = F.map h.op (x j)) :
    cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ where
  app W := cechHomOfFamilyApp f F x hx W.unop
  naturality W W' h := by
    refine hom_ext_vertices fun y => ?_
    obtain ⟨i, g, rfl⟩ := exists_cechVertex f y
    have e1 : (cechHomOfFamilyApp f F x hx W'.unop).app (op ⦋0⦌)
        (((cechNerve f).map h.unop.op).app (op ⦋0⦌) (cechVertex f i g)) =
          F.map (h.unop ≫ g).op (x i) := by
      rw [map_cechVertex, cechHomOfFamilyApp_cechVertex]
    have e2 : F.map h ((cechHomOfFamilyApp f F x hx W.unop).app (op ⦋0⦌) (cechVertex f i g)) =
        F.map h (F.map g.op (x i)) := by
      rw [cechHomOfFamilyApp_cechVertex]
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [op_comp, Functor.map_comp]
    rfl

/-- The family of the map of a compatible family is the family. -/
theorem cechFamily_cechHomOfFamily (x : ∀ i, F.obj (op (U i)))
    (hx : ∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
      F.map g.op (x i) = F.map h.op (x j)) (i : I) :
    cechFamily (cechHomOfFamily f F x hx) i = x i := by
  refine (cechHomOfFamilyApp_cechVertex f F x hx i (𝟙 (U i))).trans ?_
  simp

/-- The Yoneda lemma for the levelwise discrete representable presheaf `Y_V`: its maps to a
presheaf of sets `F`, made levelwise discrete, are the elements of `F(V)`. -/
def discYonedaEquivBase (V : S) :
    (((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
      F ⋙ Functor.const SimplexCategoryᵒᵖ) ≃ F.obj (op V) :=
  (discHomEquiv (yoneda.obj V) F).trans yonedaEquiv

/-- The family of the composite of `i_{U,V}` with the map of an element `t ∈ F(V)` consists of
the restrictions of `t` to the members. -/
theorem cechFamily_augmentation_comp
    (ψ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
      F ⋙ Functor.const SimplexCategoryᵒᵖ) (i : I) :
    cechFamily (cechNerveAugmentation f ≫ ψ) i = F.map (f i).op (discYonedaEquivBase F V ψ) := by
  have h1 : ((cechNerveAugmentation f).app (op (U i))).app (op ⦋0⦌) (cechVertex f i (𝟙 (U i))) =
      𝟙 (U i) ≫ f i :=
    cechNerveAugmentation_simplex f _ 0
  have h2 := NatTrans.naturality_apply (discHomEquiv (yoneda.obj V) F ψ) (f i).op (𝟙 V)
  change (ψ.app (op (U i))).app (op ⦋0⦌)
    (((cechNerveAugmentation f).app (op (U i))).app (op ⦋0⦌) (cechVertex f i (𝟙 (U i)))) = _
  rw [h1, Category.id_comp]
  refine Eq.trans ?_ h2
  change _ = (ψ.app (op (U i))).app (op ⦋0⦌) (f i ≫ 𝟙 V)
  rw [Category.comp_id]

/-- Precomposition with the map `i_{U,V} : c_U ⟶ Y_V` from the Čech nerve of a family `U` over
`V` is a bijection on maps into a presheaf of sets `F`, made levelwise discrete, exactly when
every compatible family of elements of `F` on the members is the family of restrictions of
exactly one element of `F(V)`. -/
theorem bijective_cechNerveAugmentation_comp_iff :
    Function.Bijective (fun ψ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
        F ⋙ Functor.const SimplexCategoryᵒᵖ => cechNerveAugmentation f ≫ ψ) ↔
      ∀ x : ∀ i, F.obj (op (U i)),
        (∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
          F.map g.op (x i) = F.map h.op (x j)) →
        ∃! t : F.obj (op V), ∀ i, F.map (f i).op t = x i := by
  constructor
  · rintro ⟨hinj, hsurj⟩ x hx
    obtain ⟨ψ, hψ⟩ := hsurj (cechHomOfFamily f F x hx)
    have hψ' : cechNerveAugmentation f ≫ ψ = cechHomOfFamily f F x hx := hψ
    have ht : ∀ i, F.map (f i).op (discYonedaEquivBase F V ψ) = x i := fun i => by
      rw [← cechFamily_augmentation_comp, hψ', cechFamily_cechHomOfFamily]
    refine ⟨discYonedaEquivBase F V ψ, ht, fun t' ht' => ?_⟩
    have h : (discYonedaEquivBase F V).symm t' = ψ := by
      refine hinj (cechHom_ext fun i => ?_)
      change cechFamily (cechNerveAugmentation f ≫ (discYonedaEquivBase F V).symm t') i =
        cechFamily (cechNerveAugmentation f ≫ ψ) i
      rw [cechFamily_augmentation_comp, cechFamily_augmentation_comp, Equiv.apply_symm_apply,
        ht' i, ht i]
    rw [← h, Equiv.apply_symm_apply]
  · intro hF
    constructor
    · intro ψ ψ' h
      have h' : cechNerveAugmentation f ≫ ψ = cechNerveAugmentation f ≫ ψ' := h
      obtain ⟨t, -, ht⟩ := hF (cechFamily (cechNerveAugmentation f ≫ ψ))
        fun W i j g h hgh => cechFamily_compatible _ g h hgh
      apply (discYonedaEquivBase F V).injective
      rw [ht _ fun i => (cechFamily_augmentation_comp f F ψ i).symm,
        ht _ fun i => (cechFamily_augmentation_comp f F ψ' i).symm.trans (by rw [h'])]
    · intro φ
      obtain ⟨t, ht, -⟩ := hF (cechFamily φ) fun W i j g h hgh => cechFamily_compatible _ g h hgh
      refine ⟨(discYonedaEquivBase F V).symm t, cechHom_ext fun i => ?_⟩
      rw [cechFamily_augmentation_comp, Equiv.apply_symm_apply, ht]

/-- For the family of all arrows of a presieve `R` on `V`: precomposition with `i_{R,V}` is a
bijection on maps into a presheaf of sets `F`, made levelwise discrete, exactly when `F`
satisfies the sheaf condition for `R`. -/
theorem bijective_cechNerveAugmentation_presieve_comp_iff (R : Presieve V) :
    Function.Bijective (fun ψ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
        F ⋙ Functor.const SimplexCategoryᵒᵖ =>
        cechNerveAugmentation (fun i : R.uncurry => i.1.2) ≫ ψ) ↔
      Presieve.IsSheafFor F R := by
  rw [bijective_cechNerveAugmentation_comp_iff]
  constructor
  · intro h x hx
    obtain ⟨t, ht, hu⟩ := h (fun i => x i.1.2 i.2)
      fun W i j g h hgh => hx g h i.2 j.2 hgh
    exact ⟨t, fun Y g hg => ht ⟨⟨Y, g⟩, hg⟩, fun t' ht' => hu t' fun i => ht' i.1.2 i.2⟩
  · intro h x hx
    obtain ⟨t, ht, hu⟩ := h (fun Y g hg => x ⟨⟨Y, g⟩, hg⟩)
      fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hgh => hx Z ⟨⟨Y₁, f₁⟩, h₁⟩ ⟨⟨Y₂, f₂⟩, h₂⟩ g₁ g₂ hgh
    exact ⟨t, fun i => ht i.1.2 i.2, fun t' ht' => hu t' fun Y g hg => ht' ⟨⟨Y, g⟩, hg⟩⟩

end Cech

section Cover

open DiscretePresheaf

/-- Members: `Y_c ⊠ i_{R,V}` lies in the third set, for every object `c` of `Γ × Δ^ι`, every
object `V` of `S` and every covering `R` of `V`. -/
theorem cechMap_mem_coverGenerators (c : FinPointed × (ι → SimplexCategory)ᵒᵖ) {V : S}
    {R : Presieve V} (hR : R ∈ J.coverings V) :
    (generatorTriple ι J).2.2
      ((((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.fst _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)))) :=
  MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2),
      MorphismProperty.ofHoms.mk
        (⟨V, ⟨R, hR⟩⟩ : Σ V : S, {R : Presieve V // R ∈ J.coverings V})⟩⟩ :
      (FinPointed × (ι → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (Sᵒᵖ ⥤ SSet.{0}) // SimplicialPresheaf.cechMaps J f.hom})

/-- Where nothing is covered, the third set is empty. -/
theorem coverGenerators_bot : (generatorTriple ι (⊥ : Precoverage S)).2.2 = ⊥ := by
  ext A B s
  refine ⟨?_, fun hs => hs.elim⟩
  rintro ⟨⟨c, ⟨w, hw⟩⟩⟩
  obtain ⟨⟨V, R, hR⟩, -⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
  exact hR.elim

/-- Local objects: a presheaf of sets `F` on `S`, seen on `S × Γ × Δ^ι`, is a fibrant local
object for the third set exactly when it satisfies the sheaf condition for every covering:
every compatible family of elements of `F` on the arrows of a covering of `V` is the family of
restrictions of exactly one element of `F(V)`. -/
theorem isLocal_coverGenerators_ofPresheaf_iff (F : Sᵒᵖ ⥤ Type) :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).2.2 (ofPresheaf ι F) ↔
      ∀ (V : S) (R : Presieve V), R ∈ J.coverings V → Presieve.IsSheafFor F R := by
  have := full_splitFirst Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  have := essSurj_splitFirst Sᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
  constructor
  · intro hZ V R hR
    refine (bijective_cechNerveAugmentation_presieve_comp_iff F R).1 ?_
    exact (bijective_whiskerLeft_extReprMap_comp_iff
      ((FinPointed.of 0, op fun _ => ⦋0⦌) : FinPointed × (ι → SimplexCategory)ᵒᵖ)
      (Prod.snd (FinPointed × (ι → SimplexCategory)ᵒᵖ) Sᵒᵖ ⋙ F)
      ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.fst _ _) _).1
      ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
        (hZ.2 _ (cechMap_mem_coverGenerators ι J _ hR)))
  · intro h
    refine ⟨injectiveFibrations_disc _, fun A B s hs => ?_⟩
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.fst _ _)
      (Prod.snd _ _ ⋙ F) (SimplicialPresheaf.cechMaps J)
      (fun c A B s hs => by
        obtain ⟨⟨V, R, hR⟩⟩ := hs
        exact (bijective_cechNerveAugmentation_presieve_comp_iff F R).2 (h V R hR)) s hs

/-- Example: on the subsets of a type `X`, with the families of subsets that cover a subset as
coverings, the presheaf of the functions with values in `T` is a fibrant local object for the
third set: functions are glued from compatible functions on the members of a cover. -/
theorem isLocal_coverGenerators_functionsPresheaf (X T : Type) :
    SimplicialPresheaf.IsLocal (generatorTriple ι (subsetCover X)).2.2
      (ofPresheaf ι (functionsPresheaf X T)) :=
  (isLocal_coverGenerators_ofPresheaf_iff ι _ _).2 fun _ _ hR => isSheafFor_functionsPresheaf T hR

/-- Example: the presheaf with exactly one element over every object is a fibrant local object
for the third set, whatever the coverings. -/
theorem isLocal_coverGenerators_const_punit :
    SimplicialPresheaf.IsLocal (generatorTriple ι J).2.2
      (ofPresheaf ι ((Functor.const Sᵒᵖ).obj PUnit)) :=
  (isLocal_coverGenerators_ofPresheaf_iff ι J _).2 fun _ _ _ _ _ =>
    ⟨PUnit.unit, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Non-example: where the empty family covers an object `V`, the constant presheaf at a
two-element set is not local for the third set: a local presheaf has exactly one element over
such a `V`. -/
theorem not_isLocal_coverGenerators_const_bool {V : S}
    (hV : (⊥ : Presieve V) ∈ J.coverings V) :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι J).2.2
      (ofPresheaf ι ((Functor.const Sᵒᵖ).obj Bool)) := fun h => by
  obtain ⟨t, -, ht⟩ := (isLocal_coverGenerators_ofPresheaf_iff ι J _).1 h V ⊥ hV
    (fun _ _ hg => hg.elim) (fun _ _ _ _ _ _ _ h₁ => h₁.elim)
  exact Bool.false_ne_true ((ht false fun _ _ hg => hg.elim).trans
    (ht true fun _ _ hg => hg.elim).symm)

/-- Non-example: on the subsets of a type, the empty family covers the empty subset, so the
constant presheaf at a two-element set is not local for the third set. -/
theorem not_isLocal_coverGenerators_subsetCover_const_bool (X : Type) :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι (subsetCover X)).2.2
      (ofPresheaf ι ((Functor.const (Set X)ᵒᵖ).obj Bool)) :=
  not_isLocal_coverGenerators_const_bool ι _ bot_mem_subsetCover

/-- Non-example (gluing): on the subsets of the two-point type, the presheaf of constant
functions is not local for the third set: the identity is constant on each proper subset, and
these restrictions are not glued to a constant function. -/
theorem not_isLocal_coverGenerators_constantFunctionsPresheaf :
    ¬ SimplicialPresheaf.IsLocal (generatorTriple ι (subsetCover Bool)).2.2
      (ofPresheaf ι (constantFunctionsPresheaf Bool Bool)) := fun h =>
  not_isSheafFor_constantFunctionsPresheaf
    ((isLocal_coverGenerators_ofPresheaf_iff ι _ _).1 h _ _ properSubsets_mem_subsetCover)

/-- For the cartesian spaces with their good open covers, the third set is the set `S_Cart` of
the smooth multiple structure. -/
theorem coverGenerators_cartesianSpace :
    (generatorTriple ι CartesianSpace.goodOpenCover).2.2 =
      SmoothMultisimplicialPresheaf.cartLocalizers ι :=
  rfl

end Cover

section Section

/-- The completeness map `x : E ⟶ Y_[0]` is split by the vertex `x₀ : Y_[0] ⟶ E`. -/
theorem section_comp_completenessMap :
    SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫
      SimplicialPresheaf.completenessMap = 𝟙 _ := by
  rw [SimplicialPresheaf.completenessMap, ← Functor.map_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
        SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _),
    Functor.map_id]

/-- A map with a section and its section are inverted by the same simplicial presheaves:
`Map(x, Z) ≫ Map(s, Z) = Map(s ≫ x, Z) = 𝟙`. -/
theorem weakEquivalences_mappingSpacePrecomp_iff_section {J : Type} [SmallCategory J]
    {A B : J ⥤ SSet.{0}} (s : A ⟶ B) (x : B ⟶ A) (h : s ≫ x = 𝟙 A) (Z : J ⥤ SSet.{0}) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp x Z) ↔
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s Z) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
  have e : ∀ {A B : J ⥤ SSet.{0}} (i : A ⟶ B),
      SimplicialPresheaf.mappingSpacePrecomp i Z = eHomWhiskerRight SSet.{0} i Z := fun _ => rfl
  have hab : SimplicialPresheaf.mappingSpacePrecomp x Z ≫
      SimplicialPresheaf.mappingSpacePrecomp s Z = 𝟙 _ := by
    rw [e, e, ← eHomWhiskerRight_comp, h]
    exact eHomWhiskerRight_id _ _ _
  exact ⟨SimplicialPresheafRetract.weakEquivalences_of_section _ _ hab,
    SimplicialPresheafRetract.weakEquivalences_of_retraction _ _ hab⟩

/-- The Segal maps and the completeness map `x : E ⟶ Y_[0]` have the same local objects as the
Segal maps and the section `Y_[0] ⟶ E` of `x` at the vertex `x₀`: either of the two maps may
stand for completeness. -/
theorem isLocal_completeSegalMaps_iff_section (Z : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.completeSegalMaps Z ↔
      SimplicialPresheaf.IsLocal
        (MorphismProperty.ofHoms
            (fun p : ℕ × ℕ => SimplicialPresheaf.deltaSegalLocalizer p.1 p.2) ⊔
          MorphismProperty.ofHoms fun _ : Unit =>
            SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) Z := by
  have key := weakEquivalences_mappingSpacePrecomp_iff_section _ _
    section_comp_completenessMap Z
  constructor
  · rintro ⟨hf, hZ⟩
    refine ⟨hf, ?_⟩
    rintro A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact hZ _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))
    · exact key.1 (hZ _ (Or.inr (MorphismProperty.ofHoms.mk ())))
  · rintro ⟨hf, hZ⟩
    refine ⟨hf, ?_⟩
    rintro A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact hZ _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))
    · exact key.2 (hZ _ (Or.inr (MorphismProperty.ofHoms.mk ())))

/-- For `S` the cartesian spaces, `S_Δ` is the set `S_Δ` of the smooth multiple structure, made
of the same Segal maps and completeness map (`SimplicialPresheaf.rezkLocalizingMaps`). -/
theorem deltaGenerators_cartesianSpace :
    (generatorTriple ι CartesianSpace.goodOpenCover).1 =
      SmoothMultisimplicialPresheaf.deltaLocalizers ι :=
  rfl

end Section

section Source

/-- The source's case of `S_Γ`: for the structured cartesian spaces `StCart` of a site of
structured manifolds and `d` simplicial directions, `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ` lie in `S_Γ`
for every object `c = (V, m)` of `StCart × Δ^{×d}`. -/
theorem mem_gammaGenerators_stCart (T : StructuredManifoldSite) (d : ℕ) (V : T.StCart)
    (m : Multisimplex d) (κ ℓ : ℕ) :
    (generatorTriple (Fin d) (StructuredManifoldSite.goodOpenCover T)).2.1
        ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
            (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (Prod.mkHom (𝟙 (discreteCorepr ((op V, op m) : T.StCartᵒᵖ × (Multisimplex d)ᵒᵖ)))
              (GammaObject.segalLocalizer κ ℓ)))) ∧
      (generatorTriple (Fin d) (StructuredManifoldSite.goodOpenCover T)).2.1
        ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
            (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (Prod.mkHom (𝟙 (discreteCorepr ((op V, op m) : T.StCartᵒᵖ × (Multisimplex d)ᵒᵖ)))
              (initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))))) :=
  ⟨segalLocalizer_mem_gammaGenerators (Fin d) (StructuredManifoldSite.goodOpenCover T)
      (op V, op m) κ ℓ,
    initial_mem_gammaGenerators (Fin d) (StructuredManifoldSite.goodOpenCover T) (op V, op m)⟩

/-- The source's case of `S_Δ`: for the structured cartesian spaces `StCart` of a site of
structured manifolds and `d` simplicial directions, `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ x`, placed in
the `k`th direction, lie in `S_Δ` for every object `c = (V, ⟨κ⟩, m)` of
`StCart × Γ × Δ^{{1, …, d} ∖ {k}}`. -/
theorem mem_deltaGenerators_stCart (T : StructuredManifoldSite) (d : ℕ) (k : Fin d)
    (V : T.StCart) (κ : ℕ) (m : ↥({k}ᶜ : Set (Fin d)) → SimplexCategory) (a b : ℕ) :
    (generatorTriple (Fin d) (StructuredManifoldSite.goodOpenCover T)).1
        ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
            (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (Prod.mkHom (𝟙 (discreteCorepr (((op V, FinPointed.of κ), op m) :
                (T.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)))
              (SimplicialPresheaf.deltaSegalLocalizer a b)))) ∧
      (generatorTriple (Fin d) (StructuredManifoldSite.goodOpenCover T)).1
        ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
            (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (Prod.mkHom (𝟙 (discreteCorepr (((op V, FinPointed.of κ), op m) :
                (T.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)))
              SimplicialPresheaf.completenessMap))) :=
  ⟨deltaSegalLocalizer_mem_deltaGenerators (Fin d) (StructuredManifoldSite.goodOpenCover T) k _ a b,
    completenessMap_mem_deltaGenerators (Fin d) (StructuredManifoldSite.goodOpenCover T) k _⟩

/-- The source's case of the third set: for the structured cartesian spaces `StCart` of a site
of structured manifolds with their good open covers and `d` simplicial directions,
`Y_c ⊠ i_{R,V}` lies in it for every object `c = (⟨κ⟩, m)` of `Γ × Δ^{×d}`, every `V` in `StCart`
and every good open cover `R` of `V`. -/
theorem mem_coverGenerators_stCart (T : StructuredManifoldSite) (d : ℕ) (κ : ℕ)
    (m : Multisimplex d) {V : T.StCart} {R : Presieve V}
    (hR : R ∈ (StructuredManifoldSite.goodOpenCover T).coverings V) :
    (generatorTriple (Fin d) (StructuredManifoldSite.goodOpenCover T)).2.2
      ((((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.fst _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr ((FinPointed.of κ, op m) :
              FinPointed × (Multisimplex d)ᵒᵖ)))
            (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)))) :=
  cechMap_mem_coverGenerators (Fin d) _ _ hR

/-- The union of the three sets of the structured cartesian spaces with their good open covers
is the set at which the multiple structure on `StCart × Γ × Δ^ι` localizes. -/
theorem upleLocalizingSet_eq_sup_generatingSets (T : StructuredManifoldSite) :
    StructuredMultisimplicialPresheaf.upleLocalizingSet T ι =
      (generatorTriple ι (StructuredManifoldSite.goodOpenCover T)).2.2 ⊔
        (generatorTriple ι (StructuredManifoldSite.goodOpenCover T)).2.1 ⊔
          (generatorTriple ι (StructuredManifoldSite.goodOpenCover T)).1 :=
  rfl

end Source

end CategoryTheory.MultisimplicialPresheaf

namespace Manifold.GeneratingSetsTest

open CategoryTheory Opposite MonoidalCategory Set StructuredManifoldSite.Sanity
  SmallSmoothManifoldCat.Sanity StructuredSiteTest
open scoped Manifold ContDiff

/-- A presheaf of sets on the structured cartesian spaces, seen on `StCart × Γ × Δ^{×d}`, is local
for the third generating set exactly when it is a sheaf for every good open cover. -/
theorem isLocal_generatingSets_iff (S : StructuredSite) (d : ℕ) (F : S.StCartᵒᵖ ⥤ Type) :
    SimplicialPresheaf.IsLocal (S.generatingSets d).2.2
        (DiscretePresheaf.ofPresheaf (Fin d) F) ↔
      ∀ (V : S.StCart) (R : Presieve V), R ∈ S.goodOpenCovers.coverings V →
        Presieve.IsSheafFor F R :=
  MultisimplicialPresheaf.isLocal_coverGenerators_ofPresheaf_iff (Fin d) S.goodOpenCovers F

/-- Members: `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ` lie in the second generating set, for every object `c`
of `StCart × Δ^{×d}`. -/
theorem mem_generatingSets_gamma (S : StructuredSite) (d : ℕ)
    (c : S.StCartᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ) (κ ℓ : ℕ) :
    (S.generatingSets d).2.1
        ((((CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _)).prod'
            (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (CategoryTheory.Prod.mkHom (𝟙 (discreteCorepr c)) (GammaObject.segalLocalizer κ ℓ)))) ∧
      (S.generatingSets d).2.1
        ((((CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _)).prod'
            (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (CategoryTheory.Prod.mkHom (𝟙 (discreteCorepr c))
              (Limits.initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))))) :=
  ⟨MultisimplicialPresheaf.segalLocalizer_mem_gammaGenerators (Fin d) S.goodOpenCovers c κ ℓ,
    MultisimplicialPresheaf.initial_mem_gammaGenerators (Fin d) S.goodOpenCovers c⟩

/-- Members: `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ x`, placed in the `k`th direction, lie in the first
generating set. -/
theorem mem_generatingSets_delta (S : StructuredSite) (d : ℕ) (k : Fin d)
    (c : (S.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ) (a b : ℕ) :
    (S.generatingSets d).1
        ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
            (CategoryTheory.Prod.snd _ _ ⋙ (CategoryTheory.Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (CategoryTheory.Prod.mkHom (𝟙 (discreteCorepr c))
              (SimplicialPresheaf.deltaSegalLocalizer a b)))) ∧
      (S.generatingSets d).1
        ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
            (CategoryTheory.Prod.snd _ _ ⋙ (CategoryTheory.Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
          ((externalProductBifunctor _ _ SSet.{0}).map
            (CategoryTheory.Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap))) :=
  ⟨MultisimplicialPresheaf.deltaSegalLocalizer_mem_deltaGenerators (Fin d) S.goodOpenCovers k c a b,
    MultisimplicialPresheaf.completenessMap_mem_deltaGenerators (Fin d) S.goodOpenCovers k c⟩

/-- With no simplicial direction the first generating set is empty. -/
theorem generatingSets_zero_fst (S : StructuredSite) : (S.generatingSets 0).1 = ⊥ :=
  MultisimplicialPresheaf.deltaGenerators_eq_bot (Fin 0) S.goodOpenCovers

/-- Some site has, with no simplicial direction, an empty first generating set. -/
theorem exists_generatingSets_zero_fst_eq_bot :
    ∃ S : StructuredSite, (S.generatingSets 0).1 = ⊥ :=
  ⟨ofMan, generatingSets_zero_fst _⟩

/-- A good open cover is covering for the topology of the site of structured manifolds. -/
theorem generate_map_mem_topology (S : StructuredSite) {V : S.StCart} {R : Presieve V}
    (hR : R ∈ S.goodOpenCovers.coverings V) :
    Sieve.generate (R.map S.cartesian.ι) ∈ S.topology V.obj := by
  refine (S.generate_mem_topology_iff _).2 (Precoverage.generate_mem_toGrothendieck
    (J := openCovers) ⟨?_, fun x => ?_⟩)
  · rintro N f ⟨⟨hg⟩⟩
    exact (hR.1 _ hg).2
  · obtain ⟨U, f, hf, hx⟩ := hR.2.1 x
    exact ⟨_, S.reduction.map f.hom, Presieve.map.of (Presieve.map.of (F := S.cartesian.ι) hf), hx⟩

/-! ### Good open covers of the plane -/

/-- The plane, as a structured cartesian space of the smooth manifolds. -/
def plane : ofMan.StCart := ⟨planeMan, 2, ⟨planeDiffeo⟩⟩

/-- The point, as a structured cartesian space of the smooth manifolds. -/
def pointCart : ofMan.StCart := ⟨point, 0, isEuclidean_point⟩

/-- A map of the plane to itself, as an endomorphism of the plane in `StCart`. -/
def planeEnd (g : planeMan ⟶ planeMan) : plane ⟶ plane := ObjectProperty.homMk g

/-- The family of endomorphisms of the plane given by three maps. -/
def planeFamily (φ : Fin 3 → (planeMan ⟶ planeMan)) : Presieve plane :=
  Presieve.ofArrows (fun _ => plane) fun i => planeEnd (φ i)

/-- Three open embeddings covering the plane are a good open cover when the common part of
finitely many of their images is empty or the image of an open embedding of the plane. -/
theorem planeFamily_mem (φ : Fin 3 → (planeMan ⟶ planeMan))
    (hφ : ∀ i, IsSmoothOpenEmbedding (φ i)) (hcov : ∀ z : planeMan, ∃ i, z ∈ range (φ i))
    (hint : ∀ J : Finset (Fin 3), J.Nonempty → (⋂ i ∈ J, range (φ i)) = ∅ ∨
      ∃ g : planeMan ⟶ planeMan, IsSmoothOpenEmbedding g ∧
        range g = ⋂ i ∈ J, range (φ i)) :
    planeFamily φ ∈ ofMan.goodOpenCovers.coverings plane := by
  refine ⟨?_, fun z => ?_, fun k U f hf => ?_⟩
  · rintro U f ⟨i⟩
    exact ⟨StructuredManifoldSite.isStronglyCartesian_id (φ i), hφ i⟩
  · obtain ⟨i, hi⟩ := hcov z
    exact ⟨plane, planeEnd (φ i), Presieve.ofArrows.mk i, hi⟩
  · have hσ : ∀ t, ∃ i, range (ofMan.reduction.map (f t).hom) = range (φ i) := by
      intro t
      have key : ∀ {U : ofMan.StCart} (g : U ⟶ plane), planeFamily φ g →
          ∃ i, range (ofMan.reduction.map g.hom) = range (φ i) := by
        rintro U g ⟨i⟩
        exact ⟨i, rfl⟩
      exact key _ (hf t)
    choose σ hσ using hσ
    have e : (⋂ t, range (ofMan.reduction.map (f t).hom)) =
        ⋂ i ∈ Finset.univ.image σ, range (φ i) := by
      rw [Finset.set_biInter_finset_image]
      simp only [Finset.mem_univ, iInter_true]
      exact iInter_congr hσ
    rw [e]
    rcases hint _ (Finset.univ_nonempty.image σ) with h | ⟨g, hg, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨planeMan, g, 2, ⟨planeDiffeo⟩, hg, hr⟩

/-- The half planes `0 < x`, `x < 1` and `x < 0`. -/
def halfPlanes : Fin 3 → (planeMan ⟶ planeMan) :=
  ![planeRightOf 0, planeLeftOf 1, planeLeftOf 0]

/-- Example: the three half planes are a good open cover of the plane. -/
theorem halfPlanes_mem_goodOpenCovers :
    planeFamily halfPlanes ∈ ofMan.goodOpenCovers.coverings plane := by
  refine planeFamily_mem _ (fun i => ?_) (fun z => ?_) fun J hJ => ?_
  · fin_cases i
    exacts [isOpenEmbedding_planeRightOf 0, isOpenEmbedding_planeLeftOf 1,
      isOpenEmbedding_planeLeftOf 0]
  · rcases lt_or_ge 0 (planeCoord 0 z) with h | h
    · exact ⟨0, by rw [show halfPlanes 0 = planeRightOf 0 from rfl, range_planeRightOf]; exact h⟩
    · exact ⟨1, by
        rw [show halfPlanes 1 = planeLeftOf 1 from rfl, range_planeLeftOf]
        exact lt_of_le_of_lt h one_pos⟩
  · rw [biInter_finset_fin_three, show halfPlanes 0 = planeRightOf 0 from rfl,
      show halfPlanes 1 = planeLeftOf 1 from rfl, show halfPlanes 2 = planeLeftOf 0 from rfl,
      range_planeRightOf, range_planeLeftOf, range_planeLeftOf]
    by_cases h0 : 0 ∈ J
    · by_cases h2 : 2 ∈ J
      · exact Or.inl (eq_empty_of_forall_notMem fun z hz =>
          lt_asymm (show 0 < planeCoord 0 z from hz.1 h0) (show planeCoord 0 z < 0 from hz.2.2 h2))
      · by_cases h1 : 1 ∈ J
        · refine Or.inr ⟨logisticShear 0, (isOpenEmbedding_logisticShear 0).1, ?_⟩
          rw [(isOpenEmbedding_logisticShear 0).2]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz.1, fun _ => hz.2, fun h => absurd h h2⟩,
            fun hz => ⟨hz.1 h0, hz.2.1 h1⟩⟩
        · refine Or.inr ⟨planeRightOf 0, isOpenEmbedding_planeRightOf 0, ?_⟩
          rw [range_planeRightOf]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz, fun h => absurd h h1, fun h => absurd h h2⟩,
            fun hz => hz.1 h0⟩
    · by_cases h2 : 2 ∈ J
      · refine Or.inr ⟨planeLeftOf 0, isOpenEmbedding_planeLeftOf 0, ?_⟩
        rw [range_planeLeftOf]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0,
            fun _ => lt_trans (show planeCoord 0 z < 0 from hz) one_pos, fun _ => hz⟩,
          fun hz => hz.2.2 h2⟩
      · have h1 : 1 ∈ J := by
          obtain ⟨j, hj⟩ := hJ
          fin_cases j
          · exact absurd hj h0
          · exact hj
          · exact absurd hj h2
        refine Or.inr ⟨planeLeftOf 1, isOpenEmbedding_planeLeftOf 1, ?_⟩
        rw [range_planeLeftOf]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0, fun _ => hz, fun h => absurd h h2⟩,
          fun hz => hz.2.1 h1⟩

/-- Example: some good open cover has two members with disjoint images, as the half planes
`0 < x` and `x < 0` are. -/
theorem exists_goodOpenCovers_disjoint :
    ∃ (S : StructuredSite) (V : S.StCart) (R : Presieve V) (U U' : S.StCart) (f : U ⟶ V)
      (f' : U' ⟶ V), R ∈ S.goodOpenCovers.coverings V ∧ R f ∧ R f' ∧
        range (S.reduction.map f.hom) ∩ range (S.reduction.map f'.hom) = ∅ := by
  refine ⟨ofMan, plane, planeFamily halfPlanes, plane, plane, planeEnd (halfPlanes 0),
    planeEnd (halfPlanes 2), halfPlanes_mem_goodOpenCovers, Presieve.ofArrows.mk 0,
    Presieve.ofArrows.mk 2, ?_⟩
  change range (planeRightOf 0) ∩ range (planeLeftOf 0) = ∅
  rw [range_planeRightOf, range_planeLeftOf]
  exact eq_empty_of_forall_notMem fun z hz =>
    lt_asymm (show 0 < planeCoord 0 z from hz.1) (show planeCoord 0 z < 0 from hz.2)

/-- Non-example: in every site the empty family is no good open cover. -/
theorem bot_notMem_goodOpenCovers (S : StructuredSite) (V : S.StCart) :
    (⊥ : Presieve V) ∉ S.goodOpenCovers.coverings V := by
  intro h
  obtain ⟨x⟩ := nonempty_reduction_obj S V.property
  obtain ⟨U, f, hf, -⟩ := h.2.1 x
  exact hf

/-- Non-example: in some site no structured cartesian space is covered by the empty family. -/
theorem exists_forall_bot_notMem_goodOpenCovers :
    ∃ S : StructuredSite, ∀ V : S.StCart, (⊥ : Presieve V) ∉ S.goodOpenCovers.coverings V :=
  ⟨ofMan, bot_notMem_goodOpenCovers _⟩

/-- The members of a good open cover of the smooth manifolds meet in connected sets. -/
theorem isPreconnected_inter_of_mem {V U : ofMan.StCart} {R : Presieve V}
    (hR : R ∈ ofMan.goodOpenCovers.coverings V) (f f' : U ⟶ V) (hf : R f)
    (hf' : R f') :
    IsPreconnected (range (ofMan.reduction.map f.hom) ∩ range (ofMan.reduction.map f'.hom)) := by
  have e : (⋂ t : Fin 2, range (ofMan.reduction.map (![f, f'] t).hom)) =
      range (ofMan.reduction.map f.hom) ∩ range (ofMan.reduction.map f'.hom) := by
    ext z
    simp [Fin.forall_fin_two]
  rw [← e]
  rcases hR.2.2 1 (fun _ => U) ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) with
    h | ⟨W, g, n, ⟨Φ⟩, -, hg⟩
  · rw [h]
    exact isPreconnected_empty
  · rw [← hg]
    have : ConnectedSpace W := Φ.toHomeomorph.symm.surjective.connectedSpace
      Φ.toHomeomorph.symm.continuous
    exact isPreconnected_range g.contMDiff.continuous

/-- Non-example: the region below a parabola, the half plane `1 < y` and the plane are an open
cover of the plane by structured cartesian spaces that is not good. -/
theorem exists_openCover_notMem_goodOpenCovers :
    ∃ (S : StructuredSite) (V : S.StCart) (R : Presieve V),
      (∀ ⦃U⦄ (f : U ⟶ V), R f →
        S.reduction.IsStronglyCartesian (S.reduction.map f.hom) f.hom ∧
          IsSmoothOpenEmbedding (S.reduction.map f.hom)) ∧
      (∀ x : S.reduction.obj V.obj, ∃ (U : S.StCart) (f : U ⟶ V), R f ∧
        x ∈ range (S.reduction.map f.hom)) ∧
      R ∉ S.goodOpenCovers.coverings V := by
  let φ : Fin 3 → (planeMan ⟶ planeMan) := ![planeBelowParabola, planeAbove 1, 𝟙 planeMan]
  refine ⟨ofMan, plane, planeFamily φ, ?_,
    fun x => ⟨plane, planeEnd (φ 2), Presieve.ofArrows.mk 2, x, rfl⟩, fun h => ?_⟩
  · rintro U f ⟨i⟩
    refine ⟨StructuredManifoldSite.isStronglyCartesian_id (φ i), ?_⟩
    fin_cases i
    exacts [isOpenEmbedding_planeBelowParabola, isOpenEmbedding_planeAbove 1,
      SmallSmoothManifoldCat.Sanity.isOpenEmbedding_id planeMan]
  · have hp := isPreconnected_inter_of_mem h (planeEnd (φ 0)) (planeEnd (φ 1))
      (Presieve.ofArrows.mk 0) (Presieve.ofArrows.mk 1)
    change IsPreconnected (range planeBelowParabola ∩ range (planeAbove 1)) at hp
    rw [range_planeBelowParabola, range_planeAbove] at hp
    have hm : ∀ a : ℝ, 2 < a ^ 2 → planePoint a 2 ∈
        {w | planeCoord 1 w < planeCoord 0 w ^ 2} ∩ {w | 1 < planeCoord 1 w} := by
      intro a ha
      refine ⟨?_, ?_⟩
      · show planeCoord 1 (planePoint a 2) < planeCoord 0 (planePoint a 2) ^ 2
        rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
        exact ha
      · show 1 < planeCoord 1 (planePoint a 2)
        rw [planeCoord_planePoint_one]
        exact one_lt_two
    refine not_isPreconnected_of_planeCoord_zero ⟨planePoint (-2) 2, hm (-2) (by norm_num), ?_⟩
      ⟨planePoint 2 2, hm 2 (by norm_num), ?_⟩ ?_ hp
    · rw [planeCoord_planePoint_zero]
      norm_num
    · rw [planeCoord_planePoint_zero]
      norm_num
    · rintro w ⟨h1, h2⟩ h0
      have h1' : planeCoord 1 w < planeCoord 0 w ^ 2 := h1
      have h2' : 1 < planeCoord 1 w := h2
      rw [h0] at h1'
      norm_num at h1'
      linarith

/-! ### Local presheaves -/

/-- The presheaf of the functions on the points with values in `T`, over the smooth manifolds. -/
def functions (T : Type) : ofMan.StCartᵒᵖ ⥤ Type where
  obj W := ofMan.reduction.obj W.unop.obj → T
  map f := ↾fun s u => s (ofMan.reduction.map f.unop.hom u)

/-- The functions that miss one of three values, over the smooth manifolds. -/
def twoValued : ofMan.StCartᵒᵖ ⥤ Type where
  obj W := {s : ofMan.reduction.obj W.unop.obj → Fin 3 // ¬ Function.Surjective s}
  map f := ↾fun s => ⟨s.1 ∘ ofMan.reduction.map f.unop.hom,
    fun h => s.2 h.of_comp⟩

/-- A point of a structured cartesian space, as a morphism from the point. -/
def pointMap (U : ofMan.StCart) (u : ofMan.reduction.obj U.obj) : pointCart ⟶ U :=
  ObjectProperty.homMk (pt (M := ofMan.reduction.obj U.obj) u)

/-- Example: functions are glued from compatible functions on the members of a good open cover,
so they form a local presheaf for the third generating set. -/
theorem isLocal_generatingSets_functions (d : ℕ) (T : Type) :
    SimplicialPresheaf.IsLocal (ofMan.generatingSets d).2.2
      (DiscretePresheaf.ofPresheaf (Fin d) (functions T)) := by
  refine (isLocal_generatingSets_iff ofMan d _).2 fun V R hR x hx => ?_
  choose U f hf u hu using hR.2.1
  refine ⟨fun y => x (f y) (hf y) (u y), fun U' f' hf' => funext fun v => ?_, fun t ht => ?_⟩
  · let y := ofMan.reduction.map f'.hom v
    have hc := hx (pointMap (U y) (u y)) (pointMap U' v) (hf y) hf'
      (ObjectProperty.hom_ext _ (((pt_comp (u y) (f y).hom).trans (congrArg pt (hu y))).trans
        (pt_comp v f'.hom).symm))
    exact congrFun hc (default : point)
  · funext y
    have h := congrFun (ht (f y) (hf y)) (u y)
    rw [← h]
    exact (congrArg t (hu y)).symm

/-- Which of the values `0`, `1`, `2` a point of the plane gets: `0` for `x ≤ 0`, `2` for `1 ≤ x`
and `1` in between. -/
def band (z : planeMan) : Fin 3 :=
  if planeCoord 0 z ≤ 0 then 0 else if planeCoord 0 z < 1 then 1 else 2

/-- The function `band` misses one of its values on each of the three half planes. -/
theorem not_surjective_band_comp (i : Fin 3) : ¬ Function.Surjective (band ∘ halfPlanes i) := by
  intro h
  fin_cases i
  · obtain ⟨w, hw⟩ := h 0
    have hm : planeRightOf 0 w ∈ range (planeRightOf 0) := mem_range_self w
    rw [range_planeRightOf, mem_ofPred_eq] at hm
    change band (planeRightOf 0 w) = 0 at hw
    simp only [band, not_le.2 hm, if_false] at hw
    split_ifs at hw <;> exact absurd hw (by decide)
  · obtain ⟨w, hw⟩ := h 2
    have hm : planeLeftOf 1 w ∈ range (planeLeftOf 1) := mem_range_self w
    rw [range_planeLeftOf, mem_ofPred_eq] at hm
    change band (planeLeftOf 1 w) = 2 at hw
    simp only [band, hm, if_true] at hw
    split_ifs at hw <;> exact absurd hw (by decide)
  · obtain ⟨w, hw⟩ := h 1
    have hm : planeLeftOf 0 w ∈ range (planeLeftOf 0) := mem_range_self w
    rw [range_planeLeftOf, mem_ofPred_eq] at hm
    change band (planeLeftOf 0 w) = 1 at hw
    simp [band, hm.le] at hw

/-- The function `band` takes the three values on the plane. -/
theorem surjective_band : Function.Surjective band := by
  intro i
  fin_cases i
  · exact ⟨planePoint 0 0, by simp [band]⟩
  · exact ⟨planePoint (1 / 2) 0, by norm_num [band]⟩
  · exact ⟨planePoint 1 0, by norm_num [band]; rfl⟩

/-- Non-example: the functions that miss one of three values are not local for the third
generating set: on each of the three half planes `band` misses a value, on the plane none. -/
theorem not_isLocal_generatingSets_twoValued (d : ℕ) :
    ¬ SimplicialPresheaf.IsLocal (ofMan.generatingSets d).2.2
      (DiscretePresheaf.ofPresheaf (Fin d) twoValued) := fun h => by
  have hs := (isLocal_generatingSets_iff ofMan d _).1 h plane _ halfPlanes_mem_goodOpenCovers
  let x : Presieve.FamilyOfElements twoValued (planeFamily halfPlanes) := fun U f hf =>
    ⟨band ∘ ofMan.reduction.map f.hom, by
      obtain ⟨i⟩ := hf
      exact not_surjective_band_comp i⟩
  obtain ⟨t, ht, -⟩ := hs x fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => Subtype.ext (funext fun z =>
    congrArg band (DFunLike.congr_fun (congrArg (fun m => ofMan.reduction.map m.hom) e) z))
  refine t.2 fun i => ?_
  obtain ⟨z, hz⟩ := surjective_band i
  refine ⟨z, ?_⟩
  have key : ∀ (j : Fin 3) (w : planeMan), halfPlanes j w = z → t.1 z = band z := by
    intro j w hw
    subst hw
    exact congrFun (congrArg Subtype.val (ht (planeEnd (halfPlanes j)) (Presieve.ofArrows.mk j))) w
  rcases lt_or_ge 0 (planeCoord 0 z) with hpos | hle
  · obtain ⟨w, hw⟩ := (show z ∈ range (planeRightOf 0) by rw [range_planeRightOf]; exact hpos)
    rw [← hz]
    exact key 0 w hw
  · obtain ⟨w, hw⟩ := (show z ∈ range (planeLeftOf 1) by
      rw [range_planeLeftOf]; exact lt_of_le_of_lt hle one_pos)
    rw [← hz]
    exact key 1 w hw

/-- A Euclidean space is carried by a set of real numbers. -/
theorem exists_isEuclidean (n : ℕ) : ∃ M : SmallSmoothManifoldCat, IsEuclidean M n := by
  obtain ⟨ι⟩ : Nonempty (EuclideanSpace ℝ (Fin n) ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_congr (WithLp.equiv 2 (Fin n → ℝ)), Cardinal.mk_arrow,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
    exact Cardinal.power_nat_le (Cardinal.aleph0_le_mk ℝ)
  exact ⟨ofEmbedding (𝓡 n) n (ContinuousLinearEquiv.refl ℝ _) ι ι.injective,
    ⟨ofEmbedding.diffeo _ _ _ _ _⟩⟩

/-- For the smooth manifolds the good open covers are those of the older declaration
`StructuredManifoldSite.goodOpenCover` for the site of manifolds. -/
theorem mem_goodOpenCovers_ofMan_iff (V : ofMan.StCart) (R : Presieve V) :
    R ∈ ofMan.goodOpenCovers.coverings V ↔
      R ∈ (StructuredManifoldSite.goodOpenCover manSite).coverings V := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun U f hf => h1 f hf, h2, fun k U f hf => ?_⟩
    rcases h3 k U f hf with h | ⟨W, g, n, ⟨Φ⟩, ⟨hg, hg'⟩, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, g ∘ Φ.symm, hg.comp Φ.symm.toHomeomorph.isOpenEmbedding,
        fun y => IsLocalDiffeomorphAt.comp _ _ (Φ.symm.isLocalDiffeomorph y) (hg' _), (Φ.symm.surjective.range_comp _).trans hr⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun U f hf => h1 f hf, h2, fun k U f hf => ?_⟩
    rcases h3 k U f hf with h | ⟨n, g, hg, hg', hr⟩
    · exact Or.inl h
    · obtain ⟨W, ⟨Φ⟩⟩ := exists_isEuclidean n
      exact Or.inr ⟨W, ⟨g ∘ Φ, hg'.contMDiff.comp Φ.contMDiff⟩, n, ⟨Φ⟩,
        ⟨hg.comp Φ.toHomeomorph.isOpenEmbedding, fun y => IsLocalDiffeomorphAt.comp _ _ (Φ.isLocalDiffeomorph y) (hg' _)⟩,
        (Φ.surjective.range_comp _).trans hr⟩

end Manifold.GeneratingSetsTest

end
