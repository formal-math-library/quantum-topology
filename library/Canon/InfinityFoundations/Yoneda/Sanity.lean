import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier.Sanity
import Canon.InfinityCat.EquivalenceOver.Sanity
import Canon.InfinityFoundations.Yoneda
import Canon.InfinityFoundations.Yoneda.ClassifiedFibration.Sanity
import Canon.InfinityFoundations.Yoneda.MapsFromRepresentables.Sanity
import Canon.Lemmas.FurtherTheory.Yoneda.RestrictedMappingSpace
import Canon.Lemmas.FurtherTheory.Yoneda.SimplicialSetValues
import Canon.Lemmas.InfinityCat.EmptySpaceEdge
import Canon.Lemmas.InfinityCat.LeftFibrationEquivalence
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.InfinityCat.RelativeLocalization.FunctorialAttach
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique

/-!
# Tests for classified left fibrations and Yoneda embeddings

The identity of the point is classified by the point and by no empty space.  A functor classifies
every map that is equivalent over the base to its left fibration.  A functor on an infinity-category
classifies the slice under an object `b` exactly when its left fibration has an initial object over
`b`.

For a Yoneda embedding `j` the value of `j d` at `c` has a point exactly when there is an edge
from `c` to `d`, and as a functor of `d` it is corepresented by `c`; over the point the constant
presheaf at the point is a Yoneda embedding, and over `{0 < 1}` it is not; there the presheaves with
value the point at `c ≤ d` and the empty space at `(1, 0)` form one, as do those of every simplex
and the functor of maps of a finite commutative monoid.  Every small infinity-category has one, and
any two are naturally equivalent.
Every Yoneda functor of an infinity-category has a Yoneda map, which the identification of the
twisted arrows determines up to equivalence over the base; over the monoid of signs the translations
by `1` and `-1` are different identifications, and that by `0` is none; for the constant presheaf at
two points an evaluation for one of the points is none for the other, and that presheaf is no Yoneda
embedding.  The Yoneda embeddings of a small infinity-category as a simplicial set are its Yoneda
embeddings; the horn `0 → 1 → 2` has one, and a simplicial set that is not small has none; neither
an empty value on the point nor the point as every value on `{0 < 1}` gives one.  A map that agrees
with a Yoneda embedding on objects need not be one.
-/

namespace InfinityFoundations

namespace YonedaSanity

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open AugmentedSimplexCategory (inl' inr' tensorObjOf)
open MappingSpaceSanity (pullback_exists pullback_ext)

noncomputable section
variable {B E : SSet.{w + 1}}

/-- The left fibration classified by `F` is classified by `F`. -/
theorem isClassifiedBySpaces_self (F : B ⟶ kanComplexNerve.{w}) :
    IsClassifiedBySpaces (classifiedFibration.proj F) F := by
  have := (leftFibrations_classifiedFibration F).innerFibration
  exact ⟨leftFibrations_classifiedFibration F, 𝟙 _,
    InfinityCat.EquivalenceOverSanity.isEquivalenceOver_id _⟩

/-- A map that is equivalent over the base to the left fibration classified by `F` is a left
fibration, so it is classified by `F`. -/
theorem isClassifiedBySpaces_iff_exists_isEquivalenceOver {p : E ⟶ B}
    {F : B ⟶ kanComplexNerve.{w}} :
    IsClassifiedBySpaces p F ↔
      ∃ χ, InfinityCat.IsEquivalenceOver p (classifiedFibration.proj F) χ :=
  ⟨fun h => h.2, fun ⟨χ, h⟩ => ⟨h.leftFibrations (leftFibrations_classifiedFibration F), χ, h⟩⟩

/-- A fibration has a point over `b` exactly when the space classifying it at `b` has one. -/
theorem exists_eq_iff_of_isClassifiedBySpaces {p : E ⟶ B} {F : B ⟶ kanComplexNerve.{w}}
    (h : IsClassifiedBySpaces p F) (b : B _⦋0⦌) :
    (∃ s, p.app _ s = b) ↔ Nonempty (Edge kanComplexNerve.point (F.app _ b)) := by
  rw [← exists_classifiedFibration_eq_iff]
  obtain ⟨-, χ, hχ, g, hg, -, -⟩ := h
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨χ.app _ s, ConcreteCategory.congr_hom (NatTrans.congr_app hχ _) s⟩
  · rintro ⟨t, rfl⟩
    exact ⟨g.app _ t, ConcreteCategory.congr_hom (NatTrans.congr_app hg _) t⟩

/-- The identity of the point is not classified by the empty space. -/
theorem not_isClassifiedBySpaces_id_empty :
    ¬ IsClassifiedBySpaces (𝟙 (Δ[0] : SSet.{w + 1}))
      (SSet.const GeometricRealizationSanity.emptyVertex) := fun h => by
  obtain ⟨e⟩ := (exists_eq_iff_of_isClassifiedBySpaces h (stdSimplex.obj₀Equiv.symm 0)).1 ⟨_, rfl⟩
  exact isEmpty_edge_point_empty.{w}.false
    (e.ofEq rfl (InfinityCat.MapSpace.const_app_vertex _ _))

/-- An empty fibration over the point is not classified by the point. -/
theorem not_isClassifiedBySpaces_of_isEmpty [IsEmpty (E _⦋0⦌)] (p : E ⟶ (Δ[0] : SSet.{w + 1})) :
    ¬ IsClassifiedBySpaces p (SSet.const kanComplexNerve.point) := fun h => by
  obtain ⟨s, -⟩ := (exists_eq_iff_of_isClassifiedBySpaces h (stdSimplex.obj₀Equiv.symm 0)).2
    ⟨(Edge.id kanComplexNerve.point).ofEq rfl (InfinityCat.MapSpace.const_app_vertex _ _).symm⟩
  exact IsEmpty.false s

/-- Over a space only spaces are classified: if the base is a Kan complex, so is the source. -/
theorem kanComplex_of_isClassifiedBySpaces [KanComplex B] {p : E ⟶ B}
    {F : B ⟶ kanComplexNerve.{w}} (h : IsClassifiedBySpaces p F) : KanComplex E :=
  have := h.1.fibration_of_kanComplex
  CobordismProgram.kanComplex_of_fibration p

/-- A functor `F` on an infinity-category classifies the slice under `b`, so it is corepresented by
`b`, exactly when the left fibration classified by `F` has an initial object over `b`. -/
theorem isClassifiedBySpaces_slice_iff [Quasicategory B] (F : B ⟶ kanComplexNerve.{w})
    (b : B _⦋0⦌) :
    IsClassifiedBySpaces
        (InfinityCat.altSlice.forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ B)) F ↔
      ∃ v, (classifiedFibration.proj F).app _ v = b ∧ InfinityCat.IsStronglyInitial v :=
  SatakeTheory.ClassifiedFibration.isClassifiedBySpaces_slice_iff F b

/-- An isomorphism is classified by every functor whose left fibration is trivial. -/
theorem isClassifiedBySpaces_of_isIso (p : E ⟶ B) [IsIso p] (F : B ⟶ kanComplexNerve.{w})
    [IsIso (classifiedFibration.proj F)] : IsClassifiedBySpaces p F := by
  have := (leftFibrations_classifiedFibration F).innerFibration
  have : InnerFibration p := ⟨MorphismProperty.rlp_of_isIso _ _⟩
  exact ⟨MorphismProperty.rlp_of_isIso _ _,
    (asIso p ≪≫ (asIso (classifiedFibration.proj F)).symm).hom,
    InfinityCat.EquivalenceOverSanity.isEquivalenceOver_of_iso _ _ _ (by simp)⟩

/-- The identity of the point is classified by the point. -/
theorem isClassifiedBySpaces_id_point :
    IsClassifiedBySpaces (𝟙 (Δ[0] : SSet.{w + 1})) (SSet.const kanComplexNerve.point) :=
  have := isIso_classifiedFibration_point.{w}
  isClassifiedBySpaces_of_isIso _ _

variable {C : SSet.{w + 1}}

/-- The adjoint functor is the uncurried map. -/
theorem adjointFunctor_eq (j : C ⟶ presheaves.{w} C) :
    adjointFunctor j = MonoidalClosed.uncurry j := by
  rw [MonoidalClosed.uncurry_eq]; rfl

/-- The adjoint functor at `(c, d)` is the value at `c` of `j d`. -/
theorem adjointFunctor_app (j : C ⟶ presheaves.{w} C) (c : C.op _⦋0⦌) (d : C _⦋0⦌) :
    (adjointFunctor j).app (op ⦋0⦌) (c, d) =
      (evalAt kanComplexNerve.{w} c).app (op ⦋0⦌) (j.app (op ⦋0⦌) d) := by
  change ((ihom.ev C.op).app kanComplexNerve.{w}).app (op ⦋0⦌) (c, j.app (op ⦋0⦌) d) =
    ((ihom.ev C.op).app kanComplexNerve.{w}).app (op ⦋0⦌)
      ((SSet.const c).app (op ⦋0⦌) (j.app (op ⦋0⦌) d), j.app (op ⦋0⦌) d)
  rw [InfinityCat.MapSpace.const_app_vertex]

/-- Every functor of a variable presheaf and an object factors through evaluation in exactly one
way. -/
theorem existsUnique_comp_evaluation {D : SSet.{w + 1}}
    (F : C.op ⊗ D ⟶ kanComplexNerve.{w}) :
    ∃! g : D ⟶ presheaves.{w} C, (C.op ◁ g) ≫ evaluation C = F := by
  have key : ∀ g : D ⟶ presheaves.{w} C,
      (C.op ◁ g) ≫ evaluation C = MonoidalClosed.uncurry g :=
    fun g => (MonoidalClosed.uncurry_eq g).symm
  refine ⟨MonoidalClosed.curry F, (key _).trans (MonoidalClosed.uncurry_curry F), fun g hg => ?_⟩
  exact MonoidalClosed.uncurry_injective ((key g).symm.trans
    (hg.trans (MonoidalClosed.uncurry_curry F).symm))

/-- For a Yoneda embedding the value at `c` of `j d` has a point exactly when an edge leads from
`c` to `d`. -/
theorem nonempty_value_iff {j : C ⟶ presheaves.{w} C} (h : IsYonedaEmbedding j) (c d : C _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point
        ((adjointFunctor j).app (op ⦋0⦌) (opObjEquiv.symm c, d))) ↔ Nonempty (Edge c d) := by
  refine (exists_eq_iff_of_isClassifiedBySpaces h (opObjEquiv.symm c, d)).symm.trans ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨h₁, h₀⟩ := SSet.twistedDiagonal_app_zero C s
    exact ⟨Edge.mk s (h₁.symm.trans (congrArg Prod.fst hs))
      (h₀.symm.trans (congrArg Prod.snd hs))⟩
  · rintro ⟨e⟩
    refine ⟨e.edge, Prod.ext ?_ ?_⟩
    · exact (SSet.twistedDiagonal_app_zero C e.edge).1.trans e.src_eq
    · exact (SSet.twistedDiagonal_app_zero C e.edge).2.trans e.tgt_eq

/-- The values at `c` of the presheaves of a map are the restriction of its adjoint functor. -/
theorem comp_evalAt (y : C ⟶ presheaves.{w} C) (c : C.op _⦋0⦌) :
    y ≫ evalAt kanComplexNerve.{w} c = lift (SSet.const c) (𝟙 C) ≫ adjointFunctor y := by
  rw [evalAt, adjointFunctor, comp_lift_assoc, SSet.comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]
  rfl

/-- For a Yoneda embedding of an infinity-category the values at `c` are corepresented by `c`: as a
functor of `d` the value at `c` of `j d` classifies the slice under `c`. -/
theorem isClassifiedBySpaces_slice_of_isYonedaEmbedding [Quasicategory C]
    {j : C ⟶ presheaves.{w} C} (h : IsYonedaEmbedding j) (c : C _⦋0⦌) :
    IsClassifiedBySpaces
      (InfinityCat.altSlice.forget (SSet.const c : (Δ[0] : SSet.{w + 1}) ⟶ C))
      (j ≫ evalAt kanComplexNerve.{w} (opObjEquiv.symm c)) := by
  obtain ⟨-, χ, hχ⟩ := h
  have hP := FurtherTheory.isPullback_baseChange (FurtherTheory.outOf c) (adjointFunctor j)
  obtain ⟨v, hv, hvc⟩ := InfinityCat.exists_app_of_isPullback hP
    (χ.app _ (TwistedArrow.idArrow c)) c
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hχ.1 (op ⦋0⦌)) _).trans
      (FurtherTheory.twistedDiagonal_idArrow c))
  rw [comp_evalAt, isClassifiedBySpaces_slice_iff]
  exact ⟨v, hvc, FurtherTheory.isStronglyInitial_of_isEquivalenceOver hχ hP hv⟩

/-- The evaluation of the adjoint functor: evaluation restricted along `j`. -/
theorem evaluation_app (c : C.op _⦋0⦌) (G : (presheaves.{w} C) _⦋0⦌) :
    (evaluation C).app (op ⦋0⦌) (c, G) = (evalAt kanComplexNerve.{w} c).app (op ⦋0⦌) G := by
  change _ = ((ihom.ev C.op).app kanComplexNerve.{w}).app (op ⦋0⦌)
      ((SSet.const c).app (op ⦋0⦌) G, G)
  rw [InfinityCat.MapSpace.const_app_vertex]
  rfl

/-- The map to the presheaves on the point that names the point. -/
def pointPresheaf : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0] :=
  MonoidalClosed.curry (SSet.const kanComplexNerve.point)

/-- The constant presheaf at the point is a Yoneda embedding of the point. -/
theorem isYonedaEmbedding_pointPresheaf : IsYonedaEmbedding pointPresheaf.{w} := by
  let t := snd (Δ[0] : SSet.{w + 1}).op Δ[0]
  have : IsIso t := ⟨lift (isTerminalStdSimplexZeroOp.from _) (𝟙 _),
    CartesianMonoidalCategory.hom_ext _ _ (isTerminalStdSimplexZeroOp.hom_ext _ _)
      (by simp [t]), by simp [t]⟩
  have := isIso_classifiedFibration_point.{w}
  have h : adjointFunctor pointPresheaf.{w} = t ≫ SSet.const kanComplexNerve.point := by
    rw [adjointFunctor_eq, pointPresheaf, MonoidalClosed.uncurry_curry, SSet.comp_const]
  have : IsIso (classifiedFibration.proj (adjointFunctor pointPresheaf.{w})) :=
    h ▸ isIso_classifiedFibration_comp t _
  exact isClassifiedBySpaces_of_isIso _ _

/-- A map whose value at every pair is the point is not a Yoneda embedding of `{0 < 1}`: no
edge leads from `1` to `0`. -/
theorem not_isYonedaEmbedding_const :
    ¬ IsYonedaEmbedding (MonoidalClosed.curry (SSet.const kanComplexNerve.point) :
      (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1]) := fun h => by
  obtain ⟨e⟩ := (nonempty_value_iff h (stdSimplex.obj₀Equiv.symm 1)
    (stdSimplex.obj₀Equiv.symm 0)).1 ⟨(Edge.id kanComplexNerve.point).ofEq rfl (by
      rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
      exact (InfinityCat.MapSpace.const_app_vertex _ _).symm)⟩
  have hm := (stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have h₀ := congrArg stdSimplex.obj₀Equiv e.src_eq
  have h₁ := congrArg stdSimplex.obj₀Equiv e.tgt_eq
  rw [Equiv.apply_symm_apply] at h₀ h₁
  change (stdSimplex.objEquiv e.edge).toOrderHom 0 = 1 at h₀
  change (stdSimplex.objEquiv e.edge).toOrderHom 1 = 0 at h₁
  rw [h₀, h₁] at hm
  exact absurd hm (by decide)

/-- The constant presheaf at the empty space is not a Yoneda embedding of the point. -/
theorem not_isYonedaEmbedding_empty :
    ¬ IsYonedaEmbedding (MonoidalClosed.curry (SSet.const GeometricRealizationSanity.emptyVertex) :
      (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0]) := fun h => by
  obtain ⟨e⟩ := (nonempty_value_iff h (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 0)).2 ⟨Edge.id _⟩
  refine isEmpty_edge_point_empty.{w}.false (e.ofEq rfl ?_)
  rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
  exact InfinityCat.MapSpace.const_app_vertex _ _

/-- A Yoneda evaluation carries a map `j c ⟶ G` to a point of `G c`. -/
theorem nonempty_value_of_isYonedaEvaluation {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaEvaluation j χ φ) (c : C _⦋0⦌) (G : (presheaves.{w} C) _⦋0⦌)
    (e : Edge (j.app _ c) G) : Nonempty (Edge kanComplexNerve.point
      ((evaluation C).app (op ⦋0⦌) (opObjEquiv.symm c, G))) := by
  obtain ⟨s, hs⟩ := (exists_mapsFromRepresentables_eq_iff j c G).2 ⟨e⟩
  exact (exists_classifiedFibration_eq_iff (evaluation C) (opObjEquiv.symm c, G)).1
    ⟨φ.app _ s, (ConcreteCategory.congr_hom (NatTrans.congr_app h.1 _) s).trans hs⟩

/-- The image of a map `j c ⟶ G` under a Yoneda evaluation lies over `(c, G)`. -/
theorem evaluation_lies_over {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaEvaluation j χ φ) (s : (mapsFromRepresentables j) _⦋0⦌) :
    (classifiedFibration.proj (evaluation C)).app (op ⦋0⦌) (φ.app (op ⦋0⦌) s) =
      (mapsFromRepresentables.proj j).app (op ⦋0⦌) s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h.1 _) s

/-- On the image of the arrows of `C` a Yoneda evaluation agrees with the identification `χ` up
to an equivalence of points: so it sends the identity of `j c` to the point attached to `c`. -/
theorem exists_invertible_edge_of_isYonedaEvaluation {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaEvaluation j χ φ) (f : (edgewiseSubdivision.obj C) _⦋0⦌) :
    ∃ e : Edge ((mapsFromRepresentables.ofArrows j ≫ φ).app _ f)
        ((χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C)).app _ f),
      InfinityCat.IsInvertibleEdge e := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.2.exists_invertibleTransformation
  exact ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const f) (𝟙 Δ[1]) ≫ H))
    ((InfinityCat.δ_one_component H f).trans (by rw [h₀]))
    ((InfinityCat.δ_zero_component H f).trans (by rw [h₁])),
    InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH f)⟩

/-- A Yoneda evaluation is natural in the presheaf: it sends a map `f : j c ⟶ G` to a point that
an edge over `(c, f)` reaches from the image of the identity, so to the image under `f` of the
point that `χ` attaches to the identity of `c`. -/
theorem exists_edge_over_of_isYonedaEvaluation {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaEvaluation j χ φ) (c : C _⦋0⦌) {G : (presheaves.{w} C) _⦋0⦌}
    (f : Edge (j.app _ c) G) :
    ∃ s : (mapsFromRepresentables j) _⦋0⦌,
      (pullback.fst (twistedDiagonal (presheaves.{w} C)) (opFunctor.map j ▷ presheaves.{w} C)).app
          (op ⦋0⦌) s = (f.edge : (edgewiseSubdivision.obj (presheaves.{w} C)) _⦋0⦌) ∧
      ∃ a : Edge ((mapsFromRepresentables.ofArrows j ≫ φ).app _
          ((Edge.id c).edge : (edgewiseSubdivision.obj C) _⦋0⦌)) (φ.app _ s),
        (classifiedFibration.proj (evaluation C)).app _ a.edge =
          (opObjEquiv.symm (C.σ 0 c), f.edge) := by
  obtain ⟨s, hs, a, ha⟩ := exists_edge_from_identity j c f
  exact ⟨s, hs, a.map φ,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋1⦌)) a.edge).trans ha⟩

/-- The identity of an object gives, under a Yoneda evaluation, a point of the value of its
representable presheaf at it; so there is none for the constant presheaf at the empty space. -/
theorem not_isYonedaEvaluation_empty
    {χ : edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1}) ⟶ classifiedFibration (adjointFunctor
      (MonoidalClosed.curry (SSet.const GeometricRealizationSanity.emptyVertex.{w})))}
    {φ : mapsFromRepresentables (MonoidalClosed.curry
        (SSet.const GeometricRealizationSanity.emptyVertex.{w}) :
      (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0]) ⟶ classifiedFibration (evaluation Δ[0])} :
    ¬ IsYonedaEvaluation _ χ φ := fun h => by
  let z : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let j : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0] :=
    MonoidalClosed.curry (SSet.const GeometricRealizationSanity.emptyVertex.{w})
  obtain ⟨e⟩ := nonempty_value_of_isYonedaEvaluation h z (j.app _ z) (Edge.id _)
  refine isEmpty_edge_point_empty.{w}.false (e.ofEq rfl ?_)
  change (adjointFunctor j).app (op ⦋0⦌) (opObjEquiv.symm z, z) = _
  rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
  exact InfinityCat.MapSpace.const_app_vertex _ _

/-- `(a, b) ↦ 1` when the mirror image of `a` is at most `b`, and `0` otherwise. -/
def orderTest (m : ℕ) : (Δ[m] : SSet.{w + 1}) ⊗ Δ[m] ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if ((stdSimplex.objEquiv x.1).toOrderHom k).rev ≤
        (stdSimplex.objEquiv x.2).toOrderHom k then 1 else 0, fun k l hkl => by
      have ha := Fin.rev_le_rev.2 ((stdSimplex.objEquiv x.1).toOrderHom.monotone hkl)
      have hb := (stdSimplex.objEquiv x.2).toOrderHom.monotone hkl
      dsimp only
      by_cases h : ((stdSimplex.objEquiv x.1).toOrderHom k).rev ≤
          (stdSimplex.objEquiv x.2).toOrderHom k
      · rw [if_pos h, if_pos ((ha.trans h).trans hb)]
      · rw [if_neg h]; exact Fin.zero_le _⟩)
  naturality _ _ _ := rfl

/-- The maps of the poset `{0 < ⋯ < m}`: `(c, d) ↦ 1` exactly when `c ≤ d`. -/
def simplexHom (m : ℕ) : (Δ[m] : SSet.{w + 1}).op ⊗ Δ[m] ⟶ Δ[1] :=
  ((stdSimplexOpIso m).hom ⊗ₘ 𝟙 _) ≫ orderTest m

/-- The value of `simplexHom` at a simplex, vertex by vertex. -/
theorem simplexHom_app {m n : ℕ} (a : (Δ[m] : SSet.{w + 1}).op _⦋n⦌)
    (b : (Δ[m] : SSet.{w + 1}) _⦋n⦌) (k : Fin (n + 1)) :
    (stdSimplex.objEquiv ((simplexHom m).app _ (a, b))).toOrderHom k =
      if (stdSimplex.objEquiv (opObjEquiv a)).toOrderHom k.rev ≤
        (stdSimplex.objEquiv b).toOrderHom k then 1 else 0 := by
  change (if ((stdSimplex.objEquiv (opObjEquiv a)).toOrderHom k.rev).rev.rev ≤
    (stdSimplex.objEquiv b).toOrderHom k then (1 : Fin 2) else 0) = _
  rw [Fin.rev_rev]

/-- A pair of monotone lists, the first read backwards, is a twisted arrow of a
simplex exactly when the last entry of the first is at most the first entry of the second. -/
theorem exists_twistedDiagonal_eq {m n : ℕ} (a : (Δ[m] : SSet.{w + 1}).op _⦋n⦌)
    (b : (Δ[m] : SSet.{w + 1}) _⦋n⦌)
    (h : (stdSimplex.objEquiv (opObjEquiv a)).toOrderHom (Fin.last n) ≤
      (stdSimplex.objEquiv b).toOrderHom 0) :
    ∃ s, (twistedDiagonal (Δ[m] : SSet.{w + 1})).app (op ⦋n⦌) s = (a, b) := by
  let x := (stdSimplex.objEquiv (opObjEquiv a)).toOrderHom
  let y := (stdSimplex.objEquiv b).toOrderHom
  let f : tensorObjOf (SimplexCategory.rev.obj ⦋n⦌) ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun k => if hk : k.val ≤ n then x ⟨k.val, Nat.lt_succ_of_le hk⟩
      else y ⟨k.val - (n + 1), by
        have h1 : k.val < n + n + 1 + 1 := k.isLt
        exact show k.val - (n + 1) < n + 1 by omega⟩, fun k l hkl => by
      have h1 : k.val < n + n + 1 + 1 := k.isLt
      have h2 : l.val < n + n + 1 + 1 := l.isLt
      have h3 : k.val ≤ l.val := hkl
      dsimp only
      split_ifs with hk hl hl
      · exact x.monotone h3
      · exact ((x.monotone (Fin.le_last _)).trans h).trans (y.monotone (Fin.zero_le _))
      · omega
      · exact y.monotone (Nat.sub_le_sub_right h3 _)⟩
  refine ⟨stdSimplex.objEquiv.symm f, Prod.ext ?_ ?_⟩
  · refine opObjEquiv.injective (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k => ?_))))
    change f.toOrderHom ((inl' (SimplexCategory.rev.obj ⦋n⦌) ⦋n⦌).toOrderHom k) = x k
    rw [AugmentedSimplexCategory.inl'_eval]
    exact dif_pos (Nat.le_of_lt_succ k.isLt)
  · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k => ?_)))
    change f.toOrderHom ((inr' (SimplexCategory.rev.obj ⦋n⦌) ⦋n⦌).toOrderHom k) = y k
    rw [AugmentedSimplexCategory.inr'_eval]
    refine (dif_neg (show ¬ n + 1 + k.val ≤ n by omega)).trans ?_
    exact congrArg y (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- The twisted diagonal of a simplex is injective on simplices. -/
theorem twistedDiagonal_simplex_injective (m : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((twistedDiagonal (Δ[m] : SSet.{w + 1})).app d) := fun s t h => by
  refine stdSimplex.objEquiv.injective ?_
  exact AugmentedSimplexCategory.tensorObj_hom_ext
    (x := .of (SimplexCategory.rev.obj d.unop)) (y := .of d.unop) (z := .of ⦋m⦌) _ _
    (congrArg stdSimplex.objEquiv (congrArg Prod.fst h))
    (congrArg stdSimplex.objEquiv (congrArg Prod.snd h))

/-- On twisted arrows `simplexHom` is constant at `1`. -/
theorem twistedDiagonal_comp_simplexHom (m : ℕ) :
    twistedDiagonal (Δ[m] : SSet.{w + 1}) ≫ simplexHom m =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun k => ?_)))
  refine (simplexHom_app (n := d.unop.len) _ _ k).trans ?_
  refine if_pos ((stdSimplex.objEquiv s).toOrderHom.monotone
    (show (inl' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom k.rev ≤
      (inr' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom k by
      rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval]
      exact Nat.le_of_lt (lt_of_lt_of_le k.rev.isLt (Nat.le_add_right _ _))))

/-- The edge from the empty space to the point. -/
def emptyToPoint : (Δ[1] : SSet.{w + 1}) ⟶ kanComplexNerve.{w} :=
  SSet.yonedaEquiv.symm (kanComplexNerve.exists_edge_to_point_not_from.{w}.choose_spec.1.some).edge

/-- Two simplices of the slice over the degenerate simplex at the point are equal. -/
theorem pointed_ext {n : SimplexCategoryᵒᵖ}
    (s t : (InfinityCat.altSlice (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})).obj n)
    (z : (Δ[0] : SSet.{w + 1}).obj n)
    (hs : pointedSpacesProjection.app n s = (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}).app n z)
    (ht : pointedSpacesProjection.app n t = (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}).app n z) : s = t := by
  have := isIso_classifiedFibration_point.{w}
  obtain ⟨a, ha, ha'⟩ := pullback_exists (SSet.const kanComplexNerve.point :
    (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) pointedSpacesProjection (n := n.unop) z s hs.symm
  obtain ⟨b, hb, hb'⟩ := pullback_exists (SSet.const kanComplexNerve.point :
    (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) pointedSpacesProjection (n := n.unop) z t ht.symm
  have : a = b := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((classifiedFibration.proj (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})).app n))).1 (ha.trans hb.symm)
  exact ha'.symm.trans ((congrArg _ this).trans hb')

/-- The representable presheaves of `{0 < ⋯ < m}`: the value of the one of `d` at `c` is the
point when `c ≤ d` and empty otherwise. -/
def simplexPresheaf (m : ℕ) : (Δ[m] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[m] :=
  MonoidalClosed.curry (simplexHom m ≫ emptyToPoint)

/-- The representable presheaves of the interval. -/
abbrev intervalPresheaf : (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1] :=
  simplexPresheaf 1

/-- The end points of the edge from the empty space to the point. -/
theorem emptyToPoint_app :
    emptyToPoint.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = kanComplexNerve.point.{w} ∧
      IsEmpty (Edge kanComplexNerve.point.{w}
        (emptyToPoint.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  let e := kanComplexNerve.exists_edge_to_point_not_from.{w}.choose_spec.1.some
  refine ⟨Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => kanComplexNerve.{w}.map t.op e.edge)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
        fin_cases l; rfl)))) e.tgt_eq, ⟨fun g => ?_⟩⟩
  refine kanComplexNerve.exists_edge_to_point_not_from.{w}.choose_spec.2.false (g.ofEq rfl ?_)
  exact Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => kanComplexNerve.{w}.map t.op e.edge)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
      fin_cases l; rfl)))) e.src_eq

/-- The adjoint of the representable presheaves of a simplex. -/
theorem adjointFunctor_simplexPresheaf (m : ℕ) :
    adjointFunctor (simplexPresheaf.{w} m) = simplexHom m ≫ emptyToPoint := by
  rw [adjointFunctor_eq, simplexPresheaf, MonoidalClosed.uncurry_curry]

/-- On twisted arrows the values of the representable presheaves are the point. -/
theorem twistedDiagonal_comp_adjointFunctor (m : ℕ) :
    twistedDiagonal (Δ[m] : SSet.{w + 1}) ≫ adjointFunctor (simplexPresheaf.{w} m) =
      SSet.const kanComplexNerve.point := by
  rw [adjointFunctor_simplexPresheaf, ← Category.assoc, twistedDiagonal_comp_simplexHom,
    SSet.const_comp, emptyToPoint_app.1]

/-- The first vertex of the image of a simplex. -/
theorem obj₀Equiv_app_map_zero {X : SSet.{w + 1}} (f : X ⟶ Δ[1]) {n : ℕ} (σ : X _⦋n⦌) :
    stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)) =
      (stdSimplex.objEquiv (f.app (op ⦋n⦌) σ)).toOrderHom 0 := by
  rw [NatTrans.naturality_apply f]
  rfl

/-- Over a map on which the functor is constant at the point, a simplex of the classified
fibration is over the point of spaces. -/
theorem pointedSpacesProjection_snd {A B : SSet.{w + 1}} {t : A ⟶ B}
    {F : B ⟶ kanComplexNerve.{w}} (h : t ≫ F = SSet.const kanComplexNerve.point)
    {m : SimplexCategoryᵒᵖ} (v : (classifiedFibration F).obj m) (s : A.obj m)
    (hv : (classifiedFibration.proj F).app m v = t.app m s) :
    pointedSpacesProjection.app m ((pullback.snd F pointedSpacesProjection).app m v) =
      (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}).app
        m (stdSimplex.const 0 0 _) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := F) (g := pointedSpacesProjection)) _) v).symm.trans ?_
  refine (congrArg (F.app m) hv).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) s).trans rfl

/-- A simplex of the classified fibration lies over a twisted arrow: none has a vertex over a
pair `(c, d)` with `d < c`, where the value is empty. -/
theorem exists_twistedDiagonal_eq_proj {m n : ℕ}
    (y : (classifiedFibration (adjointFunctor (simplexPresheaf.{w} m))) _⦋n⦌) :
    ∃ s, (twistedDiagonal (Δ[m] : SSet.{w + 1})).app (op ⦋n⦌) s =
      (classifiedFibration.proj _).app (op ⦋n⦌) y := by
  let σ := (classifiedFibration.proj _).app (op ⦋n⦌) y
  let z : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ 0
  have hz : (stdSimplex.objEquiv ((simplexHom m).app _ σ)).toOrderHom 0 = (1 : Fin 2) := by
    refine Fin.eq_one_of_ne_zero _ fun hzero => ?_
    obtain ⟨g⟩ := (exists_classifiedFibration_eq_iff _
      (((Δ[m] : SSet.{w + 1}).op ⊗ Δ[m]).map z.op σ)).1 ⟨_, NatTrans.naturality_apply
        (classifiedFibration.proj (adjointFunctor (simplexPresheaf.{w} m))) z.op y⟩
    refine emptyToPoint_app.2.false (g.ofEq rfl ?_)
    rw [adjointFunctor_simplexPresheaf]
    rw [NatTrans.comp_app, CategoryTheory.comp_apply]
    refine congrArg (emptyToPoint.app _) (stdSimplex.obj₀Equiv.injective ?_)
    exact ((obj₀Equiv_app_map_zero (simplexHom m) σ).trans hzero).trans
      (Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{w + 1} 0).symm
  refine exists_twistedDiagonal_eq σ.1 σ.2 ?_
  have hz' := (simplexHom_app σ.1 σ.2 0).symm.trans hz
  rw [Fin.rev_zero] at hz'
  by_contra hle
  rw [if_neg hle] at hz'
  exact absurd hz' (by decide)

/-- The representable presheaves of a simplex form a Yoneda embedding. -/
theorem isYonedaEmbedding_simplexPresheaf (m : ℕ) :
    IsYonedaEmbedding (simplexPresheaf.{w} m) := by
  obtain ⟨p, hp⟩ := exists_pointedSpacesProjection_eq_point.{w}
  let χ : edgewiseSubdivision.obj (Δ[m] : SSet.{w + 1}) ⟶
      classifiedFibration (adjointFunctor (simplexPresheaf.{w} m)) :=
    pullback.lift (twistedDiagonal _) (SSet.const p)
      (by rw [SSet.const_comp, twistedDiagonal_comp_adjointFunctor, hp])
  have hχ : χ ≫ classifiedFibration.proj _ = twistedDiagonal _ := pullback.lift_fst _ _ _
  have (d : SimplexCategoryᵒᵖ) : IsIso (χ.app d) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t h => twistedDiagonal_simplex_injective m d ?_, ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hχ _) s).symm.trans
        ((congrArg ((classifiedFibration.proj _).app d) h).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hχ _) t))
    induction d using Opposite.rec with | op d => ?_
    induction d using SimplexCategory.rec with | _ n => ?_
    intro y
    obtain ⟨s, hs⟩ := exists_twistedDiagonal_eq_proj y
    have hf : (classifiedFibration.proj _).app (op ⦋n⦌) (χ.app _ s) =
        (twistedDiagonal _).app _ s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hχ _) s
    exact ⟨s, pullback_ext (n := ⦋n⦌) (hf.trans hs) (pointed_ext _ _ _
      (pointedSpacesProjection_snd (twistedDiagonal_comp_adjointFunctor m) _ s hf)
      (pointedSpacesProjection_snd (twistedDiagonal_comp_adjointFunctor m) y s hs.symm))⟩
  have : IsIso χ := NatIso.isIso_of_isIso_app χ
  have := (leftFibrations_classifiedFibration
    (adjointFunctor (simplexPresheaf.{w} m))).innerFibration
  have hl : SSet.leftFibrations (twistedDiagonal (Δ[m] : SSet.{w + 1})) :=
    hχ ▸ MorphismProperty.comp_mem SSet.leftHornInclusions.{w + 1}.rlp _ _
      (MorphismProperty.rlp_of_isIso _ _) (leftFibrations_classifiedFibration _)
  have := hl.innerFibration
  exact ⟨hl, χ, InfinityCat.EquivalenceOverSanity.isEquivalenceOver_of_iso _ _ (asIso χ) hχ⟩

/-- The representable presheaves of the interval form a Yoneda embedding. -/
theorem isYonedaEmbedding_intervalPresheaf : IsYonedaEmbedding intervalPresheaf.{w} :=
  isYonedaEmbedding_simplexPresheaf 1

/-- The value of the presheaf of `1` at `0` on the interval has a point: the functor goes from
source to target. -/
theorem exists_isYonedaEmbedding_value_interval :
    ∃ j : (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1], IsYonedaEmbedding j ∧
      Nonempty (Edge kanComplexNerve.point ((adjointFunctor j).app (op ⦋0⦌)
        (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 1))) :=
  ⟨_, isYonedaEmbedding_intervalPresheaf, (nonempty_value_iff isYonedaEmbedding_intervalPresheaf
    _ _).2 ⟨Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _))
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)⟩⟩

/-- The functor of maps of a finite commutative monoid, with one object, gives a Yoneda
embedding. -/
theorem isYonedaEmbedding_monoid (M : Type w) [CommMonoid M] [Finite M] :
    ∃ j, adjointFunctor j = FurtherTheory.MonoidTwistedArrows.homFunctor M ∧
      IsYonedaEmbedding j :=
  ⟨_, FurtherTheory.MonoidTwistedArrows.adjointFunctor_yoneda M,
    FurtherTheory.MonoidTwistedArrows.isYonedaEmbedding_yoneda M⟩

/-- **Existence**: every small infinity-category has a Yoneda embedding. -/
theorem exists_isYonedaEmbedding [Quasicategory C] [∀ n, Small.{w} (C.obj n)] :
    ∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := InfinityCat.quasicategory_tensorObj _ _
  obtain ⟨F, hF⟩ := FurtherNotions.MappingSpectrum.exists_isClassifiedBySpaces
    (SatakeTheory.leftFibrations_twistedDiagonal C) fun d t =>
      haveI : Small.{w} ((edgewiseSubdivision.obj C).obj d) := inferInstanceAs (Small.{w} (C.obj _))
      inferInstance
  refine ⟨MonoidalClosed.curry F, ?_⟩
  rwa [IsYonedaEmbedding, adjointFunctor_eq, MonoidalClosed.uncurry_curry]

/-- **Uniqueness**: an infinity-category has one Yoneda embedding up to natural equivalence. -/
theorem isYonedaEmbedding_iff_areNaturallyEquivalent [Quasicategory C]
    {j j' : C ⟶ presheaves.{w} C} (h : IsYonedaEmbedding j) :
    IsYonedaEmbedding j' ↔ InfinityCat.AreNaturallyEquivalent j j' := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := InfinityCat.quasicategory_tensorObj _ _
  have := kanComplexNerve_isQuasicategory.{w}
  constructor
  · intro h'
    have e := FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isClassifiedBySpaces h h'
    rw [adjointFunctor_eq, adjointFunctor_eq] at e
    simpa using e.curry_congr
  · intro e
    refine FurtherNotions.MappingSpectrum.isClassifiedBySpaces_of_areNaturallyEquivalent h ?_
    rw [adjointFunctor_eq, adjointFunctor_eq]
    exact e.uncurry

/-- A map over the base from the twisted arrows extends to an evaluation at the identities: to a
map out of the maps from representable presheaves that agrees with it on the arrows of `C`. -/
theorem exists_isYonedaEvaluation_of_over [Quasicategory C] (j : C ⟶ presheaves.{w} C)
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    (hχ : χ ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal C) :
    ∃ φ, IsYonedaEvaluation j χ φ :=
  FurtherTheory.exists_isYonedaEvaluation_of_over j hχ

/-- Over the point there is a Yoneda evaluation for an identification of the twisted arrows. -/
theorem exists_isYonedaEvaluation_pointPresheaf :
    ∃ χ φ, InfinityCat.IsEquivalenceOver (twistedDiagonal (Δ[0] : SSet.{w + 1}))
        (classifiedFibration.proj (adjointFunctor pointPresheaf.{w})) χ ∧
      IsYonedaEvaluation pointPresheaf.{w} χ φ := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 0
  obtain ⟨-, χ, hχ⟩ := isYonedaEmbedding_pointPresheaf.{w}
  obtain ⟨φ, hφ⟩ := exists_isYonedaEvaluation_of_over _ hχ.1
  exact ⟨χ, φ, hχ, hφ⟩

/-- Over the interval there is a Yoneda evaluation for an identification of the twisted arrows. -/
theorem exists_isYonedaEvaluation_intervalPresheaf :
    ∃ χ φ, InfinityCat.IsEquivalenceOver (twistedDiagonal (Δ[1] : SSet.{w + 1}))
        (classifiedFibration.proj (adjointFunctor intervalPresheaf.{w})) χ ∧
      IsYonedaEvaluation intervalPresheaf.{w} χ φ := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 1
  obtain ⟨-, χ, hχ⟩ := isYonedaEmbedding_intervalPresheaf.{w}
  obtain ⟨φ, hφ⟩ := exists_isYonedaEvaluation_of_over _ hχ.1
  exact ⟨χ, φ, hχ, hφ⟩

/-- The constant presheaf at two points is no Yoneda embedding of the point, though its value has
a point: the values are spaces of maps up to homotopy. -/
theorem not_isYonedaEmbedding_twoPoints :
    ¬ IsYonedaEmbedding (MonoidalClosed.curry (SSet.const InfinityCat.SpacesPoint.twoPoints.{w}) :
      (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0]) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let x : kanComplexNerve.{w} _⦋0⦌ := InfinityCat.SpacesPoint.twoPoints
  let j : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0] := MonoidalClosed.curry (SSet.const x)
  change ¬ IsYonedaEmbedding j
  rintro ⟨-, χ, -, g, -, -, hgχ⟩
  let F := adjointFunctor j
  have hj : F = SSet.const x := by
    change adjointFunctor j = _
    rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
  have hF : ∀ b, F.app (op ⦋0⦌) b = x := fun b => by
    rw [hj]; exact InfinityCat.MapSpace.const_app_vertex _ _
  obtain ⟨e₀, e₁, he⟩ := InfinityCat.SpacesPoint.exists_edges_ne.{w}
  obtain ⟨s₀, hs₀, hse₀⟩ := exists_pointEdge_eq e₀
  obtain ⟨s₁, hs₁, hse₁⟩ := exists_pointEdge_eq e₁
  let z : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let sn := pullback.snd F pointedSpacesProjection
  obtain ⟨v₀, -, hv₀⟩ := pullback_exists (n := ⦋0⦌) F pointedSpacesProjection
    (opObjEquiv.symm z, z) s₀ ((hF _).trans hs₀.symm)
  obtain ⟨v₁, -, hv₁⟩ := pullback_exists (n := ⦋0⦌) F pointedSpacesProjection
    (opObjEquiv.symm z, z) s₁ ((hF _).trans hs₁.symm)
  obtain ⟨H, h₀, h₁, hH, -⟩ := hgχ.exists_invertibleTransformation
  have key : ∀ (v : (classifiedFibration F) _⦋0⦌) (s), sn.app _ v = s →
      pointedSpacesProjection.{w}.app _ s = x →
      ∃ ε : Edge (sn.app _ ((g ≫ χ).app _ v)) s,
        pointedSpacesProjection.app _ ε.edge = kanComplexNerve.{w}.σ 0 x := by
    rintro v _ rfl hs
    let ε := (Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H))
      ((InfinityCat.δ_one_component H v).trans (by rw [h₀]))
      ((InfinityCat.δ_zero_component H v).trans (by rw [h₁]))).map sn
    refine ⟨ε, ?_⟩
    have hc : pointedSpacesProjection.app _ ε.edge = (classifiedFibration.proj F ≫ F).app _
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H)) :=
      (congrArg (fun k => k.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H)))
        (pullback.condition (f := F) (g := pointedSpacesProjection))).symm
    refine hc.trans ((congrArg (F.app _) (InfinityCat.app_component_eq hH v)).trans
      ((SSet.σ_naturality_apply F 0 _).trans (congrArg (kanComplexNerve.{w}.σ 0) (hF _))))
  have hsub : Subsingleton ((edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1})) _⦋0⦌) :=
    ⟨fun _ _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have hga : sn.app _ ((g ≫ χ).app _ v₀) = sn.app _ ((g ≫ χ).app _ v₁) :=
    congrArg (fun t => sn.app (op ⦋0⦌) (χ.app _ t)) (hsub.elim _ _)
  obtain ⟨ε₀, hε₀⟩ := key v₀ s₀ hv₀ hs₀
  obtain ⟨ε₁, hε₁⟩ := key v₁ s₁ hv₁ hs₁
  let ε₁' := ε₁.ofEq hga.symm rfl
  have ha : pointedSpacesProjection.app _ (sn.app _ ((g ≫ χ).app _ v₀)) = x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := F)
      (g := pointedSpacesProjection)) _) _).symm.trans
      (hF ((classifiedFibration.proj F).app _ ((g ≫ χ).app _ v₀)))
  let ea : Edge kanComplexNerve.point x := (pointEdge _).ofEq rfl ha
  obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2
    ((congrArg (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans
        ((homMk_pointEdge_eq_of_edge ε₀ hε₀ ea e₀ rfl hse₀.symm).symm.trans
          (homMk_pointEdge_eq_of_edge ε₁' hε₁ ea e₁ rfl hse₁.symm))))
  exact he.false c

/-- For the constant presheaf at two points an evaluation for the first point is not one for the
second: so a Yoneda evaluation remembers the point that it attaches to an identity. -/
theorem exists_not_isYonedaEvaluation :
    ∃ (j : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0])
      (χ χ' : edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1}) ⟶
        classifiedFibration (adjointFunctor j))
      (φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation Δ[0])),
      χ ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal _ ∧
        χ' ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal _ ∧
          IsYonedaEvaluation j χ φ ∧ ¬ IsYonedaEvaluation j χ' φ := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 0
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨e₀, e₁, he⟩ := InfinityCat.SpacesPoint.exists_edges_ne.{w}
  obtain ⟨s₀, hs₀, hse₀⟩ := exists_pointEdge_eq e₀
  obtain ⟨s₁, hs₁, hse₁⟩ := exists_pointEdge_eq e₁
  let x : kanComplexNerve.{w} _⦋0⦌ := InfinityCat.SpacesPoint.twoPoints
  let j : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0] := MonoidalClosed.curry (SSet.const x)
  have hj : adjointFunctor j = SSet.const x := by
    rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
  let mk (s) (hs : pointedSpacesProjection.{w}.app _ s = x) :
      edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1}) ⟶ classifiedFibration (adjointFunctor j) :=
    pullback.lift (twistedDiagonal _) (SSet.const s) (by rw [hj, comp_const, SSet.const_comp, hs])
  obtain ⟨φ, hφ⟩ := exists_isYonedaEvaluation_of_over j (χ := mk s₀ hs₀) (pullback.lift_fst _ _ _)
  refine ⟨j, mk s₀ hs₀, mk s₁ hs₁, φ, pullback.lift_fst _ _ _, pullback.lift_fst _ _ _, hφ,
    fun hφ' => ?_⟩
  -- the component at the only twisted arrow
  let f : (edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1})) _⦋0⦌ := stdSimplex.const 0 0 _
  let a := (pullback.snd (evaluation (Δ[0] : SSet.{w + 1})) pointedSpacesProjection).app _
    ((mapsFromRepresentables.ofArrows j ≫ φ).app _ f)
  have key : ∀ s (hs : pointedSpacesProjection.{w}.app _ s = x), IsYonedaEvaluation j (mk s hs) φ →
      ∃ ε : Edge a s, pointedSpacesProjection.app _ ε.edge = kanComplexNerve.{w}.σ 0 x := by
    intro s hs h
    obtain ⟨H, h₀, h₁, hH, -⟩ := h.2.exists_invertibleTransformation
    let sn := pullback.snd (evaluation (Δ[0] : SSet.{w + 1})) pointedSpacesProjection
    have ht : sn.app _
        (((mk s hs) ≫ classifiedFibration.baseChange _ (evaluation Δ[0])).app _ f) = s := by
      have e : ((mk s hs) ≫ classifiedFibration.baseChange _ (evaluation Δ[0])) ≫ sn =
          SSet.const s := by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (mk s hs ≫ ·) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans
          (pullback.lift_snd _ _ _)
      exact (congrArg (fun k => k.app _ f) e).trans (InfinityCat.MapSpace.const_app_vertex _ _)
    let ε : Edge a s := (Edge.mk (SSet.yonedaEquiv (lift (SSet.const f) (𝟙 Δ[1]) ≫ H))
      ((InfinityCat.δ_one_component H f).trans (by rw [h₀]))
      ((InfinityCat.δ_zero_component H f).trans (by rw [h₁]))).map sn |>.ofEq rfl ht
    refine ⟨ε, ?_⟩
    -- its image in spaces is degenerate
    have hc : (pointedSpacesProjection.app _ ε.edge) = (classifiedFibration.proj
        (evaluation (Δ[0] : SSet.{w + 1})) ≫ evaluation _).app _
          (SSet.yonedaEquiv (lift (SSet.const f) (𝟙 Δ[1]) ≫ H)) :=
      (congrArg (fun k => k.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const f) (𝟙 Δ[1]) ≫ H)))
        (pullback.condition (f := evaluation (Δ[0] : SSet.{w + 1}))
          (g := pointedSpacesProjection))).symm
    have hd := congrArg ((evaluation (Δ[0] : SSet.{w + 1})).app _)
      (InfinityCat.app_component_eq hH f)
    have hd' := hc.trans (hd.trans
      (SSet.σ_naturality_apply (evaluation (Δ[0] : SSet.{w + 1})) 0 _))
    have hb : kanComplexNerve.{w}.δ 0 (pointedSpacesProjection.app _ ε.edge) = x :=
      (SSet.δ_naturality_apply pointedSpacesProjection.{w} 0 ε.edge).symm.trans
        ((congrArg (pointedSpacesProjection.app _) ε.tgt_eq).trans hs)
    rw [hd'] at hb
    replace hb := (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _).symm.trans hb
    rw [hd', hb]
  obtain ⟨ε₀, hε₀⟩ := key s₀ hs₀ hφ
  obtain ⟨ε₁, hε₁⟩ := key s₁ hs₁ hφ'
  have ha : pointedSpacesProjection.app _ a = x := by
    have := congrArg (kanComplexNerve.{w}.δ 1) hε₀
    rw [← SSet.δ_naturality_apply, ε₀.src_eq] at this
    exact this.trans (SSet.δ_comp_σ_succ_apply (i := 0) x)
  let ea : Edge kanComplexNerve.point x := (pointEdge a).ofEq rfl ha
  obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2
    ((congrArg (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans
        ((homMk_pointEdge_eq_of_edge ε₀ hε₀ ea e₀ rfl hse₀.symm).symm.trans
          (homMk_pointEdge_eq_of_edge ε₁ hε₁ ea e₁ rfl hse₁.symm))))
  exact he.false c

/-- A Yoneda map is an evaluation at the identities for a Yoneda functor and an identification of
its twisted arrows. -/
theorem isYonedaMap_iff [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)} :
    IsYonedaMap j χ φ ↔ IsYonedaEmbedding j ∧
      InfinityCat.IsEquivalenceOver (twistedDiagonal C)
        (classifiedFibration.proj (adjointFunctor j)) χ ∧ IsYonedaEvaluation j χ φ :=
  ⟨fun h => ⟨h.isYonedaEmbedding, h.exhibits, h.over_base, h.restriction⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The point and the interval have Yoneda maps. -/
theorem exists_isYonedaMap :
    (∀ [Quasicategory (Δ[0] : SSet.{w + 1})], ∃ χ φ, IsYonedaMap pointPresheaf.{w} χ φ) ∧
      ∀ [Quasicategory (Δ[1] : SSet.{w + 1})], ∃ χ φ, IsYonedaMap intervalPresheaf.{w} χ φ := by
  constructor
  · intro _
    obtain ⟨χ, φ, hχ, hφ⟩ := exists_isYonedaEvaluation_pointPresheaf.{w}
    exact ⟨χ, φ, isYonedaMap_iff.2 ⟨isYonedaEmbedding_pointPresheaf, hχ, hφ⟩⟩
  · intro _
    obtain ⟨χ, φ, hχ, hφ⟩ := exists_isYonedaEvaluation_intervalPresheaf.{w}
    exact ⟨χ, φ, isYonedaMap_iff.2 ⟨isYonedaEmbedding_intervalPresheaf, hχ, hφ⟩⟩

/-- Every Yoneda functor of an infinity-category has a Yoneda map, for every identification of the
twisted arrows with the fibration of its adjoint. -/
theorem exists_isYonedaMap_of_isYonedaEmbedding [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j)
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    (hχ : InfinityCat.IsEquivalenceOver (twistedDiagonal C)
      (classifiedFibration.proj (adjointFunctor j)) χ) :
    ∃ φ, IsYonedaMap j χ φ :=
  (FurtherTheory.exists_isYonedaEvaluation_of_over j hχ.1).imp fun _ hφ =>
    isYonedaMap_iff.2 ⟨hj, hχ, hφ⟩

/-- A Yoneda map is determined by the identification up to natural equivalence over the base. -/
theorem areNaturallyEquivalentOver_of_isYonedaMap [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ φ' : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaMap j χ φ) (h' : IsYonedaMap j χ φ') :
    InfinityCat.AreNaturallyEquivalentOver (classifiedFibration.proj (evaluation C)) φ φ' :=
  FurtherTheory.areNaturallyEquivalentOver_of_isYonedaEvaluation j (isYonedaMap_iff.1 h).2.2
    (isYonedaMap_iff.1 h').2.2

/-- A Yoneda map sends the identity of `j c` to the point attached to the identity of `c`, up to
an equivalence of points. -/
theorem exists_invertible_edge_of_isYonedaMap [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaMap j χ φ) (c : C _⦋0⦌) :
    ∃ e : Edge ((mapsFromRepresentables.ofArrows j ≫ φ).app _ (Edge.id c).edge)
        ((χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C)).app _ (Edge.id c).edge),
      InfinityCat.IsInvertibleEdge e :=
  exists_invertible_edge_of_isYonedaEvaluation (isYonedaMap_iff.1 h).2.2 _

/-- A Yoneda map sends `f : j c ⟶ G` to a point that an edge over `(c, f)` reaches from the image
of the identity of `j c`, so to the image of that point under `f`. -/
theorem exists_edge_over_of_isYonedaMap [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaMap j χ φ) (c : C _⦋0⦌) {G : (presheaves.{w} C) _⦋0⦌} (f : Edge (j.app _ c) G) :
    ∃ s : (mapsFromRepresentables j) _⦋0⦌,
      (pullback.fst (twistedDiagonal (presheaves.{w} C)) (opFunctor.map j ▷ presheaves.{w} C)).app
          (op ⦋0⦌) s = (f.edge : (edgewiseSubdivision.obj (presheaves.{w} C)) _⦋0⦌) ∧
      ∃ a : Edge ((mapsFromRepresentables.ofArrows j ≫ φ).app _
          ((Edge.id c).edge : (edgewiseSubdivision.obj C) _⦋0⦌)) (φ.app _ s),
        (classifiedFibration.proj (evaluation C)).app _ a.edge =
          (opObjEquiv.symm (C.σ 0 c), f.edge) :=
  exists_edge_over_of_isYonedaEvaluation (isYonedaMap_iff.1 h).2.2 c f

/-- A Yoneda map carries a map `j c ⟶ G` to a point over `(c, G)`. -/
theorem isYonedaMap_lies_over [Quasicategory C] {j : C ⟶ presheaves.{w} C}
    {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)}
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (h : IsYonedaMap j χ φ) (s : (mapsFromRepresentables j) _⦋0⦌) :
    (classifiedFibration.proj (evaluation C)).app (op ⦋0⦌) (φ.app (op ⦋0⦌) s) =
      (mapsFromRepresentables.proj j).app (op ⦋0⦌) s :=
  evaluation_lies_over (isYonedaMap_iff.1 h).2.2 s

/-- The constant presheaf at the empty space has no Yoneda map: it is no Yoneda functor. -/
theorem not_isYonedaMap_empty [Quasicategory (Δ[0] : SSet.{w + 1})] :
    ¬ ∃ χ φ, IsYonedaMap (MonoidalClosed.curry
      (SSet.const GeometricRealizationSanity.emptyVertex.{w}) :
        (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0]) χ φ :=
  fun ⟨_, _, h⟩ => not_isYonedaEmbedding_empty h.isYonedaEmbedding

/-- Over the signs `{-1, 0, 1}` under multiplication the translations by `1` and by `-1` are two
identifications, and a Yoneda map for one is none for the other. -/
theorem exists_isYonedaMap_not_isYonedaMap :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (j : C ⟶ presheaves.{w} C)
      (χ χ' : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j))
      (φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)),
      (∀ n, Small.{w} (C.obj n)) ∧ IsYonedaEmbedding j ∧
        InfinityCat.IsEquivalenceOver (twistedDiagonal C)
          (classifiedFibration.proj (adjointFunctor j)) χ ∧
        InfinityCat.IsEquivalenceOver (twistedDiagonal C)
          (classifiedFibration.proj (adjointFunctor j)) χ' ∧
        IsYonedaMap j χ φ ∧ ¬ IsYonedaMap j χ' φ :=
  FurtherTheory.exists_isYonedaMap_not_isYonedaMap

/-- Translation by `0` there lies over the base and is no identification: it has an evaluation
at the identities and no Yoneda map. -/
theorem exists_forall_not_isYonedaMap :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (j : C ⟶ presheaves.{w} C)
      (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)),
      (∀ n, Small.{w} (C.obj n)) ∧ IsYonedaEmbedding j ∧
        χ ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal C ∧
        (∃ φ, IsYonedaEvaluation j χ φ) ∧ ∀ φ, ¬ IsYonedaMap j χ φ :=
  FurtherTheory.exists_forall_not_isYonedaMap

/-- A Yoneda embedding of a small infinity-category is one of it as a simplicial set. -/
theorem isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] {j : C ⟶ presheaves.{w} C} (h : IsYonedaEmbedding j) :
    IsSimplicialSetYonedaEmbedding j := by
  refine ⟨C, 𝟙 C, j, inferInstance, inferInstance, ?_, h, ?_⟩
  · exact MorphismProperty.llp_of_isIso _ _
  · rw [CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]
    rw [show j ≫ 𝟙 ((ihom C.op).obj kanComplexNerve.{w}) = j from Category.comp_id _]
    refine ⟨fst C Δ[1] ≫ j, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc], fun k => ?_⟩
    exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.id (j.app _ k))
      (InfinityCat.component_fst_comp j k).symm (InfinityCat.isInvertibleEdge_id _)

/-- For a small infinity-category the two notions of a Yoneda embedding agree. -/
theorem isSimplicialSetYonedaEmbedding_iff [Quasicategory C] [∀ n, Small.{w} (C.obj n)]
    {j : C ⟶ presheaves.{w} C} : IsSimplicialSetYonedaEmbedding j ↔ IsYonedaEmbedding j :=
  ⟨FurtherTheory.isYonedaEmbedding_of_isSimplicialSetYonedaEmbedding,
    isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding⟩

/-- The constant presheaf at the point is a Yoneda embedding of the point as a simplicial set. -/
theorem isSimplicialSetYonedaEmbedding_pointPresheaf :
    IsSimplicialSetYonedaEmbedding pointPresheaf.{w} :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 0
  isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding isYonedaEmbedding_pointPresheaf

/-- So are the representable presheaves of the interval. -/
theorem isSimplicialSetYonedaEmbedding_intervalPresheaf :
    IsSimplicialSetYonedaEmbedding intervalPresheaf.{w} :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 1
  isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding isYonedaEmbedding_intervalPresheaf

/-- A natural equivalence carries a Yoneda embedding of a simplicial set to one. -/
theorem isSimplicialSetYonedaEmbedding_iff_of_areNaturallyEquivalent {S : SSet.{w + 1}}
    {y y' : S ⟶ presheaves.{w} S} (h : InfinityCat.AreNaturallyEquivalent y y') :
    IsSimplicialSetYonedaEmbedding y ↔ IsSimplicialSetYonedaEmbedding y' := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  constructor
  · rintro ⟨C, f, j, hC, hsm, hf, hj, hy⟩
    exact ⟨C, f, j, hC, hsm, hf, hj, h.symm.trans hy⟩
  · rintro ⟨C, f, j, hC, hsm, hf, hj, hy⟩
    exact ⟨C, f, j, hC, hsm, hf, hj, h.trans hy⟩

/-- Only small simplicial sets have a Yoneda embedding. -/
theorem small_of_isSimplicialSetYonedaEmbedding {S : SSet.{w + 1}} {y : S ⟶ presheaves.{w} S}
    (h : IsSimplicialSetYonedaEmbedding y) (n : SimplexCategoryᵒᵖ) : Small.{w} (S.obj n) := by
  obtain ⟨C, f, -, -, hC, hf, -⟩ := h
  have := InfinityCat.RelativeLocalization.mono_of_innerAnodyne hf
  exact small_of_injective ((mono_iff_injective (f.app n)).1 inferInstance)

/-- A constant presheaf at a space without points is not a Yoneda embedding of the point. -/
theorem not_isSimplicialSetYonedaEmbedding_const_of_isEmpty (x : kanComplexNerve.{w} _⦋0⦌)
    (hx : IsEmpty (Edge kanComplexNerve.point x)) :
    ¬ IsSimplicialSetYonedaEmbedding (MonoidalClosed.curry (SSet.const x) :
      (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[0]) := fun h => by
  obtain ⟨e⟩ := (exists_pointedSpacesProjection_eq_iff _).1
    (FurtherTheory.exists_pointed_value_of_isSimplicialSetYonedaEmbedding h
      (stdSimplex.obj₀Equiv.symm 0))
  refine hx.false (e.ofEq rfl ?_)
  rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
  exact InfinityCat.MapSpace.const_app_vertex _ _

/-- For a Yoneda embedding of a simplicial set the value at `c` of the presheaf of `d` has a
point exactly when the homotopy category has a morphism from `c` to `d`. -/
theorem nonempty_value_iff_homotopyCategory {S : SSet.{w + 1}} {y : S ⟶ presheaves.{w} S}
    (h : IsSimplicialSetYonedaEmbedding y) (c d : S _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point
        ((adjointFunctor y).app (op ⦋0⦌) (opObjEquiv.symm c, d))) ↔
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj S) c ⟶
        Truncated.HomotopyCategory.mk d) :=
  FurtherTheory.nonempty_value_iff_of_isSimplicialSetYonedaEmbedding h c d

/-- On the horn `0 → 1 → 2`, which is no infinity-category, the value at `0` of the presheaf of
`2` has a point though no edge leads from `0` to `2`, and that at `2` of the presheaf of `0` has
none. -/
theorem value_horn {y : (Λ[2, 1] : SSet.{w + 1}) ⟶ presheaves.{w} Λ[2, 1]}
    (h : IsSimplicialSetYonedaEmbedding y) :
    Nonempty (Edge kanComplexNerve.point ((adjointFunctor y).app (op ⦋0⦌)
        (opObjEquiv.symm (horn.const 0 1 (0 : Fin 3) (op ⦋0⦌)),
          horn.const 0 1 (2 : Fin 3) (op ⦋0⦌)))) ∧
      IsEmpty (Edge (X := (Λ[2, 1] : SSet.{w + 1})) (horn.const 0 1 (0 : Fin 3) (op ⦋0⦌))
        (horn.const 0 1 (2 : Fin 3) (op ⦋0⦌))) ∧
      IsEmpty (Edge kanComplexNerve.point ((adjointFunctor y).app (op ⦋0⦌)
        (opObjEquiv.symm (horn.const 0 1 (2 : Fin 3) (op ⦋0⦌)),
          horn.const 0 1 (0 : Fin 3) (op ⦋0⦌)))) :=
  FurtherTheory.value_horn_of_isSimplicialSetYonedaEmbedding h

/-- The horn `0 → 1 → 2` has a Yoneda embedding and is no infinity-category: restrict the
representable presheaves of `{0 < 1 < 2}`. -/
theorem exists_isSimplicialSetYonedaEmbedding_horn :
    (∃ y : (Λ[2, 1] : SSet.{w + 1}) ⟶ presheaves.{w} Λ[2, 1],
      IsSimplicialSetYonedaEmbedding y) ∧ ¬ Quasicategory (Λ[2, 1] : SSet.{w + 1}) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 2
  let f : (Λ[2, 1] : SSet.{w + 1}) ⟶ Δ[2] := (horn 2 1).ι
  let y := f ≫ simplexPresheaf.{w} 2 ≫
    (MonoidalClosed.pre (opFunctor.map f)).app kanComplexNerve.{w}
  have hy : IsSimplicialSetYonedaEmbedding y := ⟨Δ[2], f, simplexPresheaf 2, inferInstance,
    inferInstance, innerAnodyneExtensions.horn_ι (by decide) (by decide),
    isYonedaEmbedding_simplexPresheaf 2,
    fst _ Δ[1] ≫ y, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc], fun k =>
      InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.id (y.app _ k))
        (InfinityCat.component_fst_comp y k).symm (InfinityCat.isInvertibleEdge_id _)⟩
  refine ⟨⟨y, hy⟩, fun _ => ?_⟩
  obtain ⟨m⟩ := (nonempty_value_iff_homotopyCategory hy _ _).1 (value_horn hy).1
  obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  exact (value_horn hy).2.1.false e

/-- The map with every value the point is not a Yoneda embedding of `{0 < 1}`: no inner anodyne
map joins `1` to `0`. -/
theorem not_isSimplicialSetYonedaEmbedding_const :
    ¬ IsSimplicialSetYonedaEmbedding (MonoidalClosed.curry (SSet.const kanComplexNerve.point) :
      (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1]) := by
  rintro ⟨X, f, j, hX, -, hf, hj, hy⟩
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 1
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let v (i : Fin 2) : (Δ[1] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  -- the value of the model at `(1, 0)` has a point
  let k : (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1] :=
    f ≫ j ≫ (MonoidalClosed.pre (opFunctor.map f)).app kanComplexNerve.{w}
  let ev := evalAt (K := (Δ[1] : SSet.{w + 1}).op) kanComplexNerve.{w} (opObjEquiv.symm (v 1))
  obtain ⟨a, ha⟩ := (hy.comp_right ev).exists_edge (v 0)
  have hc : (MonoidalClosed.curry (SSet.const kanComplexNerve.point) ≫ ev :
      (Δ[1] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}).app _ (v 0) = kanComplexNerve.point := by
    refine (adjointFunctor_app (MonoidalClosed.curry (SSet.const kanComplexNerve.point) :
      (Δ[1] : SSet.{w + 1}) ⟶ presheaves.{w} Δ[1]) (opObjEquiv.symm (v 1)) (v 0)).symm.trans ?_
    rw [adjointFunctor_eq, MonoidalClosed.uncurry_curry]
    exact InfinityCat.MapSpace.const_app_vertex _ _
  have hk : (k ≫ ev).app (op ⦋0⦌) (v 0) =
      (adjointFunctor j).app (op ⦋0⦌) (opObjEquiv.symm (f.app _ (v 1)), f.app _ (v 0)) := by
    refine (adjointFunctor_app k (opObjEquiv.symm (v 1)) (v 0)).symm.trans ?_
    rw [FurtherTheory.adjointFunctor_comp_restriction]
    rfl
  obtain ⟨e⟩ := (nonempty_value_iff hj (f.app _ (v 1)) (f.app _ (v 0))).1 ⟨a.ofEq hc hk⟩
  -- the interval is a retract of the model
  obtain ⟨r, hr⟩ : ∃ r : X ⟶ Δ[1], f ≫ r = 𝟙 _ := by
    have : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w + 1})) :=
      (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
    have : HasLiftingProperty f (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w + 1})) :=
      hf _ (mem_innerFibrations _)
    have sq : CommSq (𝟙 _) f (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{w + 1}))
        (stdSimplex.isTerminalObj₀.from X) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  have hrv : ∀ i, r.app _ (f.app _ (v i)) = v i := fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hr _) _
  let e' : Edge (v 1) (v 0) := (e.map r).ofEq (hrv 1) (hrv 0)
  have hm := (stdSimplex.objEquiv e'.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have h₀ := congrArg stdSimplex.obj₀Equiv e'.src_eq
  have h₁ := congrArg stdSimplex.obj₀Equiv e'.tgt_eq
  rw [Equiv.apply_symm_apply] at h₀ h₁
  change (stdSimplex.objEquiv e'.edge).toOrderHom 0 = 1 at h₀
  change (stdSimplex.objEquiv e'.edge).toOrderHom 1 = 0 at h₁
  rw [h₀, h₁] at hm
  exact absurd hm (by decide)

open FurtherTheory in
/-- On a nontrivial commutative group, as a category with one object, no constant map is a Yoneda
embedding: the group acts on the representable presheaf. -/
theorem not_isSimplicialSetYonedaEmbedding_const_group (G : Type w) [CommGroup G] [Nontrivial G]
    (P : (presheaves.{w} (MonoidTwistedArrows.C G)) _⦋0⦌) :
    ¬ IsSimplicialSetYonedaEmbedding
      (SSet.const P : MonoidTwistedArrows.C G ⟶ presheaves.{w} (MonoidTwistedArrows.C G)) :=
  fun h => by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let A := MonoidTwistedArrows.C G
  let x : A _⦋0⦌ := nerveEquiv.symm (MonoidTwistedArrows.Obj.star G)
  let c : A.op _⦋0⦌ := opObjEquiv.symm x
  obtain ⟨t, ht⟩ := exists_pointed_value_of_isSimplicialSetYonedaEmbedding h x
  obtain ⟨D, f, j, -, -, hf, ⟨-, χ, -, g, hg, -, -⟩, hy⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : D ⟶ A, f ≫ r = 𝟙 _ := by
    have : InnerFibration (stdSimplex.isTerminalObj₀.from A) :=
      (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
    have : HasLiftingProperty f (stdSimplex.isTerminalObj₀.from A) := hf _ (mem_innerFibrations _)
    have sq : CommSq (𝟙 _) f (stdSimplex.isTerminalObj₀.from A)
        (stdSimplex.isTerminalObj₀.from D) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  -- the constant map and the Yoneda embedding of the model have equivalent values at the object
  let T : A ⟶ D.op ⊗ D := lift (SSet.const c) (𝟙 A) ≫ (opFunctor.map f ⊗ₘ f)
  let v : kanComplexNerve.{w} _⦋0⦌ := (evalAt kanComplexNerve.{w} c).app _ P
  have hv := hy.comp_right (evalAt kanComplexNerve.{w} c)
  rw [comp_evalAt (f ≫ _), adjointFunctor_comp_restriction, ← Category.assoc, SSet.const_comp] at hv
  obtain ⟨e, he⟩ : ∃ e : classifiedFibration (SSet.const v) ⟶
      classifiedFibration (T ≫ adjointFunctor j),
      e ≫ classifiedFibration.proj _ = classifiedFibration.proj _ :=
    (leftFibrations_pointedSpacesProjection.isCoCartesianFibration.exists_baseChange_transport hv
      (IsPullback.of_hasPullback _ _).flip (IsPullback.of_hasPullback _ _).flip).imp fun _ h => h.1
  obtain ⟨s, hs⟩ : ∃ s : A ⟶ classifiedFibration (SSet.const v),
      s ≫ classifiedFibration.proj _ = 𝟙 A :=
    ⟨pullback.lift (𝟙 A) (SSet.const t) (by
      rw [Category.id_comp, SSet.const_comp, ht, adjointFunctor_app, SSet.const_app_vertex]),
      pullback.lift_fst _ _ _⟩
  have hb : classifiedFibration.baseChange T (adjointFunctor j) ≫
      classifiedFibration.proj (adjointFunctor j) = classifiedFibration.proj _ ≫ T :=
    pullback.lift_fst _ _ _
  -- so the arrows out of the object have a section, on which the group acts trivially
  let S : A ⟶ edgewiseSubdivision.obj A :=
    s ≫ e ≫ classifiedFibration.baseChange T (adjointFunctor j) ≫ g ≫ edgewiseSubdivision.map r
  have hS : S ≫ twistedDiagonal A = lift (SSet.const c) (𝟙 A) := by
    simp only [S, Category.assoc]
    rw [edgewiseSubdivision_map_twistedDiagonal, reassoc_of% hg, reassoc_of% hb, reassoc_of% he,
      reassoc_of% hs, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      ← Functor.map_comp, hr, CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id,
      Category.comp_id]
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  let a₁ : A _⦋1⦌ := ComposableArrows.mk₁ (C := MonoidTwistedArrows.Obj G)
    (X₀ := MonoidTwistedArrows.Obj.star G) (X₁ := MonoidTwistedArrows.Obj.star G) a
  have hm (i : Fin 2) : MonoidTwistedArrows.middle (S.app _ a₁) i =
      MonoidTwistedArrows.middle (S.app _ x) 0 := by
    have := MonoidTwistedArrows.middle_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (S.app _ a₁) 0
    rw [← NatTrans.naturality_apply, Subsingleton.elim (A.map _ a₁) x] at this
    exact this.symm
  have key := MonoidTwistedArrows.mul_middle (S.app _ a₁) (Fin.zero_le 1) 1
  rw [hm, hm, one_mul, mul_eq_right, show (twistedDiagonal A).app _ (S.app _ a₁) =
    ((SSet.const c).app _ a₁, a₁) from
      ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋1⦌)) a₁] at key
  exact ha ((mul_one a).symm.trans key)

open FurtherTheory in
/-- A map that agrees with a Yoneda embedding on objects need not be one: on the group with two
elements, as a category with one object, the constant map at the representable presheaf is none. -/
theorem exists_eq_on_objects_not_isYonedaEmbedding :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (j j' : C ⟶ presheaves.{w} C),
      (∀ n, Small.{w} (C.obj n)) ∧ IsYonedaEmbedding j ∧ IsSimplicialSetYonedaEmbedding j ∧
        (∀ x, j'.app (op ⦋0⦌) x = j.app (op ⦋0⦌) x) ∧
          ¬ IsYonedaEmbedding j' ∧ ¬ IsSimplicialSetYonedaEmbedding j' := by
  let G := ULift.{w} (Multiplicative (ZMod 2))
  let j := MonoidTwistedArrows.yoneda G
  have : ∀ n, Small.{w} ((MonoidTwistedArrows.C G).obj n) := MonoidTwistedArrows.small_obj
  have hj : IsYonedaEmbedding j := MonoidTwistedArrows.isYonedaEmbedding_yoneda G
  have hj' := not_isSimplicialSetYonedaEmbedding_const_group G
    (j.app _ (nerveEquiv.symm (MonoidTwistedArrows.Obj.star G)))
  exact ⟨MonoidTwistedArrows.C G, inferInstance, j, _, this, hj,
    isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding hj, fun x =>
      (SSet.const_app_vertex _ _).trans (congrArg (j.app (op ⦋0⦌)) (Subsingleton.elim _ _)),
    fun h => hj' (isSimplicialSetYonedaEmbedding_of_isYonedaEmbedding h), hj'⟩

end

end YonedaSanity

end InfinityFoundations
