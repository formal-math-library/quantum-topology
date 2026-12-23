import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.QCohTwoSheaves
import Canon.Lemmas.Export.Higher.RelativeNerveExamples
import Canon.Lemmas.FurtherTheory.RestrictionOnPointCurve
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.RelativeNerveConeValue
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.RelativeNerveMappingSimplex
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre
import Canon.Lemmas.InfinityCat.RelativeNerveReindex
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.PointSheaves
import Canon.Lemmas.LanglandsStatement.RationalTuples
import Canon.Lemmas.LanglandsStatement.SpreadExamples
import Canon.Lemmas.LanglandsStatement.SpreadOfPoint
import Canon.Lemmas.LanglandsStatement.TrivialSystemsApart
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Lemmas.SatakeTheory.Tori.Characters.RestrictedValues

/-!
# Tests of the families of restrictions

* the base is the nerve of the opposite category (`nonempty_iso_nerve_opposite`), so it has an edge
  from `a` to `b` exactly if a surjection goes from the set of `b` to that of `a`: there is one from
  a singleton to a pair and none back (`isEmpty_edge_pair_to_single`); the colimit over it of the
  powers `M ^ I` of a set is the set of non-empty finite subsets (`existsUnique_ran`);
* a vertex of the family of `D` is a finite set `I` with a vertex of `D I`, and an edge from
  `(J, y)` to `(I, x)` gives a surjection `f : I → J` and an edge from `y` to the restriction of
  `x` along `f` in `D J` (`exists_edge_of_edge`), and conversely (`exists_isEdge_iff_exists`); the
  family of the point is the base;
* the fibre over `I` is `D I` (`nonempty_fibre_iso`), the edges over `φ : I ⟶ J` are exactly the
  edges to the restriction (`exists_edge_iff`), so there may be two although the value at `I` is a
  point (`exists_two_edges_over`); the edge from a restriction is cartesian
  (`exists_cartesian_restriction_edge`), as are exactly the edges that come from invertible ones
  (`isCartesianEdge_iff`); the family is a Cartesian fibration (`isCartesianFibration_proj`), and a
  right fibration for diagrams of Kan complexes (`isRightFibration_proj`);
* over any index category the family gives the relative nerve back
  (`nonempty_op_iso_relativeNerve`), that of a restricted diagram is the base change
  (`exists_isPullback`), and the mapping simplex maps to it, bijectively over each object
  (`exists_map_mappingSimplex`);
* maps of diagrams and cones act on the fibres by their components;
* for `W` without points the values have at most one vertex; for `X = Spec k` and `W` the point
  they have two; for `W` the point the first diagram is that of the sheaves on the `(X^I)_dR`
  (`nonempty_iso_tuples_of_point`), as is the second, so that both are the D-modules on the powers
  `X^I` with their restrictions to diagonals (`nonempty_iso_powers_of_point`);
* on `Spec k` both diagrams are constant, with the sheaves on `W` as value
  (`exists_value_trivialCurve`);
* evaluation of local systems at the tuples is a map from the first diagram to the second
  (`evaluation_restriction`);
* for one label the first diagram has the sheaves on `W × X_dR` (`exists_isEquivalence_oneLabel`);
  its fibre over distinct points has those on the power of `W`
  (`exists_isEquivalence_distinctFibre`), so for `W = pt/G` and one point the representations of `G`
  (`isEquivalence_representations`);
  restriction moves the value at an entry to its image (`atEntry_restriction`);
* the external products of 4.2.3 exist and are kept by restriction
  (`IsExternalProduct.restriction`);
* the second diagram restricts to the sheaves on the local systems at each tuple of rational points
  (`forgetTuple_toTuple`, `restriction_toTuple`), and restriction acts on the tuples alone
  (`components_restriction`);
* the D-modules on the plane are not determined by their restrictions to the diagonal
  (`exists_not_injective_restriction`), and labels with the same point have neither independent
  values (`exists_injective_values`) nor independent local systems (`exists_injective_systems`).
-/

namespace LanglandsStatement.RestrictionFamilySanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet
open AlgebraicGeometry.BeilinsonDrinfeld SatakeTheory.Tori

noncomputable section

/-- The base is the nerve of the opposite of the category of non-empty finite sets and
surjections. -/
theorem nonempty_iso_nerve_opposite :
    Nonempty (surjectionBase.{u} ≅ nerve SurjectionIndex.{u}ᵒᵖ) :=
  ⟨(nerveOppositeIso SurjectionIndex.{u}).symm⟩

/-- The object of a vertex of the base. -/
abbrev baseObj (v : surjectionBase.{u} _⦋0⦌) : SurjectionIndex.{u} :=
  (v : ComposableArrows SurjectionIndex.{u} 0).obj 0

/-- Edges of the base are surjections in the opposite direction. -/
theorem nonempty_edge_iff (I J : SurjectionIndex.{u}) :
    (∃ s : surjectionBase.{u} _⦋1⦌, baseObj (surjectionBase.δ 1 s) = J ∧
      baseObj (surjectionBase.δ 0 s) = I) ↔
      ∃ φ : (ULift.down I).carrier → (ULift.down J).carrier, Function.Surjective φ := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    let c : ComposableArrows SurjectionIndex.{u} 1 := opObjEquiv s
    exact ⟨_, (ULift.down (c.map' 0 1)).surjective⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨opObjEquiv.symm (ComposableArrows.mk₁ (X₀ := I) (X₁ := J)
      (ULift.up ⟨φ, hφ⟩ : I ⟶ J)), rfl, rfl⟩

/-- A set with one element. -/
abbrev single : SurjectionIndex.{0} := ULift.up ⟨Fin 1⟩

/-- A set with two elements. -/
abbrev pair : SurjectionIndex.{0} := ULift.up ⟨Fin 2⟩

/-- The base goes from a singleton to a pair. -/
theorem exists_edge_single_to_pair :
    ∃ s : surjectionBase.{0} _⦋1⦌, baseObj (surjectionBase.δ 1 s) = single ∧
      baseObj (surjectionBase.δ 0 s) = pair :=
  (nonempty_edge_iff pair single).2
    ⟨fun _ => (0 : Fin 1), fun _ => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩⟩

/-- It does not go back. -/
theorem isEmpty_edge_pair_to_single :
    ¬ ∃ s : surjectionBase.{0} _⦋1⦌, baseObj (surjectionBase.δ 1 s) = pair ∧
      baseObj (surjectionBase.δ 0 s) = single := fun h => by
  obtain ⟨φ, hφ⟩ := (nonempty_edge_iff single pair).1 h
  obtain ⟨a, ha⟩ := hφ (0 : Fin 2)
  obtain ⟨b, hb⟩ := hφ (1 : Fin 2)
  exact absurd (ha.symm.trans ((congrArg φ (Subsingleton.elim (α := Fin 1) a b)).trans hb))
    (show (0 : Fin 2) ≠ 1 by decide)

/-- The base has two vertices with an edge one way and none the other way. -/
theorem exists_vertices_one_way :
    ∃ a b : surjectionBase.{0} _⦋0⦌,
      (∃ s : surjectionBase.{0} _⦋1⦌, surjectionBase.δ 1 s = a ∧ surjectionBase.δ 0 s = b) ∧
      ¬ ∃ s : surjectionBase.{0} _⦋1⦌, surjectionBase.δ 1 s = b ∧ surjectionBase.δ 0 s = a := by
  obtain ⟨s, h₁, h₀⟩ := exists_edge_single_to_pair
  refine ⟨_, _, ⟨s, rfl, rfl⟩, ?_⟩
  rintro ⟨t, g₁, g₀⟩
  exact isEmpty_edge_pair_to_single
    ⟨t, (congrArg baseObj g₁).trans h₀, (congrArg baseObj g₀).trans h₁⟩

/-- The surjection of an edge of the base, from the set at its end to that at its start. -/
abbrev edgeMap (s : surjectionBase.{u} _⦋1⦌) :
    (ULift.down (baseObj (surjectionBase.δ 0 s))).carrier →
      (ULift.down (baseObj (surjectionBase.δ 1 s))).carrier :=
  (ULift.down ((opObjEquiv s : ComposableArrows SurjectionIndex.{u} 1).map' 0 1)).toFun

/-- **The Ran space of a set**: the colimit over the base of the powers `M ^ I`, with the diagonals
of surjections, is the set of the non-empty finite subsets of `M`. -/
theorem existsUnique_ran {M : Type u} {N : Type*}
    (f : ∀ a : surjectionBase.{u} _⦋0⦌, ((ULift.down (baseObj a)).carrier → M) → N)
    (hf : ∀ (s : surjectionBase.{u} _⦋1⦌) x, f (surjectionBase.δ 0 s) (x ∘ edgeMap s) =
      f (surjectionBase.δ 1 s) x) :
    ∃! g : {A : Set M // A.Finite ∧ A.Nonempty} → N,
      ∀ a (x : (ULift.down (baseObj a)).carrier → M)
        (h : (Set.range x).Finite ∧ (Set.range x).Nonempty), g ⟨Set.range x, h⟩ = f a x := by
  let v (A : {A : Set M // A.Finite ∧ A.Nonempty}) : surjectionBase.{u} _⦋0⦌ :=
    opObjEquiv.symm (ComposableArrows.mk₀ (ULift.up
      (@FiniteSurjections.mk A.1 A.2.1 A.2.2.to_subtype)))
  have key {a b : surjectionBase.{u} _⦋0⦌} (h : a = b) {x y} (hxy : HEq x y) : f a x = f b y := by
    subst h hxy
    rfl
  refine ⟨fun A => f (v A) Subtype.val, fun a x h => ?_, fun g hg => funext fun A => ?_⟩
  · obtain ⟨I, rfl⟩ : ∃ I, a = opObjEquiv.symm (ComposableArrows.mk₀ I) :=
      ⟨baseObj a, ComposableArrows.ext₀ rfl⟩
    let φ : I ⟶ baseObj (v ⟨Set.range x, h⟩) :=
      ULift.up ⟨Set.rangeFactorization x, Set.rangeFactorization_surjective⟩
    let s : surjectionBase.{u} _⦋1⦌ := opObjEquiv.symm (ComposableArrows.mk₁ φ)
    have h₁ : v ⟨Set.range x, h⟩ = surjectionBase.δ 1 s := ComposableArrows.ext₀ rfl
    have h₀ : surjectionBase.δ 0 s = opObjEquiv.symm (ComposableArrows.mk₀ I) :=
      ComposableArrows.ext₀ rfl
    exact (key h₁ HEq.rfl).trans ((hf s Subtype.val).symm.trans (key h₀ HEq.rfl))
  · have h : Set.range (Subtype.val : A.1 → M) = A.1 := Subtype.range_coe
    exact (congrArg g (Subtype.ext h.symm)).trans (hg (v A) Subtype.val (h.symm ▸ A.2))

variable (D : SurjectionIndex.{u} ⥤ SSet.{u + 1})

/-- A vertex of the family as a set with a vertex of the value there. -/
abbrev vertexValue (v : (restrictionFamily D) _⦋0⦌) :
    Σ I : SurjectionIndex.{u}, (D.obj I) _⦋0⦌ :=
  let s : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋0⦌ := opObjEquiv v
  ⟨s.chain.obj 0, opObjEquiv (s.family ⦋0⦌ (𝟙 _))⟩

/-- Vertices of the family are such pairs. -/
theorem bijective_vertexValue : Function.Bijective (vertexValue D) :=
  Export.relativeNerve.vertices_bijective (F := D ⋙ opFunctor)

/-- The projection takes such a pair to its set. -/
theorem proj_vertexValue (v : (restrictionFamily D) _⦋0⦌) :
    baseObj ((restrictionFamily.proj D).app _ v) = (vertexValue D v).1 :=
  rfl

/-- An edge from `(J, y)` to `(I, x)` is a surjection `I → J` with an edge from `y` to the
restriction of `x`. -/
theorem exists_edge_of_edge (s : (restrictionFamily D) _⦋1⦌) :
    ∃ (f : (vertexValue D ((restrictionFamily D).δ 0 s)).1 ⟶
        (vertexValue D ((restrictionFamily D).δ 1 s)).1)
      (e : (D.obj (vertexValue D ((restrictionFamily D).δ 1 s)).1) _⦋1⦌),
      (D.obj _).δ 1 e = (vertexValue D ((restrictionFamily D).δ 1 s)).2 ∧
      (D.obj _).δ 0 e = (D.map f).app _ (vertexValue D ((restrictionFamily D).δ 0 s)).2 := by
  let c : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋1⦌ := opObjEquiv s
  have h₁ : (restrictionFamily D).δ 1 s =
      opObjEquiv.symm ((Export.relativeNerve (D ⋙ opFunctor)).δ 0 c) :=
    (op_δ _ 1 s).trans (congrArg opObjEquiv.symm (congrArg
      (fun i : Fin 2 => (Export.relativeNerve (D ⋙ opFunctor)).δ i c)
        (show Fin.rev 1 = 0 by decide)))
  have h₀ : (restrictionFamily D).δ 0 s =
      opObjEquiv.symm ((Export.relativeNerve (D ⋙ opFunctor)).δ 1 c) :=
    (op_δ _ 0 s).trans (congrArg opObjEquiv.symm (congrArg
      (fun i : Fin 2 => (Export.relativeNerve (D ⋙ opFunctor)).δ i c)
        (show Fin.rev 0 = 1 by decide)))
  rw [h₁, h₀]
  let e : (D.obj (c.chain.obj 1)) _⦋1⦌ := opObjEquiv (c.family ⦋1⦌ (𝟙 _))
  have hflip : ∀ i : Fin 2, (D.obj (c.chain.obj 1)).δ i.rev e =
      opObjEquiv ((D.obj (c.chain.obj 1)).op.δ i (c.family ⦋1⦌ (𝟙 _))) := fun i =>
    (congrArg opObjEquiv (op_δ _ i (c.family ⦋1⦌ (𝟙 _)))).symm
  refine ⟨c.chain.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)), e, ?_, ?_⟩
  · refine (hflip 0).trans ?_
    refine (congrArg opObjEquiv (c.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) (𝟙 _))).symm.trans ?_
    exact congrArg opObjEquiv (eq_of_heq (Export.RelativeNerveSimplex.map_app_heq c.chain
      (F := D ⋙ opFunctor) _ rfl _))
  · exact (hflip 1).trans (congrArg opObjEquiv (Export.relativeNerve.edge_source c)).symm

/-- The fibre over a finite set is the value of the diagram there. -/
theorem nonempty_fibre_iso (I : SurjectionIndex.{u}) :
    Nonempty (D.obj I ≅
      (fibre (restrictionFamily.proj D) (ComposableArrows.mk₀ I) : SSet.{u + 1})) :=
  ⟨opFibreIso D I⟩

/-- The inclusion of a value into the family. -/
abbrev fibreInclusion (I : SurjectionIndex.{u}) : D.obj I ⟶ restrictionFamily D :=
  opValueIncl D I

/-- The inclusion of a value lies over the finite set. -/
theorem fibreInclusion_proj (I : SurjectionIndex.{u}) :
    fibreInclusion D I ≫ restrictionFamily.proj D =
      SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ I)) :=
  opValueIncl_proj D I

/-- The inclusion of a value is injective. -/
theorem fibreInclusion_injective (I : SurjectionIndex.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((fibreInclusion D I).app n) := fun _ _ h =>
  ((opFibreIso D I).app n).toEquiv.injective (Subtype.ext h)

/-- The edges over `φ : I ⟶ J` from `y` over `J` to `x` over `I` come from, and give, edges from
`y` to the restriction of `x`. -/
theorem exists_edge_iff {I J : SurjectionIndex.{u}} (φ : I ⟶ J) (x : (D.obj I) _⦋0⦌)
    (y : (D.obj J) _⦋0⦌) :
    (∃ e : (restrictionFamily D) _⦋1⦌,
      (restrictionFamily D).δ 1 e = (fibreInclusion D J).app _ y ∧
      (restrictionFamily D).δ 0 e = (fibreInclusion D I).app _ x ∧
      (restrictionFamily.proj D).app _ e = opObjEquiv.symm (ComposableArrows.mk₁ φ)) ↔
    ∃ e : (D.obj J) _⦋1⦌, (D.obj J).δ 1 e = y ∧ (D.obj J).δ 0 e = (D.map φ).app _ x :=
  exists_edge_opValueIncl_iff D φ x y

/-- The edge `e` goes from `a` to `b`. -/
def IsEdge {S : SSet.{u + 1}} (e : S _⦋1⦌) (a b : S _⦋0⦌) : Prop :=
  S.δ 1 e = a ∧ S.δ 0 e = b

/-- The edges over `φ : I ⟶ J` from `y` over `J` to `x` over `I` are the edges from `y` to the
restriction of `x`. -/
theorem exists_isEdge_iff {I J : SurjectionIndex.{u}} (φ : I ⟶ J) (x : (D.obj I) _⦋0⦌)
    (y : (D.obj J) _⦋0⦌) :
    (∃ e, IsEdge e ((fibreInclusion D J).app _ y) ((fibreInclusion D I).app _ x) ∧
      (restrictionFamily.proj D).app _ e = opObjEquiv.symm (ComposableArrows.mk₁ φ)) ↔
      ∃ e, IsEdge e y ((D.map φ).app _ x) := by
  simpa only [IsEdge, and_assoc] using exists_edge_iff D φ x y

/-- There is an edge from `y` over `J` to `x` over `I` exactly if there is a surjection `I → J` with
an edge from `y` to the restriction of `x`. -/
theorem exists_isEdge_iff_exists {I J : SurjectionIndex.{u}} (x : (D.obj I) _⦋0⦌)
    (y : (D.obj J) _⦋0⦌) :
    (∃ e, IsEdge e ((fibreInclusion D J).app _ y) ((fibreInclusion D I).app _ x)) ↔
      ∃ (φ : I ⟶ J) (e : _), IsEdge e y ((D.map φ).app _ x) := by
  refine ⟨fun ⟨s, h⟩ => ?_, fun ⟨φ, h⟩ => ((exists_isEdge_iff D φ x y).2 h).imp fun _ h => h.1⟩
  obtain ⟨A, B, φ, hφ⟩ := ComposableArrows.mk₁_surjective
    (opObjEquiv ((restrictionFamily.proj D).app _ s) : ComposableArrows SurjectionIndex.{u} 1)
  have hv {i : Fin 2} {K : SurjectionIndex.{u}} {z : (D.obj K) _⦋0⦌}
      (hz : (restrictionFamily D).δ i s = (fibreInclusion D K).app _ z) :
      baseObj (surjectionBase.δ i ((restrictionFamily.proj D).app _ s)) = K := by
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibreInclusion_proj D K) (op ⦋0⦌)) z
    have h₃ := ConcreteCategory.congr_hom
      ((restrictionFamily.proj D).naturality (SimplexCategory.δ i).op) s
    exact congrArg baseObj
      (h₃.symm.trans ((congrArg ((restrictionFamily.proj D).app (op ⦋0⦌)) hz).trans h₂))
  have h₁ := hv h.1
  have h₀ := hv h.2
  rw [← opObjEquiv.symm_apply_apply ((restrictionFamily.proj D).app _ s), hφ] at h₁ h₀
  obtain rfl : B = J := h₁
  obtain rfl : A = I := h₀
  exact ⟨φ, (exists_isEdge_iff D φ x y).1 ⟨s, h, (Equiv.eq_symm_apply _).2 hφ⟩⟩

/-- Every vertex over a finite set has an edge from its restriction, over the surjection. -/
theorem exists_restriction_edge {I J : SurjectionIndex.{u}} (φ : I ⟶ J) (x : (D.obj I) _⦋0⦌) :
    ∃ e : (restrictionFamily D) _⦋1⦌,
      (restrictionFamily D).δ 1 e = (fibreInclusion D J).app _ ((D.map φ).app _ x) ∧
      (restrictionFamily D).δ 0 e = (fibreInclusion D I).app _ x ∧
      (restrictionFamily.proj D).app _ e = opObjEquiv.symm (ComposableArrows.mk₁ φ) :=
  (exists_edge_iff D φ x _).2 ⟨(D.obj J).σ 0 ((D.map φ).app _ x),
    SSet.δ_comp_σ_succ_apply (0 : Fin 1) _, SSet.δ_comp_σ_self_apply (0 : Fin 1) _⟩

/-- The truth values that are true if the finite set has more than one element: both at a singleton,
one elsewhere. -/
def truthValues : SurjectionIndex.{u} ⥤ SSet.{u + 1} where
  obj I := nerve (ULift.{u + 1} {p : Prop // Nontrivial (ULift.down I).carrier → p})
  map f := nerveMap (Monotone.functor (f := fun p => ⟨⟨p.down.1, fun h =>
    p.down.2 (ULift.down f).surjective.nontrivial⟩⟩) fun _ _ h => h)

/-- **The edges over a surjection are not those of the value at its source**: there the value may be
a point, and yet there are two edges over the surjection. -/
theorem exists_two_edges_over :
    ∃ (D : SurjectionIndex.{u} ⥤ SSet.{u + 1}) (I J : SurjectionIndex.{u}) (φ : I ⟶ J),
      (∀ n, Subsingleton ((D.obj I).obj n)) ∧ ∃ e e' : (restrictionFamily D) _⦋1⦌, e ≠ e' ∧
        (restrictionFamily.proj D).app _ e = opObjEquiv.symm (ComposableArrows.mk₁ φ) ∧
        (restrictionFamily.proj D).app _ e' = opObjEquiv.symm (ComposableArrows.mk₁ φ) := by
  let I : SurjectionIndex.{u} := ⟨⟨ULift (Fin 2)⟩⟩
  let J : SurjectionIndex.{u} := ⟨⟨PUnit⟩⟩
  let φ : I ⟶ J := ⟨⟨fun _ => ⟨⟩, fun _ => ⟨⟨0⟩, rfl⟩⟩⟩
  have hJ : ¬ Nontrivial (ULift.down J).carrier := fun h => not_nontrivial PUnit h
  let x : (truthValues.{u}.obj I) _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨True, fun _ => trivial⟩⟩
  let y (p : Prop) : (truthValues.{u}.obj J) _⦋0⦌ :=
    ComposableArrows.mk₀ ⟨⟨p, fun h => (hJ h).elim⟩⟩
  have hy (p : Prop) := (exists_edge_iff truthValues φ x (y p)).2
    ⟨ComposableArrows.mk₁ (homOfLE fun _ => trivial), ComposableArrows.ext₀ rfl,
      ComposableArrows.ext₀ (ULift.ext _ _ (Subtype.ext rfl))⟩
  obtain ⟨e, he, -, hp⟩ := hy True
  obtain ⟨e', he', -, hp'⟩ := hy False
  refine ⟨truthValues, I, J, φ, fun n => ⟨fun a b => ?_⟩, e, e', fun h => ?_, hp, hp'⟩
  · have h (p : ULift.{u + 1} {p : Prop // Nontrivial (ULift.down I).carrier → p}) :
        p = ⟨⟨True, fun _ => trivial⟩⟩ :=
      ULift.ext _ _ (Subtype.ext
        (eq_true (p.down.2 (inferInstanceAs (Nontrivial (ULift (Fin 2)))))))
    exact CategoryTheory.Functor.ext (F := (a : ComposableArrows _ _))
      (fun i => (h _).trans (h _).symm) fun _ _ _ => Subsingleton.elim _ _
  · exact cast (congrArg (fun s : (truthValues.{u}.obj J) _⦋0⦌ =>
      ((s : ComposableArrows _ 0).obj 0).down.1) (fibreInclusion_injective truthValues J _
        (he.symm.trans ((congrArg _ h).trans he')))) trivial

/-- For a diagram of quasicategories the edge from a restriction is cartesian. -/
theorem exists_cartesian_restriction_edge (hD : ∀ I, Quasicategory (D.obj I))
    {I J : SurjectionIndex.{u}} (φ : I ⟶ J) (x : (D.obj I) _⦋0⦌) :
    ∃ e : (restrictionFamily D) _⦋1⦌,
      (restrictionFamily D).δ 1 e = (fibreInclusion D J).app _ ((D.map φ).app _ x) ∧
      (restrictionFamily D).δ 0 e = (fibreInclusion D I).app _ x ∧
      (restrictionFamily.proj D).app _ e = opObjEquiv.symm (ComposableArrows.mk₁ φ) ∧
      SSet.IsCartesianEdge (restrictionFamily.proj D) e := by
  have hD' : ∀ I, Quasicategory ((D ⋙ opFunctor).obj I) := fun I =>
    have := hD I
    SSet.JoyalHorn.quasicategory_op
  let b := ((D ⋙ opFunctor).map φ).app _ (opObjEquiv.symm x)
  have he : ((D ⋙ opFunctor).obj J).δ 1 (((D ⋙ opFunctor).obj J).σ 0 b) = b :=
    SSet.δ_comp_σ_succ_apply (0 : Fin 1) _
  obtain ⟨h₁, h₀⟩ := δ_nerveEdge (F := D ⋙ opFunctor) φ (opObjEquiv.symm x) _ he
  refine ⟨opObjEquiv.symm (nerveEdge (F := D ⋙ opFunctor) φ (opObjEquiv.symm x) _ he),
    ?_, ?_, rfl, InfinityCat.isCartesianEdge_op_of_isCoCartesianEdge
      (Monadicity.isCoCartesianEdge_proj hD' _ ⟨(Edge.InvStruct.invStructId b).ofEq ?_⟩)⟩
  · exact (op_δ _ 1 _).trans (congrArg opObjEquiv.symm (h₀.trans (congrArg _
      (SSet.δ_comp_σ_self_apply (0 : Fin 1) b))))
  · exact (op_δ _ 0 _).trans (congrArg opObjEquiv.symm h₁)
  · refine (eq_of_heq ((Monadicity.map_eqToHom_heq (D ⋙ opFunctor) _ _).trans
      (heq_of_eq ?_))).symm
    exact ((D ⋙ opFunctor).obj J).map_id_apply _ _

/-- For a diagram of quasicategories the family is a Cartesian fibration. -/
theorem isCartesianFibration_proj (hD : ∀ I, Quasicategory (D.obj I)) :
    InfinityCat.IsCartesianFibration (restrictionFamily.proj D) := by
  have hD' : ∀ I, Quasicategory ((D ⋙ opFunctor).obj I) := fun I =>
    have := hD I
    SSet.JoyalHorn.quasicategory_op
  let r := Export.relativeNerve.proj (D ⋙ opFunctor)
  have hr : IsCoCartesianFibration (r ≫ 𝟙 _) := Monadicity.isCoCartesianFibration_proj_comp hD' _
  rw [Category.comp_id] at hr
  have := hr.1
  have := SSet.JoyalHorn.innerFibration_op (F := r)
  change InfinityCat.IsCartesianFibration (opFunctor.map r)
  exact isCartesianFibration_of_isCoCartesianFibration_op (hr.of_isPullback
    (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality _).symm⟩))

/-- The set at which the surjection below an edge of the family ends. -/
abbrev lastSet (s : (restrictionFamily D) _⦋1⦌) : SurjectionIndex.{u} :=
  (opObjEquiv s : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋1⦌).chain.obj 1

/-- An edge of the family as an edge of a value, to the restriction of its target. -/
abbrev valueEdge (s : (restrictionFamily D) _⦋1⦌) : (D.obj (lastSet D s)) _⦋1⦌ :=
  opObjEquiv ((opObjEquiv s : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋1⦌).family ⦋1⦌ (𝟙 _))

/-- **An edge is cartesian exactly if the edge to the restriction of its target is invertible.** -/
theorem isCartesianEdge_iff (hD : ∀ I, Quasicategory (D.obj I)) (s : (restrictionFamily D) _⦋1⦌) :
    SSet.IsCartesianEdge (restrictionFamily.proj D) s ↔
      (D.obj (lastSet D s)).IsInvertibleEdge (valueEdge D s) := by
  have hD' : ∀ I, Quasicategory ((D ⋙ opFunctor).obj I) := fun I =>
    have := hD I
    SSet.JoyalHorn.quasicategory_op
  have := hD (lastSet D s)
  have : Quasicategory (D.obj (lastSet D s)).op := SSet.JoyalHorn.quasicategory_op
  let c : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋1⦌ := opObjEquiv s
  have hop : (D.obj (lastSet D s)).op.IsInvertibleEdge (Monadicity.lastValue c rfl) ↔
      (D.obj (lastSet D s)).IsInvertibleEdge (valueEdge D s) := by
    rw [Monadicity.lastValue_rfl]
    exact (isInvertibleEdge_iff_edge (opEdge (Edge.mk' (valueEdge D s)))).symm.trans
      ((isInvertibleEdge_opEdge_iff _).trans (isInvertibleEdge_iff_edge (Edge.mk' (valueEdge D s))))
  rw [← hop]
  exact ⟨fun h => Monadicity.isInvertibleEdge_lastValue hD'
    (isCoCartesianEdge_of_op_op (isCoCartesianEdge_op_of_isCartesianEdge h)) rfl,
      fun h => isCartesianEdge_op_of_isCoCartesianEdge (Monadicity.isCoCartesianEdge_proj hD' c h)⟩

/-- For a diagram of Kan complexes the family is a right fibration. -/
theorem isRightFibration_proj (hD : ∀ I, KanComplex (D.obj I)) :
    InfinityCat.IsRightFibration (restrictionFamily.proj D) :=
  isRightFibration_op (Monadicity.leftFibrations_proj (D ⋙ opFunctor) fun I =>
    have := hD I
    kanComplex_op)

/-- The family of a restricted diagram is the base change of that of the diagram. -/
theorem exists_isPullback {I J : Type u} [SmallCategory I] [SmallCategory J] (F : I ⥤ J)
    (D : J ⥤ SSet.{u}) :
    ∃ r : restrictionFamily (F ⋙ D) ⟶ restrictionFamily D,
      IsPullback r (restrictionFamily.proj (F ⋙ D)) (restrictionFamily.proj D)
        (opFunctor.map (nerveMap F)) :=
  have := SSet.opFunctor_isEquivalence.{u}
  ⟨_, (RelativeNerve.isPullback_reindex F (D ⋙ opFunctor)).map opFunctor⟩

/-- Over any index category the family gives the relative nerve back, by taking opposites. -/
theorem nonempty_op_iso_relativeNerve {I : Type u} [SmallCategory I] (D : I ⥤ SSet.{u}) :
    Nonempty ((restrictionFamily (D ⋙ opFunctor)).op ≅ Export.relativeNerve D) := by
  let α : (D ⋙ opFunctor) ⋙ opFunctor ≅ D :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D opFunctorCompOpFunctorIso ≪≫
      Functor.rightUnitor D
  refine ⟨opFunctorCompOpFunctorIso.app (Export.relativeNerve ((D ⋙ opFunctor) ⋙ opFunctor)) ≪≫
    { hom := Monadicity.nerveMapNat α.hom
      inv := Monadicity.nerveMapNat α.inv
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩
  · ext n s
    refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom_inv_id_app _) (op k)) _
  · ext n s
    refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.inv_hom_id_app _) (op k)) _

/-- **The mapping simplex** of the diagram of opposites, whose simplices are chains with a simplex
at their first object, maps to the family over the base, bijectively over each object. -/
theorem exists_map_mappingSimplex {I : Type u} [SmallCategory I] (D : I ⥤ SSet.{u}) :
    ∃ m : (firstVertexSimplex (D ⋙ opFunctor)).op ⟶ restrictionFamily D,
      m ≫ restrictionFamily.proj D = opFunctor.map (firstVertexSimplex.base (D ⋙ opFunctor)) ∧
      ∀ (i : I) (n : SimplexCategoryᵒᵖ), Set.BijOn (m.app n)
        {x | (firstVertexSimplex.base (D ⋙ opFunctor)).app n (opObjEquiv x) =
          (Functor.const _).obj i}
        {s | opObjEquiv ((restrictionFamily.proj D).app n s) = (Functor.const _).obj i} :=
  ⟨opFunctor.map (firstVertexSimplex.toRelativeNerve (D ⋙ opFunctor)), rfl,
    firstVertexSimplex.bijOn_toRelativeNerve (D ⋙ opFunctor)⟩

/-- The family of points is the base. -/
theorem proj_bijective_point (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((restrictionFamily.proj ((Functor.const SurjectionIndex.{u}).obj
      (Δ[0] : SSet.{u + 1}))).app n) := by
  have : ∀ (I : SurjectionIndex.{u}) (k : SimplexCategoryᵒᵖ),
      Unique ((((Functor.const SurjectionIndex.{u}).obj (Δ[0] : SSet.{u + 1})) ⋙ opFunctor).obj I
        |>.obj k) := fun I k =>
    { default := opObjEquiv.symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      uniq := fun a => opObjEquiv.injective (SSet.stdSimplex.objEquiv.injective
        (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)) }
  exact Export.relativeNerve.proj_bijective_of_unique n

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))

/-- Pullback of single sheaves along an isomorphism, as an isomorphism. -/
def underlyingPullbackIso {Y Y' : Prestack k} (e : Y ≅ Y') :
    (Prestack.QCoh Y' : SSet.{u + 1}) ≅ Prestack.QCoh Y where
  hom := Prestack.underlyingPullback e.hom
  inv := Prestack.underlyingPullback e.inv
  hom_inv_id := by rw [← underlyingPullback_comp, e.inv_hom_id, underlyingPullback_id]
  inv_hom_id := by rw [← underlyingPullback_comp, e.hom_inv_id, underlyingPullback_id]

omit [Algebra ℚ k] in
/-- A map of prestacks which is an isomorphism on points is one. -/
theorem isIso_of_points {Y Y' : Prestack k} (f : Y ⟶ Y') (hf : IsIso (Prestack.Hom.points f)) :
    IsIso f := by
  have : IsIso f.hom := by
    have : IsIso ((Over.forget (animatedAlgebras k)).map f.hom) := hf
    exact isIso_of_reflects_iso f.hom (Over.forget (animatedAlgebras k))
  exact ⟨ObjectProperty.homMk (inv f.hom), ObjectProperty.hom_ext _ (IsIso.hom_inv_id f.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id f.hom)⟩

omit [Algebra ℚ k] in
/-- With values in the point the spread prestack is the prestack of tuples. -/
theorem isIso_spreadProj (ι : Type u) : IsIso (spreadProj X (Prestack.point k) ι) :=
  isIso_of_points _ (isIso_spreadProj_point X ι)

/-- The diagram of the sheaves on the powers `(X^I)_dR`. -/
def tupleSheaves : SurjectionIndex.{u} ⥤ SSet.{u + 1} where
  obj I := (Prestack.QCoh (tuplesDeRham X (ULift.down I).carrier) : SSet.{u + 1})
  map f := Prestack.underlyingPullback (tuplesDiagonal X (ULift.down f).toFun)
  map_id I := by
    rw [show (ULift.down (𝟙 I)).toFun = id from rfl, tuplesDiagonal_id, underlyingPullback_id]
  map_comp f g := by
    rw [show (ULift.down (f ≫ g)).toFun = (ULift.down g).toFun ∘ (ULift.down f).toFun from rfl,
      tuplesDiagonal_comp, underlyingPullback_comp]

/-- For `W` the point the first diagram is that of the sheaves on the powers. -/
theorem nonempty_iso_tuples_of_point :
    Nonempty (tupleSheaves X ≅ spreadSheaves X (Prestack.point k)) :=
  ⟨NatIso.ofComponents
    (fun I => have := isIso_spreadProj X (ULift.down I).carrier
      underlyingPullbackIso (asIso (spreadProj X (Prestack.point k) (ULift.down I).carrier)))
    (fun {I J} f => by
      change Prestack.underlyingPullback _ ≫ Prestack.underlyingPullback _ =
        Prestack.underlyingPullback _ ≫ Prestack.underlyingPullback _
      rw [← underlyingPullback_comp, ← underlyingPullback_comp]
      exact congrArg Prestack.underlyingPullback
        (spreadDiagonal_spreadProj X (Prestack.point k) _).symm)⟩

section Values

/-- For `W` without points the values have at most one vertex. -/
theorem subsingleton_values_of_isEmpty (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    (hW : ∀ d, IsEmpty (W.points.obj d)) (I : SurjectionIndex.{u}) :
    Subsingleton (((spreadSheaves X W).obj I) _⦋0⦌) ∧
      Subsingleton (((sheavesWithTuples X W).obj I) _⦋0⦌) :=
  let i : (ULift.down I).carrier := Classical.arbitrary _
  ⟨Prestack.subsingleton_QCoh_of_isEmpty _ fun d => isEmpty_spreadPrestack_points X W (hW d) i,
    Prestack.subsingleton_QCoh_of_isEmpty _ fun d =>
      isEmpty_localSystemsWithTuples_points X W (hW d) i⟩

/-- A constant sheaf restricts to the constant sheaf, in both diagrams. -/
theorem constant_restriction (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    {I J : SurjectionIndex.{u}} (φ : I ⟶ J) :
    Prestack.underlyingPullback (Prestack.toPoint (spreadPrestack X W (ULift.down I).carrier)) ≫
          (spreadSheaves X W).map φ =
        Prestack.underlyingPullback
          (Prestack.toPoint (spreadPrestack X W (ULift.down J).carrier)) ∧
      Prestack.underlyingPullback
          (Prestack.toPoint (localSystemsWithTuples X W (ULift.down I).carrier)) ≫
          (sheavesWithTuples X W).map φ =
        Prestack.underlyingPullback
          (Prestack.toPoint (localSystemsWithTuples X W (ULift.down J).carrier)) := by
  constructor
  · refine (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback ?_)
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (spreadDiagonal X W _).hom))
  · refine (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback ?_)
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (tupleChange X W _).hom))

omit [CommRing k] [Algebra ℚ k] in
/-- The map of a cone on the fibre over `I` is its component there. -/
theorem fibre_restrictionFamilyCone {C : SSet.{u + 1}} {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}}
    (α : (Functor.const _).obj C ⟶ D) (I : SurjectionIndex.{u}) :
    lift (𝟙 C) (SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ I))) ≫ restrictionFamilyCone α =
      α.app I ≫ fibreInclusion D I := by
  ext n x
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (lift_relativeNerveCone (G := D ⋙ opFunctor) (C := C.op)
      { app := fun J => opFunctor.map (α.app J)
        naturality := fun J K f => (Category.id_comp _).trans ((congrArg opFunctor.map
          ((Category.id_comp _).symm.trans (α.naturality f))).trans (opFunctor.map_comp _ _)) } I)
    _) (opObjEquiv.symm x))

omit [CommRing k] [Algebra ℚ k] in
/-- The map of a transformation on the fibre over `I` is its component there. -/
theorem fibre_restrictionFamilyMap {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}} (α : D ⟶ D')
    (I : SurjectionIndex.{u}) :
    fibreInclusion D I ≫ restrictionFamilyMap α = α.app I ≫ fibreInclusion D' I := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine (congrArg (opFunctorCompOpFunctorIso.inv.app _ ≫ ·)
    ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map
      (Monadicity.valueIncl_nerveMapNat _ I)).trans (opFunctor.map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (opFunctorCompOpFunctorIso.inv.naturality (α.app I)).symm)

/-- The curve `Spec k`. -/
abbrev trivialCurve : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

omit [Algebra ℚ k] in
/-- A dg point over the ground ring of the local systems of the point on `Spec k` with tuples. -/
theorem exists_groundPoint (ι : Type u) :
    ∃ y : (Prestack.dgPoints (localSystemsWithTuples (trivialCurve (k := k)) (Prestack.point k) ι) :
        SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra _).app _ y = algebraVertex (groundSemifree k) :=
  let ⟨x, hx⟩ := exists_point_localSystemsWithTuples ι
    ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  ⟨⟨(x, algebraVertex (groundSemifree k)), hx⟩, rfl⟩

omit [CommRing k] [Algebra ℚ k] in
/-- Different simplices stay different after maps equal to injective ones. -/
theorem app_ne_of_comp_eq {A B B'' C : SSet.{u}} (a : A ⟶ B) (g : B ⟶ C)
    (b : A ⟶ B'') (j : B'' ⟶ C) (h : a ≫ g = b ≫ j) {n : SimplexCategoryᵒᵖ}
    (hj : Function.Injective (j.app n)) {s t : A.obj n} (hst : b.app n s ≠ b.app n t) :
    g.app n (a.app n s) ≠ g.app n (a.app n t) := fun e =>
  hst (hj ((ConcreteCategory.congr_hom (NatTrans.congr_app h n) s).symm.trans
    (e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h n) t))))

/-- On the curve `Spec k` with `W = pt` each value of the two diagrams has two vertices. -/
theorem nontrivial_values (I : SurjectionIndex.{u}) :
    Nontrivial (((spreadSheaves (trivialCurve (k := k)) (Prestack.point k)).obj I) _⦋0⦌) ∧
      Nontrivial (((sheavesWithTuples (trivialCurve (k := k)) (Prestack.point k)).obj I) _⦋0⦌) := by
  obtain ⟨y, hy⟩ := exists_groundPoint (k := k) (ULift.down I).carrier
  obtain ⟨s, t, h⟩ := Prestack.exists_two_sheaves _ y hy
  have hst : ∀ a b : (spreadSheaves (trivialCurve (k := k)) (Prestack.point k)).obj I _⦋0⦌,
      (Prestack.underlyingPullback (restrictToTuple _ _ _)).app _ a ≠
        (Prestack.underlyingPullback (restrictToTuple _ _ _)).app _ b → a ≠ b :=
    fun a b hab e => hab (e ▸ rfl)
  refine ⟨⟨⟨_, _, hst _ _ (app_ne_of_comp_eq
    (Prestack.underlyingPullback (Prestack.toPoint _))
    (Prestack.underlyingPullback (restrictToTuple trivialCurve (Prestack.point k) _))
    (Prestack.underlyingPullback (Prestack.toPoint _)) (𝟙 _) ?_ (fun _ _ e => e) h)⟩⟩, ⟨⟨_, _, h⟩⟩⟩
  refine ((underlyingPullback_comp _ _).symm.trans ?_).trans (Category.comp_id _).symm
  exact congrArg Prestack.underlyingPullback
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (restrictToTuple _ _ _).hom)))

end Values

section Powers

/-- The set of labels of an index is finite. -/
instance finite_carrier (I : SurjectionIndex.{u}) : Finite (ULift.down I).carrier :=
  (ULift.down I).finite

omit [Algebra ℚ k] in
/-- The diagonal of the identity of labels is the identity. -/
theorem powerMap_id (ι : Type u) [Finite ι] : powerMap X (id : ι → ι) = 𝟙 _ :=
  power_hom_ext fun i => coord_comp_powerMap id (𝟙 (power X ι)) i

/-- Restriction of D-modules along the diagonal of a map of labels. -/
def powerRestrict {ι κ : Type u} [Finite ι] [Finite κ] (φ : ι → κ) :
    (Prestack.QCoh (schemeDeRham (power X ι)) : SSet.{u + 1}) ⟶
      Prestack.QCoh (schemeDeRham (power X κ)) :=
  Prestack.underlyingPullback ((Prestack.schemeDeRham k).map (powerMap X φ))

/-- Along the identity nothing changes. -/
theorem powerRestrict_id (ι : Type u) [Finite ι] : powerRestrict X (id : ι → ι) = 𝟙 _ := by
  rw [powerRestrict, powerMap_id]
  exact (congrArg Prestack.underlyingPullback
    (CategoryTheory.Functor.map_id (Prestack.schemeDeRham k) (power X ι))).trans
      (underlyingPullback_id _)

/-- The restrictions compose. -/
theorem powerRestrict_comp {ι κ μ : Type u} [Finite ι] [Finite κ] [Finite μ] (φ : ι → κ)
    (ψ : κ → μ) : powerRestrict X (ψ ∘ φ) = powerRestrict X φ ≫ powerRestrict X ψ := by
  rw [powerRestrict, ← powerMap_comp]
  exact (congrArg Prestack.underlyingPullback (CategoryTheory.Functor.map_comp
    (Prestack.schemeDeRham k) (powerMap X ψ) (powerMap X φ))).trans (underlyingPullback_comp _ _)

/-- The D-modules on the powers of `X`, with restriction to the diagonals. -/
def powerSheaves : SurjectionIndex.{u} ⥤ SSet.{u + 1} where
  obj I := (Prestack.QCoh (schemeDeRham (power X (ULift.down I).carrier)) : SSet.{u + 1})
  map f := powerRestrict X (ULift.down f).toFun
  map_id I := powerRestrict_id X (ULift.down I).carrier
  map_comp f g := powerRestrict_comp X (ULift.down f).toFun (ULift.down g).toFun

/-- The tuples of points are the points of the powers. -/
theorem nonempty_iso_powerSheaves : Nonempty (powerSheaves X ≅ tupleSheaves X) := by
  refine ⟨NatIso.ofComponents (fun I => underlyingPullbackIso
    (@asIso _ _ _ _ (tuplesToPower X (ULift.down I).carrier) (isIso_of_points _
      (isIso_points_tuplesToPower X (ULift.down I).carrier)))) fun {I J} f => ?_⟩
  exact (underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback
    (tuplesToPower_naturality X (ULift.down f).toFun).symm).trans (underlyingPullback_comp _ _))

/-- For `W` the point there is one local system. -/
theorem nonempty_iso_tuples_of_point_systems :
    Nonempty (tupleSheaves X ≅ sheavesWithTuples X (Prestack.point k)) := by
  let p (I : SurjectionIndex.{u}) := restrictToTuple X (Prestack.point k) (ULift.down I).carrier ≫
    spreadProj X (Prestack.point k) (ULift.down I).carrier
  have hp (I : SurjectionIndex.{u}) : IsIso (p I) :=
    have := isIso_of_points _ (isIso_restrictToTuple_point X
      (ULift.down I).carrier)
    have := isIso_spreadProj X (ULift.down I).carrier
    inferInstance
  refine ⟨NatIso.ofComponents (fun I => underlyingPullbackIso (asIso (p I))) fun {I J} f => ?_⟩
  change Prestack.underlyingPullback _ ≫ Prestack.underlyingPullback _ =
    Prestack.underlyingPullback _ ≫ Prestack.underlyingPullback _
  rw [← underlyingPullback_comp, ← underlyingPullback_comp]
  refine congrArg Prestack.underlyingPullback ?_
  change (_ ≫ _) ≫ tuplesDiagonal X _ = tupleChange X _ _ ≫ _ ≫ _
  rw [Category.assoc, ← spreadDiagonal_spreadProj, ← Category.assoc,
    ← Category.assoc, restrictToTuple_spreadDiagonal]

/-- For `W` the point both diagrams are the D-modules on the powers of `X`. -/
theorem nonempty_iso_powers_of_point :
    Nonempty (powerSheaves X ≅ spreadSheaves X (Prestack.point k)) ∧
      Nonempty (powerSheaves X ≅ sheavesWithTuples X (Prestack.point k)) := by
  obtain ⟨e⟩ := nonempty_iso_powerSheaves X
  obtain ⟨e₁⟩ := nonempty_iso_tuples_of_point X
  obtain ⟨e₂⟩ := nonempty_iso_tuples_of_point_systems X
  exact ⟨⟨e ≪≫ e₁⟩, ⟨e ≪≫ e₂⟩⟩

end Powers

section Constant

/-- Where tuples carry nothing the second diagram is constant. -/
theorem nonempty_iso_const_sheavesWithTuples (W : Prestack k)
    (h : ∀ I : SurjectionIndex.{u}, IsIso (forgetTuple X W (ULift.down I).carrier)) :
    Nonempty (sheavesWithTuples X W ≅ (Functor.const SurjectionIndex.{u}).obj
      (Prestack.QCoh (localSystems X W) : SSet.{u + 1})) :=
  ⟨(NatIso.ofComponents (F := (Functor.const SurjectionIndex.{u}).obj
      (Prestack.QCoh (localSystems X W) : SSet.{u + 1})) (G := sheavesWithTuples X W)
    (fun I => underlyingPullbackIso (@asIso _ _ _ _ (forgetTuple X W (ULift.down I).carrier) (h I)))
    fun {_ _} f => (Category.id_comp _).trans ((congrArg Prestack.underlyingPullback
      (tupleChange_forgetTuple X W (ULift.down f).toFun)).symm.trans
        (underlyingPullback_comp _ _))).symm⟩

/-- **Evaluation is a map of the two diagrams**: pullback along the restriction of local systems to
tuples commutes with restriction to diagonals. -/
theorem evaluation_restriction (W : Prestack k) {I J : SurjectionIndex.{u}} (φ : I ⟶ J) :
    Prestack.underlyingPullback (restrictToTuple X W (ULift.down I).carrier) ≫
        (sheavesWithTuples X W).map φ =
      (spreadSheaves X W).map φ ≫
        Prestack.underlyingPullback (restrictToTuple X W (ULift.down J).carrier) :=
  (underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback
    (restrictToTuple_spreadDiagonal X W (ULift.down φ).toFun)).symm.trans
      (underlyingPullback_comp _ _))

/-- Where restriction to tuples is invertible the two diagrams agree. -/
theorem nonempty_iso_of_isIso_restrictToTuple (W : Prestack k)
    (h : ∀ I : SurjectionIndex.{u}, IsIso (restrictToTuple X W (ULift.down I).carrier)) :
    Nonempty (spreadSheaves X W ≅ sheavesWithTuples X W) :=
  ⟨NatIso.ofComponents (fun I => underlyingPullbackIso
      (@asIso _ _ _ _ (restrictToTuple X W (ULift.down I).carrier) (h I)))
    fun {_ _} f => (underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback
      (restrictToTuple_spreadDiagonal X W (ULift.down f).toFun)).trans
        (underlyingPullback_comp _ _))⟩

/-- On the curve `Spec k`, where the entries of every tuple are one point, both diagrams are
constant, and their value is equivalent to the sheaves on `W`. -/
theorem exists_value_trivialCurve (W : Prestack k) :
    ∃ (C : SSet.{u + 1}) (e : C ⟶ (Prestack.QCoh W : SSet.{u + 1})), IsEquivalence e ∧
      Nonempty (spreadSheaves trivialCurve W ≅ (Functor.const SurjectionIndex.{u}).obj C) ∧
      Nonempty (sheavesWithTuples trivialCurve W ≅ (Functor.const SurjectionIndex.{u}).obj C) := by
  obtain ⟨τ, hτ⟩ := exists_isEquivalence_localSystems k W
  obtain ⟨e₁⟩ := nonempty_iso_const_sheavesWithTuples trivialCurve W fun I =>
    FurtherTheory.isIso_forgetTuple_groundScheme W (ULift.down I).carrier
  obtain ⟨e₂⟩ := nonempty_iso_of_isIso_restrictToTuple trivialCurve W fun I =>
    have := (ULift.down I).nonempty
    FurtherTheory.isIso_restrictToTuple_groundScheme W (ULift.down I).carrier
  refine ⟨(Prestack.QCoh (localSystems (trivialCurve (k := k)) W) : SSet.{u + 1}),
    Prestack.underlyingPullback (ObjectProperty.homMk τ), ?_, ⟨e₂ ≪≫ e₁⟩, ⟨e₁⟩⟩
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  exact Prestack.isEquivalence_underlyingPullback_of_isEquivalence _ hτ

end Constant

section Entries

variable (W : Prestack k) {I J : SurjectionIndex.{u}}

/-- Sheaves on `W` placed at an entry of the tuples. -/
def atEntry (i : (ULift.down I).carrier) :
    (Prestack.QCoh W : SSet.{u + 1}) ⟶ (spreadSheaves X W).obj I :=
  Prestack.underlyingPullback (entryValue X W i)

/-- Restriction to the diagonal of a surjection moves each entry to its image. -/
theorem atEntry_restriction (φ : I ⟶ J) (i : (ULift.down I).carrier) :
    atEntry X W i ≫ (spreadSheaves X W).map φ = atEntry X W ((ULift.down φ).toFun i) :=
  (underlyingPullback_comp _ _).symm.trans
    (congrArg Prestack.underlyingPullback (spreadDiagonal_entryValue X W (ULift.down φ).toFun i))

/-- For one label the value is the sheaves on `W × X_dR`. -/
theorem exists_isEquivalence_oneLabel [IsSeparated X.hom] {W : Prestack k}
    (hW : IsDerivedStack W.obj) (I : SurjectionIndex.{u}) [Unique (ULift.down I).carrier] :
    ∃ e : (Prestack.QCoh (Prestack.prod W (tuplesDeRham X (ULift.down I).carrier)) :
        SSet.{u + 1}) ⟶ (spreadSheaves X W).obj I, IsEquivalence e ∧
      Prestack.underlyingPullback (Prestack.prod.fst _ _) ≫ e = atEntry X W default := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  refine ⟨_, Prestack.isEquivalence_underlying_pullback_of_fibrewise _
    (isPointwiseEquivalence_oneLabelSpread X hW (ULift.down I).carrier), ?_⟩
  exact (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))))

/-- Sheaves on the local systems stay the same along a diagonal, those on tuples are restricted. -/
theorem components_restriction (φ : I ⟶ J) :
    (Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫
        (sheavesWithTuples X W).map φ =
      Prestack.underlyingPullback (forgetTuple X W (ULift.down J).carrier)) ∧
    Prestack.underlyingPullback
        (Prestack.prod.snd (localSystems X W) (tuplesDeRham X (ULift.down I).carrier)) ≫
        (sheavesWithTuples X W).map φ =
      (tupleSheaves X).map φ ≫ Prestack.underlyingPullback
        (Prestack.prod.snd (localSystems X W) (tuplesDeRham X (ULift.down J).carrier)) := by
  refine ⟨(underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback
    (tupleChange_forgetTuple X W (ULift.down φ).toFun)), (underlyingPullback_comp _ _).symm.trans
      ((congrArg Prestack.underlyingPullback ?_).trans (underlyingPullback_comp _ _))⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))

end Entries

section External

variable {X} {W : Prestack k} {I J I' J' : SurjectionIndex.{u}}

/-- The disjoint union of two sets of labels. -/
def union (I J : SurjectionIndex.{u}) : SurjectionIndex.{u} :=
  have := (ULift.down I).finite
  have := (ULift.down J).finite
  have := (ULift.down I).nonempty
  ULift.up ⟨(ULift.down I).carrier ⊕ (ULift.down J).carrier⟩

/-- The disjoint union of two surjections. -/
def unionMap (φ : I ⟶ I') (ψ : J ⟶ J') : union I J ⟶ union I' J' :=
  ULift.up ⟨Sum.map (ULift.down φ).toFun (ULift.down ψ).toFun,
    (ULift.down φ).surjective.sumMap (ULift.down ψ).surjective⟩

/-- `T` is the tensor product of the sheaves `A` and `B`. -/
def IsSheafProduct {Y : Prestack k} (A B T : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsTensorOf (Prestack.qcohProj Y) (fun i => (![A, B] i).1) T.1

/-- Tensor products pull back to tensor products. -/
theorem IsSheafProduct.pullback {Y Y' : Prestack k} {A B T : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsSheafProduct A B T) (f : Y' ⟶ Y) :
    IsSheafProduct ((Prestack.underlyingPullback f).app _ A)
      ((Prestack.underlyingPullback f).app _ B) ((Prestack.underlyingPullback f).app _ T) := by
  have := quasicategory_dgAlgebra k
  refine (congrArg (fun v => IsTensorOf (Prestack.qcohProj Y') v _) (funext fun i => ?_)).mp
    (h.map (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f))
  fin_cases i <;> rfl

/-- `M` is the external product of the sheaves `F` and `G`: the tensor product of their pullbacks
along restriction to the two parts of the tuples, as in 4.2.3 of the source. -/
def IsExternalProduct (F : ((spreadSheaves X W).obj I) _⦋0⦌) (G : ((spreadSheaves X W).obj J) _⦋0⦌)
    (M : ((spreadSheaves X W).obj (union I J)) _⦋0⦌) : Prop :=
  IsSheafProduct ((Prestack.underlyingPullback (spreadDiagonal X W
      (Sum.inl : _ → (ULift.down I).carrier ⊕ (ULift.down J).carrier))).app _ F)
    ((Prestack.underlyingPullback (spreadDiagonal X W
      (Sum.inr : _ → (ULift.down I).carrier ⊕ (ULift.down J).carrier))).app _ G) M

/-- External products exist. -/
theorem exists_isExternalProduct (F : ((spreadSheaves X W).obj I) _⦋0⦌)
    (G : ((spreadSheaves X W).obj J) _⦋0⦌) : ∃ M, IsExternalProduct F G M := by
  have := quasicategory_dgAlgebra k
  exact LanglandsTheory.RankOne.CyclicPicard.exists_isTensorOf (C := ⟨_, Prestack.qcohProj _,
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
      (spreadPrestack X W (ULift.down (union I J)).carrier)⟩) _

/-- Two restrictions in a row are the restriction along the composite. -/
theorem restriction_restriction {ι κ μ : Type u} (a : ι → κ) (b : κ → μ)
    (N : (Prestack.QCoh (spreadPrestack X W ι) : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.underlyingPullback (spreadDiagonal X W b)).app (op ⦋0⦌)
        ((Prestack.underlyingPullback (spreadDiagonal X W a)).app _ N) =
      (Prestack.underlyingPullback (spreadDiagonal X W (b ∘ a))).app _ N := by
  rw [spreadDiagonal_comp, underlyingPullback_comp]
  rfl

/-- External products restrict to external products. -/
theorem IsExternalProduct.restriction {F : ((spreadSheaves X W).obj I) _⦋0⦌}
    {G : ((spreadSheaves X W).obj J) _⦋0⦌} {M : ((spreadSheaves X W).obj (union I J)) _⦋0⦌}
    (h : IsExternalProduct F G M) (φ : I ⟶ I') (ψ : J ⟶ J') :
    IsExternalProduct (((spreadSheaves X W).map φ).app _ F) (((spreadSheaves X W).map ψ).app _ G)
      (((spreadSheaves X W).map (unionMap φ ψ)).app _ M) := by
  let σ : (ULift.down I).carrier ⊕ (ULift.down J).carrier →
    (ULift.down I').carrier ⊕ (ULift.down J').carrier :=
      Sum.map (ULift.down φ).toFun (ULift.down ψ).toFun
  exact (congrArg₂ (fun a b => IsSheafProduct a b _)
    ((restriction_restriction (ULift.down φ).toFun Sum.inl F).trans
      (restriction_restriction Sum.inl σ F).symm)
    ((restriction_restriction (ULift.down ψ).toFun Sum.inr G).trans
      (restriction_restriction Sum.inr σ G).symm)).mpr (h.pullback (spreadDiagonal X W σ))

end External

section Fibres

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  {I J : SurjectionIndex.{u}}
  (x : (ULift.down I).carrier → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

/-- The fibre of `W_{X^I}` over a tuple of rational points. -/
def tupleFibre : Prestack k :=
  ⟨Over.mk (Limits.pullback.snd (Prestack.Hom.points (spreadProj X W (ULift.down I).carrier))
      (Prestack.Hom.points (rationalTuple x))),
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_hasPullback (Prestack.Hom.points (spreadProj X W (ULift.down I).carrier))
        (Prestack.Hom.points (rationalTuple x)))
      (mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
        (P := SSet.leftHornInclusions.{u + 1}.rlp) W.proj (tuplesDeRham X _).proj W.property))⟩

/-- Its inclusion. -/
def tupleFibreInclusion : tupleFibre W x ⟶ spreadPrestack X W (ULift.down I).carrier :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.fst _ _) ((congrArg (_ ≫ ·)
    (Prestack.Hom.points_proj (spreadProj X W (ULift.down I).carrier)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) Limits.pullback.condition).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Prestack.Hom.points_proj (rationalTuple x))).trans (Category.comp_id _)))))))

/-- Restriction of the value at `I` to the fibre over a tuple of rational points. -/
def toFibre : (spreadSheaves X W).obj I ⟶ (Prestack.QCoh (tupleFibre W x) : SSet.{u + 1}) :=
  Prestack.underlyingPullback (tupleFibreInclusion W x)

/-- The fibre lies over the point. -/
def tupleFibreToPoint : tupleFibre W x ⟶ Prestack.point k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.snd _ _) (Category.comp_id _))

variable {W x} in
/-- **The fibre over distinct points** (4.2.2 of the source): the sheaves on it are those on the
power of `W`, and the sheaves placed at an entry are those on this factor. -/
theorem exists_isEquivalence_distinctFibre [IsSeparated X.hom] (hW : IsDerivedStack W.obj)
    (hx : Function.Injective x) :
    ∃ e : (Prestack.QCoh (SatakeTheory.labelPower (ULift.down I).carrier W) : SSet.{u + 1}) ⟶
        Prestack.QCoh (tupleFibre W x), IsEquivalence e ∧ ∀ i, atEntry X W i ≫ toFibre W x =
      Prestack.underlyingPullback (SatakeTheory.labelPower.eval W i) ≫ e := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (ULift.down I).finite
  refine ⟨_, Prestack.isEquivalence_underlying_pullback_of_fibrewise _
    (isPointwiseEquivalence_rationalFibre hW (SatakeTheory.labelPower.isLimit W) hx
      (a := tupleFibreInclusion W x) (c := tupleFibreToPoint W x)
        (IsPullback.of_hasPullback _ _)), fun i => ?_⟩
  exact (underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback
    ((SatakeTheory.labelPower.isLimit W).fac (Limits.Fan.mk _ fun i =>
      tupleFibreInclusion W x ≫ entryValue X W i) ⟨i⟩).symm).trans (underlyingPullback_comp _ _))

variable {W} in
/-- For `W = pt/G` and one point the fibre has the sheaves on `pt/G`, the representations of `G`. -/
theorem isEquivalence_representations [IsSeparated X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
    [Unique (ULift.down I).carrier] : IsEquivalence (atEntry X W default ≫ toFibre W x) := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have hB : Limits.IsLimit (Limits.Fan.mk W fun _ : (ULift.down I).carrier => 𝟙 W) :=
    Limits.Fan.IsLimit.mk _ (fun s => s.proj default)
      (fun s i => by rw [Unique.eq_default i]; exact Category.comp_id _)
      fun s m hm => (Category.comp_id m).symm.trans (hm default)
  have h := Prestack.isEquivalence_underlying_pullback_of_fibrewise _
    (isPointwiseEquivalence_rationalFibre (x := x) hη.2.1 hB (Function.injective_of_subsingleton x)
      (a := tupleFibreInclusion W x) (c := tupleFibreToPoint W x) (IsPullback.of_hasPullback _ _))
  refine (congrArg IsEquivalence ((congrArg Prestack.underlyingPullback ?_).trans
    (underlyingPullback_comp _ _))).mp h
  exact (Category.comp_id _).symm.trans (hB.fac (Limits.Fan.mk _ fun i =>
    tupleFibreInclusion W x ≫ entryValue X W i) ⟨default⟩)

/-- Restriction of the second diagram to a tuple of rational points. -/
def toTuple : (sheavesWithTuples X W).obj I ⟶ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) :=
  Prestack.underlyingPullback (withRationalTuple W x)

/-- Over a tuple of rational points the second diagram has the sheaves on the local systems. -/
theorem forgetTuple_toTuple :
    Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫ toTuple W x = 𝟙 _ := by
  refine (underlyingPullback_comp _ _).symm.trans ((congrArg Prestack.underlyingPullback ?_).trans
    (underlyingPullback_id _))
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))

/-- The tuple `x ∘ φ` is the tuple `x` on the diagonal of `φ`. -/
theorem restriction_toTuple (φ : J ⟶ I) :
    (sheavesWithTuples X W).map φ ≫ toTuple W x = toTuple W (x ∘ (ULift.down φ).toFun) := by
  refine (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback ?_)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      ((Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
      ((Limits.pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_
        (Limits.pullback.lift_snd _ _ _).symm)))
    exact (Category.assoc _ _ _).trans (congrArg (fun t => (localSystems X W).proj ≫
      Prestack.Hom.points t) (rationalTuple_tuplesDiagonal x (ULift.down φ).toFun))

end Fibres

section Diagonals

/-- The surjection of two labels onto one. -/
def collapse : pair ⟶ single :=
  ULift.up ⟨fun _ => (0 : Fin 1), fun _ => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩⟩

/-- If a restriction of a diagram is injective on vertices, so is that of an isomorphic one. -/
theorem injective_map_of_iso {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}} (e : D ≅ D')
    {I J : SurjectionIndex.{u}} {φ : I ⟶ J}
    (h : Function.Injective ((D'.map φ).app (op ⦋0⦌))) :
    Function.Injective ((D.map φ).app (op ⦋0⦌)) := fun a b hab => by
  have w (c : (D.obj I) _⦋0⦌) : (D'.map φ).app _ ((e.hom.app I).app _ c) =
      (e.hom.app J).app _ ((D.map φ).app _ c) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality φ) (op ⦋0⦌)) c).symm
  exact ((e.app I).app (op ⦋0⦌)).toEquiv.injective (h ((w a).trans
    ((congrArg _ hab).trans (w b).symm)))

/-- Restriction to the diagonal is not injective: there are different D-modules on the plane with
the same restriction to the diagonal line. -/
theorem exists_not_injective_restriction :
    ∃ X : Over (Spec (CommRingCat.of ℚ)),
      ¬ Function.Injective (((spreadSheaves X (Prestack.point ℚ)).map collapse).app (op ⦋0⦌)) ∧
      ¬ Function.Injective
        (((sheavesWithTuples X (Prestack.point ℚ)).map collapse).app (op ⦋0⦌)) := by
  obtain ⟨x, y, hxy⟩ := exists_rationalPoint_ne ℚ
  have h := not_injective_tuplesDiagonal hxy (ULift.down collapse).toFun (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide) rfl
  obtain ⟨e₁⟩ := nonempty_iso_tuples_of_point (ClassicalLanglands.affineLine ℚ)
  obtain ⟨e₂⟩ := nonempty_iso_tuples_of_point_systems (ClassicalLanglands.affineLine ℚ)
  exact ⟨_, fun h' => h (injective_map_of_iso e₁ h'), fun h' => h (injective_map_of_iso e₂ h')⟩

/-- On the curve `Spec k` two labels have the same point, so they have the same value in `W`:
restriction to the diagonal is injective, as it is not for independent values at the labels. -/
theorem exists_injective_values :
    ∃ W : Prestack ℚ,
      Function.Injective (((spreadSheaves trivialCurve W).map collapse).app (op ⦋0⦌)) ∧
      ¬ Function.Injective ((Prestack.underlyingPullback (Prestack.prod.map
        (SatakeTheory.labelPower.change W (ULift.down collapse).toFun)
        (tuplesDiagonal trivialCurve (ULift.down collapse).toFun))).app (op ⦋0⦌)) := by
  obtain ⟨x, y, hxy⟩ := exists_rationalPoint_ne ℚ
  have hA : Nontrivial (((animatedAlgebras.reducedPiZero ℚ).app _
      ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)))).obj 0) :=
    (SatakeTheory.GlobalPoints.isField_ground ℚ).nontrivial
  let W := tuplesDeRham (ClassicalLanglands.affineLine ℚ) Unit
  obtain ⟨C, -, -, ⟨e⟩, -⟩ := exists_value_trivialCurve W
  exact ⟨W, injective_map_of_iso e fun _ _ h => h,
    not_injective_labelPower (X := trivialCurve) (𝟙 _)
      (rationalTuple_app_ne (x := fun _ : Unit => x) (y := fun _ => y)
        (fun e => hxy (congrFun e ())) _) (ULift.down collapse).toFun
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) rfl⟩

/-- The same for the local systems: two labels have one local system, not independent ones. -/
theorem exists_injective_systems :
    ∃ W : Prestack ℚ,
      Function.Injective (((sheavesWithTuples trivialCurve W).map collapse).app (op ⦋0⦌)) ∧
      ¬ Function.Injective ((Prestack.underlyingPullback (Prestack.prod.map
        (SatakeTheory.labelPower.change (localSystems trivialCurve W) (ULift.down collapse).toFun)
        (tuplesDiagonal trivialCurve (ULift.down collapse).toFun))).app (op ⦋0⦌)) := by
  obtain ⟨x, y, hxy⟩ := exists_rationalPoint_ne ℚ
  have hA : Nontrivial (((animatedAlgebras.reducedPiZero ℚ).app _
      ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)))).obj 0) :=
    (SatakeTheory.GlobalPoints.isField_ground ℚ).nontrivial
  let W := tuplesDeRham (ClassicalLanglands.affineLine ℚ) Unit
  obtain ⟨C, -, -, -, ⟨e⟩⟩ := exists_value_trivialCurve W
  obtain ⟨v, w, hvw⟩ := exists_trivialLocalSystem_ne (X := trivialCurve) (𝟙 _)
    (rationalTuple_app_ne (x := fun _ : Unit => x) (y := fun _ => y)
      (fun e => hxy (congrFun e ())) ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ))))
  exact ⟨W, injective_map_of_iso e fun _ _ h => h,
    not_injective_labelPower (X := trivialCurve) (𝟙 _) hvw (ULift.down collapse).toFun
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) rfl⟩

end Diagonals

end

end LanglandsStatement.RestrictionFamilySanity
