import Canon.AlgebraicTopology.StableHomotopy.NaturalAction
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.EquivariantMaps
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.AlgebraicTopology.StableHomotopy.SuperLine
import Canon.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.CategoryTheory.PositivitySpan
import Canon.Lemmas.FurtherNotions.FunctionSpectrum
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence
import Canon.Published2.HomotopyFixedPoints.Comparison
import Canon.Topology.MilnorJoin

/-!
# The space of reflection positive invertible theories

For a spectrum `A` Hermitian theories are maps to the homotopy fixed points `A_H` of
`A^γ ∧ S^{σ-1}`. These are the functions from `Bℤ/2` to `A`, and the constant ones form the part
`A_pos`. Positive theories are maps to `A_pos`. The space of reflection positive theories of
Freed–Hopkins, Definition 8.8, is the homotopy pullback of the theories with reflection structure on
`Σⁿ MTH_n^β` and the positive theories on `Σ^{n-1} MTH_{n-1}` over the Hermitian ones.

A span `B ← C → P` of `ℤ/2`-spectra with the trivial action on `P` and a spectrum `A` have the
homotopy pullback of

  `Map_{ℤ/2}(B, A^γ ∧ S^{σ-1}) → Map_{ℤ/2}(C, A) ← Map(P, A_pos)`,

in which the spectrum `A^γ ∧ S^{σ-1}` is read as `A` with the trivial action. For the first map of
the stabilization sequence (8.1), smashed with `S^{σ-1}`, this is the space of reflection positive
theories.

## Main definitions

* `Supplements.positiveLines A`: the spectrum `A_pos`.
* `Supplements.positiveDefiniteTheories n ρ`: the space `I_n(G, ρ)^positive` of Definition 8.3.
* `FurtherNotions.TheorySpaces.positivityPullback D A`: the homotopy pullback of a span.
* `FurtherNotions.TheorySpaces.deltaSpan`: smashing the spans of (8.1) with `S^{σ-1}`.
* `FurtherNotions.TheorySpaces.spanTheories A`: the homotopy pullback with its two projections, for the
  spans that are smashed with `S^{σ-1}`.
* `FurtherNotions.TheorySpaces.reflectionPositiveTheories T`: the space of reflection positive theories,
  with the map `toReflection` that forgets positivity.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherCat CobordismProgram

noncomputable section

namespace Supplements

/-- The map `A → A_H` of (6.44), which pulls back along `Bℤ/2 → pt`: a point of `A` goes to the
constant map. By (6.43) the spectrum `A_H` is that of the maps from `Bℤ/2₊` to `A`. -/
def pullbackToHermitian (A : SequentialSpectrum.{0}) :
    A ⟶ FurtherNotions.functionSpectrum A (MilnorJoin.Base ℤˣ) where
  app _ := ⟨.const _, ContinuousMap.continuous_const'⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The structure maps of the target of a map of spectra preserve the images of its levels. -/
theorem structMap_mem_range {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) (n : ℕ)
    (p : unitInterval × Set.range (SequentialSpectrum.Hom.app f n)) :
    Y.structMap n (p.1, p.2) ∈ Set.range (SequentialSpectrum.Hom.app f (n + 1)) := by
  obtain ⟨t, _, x, rfl⟩ := p
  exact ⟨X.structMap n (t, x), SequentialSpectrum.Hom.app_structMap f n t x⟩

/-- The image of a map of spectra: the images of its levels, as subspaces. -/
def imageSpectrum {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) : SequentialSpectrum.{0} where
  space n := Set.range (SequentialSpectrum.Hom.app f n)
  base n := ⟨Y.base n, X.base n, SequentialSpectrum.Hom.app_base f n⟩
  structMap n := ⟨fun p => ⟨Y.structMap n (p.1, p.2), structMap_mem_range f n p⟩, by fun_prop⟩
  structMap_zero n x := Subtype.ext (Y.structMap_zero n x)
  structMap_one n x := Subtype.ext (Y.structMap_one n x)
  structMap_base n t := Subtype.ext (Y.structMap_base n t)

/-- The spectrum `A_pos` of Definition 6.45: the image of the map `A → A_H` of (6.44). -/
def positiveLines (A : SequentialSpectrum.{0}) : SequentialSpectrum.{0} :=
  imageSpectrum (pullbackToHermitian A)

theorem nonempty_base : Nonempty (MilnorJoin.Base ℤˣ) :=
  ⟨MilnorJoin.proj ℤˣ (MilnorJoin.vertex 1)⟩

/-- The map `A_pos → A` that takes a constant map to its value, at any point of `Bℤ/2`
(`Supplements.positiveLines.value_app_apply`). -/
def positiveLines.value (A : SequentialSpectrum.{0}) : positiveLines A ⟶ A where
  app n := ⟨fun f => ContinuousMap.toFun f.1 (@Classical.arbitrary _ nonempty_base),
    (continuous_eval_const (F := C(_, A.space n)) _).comp continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

end Supplements

namespace FurtherNotions.TheorySpaces

open Supplements

theorem conjugation_trivial (P A : SequentialSpectrum.{0}) (g : ℤˣ) :
    conjugation ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A) g = 𝟙 _ :=
  bimap_id _ _ _

/-- For the trivial actions on two spectra every map is a fixed point. -/
theorem range_id_le_fixedPoints (P A : SequentialSpectrum.{0}) :
    SSet.Subcomplex.range (𝟙 (conjugationMaps ((GSpectrum.trivial ℤˣ).obj P)
      ((GSpectrum.trivial ℤˣ).obj A))) ≤
        Published2.HomotopyFixedPoints.fixedPoints (discreteSSet ℤˣ) _ := by
  rintro n _ ⟨a, rfl⟩ c b g
  exact congrArg (fun k : conjugationMaps ((GSpectrum.trivial ℤˣ).obj P)
    ((GSpectrum.trivial ℤˣ).obj A) ⟶ conjugationMaps _ _ => k.app c _)
      (conjugation_trivial P A (discreteSSet.toPoint g))

/-- A map from `P` to `A` is fixed by the trivial action, and gives a homotopy fixed point, the
constant family over `Bℤ/2`. -/
def constantFixedPoint (P A : SequentialSpectrum.{0}) : spectrumMaps P A ⟶
    equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A) :=
  SSet.Subcomplex.lift (𝟙 (conjugationMaps _ _)) (range_id_le_fixedPoints P A) ≫
    Published2.HomotopyFixedPoints.comparison (discreteSSet ℤˣ) _

/-- The spectrum `Ω (A ∧ S¹)` with the trivial action, equivalent to `A`. -/
abbrev familyTarget (A : SequentialSpectrum.{0}) : GSpectrum.{0} ℤˣ :=
  ((GSpectrum.trivial ℤˣ).obj A).suspension.loop

/-- The evaluation `A^γ ∧ S^{σ-1} → Ω (A ∧ S¹)`, which gives (6.43). It is an equivalence, as
`S^{1-σ} ∧ S^{σ-1}` is the sphere with the trivial action. -/
def familyEval (A : SequentialSpectrum.{0}) : barStarTwist A ⟶ familyTarget A :=
  ⟨(SequentialSpectrum.loopMap A.suspension.loopCounit :), by
    exact (GSpectrum.loopMap
      (GSpectrum.signSphereEval ((GSpectrum.trivial ℤˣ).obj A).suspension)).hom_act⟩

/-- The unit `A → Ω (A ∧ S¹)`, for the trivial actions. -/
abbrev familyUnit (A : SequentialSpectrum.{0}) : (GSpectrum.trivial ℤˣ).obj A ⟶ familyTarget A :=
  GSpectrum.loopUnit ((GSpectrum.trivial ℤˣ).obj A)

/-- The constant family over `Bℤ/2` of a map, with `A` read as `Ω (A ∧ S¹)`. -/
def constantFamily (P A : SequentialSpectrum.{0}) : spectrumMaps P A ⟶
    equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A) :=
  constantFixedPoint P A ≫ equivariantMaps.map (𝟙 _) (familyUnit A)

/-- Restriction of the maps of spectra along a map of the sources. -/
def restriction {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P) (A : SequentialSpectrum.{0}) :
    spectrumMaps P A ⟶ spectrumMaps P' A :=
  (spectrumMapsFunctor.map f.op).app A

theorem restriction_id (P A : SequentialSpectrum.{0}) : restriction (𝟙 P) A = 𝟙 _ :=
  congrArg (fun f => NatTrans.app f A) (spectrumMapsFunctor.map_id (op P))

theorem restriction_comp {P P' P'' : SequentialSpectrum.{0}} (f : P ⟶ P') (g : P' ⟶ P'')
    (A : SequentialSpectrum.{0}) : restriction (f ≫ g) A = restriction g A ≫ restriction f A :=
  congrArg (fun f => NatTrans.app f A) (spectrumMapsFunctor.map_comp g.op f.op)

/-- Constant homotopy fixed points are compatible with restriction. -/
theorem constantFixedPoint_restriction {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (A : SequentialSpectrum.{0}) :
    constantFixedPoint P A ≫ equivariantMaps.map ((GSpectrum.trivial ℤˣ).map f) (𝟙 _) =
      restriction f A ≫ constantFixedPoint P' A := by
  have e : conjugationMap ((GSpectrum.trivial ℤˣ).map f) (𝟙 ((GSpectrum.trivial ℤˣ).obj A)) =
      restriction f A :=
    (congrArg (restriction f A ≫ ·) ((spectrumMapsFunctor.obj (op P')).map_id A)).trans
      (Category.comp_id _)
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine (congrArg (fun k : spectrumMaps P A ⟶ spectrumMaps P' A =>
    k.app c ((spectrumMaps P A).map b y)) e).trans ?_
  exact ConcreteCategory.congr_hom ((restriction f A).naturality b) y

/-- Constant families are compatible with restriction. -/
theorem constantFamily_restriction {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (A : SequentialSpectrum.{0}) :
    constantFamily P A ≫ equivariantMaps.map ((GSpectrum.trivial ℤˣ).map f) (𝟙 _) =
      restriction f A ≫ constantFamily P' A := by
  rw [constantFamily, Category.assoc, equivariantMaps.map_comm, ← Category.assoc,
    constantFixedPoint_restriction, Category.assoc, constantFamily]

end FurtherNotions.TheorySpaces

namespace Supplements

open FurtherNotions.TheorySpaces

/-- The space `Map(P, A_pos)`. -/
def positiveMaps (P A : SequentialSpectrum.{0}) : SSet.{0} :=
  spectrumMaps P (positiveLines A)

/-- The map from `P` to `A` of a map from `P` to `A_pos`. -/
def positiveMaps.toMap (P A : SequentialSpectrum.{0}) :
    positiveMaps P A ⟶ spectrumMaps P A :=
  (spectrumMapsFunctor.obj (op P)).map (positiveLines.value A)

/-- Composition with `A_pos → A_H`. By (6.43) a map to `A_H` is a family over `Bℤ/2` of maps to `A`,
and that of a map to `A_pos` is constant. -/
def positiveMaps.toFamily (P A : SequentialSpectrum.{0}) :
    positiveMaps P A ⟶ equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A) :=
  positiveMaps.toMap P A ≫ constantFamily P A

/-- Restriction of the maps to `A_pos` along a map of the sources. -/
def positiveMaps.restrict {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (A : SequentialSpectrum.{0}) : positiveMaps P A ⟶ positiveMaps P' A :=
  restriction f (positiveLines A)

/-- The value of a map to `A_pos` is compatible with restriction. -/
theorem positiveMaps.restrict_toMap {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (A : SequentialSpectrum.{0}) : restrict f A ≫ toMap P' A = toMap P A ≫ restriction f A :=
  ((spectrumMapsFunctor.map f.op).naturality (positiveLines.value A)).symm

/-- Composition with `A_pos → A_H` is compatible with restriction. -/
theorem positiveMaps.restrict_toFamily {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (A : SequentialSpectrum.{0}) : restrict f A ≫ toFamily P' A =
      toFamily P A ≫ equivariantMaps.map ((GSpectrum.trivial ℤˣ).map f) (𝟙 _) := by
  rw [toFamily, toFamily, Category.assoc, constantFamily_restriction, ← Category.assoc,
    restrict_toMap, Category.assoc]

end Supplements

namespace FurtherNotions.TheorySpaces

open Supplements

/-- The homotopy pullback of `Map_{ℤ/2}(B, A^γ ∧ S^{σ-1}) → Map_{ℤ/2}(C, A) ← Map(P, A_pos)` for a
span `B ← C → P` of `ℤ/2`-spectra, with the trivial action on `P`. The left map is restriction along
`C → B`, with `A^γ ∧ S^{σ-1}` read as `A` by (6.43), and the right one composition with
`A_pos → A_H`, followed by restriction along `C → P`. -/
def positivityPullback (D : PositivitySpan (GSpectrum.trivial ℤˣ)) (A : SequentialSpectrum.{0}) :
    SSet.{0} :=
  hoPullback (equivariantMaps.map D.incl (familyEval A))
    (positiveMaps.toFamily D.positive A ≫ equivariantMaps.map D.proj (𝟙 _))

/-- Restriction along the legs to the bulk commutes with restriction along a map of spans. -/
theorem map_bulk_comp_map_incl {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    {Y Y' : GSpectrum.{0} ℤˣ} (h : Y ⟶ Y') :
    equivariantMaps.map D'.incl h ≫ equivariantMaps.map f.boundary (𝟙 Y') =
      equivariantMaps.map f.bulk (𝟙 Y) ≫ equivariantMaps.map D.incl h := by
  rw [← equivariantMaps.map_comp, ← equivariantMaps.map_comp, f.incl_comm, Category.comp_id,
    Category.id_comp]

/-- The family of a positive theory, restricted along the other legs, commutes with restriction
along a map of spans. -/
theorem positive_comp_map_proj {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    (A : SequentialSpectrum.{0}) :
    (positiveMaps.toFamily D'.positive A ≫ equivariantMaps.map D'.proj (𝟙 _)) ≫
        equivariantMaps.map f.boundary (𝟙 _) =
      positiveMaps.restrict f.positive A ≫
        positiveMaps.toFamily D.positive A ≫ equivariantMaps.map D.proj (𝟙 _) := by
  rw [Category.assoc, ← equivariantMaps.map_comp, ← f.proj_comm, equivariantMaps.map_comp,
    ← Category.assoc, ← positiveMaps.restrict_toFamily, Category.assoc]

/-- The map of homotopy pullbacks that restricts along a map of spans. -/
def positivityPullback.restrict {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    (A : SequentialSpectrum.{0}) : positivityPullback D' A ⟶ positivityPullback D A :=
  hoPullback.map (equivariantMaps.map f.bulk (𝟙 _)) (positiveMaps.restrict f.positive A)
    (equivariantMaps.map f.boundary (𝟙 _)) (map_bulk_comp_map_incl f _) (positive_comp_map_proj f A)

theorem positivityPullback.restrict_id (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    (A : SequentialSpectrum.{0}) : positivityPullback.restrict (𝟙 D) A = 𝟙 _ := by
  refine Eq.trans ?_ (hoPullback.map_id _ _)
  unfold positivityPullback.restrict
  congr 1
  · exact equivariantMaps.map_id _ _
  · exact equivariantMaps.map_id _ _

theorem positivityPullback.restrict_comp {D D' D'' : PositivitySpan (GSpectrum.trivial ℤˣ)}
    (f : D ⟶ D') (g : D' ⟶ D'') (A : SequentialSpectrum.{0}) :
    positivityPullback.restrict (f ≫ g) A =
      positivityPullback.restrict g A ≫ positivityPullback.restrict f A := by
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
  unfold positivityPullback.restrict
  congr 1
  · exact equivariantMaps.map_comp_id _ _ _
  · exact equivariantMaps.map_comp_id _ _ _

/-- The maps of the homotopy pullback of a span to its two corners. -/
def corners (D : PositivitySpan (GSpectrum.trivial ℤˣ)) (A : SequentialSpectrum.{0}) :
    positivityPullback D A ⟶
      equivariantMaps D.bulk (barStarTwist A) ⊗ positiveMaps D.positive A :=
  lift (hoPullback.fst _ _) (hoPullback.snd _ _)

/-- The maps to the two corners commute with restriction along a map of spans. -/
theorem restrict_comp_corners {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    (A : SequentialSpectrum.{0}) : positivityPullback.restrict f A ≫ corners D A = corners D' A ≫
      (equivariantMaps.map f.bulk (𝟙 _) ⊗ₘ positiveMaps.restrict f.positive A) :=
  (comp_lift _ _ _).trans ((congrArg₂ lift (hoPullback.map_fst _ _ _ _ _)
    (hoPullback.map_snd _ _ _ _ _)).trans (lift_map _ _ _ _).symm)

/-- The homotopy pullback of a span with its maps to the two corners, as a functor of the span. -/
def positivitySquare (A : SequentialSpectrum.{0}) :
    (PositivitySpan (GSpectrum.trivial ℤˣ))ᵒᵖ ⥤ Arrow SSet.{0} where
  obj D := Arrow.mk (corners D.unop A)
  map f := Arrow.homMk (positivityPullback.restrict f.unop A)
    (equivariantMaps.map f.unop.bulk (𝟙 _) ⊗ₘ positiveMaps.restrict f.unop.positive A)
    (restrict_comp_corners f.unop A)
  map_id D := Arrow.hom_ext _ _ (positivityPullback.restrict_id D.unop A)
    ((congrArg₂ (· ⊗ₘ ·) (equivariantMaps.map_id _ _) (restriction_id _ _)).trans
      (id_tensorHom_id _ _))
  map_comp f g := Arrow.hom_ext _ _ (positivityPullback.restrict_comp g.unop f.unop A)
    ((congrArg₂ (· ⊗ₘ ·) (equivariantMaps.map_comp_id _ _ _)
      (restriction_comp _ _ _)).trans (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- The evaluation `Ω^σ P ∧ S^{σ-1} → Ω P`, for the trivial action on `P`. -/
def deltaEval (P : SequentialSpectrum.{0}) :
    GSpectrum.deltaTwistFunctor.obj (GSpectrum.signLoopFunctor.obj P) ⟶
      (GSpectrum.trivial ℤˣ).obj P.loop :=
  ⟨(SequentialSpectrum.loopMap P.loopCounit :), by
    exact (GSpectrum.loopMap (GSpectrum.signSphereEval ((GSpectrum.trivial ℤˣ).obj P))).hom_act⟩

/-- The evaluation is natural. -/
theorem deltaEval_naturality {P P' : SequentialSpectrum.{0}} (f : P ⟶ P') :
    GSpectrum.deltaTwistFunctor.map (GSpectrum.signLoopFunctor.map f) ≫ deltaEval P' =
      deltaEval P ≫ (GSpectrum.trivial ℤˣ).map (SequentialSpectrum.loopMap f) := by
  have h : ∀ n z, SequentialSpectrum.Hom.app P'.loopCounit n (SequentialSpectrum.Hom.app
      (SequentialSpectrum.suspensionMap (SequentialSpectrum.loopMap f)) n z) =
      SequentialSpectrum.Hom.app f n (SequentialSpectrum.Hom.app P.loopCounit n z) :=
    fun _ => Quot.ind fun _ => rfl
  exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- Smashing with `S^{σ-1}` and evaluation are compatible with the right legs of a map of spans. -/
theorem deltaTwist_proj_comm {S S' : PositivitySpan GSpectrum.signLoopFunctor} (f : S ⟶ S') :
    (GSpectrum.deltaTwistFunctor.map S.proj ≫ deltaEval S.positive) ≫
        (GSpectrum.trivial ℤˣ).map (SequentialSpectrum.loopMap f.positive) =
      GSpectrum.deltaTwistFunctor.map f.boundary ≫
        GSpectrum.deltaTwistFunctor.map S'.proj ≫ deltaEval S'.positive := by
  rw [Category.assoc, ← deltaEval_naturality, ← Category.assoc, ← Functor.map_comp,
    f.proj_comm, Functor.map_comp, Category.assoc]

/-- Smashing a span `B ← C → Ω^σ P` with `S^{σ-1}` gives a span `B^δ ← C^δ → Ω P`, with the
trivial action on `Ω P`. -/
def deltaSpan : PositivitySpan GSpectrum.signLoopFunctor ⥤
    PositivitySpan (GSpectrum.trivial ℤˣ) where
  obj S :=
    { bulk := GSpectrum.deltaTwistFunctor.obj S.bulk
      boundary := GSpectrum.deltaTwistFunctor.obj S.boundary
      positive := S.positive.loop
      incl := GSpectrum.deltaTwistFunctor.map S.incl
      proj := GSpectrum.deltaTwistFunctor.map S.proj ≫ deltaEval S.positive }
  map f :=
    { bulk := GSpectrum.deltaTwistFunctor.map f.bulk
      boundary := GSpectrum.deltaTwistFunctor.map f.boundary
      positive := SequentialSpectrum.loopMap f.positive
      incl_comm := ((CommSq.mk f.incl_comm).map GSpectrum.deltaTwistFunctor).w
      proj_comm := deltaTwist_proj_comm f }
  map_id _ := PositivitySpan.Hom.ext (GSpectrum.deltaTwistFunctor.map_id _)
    (GSpectrum.deltaTwistFunctor.map_id _) rfl
  map_comp _ _ := PositivitySpan.Hom.ext (GSpectrum.deltaTwistFunctor.map_comp _ _)
    (GSpectrum.deltaTwistFunctor.map_comp _ _) rfl

/-- The positive theories on a spectrum `P` in place of `Σᵏ MTG`, with any target `A` in place of
`Σ^{n+1} Iℤ(1)`: the maps from `P` to `A_pos`.

Convention: Definition 8.3 (ii) for any spectrum `P` in place of `Σᵏ MTG` and any `A` in place of `Σ^{n+1} Iℤ(1)`, through which alone `n`, `k`, `G` and `ρ` enter; `A_pos` is formed from this suspended spectrum `A`, so the image of (6.44) is taken after the suspension rather than before (the two commute). -/
abbrev positiveTheories (P A : SequentialSpectrum.{0}) : SSet.{0} :=
  positiveMaps P A

/-- The homotopy pullback of Definition 8.8, the right square of (8.9), for any target `A` and any
span `B ← C → Ω^σ P` of `ℤ/2`-spectra, with the trivial action on `P`: the homotopy pullback of

  `Map_{ℤ/2}(B, A^γ) → Map_{ℤ/2}(C, A^γ) ← Map(Ω P, A_pos)`

with its maps to the first space, of theories with reflection structure, and to the last, of
positive theories. A class of maps `B → A^γ` and a positive theory come from a point of it exactly
when they have the same Hermitian theory (`FurtherNotions.TheorySpaces.exists_equiv_spanTheories`). A
map of spans restricts the theories. For the first map of (8.1), such a span, the homotopy pullback
is `reflectionPositiveTheories T` (`FurtherNotions.TheorySpaces.spanTheories_obj_reflectionLift`).

Equivariant maps to `A^γ` are smashed with `S^{σ-1}`, which changes no class of maps. By (6.43)
those from `C` are read as maps to `A`, with trivial action. The right map composes with
`A_pos → A_H` and restricts along `C ∧ S^{σ-1} → Ω P`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.65, Definition 8.8, the right square of (8.9)
See more: freed-hopkins-reflection-positivity-invertible-phases p.64
Convention: the right square of (8.9) for any span `B ← C → Ω^σ P` in place of that of (8.1), `B = Σⁿ MTH_n^β`, `C ≃ Σ^{n-1} MTH_{n-1}^γ`, `Ω P ≃ Σ^{n-1} MTH_{n-1}`, and any `A` for `Σ^{n+1} Iℤ(1)`; maps from `X` to `A^γ` are given smashed with `S^{σ-1}`; its two projections are given as one map; the Hermitian corner is read by (6.43). -/
def spanTheories (A : SequentialSpectrum.{0}) :
    (PositivitySpan GSpectrum.signLoopFunctor)ᵒᵖ ⥤ Arrow SSet.{0} :=
  deltaSpan.op ⋙ positivitySquare A

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The target `Σ^{n+1} J` of theories of dimension `n = m + 1`, for `J` the spectrum `Iℤ(1)`. -/
abbrev theoryTarget (m : ℕ) (J : SequentialSpectrum.{0}) : SequentialSpectrum.{0} :=
  dimensionTarget (m + 1) J

/-- The homotopy pullback (8.9) with any spectrum `J` in place of `Iℤ(1)`. -/
def theoriesInto (L : T.ReflectionLift) (J : SequentialSpectrum.{0}) : SSet.{0} :=
  ((spanTheories (theoryTarget m J)).obj (op (L.span 0))).left

end FurtherNotions.TheorySpaces

namespace Supplements

open FurtherNotions.TheorySpaces

section SymmetryType

variable (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ)

/-- The space `I_n(G, ρ)^positive` of positive definite theories in dimension `n`, for a symmetry
type `ρ : G → O(k)`: the maps from `Σᵏ MTG` to `(Σ^{n+1} Iℤ(1))_pos`, the image of the split map
(6.44). These stand for the extended field theories, `k`-truncated, that are topological,
continuous, invertible and positive definite. This is the space of maps from `Σᵏ MTG` to
`Σ^{n+1} Iℤ(1)_pos` of Definition 8.3, so the image may be taken before the suspension
(`Supplements.positiveDefiniteTheories.exists_isWeakEquivalence`), also with the map (8.4)
(`FurtherNotions.TheorySpacesSanity.exists_equiv_positiveHermitianLines`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.54
Convention: `A_pos` is the image of (6.44) for `A = Σ^{n+1} Iℤ(1)`, taken after the suspension (the two commute), in the maps from `Bℤ/2₊` to `A`, which are `A_H` by (6.43); `Σᵏ MTG` is the loops of its shift; any `n`, `k` and group `G` with a topology. -/
def positiveDefiniteTheories : SSet.{0} :=
  spectrumMaps (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop
    (positiveLines (dimensionTarget n andersonDual))

/-- The Hermitian theories as families over `Bℤ/2` of maps from `Σᵏ MTG` to `Σ^{n+1} Iℤ(1)`, by the
identification (6.43). -/
def hermitianFamilies : SSet.{0} :=
  equivariantMaps
    ((GSpectrum.trivial ℤˣ).obj (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop)
    (familyTarget (dimensionTarget n andersonDual))

/-- The map (8.4) from the positive definite to the Hermitian theories, composition with the map
`(Σ^{n+1} Iℤ(1))_pos → (Σ^{n+1} Iℤ(1))_H`. -/
def positiveDefiniteTheories.toHermitian :
    positiveDefiniteTheories n ρ ⟶ hermitianFamilies n ρ :=
  positiveMaps.toFamily _ _

end SymmetryType

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The space `I_n(H_n)^reflection` of theories with reflection structure (8.5), the equivariant
maps from `Σⁿ MTH_n^β` to `Σ^{n+1} Iℤ(1)^γ`, both smashed with `S^{σ-1}`. -/
def reflectionTheories : SSet.{0} :=
  equivariantMaps (GSpectrum.deltaTwistFunctor.obj (T.equivariantMadsenTillmannSuspension 0))
    (barStarTwist (theoryTarget m andersonDual))

/-- The Hermitian theories on the middle `C` of the span `Σⁿ MTH_n^β ← C → Ω^σ (Σ^{n-1}
MTH_{n-1}[1])` of the first map of (8.1), smashed with `S^{σ-1}`, as families by (6.43). -/
def middleFamilies : SSet.{0} :=
  equivariantMaps (GSpectrum.deltaTwistFunctor.obj (T.reflectionLift.span 0).boundary)
    (familyTarget (theoryTarget m andersonDual))

/-- Restriction of theories with reflection structure along the left leg of the span. -/
def reflectionTheories.toMiddle : reflectionTheories T ⟶ middleFamilies T :=
  equivariantMaps.map (GSpectrum.deltaTwistFunctor.map (T.reflectionLift.span 0).incl)
    (familyEval _)

/-- Restriction of Hermitian theories along the right leg of the span, an equivalence. -/
def hermitianToMiddle : hermitianFamilies (m + 1) (T.lowerRep 0) ⟶ middleFamilies T :=
  equivariantMaps.map (GSpectrum.deltaTwistFunctor.map (T.reflectionLift.span 0).proj ≫
    deltaEval (T.reflectionLift.span 0).positive) (𝟙 _)

end Supplements

namespace FurtherNotions.TheorySpaces

open Supplements

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The space `I_n(H_n)^reflection_positive` of the topological, continuous, invertible reflection
positive theories in dimension `n = m + 1` with symmetry type `(H_n, ρ_n)`: the homotopy pullback
(8.9) of

  `I_n(H_n)^reflection → I_n(H_{n-1})^Hermitian ← I_n(H_{n-1})^positive`.

Theories with reflection structure are equivariant maps from `Σⁿ MTH_n^β` to `Σ^{n+1} Iℤ(1)^γ`.
The others are those of Definition 8.3 for `k = n - 1`, `ρ_{n-1}`; the right map is (8.4). The left
map (8.6) is composition with the first map of (8.1), the span
`Σⁿ MTH_n^β ← C → Ω^σ (Σ^{n-1} MTH_{n-1}[1])`, its right leg an equivalence. The pullback is over
the maps out of `C`; it is that of (8.9)
(`Supplements.TheorySpaces.exists_reflectionPositiveTheories_square`). The `β`-involution is that
of the only lift of (3.25); for `n ≥ 3` the space does not depend on `T`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.65
See more: freed-hopkins-reflection-positivity-invertible-phases p.70
See more: freed-hopkins-reflection-positivity-invertible-phases p.14
Convention: the symmetry type is the pair `(H, ρ)` of (2.28), which the source takes in place of `(H_n, ρ_n)`: the stabilization (2.20) is given with it (for `n ≥ 3` it exists and is unique) and yields `H_{n-1}` and the `β`-involution; (8.6) is taken as the zigzag of maps of spectra of (8.1), maps to `A^γ` smashed with `S^{σ-1}`; for `n = 1` also if `ρ₁` is not onto `O(1)`; Hermitian theories are read by (6.43). -/
def reflectionPositiveTheories : SSet.{0} :=
  hoPullback (reflectionTheories.toMiddle T)
    (positiveDefiniteTheories.toHermitian (m + 1) (T.lowerRep 0) ≫ hermitianToMiddle T)

end FurtherNotions.TheorySpaces

namespace Supplements

open FurtherNotions.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The map of (8.9) to the theories with reflection structure: it forgets positivity. -/
def reflectionPositiveTheories.toReflection :
    reflectionPositiveTheories T ⟶ reflectionTheories T :=
  hoPullback.fst _ _

end Supplements
