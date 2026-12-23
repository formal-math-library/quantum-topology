import Canon.AlgebraicTopology.OrthogonalSpace.LevelModel
import Mathlib.GroupTheory.QuotientGroup.Basic

open CategoryTheory Limits HomotopicalAlgebra
open scoped Matrix

namespace OrthogonalSpace.Sanity

/-- If the unit of `L ⊣ R` is invertible, `R` inverts every counit component. -/
theorem isIso_map_counit {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [IsIso adj.unit] (Y : D) : IsIso (R.map (adj.counit.app Y)) := by
  rw [← IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components Y)]
  infer_instance

/-- The object `ℝ²` of `ℒ`. -/
def objTwo : CoordLinearIsometryCat := ⟨2⟩

/-- Constant functors `ℒ ⥤ TopCat` are continuous. A continuity condition that is not satisfied by
the functors with identity structure maps (one demanding, say, a topology on `Y` varying with `n`)
fails here.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem isContinuous_const (T : TopCat.{0}) :
    IsContinuous ((Functor.const CoordLinearIsometryCat).obj T) := fun _ _ => continuous_snd

/-- The constant orthogonal space at `T`. -/
def constSpace (T : TopCat.{0}) : OrthogonalSpace.{0} :=
  ⟨(Functor.const _).obj T, isContinuous_const T⟩

/-- The empty orthogonal space. -/
def emptySpace : OrthogonalSpace.{0} := constSpace (TopCat.of PEmpty)

/-- The one-point orthogonal space. -/
def pointSpace : OrthogonalSpace.{0} := constSpace (TopCat.of PUnit)

/-- The morphism `∅ → ∗` of orthogonal spaces. -/
def toPoint : emptySpace ⟶ pointSpace :=
  ObjectProperty.homMk ((Functor.const _).map
    (TopCat.ofHom ⟨fun x => PEmpty.elim x, continuous_of_discreteTopology⟩))

/-- The tautological orthogonal space `ℝⁿ ↦ ℝⁿ`, `A ↦ (v ↦ A v)`. -/
def tautological : OrthogonalSpace.{0} :=
  ⟨{ obj := fun n => TopCat.of (Fin n.dim → ℝ)
     map := fun A => TopCat.ofHom ⟨fun v => Subtype.val A *ᵥ v,
       continuous_const.matrix_mulVec continuous_id⟩
     map_id := fun _ => TopCat.ext fun v => Matrix.one_mulVec v
     map_comp := fun _ _ => TopCat.ext fun v => (Matrix.mulVec_mulVec v _ _).symm },
   fun _ _ => (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd⟩

/-- The `G`-space `T` with trivial action. -/
def trivialGSpace {G : Type} [Monoid G] [TopologicalSpace G] (T : TopCat.{0}) : GSpaceCat.{0} G :=
  ⟨{ V := T, ρ := 1 }, continuous_snd⟩

/-- The map out of the empty `G`-space. -/
def fromEmptyG {G : Type} [Monoid G] [TopologicalSpace G] (Z : GSpaceCat.{0} G) :
    trivialGSpace (TopCat.of PEmpty) ⟶ Z :=
  ObjectProperty.homMk
    { hom := TopCat.ofHom ⟨fun x => PEmpty.elim x, continuous_of_discreteTopology⟩
      comm := fun _ => TopCat.ext fun x => PEmpty.elim x }

/-- The element `-1 ∈ O(1)`. -/
def negOne : Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨-1, (Matrix.mem_orthogonalGroup_iff' _ _).2 (by simp)⟩

/-- Weak equivalences interpreted as the homeomorphisms (a test instance). -/
abbrev isoWE : CategoryWithWeakEquivalences TopCat.{0} := ⟨MorphismProperty.isomorphisms _⟩

/-- Fibrations interpreted as the homeomorphisms (a test instance). -/
abbrev isoFib : CategoryWithFibrations TopCat.{0} := ⟨MorphismProperty.isomorphisms _⟩

/-- Weak equivalences interpreted as all maps (a test instance). -/
abbrev allWE : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩

/-- There is no linear isometric embedding `ℝ¹ → ℝ⁰`: catches morphisms `ℝⁿ → ℝᵏ` taken to be all
`k × n` matrices, or the isometry condition written `A Aᵀ = 1` (which the `0 × 1` matrix satisfies
vacuously).
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem isEmpty_hom_one_zero : IsEmpty ((⟨1⟩ : CoordLinearIsometryCat) ⟶ ⟨0⟩) :=
  ⟨fun f => by
    have h := congrFun (congrFun (Subtype.property f) 0) 0
    simp [Matrix.mul_apply] at h⟩

/-- Constant functors on `ℒ_P` are continuous: catches a continuity condition on `spc_m` stricter
than joint continuity of `ℒ(a, b) × Y(a) → Y(b)`.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem isContinuousOn_const (P : ObjectProperty CoordLinearIsometryCat) (T : TopCat.{0}) :
    IsContinuousOn P ((Functor.const P.FullSubcategory).obj T) := fun _ _ => continuous_snd

/-- There is no map from the one-point orthogonal space to the empty one: catches a carrier that
records invariants (a dimension, a set of levels) in place of the diagram of spaces.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem isEmpty_hom_point_empty : IsEmpty (pointSpace ⟶ emptySpace) :=
  ⟨fun f => PEmpty.elim ((f.hom.app ⟨0⟩).hom PUnit.unit)⟩

/-- `OrthogonalSpace` is Mathlib's full subcategory on the continuous functors (all natural
transformations are morphisms, none added).
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem orthogonalSpace_eq :
    OrthogonalSpace.{0} = ObjectProperty.FullSubcategory IsContinuous.{0} := rfl

/-- There is no map from the one-point `O(1)`-space to the empty one: catches a carrier recording
the action alone (a homomorphism `G → Homeo`) in place of the `G`-space.
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
theorem isEmpty_hom_point_empty_gSpace :
    IsEmpty (trivialGSpace (G := Matrix.orthogonalGroup (Fin 1) ℝ) (TopCat.of PUnit) ⟶
      trivialGSpace (TopCat.of PEmpty)) :=
  ⟨fun f => PEmpty.elim (f.hom.hom.hom PUnit.unit)⟩

/-- `GSpaceCat` is Mathlib's full subcategory of `Action TopCat G` on the continuous actions.
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
theorem gSpaceCat_eq (G : Type) [Monoid G] [TopologicalSpace G] :
    GSpaceCat.{0} G = ObjectProperty.FullSubcategory fun X : Action TopCat.{0} G =>
      Continuous fun p : G × X.V => (X.ρ p.1).hom p.2 := rfl

/-- `ℝ¹ ∈ ℒ_{≤1}` and `ℝ¹ ∉ ℒ_{≤0}`: catches the strict inequality `n < m` (which makes `sk_m`
Schwede's `sk_{m-1}`) and the reversed one.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem atMost_test : atMost 1 ⟨1⟩ ∧ ¬ atMost 0 ⟨1⟩ :=
  ⟨show ((1 : ℕ) : ℤ) ≤ 1 by norm_num, show ¬ ((1 : ℕ) : ℤ) ≤ 0 by norm_num⟩

/-- Nothing has dimension at most a negative number, so `ℒ_{≤m}` is empty for `m < 0`: catches a
`ℕ`-truncation of `m` (which would put `ℝ⁰` into `ℒ_{≤-1}`).
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem not_atMost_of_neg (m : ℤ) (hm : m < 0) (n : CoordLinearIsometryCat) : ¬ atMost m n :=
  fun h => by
    have : ((n.dim : ℕ) : ℤ) ≤ m := h
    omega

/-- The restriction of the tautological orthogonal space to `ℒ_{≤1}` still has value `ℝ¹` at
`ℝ¹`: catches a restriction that forgets the values (a constant or empty diagram).
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem restrict_obj_tautological :
    ((restrict (atMost 1)).obj tautological).obj.obj ⟨⟨1⟩, show ((1 : ℕ) : ℤ) ≤ 1 by norm_num⟩ =
      TopCat.of (Fin 1 → ℝ) := rfl

/-- On the tautological orthogonal space, `restrict` is Mathlib's `ObjectProperty.lift` of
precomposition with the inclusion `ℒ_{≤1} → ℒ`.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem restrict_tautological_eq_lift :
    (restrict (atMost 1)).obj tautological =
      (ObjectProperty.lift (IsContinuousOn.{0} (atMost 1))
        (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj (atMost 1).ι)
        fun (Y : OrthogonalSpace.{0}) a b => Y.2 a.obj b.obj).obj tautological := rfl

/-- `-1 ∈ O(1)` acts on the tautological `ℝ¹` by `v ↦ -v`: catches the trivial action on
`Y(ℝᵐ)` and an action through `A⁻¹ᵀ`-type conventions that differ in sign on non-scalars.
Catalogue: ht-not-the-functor-g-m-left-adjoint-to-evaluation-at-r-m. -/
theorem eval_tautological_neg_one :
    (((eval 1).obj tautological).obj.ρ negOne).hom (fun _ : Fin 1 => (1 : ℝ)) = fun _ => -1 := by
  change (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = fun _ => -1
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- The `O(1)`-fixed points of the tautological `ℝ¹` are `{0}`: catches fixed points that keep
every point, and a trivial action on `Y(ℝᵐ)`.
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
theorem fixedPoints_tautological
    (x : (GSpaceCat.fixedPoints Set.univ).obj ((eval 1).obj tautological)) :
    Subtype.val x = (0 : Fin 1 → ℝ) := by
  have h : (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Subtype.val x = Subtype.val x :=
    Subtype.property x negOne trivial
  funext i
  have := congrFun h i
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at this
  rw [Pi.zero_apply]
  linarith

/-- `O(m)` acts trivially on `O(m)/O(m) × T`: catches a cell that ignores `H` (the free cell
`O(m) × T`) or quotients on the wrong side.
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
theorem orbitCell_top_trivial (m : ℕ) (T : TopCat.{0}) (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    ((GSpaceCat.orbitCell (⊤ : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ))).obj T).obj.ρ A =
      𝟙 _ :=
  TopCat.ext fun _ => Prod.ext (QuotientGroup.subsingleton_quotient_top.elim _ _) rfl

/-- For the empty class, `∅ → ∗` of `O(m)`-spaces is not an `F(m)`-cofibration (it would lift
against itself). This catches a wrong formulation of the test condition, quantified over
`F(m)`, under which every map is an `F(m)`-cofibration when `F(m)` is empty.
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
theorem not_fmCofibrations_empty [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}] (m : ℕ) :
    ¬ GSpaceCat.fmCofibrations (fun _ _ _ => False) m
      (fromEmptyG (G := Matrix.orthogonalGroup (Fin m) ℝ) (trivialGSpace (TopCat.of PUnit))) := by
  intro h
  have := h (fromEmptyG (G := Matrix.orthogonalGroup (Fin m) ℝ) (trivialGSpace (TopCat.of PUnit)))
    (fun H hH => ((GlobalFamily.mem_restrict _ _ H).1 hH).2.elim)
  have sq : CommSq (𝟙 _) (fromEmptyG (G := Matrix.orthogonalGroup (Fin m) ℝ)
      (trivialGSpace (TopCat.of PUnit))) (fromEmptyG (trivialGSpace (TopCat.of PUnit))) (𝟙 _) :=
    ⟨by simp⟩
  exact PEmpty.elim (sq.lift.hom.hom.hom PUnit.unit)

/-- Restriction to `ℒ_{≤m}`, `m < 0`, is initial, since `ℒ_{≤m}` is empty: catches an `ℕ`-indexed
truncation that keeps `ℝ⁰`.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem restrict_isInitial (m : ℤ) (hm : m < 0) (Y : OrthogonalSpace.{0}) :
    Nonempty (IsInitial ((restrict (atMost m)).obj Y)) :=
  ⟨IsInitial.ofUniqueHom
    (fun _ => ObjectProperty.homMk
      { app := fun a => (not_atMost_of_neg m hm a.obj a.property).elim
        naturality := fun a => (not_atMost_of_neg m hm a.obj a.property).elim })
    (fun _ _ => ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun a => (not_atMost_of_neg m hm a.obj a.property).elim)))⟩

/-- `sk_m Y` is initial for `m < 0` (`sk_{-1} Y = ∅`): catches skeleta indexed from `sk_{-1} = Y(0)`
or a restriction that is not to `ℒ_{≤m}`.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem skeleton_isInitial_of_neg [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint]
    (m : ℤ) (hm : m < 0) (Y : OrthogonalSpace.{0}) :
    Nonempty (IsInitial ((skeleton m).obj Y)) :=
  ⟨IsInitial.ofUniqueHom
    (fun W => ((Adjunction.ofIsRightAdjoint (restrict (atMost m))).homEquiv
      ((restrict (atMost m)).obj Y) W).symm ((restrict_isInitial m hm Y).some.to _))
    (fun W _ => ((Adjunction.ofIsRightAdjoint (restrict (atMost m))).homEquiv
      ((restrict (atMost m)).obj Y) W).injective ((restrict_isInitial m hm Y).some.hom_ext _ _))⟩

/-- `i_m(ℝⁿ) : (sk_m Y)(ℝⁿ) → Y(ℝⁿ)` is a homeomorphism for `n ≤ m` when `l_m` is fully faithful
(as Schwede proves): catches `sk_m` built on `ℒ_{<m}` (then `i_m(ℝᵐ)` is not invertible) and `i_m`
not the counit of `(l_m, (-)_{≤m})`.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem skeletonι_app_isIso [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint] (m : ℤ)
    [IsIso (Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))).unit] (Y : OrthogonalSpace.{0})
    (n : CoordLinearIsometryCat) (hn : (n.dim : ℤ) ≤ m) :
    IsIso (((skeletonι m).app Y).hom.app n) := by
  have := isIso_map_counit (Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))) Y
  have h2 : IsIso ((restrict (atMost m)).map
      ((Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))).counit.app Y)).hom :=
    (inferInstance : IsIso ((ObjectProperty.ι _).map ((restrict (atMost m)).map
      ((Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))).counit.app Y))))
  exact NatIso.isIso_app_of_isIso ((restrict (atMost m)).map
    ((Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))).counit.app Y)).hom
    (⟨n, hn⟩ : (atMost m).FullSubcategory)

/-- `i_m` is the counit of Mathlib's `Adjunction.ofIsRightAdjoint` for `(l_m, (-)_{≤m})`: its
restriction is a retraction of the unit.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
theorem skeletonι_triangle [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint] (m : ℤ)
    (Y : OrthogonalSpace.{0}) :
    (Adjunction.ofIsRightAdjoint (restrict.{0} (atMost m))).unit.app ((restrict (atMost m)).obj Y)
      ≫ (restrict (atMost m)).map ((skeletonι m).app Y) = 𝟙 _ :=
  (Adjunction.ofIsRightAdjoint (restrict (atMost m))).right_triangle_components Y

/-- `L_0 Y` is empty: catches `L_m Y = (sk_m Y)(ℝᵐ)` (which is `Y(ℝ⁰)` at `m = 0`).
Catalogue: ht-def-latching-object-and-latching-map. -/
theorem latchingObject_zero_isEmpty [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint]
    (Y : OrthogonalSpace.{0}) : IsEmpty ((latchingObject 0).obj Y).obj.V :=
  ⟨fun x => PEmpty.elim
    (((skeleton_isInitial_of_neg (((0 : ℕ) : ℤ) - 1) (by norm_num) Y).some.to emptySpace).hom.app
      ⟨0⟩ x)⟩

/-- `ν_m(Y) = i_{m-1}(ℝᵐ)`: catches `ν_m` built from `sk_m` (with `L_m = (sk_m Y)(ℝᵐ)`).
Catalogue: ht-def-latching-object-and-latching-map. -/
theorem latchingMap_app [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint] (m : ℕ)
    (Y : OrthogonalSpace.{0}) :
    (latchingMap m).app Y = (eval m).map ((skeletonι ((m : ℤ) - 1)).app Y) := rfl

/-- `ν_m` is Mathlib's `Functor.whiskerRight` of `i_{m-1}` along evaluation at `ℝᵐ`.
Catalogue: ht-def-latching-object-and-latching-map. -/
theorem latchingMap_eq [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint] (m : ℕ) :
    latchingMap.{0} m = Functor.whiskerRight (skeletonι ((m : ℤ) - 1)) (eval m) := rfl

/-- `ν_m f` restricts to `f(ℝᵐ)` on `X(ℝᵐ)`: catches a relative latching map whose first leg is not
`f(ℝᵐ)`.
Catalogue: ht-def-f-cofibration-of-orthogonal-spaces. -/
theorem inl_relativeLatchingMap [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint]
    [∀ m : ℕ, HasPushouts (GSpaceCat.{0} (Matrix.orthogonalGroup (Fin m) ℝ))] (m : ℕ)
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) :
    pushout.inl _ _ ≫ relativeLatchingMap m f = (eval m).map f := by
  rw [relativeLatchingMap, pushout.inl_desc]

/-- `ν_m f` is Mathlib's `pushout.desc` of `f(ℝᵐ)` and `ν_m(Y)`.
Catalogue: ht-def-f-cofibration-of-orthogonal-spaces. -/
theorem relativeLatchingMap_eq [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint]
    [∀ m : ℕ, HasPushouts (GSpaceCat.{0} (Matrix.orthogonalGroup (Fin m) ℝ))] (m : ℕ)
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) :
    relativeLatchingMap m f =
      pushout.desc ((eval m).map f) ((latchingMap m).app Y) ((latchingMap m).naturality f).symm :=
  rfl

/-- Identities are `F`-cofibrations (their relative latching maps are isomorphisms): catches the
absolute latching map `ν_m(Y)` in place of the relative one.
Catalogue: ht-def-f-cofibration-of-orthogonal-spaces. -/
theorem fCofibrations_id [∀ m : ℤ, (restrict.{0} (atMost m)).IsRightAdjoint]
    [CategoryWithWeakEquivalences TopCat.{0}] [CategoryWithFibrations TopCat.{0}]
    [∀ m : ℕ, HasPushouts (GSpaceCat.{0} (Matrix.orthogonalGroup (Fin m) ℝ))]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (Y : OrthogonalSpace.{0}) :
    fCofibrations F (𝟙 Y) := by
  intro m A B q _
  have : IsIso (pushout.inl ((latchingMap m).app Y) ((latchingObject m).map (𝟙 Y)) ≫
      relativeLatchingMap m (𝟙 Y)) := by
    rw [relativeLatchingMap, pushout.inl_desc]; infer_instance
  have := IsIso.of_isIso_comp_left
    (pushout.inl ((latchingMap m).app Y) ((latchingObject m).map (𝟙 Y)))
    (relativeLatchingMap m (𝟙 Y))
  infer_instance

/-- For the empty class every map is an `F`-level equivalence: catches a definition that drops the
hypothesis `G ∈ F`.
Catalogue: ht-def-f-level-equivalence-of-orthogonal-spaces. -/
theorem fLevelEquivalences_empty [CategoryWithWeakEquivalences TopCat.{0}]
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) : fLevelEquivalences (fun _ _ _ => False) f :=
  fun _ _ _ h => h.elim

/-- For the empty class every map is an `F`-level fibration: catches a definition that drops the
hypothesis `G ∈ F`, or tests weak equivalences.
Catalogue: ht-def-f-level-fibration-of-orthogonal-spaces. -/
theorem fLevelFibrations_empty [CategoryWithFibrations TopCat.{0}]
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) : fLevelFibrations (fun _ _ _ => False) f :=
  fun _ _ _ h => h.elim

section IsoWE

attribute [local instance] isoWE

/-- With homeomorphisms as weak equivalences and all groups in `F`, `∅ → ∗` is not an `F`-level
equivalence: catches a vacuous condition (fixed points taken of the wrong subgroup, or the test
applied only to nontrivial `G`).
Catalogue: ht-def-f-level-equivalence-of-orthogonal-spaces. -/
theorem not_fLevelEquivalences_toPoint :
    ¬ fLevelEquivalences (fun _ _ _ => True) toPoint := by
  intro h
  have hiso : IsIso ((GSpaceCat.fixedPoints
      (Set.range (1 : PUnit →* Matrix.orthogonalGroup (Fin 0) ℝ))).map ((eval 0).map toPoint)) :=
    h PUnit trivial 0 1 (continuous_of_const fun _ _ => rfl)
  exact PEmpty.elim (Subtype.val ((inv ((GSpaceCat.fixedPoints
    (Set.range (1 : PUnit →* Matrix.orthogonalGroup (Fin 0) ℝ))).map
      ((eval 0).map toPoint))).hom ⟨PUnit.unit, fun _ _ => rfl⟩))

end IsoWE

section IsoFib

attribute [local instance] isoFib allWE

/-- With homeomorphisms as fibrations (and every map a weak equivalence), `∅ → ∗` is not an
`F`-level fibration when `F` contains the trivial group: catches a definition testing weak
equivalences instead of fibrations.
Catalogue: ht-def-f-level-fibration-of-orthogonal-spaces. -/
theorem not_fLevelFibrations_toPoint :
    ¬ fLevelFibrations (fun _ _ _ => True) toPoint := by
  intro h
  have hiso : IsIso ((GSpaceCat.fixedPoints
      (Set.range (1 : PUnit →* Matrix.orthogonalGroup (Fin 0) ℝ))).map ((eval 0).map toPoint)) :=
    h PUnit trivial 0 1 (continuous_of_const fun _ _ => rfl)
  exact PEmpty.elim (Subtype.val ((inv ((GSpaceCat.fixedPoints
    (Set.range (1 : PUnit →* Matrix.orthogonalGroup (Fin 0) ℝ))).map
      ((eval 0).map toPoint))).hom ⟨PUnit.unit, fun _ _ => rfl⟩))

end IsoFib

/-- `G_m` is left adjoint to evaluation at `ℝᵐ`: catches `G_m` not the left adjoint (a composite
such as `G_m ∘ ev_m ∘ G_m`).
Catalogue: ht-not-the-functor-g-m-left-adjoint-to-evaluation-at-r-m. -/
theorem freeFunctor_homEquiv [∀ m : ℕ, (eval.{0} m).IsRightAdjoint] (m : ℕ)
    (A : GSpaceCat.{0} (Matrix.orthogonalGroup (Fin m) ℝ)) (Y : OrthogonalSpace.{0}) :
    Nonempty (((freeFunctor m).obj A ⟶ Y) ≃ (A ⟶ (eval m).obj Y)) :=
  ⟨(Adjunction.ofIsRightAdjoint (eval m)).homEquiv A Y⟩

/-- `G_m ∅` is initial: catches `G_m` not a left adjoint.
Catalogue: ht-not-the-functor-g-m-left-adjoint-to-evaluation-at-r-m. -/
theorem freeFunctor_empty_isInitial [∀ m : ℕ, (eval.{0} m).IsRightAdjoint] (m : ℕ) :
    Nonempty (IsInitial ((freeFunctor m).obj
      (trivialGSpace (G := Matrix.orthogonalGroup (Fin m) ℝ) (TopCat.of PEmpty)))) :=
  ⟨IsInitial.ofUniqueHom
    (fun Y => ((Adjunction.ofIsRightAdjoint (eval m)).homEquiv _ Y).symm (fromEmptyG _))
    (fun Y _ => ((Adjunction.ofIsRightAdjoint (eval m)).homEquiv _ Y).injective
      (ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext fun x => PEmpty.elim x))))⟩

/-- `G_m(O(m)/H × ∂Dᵏ → O(m)/H × Dᵏ) ∈ I_F` for `H ∈ F(m)`: catches the acyclic cells `j_k` in
place of `i_k`.
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
theorem mem_generatingCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ)
    (H : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) (hH : H ∈ GlobalFamily.orthogonal F m)
    (k : ℕ) :
    generatingCofibrations F
      ((freeFunctor m).map ((GSpaceCat.orbitCell H).map (TopCat.diskBoundaryInclusion.{0} k))) :=
  MorphismProperty.ofHoms.mk (⟨m, ⟨H, hH⟩, k⟩ : Σ m : ℕ, GlobalFamily.orthogonal F m × ℕ)

/-- Mathlib's `MorphismProperty.ofHoms` of the single cell `G_m(O(m)/H × i_k)` lies in `I_F` for
`H ∈ F(m)`.
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
theorem ofHoms_le_generatingCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ)
    (H : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) (hH : H ∈ GlobalFamily.orthogonal F m)
    (k : ℕ) :
    MorphismProperty.ofHoms (fun _ : Unit =>
      (freeFunctor m).map ((GSpaceCat.orbitCell H).map (TopCat.diskBoundaryInclusion.{0} k))) ≤
      generatingCofibrations F := by
  rintro _ _ _ ⟨⟩
  exact mem_generatingCofibrations F m H hH k

/-- `G_m(O(m)/H × Dᵏ → O(m)/H × Dᵏ × [0, 1]) ∈ J_F` for `H ∈ F(m)`.
Catalogue: ht-con-generating-acyclic-cofibrations-j-f-of-the-f-level-model-str. -/
theorem mem_generatingAcyclicCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ)
    (H : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) (hH : H ∈ GlobalFamily.orthogonal F m)
    (k : ℕ) :
    generatingAcyclicCofibrations F ((freeFunctor m).map ((GSpaceCat.orbitCell H).map
      (TopCat.ofHom ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ :
        TopCat.disk k ⟶ TopCat.of (TopCat.disk.{0} k × unitInterval)))) :=
  MorphismProperty.ofHoms.mk (⟨m, ⟨H, hH⟩, k⟩ : Σ m : ℕ, GlobalFamily.orthogonal F m × ℕ)

/-- Mathlib's `MorphismProperty.ofHoms` of the single cell `G_m(O(m)/H × j_k)` lies in `J_F` for
`H ∈ F(m)`.
Catalogue: ht-con-generating-acyclic-cofibrations-j-f-of-the-f-level-model-str. -/
theorem ofHoms_le_generatingAcyclicCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ)
    (H : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) (hH : H ∈ GlobalFamily.orthogonal F m)
    (k : ℕ) :
    MorphismProperty.ofHoms (fun _ : Unit => (freeFunctor m).map ((GSpaceCat.orbitCell H).map
      (TopCat.ofHom ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ :
        TopCat.disk k ⟶ TopCat.of (TopCat.disk.{0} k × unitInterval)))) ≤
      generatingAcyclicCofibrations F := by
  rintro _ _ _ ⟨⟩
  exact mem_generatingAcyclicCofibrations F m H hH k

/-- For the empty class `I_F` is empty: catches `I_F` ranging over all closed `H ≤ O(m)`.
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
theorem generatingCofibrations_empty [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) :
    ¬ generatingCofibrations (fun _ _ _ => False) f := by
  rintro ⟨⟨m, ⟨H, hH⟩, k⟩⟩
  exact ((GlobalFamily.mem_restrict _ _ H).1 hH).2

/-- For the empty class `J_F` is empty: catches `J_F` ranging over all closed `H ≤ O(m)`.
Catalogue: ht-con-generating-acyclic-cofibrations-j-f-of-the-f-level-model-str. -/
theorem generatingAcyclicCofibrations_empty [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    {X Y : OrthogonalSpace.{0}} (f : X ⟶ Y) :
    ¬ generatingAcyclicCofibrations (fun _ _ _ => False) f := by
  rintro ⟨⟨m, ⟨H, hH⟩, k⟩⟩
  exact ((GlobalFamily.mem_restrict _ _ H).1 hH).2

/-- `O(m)` is a closed subgroup of itself, so it lies in `All(m)`: catches a class for `I^str`,
`J^str` that does not contain `O(m)` (the empty class, or one not provably containing it).
Catalogue: ht-con-generating-flat-cofibrations-i-str-of-the-strong-level-model. -/
theorem top_mem_orthogonal_all (m : ℕ) :
    (⊤ : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) ∈
      GlobalFamily.orthogonal (fun _ _ _ => True) m :=
  (GlobalFamily.mem_restrict _ _ _).2 ⟨by rw [Subgroup.coe_top]; exact isClosed_univ, trivial⟩

/-- `G_m(O(m)/O(m) × i_k) ∈ I^str`: catches `I^str` taken at a class not containing `O(m)`.
Catalogue: ht-con-generating-flat-cofibrations-i-str-of-the-strong-level-model. -/
theorem top_mem_strongGeneratingCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint] (m k : ℕ) :
    strongGeneratingCofibrations ((freeFunctor m).map ((GSpaceCat.orbitCell
      (⊤ : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ))).map
        (TopCat.diskBoundaryInclusion.{0} k))) :=
  mem_generatingCofibrations _ m ⊤ (top_mem_orthogonal_all m) k

/-- `G_m(O(m)/O(m) × j_k) ∈ J^str`: catches `J^str` taken at a class not containing `O(m)`.
Catalogue: ht-con-generating-acyclic-cofibrations-j-str-of-the-strong-level-mo. -/
theorem top_mem_strongGeneratingAcyclicCofibrations [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (m k : ℕ) :
    strongGeneratingAcyclicCofibrations ((freeFunctor m).map ((GSpaceCat.orbitCell
      (⊤ : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ))).map
        (TopCat.ofHom ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ :
          TopCat.disk k ⟶ TopCat.of (TopCat.disk.{0} k × unitInterval)))) :=
  mem_generatingAcyclicCofibrations _ m ⊤ (top_mem_orthogonal_all m) k

/-- `I_F ⊆ I^str`: catches `I^str` at a class smaller than all groups.
Catalogue: ht-con-generating-flat-cofibrations-i-str-of-the-strong-level-model. -/
theorem generatingCofibrations_le_strong [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) :
    generatingCofibrations F ≤ strongGeneratingCofibrations := by
  rintro _ _ _ ⟨⟨m, ⟨H, hH⟩, k⟩⟩
  exact mem_generatingCofibrations _ m H
    ((GlobalFamily.mem_restrict _ _ H).2 ⟨((GlobalFamily.mem_restrict _ _ H).1 hH).1, trivial⟩) k

/-- `J_F ⊆ J^str`: catches `J^str` at a class smaller than all groups.
Catalogue: ht-con-generating-acyclic-cofibrations-j-str-of-the-strong-level-mo. -/
theorem generatingAcyclicCofibrations_le_strong [∀ m : ℕ, (eval.{0} m).IsRightAdjoint]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) :
    generatingAcyclicCofibrations F ≤ strongGeneratingAcyclicCofibrations := by
  rintro _ _ _ ⟨⟨m, ⟨H, hH⟩, k⟩⟩
  exact mem_generatingAcyclicCofibrations _ m H
    ((GlobalFamily.mem_restrict _ _ H).2 ⟨((GlobalFamily.mem_restrict _ _ H).1 hH).1, trivial⟩) k

end OrthogonalSpace.Sanity
