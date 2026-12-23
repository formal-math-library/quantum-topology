/-
Tests of path replacements.
-/
import Canon.DerivedGeometry.IntegralTransform.PathReplacement
import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.FurtherTheory.DerivedGeometry.JoinedPoints
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Canon.Models.ChaoticNerve.Basic

/-!
# Tests of path replacements

A map factors through its path replacement by constant paths, which make the source a deformation
retract of the replacement over the animated algebras and a homotopy equivalence, followed by a
left fibration, which is a Kan fibration of spaces over each algebra; the map itself need not be
one.  Over each algebra the replacement is the mapping path space.  The paths run from the
projection to the image, and between two joined points of a constant prestack some point of the
replacement is no constant path.
-/

namespace DerivedGeometry.Prestack.PathReplacementSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits

variable {k : Type u} [CommRing k] {X U V : Prestack k} (g : U ⟶ V)

/-- The paths run from the projection to the image of the point of `U`. -/
theorem homotopy_ends :
    ι₀ ≫ InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom =
        Hom.points (pathReplacement.proj g) ∧
      ι₁ ≫ InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom =
        Hom.points (fibreProduct.snd (𝟙 V) g ≫ g) :=
  ⟨(InfinityCat.pathFibreProduct.ι₀_homotopy (𝟙 V : V ⟶ V).hom g.hom).trans (Category.comp_id _),
    InfinityCat.pathFibreProduct.ι₁_homotopy (𝟙 V : V ⟶ V).hom g.hom⟩

/-- The map by constant paths is a section of the projection to `U` over `g`. -/
theorem incl_proj_snd :
    pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
      pathReplacement.incl g ≫ fibreProduct.snd (𝟙 V) g = 𝟙 U := by
  constructor <;> ext1 <;> ext1
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫
      Limits.pullback.fst V.obj.hom U.obj.hom = _
    erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫
      Limits.pullback.snd V.obj.hom U.obj.hom = _
    erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
    rfl

/-- The paths of the image of `U` are constant. -/
theorem incl_homotopy :
    Hom.points (pathReplacement.incl g) ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom =
      CartesianMonoidalCategory.fst _ _ ≫ Hom.points g := by
  change Limits.pullback.lift _ _ _ ▷ Δ[1] ≫
    Limits.pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom = _
  rw [← comp_whiskerRight_assoc, Limits.pullback.lift_snd, comp_whiskerRight_assoc,
    VerticalPath.refl, VerticalPath.whiskerRight_curry_ev, whiskerRight_fst]
  rfl

/-- Constant paths make `U` a deformation retract of the replacement, over the animated
algebras: a retraction and a homotopy over constant paths of algebras from it to the identity,
constant on the constant paths. -/
theorem incl_deformationRetract :
    ∃ r : pathReplacement g ⟶ U, pathReplacement.incl g ≫ r = 𝟙 U ∧
      ∃ H : (pathReplacement g).points ⊗ Δ[1] ⟶ (pathReplacement g).points,
        H ≫ (pathReplacement g).proj =
            CartesianMonoidalCategory.fst _ _ ≫ (pathReplacement g).proj ∧
          ι₀ ≫ H = Hom.points (r ≫ pathReplacement.incl g) ∧
          ι₁ ≫ H = 𝟙 _ ∧
          Hom.points (pathReplacement.incl g) ▷ Δ[1] ≫ H =
            CartesianMonoidalCategory.fst _ _ ≫ Hom.points (pathReplacement.incl g) := by
  have hc := (incl_proj_snd g).2
  have hcp : Hom.points (pathReplacement.incl g) ≫ Hom.points (fibreProduct.snd (𝟙 V) g) =
      𝟙 U.points := congrArg Hom.points hc
  obtain ⟨H, h₀, h₁, hw, hk⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property :
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (fibreProduct.snd (𝟙 V) g)))
    (Hom.points (pathReplacement.incl g))
    (Hom.points (fibreProduct.snd (𝟙 V) g ≫ pathReplacement.incl g)) (𝟙 _)
    ((congrArg (fun m => Hom.points m) (show pathReplacement.incl g ≫ fibreProduct.snd (𝟙 V) g ≫
      pathReplacement.incl g = pathReplacement.incl g by
        rw [← Category.assoc, hc, Category.id_comp])).trans (Category.comp_id _).symm)
    ((congrArg (fun m => Hom.points m) (show (fibreProduct.snd (𝟙 V) g ≫ pathReplacement.incl g) ≫
      fibreProduct.snd (𝟙 V) g = fibreProduct.snd (𝟙 V) g by
        rw [Category.assoc, hc, Category.comp_id])).trans (Category.id_comp _).symm)
  refine ⟨fibreProduct.snd (𝟙 V) g, hc, H, ?_, h₀, h₁, hk.trans ?_⟩
  · have hs : Hom.points (fibreProduct.snd (𝟙 V) g) ≫ U.proj = (pathReplacement g).proj :=
      Hom.points_proj _
    have hsnd : Hom.points (fibreProduct.snd (𝟙 V) g ≫ pathReplacement.incl g) ≫
        Hom.points (fibreProduct.snd (𝟙 V) g) = Hom.points (fibreProduct.snd (𝟙 V) g) :=
      congrArg (fun m => Hom.points m) (show (fibreProduct.snd (𝟙 V) g ≫ pathReplacement.incl g) ≫
        fibreProduct.snd (𝟙 V) g = fibreProduct.snd (𝟙 V) g by
          rw [Category.assoc, hc, Category.comp_id])
    have hw' : H ≫ Hom.points (fibreProduct.snd (𝟙 V) g) =
        CartesianMonoidalCategory.fst _ _ ≫ Hom.points (fibreProduct.snd (𝟙 V) g) :=
      hw.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hsnd)
    exact (congrArg (H ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.proj) hw').trans ((Category.assoc _ _ _).trans
        (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hs))))
  · exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (congrArg (fun m => Hom.points m)
      (show pathReplacement.incl g ≫ fibreProduct.snd (𝟙 V) g ≫ pathReplacement.incl g =
        pathReplacement.incl g by rw [← Category.assoc, hc, Category.id_comp]))

/-- Constant paths are a homotopy equivalence on points. -/
theorem incl_isHomotopyEquivalence :
    InfinityFoundations.IsHomotopyEquivalence (Hom.points (pathReplacement.incl g)) := by
  obtain ⟨r, hr, H, -, h₀, h₁, -⟩ := incl_deformationRetract g
  have e : Hom.points (pathReplacement.incl g) ≫ Hom.points r = 𝟙 U.points :=
    congrArg Hom.points hr
  refine ⟨Hom.points r,
    ⟨{ h := CartesianMonoidalCategory.fst _ _, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩,
    ⟨{ h := H, h₀ := h₀, h₁ := h₁, rel := ?_ }⟩⟩
  · exact (ι₀_fst _).trans e.symm
  · exact ι₁_fst _
  all_goals
    ext n ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- The start of the path is a left fibration. -/
theorem leftFibrations_proj : SSet.leftFibrations (Hom.points (pathReplacement.proj g)) :=
  InfinityCat.pathFibreProduct.leftFibrations_fst_id g.hom U.property V.property

open SSet.modelCategoryQuillen in
/-- Over each algebra the start of the path is a Kan fibration between the spaces of points. -/
theorem fibration_fibre_proj (A : (animatedAlgebras k) _⦋0⦌) :
    HomotopicalAlgebra.Fibration (pullbackFibreMap (Hom.points (pathReplacement.proj g))
      (Over.w (pathReplacement.proj g).hom) (SSet.const (X := Δ[0]) A)) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration V.property A
  refine leftFibrations.fibration_of_kanComplex ?_
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (IsPullback.of_bot ?_ (pullbackFibreMap_fst _ _ _).symm (IsPullback.of_hasPullback _ _))
    (leftFibrations_proj g)
  rw [pullbackFibreMap_snd, Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-- Over each algebra the replacement is the mapping path space of the map of spaces of points: the
homotopy fibre product of the identity of the target and the map. -/
theorem exists_fibre_iso_mappingPaths (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : Limits.pullback (pathReplacement g).proj (SSet.const (X := Δ[0]) A) ≅
        HigherCat.hoPullback (𝟙 (Limits.pullback V.proj (SSet.const (X := Δ[0]) A)))
          (pullbackFibreMap (Hom.points g) (Over.w g.hom) (SSet.const A)),
      e.hom ≫ HigherCat.hoPullback.fst _ _ =
          pullbackFibreMap (Hom.points (pathReplacement.proj g)) (Over.w _) (SSet.const A) ∧
        e.hom ≫ HigherCat.hoPullback.snd _ _ =
          pullbackFibreMap (Hom.points (fibreProduct.snd (𝟙 V) g)) (Over.w _) (SSet.const A) := by
  have h : pullbackFibreMap (Hom.points (𝟙 V)) (Over.w (𝟙 V : V ⟶ V).hom)
      (SSet.const (X := Δ[0]) A) = 𝟙 _ := Limits.pullback.map_id
  have := InfinityCat.pathFibreProduct.isIso_toFibreHoPullback (𝟙 V : V ⟶ V).hom g.hom A
  rw [← h]
  refine ⟨@asIso _ _ _ _ (InfinityCat.pathFibreProduct.toFibreHoPullback _ _ A) this, ?_, ?_⟩
  · erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, HigherCat.hoPullback.mk_fst]
    rfl
  · erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, HigherCat.hoPullback.mk_snd]
    rfl

variable (k) in
/-- The map itself need not be a left fibration. -/
theorem exists_not_leftFibrations :
    ∃ (U V : Prestack k) (g : U ⟶ V), ¬ SSet.leftFibrations (Hom.points g) :=
  ⟨_, _, _, FurtherTheory.joinedPoints.not_leftFibrations_sect k true⟩

section Joined

open ChaoticNerve

variable (k) in
/-- The constant prestack with two points joined by paths both ways. -/
noncomputable def joinedPoints : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (chaotic (ULift.{u + 1} Bool)))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (have : SSet.KanComplex (chaotic (ULift.{u + 1} Bool)) :=
        HigherCat.kanComplex_nerve_codiscrete _
       InfinityFoundations.leftFibrations_toPoint _)⟩

variable (k) in
/-- One of the two points. -/
noncomputable def joinedSect (b : Bool) : point k ⟶ joinedPoints k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.lift (𝟙 _)
    (SSet.const (pt (ULift.up b))) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (Limits.pullback.lift_fst _ _ _))

variable (k) in
/-- There is a point of the fibre product of two joined points, by a path from one to the
other. -/
theorem exists_joined_point :
    Nonempty ((fibreProduct (joinedSect k false) (joinedSect k true)).points _⦋0⦌) := by
  let a := animatedAlgebras.ofAlgebra (k := k) k
  let z : (Δ[0] : SSet.{u + 1}) ⟶ Limits.pullback (point k).obj.hom (point k).obj.hom :=
    Limits.pullback.lift (SSet.const a) (SSet.const a) rfl
  let E : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (joinedPoints k).points :=
    Limits.pullback.lift (SSet.const a)
      (CartesianMonoidalCategory.snd _ _ ≫
        ofVertices (fun v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ => ULift.up (decide (v 0 = 1))))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hE : E ≫ (joinedPoints k).obj.hom = CartesianMonoidalCategory.fst _ _ ≫ SSet.const a := by
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
    rw [Limits.pullback.lift_fst, SSet.comp_const]
  refine ⟨yonedaEquiv (Limits.pullback.lift z (VerticalPath.curry _ E hE) ?_)⟩
  apply Limits.pullback.hom_ext
  · simp only [InfinityCat.imagesOfPair, Category.assoc]
    erw [Limits.pullback.lift_fst, VerticalPath.ends_fst, VerticalPath.comp_source,
      VerticalPath.whiskerRight_curry_ev, Limits.pullback.lift_fst_assoc]
    apply Limits.pullback.hom_ext
    · simp only [E, joinedSect]
      exact ((Category.assoc _ _ _).trans ((congrArg (SSet.const a ≫ ·)
        (Limits.pullback.lift_fst _ _ _)).trans (Category.comp_id _))).trans
          (((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·)
            (Limits.pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))).symm)
    · simp only [E, joinedSect]
      refine ((Category.assoc _ _ _).trans ((congrArg (SSet.const a ≫ ·)
        (Limits.pullback.lift_snd _ _ _)).trans (SSet.comp_const _ _))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (ι₀ ≫ ·) (Limits.pullback.lift_snd _ _ _))).symm)
      refine (isChaotic_chaotic _ _).1 (funext fun v => ?_)
      simp only [NatTrans.comp_app_apply]
      rw [ofVertices_app_zero]
      exact (InfinityCat.const_app_zero _ _).trans rfl
  · simp only [InfinityCat.imagesOfPair, Category.assoc]
    erw [Limits.pullback.lift_snd, VerticalPath.ends_snd, VerticalPath.comp_target,
      VerticalPath.whiskerRight_curry_ev, Limits.pullback.lift_snd_assoc]
    apply Limits.pullback.hom_ext
    · simp only [E, joinedSect]
      exact ((Category.assoc _ _ _).trans ((congrArg (SSet.const a ≫ ·)
        (Limits.pullback.lift_fst _ _ _)).trans (Category.comp_id _))).trans
          (((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·)
            (Limits.pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))).symm)
    · simp only [E, joinedSect]
      refine ((Category.assoc _ _ _).trans ((congrArg (SSet.const a ≫ ·)
        (Limits.pullback.lift_snd _ _ _)).trans (SSet.comp_const _ _))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (ι₁ ≫ ·) (Limits.pullback.lift_snd _ _ _))).symm)
      refine (isChaotic_chaotic _ _).1 (funext fun v => ?_)
      simp only [NatTrans.comp_app_apply]
      rw [ofVertices_app_zero]
      exact (InfinityCat.const_app_zero _ _).trans rfl

end Joined

variable (k) in
/-- Between two joined points some point of the replacement starts away from the image of its
point of the source. -/
theorem exists_proj_ne :
    ∃ (U V : Prestack k) (g : U ⟶ V) (w : (pathReplacement g).points _⦋0⦌),
      (Hom.points (pathReplacement.proj g)).app _ w ≠
        (Hom.points g).app _ ((Hom.points (fibreProduct.snd (𝟙 V) g)).app _ w) := by
  obtain ⟨z⟩ := exists_joined_point k
  let V₀ := joinedPoints k
  let f := joinedSect k false
  let g := joinedSect k true
  let m₁ : Limits.pullback (point k).obj.hom (point k).obj.hom ⟶
      Limits.pullback V₀.obj.hom (point k).obj.hom :=
    Limits.pullback.map _ _ _ _ f.hom.left (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Over.w f.hom).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hm₁ : InfinityCat.imagesOfPair f.hom g.hom ≫ 𝟙 _ =
      m₁ ≫ InfinityCat.imagesOfPair (𝟙 V₀.obj) g.hom := by
    rw [Category.comp_id]
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst _ _ _).trans
        ((Category.assoc _ _ _).trans ((congrArg (m₁ ≫ ·)
          ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _))).trans
          (Limits.pullback.lift_fst _ _ _))).symm
    · exact (Limits.pullback.lift_snd _ _ _).trans
        ((Category.assoc _ _ _).trans ((congrArg (m₁ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom.left)
            ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)))))).symm
  let m : (fibreProduct f g).points ⟶ (pathReplacement g).points :=
    Limits.pullback.map _ _ _ _ m₁ (𝟙 _) (𝟙 _) hm₁
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hp : m ≫ Hom.points (pathReplacement.proj g) =
      Hom.points (fibreProduct.fst f g) ≫ Hom.points f :=
    ((Limits.pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (Limits.pullback.fst _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _).symm)))
  refine ⟨_, _, g, m.app _ z, fun h => ?_⟩
  let π : V₀.points ⟶ ChaoticNerve.chaotic (ULift.{u + 1} Bool) := Limits.pullback.snd _ _
  have h0 : ∀ b w, π.app (op ⦋0⦌) ((Hom.points (joinedSect k b)).app _ w) =
      ChaoticNerve.pt (ULift.up b) := fun b w =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) w)
      (show Hom.points (joinedSect k b) ≫ π = SSet.const (ChaoticNerve.pt (ULift.up b)) from
        Limits.pullback.lift_snd _ _ _)).trans (InfinityCat.const_app_zero _ _)
  have h₁ := ((ConcreteCategory.congr_hom (NatTrans.congr_app hp _) z).symm.trans h)
  have h' := ((h0 false _).symm.trans (congrArg (π.app (op ⦋0⦌)) h₁)).trans (h0 true _)
  exact Bool.false_ne_true (congrArg (fun v => ULift.down (v.obj 0).as) h')

variable (k) in
/-- The replacement is not the source: some point of it is no constant path. -/
theorem exists_incl_not_surjective :
    ∃ (U V : Prestack k) (g : U ⟶ V) (w : (pathReplacement g).points _⦋0⦌),
      ∀ x, (Hom.points (pathReplacement.incl g)).app _ x ≠ w := by
  obtain ⟨U, V, g, w, hw⟩ := exists_proj_ne k
  refine ⟨U, V, g, w, fun x hx => hw ?_⟩
  rw [← hx]
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Hom.points (incl_proj_snd g).2) _) x
  have hp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Hom.points (incl_proj_snd g).1) _) x
  exact hp.trans (congrArg ((Hom.points g).app _) hs).symm

end DerivedGeometry.Prestack.PathReplacementSanity
