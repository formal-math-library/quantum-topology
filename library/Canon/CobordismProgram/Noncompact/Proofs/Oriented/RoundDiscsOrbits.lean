import Canon.CobordismProgram.Noncompact.Proofs.Oriented.Assembly
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCells
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FramedOrbits

/-!
# The round discs without tilt as orbits of framed points

Over a reduction `Q` of the frames to the rotations, a family of round discs without tilt has a
lift of its base points to `Q`, and along the frames of the lift the vectors of its planes.  Two
lifts differ by a family of rotations, which turns the vectors.  So the discs without tilt map to
the orbits of points of `Q` with frames, and there the faces of the discs are the caps.

## Main definitions

* `CobordismProgram.Oriented.untiltedOrbits`: the orbit of the lifts of a family of discs.

## Main results

* `CobordismProgram.Oriented.untiltedOrbits_app`: it is the class of every lift.
* `CobordismProgram.Oriented.untiltedOrbits_movedCaps`: the discs read backwards are the caps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle Canon
open Canon.Bordism HigherCat HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells framedModObj isModHom_id_framedSpace
  isModHom_framedFst isModHom_framedSnd

/-- Values of a cell which agree at the top agree at every map out of it. -/
theorem cellAt_comp_app {K K₀ : SSet.{0}} {A B : Local.Index 2 ⥤ SSet.{0}}
    (y : paramSets K (⊤ : Subfunctor cellMaps) ⟶ A) (f : A ⟶ B) (a : K₀ ⟶ K)
    {z : K₀ ⟶ B.obj cellTop} (h : a ≫ cellAt y (𝟙 cellTop) ≫ f.app cellTop = z) {e : Local.Index 2}
    (g : cellTop ⟶ e) : a ≫ cellAt y g ≫ f.app e = z ≫ B.map g := by
  subst h
  conv_lhs => rw [← Category.id_comp g, cellAt_comp]
  simp only [Category.assoc, f.naturality]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

section Data

variable {l : ℕ} {k : Fin 2 → ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}
  {s : ExtSimplex l} {β β' : OrthonormalFrameB 2 E} {v : StableTuple 2}

/-- Turning keeps a disc without tilt so. -/
theorem IsDiscData.turn_zero (h : IsDiscData p s β v 0)
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) :
    IsDiscData p s (g • β) (Canon.frameSMul g v) 0 := by
  have e : Canon.frameSMul g (0 : Fin 2 → ℝ) = 0 := funext fun j ↦ by simp [Canon.frameSMul]
  exact e ▸ h.turn g

/-- Every frame over the point of a disc without tilt presents it without tilt. -/
theorem IsDiscData.exists_untilted (h : IsDiscData p s β v 0) (hβ : β'.proj = β.proj) :
    ∃ v', IsDiscData p s β' v' 0 := by
  obtain ⟨x, b⟩ := β
  obtain ⟨x', b'⟩ := β'
  obtain rfl : x' = x := hβ
  exact ⟨_, (congrArg (IsDiscData p s · _ _) (congrArg (OrthonormalFrameB.mk x')
    (rotateBasis_frameMatrix b b'))).mp (h.turn_zero (frameMatrix b b'))⟩

end Data

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {pr : Q → X}
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, (φ q).proj = pr q)
  {L : SimplexCategoryᵒᵖ}

/-- A framed simplex presents a family of discs without tilt: at every parameter the frame of the
point and the vectors are data of the disc. -/
def IsFramedLift (p : (untiltedDiscs E : SSet.{0}).obj L) (z : (framedSpace Q).obj L) : Prop :=
  ∀ s : ExtSimplex L.unop.len, IsDiscData p.1.1 s
    (φ ((show C(ExtSimplex L.unop.len, Q) from z.1) s))
    ((show C(ExtSimplex L.unop.len, StableTuple 2) from z.2.1) s) 0

omit [ContinuousSMul SO₂ Q] in
include hpr hproj in
/-- Every family of discs without tilt has a lift. -/
theorem exists_isFramedLift (p : (untiltedDiscs E : SSet.{0}).obj L) :
    ∃ z, IsFramedLift φ p z := by
  obtain ⟨q, hq⟩ := exists_extSimplex_lift (fun b ↦ let ⟨e, he, _⟩ := hpr b; ⟨e, he⟩)
    (discBasePoints (p := p.1.1) p.2.1)
  have hdata : ∀ s, ∃ v, IsDiscData p.1.1 s (φ (q s)) v 0 := fun s ↦ by
    obtain ⟨β, v, hd⟩ := p.2.2 s
    exact hd.exists_untilted ((hproj _).trans ((hq s).trans (hd.discBasePoints_eq p.2.1)))
  choose v hv using hdata
  exact ⟨(q, ⟨(⟨v, (continuous_discData (φ.continuous.comp q.continuous) hv).1⟩ :
      C(ExtSimplex L.unop.len, StableTuple 2)),
    fun s ↦ (hv s).1.linearIndependent, exists_forall_discData_eq_zero hv⟩), hv⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hφ hpr hproj in
/-- **Two lifts differ by a family of rotations.** -/
theorem orbit_eq_of_isFramedLift {p : (untiltedDiscs E : SSet.{0}).obj L}
    {z z' : (framedSpace Q).obj L} (h : IsFramedLift φ p z) (h' : IsFramedLift φ p z') :
    (Quot.mk _ z : (orbitSSet (extComplex SO₂) (framedSpace Q)).obj L) = Quot.mk _ z' := by
  obtain ⟨g, hg⟩ := exists_continuous_smul_eq hpr
    (show C(ExtSimplex L.unop.len, Q) from z.1) (show C(ExtSimplex L.unop.len, Q) from z'.1)
    fun s ↦ by rw [← hproj, ← hproj]; exact (h s).proj_eq (h' s)
  refine Quot.sound ⟨g, Prod.ext (ContinuousMap.ext hg)
    (Subtype.ext (ContinuousMap.ext fun s ↦ ?_))⟩
  have e := (congrArg (IsDiscData p.1.1 s · _ 0) ((hφ _ _).symm.trans (congrArg φ (hg s)))).mp
    ((h s).turn_zero (Matrix.rotationGroup.inclusion 2 (g s)))
  exact (e.unique (h' s)).1

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [MulAction SO₂ Q]
  [ContinuousSMul SO₂ Q] in
/-- Restrictions of lifts are lifts. -/
theorem IsFramedLift.map {L' : SimplexCategoryᵒᵖ} {p : (untiltedDiscs E : SSet.{0}).obj L}
    {z : (framedSpace Q).obj L} (h : IsFramedLift φ p z) (f : L ⟶ L') :
    IsFramedLift φ ((untiltedDiscs E : SSet.{0}).map f p) ((framedSpace Q).map f z) :=
  fun _ ↦ (h _).spatial

/-- **A family of discs without tilt as an orbit of framed points.** -/
def untiltedOrbits :
    (untiltedDiscs E : SSet.{0}) ⟶ orbitSSet (extComplex SO₂) (framedSpace Q) where
  app _ := ↾fun p ↦ Quot.mk _ (exists_isFramedLift φ hpr hproj p).choose
  naturality _ _ f := by
    ext p
    exact orbit_eq_of_isFramedLift φ hφ hpr hproj (exists_isFramedLift φ hpr hproj _).choose_spec
      ((exists_isFramedLift φ hpr hproj p).choose_spec.map φ f)

/-- The orbit of a family of discs is the class of every lift. -/
theorem untiltedOrbits_app {p : (untiltedDiscs E : SSet.{0}).obj L}
    {z : (framedSpace Q).obj L} (h : IsFramedLift φ p z) :
    (untiltedOrbits φ hφ hpr hproj).app L p = Quot.mk _ z :=
  orbit_eq_of_isFramedLift φ hφ hpr hproj (exists_isFramedLift φ hpr hproj p).choose_spec h

/-- At the top of the shape the caps over the orbit of a family of discs are the discs, read
backwards. -/
theorem untiltedOrbits_cellAt :
    untiltedOrbits φ hφ hpr hproj ≫
        cellAt (revCapOrbits (snd (extComplex Q) (frameParams 2))) (𝟙 cellTop) ≫
        ((forgetFrameMinimum Q).app (backIndex.obj cellTop) ≫
          (rotMinimumToClasses φ hφ).app (backIndex.obj cellTop)) =
      SSet.Subcomplex.homOfLE (untiltedDiscs_le E) ≫ (roundDiscs E).ι ≫
        (noncompactToClasses E).app cellTop := by
  ext L p
  obtain ⟨⟨q, v⟩, h⟩ := exists_isFramedLift φ hpr hproj p
  show ((rotMinimumToClasses φ hφ).app (backIndex.obj cellTop)).app L
      (((forgetFrameMinimum Q).app (backIndex.obj cellTop)).app L
        (((revCapOrbits (snd (extComplex Q) (frameParams 2))).app cellTop).app L
          (⟨𝟙 cellTop, trivial⟩, (untiltedOrbits φ hφ hpr hproj).app L p))) = _
  rw [untiltedOrbits_app φ hφ hpr hproj h]
  let c : C(Canon.TopologicalSimplex L.unop.len, Fin 2 → ℝ) := ContinuousMap.const _ 0
  have hu := linearIndependent_stdFrames v
  have hN := stdFrames_eq_zero v
  have hc : ∀ s, c s 0 ^ 2 + c s 1 ^ 2 ≤ 1 := fun s ↦ by simp [c]
  refine Eq.trans ?_ (strNcToUpper_app_eq_discAtTop φ hφ hu hN hc ⟨p.1, p.2.1⟩ q
    fun s ↦ h (stdToExt s)).symm
  show ((rotMinimumToClasses φ hφ).app cellTop).app L
      ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) cellTop).app L
        ((minimumCapCells.app cellTop).app L
          (cellTopIso.inv ≫ (show cellTop ⟶ cellTop from backIndex.map (𝟙 cellTop)), v), q)) = _
  refine congrArg (fun m ↦ ((rotMinimumToClasses φ hφ).app cellTop).app L
    ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) cellTop).app L
      (m, q))) ?_
  refine Eq.trans (congrArg (fun f ↦ (minimumCapCells.app cellTop).app L (f, v)) ?_)
    (discAtTop_eq_minimumCapCells hu hN hc v (fun _ ↦ rfl) fun _ ↦ rfl).symm
  exact (congrArg (cellTopIso.inv ≫ ·) (backIndex.map_id cellTop)).trans (Category.comp_id _)

/-- **The discs without tilt read backwards are the caps over their orbits.** -/
theorem untiltedOrbits_movedCaps :
    (Functor.const (Ends × UnitalArrowShape)).map (untiltedOrbits φ hφ hpr hproj) ≫
        pushFamily (movedCaps (snd (extComplex Q) (frameParams 2)) (forgetFrameMinimum Q))
          (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) =
      comparedFamily (roundDiscFaces E) (noncompactToClasses E)
        (SSet.Subcomplex.homOfLE (untiltedDiscs_le E)) := by
  refine NatTrans.ext (funext fun w ↦ ?_)
  have h := cellAt_comp_app (revCapOrbits (snd (extComplex Q) (frameParams 2)))
    (Functor.whiskerLeft backIndex (forgetFrameMinimum Q) ≫
      Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ))
    (untiltedOrbits φ hφ hpr hproj) (untiltedOrbits_cellAt φ hφ hpr hproj) (topHom w)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (untiltedOrbits φ hφ hpr hproj ≫ ·) (Category.assoc _ _ _)
  · exact ((Category.assoc _ _ _).trans (congrArg
      (SSet.Subcomplex.homOfLE (untiltedDiscs_le E) ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((roundDiscs E).ι ≫ ·)
          ((noncompactToClasses E).naturality (topHom w)).symm).trans
            (Category.assoc _ _ _).symm))))

end CobordismProgram.Oriented

end
