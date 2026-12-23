import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Local
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedVertexFibre
import Canon.Lemmas.FusionFieldTheory.Rotation.FibreMap
import Canon.Lemmas.HigherCat.BaseChange

/-!
# Coloured curves with continuous parameters

The boundary circles of a family of discs move continuously, so they are curves with coloured
framings rather than smooth curves paired with colours.  The rotations act on the colours,
products with the interval are equivariant, and comparison with the smooth curves is a weak
equivalence of theories which respects the theories that forget the colours.  So the homotopy
fibre over such a theory may be taken in either model.

## Main definitions

* `FusionFieldTheory.RotationSphere.fieldProduct`: products with the interval.
* `FusionFieldTheory.RotationSphere.forgetColour`: coloured curves without their colours.
* `FusionFieldTheory.RotationSphere.restrictFields C`: restriction of theories to coloured curves.
* `FusionFieldTheory.RotationSphere.forgetColourTheory C`: theories that forget the colours.
* `FusionFieldTheory.RotationSphere.fibreComparison C u`: the comparison of the fibres.

## Main results

* `FusionFieldTheory.RotationSphere.isWeakEquivalence_toSmoothTheory`,
  `isWeakEquivalence_smoothTheory`: the two comparisons of theories.
* `FusionFieldTheory.RotationSphere.isModHom_restrictFields`, `smulApp_forgetColourTheory`.
* `FusionFieldTheory.RotationSphere.isWeakEquivalence_fibreComparison`,
  `isModHom_fibreComparison`: the fibres agree, equivariantly.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (stdRestrict)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredPairing colouredFrameType
  colouredFields suspFrame suspension)
open CobordismLow.DimensionOne (toContBord framesFieldIso)
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory.RotationSphere

open FusionFieldTheory.TwoDim

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom

section Colours

variable {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

/-- A family of coloured curves with its colours rotated parameter by parameter. -/
def rotateColours (g : C(Canon.TopologicalSimplex a.len, Matrix.rotationGroup 2))
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a) :
    StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a :=
  let φ : TangentField (colouredFrameType Directions) σ.family.total := σ.str
  ⟨σ.family, ({
    value := fun p ↦ ((φ.value p).1, g p.1.2 • (φ.value p).2)
    continuous_value := φ.continuous_value.fst.prodMk
      ((g.continuous.comp (continuous_snd.comp continuous_subtype_val)).smul
        φ.continuous_value.snd)
    isAdmissible := fun p ↦ ⟨(φ.isAdmissible p).1, trivial⟩ } :
    TangentField (colouredFrameType Directions) σ.family.total)⟩

/-- The trivial rotation changes no colour. -/
theorem rotateColours_one
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a) :
    rotateColours (ContinuousMap.const _ 1) σ = σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
    Prod.ext rfl (one_smul (Matrix.rotationGroup 2) _)

/-- Rotations of colours in succession multiply. -/
theorem rotateColours_mul (g h : C(Canon.TopologicalSimplex a.len, Matrix.rotationGroup 2))
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a) :
    rotateColours ⟨fun s ↦ g s * h s, g.continuous.mul h.continuous⟩ σ =
      rotateColours g (rotateColours h σ) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (mul_smul _ _ _)

/-- Rotations of colours commute with reindexing, the rotations pulled back. -/
theorem rotateColours_reindex {m' : ℕ} {k' : Fin 1 → ℕ}
    (g : C(Canon.TopologicalSimplex b.len, Matrix.rotationGroup 2))
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k b)
    (φ : Fin m → Option (Fin m')) (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    rotateColours (g.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ r f) =
      (rotateColours g σ).reindex φ r f :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

end Colours

/-- The rotations act on the coloured curves through their colours. -/
@[reducible]
def colouredFieldsModObj (d : CobordismLow.Local.Index 2) :
    ModObj planeRotations ((colouredFields Directions).obj d) where
  smul :=
    { app := fun L ↦ ↾fun z ↦
        rotateColours (a := L.unop) (stdRestrict (P := Matrix.rotationGroup 2) z.1) z.2
      naturality := fun L L' f ↦ by
        ext ⟨g, σ⟩
        exact (congrArg (fun w ↦ rotateColours (a := L'.unop) w _)
          (CobordismLow.stdRestrict_map (P := Matrix.rotationGroup 2) g f.unop)).trans
            (rotateColours_reindex (stdRestrict (P := Matrix.rotationGroup 2) g) σ some
              (fun _ ↦ OrderHom.id) f.unop) }
  one_smul := by
    ext L ⟨u, σ⟩
    exact rotateColours_one σ
  mul_smul := by
    ext L ⟨⟨g, h⟩, σ⟩
    exact rotateColours_mul (stdRestrict (P := Matrix.rotationGroup 2) g)
      (stdRestrict (P := Matrix.rotationGroup 2) h) σ

attribute [local instance] colouredFieldsModObj

/-- The maps of the coloured curves are equivariant. -/
theorem colouredFieldsIsModHom (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    IsModHom planeRotations ((colouredFields Directions).map f) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g σ ↦ ?_
  change ((fieldBord (colouredFrameType Directions)).map (forgetLast.map f)).app L _ =
    rotateColours (a := L.unop) (stdRestrict (P := Matrix.rotationGroup 2) g)
      (((fieldBord (colouredFrameType Directions)).map (forgetLast.map f)).app L σ)
  rw [CobordismLow.Opens.fieldBord_map_apply, CobordismLow.Opens.fieldBord_map_apply]
  refine (rotateColours_reindex (stdRestrict (P := Matrix.rotationGroup 2) g) σ _ _
    (𝟙 L.unop)).symm.trans ?_
  have e : (stdRestrict (P := Matrix.rotationGroup 2) g).comp
      (Canon.TopologicalSimplex.map (𝟙 L.unop)) = stdRestrict (P := Matrix.rotationGroup 2) g := by
    rw [Canon.TopologicalSimplex.map_id]
    exact ContinuousMap.comp_id _
  rw [e]

attribute [local instance] colouredFieldsIsModHom

/-- Products of coloured curves with the interval, as bordisms with a frame as field. -/
def fieldProduct : colouredFields Directions ⟶ fieldBord (frameType 2 2) :=
  suspension ≫ (framesIso 2).hom

/-- Products with the interval turn rotated colours into rotated frames. -/
theorem isModHom_fieldProduct (d : CobordismLow.Local.Index 2) :
    IsModHom planeRotations (fieldProduct.app d) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ g _ ↦ StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦
    suspFrame_rotateDirection (stdRestrict (P := Matrix.rotationGroup 2) g p.2) _ _

/-- Smooth coloured curves as coloured curves with continuous parameters. -/
def smoothToColoured : curveSource ⟶ colouredFields Directions :=
  Functor.whiskerLeft forgetLast (colouredPairing Directions)

/-- The smooth coloured curves map equivariantly to the coloured curves. -/
theorem isModHom_smoothToColoured (d : CobordismLow.Local.Index 2) :
    IsModHom planeRotations (smoothToColoured.app d) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ ↦
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl rfl

/-- Products of smooth coloured curves are products of coloured curves. -/
theorem smoothToColoured_fieldProduct : smoothToColoured ≫ fieldProduct = curveProduct := rfl

/-- Coloured curves without their colours. -/
def forgetColour :
    colouredFields Directions ⟶ forgetLast ⋙ fieldBord (frameType 1 1) :=
  Functor.whiskerLeft forgetLast
    (fieldBordMap ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h.1)

/-- Smooth framed curves as curves with continuous parameters. -/
def continuousCurves :
    forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1) ⟶
      forgetLast ⋙ fieldBord (frameType 1 1) :=
  Functor.whiskerLeft forgetLast (toContBord ≫ framesFieldIso.hom)

/-- Forgetting the colours commutes with the comparisons. -/
theorem smoothToColoured_forgetColour :
    smoothToColoured ≫ forgetColour =
      Functor.whiskerLeft forgetLast
          (fst (Functor.uncurry.obj (PBordFrGamma 1 1))
              ((Functor.const _).obj directionSimplices)) ≫
        continuousCurves := by
  ext d L ⟨x, v⟩
  exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦
    congrArg Prod.fst (CobordismLow.Slices.value_colouredPairing Directions (forgetLast.obj d) L x v
      ⟨p, hp⟩)

/-- Forgetting the colours ignores rotations. -/
theorem forgetColour_smulApp (d : CobordismLow.Local.Index 2) (L : SimplexCategoryᵒᵖ)
    (g : planeRotations.obj L) (σ : ((colouredFields Directions).obj d).obj L) :
    (forgetColour.app d).app L (smulApp planeRotations ((colouredFields Directions).obj d) g σ) =
      (forgetColour.app d).app L σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The rotations act on theories of coloured curves. -/
@[reducible]
def fieldTheoryModObj :
    ModObj planeRotations
      (coherentNat (colouredFields Directions) (Functor.uncurry.obj C)) :=
  coherentNat.modObj planeRotations _ _

/-- Restriction of theories to coloured curves with continuous parameters. -/
def restrictFields :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⟶
      coherentNat (colouredFields Directions) (Functor.uncurry.obj C) :=
  coherentNat.precomp fieldProduct _

/-- Theories of curves as theories of coloured curves that forget the colours. -/
def forgetColourTheory :
    coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C) ⟶
      coherentNat (colouredFields Directions) (Functor.uncurry.obj C) :=
  coherentNat.precomp forgetColour _

/-- Theories of coloured curves restricted to the smooth ones. -/
def toSmoothTheory :
    coherentNat (colouredFields Directions) (Functor.uncurry.obj C) ⟶
      coherentNat curveSource (Functor.uncurry.obj C) :=
  coherentNat.precomp smoothToColoured _

/-- Theories of curves restricted to the smooth ones. -/
def smoothTheory :
    coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C) ⟶
      coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)) (Functor.uncurry.obj C) :=
  coherentNat.precomp continuousCurves _

/-- Restriction to smooth coloured curves is restriction to coloured curves and then to smooth
ones. -/
theorem restrictFields_toSmoothTheory :
    restrictFields C ≫ toSmoothTheory C = restrictCurves C := by
  rw [restrictFields, toSmoothTheory, ← coherentNat.precomp_comp, smoothToColoured_fieldProduct,
    restrictCurves]

/-- Forgetting the colours commutes with restriction to smooth curves. -/
theorem forgetColourTheory_toSmoothTheory :
    forgetColourTheory C ≫ toSmoothTheory C = smoothTheory C ≫ constantColour C := by
  rw [forgetColourTheory, toSmoothTheory, smoothTheory, constantColour,
    ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, smoothToColoured_forgetColour]

/-- **Restriction to coloured curves is equivariant for the rotations.** -/
theorem isModHom_restrictFields :
    letI := planeTheoryModObj C
    letI := fieldTheoryModObj C
    IsModHom planeRotations (restrictFields C) := by
  have := isModHom_fieldProduct
  exact CobordismLow.PairOrbit.isModHom_precomp (G := planeRotations) fieldProduct _

/-- Restriction to smooth coloured curves is equivariant for the rotations. -/
theorem isModHom_toSmoothTheory :
    letI := fieldTheoryModObj C
    letI := curveTheoryModObj C
    IsModHom planeRotations (toSmoothTheory C) := by
  have := isModHom_smoothToColoured
  exact CobordismLow.PairOrbit.isModHom_precomp (G := planeRotations) smoothToColoured _

/-- **A theory that forgets the colours is fixed by the rotations.** -/
theorem smulApp_forgetColourTheory {L : SimplexCategoryᵒᵖ} (g : planeRotations.obj L)
    (φ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)).obj L) :
    letI := fieldTheoryModObj C
    smulApp planeRotations (coherentNat (colouredFields Directions) (Functor.uncurry.obj C)) g
        ((forgetColourTheory C).app L φ) = (forgetColourTheory C).app L φ := by
  refine Subtype.ext (funext fun j ↦ funext fun σ ↦ ?_)
  ext c ⟨x, a, k⟩
  exact congrArg (fun y ↦ (φ.1 j σ).app c (y, a, k)) (forgetColour_smulApp _ _ _ x)

/-- The vertices that forget the colours are fixed by the rotations. -/
theorem smulApp_forgetColourTheory_vertex
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c) :
    letI := fieldTheoryModObj C
    smulApp planeRotations (coherentNat (colouredFields Directions) (Functor.uncurry.obj C)) g
        ((coherentNat (colouredFields Directions) (Functor.uncurry.obj C)).map
          (c.unop.const ⦋0⦌ 0).op ((forgetColourTheory C).app (op ⦋0⦌) u)) =
      (coherentNat (colouredFields Directions) (Functor.uncurry.obj C)).map
        (c.unop.const ⦋0⦌ 0).op ((forgetColourTheory C).app (op ⦋0⦌) u) := by
  rw [← NatTrans.naturality_apply]
  exact smulApp_forgetColourTheory C g _

variable {C}

/-- Coherent transformations into a complete target restrict along maps whose restriction on
mapping spaces is a weak equivalence by weak equivalences. -/
theorem isWeakEquivalence_toSmoothTheory (hC : IsSymmetricMonoidalComplete C) :
    HigherCat.IsWeakEquivalence (toSmoothTheory C) := by
  rw [toSmoothTheory, Bridge.precomp_eq]
  refine (isWeakEquivalence_of_isIso _).comp
    (HigherCat.IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _))
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.Slices.isWeakEquivalence_precomp_toFields hC)

/-- Restriction of theories of curves to smooth curves is a weak equivalence. -/
theorem isWeakEquivalence_smoothTheory (hC : IsSymmetricMonoidalComplete C) :
    HigherCat.IsWeakEquivalence (smoothTheory C) :=
  Bridge.isWeakEquivalence_precomp (G := Functor.uncurry.obj C)
    (fun _ ↦ (CobordismLow.DimensionOne.isWeakEquivalence_toContBord_app _).comp
      (isWeakEquivalence_of_isIso _))
    fun d ↦ (hC.2 d.1).2.1 d.2.unop

variable (C)

/-- The homotopy fibre of restriction to coloured curves over the theory `u` without colours. -/
abbrev fieldsFibre
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.{0} :=
  hoPullback (restrictFields C)
    (SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) :
      Δ[0] ⟶ coherentNat (colouredFields Directions) (Functor.uncurry.obj C))

/-- The rotations act on the fibre over a theory without colours. -/
@[reducible]
def fieldsFibreModObj
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    ModObj planeRotations (fieldsFibre C u) :=
  letI := planeTheoryModObj C
  letI := fieldTheoryModObj C
  haveI := isModHom_restrictFields C
  fixedVertexFibreModObj (restrictFields C) _ (smulApp_forgetColourTheory_vertex C u)

/-- The restriction of a theory without colours is the theory of constant colour of the
restriction. -/
theorem const_toSmoothTheory
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    (SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) : Δ[0] ⟶ _) ≫ toSmoothTheory C =
      𝟙 Δ[0] ≫ SSet.const
        ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u)) := by
  rw [SSet.const_comp, Category.id_comp]
  exact congrArg SSet.const
    (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) u) (forgetColourTheory_toSmoothTheory C))

/-- The comparison of the fibres in the two models of coloured curves. -/
def fibreComparison
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    fieldsFibre C u ⟶ constantFibre C ((smoothTheory C).app (op ⦋0⦌) u) :=
  hoPullback.map (𝟙 _) (𝟙 _) (toSmoothTheory C)
    (by rw [Category.id_comp]; exact restrictFields_toSmoothTheory C) (const_toSmoothTheory C u)

/-- **The two models have the same fibres.** -/
theorem isWeakEquivalence_fibreComparison (hC : IsSymmetricMonoidalComplete C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreComparison C u) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have := Bridge.kanComplex_coherentNat curveSource hK
  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  exact isWeakEquivalence_hoPullback_map_base (isWeakEquivalence_toSmoothTheory hC) _ _

/-- **The comparison of the fibres is equivariant**, so it carries orbits to orbits. -/
theorem isModHom_fibreComparison
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    letI := fieldsFibreModObj C u
    letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
    IsModHom planeRotations (fibreComparison C u) := by
  let _ := planeTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := curveTheoryModObj C
  let _ := pointModObj planeRotations
  have := isModHom_restrictFields C
  have := isModHom_restrictCurves C
  have := isModHom_toSmoothTheory C
  have := isModHom_const_of_fixed _ (smulApp_forgetColourTheory_vertex C u)
  have := isModHom_const_of_fixed _
    (smulApp_constantColour_vertex C ((smoothTheory C).app (op ⦋0⦌) u))
  have := CobordismLow.isModHom_id (G := planeRotations)
    (P := coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C))
  have := CobordismLow.isModHom_id (G := planeRotations) (P := (Δ[0] : SSet.{0}))
  exact Rotation.isModHom_hoPullback_map (G := planeRotations) (𝟙 _) (𝟙 _) (toSmoothTheory C) _ _

end FusionFieldTheory.RotationSphere
