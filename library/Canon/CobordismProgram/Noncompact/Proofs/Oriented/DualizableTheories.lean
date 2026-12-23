import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismLow.DimensionOne
import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismProgram.Noncompact.Proofs.Assembly.Lifts
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.Assembly
import Canon.CobordismProgram.Noncompact.Proofs.Slices.ColouredTheories
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Oriented theories in dimension one are dualizable objects

The objects and 1-morphisms of the noncompact part of the oriented surfaces have the theories of
the orbits of the surfaces without critical points.  These surfaces are products of framed curves
coloured by the direction of the last time, and turning the point turns this direction once
around.  So over a weakly contractible bundle of the rotations such a theory is its value at one
point, a dualizable object of the truncation of the target.

## Main definitions

* `CobordismProgram.Oriented.turnedCell x`: the translates of a cell.
* `CobordismProgram.Oriented.secondColumn`: the direction of the last time of a turned point.
* `CobordismProgram.Oriented.pointClasses p`: framed points with the classes of one frame.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_precomp_turnedCell_labelledPoint`
* `CobordismProgram.Oriented.exists_equivalence_evalAt_orbitPoint`: the theories on the orbits.
* `CobordismProgram.Oriented.exists_equivalence_dualizableTheories`: the theories in dimension
  one.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord
open CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Framed (labelledPoint)
open CobordismLow.DimensionTwo.Generation (noCriticalSub)
open CobordismLow.Slices (Directions elementMap pointColours toFields curveMap)
open CobordismGeneral.Values (revIndex)

noncomputable section

namespace CobordismProgram.Oriented

section Translates

variable {G : SSet.{0}} [GrpObj G] {N : ℕ} {F : Local.Diagram N} [∀ d, ModObj G (F.obj d)]
  [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (F.map f)]

/-- **The translates of a cell**: the map out of the simplices of the group times its index. -/
def turnedCell {d₀ : Local.Index N} (x : (F.obj d₀) _⦋0⦌) :
    Local.corep d₀ ⋙ tensorRight G ⟶ F where
  app d :=
    { app := fun L ↦ ↾fun z ↦ smulApp G (F.obj d) z.2 (((elementMap x).app d).app L z.1)
      naturality := fun L L' f ↦ by
        ext ⟨a, g⟩
        refine Eq.trans ?_ (map_smulApp G (F.obj d) f g _).symm
        exact congrArg (smulApp G (F.obj d) (G.map f g))
          (NatTrans.naturality_apply ((elementMap x).app d) f a) }
  naturality d d' f := by
    ext L ⟨a, g⟩
    refine Eq.trans ?_ (CobordismLow.app_smulApp (F.map f) g _).symm
    exact congrArg (smulApp G (F.obj d') g)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((elementMap x).naturality f) L) a)

/-- Moving everything by one vertex of the group. -/
def translateBy (g₀ : G _⦋0⦌) : F ⟶ F where
  app d :=
    { app := fun L ↦ ↾fun y ↦
        smulApp G (F.obj d) (G.map (SimplexCategory.const L.unop ⦋0⦌ 0).op g₀) y
      naturality := fun L L' f ↦ by
        ext y
        refine Eq.trans ?_ (map_smulApp G (F.obj d) f _ y).symm
        refine congrArg (fun g ↦ smulApp G (F.obj d) g ((F.obj d).map f y)) ?_
        exact (congrArg (fun k : op ⦋0⦌ ⟶ L' ↦ G.map k g₀) (congrArg Quiver.Hom.op
          (Subsingleton.elim _ _))).trans (Functor.map_comp_apply G _ _ g₀) }
  naturality d d' f := by
    ext L y
    exact (CobordismLow.app_smulApp (F.map f) _ y).symm

/-- Moving by a vertex is inverted by moving by its inverse. -/
theorem translateBy_comp {a b : G _⦋0⦌} (h : mulApp G b a = oneApp G (op ⦋0⦌)) :
    translateBy (F := F) a ≫ translateBy b = 𝟙 F := by
  ext d L y
  refine (mulApp_smulApp G (F.obj d) _ _ y).symm.trans ?_
  rw [← map_mulApp, h, map_oneApp, oneApp_smulApp]
  rfl

omit [∀ d, ModObj G (F.obj d)] [∀ (d d' : Local.Index N) (f : d ⟶ d'), IsModHom G (F.map f)]
  [GrpObj G] in
/-- A map out of simplices times a cell is fixed by its values at the cell. -/
theorem corep_hom_ext {d₀ : Local.Index N} {K : SSet.{0}}
    {t t' : Local.corep d₀ ⋙ tensorRight K ⟶ F}
    (h : ∀ L (z : ((Local.corep d₀).obj d₀ ⊗ K).obj L), z.1 = 𝟙 d₀ →
      (t.app d₀).app L z = (t'.app d₀).app L z) :
    t = t' := by
  ext d L ⟨a, g⟩
  have e : ∀ s : Local.corep d₀ ⋙ tensorRight K ⟶ F,
      (s.app d).app L ⟨a, g⟩ = (F.map a).app L ((s.app d₀).app L ⟨𝟙 d₀, g⟩) := fun s ↦
    (congrArg (fun b : d₀ ⟶ d ↦ (s.app d).app L ⟨b, g⟩) (Category.id_comp a).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (s.naturality a) L) ⟨𝟙 d₀, g⟩)
  exact (e t).trans ((congrArg _ (h L ⟨𝟙 d₀, g⟩ rfl)).trans (e t').symm)

end Translates

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom rotNoCriticalModObj rotNoCriticalIsModHom

/-- The second column of a rotation: the direction of the last time on the turned standard
frame. -/
def secondColumn : C(SO₂, Directions) where
  toFun g := ⟨fun i ↦ g.1.1 i 1, fun h ↦ by
    have e := orthogonal_columns g.1 1 1
    simp [congrFun h 0, congrFun h 1] at e⟩
  continuous_toFun := (continuous_pi fun i ↦
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i 1).subtype_mk _

/-- A rotation is fixed by its second column. -/
theorem apply_zero_eq_of_rotation (g : SO₂) : g.1.1 0 0 = g.1.1 1 1 ∧ g.1.1 1 0 = -g.1.1 0 1 := by
  have hd : g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using (show Matrix.det g.1.1 = 1 from g.2)
  have h00 := orthogonal_columns g.1 0 0
  have h01 := orthogonal_columns g.1 0 1
  have h11 := orthogonal_columns g.1 1 1
  simp at h00 h01 h11
  constructor
  · linear_combination g.1.1 1 1 * h00 - g.1.1 1 0 * h01 - g.1.1 0 0 * hd
  · linear_combination -g.1.1 0 1 * h00 + g.1.1 0 0 * h01 - g.1.1 1 0 * hd

/-- **The rotations are the directions, up to homotopy.** -/
theorem exists_homotopyEquiv_secondColumn :
    ∃ e : ContinuousMap.HomotopyEquiv SO₂ Directions, e.toFun = secondColumn := by
  let r : Directions → ℝ := fun b ↦ Real.sqrt (b.1 0 ^ 2 + b.1 1 ^ 2)
  have hpos : ∀ b, 0 < r b := fun b ↦ Real.sqrt_pos.2 (CobordismLow.Slices.sq_add_sq_pos b)
  have hsq : ∀ b, r b ^ 2 = b.1 0 ^ 2 + b.1 1 ^ 2 := fun b ↦
    Real.sq_sqrt (CobordismLow.Slices.sq_add_sq_pos b).le
  let M : Directions → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦
    !![b.1 1 / r b, b.1 0 / r b; -(b.1 0 / r b), b.1 1 / r b]
  have h1 : ∀ b, (b.1 1 / r b) * (b.1 1 / r b) + (b.1 0 / r b) * (b.1 0 / r b) = 1 := fun b ↦ by
    have := (hpos b).ne'
    field_simp
    linarith [hsq b]
  have hO : ∀ b, M b ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun b ↦ by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [h1 b]
  have hdet : ∀ b, (⟨M b, hO b⟩ : O₂) ∈ SO₂ := fun b ↦ by
    show Matrix.det (M b) = 1
    simp [M, Matrix.det_fin_two]
    linarith [h1 b]
  have hc : ∀ i, Continuous fun b : Directions ↦ b.1 i := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  have hrc : Continuous r := ((hc 0).pow 2 |>.add ((hc 1).pow 2)).sqrt
  have hdiv : ∀ i, Continuous fun b : Directions ↦ b.1 i / r b := fun i ↦
    (hc i).div hrc fun b ↦ (hpos b).ne'
  let back : C(Directions, SO₂) := ⟨fun b ↦ ⟨⟨M b, hO b⟩, hdet b⟩,
    ((continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [M]
      exacts [hdiv 1, hdiv 0, (hdiv 0).neg, hdiv 1]).subtype_mk _).subtype_mk _⟩
  have hleft : back.comp secondColumn = ContinuousMap.id _ := ContinuousMap.ext fun g ↦ by
    obtain ⟨h00, h10⟩ := apply_zero_eq_of_rotation g
    have hr : r (secondColumn g) = 1 := by
      have e := orthogonal_columns g.1 1 1
      simp at e
      show Real.sqrt (g.1.1 0 1 ^ 2 + g.1.1 1 1 ^ 2) = 1
      rw [show g.1.1 0 1 ^ 2 + g.1.1 1 1 ^ 2 = 1 by linarith [e, sq (g.1.1 0 1), sq (g.1.1 1 1)],
        Real.sqrt_one]
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    show M (secondColumn g) i j = g.1.1 i j
    fin_cases i <;> fin_cases j <;> simp [M, hr] <;> simp [secondColumn, h00, h10]
  let scale : unitInterval × Directions → ℝ := fun z ↦ (1 - (z.1 : ℝ)) / r z.2 + (z.1 : ℝ)
  have hscale : ∀ z, 0 < scale z := fun z ↦ by
    rcases eq_or_lt_of_le z.1.2.2 with h | h
    · simp [scale, h]
    · exact add_pos_of_pos_of_nonneg (div_pos (by linarith) (hpos _)) z.1.2.1
  let H : ContinuousMap.Homotopy (secondColumn.comp back) (ContinuousMap.id Directions) :=
    { toFun := fun z ↦ ⟨scale z • z.2.1, smul_ne_zero (hscale z).ne' z.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have ht : Continuous fun z : unitInterval × Directions ↦ (z.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact (((continuous_const.sub ht).div (hrc.comp continuous_snd)
          fun z ↦ (hpos z.2).ne').add ht).smul (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun b ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i <;> simp [scale, secondColumn, back, M, div_eq_inv_mul])
      map_one_left := fun b ↦ Subtype.ext (by simp [scale]) }
  exact ⟨⟨secondColumn, back, hleft ▸ ContinuousMap.Homotopic.refl _, ⟨H⟩⟩, rfl⟩

/-- The points with the direction of their rotation, as surfaces without critical points. -/
def turnedPoints :
    Local.corep (objectIndex 2) ⋙ tensorRight (extComplex SO₂) ⟶ noCriticalSub.toDiagram :=
  Functor.whiskerLeft (Local.corep (objectIndex 2))
      ((tensoringRight SSet.{0}).map (extSing.map secondColumn)) ≫
    pointColours Directions ≫ toFields Directions ≫ curveMap

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- For a target whose objects have duals the turned points carry all the theories. -/
theorem isWeakEquivalence_precomp_turnedPoints (hC : IsSymmetricMonoidalComplete C)
    (hT : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp turnedPoints (Functor.uncurry.obj C)) := by
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  obtain ⟨e, he⟩ := exists_homotopyEquiv_secondColumn
  have hrot : ∀ d, HigherCat.IsWeakEquivalence ((Functor.whiskerLeft (Local.corep (objectIndex 2))
      ((tensoringRight SSet.{0}).map (extSing.map secondColumn))).app d) := fun d ↦
    ((he ▸ CobordismLow.isWeakEquivalence_extSing_map e).tensor_left _)
  have := CobordismLow.Slices.isIso_pointCurves
  have hpoints : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (pointColours Directions) (Functor.uncurry.obj C)) := by
    refine Eq.subst (motive := fun t ↦ HigherCat.IsWeakEquivalence t)
      (coherentNat.precomp_comp _ (CobordismLow.Slices.colourPoints Directions) _).symm ?_
    exact (Noncompact.isWeakEquivalence_coherentNat_precomp_of_mapSpace
      (Noncompact.isWeakEquivalence_precomp_colourPoints Directions hC hT)).comp
        (Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) hG)
  simp only [turnedPoints, coherentNat.precomp_comp]
  exact (((Bridge.isWeakEquivalence_precomp (fun d ↦ (Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.Slices.isWeakEquivalence_curveMap_app d)) hG).comp
      (Noncompact.isWeakEquivalence_coherentNat_precomp_of_mapSpace
        (CobordismLow.Slices.isWeakEquivalence_precomp_toFields hC))).comp hpoints).comp
    (Bridge.isWeakEquivalence_precomp hrot hG)

/-- The map of a vertex at the identity of its index is its constant simplex. -/
theorem elementMap_app_id_simplex {N : ℕ} {F : Local.Diagram N} {d : Local.Index N}
    (x : (F.obj d) _⦋0⦌) (L : SimplexCategoryᵒᵖ) :
    ((elementMap x).app d).app L (𝟙 d) =
      (F.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id d) L) _

/-- Turning the frame over the direction of the last time. -/
theorem suspFrame_secondColumn (g : SO₂) (e : Fin 1 → Bordism.Ambient 1) :
    CobordismLow.Slices.suspFrame (e, secondColumn g) =
      Canon.frameSMul g.1
        (CobordismLow.Slices.suspFrame (e, CobordismLow.Slices.baseDirection)) := by
  obtain ⟨h00, h10⟩ := apply_zero_eq_of_rotation g
  have h11 := orthogonal_columns g.1 1 1
  simp at h11
  have hd : g.1.1 0 1 ^ 2 + g.1.1 1 1 ^ 2 = 1 := by linarith [h11, sq (g.1.1 0 1), sq (g.1.1 1 1)]
  funext i
  refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    fin_cases i <;>
    simp [CobordismLow.Slices.suspFrame, CobordismLow.Slices.baseDirection, secondColumn,
      Canon.frameSMul, hd, h00, h10]

/-- **The turned points are the translates of the labelled point.** -/
theorem turnedPoints_eq_turnedCell :
    turnedPoints = turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram)
      (labelledPoint fun _ ↦ False) := by
  refine corep_hom_ext fun L z hz ↦ ?_
  obtain ⟨a, g⟩ := z
  obtain rfl := hz
  let k : (SimplexCategory.mk L.unop.len) ⟶ ⦋0⦌ := SimplexCategory.const L.unop ⦋0⦌ 0
  let P₁ := ((Functor.uncurry.obj (PBordFrGamma 1 1)).obj (objectIndex 1)).map k.op
    (PBordFrGamma.point 1)
  let u : (extComplex Directions).obj L := (extSing.map secondColumn).app L g
  let u₀ : (extComplex Directions).obj L := (extComplex Directions).map k.op
    (CobordismLow.Slices.colourVertex CobordismLow.Slices.baseDirection)
  let S := fun v : (extComplex Directions).obj L ↦ (curveMap.app (objectIndex 2)).app L
    (((toFields Directions).app (objectIndex 2)).app L (P₁, v))
  have eP : ((pointColours Directions).app (objectIndex 2)).app L
      ⟨𝟙 _, (extSing.map secondColumn).app L g⟩ = (P₁, u) := by
    refine Prod.ext ?_ rfl
    show ((Functor.uncurry.obj (PBordFrGamma 1 1)).map
      (𝟙 (objectIndex 1) ≫ CobordismLow.Slices.forgetLast.map (𝟙 (objectIndex 2)))).app L P₁ = _
    rw [CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg _ (Category.comp_id _)).trans
      ((Functor.uncurry.obj (PBordFrGamma 1 1)).map_id _)) L) _
  let y := (noCriticalSub.toDiagram.obj (objectIndex 2)).map k.op (labelledPoint fun _ ↦ False)
  have hy : S u₀ = y := by
    have e := NatTrans.naturality_apply
      ((toFields Directions ≫ curveMap).app (objectIndex 2)) k.op
      (show ((CobordismLow.Slices.colouredCurves Directions).obj (objectIndex 2)) _⦋0⦌ from
        ⟨PBordFrGamma.point 1,
          CobordismLow.Slices.colourVertex CobordismLow.Slices.baseDirection⟩)
    refine Eq.trans ?_ (e.trans (congrArg ((noCriticalSub.toDiagram.obj _).map k.op)
      (Subtype.ext CobordismLow.Slices.sliceMap_point)))
    rfl
  refine (congrArg (fun y ↦ (curveMap.app (objectIndex 2)).app L
    (((toFields Directions).app (objectIndex 2)).app L y)) eP).trans ?_
  have hturn : ((turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram)
      (labelledPoint fun _ ↦ False)).app (objectIndex 2)).app L ⟨𝟙 _, g⟩ =
      smulApp (extComplex SO₂) (noCriticalSub.toDiagram.obj (objectIndex 2)) g (S u₀) :=
    congrArg (smulApp (extComplex SO₂) (noCriticalSub.toDiagram.obj (objectIndex 2)) g)
      ((elementMap_app_id_simplex _ L).trans hy.symm)
  refine Eq.trans ?_ hturn.symm
  show S u = _
  refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
  refine Prod.ext ?_ rfl
  exact suspFrame_secondColumn _ _

/-- Conjugation of rotations by a matrix. -/
def conjRotation (h : O₂) : C(SO₂, SO₂) where
  toFun g := ⟨h⁻¹ * g.1 * h, (MonoidHom.normal_ker
    (Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin 2) ℝ).subtype)).conj_mem' g.1 g.2 h⟩
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- Conjugating by the inverse undoes conjugation. -/
theorem conjRotation_comp (h : O₂) :
    (conjRotation h).comp (conjRotation h⁻¹) = ContinuousMap.id _ :=
  ContinuousMap.ext fun g ↦ Subtype.ext (by simp [conjRotation, mul_assoc])

/-- The labelled point turned by a matrix. -/
def labelledPointTurn (h : O₂) : (noCriticalSub.toDiagram.obj (objectIndex 2)) _⦋0⦌ :=
  smulApp (extComplex O₂) (noCriticalSub.toDiagram.obj (objectIndex 2))
    (ContinuousMap.const (ExtSimplex 0) h) (labelledPoint fun _ ↦ False)

/-- **For a target whose objects have duals the translates of a point carry all the theories.** -/
theorem isWeakEquivalence_precomp_turnedCell_labelledPoint (hC : IsSymmetricMonoidalComplete C)
    (hT : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) (h : O₂) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram) (labelledPointTurn h))
      (Functor.uncurry.obj C)) := by
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  let κ := Functor.whiskerLeft (Local.corep (objectIndex 2))
    ((tensoringRight SSet.{0}).map (extSing.map (conjRotation h)))
  have : IsIso (extSing.map (conjRotation h) : extComplex SO₂ ⟶ extComplex SO₂) :=
    ⟨extSing.map (conjRotation h⁻¹), by
      rw [← extSing.map_comp, show (conjRotation h⁻¹).comp (conjRotation h) =
        ContinuousMap.id _ by simpa using conjRotation_comp h⁻¹, extSing.map_id], by
      rw [← extSing.map_comp, conjRotation_comp, extSing.map_id]⟩
  let h₀ : (extComplex O₂) _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) h
  let h₀' : (extComplex O₂) _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) h⁻¹
  have : IsIso (translateBy (F := noCriticalSub.toDiagram) h₀) :=
    ⟨translateBy h₀', translateBy_comp (ContinuousMap.ext fun _ ↦ inv_mul_cancel h),
      translateBy_comp (ContinuousMap.ext fun _ ↦ mul_inv_cancel h)⟩
  have e : turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram) (labelledPointTurn h) =
      κ ≫ turnedPoints ≫ translateBy h₀ := by
    rw [turnedPoints_eq_turnedCell]
    refine corep_hom_ext fun L z hz ↦ ?_
    obtain ⟨a, g⟩ := z
    obtain rfl := hz
    let F₀ := noCriticalSub.toDiagram.obj (objectIndex 2)
    let c : (extComplex O₂).obj L :=
      (extComplex O₂).map (SimplexCategory.const L.unop ⦋0⦌ 0).op h₀
    let y : F₀.obj L := F₀.map (SimplexCategory.const L.unop ⦋0⦌ 0).op
      (labelledPoint fun _ ↦ False)
    let g' : (extComplex O₂).obj L :=
      (extSing.map (⟨Subtype.val, continuous_subtype_val⟩ : C(SO₂, O₂))).app L g
    let g'' : (extComplex O₂).obj L := (extSing.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(SO₂, O₂))).app L ((extSing.map (conjRotation h)).app L g)
    have e₁ : ((elementMap (F := noCriticalSub.toDiagram) (labelledPointTurn h)).app
        (objectIndex 2)).app L (𝟙 (objectIndex 2)) = smulApp (extComplex O₂) F₀ c y :=
      (elementMap_app_id_simplex _ L).trans (map_smulApp (extComplex O₂) F₀ _ _ _)
    have e₂ : smulApp (extComplex O₂) F₀ g' (smulApp (extComplex O₂) F₀ c y) =
        smulApp (extComplex O₂) F₀ c (smulApp (extComplex O₂) F₀ g'' y) := by
      rw [← mulApp_smulApp (extComplex O₂) F₀, ← mulApp_smulApp (extComplex O₂) F₀]
      refine congrArg (fun w ↦ smulApp (extComplex O₂) F₀ w y) (ContinuousMap.ext fun s ↦ ?_)
      exact (mul_inv_cancel_left h _).symm.trans (congrArg (h * ·) (mul_assoc _ _ _).symm)
    exact (congrArg (smulApp (extComplex O₂) F₀ g') e₁).trans
      (e₂.trans (congrArg (fun w ↦ smulApp (extComplex O₂) F₀ c (smulApp (extComplex O₂) F₀ g'' w))
        (elementMap_app_id_simplex _ L).symm))
  rw [e, coherentNat.precomp_comp, coherentNat.precomp_comp]
  exact ((Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) hG).comp
    (isWeakEquivalence_precomp_turnedPoints hC hT)).comp
      (Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) hG)

/-- Rotations move rotations continuously. -/
theorem continuousSMul_rotations : ContinuousSMul SO₂ SO₂ := ⟨continuous_mul⟩

attribute [local instance] continuousSMul_rotations paramModObj isModHom_param_map

/-- The translates of a cell commute with turning. -/
theorem isModHom_turnedCell {d₀ : Local.Index 2}
    (x : (noCriticalSub.toDiagram.obj d₀) _⦋0⦌) (d : Local.Index 2) :
    IsModHom (extComplex SO₂)
      ((turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram) x).app d) :=
  (isModHom_iff_smulApp (extComplex SO₂) _ _ _).2 fun _ g z ↦
    mulApp_smulApp (extComplex SO₂) (noCriticalSub.toDiagram.obj d) g z.2 _

attribute [local instance] isModHom_turnedCell

section Orbits

variable {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (A : Local.Diagram 2)

/-- A point, at the unit, in the orbits of the pairs with the group. -/
def unitOrbits : A ⋙ tensorRight (extComplex Q) ⟶
    PairOrbit.diagram (extComplex SO₂) (A ⋙ tensorRight (extComplex SO₂)) (extComplex Q) where
  app d :=
    { app := fun L ↦ ↾fun z ↦ Quot.mk
        (PairOrbit.Rel (extComplex SO₂) (A ⋙ tensorRight (extComplex SO₂)) (extComplex Q) d L)
        (((z.1, ContinuousMap.const (ExtSimplex L.unop.len) 1) :
          ((A ⋙ tensorRight (extComplex SO₂)).obj d).obj L), z.2)
      naturality := fun L L' f ↦ by
        ext ⟨a, q⟩
        rfl }
  naturality d d' f := by
    ext L ⟨a, q⟩
    rfl

/-- The orbits of the pairs with the group are the pairs. -/
theorem isIso_unitOrbits : IsIso (unitOrbits (Q := Q) A) := by
  have : ∀ d, IsIso ((unitOrbits (Q := Q) A).app d) := fun d ↦ by
    have : ∀ L, IsIso (((unitOrbits (Q := Q) A).app d).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun ⟨a, q⟩ ⟨a', q'⟩ e ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (G := extComplex SO₂)
          (F := A ⋙ tensorRight (extComplex SO₂)) (S := extComplex Q) e
        have hg₁ : a' = a := congrArg (fun w ↦ w.1.1) hg
        let g' : C(ExtSimplex L.unop.len, SO₂) := g
        have hone : g = (ContinuousMap.const (ExtSimplex L.unop.len) (1 : SO₂) :
            C(ExtSimplex L.unop.len, SO₂)) := ContinuousMap.ext fun s ↦
          (mul_one (g' s)).symm.trans
            (congrArg (fun w ↦ (show C(ExtSimplex L.unop.len, SO₂) from w.1.2) s) hg).symm
        refine Prod.ext hg₁.symm ?_
        refine ((congrArg Prod.snd hg).trans ?_).symm
        subst hone
        exact ContinuousMap.ext fun s ↦ one_smul SO₂ _
      · induction z using Quot.ind with
        | _ w =>
          obtain ⟨⟨a, g⟩, q⟩ := w
          let g' : C(ExtSimplex L.unop.len, SO₂) := g
          let q' : C(ExtSimplex L.unop.len, Q) := q
          refine ⟨(a, (⟨fun s ↦ (g' s)⁻¹ • q' s,
            g'.continuous.inv.smul q'.continuous⟩ : C(ExtSimplex L.unop.len, Q))), ?_⟩
          refine Quot.sound ⟨g, Prod.ext (Prod.ext rfl ?_) ?_⟩
          · exact ContinuousMap.ext fun s ↦ (mul_one (g' s)).symm
          · exact ContinuousMap.ext fun s ↦ (smul_inv_smul (g' s) (q' s)).symm
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A cell with a vertex, in the cells with the simplices of a space. -/
def vertexSection (q₀ : (extComplex Q) _⦋0⦌) : A ⟶ A ⋙ tensorRight (extComplex Q) where
  app d := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const q₀)
  naturality d d' f := by
    ext L z
    rfl

omit [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] in
/-- Over a weakly contractible space it is a weak equivalence at every index. -/
theorem isWeakEquivalence_vertexSection_app {q₀ : (extComplex Q) _⦋0⦌}
    (hq : HigherCat.IsWeakEquivalence (SSet.const q₀ : 𝟙_ SSet.{0} ⟶ extComplex Q))
    (d : Local.Index 2) : HigherCat.IsWeakEquivalence ((vertexSection A q₀).app d) := by
  have hfac : (vertexSection A q₀).app d = (ρ_ (A.obj d)).inv ≫
      A.obj d ◁ (SSet.const (X := 𝟙_ SSet.{0}) q₀) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
      exact CartesianMonoidalCategory.lift_fst _ _
    · rw [Category.assoc, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
      exact CartesianMonoidalCategory.lift_snd _ _
  rw [hfac]
  exact (isWeakEquivalence_of_isIso _).comp (hq.tensor_left _)

/-- The orbit of the turned labelled point and a vertex. -/
def orbitPoint (h : O₂) (q₀ : (extComplex Q) _⦋0⦌) :
    ((PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q)).obj
      (objectIndex 2)) _⦋0⦌ :=
  Quot.mk _ (labelledPointTurn h, q₀)

variable {q₀ : (extComplex Q) _⦋0⦌}
  [SSet.KanComplex (orbitSSet (extComplex SO₂) (extComplex Q))]
  (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : (extComplex Q).obj c), Function.Injective
    fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) (extComplex Q) g p)
  (hq : HigherCat.IsWeakEquivalence (SSet.const q₀ : 𝟙_ SSet.{0} ⟶ extComplex Q))

include hfree hq in
/-- **For a target whose objects have duals theories on the orbits are their values at a point.** -/
theorem isWeakEquivalence_evalAt_orbitPoint (hC : IsSymmetricMonoidalComplete C)
    (hT : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) (h : O₂) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt
      (F := PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q))
      (G := Functor.uncurry.obj C) (objectIndex 2) (orbitPoint h q₀)) := by
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  let A₀ := Local.corep (objectIndex 2 : Local.Index 2)
  have : IsModHom (extComplex SO₂) (𝟙 (extComplex Q)) := isModHom_id
  let m := PairOrbit.map (G := extComplex SO₂)
    (turnedCell (G := extComplex SO₂) (F := noCriticalSub.toDiagram) (labelledPointTurn h))
    (𝟙 (extComplex Q))
  have he : elementMap (orbitPoint h q₀) = vertexSection A₀ q₀ ≫ unitOrbits A₀ ≫ m := by
    ext d L a
    refine congrArg (Quot.mk _) (Prod.ext ?_ rfl)
    exact (oneApp_smulApp (extComplex SO₂) (noCriticalSub.toDiagram.obj d) _).symm
  have hm : HigherCat.IsWeakEquivalence (coherentNat.precomp m (Functor.uncurry.obj C)) :=
    PairOrbit.isWeakEquivalence_precomp_map _ _ _ hfree hG
      (isWeakEquivalence_precomp_turnedCell_labelledPoint hC hT h) (by
        rw [show orbitMap (G := extComplex SO₂) (𝟙 (extComplex Q)) = 𝟙 _ from ?_]
        · exact isWeakEquivalence_of_isIso _
        · ext c u
          induction u using Quot.ind with
          | _ p => rfl)
  have := isIso_unitOrbits (Q := Q) A₀
  rw [← CobordismLow.Slices.precomp_elementMap_evalAt, he, coherentNat.precomp_comp,
    coherentNat.precomp_comp]
  refine ((hm.comp (Bridge.isWeakEquivalence_precomp
    (fun _ ↦ isWeakEquivalence_of_isIso _) hG)).comp (Bridge.isWeakEquivalence_precomp
      (isWeakEquivalence_vertexSection_app A₀ hq) hG)).comp ?_
  exact UniversalElement.isWeakEquivalence_evalAt
    (P := coyoneda.obj (op (objectIndex 2)))
    { elt := 𝟙 _
      arrow := fun p ↦ p
      map_arrow := fun p ↦ Category.id_comp p
      arrow_map := fun f ↦ Category.id_comp f } (Functor.uncurry.obj C)

include hfree hq in
/-- **In every target theories on the orbits are their values at a point, objects with duals.** -/
theorem exists_equivalence_evalAt_orbitPoint (hC : IsSymmetricMonoidalComplete C) (h : O₂)
    (B : (C.obj (1 : ℕ)).core.Subcomplex)
    (hB : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (C.obj (1 : ℕ)).core.obj Δ),
      s ∈ B.obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop,
        IsDualizable (CobordismLow.Slices.isSymmetricMonoidalComplete_truncation hC).1
          (DimensionTwo.DualPart.truncObj ((C.obj (1 : ℕ)).core.map v.op s))) :
    ∃ φ : coherentNat (PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q))
        (Functor.uncurry.obj C) ⟶ (B : SSet.{0}),
      φ ≫ B.ι = coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2)
          (orbitPoint h q₀) ∧ HigherCat.IsWeakEquivalence φ := by
  obtain ⟨D, ι, hι, hD, hT⟩ := Noncompact.exists_dualObjectsPart hC
  have := Noncompact.isIso_postcomp_of_objects hC hι hD
    (S := PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q))
    (vertexPairs (extComplex SO₂) noCriticalSub.toDiagram q₀) fun m y ↦ by
      induction y using Quot.ind with
      | _ w =>
        obtain ⟨x, q⟩ := w
        refine ⟨x, ?_⟩
        let at' : extComplex Q ⟶
            (PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q)).obj
              (m, op (zeroIndex 2)) :=
          CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫
            PairOrbit.pairing (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q) _
        obtain ⟨c, hc⟩ := hq.bijective_mapπ₀.2 (SSet.π₀.mk q)
        obtain ⟨c, rfl⟩ := c.mk_surjective
        rw [SSet.mapπ₀_mk] at hc
        have h₀ : ∀ r, at'.app (op ⦋0⦌) r = Quot.mk _ (x, r) := fun r ↦ by
          refine congrArg (fun z ↦ Quot.mk _ (z, r)) ?_
          show (noCriticalSub.toDiagram.obj _).map
            ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op x = x
          rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
            Functor.map_id_apply]
        have hk : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
          congrArg Quiver.Hom.op (Subsingleton.elim _ _)
        refine Eq.trans (congrArg SSet.π₀.mk ?_) ((Bridge.π₀_mk_app_eq at' hc).trans
          (congrArg SSet.π₀.mk (h₀ q)))
        refine Eq.trans ?_ (h₀ _).symm
        exact congrArg (fun r ↦ Quot.mk _ (x, r)) (by rw [SSet.const_app]; rfl)
  refine Noncompact.exists_equivalence_image_of_dualObjects hC hι (orbitPoint h q₀) Set.univ ⊤
    (fun _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩) B
    (fun Δ s ↦ (hB Δ s).trans (forall_congr' fun v ↦ ?_))
    ⟨coherentNat.evalAt (objectIndex 2) (orbitPoint h q₀) ≫ (SSet.Subcomplex.topIso _).inv, ?_⟩
  · rw [Set.image_univ]
    exact (Noncompact.mem_range_objects_iff hC (fun m K ↦ (hι m K).2) _).symm
  · refine ⟨?_, (isWeakEquivalence_evalAt_orbitPoint hfree hq hD hT h).comp
      (@isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _))⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

end Orbits

section Point

attribute [local instance] upperModObj upperIsModHom

/-- The matrix which negates the last vector. -/
def lastReflection : O₂ :=
  ⟨Matrix.diagonal (CobordismGeneral.Values.timeSign (1 : Fin 2)), by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp [CobordismGeneral.Values.timeSign_mul_self]⟩

/-- It changes the sign of the last vector of a tuple. -/
theorem frameSMul_lastReflection {V : Type*} [AddCommGroup V] [Module ℝ V] (v : Fin 2 → V)
    (j : Fin 2) : Canon.frameSMul lastReflection v j =
      CobordismGeneral.Values.timeSign (1 : Fin 2) j • v j := by
  simp [Canon.frameSMul, lastReflection, Matrix.diagonal_apply]

section Classes

variable {P : Type} [TopologicalSpace P] [MulAction O₂ P] [ContinuousSMul O₂ P]

/-- Points of framed surfaces with the classes of one frame, among the surfaces meeting their
upper cuts. -/
def pointClasses (p : (extComplex P) _⦋0⦌) :
    (Opens.fieldBord (frameType 2 2)).obj (objectIndex 2) ⟶
      (Noncompact.upperSub (structureClassType 2 P)).toDiagram.obj (objectIndex 2) :=
  { app := fun L ↦ ↾fun σ ↦ (⟨(Framed.zeroLabels.app (objectIndex 2)).app L σ,
      Noncompact.mem_upperSub_of_eq_zero rfl _⟩ : ((Noncompact.upperSub
        (CobordismGeneral.labelType 2 (ℝ × ℝ))).toDiagram.obj (objectIndex 2)).obj L)
    naturality := fun _ _ _ ↦ rfl } ≫
    (vertexPairs (extComplex O₂)
      (Noncompact.upperSub (CobordismGeneral.labelType 2 (ℝ × ℝ))).toDiagram p ≫
      upperFieldMap P (ℝ × ℝ) ≫ forgetUpper P).app (objectIndex 2)

variable {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] (φ : C(Q, P))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

/-- The orbit of a turned point goes to the point with the frame turned back. -/
theorem rotMinimumToClasses_orbitPoint (h : O₂) (q : Q) :
    ((regularOrbits (extComplex Q) ≫ rotMinimumToClasses φ hφ).app (objectIndex 2)).app (op ⦋0⦌)
        (orbitPoint h (ContinuousMap.const _ q)) =
      (pointClasses (ContinuousMap.const _ (h⁻¹ • φ q))).app (op ⦋0⦌) Framed.framesPoint := by
  refine congrArg (((upperFieldMap P (ℝ × ℝ) ≫ forgetUpper P).app (objectIndex 2)).app (op ⦋0⦌))
    (Eq.symm (Quot.sound ⟨ContinuousMap.const (ExtSimplex 0) h, ?_⟩))
  refine Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_)
  exact (smul_inv_smul h (φ q)).symm

end Classes

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The restriction of the point with a frame is the positively framed point. -/
theorem strToFieldBord_point_fst (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (((strToFieldBord E).app (objectIndex 2)).app (op ⦋0⦌) (PBordStrGamma.point x b)).1 =
      Framed.framesPoint.1 := by
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun q ↦ ?_)
  show (q.1, stdIncl 0 q.2) ∈ (PBordStrGamma.point x b).forget.toFamily.part β ↔
    q ∈ cubeFamily 2 0
  rw [show (PBordStrGamma.point x b).forget.toFamily.part β = paramBundle (Total.toInf ''
    (PBordSimplex.box (fun _ : Fin 2 ↦ IntSimplex.unitFamily 0 0)).M) from
      congrArg paramBundle (StrSimplex.image_graphInf _)]
  exact HigherBord.mem_point_part_iff 2 q

/-- The class at every point is that of the frame with the coordinate vectors. -/
theorem classAt_point (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x))
    (q : (PBordStrGamma.point x b).forget.toFamily.total) :
    classAt (PBordStrGamma.point x b) q = Quotient.mk _
      (OrthonormalFrameB.mk x b, fun i ↦ ((0, Pi.single i 1) : Bordism.Ambient 2)) := by
  refine classAt_eq_of_isRepAt q ⟨(0 : Fin 1), fun c ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨z, hz, hzq⟩ := hβ
  obtain ⟨h₁, h₂, -, -⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz
  refine (PBordStrGamma.mem_point_graph x b _).2 ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun w ↦ w.1) hzq).symm.trans h₁
  · exact fun i ↦ (congrArg (fun w ↦ w.2.1) hzq) ▸ h₂ i
  · simp [Fin.sum_univ_two]
  · refine congrArg (TotalSpace.mk' _ x) (Finset.sum_congr rfl fun i _ ↦ ?_)
    fin_cases i <;> simp [Fin.sum_univ_two] <;> rfl

/-- **Read backwards the point with a frame is the reflected point with the frame reflected.** -/
theorem noncompactToClasses_point (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ((noncompactToClasses E).app (objectIndex 2)).app (op ⦋0⦌)
        (⟨PBordStrGamma.point x b, isNoncompactTuple_of_eq_zero rfl _⟩ :
          ((Functor.uncurry.obj (ncPart E)).obj (objectIndex 2)) _⦋0⦌) =
      (pointClasses (ContinuousMap.const _ (lastReflection • OrthonormalFrameB.mk x b))).app
        (op ⦋0⦌) ((Noncompact.frameFlip.app (objectIndex 2)).app (op ⦋0⦌) Framed.framesPoint) := by
  refine Subtype.ext (StructuredFamily.eq_of_value_eq
    (congrArg (CobordismGeneral.Values.reverseFamily (1 : Fin 2)) (strToFieldBord_point_fst x b))
    fun p hp hp' ↦ ?_)
  refine (congrArg (fun c ↦ BaseChange.classMap
    (ContinuousMap.id (OrthonormalFrameB 2 E)) (fun _ _ ↦ rfl)
      ((structureClassType 2 (OrthonormalFrameB 2 E)).map
        (CobordismGeneral.Values.reflectTimes (1 : Fin 2) : Ambient 2 →ₗ[ℝ] Ambient 2) c))
    (classAt_point x b _)).trans ?_
  refine Quotient.sound ⟨lastReflection, rfl, funext fun j ↦ ?_⟩
  exact frameSMul_lastReflection _ j

end Point

/-- Evaluation at a cell moved along an equality of indices. -/
theorem evalAt_map_eqToHom {N : ℕ} {F G : Local.Diagram N} {d d' : Local.Index N} (h : d = d')
    (z : (F.obj d) _⦋0⦌) :
    coherentNat.evalAt (G := G) d' ((F.map (eqToHom h)).app (op ⦋0⦌) z) =
      coherentNat.evalAt d z ≫ G.map (eqToHom h) := by
  subst h
  simp

/-- The index of the objects in one direction, among the indices in two. -/
theorem objectIndex_eq_lowIndex :
    (objectIndex 2 : Local.Index 2) = lowIndex.obj (objectIndex 1) :=
  Prod.ext rfl (congrArg op (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

/-- The objects of a diagram as objects of its truncation. -/
theorem uncurry_map_objectIndex (A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (Functor.uncurry.obj A).map (eqToHom objectIndex_eq_lowIndex) =
      (A.obj (1 : ℕ)).map (toZero DualPart.truncIndex).op := by
  have he : eqToHom objectIndex_eq_lowIndex =
      (Prod.mkHom (𝟙 _) (toZero DualPart.truncIndex).op :
        (objectIndex 2 : Local.Index 2) ⟶ lowIndex.obj (objectIndex 1)) :=
    Prod.ext (by simp; rfl) (Quiver.Hom.unop_inj
      (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _))
  refine (congrArg (Functor.uncurry.obj A).map he).trans ?_
  exact (congrArg (fun t : A.obj (1 : ℕ) ⟶ A.obj (1 : ℕ) ↦
    t.app _ ≫ (A.obj (1 : ℕ)).map (toZero DualPart.truncIndex).op)
      (A.map_id (1 : ℕ))).trans (Category.id_comp _)

/-- Two vertices in one component, moved to the truncation on either side of the reflection. -/
theorem π₀_mk_app_lowIndex {F U S : Local.Diagram 2} (t : F ⟶ revIndex (1 : Fin 2) ⋙ U) (u : S ⟶ U)
    {e : Local.Index 1} (h : (objectIndex 2 : Local.Index 2) = lowIndex.obj e)
    {p : (F.obj (objectIndex 2)) _⦋0⦌} {z : (S.obj (objectIndex 2)) _⦋0⦌}
    (h₀ : SSet.π₀.mk ((t.app (objectIndex 2)).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((u.app (objectIndex 2)).app (op ⦋0⦌) z)) :
    SSet.π₀.mk (((Functor.whiskerLeft lowIndex t ≫
        Functor.whiskerRight lowIndexRev.inv U).app e).app (op ⦋0⦌)
          ((F.map (eqToHom h)).app (op ⦋0⦌) p)) =
      SSet.π₀.mk ((u.app (lowIndex.obj e)).app (op ⦋0⦌)
        ((S.map (eqToHom h)).app (op ⦋0⦌) z)) := by
  refine Eq.trans (congrArg SSet.π₀.mk ?_) ((Bridge.π₀_mk_app_eq (U.map (eqToHom h)) h₀).trans
    (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (u.naturality (eqToHom h)) (op ⦋0⦌)) z).symm))
  refine (congrArg (fun w ↦ (U.map (lowIndexRev.inv.app e)).app (op ⦋0⦌) w)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality (eqToHom h)) (op ⦋0⦌))
      p)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (U.map_id (lowIndex.obj e))
    (op ⦋0⦌)) _).trans ?_
  exact congrArg (fun f ↦ (U.map f).app (op ⦋0⦌) _)
    (eqToHom_map (revIndex (1 : Fin 2)) h)

/-- A point with a frame lies in the component of the orbit of a turned point. -/
theorem π₀_mk_noncompactToClasses_point {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
    (φ : C(Q, OrthonormalFrameB 2 E))
    (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
    {x : X} {b : OrthonormalBasis (Fin 2) ℝ (E x)} {q : Q} {g : O₂}
    (hg : g • φ q = lastReflection • OrthonormalFrameB.mk x b) :
    SSet.π₀.mk (((noncompactToClasses E).app (objectIndex 2)).app (op ⦋0⦌)
        (⟨PBordStrGamma.point x b, isNoncompactTuple_of_eq_zero rfl _⟩ :
          ((Functor.uncurry.obj (ncPart E)).obj (objectIndex 2)) _⦋0⦌)) =
      SSet.π₀.mk (((regularOrbits (extComplex Q) ≫ rotMinimumToClasses φ hφ).app
        (objectIndex 2)).app (op ⦋0⦌) (orbitPoint g⁻¹ (ContinuousMap.const _ q))) := by
  refine (congrArg SSet.π₀.mk (noncompactToClasses_point x b)).trans ?_
  refine (Bridge.π₀_mk_app_eq _ Noncompact.π₀_mk_frameFlip_framesPoint).trans ?_
  refine congrArg SSet.π₀.mk (Eq.trans ?_ (rotMinimumToClasses_orbitPoint φ hφ g⁻¹ q).symm)
  rw [inv_inv, hg]
  rfl

/-- **Oriented theories in dimension one are dualizable objects**: over an orientation bundle
the value at a point with any frame is a weak equivalence from the theories onto the dualizable
objects of the truncation of the target. -/
theorem exists_equivalence_dualizableTheories {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
    (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ∃ ψ : (symmMonoidalFun (oneDimensional E) (C ⋙ NUpleSimplicialSpace.truncation 1 1)).core ⟶
        (dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) : SSet.{0}),
      ψ ≫ (dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
          oneDimensional.evalPoint E C x b ∧
        HigherCat.IsWeakEquivalence ψ := by
  have hT := isSymmetricMonoidalComplete_truncationOne hC
  obtain ⟨Q, _, _, pr, φ₀, hpr, hQ, hφ₀, hproj, hequiv⟩ := hE.2 two_ne_zero
  have := hpr.continuousSMul
  let φ : C(Q, OrthonormalFrameB 2 E) := ⟨φ₀, hφ₀⟩
  have hπ := OrthonormalFrameB.isPrincipalBundle_proj (n := 2) (E := E)
  let proj : C(OrthonormalFrameB 2 E, X) := ⟨_, hπ.continuous⟩
  obtain ⟨q, hq⟩ := hpr.surjective x
  obtain ⟨g, hg⟩ := hπ.exists_smul_eq (p := φ q) (q := lastReflection • OrthonormalFrameB.mk x b)
    (((hproj q).trans hq).trans (hπ.map_smul lastReflection (OrthonormalFrameB.mk x b)).symm)
  let q₀ : (extComplex Q) _⦋0⦌ := ContinuousMap.const _ q
  have := kanComplex_orbitSSet hpr
  have : IsModHom (extComplex SO₂) (𝟙 (extComplex Q)) := isModHom_id
  -- Objects as objects of the truncation.
  let o₁ : Local.Index 1 := objectIndex 1
  have hidx : (objectIndex 2 : Local.Index 2) = lowIndex.obj o₁ := objectIndex_eq_lowIndex
  let G := Functor.uncurry.obj C
  let G₁ := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1)
  let τ : (C.obj (1 : ℕ)).core ⟶ ((C ⋙ NUpleSimplicialSpace.truncation 1 1).obj (1 : ℕ)).core :=
    (C.obj (1 : ℕ)).map (toZero DualPart.truncIndex).op
  have hτ : G.map (eqToHom hidx) = τ := uncurry_map_objectIndex C
  have : IsIso τ := hτ ▸ Functor.map_isIso G (eqToHom hidx)
  let B : (C.obj (1 : ℕ)).core.Subcomplex := (dualizableCore hT).preimage τ
  obtain ⟨φB, hφB, hwB⟩ := exists_equivalence_evalAt_orbitPoint (Q := Q) (q₀ := q₀)
    (smulApp_extSing_injective hpr) (isWeakEquivalence_const_extSing hQ.1 hQ.2 q₀) hC g⁻¹ B
    fun Δ s ↦ forall_congr' fun v ↦ iff_of_eq (congrArg (IsDualizable hT.1)
      (NatTrans.naturality_apply τ v.op s).symm)
  -- The diagrams.
  let S := PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram (extComplex Q)
  let U := (Noncompact.upperSub (structureClassType 2 (OrthonormalFrameB 2 E))).toDiagram
  let N := Functor.uncurry.obj (oneDimensional E)
  let s₁ : N ⟶ lowIndex ⋙ U :=
    Functor.whiskerLeft lowIndex (noncompactToClasses E) ≫ Functor.whiskerRight lowIndexRev.inv U
  let toClasses : S ⟶ U := regularOrbits (extComplex Q) ≫ rotMinimumToClasses φ hequiv
  have hK : ∀ d, SSet.KanComplex (G.obj d) := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have hK₁ : ∀ d, SSet.KanComplex (G₁.obj d) := fun d ↦ hK (lowIndex.obj d)
  have hs₁ : HigherCat.IsWeakEquivalence (coherentNat.precomp s₁ G₁) :=
    Bridge.isWeakEquivalence_precomp (fun d ↦ (isWeakEquivalence_strNcToUpper_app _ _ _).comp
      (isWeakEquivalence_of_isIso ((Functor.whiskerRight lowIndexRev.inv U).app d))) hK₁
  have hcls : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft lowIndex toClasses) G₁) :=
    ((isLocal_appendLast_regularOrbits (extComplex Q)).comp
      (isLocal_appendLast_rotMinimumToClasses φ hequiv
        (show IsPrincipalBundle O₂ ⇑proj from hπ) hpr hproj))
      (C ⋙ NUpleSimplicialSpace.truncation 1 1)
      (Local.isTarget_of_isSymmetricMonoidalComplete hT)
  have hlow : HigherCat.IsWeakEquivalence (coherentNat.reindex lowIndex S G) :=
    isWeakEquivalence_reindex_rotNoCritical (smulApp_extSing_injective hpr) hK
  have hpt : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (symmMonoidalFun.pointCell (oneDimensional E)) G₁) :=
    Bridge.isWeakEquivalence_precomp
      (fun d ↦ have := isIso_pointCell_app 1 (oneDimensional E) d
        isWeakEquivalence_of_isIso _) hK₁
  have := Bridge.kanComplex_coherentNat N hK₁
  have := Bridge.kanComplex_coherentNat (lowIndex ⋙ U) hK₁
  have : SSet.KanComplex (coherentNat (lowIndex ⋙ S) (lowIndex ⋙ G)) :=
    Bridge.kanComplex_coherentNat (lowIndex ⋙ S) fun d ↦ hK (lowIndex.obj d)
  have := Bridge.kanComplex_coherentNat S hK
  obtain ⟨r, hr, hr'⟩ := hs₁.exists_homotopyInverse
  obtain ⟨r', hr₁, hr₁'⟩ := hlow.exists_homotopyInverse
  have hrw : HigherCat.IsWeakEquivalence r := isWeakEquivalence_of_homotopyInverse r _ hr' hr
  have hrw' : HigherCat.IsWeakEquivalence r' :=
    isWeakEquivalence_of_homotopyInverse r' _ hr₁' hr₁
  -- The point among the surfaces with classes.
  let p₁ := oneDimensional.point E x b
  let y := (S.map (eqToHom hidx)).app (op ⦋0⦌) (orbitPoint g⁻¹ q₀)
  have hp₁ : p₁ = ((Functor.uncurry.obj (ncPart E)).map (eqToHom hidx)).app (op ⦋0⦌)
      ⟨PBordStrGamma.point x b, isNoncompactTuple_of_eq_zero rfl _⟩ :=
    (congrArg (fun f : (Functor.uncurry.obj (ncPart E)).obj (objectIndex 2) ⟶
        (Functor.uncurry.obj (ncPart E)).obj (lowIndex.obj o₁) ↦ f.app (op ⦋0⦌)
          ⟨PBordStrGamma.point x b, isNoncompactTuple_of_eq_zero rfl _⟩)
      (uncurry_map_objectIndex (ncPart E))).symm
  have hpoint : SSet.π₀.mk ((s₁.app o₁).app (op ⦋0⦌) p₁) =
      SSet.π₀.mk ((toClasses.app (lowIndex.obj o₁)).app (op ⦋0⦌) y) :=
    hp₁ ▸ π₀_mk_app_lowIndex (noncompactToClasses E) toClasses hidx
      (π₀_mk_noncompactToClasses_point φ hequiv hg)
  -- Evaluation at the point through the orbits.
  have heval : HomotopyClass.mk (oneDimensional.evalPoint E C x b) =
      HomotopyClass.mk ((coherentNat.precomp (symmMonoidalFun.pointCell (oneDimensional E)) G₁ ≫
        r ≫ coherentNat.precomp (Functor.whiskerLeft lowIndex toClasses) G₁ ≫ r' ≫ φB) ≫
          B.ι ≫ τ) := by
    have h₁ : oneDimensional.evalPoint E C x b =
        coherentNat.precomp (symmMonoidalFun.pointCell (oneDimensional E)) G₁ ≫
          coherentNat.evalAt (F := N) (G := G₁) o₁ p₁ := by
      refine (symmMonoidalFun.evalObj_eq _ _).trans (Eq.trans ?_
        (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell (oneDimensional E)) o₁ p₁).symm)
      rfl
    refine (congrArg HomotopyClass.mk h₁).trans ?_
    simp only [Category.assoc]
    refine HomotopyClass.mk_comp_congr_right _ ?_
    refine Eq.trans ?_ (congrArg HomotopyClass.mk (congrArg (fun t ↦ r ≫
      coherentNat.precomp (Functor.whiskerLeft lowIndex toClasses) G₁ ≫ r' ≫ t)
        (show φB ≫ B.ι ≫ τ = coherentNat.reindex lowIndex S G ≫
          coherentNat.evalAt (F := lowIndex ⋙ S) (G := G₁) o₁ y from ?_))).symm
    · refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right r (HomotopyClass.mk_comp_congr_right _
        ((congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
          ((HomotopyClass.mk_comp_congr_left hr₁'.symm _).trans
            (congrArg HomotopyClass.mk (Category.assoc _ _ _))))))
      refine Eq.trans ?_ (congrArg (fun t ↦ HomotopyClass.mk (r ≫ t))
        (coherentNat.precomp_evalAt (Functor.whiskerLeft lowIndex toClasses) o₁ y).symm)
      refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right r
        (DimensionOne.evalAt_eq_of_π₀_mk_eq (F := lowIndex ⋙ U) (G := G₁) o₁ hpoint))
      refine Eq.trans ?_ (congrArg (fun t ↦ HomotopyClass.mk (r ≫ t))
        (coherentNat.precomp_evalAt s₁ o₁ p₁))
      refine Eq.trans ?_ (congrArg HomotopyClass.mk (Category.assoc _ _ _))
      exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
        (HomotopyClass.mk_comp_congr_left hr'.symm _)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t ↦ t ≫ τ) hφB).trans
        ((congrArg (fun t ↦ coherentNat.evalAt (F := S) (G := G) (objectIndex 2)
          (orbitPoint g⁻¹ q₀) ≫ t) hτ.symm).trans ((evalAt_map_eqToHom hidx _).symm.trans
            (coherentNat.reindex_evalAt lowIndex S G o₁ y).symm)))
  -- The components of the dualizable objects.
  have : SSet.KanComplex ((C ⋙ NUpleSimplicialSpace.truncation 1 1).obj (1 : ℕ)).core := hK₁ o₁
  let H : Set (SSet.π₀ ((C ⋙ NUpleSimplicialSpace.truncation 1 1).obj (1 : ℕ)).core) :=
    SSet.π₀.mk '' {z | IsDualizable hT.1 z}
  have hH : ∀ z, SSet.π₀.mk z ∈ H ↔ IsDualizable hT.1 z := fun z ↦
    ⟨fun ⟨_, hw, e⟩ ↦ (nonempty_hasRightDual_hoSymmMonoidal_iff hT.1 e).1 hw,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hS : ∀ (Δ : SimplexCategoryᵒᵖ) s, s ∈ (dualizableCore hT).obj Δ ↔
      ∀ v : ⦋0⦌ ⟶ Δ.unop, SSet.π₀.mk
        (((C ⋙ NUpleSimplicialSpace.truncation 1 1).obj (1 : ℕ)).core.map v.op s) ∈ H :=
    fun Δ s ↦ forall_congr' fun v ↦ (hH _).symm
  have hlift : Noncompact.LiftsTo H (B.ι ≫ τ) := by
    have hmem : ∀ z, SSet.π₀.mk ((B.ι ≫ τ).app (op ⦋0⦌) z) ∈ H := fun z ↦ by
      have hz := (hS _ _).1 z.2 (𝟙 _)
      rw [op_id, CategoryTheory.Functor.map_id] at hz
      exact hz
    refine ⟨hmem, ?_⟩
    have : ∀ L, IsIso ((componentsLift H (B.ι ≫ τ) hmem).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun a c e ↦ Subtype.ext
        (((isIso_iff_bijective (τ.app L)).1 inferInstance).1 (congrArg Subtype.val e)),
        fun z ↦ ?_⟩
      obtain ⟨s, hs⟩ := ((isIso_iff_bijective (τ.app L)).1 inferInstance).2 z.1
      refine ⟨⟨s, (hS L _).2 fun v ↦ ?_⟩, Subtype.ext hs⟩
      rw [hs, SimplexCategory.eq_const_of_zero v]
      exact z.2 _
    have := NatIso.isIso_of_isIso_app (componentsLift H (B.ι ≫ τ) hmem)
    exact Canon.IsWeakEquivalence.of_isIso _
  exact Noncompact.LiftsTo.exists_lift hlift (dualizableCore hT) hS
    ((Bridge.isWeakEquivalence_iff _).2 (hpt.comp (hrw.comp (hcls.comp (hrw'.comp hwB))))) heval

end CobordismProgram.Oriented
