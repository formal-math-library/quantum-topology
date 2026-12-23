/-
The vertex of an oriented theory of surfaces read at the positive sign.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RegularLift
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapTransport
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Main

/-!
# The cap of an oriented theory of surfaces

The class of the positive sign and the product of a framed curve with a colour depends on the
colour only through its length. Moving the length to one gives an invariant path from the pullback
of an oriented theory to framed bordisms, restricted to coloured curves, to the theory without
colours it has on the products with the standard direction. So the pullback is a fixed vertex of
the fibre over that theory, and it shares a component with the cap whose fixed point it represents
among the caps of all theories without colours.

## Main definitions

* `FusionFieldTheory.TwoDim.lengthPairing`: the moved lengths.
* `FusionFieldTheory.TwoDim.positiveCap`: the vertex.

## Main results

* `FusionFieldTheory.TwoDim.mk_suspFrame_eq`: only the length counts.
* `FusionFieldTheory.TwoDim.π₀_mk_positiveVertex_eq`: the vertex of the represented fixed point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.Opens (fieldBord fieldBordMap deformMap atTime)
open CobordismLow.Slices (Directions forgetLast colouredFields colouredFrameType suspFrame
  sq_add_sq_pos)
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.TwoDim

open RotationSphere
open Extension (Signs frameAt Heights heightPath orientedProduct)

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- **The class of a product depends on the colour through its length.** -/
theorem mk_suspFrame_eq {x x' : (colouredFrameType Directions).Value} (he : x.1 = x'.1)
    (h : x.2.1 0 ^ 2 + x.2.1 1 ^ 2 = x'.2.1 0 ^ 2 + x'.2.1 1 ^ 2) :
    Quotient.mk (structureClassSetoid (Signs 2))
        ((QuotientGroup.mk 1 : Signs 2), suspFrame x) =
      Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2), suspFrame x') := by
  obtain ⟨e, b⟩ := x
  obtain ⟨e', b'⟩ := x'
  obtain rfl : e = e' := he
  let N := b.1 0 ^ 2 + b.1 1 ^ 2
  have hN : N ≠ 0 := (sq_add_sq_pos b).ne'
  let p := (b.1 0 * b'.1 0 + b.1 1 * b'.1 1) / N
  let q := (b.1 0 * b'.1 1 - b.1 1 * b'.1 0) / N
  have hpq : p * p + q * q = 1 := by
    simp only [p, q, N] at hN ⊢
    field_simp
    linear_combination -(b.1 0 ^ 2 + b.1 1 ^ 2) * h
  have ho : !![p, -q; q, p] ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hpq]
  have hd : (!![p, -q; q, p] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linarith [hpq]
  let g : Matrix.rotationGroup 2 := ⟨⟨_, ho⟩, hd⟩
  have hg : g • b = b' := by
    refine Subtype.ext ((funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) :
      (!![p, -q; q, p] : Matrix (Fin 2) (Fin 2) ℝ).mulVec b.1 = b'.1))
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, p, q, N] at hN ⊢
      field_simp
      ring
  refine Quotient.sound (s := structureClassSetoid (Signs 2)) ⟨g.1, ?_, ?_⟩
  · exact Extension.mk_eq_mk_of_det_eq
      ((congrArg (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦ k.1.det) (mul_one g.1)).trans
        (hd.trans Matrix.det_one.symm))
  · exact (suspFrame_rotateDirection g e b).symm.trans (congrArg (fun b ↦ suspFrame (e, b)) hg)

/-- Rotations keep the lengths. -/
theorem rotateDirection_sq (g : Matrix.rotationGroup 2) (b : Directions) :
    (g • b : Directions).1 0 ^ 2 + (g • b : Directions).1 1 ^ 2 = b.1 0 ^ 2 + b.1 1 ^ 2 := by
  obtain ⟨h₁₁, h₀₁, hone⟩ := rotationGroup_two_entries g
  have hb : ∀ i, (g • b : Directions).1 i = g.1.1 i 0 * b.1 0 + g.1.1 i 1 * b.1 1 := fun i ↦ by
    change g.1.1.mulVec b.1 i = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hb, hb, h₁₁, h₀₁]
  linear_combination (b.1 0 ^ 2 + b.1 1 ^ 2) * hone

/-- Coloured curves with the same frames and lengths of colours have the same oriented
products. -/
theorem frameAt_fieldProduct_congr {d : CobordismLow.Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (τ τ' : StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop)
    (hfam : τ.family = τ'.family)
    (hval : ∀ q (hq : q ∈ τ.family.total) (hq' : q ∈ τ'.family.total),
      let x := (τ.str : TangentField (colouredFrameType Directions) τ.family.total).value ⟨q, hq⟩
      let x' :=
        (τ'.str : TangentField (colouredFrameType Directions) τ'.family.total).value ⟨q, hq'⟩
      x.1 = x'.1 ∧ x.2.1 0 ^ 2 + x.2.1 1 ^ 2 = x'.2.1 0 ^ 2 + x'.2.1 1 ^ 2) :
    ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L ((fieldProduct.app d).app L τ) =
      ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L ((fieldProduct.app d).app L τ') := by
  have e := Extension.value_frameAt (QuotientGroup.mk 1 : Signs 2)
    (d := d) (L := L) ((fieldProduct.app d).app L τ)
  have e' := Extension.value_frameAt (QuotientGroup.mk 1 : Signs 2)
    (d := d) (L := L) ((fieldProduct.app d).app L τ')
  refine StructuredFamily.eq_of_value_eq
    (e.1.trans (Eq.trans ?_ e'.1.symm)) fun p hp hp' ↦ ?_
  · exact congrArg (fun F ↦ CobordismLow.Slices.suspBordism
      (k := fun i : Fin 2 ↦ (d.2.unop i).len) F) hfam
  have hq : p ∈ ((fieldProduct.app d).app L τ).1.total := e.1 ▸ hp
  have hq' : p ∈ ((fieldProduct.app d).app L τ').1.total := e'.1 ▸ hp'
  refine (e.2 p hp hq).trans (Eq.trans ?_ (e'.2 p hp' hq').symm)
  exact mk_suspFrame_eq (hval _ _ _).1 (hval _ _ _).2

/-- The length of a colour, moved to one, as a standard direction. -/
def lengthPath :
    C(I × (colouredFrameType Directions).Value, (colouredFrameType Directions).Value) :=
  heightPath.comp ⟨fun z ↦ (z.1, (z.2.1, (⟨√(z.2.2.1 0 ^ 2 + z.2.2.1 1 ^ 2),
    Real.sqrt_pos.2 (sq_add_sq_pos z.2.2)⟩ : Heights))), continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
        (Real.continuous_sqrt.comp ((((continuous_apply 0).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd))).pow 2).add (((continuous_apply 1).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).pow 2))) _))⟩

/-- The moved lengths keep the fields admissible. -/
theorem isAdmissible_lengthPath (t : I) (V : Submodule ℝ (Ambient 1))
    (x : (colouredFrameType Directions).Value)
    (hx : (colouredFrameType Directions).IsAdmissible V x) :
    (colouredFrameType Directions).IsAdmissible V (atTime lengthPath t x) :=
  ⟨hx.1, trivial⟩

/-- The oriented products, through products with the standard direction. -/
theorem orientedProduct_eq : orientedProduct =
    Functor.whiskerLeft forgetLast Extension.baseColour ≫ fieldProduct ≫
      frameAt (QuotientGroup.mk 1 : Signs 2) := by
  rw [fieldProduct, frameAt, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Oriented products of coloured curves with their lengths moved. -/
def lengthPairing (d : CobordismLow.Local.Index 2) :
    (colouredFields Directions).obj d ⊗ Δ[1] ⟶
      (fieldBord (structureClassType 2 (Signs 2))).obj d :=
  deformMap lengthPath isAdmissible_lengthPath (forgetLast.obj d) ≫ fieldProduct.app d ≫
    (frameAt (QuotientGroup.mk 1 : Signs 2)).app d

/-- They are natural in the index. -/
theorem map_lengthPairing (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    (colouredFields Directions).map f ▷ Δ[1] ≫ lengthPairing d' =
      lengthPairing d ≫ (fieldBord (structureClassType 2 (Signs 2))).map f := by
  rw [lengthPairing, lengthPairing, Category.assoc, Category.assoc, ← NatTrans.naturality,
    ← NatTrans.naturality_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CobordismLow.Opens.map_deformMap lengthPath isAdmissible_lengthPath (forgetLast.map f))).trans
      (Category.assoc _ _ _))

/-- At time zero they are the oriented products. -/
theorem ι₀_lengthPairing (d : CobordismLow.Local.Index 2) :
    SSet.ι₀ ≫ lengthPairing d =
      fieldProduct.app d ≫ (frameAt (QuotientGroup.mk 1 : Signs 2)).app d := by
  rw [lengthPairing, ← Category.assoc, CobordismLow.Opens.ι₀_deformMap]
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    frameAt_fieldProduct_congr
      (((fieldBordMap (atTime lengthPath 0) (isAdmissible_lengthPath 0)).app
        (forgetLast.obj d)).app L x) x ?_ fun q hq hq' ↦ ⟨?_, ?_⟩
  · rfl
  · rfl
  · have key : ∀ y : (colouredFrameType Directions).Value,
        (atTime lengthPath 0 y).2.1 0 ^ 2 + (atTime lengthPath 0 y).2.1 1 ^ 2 =
          y.2.1 0 ^ 2 + y.2.1 1 ^ 2 := fun y ↦ by
      change (![0, (1 - ((0 : I) : ℝ)) * √(y.2.1 0 ^ 2 + y.2.1 1 ^ 2) + (0 : I)] : Fin 2 → ℝ) 0 ^ 2
        + (![0, (1 - ((0 : I) : ℝ)) * √(y.2.1 0 ^ 2 + y.2.1 1 ^ 2) + (0 : I)] : Fin 2 → ℝ) 1 ^ 2 = _
      simp [Real.sq_sqrt (sq_add_sq_pos y.2).le]
    exact key _

/-- At time one they forget the colours. -/
theorem ι₁_lengthPairing (d : CobordismLow.Local.Index 2) :
    SSet.ι₁ ≫ lengthPairing d = RotationSphere.forgetColour.app d ≫ orientedProduct.app d := by
  rw [lengthPairing, ← Category.assoc, CobordismLow.Opens.ι₁_deformMap, orientedProduct_eq,
    NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc (RotationSphere.forgetColour.app d)]
  refine congrArg (· ≫ (fieldProduct.app d ≫
    (frameAt (QuotientGroup.mk 1 : Signs 2)).app d)) ?_
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ?_
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ Prod.ext ?_ (Subtype.ext (funext
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · rfl
  · rfl
  · exact Extension.baseDirection_apply.1.symm
  · exact ((by simp : ∀ r : ℝ, (1 - (1 : ℝ)) * r + 1 = 1) _).trans
      Extension.baseDirection_apply.2.symm

/-- The moved lengths do not see rotations of the colours. -/
theorem deformValue_rotateColours {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (u : C(Canon.TopologicalSimplex a.len, I))
    (g : C(Canon.TopologicalSimplex a.len, Matrix.rotationGroup 2))
    (x : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a) :
    CobordismLow.Opens.deformValue lengthPath isAdmissible_lengthPath u (rotateColours g x) =
      CobordismLow.Opens.deformValue lengthPath isAdmissible_lengthPath u x := by
  have key : ∀ (t : I) (r : Matrix.rotationGroup 2) (e : (frameType 1 1).Value) (b : Directions),
      lengthPath (t, (e, r • b)) = lengthPath (t, (e, b)) := fun t r e b ↦
    congrArg heightPath (Prod.ext rfl (Prod.ext rfl (Subtype.ext
      (congrArg Real.sqrt (rotateDirection_sq r b)))))
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ key _ _ _ _

/-- Rotating the colours does not change the pairing. -/
theorem lengthPairing_smulApp (d : CobordismLow.Local.Index 2) (L : SimplexCategoryᵒᵖ)
    (g : planeRotations.obj L) (x : ((colouredFields Directions).obj d).obj L)
    (t : (Δ[1] : SSet.{0}).obj L) :
    (lengthPairing d).app L
        (smulApp planeRotations ((colouredFields Directions).obj d) g x, t) =
      (lengthPairing d).app L (x, t) := by
  let H : (colouredFields Directions).obj d ⟶ (fieldBord (structureClassType 2 (Signs 2))).obj d :=
    fieldProduct.app d ≫ (frameAt (QuotientGroup.mk 1 : Signs 2)).app d
  have e : ∀ z, (lengthPairing d).app L z =
      H.app L ((deformMap lengthPath isAdmissible_lengthPath (forgetLast.obj d)).app L z) :=
    fun _ ↦ rfl
  refine (e _).trans (Eq.trans (congrArg (H.app L) ?_) (e _).symm)
  exact deformValue_rotateColours (k := fun i ↦ ((forgetLast.obj d).2.unop i).len)
    (Canon.Bordism.edgeParam t)
    (CobordismLow.stdRestrict (P := Matrix.rotationGroup 2) g) x

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The moved lengths at a time, as values of an oriented theory. -/
theorem restrict_lengthPairing_app
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (t : (Δ[1] : SSet.{0}) _⦋0⦌)
    (k : colouredFields Directions ⟶ fieldBord (structureClassType 2 (Signs 2)))
    (hk : ∀ d, lift (𝟙 _) (SSet.const t) ≫ lengthPairing d = k.app d) :
    (coherentNat.restrict lengthPairing map_lengthPairing W).app (op ⦋0⦌) t =
      (coherentNat.precomp k (Functor.uncurry.obj C)).app (op ⦋0⦌) W := by
  have e : ∀ {X : SSet.{0}} (x : X _⦋0⦌), X.map (⦋0⦌.const ⦋0⦌ 0).op x = x := fun x ↦ by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rw [← lift_const_pair lengthPairing map_lengthPairing t k hk]
  refine congrArg ((coherentNat.pair lengthPairing map_lengthPairing _).app (op ⦋0⦌))
    (Prod.ext ?_ ?_)
  · exact e W
  · exact (e t).symm

/-- The restriction of the positive theory is the start of the moved lengths. -/
theorem restrictFields_precomp_frameAt
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌) :
    (restrictFields C).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W) =
      (coherentNat.restrict lengthPairing map_lengthPairing W).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  rw [restrict_lengthPairing_app W _ (fieldProduct ≫ frameAt (QuotientGroup.mk 1 : Signs 2))
    (fun d ↦ ι₀_lengthPairing d), coherentNat.precomp_comp, NatTrans.comp_app_apply]
  rfl

/-- The theory without colours is the end of the moved lengths. -/
theorem forgetColourTheory_precomp_orientedProduct
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌) :
    (forgetColourTheory C).app (op ⦋0⦌)
        ((coherentNat.precomp orientedProduct _).app (op ⦋0⦌) W) =
      (coherentNat.restrict lengthPairing map_lengthPairing W).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  rw [restrict_lengthPairing_app W _ (RotationSphere.forgetColour ≫ orientedProduct)
    (fun d ↦ ι₁_lengthPairing d), coherentNat.precomp_comp, NatTrans.comp_app_apply]
  rfl

/-- **The vertex of an oriented theory**: its pullback to framed bordisms with the path of moved
lengths, over its theory without colours on the products with the standard direction. -/
def positiveCap
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌) :
    (fieldsFibre C ((coherentNat.precomp orientedProduct _).app (op ⦋0⦌) W)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk
    (SSet.const ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))
    (𝟙 (Δ[0] : SSet.{0}))
    (MonoidalClosed.curry (fst _ _ ≫ coherentNat.restrict lengthPairing map_lengthPairing W))
    (by
      rw [SSet.const_comp, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        lift_fst_assoc,
        SSet.const_comp, restrictFields_precomp_frameAt])
    (by
      rw [Category.id_comp, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        lift_fst_assoc,
        SSet.const_comp, forgetColourTheory_precomp_orientedProduct]))

/-- Its theory is the pullback along the positive frames. -/
theorem fst_positiveCap
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌) :
    (hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) (positiveCap W) =
      (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W := by
  rw [positiveCap, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]

/-- Its path is that of the moved lengths. -/
theorem path_positiveCap
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (L : SimplexCategoryᵒᵖ) (i : op ⦋0⦌ ⟶ L) (t : (Δ[1] : SSet.{0}).obj L) :
    ((hoPullback.path (restrictFields C) _).app (op ⦋0⦌) (positiveCap W)).app L i t =
      (coherentNat.restrict lengthPairing map_lengthPairing W).app L t := by
  rw [positiveCap, ← SSet.yonedaEquiv_comp, hoPullback.mk_path]
  rfl

/-- **The moved lengths are fixed by the rotations.** -/
theorem smulApp_restrict_lengthPairing
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L) (t : (Δ[1] : SSet.{0}).obj L) :
    letI := fieldTheoryModObj C
    smulApp planeRotations _ g
        ((coherentNat.restrict lengthPairing map_lengthPairing W).app L t) =
      (coherentNat.restrict lengthPairing map_lengthPairing W).app L t := by
  refine Subtype.ext (funext fun n ↦ funext fun j ↦ ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine NatTrans.ext (funext fun k ↦ ?_)
  ext y
  refine Prod.ext ?_ rfl
  exact lengthPairing_smulApp j.left k _ y.1 _

/-- **The vertex of an oriented theory.** If the constant fixed point at the pullback of `W`
shares a component with the fixed theory of a fixed point over the cap `v`, then the vertex of
`W` shares one with `v` among the caps of all theories without colours. -/
theorem π₀_mk_positiveVertex_eq (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v : (fieldsFibre C u) _⦋0⦌)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (a : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints planeRotations
        (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u))) _⦋0⦌)
    (ha : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) a =
        (fibreComparison C u).app (op ⦋0⦌) v)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌)
    (hb : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel C).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))))
    (h : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      SSet.π₀.mk b = SSet.π₀.mk
        ((fixedTheories C ((smoothTheory C).app (op ⦋0⦌) u)).app (op ⦋0⦌) a)) :
    SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) _).app (op ⦋0⦌)
        (positiveCap W)) =
      SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v) := by
  let _ := planeTheoryModObj C
  let _ := curveTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  let _ := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
  have := isModHom_restrictCurves C
  have := isModHom_fromFieldModel_plane C
  have := isModHom_fixedVertexFibre_fst (restrictCurves C) _
    (smulApp_constantColour_vertex C ((smoothTheory C).app (op ⦋0⦌) u))
  refine π₀_mk_fixedFieldsVertex_eq hC hd _ u (positiveCap W) ?_ ?_ v a ha b
    (by rw [hb, fst_positiveCap]) (h.trans (congrArg SSet.π₀.mk ?_))
  · rw [fst_positiveCap]
    exact fun L g ↦ Extension.smulApp_precomp_frameAt_pos C W L g
  · intro L g i t
    rw [path_positiveCap]
    exact smulApp_restrict_lengthPairing W L g t
  · refine Subtype.ext ?_
    refine (homotopyFixedPoints.map_app_zero_val _ a).trans ?_
    rfl

end FusionFieldTheory.TwoDim
