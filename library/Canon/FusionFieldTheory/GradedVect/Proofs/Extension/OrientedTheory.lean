/-
Oriented theories of surfaces from fixed points of the rotations.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignsBack
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveAction
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PairingFixedPoints
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.Assembly

/-!
# Oriented theories of surfaces from fixed points

A frame forgets to the class of the positive sign. The rotations do not see this, so an oriented
theory of surfaces pulls back to a theory of framed surfaces fixed by them. Conversely a fixed
point of the rotations is the constant one at such a pullback: choose a classifying pair, map
pairs of tangent vectors equivariantly to its total space through the sequences of their
coordinates, and join the two readings of a framed bordism along the paths between sequences.

## Main definitions

* `FusionFieldTheory.Extension.pairTuples h`: bordisms with a frame, parameters and times as
  bordisms with classes of points.

## Main results

* `FusionFieldTheory.Extension.frameAt_pos_smulApp`: forgetting a frame is invariant.
* `FusionFieldTheory.Extension.exists_orientedFieldTheory`: every fixed point of the rotations
  comes from an oriented theory.
* `FusionFieldTheory.Extension.smulApp_precomp_frameAt_pos`: pulled back oriented theories are
  fixed.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (stdRestrict)
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ}

section PairWith

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (u : P)

/-- A frame with a point, as a class. -/
def pairWith : C((frameType n n).Value, (structureClassType n P).Value) :=
  ⟨fun v ↦ Quotient.mk _ (u, v), continuous_quotient_mk'.comp (Continuous.prodMk_right u)⟩

/-- Reading a frame at a point takes the values to their classes with the point. -/
theorem value_frameAt {d : CobordismLow.Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((CobordismLow.Opens.fieldBord (frameType n n)).obj d).obj L) :
    (((frameAt u).app d).app L σ).1 = σ.1 ∧
      ∀ p (hp : p ∈ (((frameAt u).app d).app L σ).1.total) (hp' : p ∈ σ.1.total),
        ((((frameAt u).app d).app L σ).2 : TangentField (structureClassType n P) _).value ⟨p, hp⟩ =
          pairWith u ((σ.2 : TangentField (frameType n n) σ.1.total).value ⟨p, hp'⟩) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, ((framesIso n).hom.app d).app L τ = σ :=
    ⟨((framesIso n).inv.app d).app L σ,
      ConcreteCategory.congr_hom (NatTrans.congr_app ((framesIso n).inv_hom_id_app d) L) σ⟩
  have e : ((frameAt u).app d).app L (((framesIso n).hom.app d).app L τ) =
      ((pairingAt u).app d).app L τ := by
    rw [frameAt]
    exact congrArg (((pairingAt u).app d).app L) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((framesIso n).hom_inv_id_app d) L) τ)
  rw [e]
  exact ⟨rfl, fun _ _ _ ↦ rfl⟩

end PairWith

attribute [local instance] TwoDim.planeFramesModObj TwoDim.planeFramesIsModHom

/-- Forgetting a frame to the positive sign does not see rotations. -/
theorem frameAt_pos_smulApp (d : CobordismLow.Local.Index 2) (L : SimplexCategoryᵒᵖ)
    (g : TwoDim.planeRotations.obj L)
    (σ : ((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d).obj L) :
    ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L
        (smulApp TwoDim.planeRotations ((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d) g σ) =
      ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L σ :=
  StructuredFamily.eq_of_value_eq
    ((value_frameAt _ _).1.trans (value_frameAt _ σ).1.symm) fun p hp hp' ↦ by
    have hσ : p ∈ σ.1.total := (value_frameAt (QuotientGroup.mk 1 : Signs 2) σ).1 ▸ hp'
    let a := stdRestrict (P := Matrix.rotationGroup 2) g p.2
    refine (((value_frameAt _ _).2 p hp hσ).trans ?_).trans
      ((value_frameAt (QuotientGroup.mk 1 : Signs 2) σ).2 p hp' hσ).symm
    refine (Quotient.sound (s := structureClassSetoid (Signs 2)) ⟨a.1, ?_, rfl⟩).symm
    refine mk_eq_mk_of_det_eq ?_
    exact ((congrArg (fun h : Matrix.orthogonalGroup (Fin 2) ℝ ↦ h.1.det) (mul_one a.1)).trans
      a.2).trans Matrix.det_one.symm

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **An oriented theory of surfaces pulls back to a fixed theory of framed surfaces.** -/
theorem smulApp_precomp_frameAt_pos
    (W : (coherentNat (CobordismLow.Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌) (L : SimplexCategoryᵒᵖ) (g : TwoDim.planeRotations.obj L) :
    letI := TwoDim.planeTheoryModObj C
    smulApp TwoDim.planeRotations _ g
        ((coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).map
          (L.unop.const ⦋0⦌ 0).op
          ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      (coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).map
        (L.unop.const ⦋0⦌ 0).op
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W) := by
  rw [← NatTrans.naturality_apply]
  exact smulApp_precomp_of_invariant _ frameAt_pos_smulApp g _

section Pairing

variable {A : Type} [TopologicalSpace A] {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P] 

/-- The vectors of a bordism with a frame are independent. -/
def frameTuple {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total) :
    IndependentTuples 2 :=
  ⟨(σ.str : TangentField (frameType 2 2) σ.family.total).value p,
    ((σ.str : TangentField (frameType 2 2) σ.family.total).isAdmissible p).1⟩

/-- A family with frames and a family of parameters give classes of the points `h` of parameters
and frames. -/
def tupleFamily {A' : Type} [TopologicalSpace A'] (h : C(A' × IndependentTuples 2, P)) {m : ℕ}
    {k : Fin 2 → ℕ} {a : SimplexCategory}
    (q : C(Canon.TopologicalSimplex a.len, A'))
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    StructuredFamily (fieldStructure (structureClassType 2 P)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ Quotient.mk _ (h (q p.1.2, frameTuple σ p), (frameTuple σ p).1)
    continuous_value := by
      have hv : Continuous fun p ↦ frameTuple σ p :=
        (σ.str : TangentField (frameType 2 2) σ.family.total).continuous_value.subtype_mk _
      exact continuous_quotient_mk'.comp ((h.continuous.comp ((q.continuous.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk hv)).prodMk
          (continuous_subtype_val.comp hv))
    isAdmissible := fun p u v e ↦ by
      obtain ⟨g, -, rfl⟩ := Quotient.exact e
      have hσ := (σ.str : TangentField (frameType 2 2) σ.family.total).isAdmissible p
      obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
      exact ⟨linearIndependent_frameSMul g hσ.1, (span_range_frameSMul _ _).trans
        (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hσ.2))
          ((finrank_span_eq_card hσ.1).trans ((Fintype.card_fin 2).trans hrank.symm)))⟩ } :
    TangentField (structureClassType 2 P) σ.family.total)⟩

/-- The pairing of bordisms with a frame and simplices of parameters and times into bordisms with
classes given by a map of times, parameters and frames. -/
def pairTuples (h : C((unitInterval × A) × IndependentTuples 2, P))
    (d : CobordismLow.Local.Index 2) :
    (CobordismLow.Opens.fieldBord (frameType 2 2)).obj d ⊗
        (ContinuousMap.yonedaPresheaf extSimplexTop A ⊗ Δ[1]) ⟶
      (CobordismLow.Opens.fieldBord (structureClassType 2 P)).obj d where
  app L := ↾fun z ↦ tupleFamily h (a := L.unop)
    ((edgeParam z.2.2).prodMk (stdRestrict (P := A) z.2.1)) z.1
  naturality L L' f := by
    ext z
    exact (congrArg₂ (fun t w ↦ tupleFamily h (a := L'.unop) (ContinuousMap.prodMk t w)
      (((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d).map f z.1))
      (edgeParam_map f z.2.2) (CobordismLow.stdRestrict_map z.2.1 f.unop)).trans rfl

/-- The family underlying an image of a family with fields. -/
theorem family_map {D : FieldType 2} {d d' : CobordismLow.Local.Index 2} (f : d ⟶ d')
    (L : SimplexCategoryᵒᵖ) (x : ((CobordismLow.Opens.fieldBord D).obj d).obj L) :
    StructuredFamily.family (((CobordismLow.Opens.fieldBord D).map f).app L x) =
      ((StructuredFamily.family x).reindex (HigherCat.Bridge.toCanonGamma.map f.1).toFun
        (fun _ ↦ OrderHom.id) (𝟙 _)).reindex
          some (fun i ↦ SimplexCategory.Hom.toOrderHom (f.2.unop i)) (𝟙 _) :=
  rfl

/-- The pairing is natural in the indices. -/
theorem pairTuples_natural (h : C((unitInterval × A) × IndependentTuples 2, P))
    (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    (CobordismLow.Opens.fieldBord (frameType 2 2)).map f ▷ _ ≫ pairTuples h d' =
      pairTuples h d ≫ (CobordismLow.Opens.fieldBord (structureClassType 2 P)).map f := by
  ext L z
  refine StructuredFamily.eq_of_value_eq ((family_map f L z.1).trans
    (family_map f L ((pairTuples h d).app L z)).symm) fun p hp hp' ↦ ?_
  refine congrArg (Quotient.mk _) (Prod.ext (congrArg h (Prod.ext
    (congrArg ((edgeParam z.2.2).prodMk (stdRestrict (P := A) z.2.1)) ?_) rfl)) rfl)
  show p.2 = Canon.TopologicalSimplex.map (𝟙 L.unop) (Canon.TopologicalSimplex.map (𝟙 L.unop) p.2)
  simp

variable [MulAction (Matrix.rotationGroup 2) A] [ContinuousSMul (Matrix.rotationGroup 2) A]

/-- A pairing with equivariant parameters is invariant under moving both arguments. -/
theorem pairTuples_smulApp (h : C((unitInterval × A) × IndependentTuples 2, P))
    (hh : ∀ (g : Matrix.rotationGroup 2) (t : unitInterval) (a : A) (v : IndependentTuples 2),
      h ((t, g • a), changeTuple g.1 v) = g.1 • h ((t, a), v))
    (d : CobordismLow.Local.Index 2) (c : SimplexCategoryᵒᵖ)
    (g : TwoDim.planeRotations.obj c)
    (x : ((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d).obj c)
    (a : (ContinuousMap.yonedaPresheaf extSimplexTop A).obj c) (t : (Δ[1] : SSet.{0}).obj c) :
    (pairTuples h d).app c
        (smulApp TwoDim.planeRotations ((CobordismLow.Opens.fieldBord (frameType 2 2)).obj d) g x,
          (smulApp TwoDim.planeRotations (ContinuousMap.yonedaPresheaf extSimplexTop A) g a, t)) =
      (pairTuples h d).app c (x, (a, t)) :=
  StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ by
    let b := stdRestrict (P := Matrix.rotationGroup 2) g p.2
    let v := frameTuple (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) ⟨p, hp'⟩
    exact (Quotient.sound (s := structureClassSetoid P) ⟨b.1,
      (hh b (edgeParam t p.2) (stdRestrict (P := A) a p.2) v).symm, rfl⟩).symm

end Pairing

open homotopyFixedPoints (universalSpace)

attribute [local instance] CobordismLow.framedBordModObj CobordismLow.framedBordIsModHom
  TwoDim.framesModObj TwoDim.framesIsModHom

section Homotopy

variable {A : Type} [TopologicalSpace A] [MulAction (Matrix.rotationGroup 2) A]
  [ContinuousSMul (Matrix.rotationGroup 2) A] {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  (h : C((unitInterval × A) × IndependentTuples 2, P))
  (u : (homotopyFixedPoints TwoDim.planeRotations
    (ContinuousMap.yonedaPresheaf extSimplexTop A)) _⦋0⦌)

/-- The pairing of framed bordisms, the universal space and times given by a map of times,
parameters and frames and a fixed point among the parameters. -/
def homotopyPairing (d : CobordismLow.Local.Index 2) :
    (Functor.uncurry.obj (PBordFrGamma 2 2)).obj d ⊗
        (universalSpace TwoDim.planeRotations ⊗ Δ[1]) ⟶
      (CobordismLow.Opens.fieldBord (structureClassType 2 P)).obj d :=
  ((TwoDim.toFrames 2).app d ⊗ₘ (fixedPointMap u ▷ Δ[1])) ≫ pairTuples h d

/-- The pairing is natural. -/
theorem homotopyPairing_natural (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d') :
    (Functor.uncurry.obj (PBordFrGamma 2 2)).map f ▷ _ ≫ homotopyPairing h u d' =
      homotopyPairing h u d ≫
        (CobordismLow.Opens.fieldBord (structureClassType 2 P)).map f := by
  rw [homotopyPairing, homotopyPairing, ← Category.assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, NatTrans.naturality, Category.id_comp,
    ← Category.comp_id (fixedPointMap u ▷ _), ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, MonoidalCategory.tensorHom_id, pairTuples_natural]
  simp only [Category.assoc, Category.comp_id]

/-- The pairing is invariant when the map is equivariant. -/
theorem homotopyPairing_smulApp
    (hh : ∀ (g : Matrix.rotationGroup 2) (t : unitInterval) (a : A) (v : IndependentTuples 2),
      h ((t, g • a), changeTuple g.1 v) = g.1 • h ((t, a), v))
    (d : CobordismLow.Local.Index 2) (c : SimplexCategoryᵒᵖ) (g : TwoDim.planeRotations.obj c)
    (x : ((Functor.uncurry.obj (PBordFrGamma 2 2)).obj d).obj c)
    (e : (universalSpace TwoDim.planeRotations).obj c) (t : (Δ[1] : SSet.{0}).obj c) :
    (homotopyPairing h u d).app c (smulApp
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ)) _
        ((extSing.map (Matrix.rotationGroup.inclusion 2 :
          C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app c g) x,
      (smulApp TwoDim.planeRotations _ g e, t)) = (homotopyPairing h u d).app c (x, (e, t)) := by
  refine (congrArg₂ (fun σ a ↦ (pairTuples h d).app c (σ, (a, t)))
    ((isModHom_iff_smulApp _ _ _ _).1 (TwoDim.isModHom_toFrames 2 d) c _ x)
    (u.2 c (c.unop.const ⦋0⦌ 0).op g e)).trans ?_
  exact pairTuples_smulApp h hh d c g _ _ t

/-- At time zero the pairing is that of framed bordisms and points. -/
theorem homotopyPairing_ι₀ (p : C(A, P)) (hp : ∀ a v, h ((0, a), v) = p a)
    (d : CobordismLow.Local.Index 2) :
    (Functor.uncurry.obj (PBordFrGamma 2 2)).obj d ◁ SSet.ι₀ ≫ homotopyPairing h u d =
      (Functor.uncurry.obj (PBordFrGamma 2 2)).obj d ◁ (fixedPointMap u ≫ extSing.map p) ≫
        CobordismLow.smoothPointPairing P d := by
  ext L ⟨x, e⟩
  refine StructuredFamily.eq_of_value_eq rfl fun q hq hq' ↦ ?_
  refine congrArg (fun b ↦ Quotient.mk _ (b, _)) ?_
  change h ((edgeParam ((SSet.ι₀.app L e).2) q.2, _), _) = p _
  rw [show edgeParam ((SSet.ι₀.app L e).2) q.2 = 0 from Subtype.ext (edgeParam_ι₀ e q.2), hp]
  rfl

/-- At time one it reads each frame at the positive sign and back to a class of points. -/
theorem homotopyPairing_ι₁ (ψ : C(IndependentTuples 2, P))
    (hψ : ∀ (g : Matrix.rotationGroup 2) (v : IndependentTuples 2),
      ψ (changeTuple g.1 v) = g.1 • ψ v)
    (hp : ∀ a v, h ((1, a), v) = ψ v) (d : CobordismLow.Local.Index 2) :
    (Functor.uncurry.obj (PBordFrGamma 2 2)).obj d ◁ SSet.ι₁ ≫ homotopyPairing h u d =
      fst _ _ ≫ (TwoDim.toFrames 2 ≫
        frameAt (QuotientGroup.mk 1 : Signs 2) ≫ signsBack ψ hψ).app d := by
  ext L ⟨x, e⟩
  let σ := ((TwoDim.toFrames 2).app d).app L x
  have hv := value_frameAt (QuotientGroup.mk 1 : Signs 2) σ
  refine StructuredFamily.eq_of_value_eq hv.1.symm fun q hq hq' ↦ ?_
  change Quotient.mk _ (h ((edgeParam ((SSet.ι₁.app L e).2) q.2, _), _), _) =
    signsBackValue ψ hψ _
  rw [show edgeParam ((SSet.ι₁.app L e).2) q.2 = 1 from Subtype.ext (edgeParam_ι₁ e q.2), hp]
  let v := frameTuple (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) ⟨q, hq⟩
  have hm : (Quotient.mk _ (QuotientGroup.mk 1, v.1) :
      (structureClassType 2 (Signs 2)).Value) ∈ independentClasses 2 := fun u' w e' ↦ by
    obtain ⟨g, -, rfl⟩ := Quotient.exact e'
    exact linearIndependent_frameSMul g v.2
  refine (signsBackValue_pos ψ hψ v hm).symm.trans
    (congrArg (signsBackValue ψ hψ) (Subtype.ext ?_))
  exact (hv.2 q _ hq).symm

end Homotopy

/-- **The oriented theory of surfaces of a fixed point of the rotations.** A homotopy fixed point
of the rotations on framed two-dimensional field theories is, up to a path of homotopy fixed
points, constant at an oriented theory pulled back along forgetting the frames. -/
theorem exists_orientedFieldTheory (hC : IsSymmetricMonoidalComplete C)
    (s : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints TwoDim.planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    ∃ (W : (coherentNat (CobordismLow.Opens.fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj C)) _⦋0⦌)
      (b : (homotopyFixedPoints TwoDim.planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌),
      b.1 = Functor.HomObj.ofNatTrans (SSet.const ((TwoDim.fromFieldModel C).app (op ⦋0⦌)
          ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))) ∧
        SSet.π₀.mk b = SSet.π₀.mk s ∧
        SSet.π₀.mk ((TwoDim.fromFieldModel C).app (op ⦋0⦌)
            ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
          SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  obtain ⟨X, Q, _, _, _, _, _, _, E, _, _, _, _, _, _, pr, φ, hφ⟩ :=
    exists_rotationGroup_classifyingReduction 2
  obtain ⟨Ψ, hΨ⟩ := exists_equivariant_sequenceMap hφ.2.1.1 hφ.2.1.2
  obtain ⟨u'⟩ := CobordismGeneral.StructureGroup.nonempty_homotopyFixedPoints_extSing
    (G := Matrix.rotationGroup 2) (P := Sequences) ⟨Sequences.base⟩
    subsingleton_homotopyGroup_sequences
  let xΨ : (equivariantHom TwoDim.planeRotations
      (ContinuousMap.yonedaPresheaf extSimplexTop Sequences)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).toSSet _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans (extSing.map Ψ),
      fun _ _ _ _ ↦ ContinuousMap.ext fun _ ↦ hΨ _ _⟩
  let u := (homotopyFixedPoints.map xΨ).app (op ⦋0⦌) u'
  obtain ⟨W₀, hW, -⟩ :=
    exists_classesTheory_of_fixedPoint (Matrix.rotationGroup.inclusion 2) hC s hφ u
  -- the point of a pair
  let ψ : C(IndependentTuples 2, (Bundle.orthonormalFrameBundle 2 E).TotalSpace) :=
    ⟨fun v ↦ φ (Ψ (pairSequence v)), hφ.2.2.1.comp (Ψ.continuous.comp pairSequence.continuous)⟩
  have hψ : ∀ (g : Matrix.rotationGroup 2) (v : IndependentTuples 2),
      ψ (changeTuple g.1 v) = g.1 • ψ v := fun g v ↦ by
    change φ (Ψ (pairSequence (changeTuple g.1 v))) = g.1 • φ (Ψ (pairSequence v))
    rw [pairSequence_frameSMul, hΨ]
    exact hφ.2.2.2.2 g _
  let W := (coherentNat.precomp (signsBack ψ hψ) _).app (op ⦋0⦌) W₀
  -- the path from the point of a parameter to the point of a pair
  let H : C((unitInterval × Sequences) × IndependentTuples 2,
      (Bundle.orthonormalFrameBundle 2 E).TotalSpace) :=
    ⟨fun z ↦ φ (Ψ (interleave (z.1.1, z.1.2, pairSequence z.2))),
      hφ.2.2.1.comp (Ψ.continuous.comp (interleave.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
          (pairSequence.continuous.comp continuous_snd)))))⟩
  have hH : ∀ (g : Matrix.rotationGroup 2) (t : unitInterval) (a : Sequences)
      (v : IndependentTuples 2), H ((t, g • a), changeTuple g.1 v) = g.1 • H ((t, a), v) :=
    fun g t a v ↦ by
      change φ (Ψ (interleave (t, g • a, pairSequence (changeTuple g.1 v)))) =
        g.1 • φ (Ψ (interleave (t, a, pairSequence v)))
      rw [pairSequence_frameSMul, interleave_smul, hΨ]
      exact hφ.2.2.2.2 g _
  let β := frameAt (QuotientGroup.mk 1 : Signs 2) ≫ signsBack ψ hψ
  obtain ⟨b, hb, hbW⟩ := exists_constFixedPoint_eq_of_pairingHomotopy (C := C)
    (Matrix.rotationGroup.inclusion 2) hφ u W₀ β (homotopyPairing H u')
    (homotopyPairing_natural H u') (homotopyPairing_smulApp H u' hH)
    (fun d ↦ (homotopyPairing_ι₀ H u' ((⟨φ, hφ.2.2.1⟩ : C(Q, _)).comp Ψ)
      (fun a v ↦ congrArg (fun z ↦ φ (Ψ z)) (interleave_zero a _)) d).trans rfl)
    (homotopyPairing_ι₁ H u' ψ hψ fun a v ↦
      congrArg (fun z ↦ φ (Ψ z)) (interleave_one a _))
  have e : (coherentNat.precomp β (Functor.uncurry.obj C)).app (op ⦋0⦌) W₀ =
      (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_comp _ _ _) (op ⦋0⦌)) W₀
  have hb' := hb.trans (congrArg (fun w ↦ Functor.HomObj.ofNatTrans
    (SSet.const ((TwoDim.fromFieldModel C).app (op ⦋0⦌) w))) e)
  refine ⟨W, b, hb', hbW.trans hW, ?_⟩
  have h := congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget TwoDim.planeRotations
    (symmMonoidalFun (PBordFrGamma 2 2) C).core)) (hbW.trans hW)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  refine (homotopyFixedPoints.forget_app_of_eq_const TwoDim.planeRotations
    (symmMonoidalFun (PBordFrGamma 2 2) C).core _ _ b hb').trans ?_ |>.symm
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

end FusionFieldTheory.Extension
