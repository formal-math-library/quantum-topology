import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.FusionFieldTheory.GradedVect.Proofs.Rotation.ContinuousAction
import Canon.HigherCat.SingularCompHom

/-!
# The orthogonal group on bordisms with a frame as field

The singular simplicial group of `O(n)` changes the frames of the bordisms with a frame as field,
parameter by parameter, and the comparison of the framed bordisms with these is equivariant.  So
restriction along the comparison is an equivariant weak equivalence from the coherent
transformations out of the bordisms with a frame to the framed field theories.

## Main definitions

* `FusionFieldTheory.TwoDim.framesModObj`: the action on bordisms with a frame as field.
* `FusionFieldTheory.TwoDim.toFrames n`: the framed bordisms as bordisms with a frame as field.
* `FusionFieldTheory.TwoDim.fromFieldModel C`: transformations out of the bordisms with a frame as
  framed field theories.

## Main results

* `FusionFieldTheory.TwoDim.isModHom_fromFieldModel`
* `FusionFieldTheory.TwoDim.isWeakEquivalence_fromFieldModel`
* `FusionFieldTheory.TwoDim.fromFieldModel_evalPoint`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (framedBordModObj framedBordIsModHom stdRestrict)
open CobordismGeneral.Assembly (framesIso framesPoint)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A tuple of vectors changed by a matrix is admissible where the tuple is. -/
theorem isAdmissible_frameSMul (g : Matrix.orthogonalGroup (Fin n) ℝ) {v : Fin n → Ambient n}
    {W : Submodule ℝ (Ambient n)} (h : (frameType n n).IsAdmissible W v) :
    (frameType n n).IsAdmissible W (Canon.frameSMul g v) := by
  refine ⟨?_, fun j ↦ Submodule.sum_mem _ fun i _ ↦ W.smul_mem _ (h.2 i)⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
    ← Set.finrank]
  exact linearIndependent_iff_card_eq_finrank_span.1 h.1

/-- Tuples of vectors changed by matrices vary continuously. -/
theorem continuous_frameSMul {P : Type} [TopologicalSpace P]
    {g : P → Matrix.orthogonalGroup (Fin n) ℝ} {v : P → Fin n → Ambient n}
    (hg : Continuous g) (hv : Continuous v) : Continuous fun p ↦ Canon.frameSMul (g p) (v p) :=
  continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp (continuous_apply j)).comp
      (continuous_subtype_val.comp hg)).smul ((continuous_apply i).comp hv)

/-- A family with a frame as field, its frames changed by a family of matrices. -/
def changeFrames (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) :
    StructuredFamily (fieldStructure (frameType n n)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ Canon.frameSMul (g p.1.2) ((σ.str : TangentField _ σ.family.total).value p)
    continuous_value := continuous_frameSMul
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val))
      (σ.str : TangentField _ σ.family.total).continuous_value
    isAdmissible := fun p ↦
      isAdmissible_frameSMul _ ((σ.str : TangentField _ σ.family.total).isAdmissible p) } :
    TangentField (frameType n n) σ.family.total)⟩

/-- The unit matrix changes no frame. -/
theorem changeFrames_one (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) :
    changeFrames (ContinuousMap.const _ 1) σ = σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Canon.frameSMul_one _

/-- Changes of frames in succession multiply. -/
theorem changeFrames_mul
    (g h : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) :
    changeFrames ⟨fun s ↦ g s * h s, g.continuous.mul h.continuous⟩ σ =
      changeFrames g (changeFrames h σ) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Canon.frameSMul_mul _ _ _

/-- Changes of frames commute with reindexing, the matrices pulled back. -/
theorem changeFrames_reindex {m' : ℕ} {k' : Fin n → ℕ} {b : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k b)
    (φ : Fin m → Option (Fin m')) (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    changeFrames (g.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ r f) =
      (changeFrames g σ).reindex φ r f :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The orthogonal group acts on the bordisms with a frame as field by changing the frames. -/
@[reducible]
def framesModObj (d : CobordismLow.Local.Index n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((CobordismLow.Opens.fieldBord (frameType n n)).obj d) where
  smul :=
    { app := fun L ↦ ↾fun z ↦ changeFrames (a := L.unop) (stdRestrict z.1) z.2
      naturality := fun L L' f ↦ by
        ext ⟨g, σ⟩
        exact (congrArg (fun w ↦ changeFrames (a := L'.unop) w _)
          (CobordismLow.stdRestrict_map g f.unop)).trans
            (changeFrames_reindex (stdRestrict g) σ some (fun _ ↦ OrderHom.id) f.unop) }
  one_smul := by
    ext L ⟨u, σ⟩
    exact changeFrames_one σ
  mul_smul := by
    ext L ⟨⟨g, h⟩, σ⟩
    exact changeFrames_mul (stdRestrict g) (stdRestrict h) σ

attribute [local instance] framesModObj framedBordModObj framedBordIsModHom
  Rotation.continuousModObj

/-- The maps of the diagram of bordisms with a frame are equivariant. -/
theorem framesIsModHom (d d' : CobordismLow.Local.Index n) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((CobordismLow.Opens.fieldBord (frameType n n)).map f) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g σ ↦ ?_
  rw [CobordismLow.Opens.fieldBord_map_apply, CobordismLow.Opens.fieldBord_map_apply]
  refine (Eq.trans ?_ (changeFrames_reindex (stdRestrict g) σ _ _ (𝟙 L.unop))).symm
  exact congrArg (fun w ↦ changeFrames (a := L.unop) w _) (by
    rw [Canon.TopologicalSimplex.map_id]
    rfl)

attribute [local instance] framesIsModHom

variable (n)

/-- The framed bordisms as bordisms with a frame as field. -/
def toFrames : Functor.uncurry.obj (PBordFrGamma n n) ⟶
    CobordismLow.Opens.fieldBord (frameType n n) :=
  CobordismLow.toContinuousBord n ≫ (framesIso n).hom

/-- Reading a framing as a frame is equivariant, so the rotations of the continuous model and the
changes of frames agree. -/
theorem isModHom_framesIso_hom (d : CobordismLow.Local.Index n) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((framesIso n).hom.app d) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ ↦
    StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The framed bordisms map equivariantly to the bordisms with a frame as field. -/
theorem isModHom_toFrames (d : CobordismLow.Local.Index n) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((toFrames n).app d) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g p ↦ ?_
  exact (congrArg (((framesIso n).hom.app d).app L)
    ((isModHom_iff_smulApp _ _ _ _).1 (Rotation.isModHom_toContinuousBord_app d) L g p)).trans
    ((isModHom_iff_smulApp _ _ _ _).1 (isModHom_framesIso_hom n d) L g _)

/-- The point goes to the point with its standard frame. -/
theorem toFrames_app_point :
    ((toFrames n).app (CobordismLow.objectIndex n)).app (op ⦋0⦌) (PBordFrGamma.point n) =
      framesPoint n :=
  congrArg (((framesIso n).hom.app (CobordismLow.objectIndex n)).app (op ⦋0⦌))
    (CobordismLow.toContinuousBord_app_point n)

variable {n} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- Coherent transformations out of the bordisms with a frame, as framed field theories. -/
def fromFieldModel :
    coherentNat (CobordismLow.Opens.fieldBord (frameType n n)) (Functor.uncurry.obj C) ⟶
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  coherentNat.precomp (fst (Functor.uncurry.obj (PBordFrGamma n n))
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ toFrames n) _

/-- The action of the orthogonal group on transformations out of bordisms with a frame. -/
@[reducible]
def fieldModelModObj :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (coherentNat (CobordismLow.Opens.fieldBord (frameType n n)) (Functor.uncurry.obj C)) :=
  coherentNat.modObj _ _ _

/-- The change of model is equivariant for the orthogonal group. -/
theorem isModHom_fromFieldModel :
    letI := fieldModelModObj C
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (fromFieldModel C) := by
  let R : CobordismLow.Local.Diagram n :=
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
  let F := Functor.uncurry.obj (PBordFrGamma n n)
  let _ : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d ↦ tensorLeftModObj G (F.obj d) (R.obj d)
  have _ : ∀ (d d' : CobordismLow.Local.Index n) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
    fun _ _ f ↦ isModHom_tensorHom G _ (F.map f) (R.map f)
  have : ∀ d, IsModHom G ((fst F R ≫ toFrames n).app d) := fun d ↦ by
    have := isModHom_toFrames n d
    refine (isModHom_iff_smulApp G _ _ _).2 fun L g z ↦ ?_
    exact (isModHom_iff_smulApp G _ _ _).1 this L g z.1
  exact CobordismLow.PairOrbit.isModHom_precomp (G := G) (fst F R ≫ toFrames n) _

/-- The change of model through a continuous homomorphism to the orthogonal group is
equivariant. -/
theorem isModHom_fromFieldModel_compHom {H : Type} [TopologicalSpace H] [Group H]
    [IsTopologicalGroup H] (χ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    letI := @extSing.compHom _ _ _ _ _ _ _ _ χ _ (fieldModelModObj C)
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop H) (fromFieldModel C) := by
  let _ := fieldModelModObj C
  have := isModHom_fromFieldModel C
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  let _ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H)
      (coherentNat (CobordismLow.Opens.fieldBord (frameType n n)) (Functor.uncurry.obj C)) :=
    extSing.compHom χ _
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g x ↦ ?_
  exact (isModHom_iff_smulApp _ _ _ _).1 (isModHom_fromFieldModel C) L
    ((extSing.map (χ : C(H, Matrix.orthogonalGroup (Fin n) ℝ))).app L g) x

/-- **The change of model is a weak equivalence** into a symmetric monoidal complete target. -/
theorem isWeakEquivalence_fromFieldModel (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (fromFieldModel C) := by
  refine Bridge.isWeakEquivalence_precomp (G := Functor.uncurry.obj C) (fun d ↦ ?_)
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have h₁ : IsIso ((fst (Functor.uncurry.obj (PBordFrGamma n n))
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))).app d) := by
    have : IsIso ((lift (𝟙 (Functor.uncurry.obj (PBordFrGamma n n)))
        (symmMonoidalFun.toZeroCell (Functor.uncurry.obj (PBordFrGamma n n)))).app d) :=
      CobordismLow.isIso_pointCell_app n (PBordFrGamma n n) d
    exact IsIso.of_isIso_fac_left (congrArg (fun t : Functor.uncurry.obj (PBordFrGamma n n) ⟶
      Functor.uncurry.obj (PBordFrGamma n n) ↦ t.app d) (lift_fst (𝟙 _)
        (symmMonoidalFun.toZeroCell _)))
  rw [NatTrans.comp_app]
  refine (isWeakEquivalence_of_isIso _).comp ?_
  rw [toFrames, NatTrans.comp_app]
  exact (CobordismLow.isWeakEquivalence_toContinuousBord_app n d).comp
    (isWeakEquivalence_of_isIso _)

/-- The value at the point is the value at the point with its standard frame. -/
theorem fromFieldModel_evalPoint :
    fromFieldModel C ≫ PBordFrGamma.evalPoint n C =
      coherentNat.evalAt (G := Functor.uncurry.obj C) (CobordismLow.objectIndex n)
        (framesPoint n) := by
  have h : PBordFrGamma.evalPoint n C =
      coherentNat.precomp (symmMonoidalFun.pointCell (PBordFrGamma n n))
        (Functor.uncurry.obj C) ≫
      coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma n n))
        (CobordismLow.objectIndex n) (PBordFrGamma.point n) := by
    refine (symmMonoidalFun.evalObj_eq C _).trans (Eq.trans ?_
      (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell (PBordFrGamma n n))
        (CobordismLow.objectIndex n) (PBordFrGamma.point n)).symm)
    rfl
  have h' : symmMonoidalFun.pointCell (PBordFrGamma n n) ≫
      fst (Functor.uncurry.obj (PBordFrGamma n n))
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ toFrames n = toFrames n := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ toFrames n) (lift_fst _ _)).trans (Category.id_comp _)
  refine Eq.trans ?_ ((coherentNat.precomp_evalAt (toFrames n) (CobordismLow.objectIndex n)
    (PBordFrGamma.point n)).trans (congrArg (coherentNat.evalAt (G := Functor.uncurry.obj C)
      (CobordismLow.objectIndex n)) (toFrames_app_point n)))
  rw [h, fromFieldModel]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (coherentNat.precomp_comp _ _ _).symm.trans (congrArg (coherentNat.precomp · _) h')

end FusionFieldTheory.TwoDim
