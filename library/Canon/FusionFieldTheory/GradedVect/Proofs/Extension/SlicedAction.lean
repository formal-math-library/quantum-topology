/-
The orthogonal group on bordisms with sliced values.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Rotation.Stabilisation
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction

/-!
# The orthogonal group on slices

The orthogonal group of size `n + 1` changes sliced values as it changes frames: the tangential
parts and the last times are combined by the rows of the matrix. Products with the interval turn
this into the change of frames, and the standard sliced values carry the change of framings to
this action along the bordering.

## Main definitions

* `FusionFieldTheory.Extension.slicedSMul g x`: a sliced value changed by a matrix.
* `FusionFieldTheory.Extension.slicedModObj d`: the action on bordisms with sliced values.
* `FusionFieldTheory.Extension.slicedProduct n`: the products with the interval, with a frame as
  field.

## Main results

* `FusionFieldTheory.Extension.isModHom_slicedProduct`: products are equivariant.
* `FusionFieldTheory.Extension.standardSliced_smulApp`: standard sliced values are equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (stdRestrict objectIndex Opens.fieldBord Opens.value Opens.fieldBord_map_apply)
open CobordismGeneral.Slices
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory.Extension

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Orthogonal matrices preserve the pairing of coefficients and vectors. -/
theorem sum_frameSMul_smul_frameSMul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (b : Fin (n + 1) → ℝ) (v : Fin (n + 1) → V) :
    ∑ j, Canon.frameSMul g b j • Canon.frameSMul g v j = ∑ j, b j • v j := by
  have hg : ∀ i l, ∑ j, g.1 j i * g.1 j l = if i = l then (1 : ℝ) else 0 := fun i l ↦ by
    have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 g.2) i) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Canon.frameSMul, Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • v i) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ j, g.1 j l * b l * g.1 j i = b l * if l = i then 1 else 0 := fun l ↦ by
    rw [← hg l i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp [h]

/-- Changing a vector by an orthogonal matrix keeps it nonzero. -/
theorem frameSMul_ne_zero (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    {b : Fin (n + 1) → ℝ} (hb : b ≠ 0) : Canon.frameSMul g b ≠ 0 := fun h ↦ hb (by
  have e := congrArg (Canon.frameSMul g⁻¹) h
  rw [← Canon.frameSMul_mul, inv_mul_cancel, Canon.frameSMul_one] at e
  exact e.trans (funext fun j ↦ by simp [Canon.frameSMul]))

/-- A sliced value changed by a matrix. -/
def slicedSMul (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (x : (slicedType n).Value) :
    (slicedType n).Value :=
  (Canon.frameSMul g x.1, ⟨Canon.frameSMul g x.2.1, frameSMul_ne_zero g x.2.2⟩)

/-- The unit matrix changes no sliced value. -/
theorem slicedSMul_one (x : (slicedType n).Value) : slicedSMul 1 x = x :=
  Prod.ext (Canon.frameSMul_one _) (Subtype.ext (Canon.frameSMul_one _))

/-- Changes of sliced values in succession multiply. -/
theorem slicedSMul_mul (g h : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : (slicedType n).Value) : slicedSMul (g * h) x = slicedSMul g (slicedSMul h x) :=
  Prod.ext (Canon.frameSMul_mul _ _ _) (Subtype.ext (Canon.frameSMul_mul _ _ _))

/-- A changed sliced value is admissible where the value is. -/
theorem isAdmissible_slicedSMul (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    {W : Submodule ℝ (Ambient n)} {x : (slicedType n).Value}
    (hx : (slicedType n).IsAdmissible W x) : (slicedType n).IsAdmissible W (slicedSMul g x) := by
  have hle : ∀ (h : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (v : Fin (n + 1) → Ambient n),
      Submodule.span ℝ (Set.range (Canon.frameSMul h v)) ≤ Submodule.span ℝ (Set.range v) :=
    fun h v ↦ Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨Eq.trans (le_antisymm (hle g x.1) ?_) hx.1,
    (sum_frameSMul_smul_frameSMul g x.2.1 x.1).trans hx.2.1, fun c hc ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) (hle g⁻¹ (Canon.frameSMul g x.1))
    rw [← Canon.frameSMul_mul, inv_mul_cancel, Canon.frameSMul_one]
  · have hc' : c = Canon.frameSMul g (Canon.frameSMul g⁻¹ c) := by
      rw [← Canon.frameSMul_mul, mul_inv_cancel, Canon.frameSMul_one]
    rw [hc'] at hc ⊢
    obtain ⟨r, hr⟩ := hx.2.2 _ ((sum_frameSMul_smul_frameSMul g _ _).symm.trans hc)
    refine ⟨r, hr ▸ funext fun j ↦ ?_⟩
    simp [slicedSMul, Canon.frameSMul, Finset.mul_sum, mul_left_comm]

/-- A family with sliced values, its values changed by a family of matrices. -/
def changeSliced (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
    (σ : StructuredFamily (fieldStructure (slicedType n)) m k a) :
    StructuredFamily (fieldStructure (slicedType n)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ slicedSMul (g p.1.2) ((σ.str : TangentField _ σ.family.total).value p)
    continuous_value := by
      have hg : Continuous fun p : σ.family.total ↦ g p.1.2 :=
        g.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have hv := (σ.str : TangentField _ σ.family.total).continuous_value
      have hc : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
          [ContinuousAdd V] [ContinuousSMul ℝ V] {u : σ.family.total → Fin (n + 1) → V},
          Continuous u → Continuous fun p ↦ Canon.frameSMul (g p.1.2) (u p) := fun hu ↦
        continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
          (((continuous_apply i).comp (continuous_apply j)).comp
            (continuous_subtype_val.comp hg)).smul ((continuous_apply i).comp hu)
      exact (hc (continuous_fst.comp hv)).prodMk
        ((hc (continuous_subtype_val.comp (continuous_snd.comp hv))).subtype_mk _)
    isAdmissible := fun p ↦
      isAdmissible_slicedSMul _ ((σ.str : TangentField _ σ.family.total).isAdmissible p) } :
    TangentField (slicedType n) σ.family.total)⟩

/-- Changes of sliced values commute with reindexing, the matrices pulled back. -/
theorem changeSliced_reindex {m' : ℕ} {k' : Fin n → ℕ} {b : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len, Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
    (σ : StructuredFamily (fieldStructure (slicedType n)) m k b)
    (φ : Fin m → Option (Fin m')) (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    changeSliced (g.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ r f) =
      (changeSliced g σ).reindex φ r f :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The orthogonal group of size `n + 1` acts on the bordisms with sliced values. -/
@[reducible]
def slicedModObj (d : CobordismLow.Local.Index n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
      ((Opens.fieldBord (slicedType n)).obj d) where
  smul :=
    { app := fun L ↦ ↾fun z ↦ changeSliced (a := L.unop) (stdRestrict z.1) z.2
      naturality := fun L L' f ↦ by
        ext ⟨g, σ⟩
        exact (congrArg (fun w ↦ changeSliced (a := L'.unop) w _)
          (CobordismLow.stdRestrict_map g f.unop)).trans
            (changeSliced_reindex (stdRestrict g) σ some (fun _ ↦ OrderHom.id) f.unop) }
  one_smul := by
    ext L ⟨u, σ⟩
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ slicedSMul_one _
  mul_smul := by
    ext L ⟨⟨g, h⟩, σ⟩
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ slicedSMul_mul _ _ _

attribute [local instance] slicedModObj TwoDim.framesModObj Rotation.continuousModObj

/-- The maps of the diagram of bordisms with sliced values are equivariant. -/
theorem slicedIsModHom (d d' : CobordismLow.Local.Index n) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
      ((Opens.fieldBord (slicedType n)).map f) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g σ ↦ ?_
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  refine (Eq.trans ?_ (changeSliced_reindex (stdRestrict g) σ _ _ (𝟙 L.unop))).symm
  exact congrArg (fun w ↦ changeSliced (a := L.unop) w _) (by
    rw [Canon.TopologicalSimplex.map_id]
    rfl)

/-- The frame of the product of a changed value is the changed frame. -/
theorem suspFrame_slicedSMul (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : (slicedType n).Value) :
    suspFrame (slicedSMul g x) = Canon.frameSMul g (suspFrame x) := by
  funext j
  have h₀ : dropVec (suspFrame (slicedSMul g x) j) =
      dropVec (Canon.frameSMul g (suspFrame x) j) := by
    rw [dropVec_suspFrame]
    simp [slicedSMul, Canon.frameSMul, map_sum, map_smul, dropVec_suspFrame]
  refine Prod.ext (congrArg Prod.fst h₀ :) (funext (Fin.lastCases ?_ fun i ↦ congrFun
    (congrArg Prod.snd h₀) i))
  rw [suspFrame_last]
  simp [slicedSMul, Canon.frameSMul, Prod.snd_sum, Finset.sum_apply, suspFrame_last]

/-- On the standard sliced values a bordered matrix changes the vectors alone. -/
theorem slicedSMul_borderMap (w : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → Ambient n) :
    slicedSMul (Rotation.borderMap n w) (slicedVectors default v,
        (StableFrames.direction (default : StableFrames n)).toLastTimes) =
      (slicedVectors default (Canon.frameSMul w v),
        (StableFrames.direction (default : StableFrames n)).toLastTimes) := by
  have hb : ((Rotation.borderMap n w : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = borderOne w.1 := rfl
  refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (funext fun j ↦ ?_)) <;>
    induction j using Fin.lastCases <;>
    simp [slicedSMul, Canon.frameSMul, slicedVectors, matrix_default, hb,
      Fin.sum_univ_castSucc, Matrix.one_apply, Fin.castSucc_inj,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, StableFrames.direction,
      Directions.toLastTimes]

variable (n)

/-- The products with the interval, with a frame as field. -/
def slicedProduct : forgetLast n ⋙ Opens.fieldBord (slicedType n) ⟶
    Opens.fieldBord (frameType (n + 1) (n + 1)) :=
  suspension ≫ (framesIso (n + 1)).hom

/-- **Products with the interval are equivariant.** -/
theorem isModHom_slicedProduct (d : CobordismLow.Local.Index (n + 1)) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
      (M := (Opens.fieldBord (slicedType n)).obj ((forgetLast n).obj d))
      ((slicedProduct n).app d) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g σ ↦ ?_
  refine Eq.trans (congrArg (((framesIso (n + 1)).hom.app d).app L) ?_)
    ((isModHom_iff_smulApp _ _ _ _).1 (TwoDim.isModHom_framesIso_hom (n + 1) d) L g
      ((suspension.app d).app L σ))
  exact StructuredFamily.eq_of_vec_eq rfl fun _ _ _ ↦ suspFrame_slicedSMul _ _

variable {n}

/-- **Standard sliced values are equivariant** for `O(n)` in `O(n + 1)`. -/
theorem standardSliced_smulApp (d : CobordismLow.Local.Index n) (L : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (σ : ((Functor.uncurry.obj (CobordismLow.continuousBord n)).obj d).obj L) :
    ((Rotation.standardSliced n).app d).app L
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          ((Functor.uncurry.obj (CobordismLow.continuousBord n)).obj d) g σ) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
        ((Opens.fieldBord (slicedType n)).obj d)
        ((extSing.map (Rotation.borderMap n : C(_, _))).app L g)
        (((Rotation.standardSliced n).app d).app L σ) := by
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ (slicedSMul_borderMap _ _).symm

end FusionFieldTheory.Extension
