import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsTrivial
import Canon.CobordismLow.Structured.Proofs.One.ColourLocal

/-!
# Framed curves with colours

Classes of tangential structures of the trivial bundle with fibre `O(1)` over a space are framings
coloured by that space.  So the pairs of a framed bordism in one direction and a simplex of the
space map locally to the bordisms with framings coloured by it.

## Main definitions

* `CobordismLow.Slices.classToColoured X`: the class of `((g, x), v)` as `g⁻¹ • v` coloured by `x`.
* `CobordismLow.Slices.colouredPairing X`: framed bordisms and simplices of colours, as coloured
  bordisms.

## Main results

* `CobordismLow.Slices.isIso_colouredMap`: coloured framings are these classes.
* `CobordismLow.Slices.isLocal_colouredPairing`: the pairing is local.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon Canon.Bordism Set

noncomputable section

namespace CobordismLow.Slices

variable (X : Type) [TopologicalSpace X]

/-- The trivial bundle with fibre the orthogonal group of the line: the group acts on the first
factor. -/
abbrev trivialBundleAction :
    MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) (Matrix.orthogonalGroup (Fin 1) ℝ × X) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

attribute [local instance] trivialBundleAction

/-- The group acts continuously on the trivial bundle. -/
theorem continuousSMul_trivialBundle :
    ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) (Matrix.orthogonalGroup (Fin 1) ℝ × X) :=
  ⟨(continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd⟩

attribute [local instance] continuousSMul_trivialBundle

/-- The projection of the trivial bundle is a principal bundle. -/
theorem isPrincipalBundle_trivialBundle :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ)
      (Prod.snd : Matrix.orthogonalGroup (Fin 1) ℝ × X → X) := by
  let E : Matrix.orthogonalGroup (Fin 1) ℝ × X ≃ₜ X × Matrix.orthogonalGroup (Fin 1) ℝ :=
    ((Homeomorph.inv _).prodCongr (Homeomorph.refl X)).trans (Homeomorph.prodComm _ _)
  refine fun x ↦ ⟨{
    toOpenPartialHomeomorph := E.toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := univ_prod_univ.symm
    proj_toFun := fun p _ ↦ rfl }, mem_univ _, fun p _ g ↦ ⟨mem_univ _, ?_⟩⟩
  exact Prod.ext rfl (mul_inv_rev g p.1)

/-- The class of a point of the trivial bundle and a vector as a coloured framing. -/
def classToColoured :
    C((structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)).Value,
      (colouredFrameType X).Value) where
  toFun := Quotient.lift (fun z ↦ (frameSMul z.1.1⁻¹ z.2, z.1.2)) fun z w ⟨g, h₁, h₂⟩ ↦ by
    obtain ⟨⟨a, x⟩, v⟩ := z
    obtain ⟨⟨a', x'⟩, v'⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (show ((g * a, x) : _ × X) = (a', x') from h₁)
    obtain rfl : frameSMul g v = v' := h₂
    refine Prod.ext ?_ rfl
    show frameSMul a⁻¹ v = frameSMul (g * a)⁻¹ (frameSMul g v)
    rw [← frameSMul_mul, mul_inv_rev, inv_mul_cancel_right]
  continuous_toFun := by
    refine (Continuous.prodMk (continuous_pi fun j ↦ ?_)
      (continuous_snd.comp continuous_fst)).quotient_lift _
    show Continuous fun a : (Matrix.orthogonalGroup (Fin 1) ℝ × X) × (Fin 1 → Ambient 1) ↦
      ∑ i, (a.1.1⁻¹).1 j i • a.2 i
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hg : Continuous fun a : (Matrix.orthogonalGroup (Fin 1) ℝ × X) × (Fin 1 → Ambient 1) ↦
        a.1.1⁻¹ := (continuous_fst.comp continuous_fst).inv
    exact (((continuous_apply i).comp (continuous_apply j)).comp
      (continuous_subtype_val.comp hg)).smul ((continuous_apply i).comp continuous_snd)

/-- The class with trivial first entry. -/
def colouredToClass (c : (colouredFrameType X).Value) :
    (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)).Value :=
  Quotient.mk _ ((1, c.2), c.1)

/-- Each class is the one with trivial first entry of its coloured framing. -/
theorem colouredToClass_classToColoured
    (c : (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)).Value) :
    colouredToClass X (classToColoured X c) = c := by
  induction c using Quotient.inductionOn with
  | _ z =>
    refine Quotient.sound ⟨z.1.1, Prod.ext (mul_one _) rfl, ?_⟩
    show frameSMul z.1.1 (frameSMul z.1.1⁻¹ z.2) = z.2
    rw [← frameSMul_mul, mul_inv_cancel, frameSMul_one]

/-- Each coloured framing is that of its class with trivial first entry. -/
theorem classToColoured_colouredToClass (c : (colouredFrameType X).Value) :
    classToColoured X (colouredToClass X c) = c :=
  Prod.ext ((congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ frameSMul g c.1) inv_one).trans
    (frameSMul_one c.1)) rfl

/-- Admissible classes are admissible coloured framings. -/
theorem isAdmissible_classToColoured (W : Submodule ℝ (Ambient 1))
    (c : (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)).Value)
    (hc : (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)).IsAdmissible W c) :
    (colouredFrameType X).IsAdmissible W (classToColoured X c) := by
  obtain ⟨hli, hspan⟩ := hc _ _ (colouredToClass_classToColoured X c).symm
  exact ⟨⟨hli, fun i ↦ hspan ▸ Submodule.subset_span (mem_range_self i)⟩, trivial⟩

/-- Bordisms with fields of classes of the trivial bundle as bordisms with coloured framings. -/
def colouredMap :
    Opens.fieldBord (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X)) ⟶
      Opens.fieldBord (colouredFrameType X) :=
  Opens.fieldBordMap (classToColoured X) (isAdmissible_classToColoured X)

/-- **Coloured framings are classes of the trivial bundle.** -/
theorem isIso_colouredMap : IsIso (colouredMap X) := by
  have : ∀ d, IsIso ((colouredMap X).app d) := fun d ↦ by
    have : ∀ L, IsIso (((colouredMap X).app d).app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2
        ⟨Opens.fieldBordMap_injective _ _
          (Function.LeftInverse.injective (colouredToClass_classToColoured X)), fun x ↦ ?_⟩
      let τ : StructuredFamily (fieldStructure (colouredFrameType X)) _ _ L.unop := x
      let φ : TangentField (colouredFrameType X) τ.family.total := τ.str
      let ψ : TangentField (structureClassType 1 (Matrix.orthogonalGroup (Fin 1) ℝ × X))
          τ.family.total :=
        { value := fun p ↦ colouredToClass X (φ.value p)
          continuous_value := continuous_quotient_mk'.comp
            ((continuous_const.prodMk φ.continuous_value.snd).prodMk φ.continuous_value.fst)
          isAdmissible := fun p u v h ↦ by
            obtain ⟨⟨hli, hmem⟩, -⟩ := φ.isAdmissible p
            have hrank := (τ.family.finrank_verticalTangent_total p.2).1
            have := (τ.family.finrank_verticalTangent_total p.2).2
            have hspan : Submodule.span ℝ (range (φ.value p).1) =
                verticalTangent τ.family.total p.1 :=
              Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hmem))
                ((finrank_span_eq_card hli).trans ((Fintype.card_fin 1).trans hrank.symm))
            obtain ⟨g, -, rfl⟩ := Quotient.exact h
            refine ⟨?_, (span_range_frameSMul _ _).trans hspan⟩
            rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
              ← Set.finrank]
            exact linearIndependent_iff_card_eq_finrank_span.1 hli }
      exact ⟨⟨τ.family, ψ⟩, StructuredFamily.eq_of_value_eq rfl
        fun p _ _ ↦ classToColoured_colouredToClass X _⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The section of the trivial bundle at the unit. -/
def unitSection : C(X, Matrix.orthogonalGroup (Fin 1) ℝ × X) :=
  ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩

/-- Framed bordisms in one direction and simplices of colours, as bordisms with coloured
framings. -/
def colouredPairing :
    Functor.uncurry.obj (PBordFrGamma 1 1) ⊗
        (Functor.const _).obj (ContinuousMap.yonedaPresheaf extSimplexTop X) ⟶
      Opens.fieldBord (colouredFrameType X) :=
  orbitAtSection (unitSection X) ≫ frameFieldMap _ ≫ colouredMap X

/-- At a point the paired bordism has the framing there, coloured at the parameter. -/
theorem value_colouredPairing (d : Local.Index 1) (L : SimplexCategoryᵒᵖ)
    (x : ((Functor.uncurry.obj (PBordFrGamma 1 1)).obj d).obj L)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop X).obj L)
    (p : (FramedTuple.toOfDim (a := L.unop) x).family.total) :
    Opens.value (D := colouredFrameType X) (((colouredPairing X).app d).app L (x, u)) p =
      (((FramedTuple.toOfDim (a := L.unop) x).str : Framing _).vec p, stdRestrict u p.1.2) :=
  Prod.ext ((congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ frameSMul g
    (((FramedTuple.toOfDim (a := L.unop) x).str : Framing _).vec p)) inv_one).trans
    (frameSMul_one _)) rfl

/-- **Framed bordisms in one direction with colours are local in the bordisms with coloured
framings.** -/
theorem isLocal_colouredPairing [T1Space X] : Local.IsLocal (colouredPairing X) := by
  have := isIso_orbitAtSection (σ := unitSection X) ⟨Prod.fst, continuous_fst⟩
    ⟨Prod.snd, continuous_snd⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun p ↦ Prod.ext (mul_one p.1) rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  have := isIso_colouredMap X
  exact (Local.isLocal_of_isIso _).comp
    ((DimensionOne.isLocal_frameFieldMap_one (isPrincipalBundle_trivialBundle X)).comp
      (Local.isLocal_of_isIso _))

end CobordismLow.Slices
