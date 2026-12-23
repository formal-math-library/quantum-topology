import Canon.Lemmas.CobordismGeneral.GeneralLinear.OrthogonalRetraction
import Canon.Lemmas.CobordismGeneral.GeneralLinear.StructureScaling

/-!
# Orthonormalising structures on trivial families

The value of a structure at a point of a trivial family is a basis of a fibre. The Gram–Schmidt
process turns it into an orthonormal frame, and a continuous family of invertible matrices turns
the constant structure of this frame into that of the value. The segments from a basis to its
orthonormalisation consist of bases. With a contraction of the parameters the constant
structures of frames are therefore homotopy equivalent to all structures.

## Main definitions

* `CobordismGeneral.orthonormalValue u`: the orthonormalised value of a structure at `(0, u)`.
* `CobordismGeneral.valueMatrix u`: the matrices from the frame to the value.
* `CobordismGeneral.frameStructureHomotopyEquiv`: the homotopy equivalence from the frames.

## Main results

* `CobordismGeneral.valueMatrix_smul_frameStructure`: every value is a matrix applied to a frame.
* `CobordismGeneral.injective_frameStructureMap`: the constant structures determine their frames.
-/

open Bundle Module HigherBord InnerProductSpace
open scoped unitInterval

noncomputable section

namespace CobordismGeneral

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  {U : Type} [TopologicalSpace U]

/-- The images of the standard basis by a structure at the point `(0, u)`. -/
def valueBasis (u : U) (Φ : FamilyStructure n E U) : Basis (Fin n) ℝ (E (Φ.base (0, u))) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (Φ.triv (0, u))

/-- The vectors of the value of a structure depend continuously on it. -/
theorem continuous_valueBasis (u : U) (i : Fin n) :
    Continuous fun Φ : FamilyStructure n E U =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base (0, u)) (valueBasis u Φ i) :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  (continuous_familyStructure_apply (0, u) _).congr fun Φ => by
    rw [valueBasis, Basis.map_apply]

/-- The orthonormal basis from the value of a structure at `(0, u)` by the Gram–Schmidt
process. -/
def orthonormalValueBasis (u : U) (Φ : FamilyStructure n E U) :
    OrthonormalBasis (Fin n) ℝ (E (Φ.base (0, u))) :=
  haveI := Basis.finiteDimensional_of_finite (valueBasis u Φ)
  gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis (valueBasis u Φ)) (valueBasis u Φ)

/-- Its vectors are those of the Gram–Schmidt process. -/
theorem orthonormalValueBasis_apply (u : U) (Φ : FamilyStructure n E U) (i : Fin n) :
    orthonormalValueBasis u Φ i = gramSchmidtNormed ℝ (valueBasis u Φ) i := by
  have := Basis.finiteDimensional_of_finite (valueBasis u Φ)
  refine gramSchmidtOrthonormalBasis_apply _ fun h => ?_
  simpa [h] using
    gramSchmidtNormed_unit_length (𝕜 := ℝ) i (valueBasis u Φ).linearIndependent

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The orthonormalised value of a structure at `(0, u)`, as a frame. -/
def orthonormalValue (u : U) : C(FamilyStructure n E U, OrthonormalFrameB n E) where
  toFun Φ := ⟨Φ.base (0, u), orthonormalValueBasis u Φ⟩
  continuous_toFun := OrthonormalFrameB.isInducing_toProd.continuous_iff.2 <|
    ((FiberBundle.continuous_proj _ E).comp (continuous_familyStructure_apply (0, u) 0)).prodMk <|
      continuous_pi fun i => (Bundle.continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n))
        (E := E) (fun Φ : FamilyStructure n E U => valueBasis u Φ) (continuous_valueBasis u)
        (fun Φ => (valueBasis u Φ).linearIndependent) i).congr fun Φ =>
          congrArg (TotalSpace.mk' _ _) (orthonormalValueBasis_apply u Φ i).symm

variable (U) in
/-- The orthonormalised value of the constant structure of a frame is the frame. -/
theorem orthonormalValue_frameStructure (u : U) (p : OrthonormalFrameB n E) :
    orthonormalValue u (frameStructure U p) = p := by
  obtain ⟨x, b⟩ := p
  refine congrArg (OrthonormalFrameB.mk x) (DFunLike.ext _ _ fun i => ?_)
  have hv : ⇑(valueBasis u (frameStructure U ⟨x, b⟩)) = ⇑b := by
    funext j
    rw [valueBasis, Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact b.repr_symm_single j
  refine (orthonormalValueBasis_apply u _ i).trans ?_
  rw [hv]
  refine (gramSchmidtNormed_eq_inv_norm_smul (V := E x) b i).trans ?_
  rw [gramSchmidt_of_orthogonal ℝ b.orthonormal.2, b.orthonormal.1 i, inv_one, one_smul]

variable (U) in
/-- The constant structures of frames determine the frames. -/
theorem injective_frameStructureMap [Nonempty U] :
    Function.Injective (frameStructureMap U : C(OrthonormalFrameB n E, FamilyStructure n E U)) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  exact Function.LeftInverse.injective (orthonormalValue_frameStructure U u)

/-- The matrix that takes the constant structure of the orthonormalised value of a structure at
`(0, u)` to that of the value. -/
def valueMatrix (u : U) (Φ : FamilyStructure n E U) : GL (Fin n) ℝ :=
  (⟨(orthonormalValueBasis u Φ).toBasis.toMatrix (valueBasis u Φ),
    (valueBasis u Φ).toMatrix (orthonormalValueBasis u Φ).toBasis,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩ :
      GL (Fin n) ℝ)⁻¹

/-- The matrix from the orthonormalised value to the value depends continuously on the
structure. -/
theorem continuous_valueMatrix (u : U) :
    Continuous (valueMatrix u : FamilyStructure n E U → GL (Fin n) ℝ) := by
  refine continuous_inv.comp (continuous_generalLinearGroup (continuous_matrix fun i j => ?_))
  refine ((OrthonormalFrameB.continuous_basis_apply i).comp
    (orthonormalValue u).continuous |>.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (continuous_valueBasis u j)).congr fun Φ => ?_
  change _ = (orthonormalValueBasis u Φ).toBasis.repr (valueBasis u Φ j) i
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

/-- The constant structure of the value of a structure at `(0, u)` is a matrix applied to that
of an orthonormal frame. -/
theorem valueMatrix_smul_frameStructure (u : U) (Φ : FamilyStructure n E U) :
    valueMatrix u Φ • frameStructure U (orthonormalValue u Φ) =
      constStructure U (Φ.base (0, u)) (Φ.triv (0, u)) := by
  refine (smul_constStructure _ _ _).trans (congrArg (constStructure U _) ?_)
  rw [valueMatrix, inv_inv]
  refine LinearEquiv.toLinearMap_injective
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j => ?_)
  change (orthonormalValueBasis u Φ).repr.symm (generalLinearEquiv _ _) = valueBasis u Φ j
  rw [← (orthonormalValueBasis u Φ).repr.injective.eq_iff, LinearIsometryEquiv.apply_symm_apply]
  ext i
  change Matrix.mulVec ((orthonormalValueBasis u Φ).toBasis.toMatrix (valueBasis u Φ))
    (WithLp.ofLp ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)) i = _
  simp [Matrix.mulVec_single, Basis.toMatrix_apply]

/-- The segment from the value of a structure to its orthonormalisation, as constant
structures. -/
theorem exists_constStructure_segment (u : U) :
    ∃ H : C(I × FamilyStructure n E U, FamilyStructure n E U),
      (∀ Φ, H (0, Φ) = constStructure U (Φ.base (0, u)) (Φ.triv (0, u))) ∧
        ∀ Φ, H (1, Φ) = frameStructure U (orthonormalValue u Φ) := by
  have hb : ∀ q : I × FamilyStructure n E U, ∃ b : Basis (Fin n) ℝ (E (q.2.base (0, u))),
      ∀ i, b i = (1 - (q.1 : ℝ)) • valueBasis u q.2 i +
        (q.1 : ℝ) • gramSchmidtNormed ℝ (valueBasis u q.2) i := fun q =>
    (exists_basis_lineMap_gramSchmidtNormed (valueBasis u q.2) q.1.2.1 q.1.2.2).imp
      fun _ h => h.2
  choose b hb using hb
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hL : ∀ q (w : EuclideanSpace ℝ (Fin n)),
      e.equiv (b q) (Equiv.refl _) w = ∑ i, w i • b q i := fun q w => by
    conv_lhs => rw [← e.sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Basis.equiv_apply, Equiv.refl_apply]
    rfl
  have hsegment : ∀ i, Continuous fun q : I × FamilyStructure n E U =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (q.2.base (0, u)) (b q i) :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) := fun i => by
    have hc := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Finset.univ : Finset Bool) (Y := I × FamilyStructure n E U)
      (f := fun q => q.2.base (0, u))
      ((FiberBundle.continuous_proj _ E).comp
        ((continuous_familyStructure_apply (0, u) 0).comp continuous_snd))
      (c := fun c q => if c then (q.1 : ℝ) else 1 - (q.1 : ℝ))
      (v := fun c q => if c then gramSchmidtNormed ℝ (valueBasis u q.2) i else valueBasis u q.2 i)
      (fun c _ => by
        cases c <;> simp only [Bool.false_eq_true, if_true, if_false] <;> fun_prop)
      (fun c _ => by
        cases c
        exacts [(continuous_valueBasis u i).comp continuous_snd,
          (Bundle.continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n)) (E := E)
            (fun Φ : FamilyStructure n E U => valueBasis u Φ) (continuous_valueBasis u)
            (fun Φ => (valueBasis u Φ).linearIndependent) i).comp continuous_snd])
    refine hc.congr fun q => congrArg (TotalSpace.mk' _ _) ?_
    rw [hb, Fintype.sum_bool]
    simp [add_comm]
  refine ⟨⟨fun q => constStructure U (q.2.base (0, u)) (e.equiv (b q) (Equiv.refl _)),
    continuous_familyStructure ?_⟩, fun Φ => ?_, fun Φ => ?_⟩
  · have hc := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Finset.univ : Finset (Fin n))
      (Y := (I × FamilyStructure n E U) ×
        ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)))
      (f := fun y => y.1.2.base (0, u))
      ((FiberBundle.continuous_proj _ E).comp ((continuous_familyStructure_apply (0, u) 0).comp
        (continuous_snd.comp continuous_fst)))
      (c := fun i y => y.2.2 i) (v := fun i y => b y.1 i)
      (fun i _ => by fun_prop) (fun i _ => (hsegment i).comp continuous_fst)
    exact hc.congr fun y => congrArg (TotalSpace.mk' _ _) (hL y.1 y.2.2).symm
  · refine congrArg (constStructure U _) (LinearEquiv.toLinearMap_injective (e.ext fun i => ?_))
    change e.equiv _ _ (e i) = Φ.triv (0, u) (e i)
    rw [Basis.equiv_apply, Equiv.refl_apply, hb]
    simp [valueBasis, e]
  · refine congrArg (constStructure U _) (LinearEquiv.toLinearMap_injective (e.ext fun i => ?_))
    change e.equiv _ _ (e i) = (orthonormalValueBasis u Φ).repr.symm (e i)
    rw [Basis.equiv_apply, Equiv.refl_apply, hb, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single,
      orthonormalValueBasis_apply]
    simp

/-- With a contraction of the parameters onto a point, the constant structures of frames are
homotopy equivalent to all structures, the inverse being the orthonormalised value there. -/
def frameStructureHomotopyEquiv [LocallyCompactSpace U] (u₀ : U) (c : C(I × U, U))
    (h₀ : ∀ u, c (0, u) = u₀) (h₁ : ∀ u, c (1, u) = u) :
    ContinuousMap.HomotopyEquiv (OrthonormalFrameB n E) (FamilyStructure n E U) where
  toFun := frameStructureMap U
  invFun := orthonormalValue u₀
  left_inv := by
    rw [show (orthonormalValue u₀).comp (frameStructureMap U) = ContinuousMap.id _ from
      ContinuousMap.ext (orthonormalValue_frameStructure U u₀)]
  right_inv := by
    obtain ⟨H, hH₀, hH₁⟩ := exists_constStructure_segment (X := X) (n := n) (E := E) u₀
    let C₀ : C(FamilyStructure n E U, FamilyStructure n E U) :=
      ⟨fun Φ => H (0, Φ), H.continuous.comp (Continuous.prodMk_right 0)⟩
    have a : C₀.Homotopic ((frameStructureMap U).comp (orthonormalValue u₀)) :=
      ⟨⟨H, fun _ => rfl, hH₁⟩⟩
    have b : C₀.Homotopic (ContinuousMap.id _) :=
      ⟨⟨scaleStructure c, fun Φ => (scaleStructure_zero h₀ Φ).trans (hH₀ Φ).symm,
        scaleStructure_one h₁⟩⟩
    exact a.symm.trans b

end CobordismGeneral
