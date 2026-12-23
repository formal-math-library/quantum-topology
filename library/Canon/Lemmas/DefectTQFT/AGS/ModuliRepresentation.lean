import Canon.Lemmas.DefectTQFT.AGS.GeneratorExt
import Canon.Lemmas.DefectTQFT.AGS.InducedAssignment
import Canon.Lemmas.DefectTQFT.AGS.InducedEndomorphism
import Canon.Lemmas.DefectTQFT.AGS.ModuliConjugation
import Canon.Lemmas.DefectTQFT.AGS.ProjectiveConjugation

/-!
# Implemented automorphisms on a moduli algebra

A handle family on `W` makes the loop algebra act faithfully on `W`, the loop around the cilium
by the double braiding.  In the coordinates that a projection onto the moduli algebra then has on
the maps `𝟙 ⟶ W`, every endomorphism induced by an implemented automorphism of the free group
is conjugation by the implementer.

## Main definitions

* `DefectTQFT.IsLoopCoordinates`: the action and the coordinates of a projection.
* `DefectTQFT.coordinateAut`: an automorphism of `W` in coordinates.

## Main results

* `DefectTQFT.exists_loopCoordinates`: coordinates exist.
* `DefectTQFT.IsLoopCoordinates.exists_induced`, `DefectTQFT.IsLoopCoordinates.induced_eq_conj`:
  the induced endomorphisms.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat MonObj
  _root_.AGS

universe w v u v'

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {𝕍 : Type v'} [AddCommGroup 𝕍]
  [Module k 𝕍]

/-- The loop algebra acts on `W` by the handle family, and `π` is composition with the operators
in the coordinates `ψ`. -/
structure IsLoopCoordinates (F : CoendAlgebra C) (g : ℕ) (φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W)
    (π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] Module.End k 𝕍)
    (act : (graphAlgebra F g).X ⊗ W ⟶ W) (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍) : Prop where
  /-- The action is multiplicative. -/
  mul : μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act
  /-- The action is unital. -/
  one : η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom
  /-- The action is faithful. -/
  faithful : IsFaithfulAction act
  /-- The loops act by the family. -/
  gen : ∀ (i : Fin (2 * g)) (V : C),
    matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V
  /-- The projection in coordinates. -/
  coordinates : ∀ x v, π x (ψ v) = ψ (v ≫ invariantOperator act x)

variable (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍)

/-- Composition with an automorphism of `W`, in coordinates. -/
noncomputable def coordinateAut : Aut W →* (𝕍 ≃ₗ[k] 𝕍) where
  toFun K := ψ.symm ≪≫ₗ Linear.homCongr k (Iso.refl _) (show W ≅ W from K) ≪≫ₗ ψ
  map_one' := LinearEquiv.ext fun v => by
    show ψ (((Iso.refl _).inv ≫ ψ.symm v) ≫ 𝟙 W) = v
    simp
  map_mul' K K' := LinearEquiv.ext fun v => by
    show ψ (((Iso.refl _).inv ≫ ψ.symm v) ≫ K'.hom ≫ K.hom) =
      ψ (((Iso.refl _).inv ≫ ψ.symm (ψ (((Iso.refl _).inv ≫ ψ.symm v) ≫ K'.hom))) ≫ K.hom)
    simp

omit [BraidedCategory C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The composition in coordinates. -/
theorem coordinateAut_apply (K : Aut W) (v : 𝟙_ C ⟶ W) :
    coordinateAut ψ K (ψ v) = ψ (v ≫ K.hom) := by
  show ψ (((Iso.refl _).inv ≫ ψ.symm (ψ v)) ≫ K.hom) = _
  simp

variable {ψ} [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] {π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] Module.End k 𝕍}

include hφ in
/-- **Coordinates exist.** -/
theorem exists_loopCoordinates (hθ : IsModular k θ) {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g).X} (hM : IsBoundaryMonodromy κ F g 0 M)
    (hπ : IsCornerMap k (traceProjection k θ (Monodromy.scale κ 1 M)) π) :
    ∃ act ψ, IsLoopCoordinates (k := k) F g φ π act (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍) := by
  obtain ⟨act, hmul, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  obtain ⟨ψ, hψ⟩ := exists_moduliCoordinates hθ hmul hfaith (Monodromy.scale κ 1 M)
    (matrixOperator_boundaryMonodromy hmul hone hfaith hgen hφ hκ hM) π hπ.1 hπ.2.1
    hπ.2.2.2
  exact ⟨act, ψ, hmul, hone, hfaith, hgen, hψ⟩

variable {act : (graphAlgebra F g).X ⊗ W ⟶ W} (hψ : IsLoopCoordinates F g φ π act ψ)
  {ρ : MulAut (FreeGroup (Fin (2 * g)))} {K : Aut W}
  (hK : Implements (handleLoopHom hφ) (strandTwist θ W)
    (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K)

include hK hψ

omit [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- An implemented automorphism induces an endomorphism. -/
theorem IsLoopCoordinates.exists_induced :
    ∃ Φ : graphAlgebra F g ⟶ graphAlgebra F g,
      AGS.IsInducedEndomorphism θ (AGS.standardPattern g) F ρ.toMonoidHom Φ := by
  obtain ⟨f, hf, hgen, -⟩ := exists_inducedEndomorphism hφ hψ.mul hψ.one hψ.faithful hψ.gen hK
  exact ⟨⟨f⟩, isInducedEndomorphism_iff.2 hgen⟩

omit [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- **Every induced endomorphism is conjugation by the implementer.** -/
theorem IsLoopCoordinates.induced_eq_conj {Φ : graphAlgebra F g ⟶ graphAlgebra F g}
    (hΦ : AGS.IsInducedEndomorphism θ (AGS.standardPattern g) F ρ.toMonoidHom Φ)
    (x : 𝟙_ C ⟶ (graphAlgebra F g).X) : π (x ≫ Φ.hom) = (coordinateAut ψ K).conj (π x) := by
  obtain ⟨f, hf, hgen, hx⟩ := exists_inducedEndomorphism hφ hψ.mul hψ.one hψ.faithful hψ.gen hK
  have he : Φ.hom = f := algebraHom_ext hφ hψ.mul hψ.one hψ.faithful hψ.gen fun i V => by
    have hi : ∀ {M}, AGS.IsCurveMonodromy θ (AGS.standardPattern g) F (.of i) M →
        M V = generator (GluingPattern.puncturedTorus.rep g) F i V := by
      rintro M ⟨u, hu, h⟩
      rw [h V, framingExponent_of, neg_zero, zpow_zero, FreeGroup.lift_apply_of, hu]
      erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    obtain ⟨M, hM, u, hu, h⟩ := isInducedEndomorphism_iff.1 hΦ (.of i)
    obtain ⟨M', hM', u', hu', h'⟩ := hgen (.of i)
    obtain rfl : u = u' := funext fun j => Units.ext ((hu j).trans (hu' j).symm)
    refine ((congrArg (· ≫ Φ.hom) (hi hM)).symm.trans (h V)).trans ?_
    exact (h' V).symm.trans (congrArg (· ≫ f) (hi hM'))
  rw [he]
  exact moduliProjection_comp_endomorphism hψ.coordinates K hx x

end DefectTQFT
