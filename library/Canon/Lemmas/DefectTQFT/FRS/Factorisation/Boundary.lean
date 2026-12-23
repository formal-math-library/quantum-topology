/-
Boundary fields as morphisms fixed by the edge between two module lines.
-/
import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Rotation
import Canon.Lemmas.DefectTQFT.FRS.ModuleNetwork
import Canon.Lemmas.DefectTQFT.FRS.NetworkRotation
import Canon.Lemmas.Semisimple.Fusion

/-!
# Boundary fields as morphisms fixed by the edge between two module lines

Two lines labelled by the left modules `M` and `N`, of opposite directions, joined by one edge of
the network give an idempotent of `Nᘁ ⊗ M`. Boundary fields `M ⊗ U ⟶ N` bent to `Nᘁ ⊗ M ⟶ Uᘁ`
are the morphisms it fixes, and so are the fields `N ⊗ U' ⟶ M` bent to `U' ⟶ Nᘁ ⊗ M` by the other
duality.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.edgeAverage`: a morphism `M ⊗ U ⟶ N` averaged over the edge.
* `DefectTQFT.FrobeniusNetwork.cutProjection`: the edge between the two lines.
* `DefectTQFT.FrobeniusNetwork.upperBend`, `DefectTQFT.FrobeniusNetwork.lowerBend`: the bends.

## Main results

* `DefectTQFT.FrobeniusNetwork.cutProjection_idem`: the edge is idempotent.
* `DefectTQFT.FrobeniusNetwork.mem_boundaryFields_iff_upperBend`,
  `DefectTQFT.FrobeniusNetwork.mem_boundaryFields_iff_lowerBend`: boundary fields are the
  morphisms with bends fixed by the edge.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open CategoryTheory.Semisimple (tensorLeftHomLinearEquiv tensorRightHomLinearEquiv)
open scoped ModObj

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- Acting twice is acting with the product. -/
private theorem action_action (M : C) [ModObj A M] :
    A ◁ (γ[A, M] : A ⊗ M ⟶ M) ≫ (γ[A, M] : A ⊗ M ⟶ M) =
      (α_ A A M).inv ≫ μ[A] ▷ M ≫ (γ[A, M] : A ⊗ M ⟶ M) :=
  ModObj.assoc_flip (M := A) M

section Averages

variable {M N : C} [ModObj A M] [ModObj A N]

/-- A vertex followed by the action of its leg does nothing. -/
theorem coaction_comp_action (h : Δ[A] ≫ μ[A] = 𝟙 A) : coaction A M ≫ γ[A, M] = 𝟙 M := by
  have hb : copairing A ≫ μ[A] = η[A] := by rw [copairing, Category.assoc, h, Category.comp_id]
  calc coaction A M ≫ γ[A, M]
      = (λ_ M).inv ≫ copairing A ▷ M ≫ (α_ A A M).hom ≫ (A ◁ γ[A, M] ≫ γ[A, M]) := by
        simp [coaction]
    _ = (λ_ M).inv ≫ (copairing A ≫ μ[A]) ▷ M ≫ γ[A, M] := by
        rw [action_action]
        simp
    _ = _ := by
        rw [hb]
        exact (congrArg ((λ_ M).inv ≫ ·) (ModObj.one_smul (M := A) M)).trans (Iso.inv_hom_id _)

variable (M N)

/-- A morphism `M ⊗ U ⟶ N` averaged over an edge from the line of `M` to that of `N`. -/
def edgeAverage {U : C} (x : M ⊗ U ⟶ N) : M ⊗ U ⟶ N :=
  coaction A M ▷ U ≫ (α_ A M U).hom ≫ A ◁ x ≫ γ[A, N]

variable {M N}

/-- A morphism of modules is its own average. -/
theorem edgeAverage_eq_self (h : Δ[A] ≫ μ[A] = 𝟙 A) {U : C} (x : M ⊗ U ⟶ N)
    (hx : A ◁ x ≫ γ[A, N] = (α_ A M U).inv ≫ γ[A, M] ▷ U ≫ x) :
    edgeAverage A M N x = x := by
  rw [edgeAverage, hx, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, coaction_comp_action A h,
    id_whiskerRight, Category.id_comp]

/-- An average is a morphism of modules. -/
theorem whiskerLeft_edgeAverage {U : C} (x : M ⊗ U ⟶ N) :
    A ◁ edgeAverage A M N x ≫ γ[A, N] =
      (α_ A M U).inv ≫ γ[A, M] ▷ U ≫ edgeAverage A M N x := by
  have hM : A ◁ coaction A M ≫ (α_ A A M).inv ≫ μ[A] ▷ M = γ[A, M] ≫ coaction A M := by
    calc A ◁ coaction A M ≫ (α_ A A M).inv ≫ μ[A] ▷ M
        = 𝟙 _ ⊗≫ A ◁ copairing A ▷ M ⊗≫ ((A ⊗ A) ◁ γ[A, M] ≫ μ[A] ▷ M) := by
          rw [coaction]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ M ⊗≫ A ◁ γ[A, M] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [whiskerLeft_copairing_mul, action_comp_coaction]
          monoidal
  calc A ◁ edgeAverage A M N x ≫ γ[A, N]
      = A ◁ coaction A M ▷ U ⊗≫ A ◁ A ◁ x ≫ (A ◁ γ[A, N] ≫ γ[A, N]) := by
        rw [edgeAverage]
        monoidal
    _ = A ◁ coaction A M ▷ U ⊗≫ ((A ⊗ A) ◁ x ≫ μ[A] ▷ N) ≫ γ[A, N] := by
        rw [action_action]
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ coaction A M ≫ (α_ A A M).inv ≫ μ[A] ▷ M) ▷ U ⊗≫ A ◁ x ≫ γ[A, N] := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [hM, edgeAverage]
        monoidal

end Averages

section Duals

variable [RightRigidCategory C] (M N : C) [ModObj A M] [ModObj A N]

/-- The edge between the line of `N`, downwards, and that of `M`. -/
def cutProjection : (Nᘁ : C) ⊗ M ⟶ (Nᘁ : C) ⊗ M :=
  (Nᘁ : C) ◁ coaction A M ≫ (α_ (Nᘁ : C) A M).inv ≫ dualActLeft γ[A, N] ▷ M

variable {M N}

/-- The edge before a morphism out of `Nᘁ ⊗ M` is the average of the morphism bent upwards. -/
theorem cutProjection_comp_symm {V : C} (y : M ⟶ N ⊗ V) :
    cutProjection A M N ≫ (tensorLeftHomEquiv M N (Nᘁ : C) V).symm y =
      (tensorLeftHomEquiv M N (Nᘁ : C) V).symm
        (coaction A M ≫ A ◁ y ≫ (α_ A N V).inv ≫ γ[A, N] ▷ V) := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, cutProjection]
  calc _ = 𝟙 _ ⊗≫ (Nᘁ : C) ◁ coaction A M ⊗≫
        (dualActLeft γ[A, N] ▷ M ≫ (Nᘁ : C) ◁ y) ⊗≫ ε_ N (Nᘁ : C) ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Nᘁ : C) ◁ coaction A M ⊗≫ (Nᘁ : C) ◁ A ◁ y ⊗≫
          (dualActLeft γ[A, N] ▷ N ≫ ε_ N (Nᘁ : C)) ▷ V ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [dualActLeft_comp_evaluation]
        monoidal

/-- **The edge is idempotent.** -/
theorem cutProjection_idem (h : Δ[A] ≫ μ[A] = 𝟙 A) :
    cutProjection A M N ≫ cutProjection A M N = cutProjection A M N := by
  set e := tensorLeftHomEquiv M N (Nᘁ : C) ((Nᘁ : C) ⊗ M)
  set y := coaction A M ≫ A ◁ e (𝟙 _) ≫ (α_ A N _).inv ≫ γ[A, N] ▷ ((Nᘁ : C) ⊗ M)
  have hp : cutProjection A M N = e.symm y := by
    rw [← cutProjection_comp_symm, e.symm_apply_apply, Category.comp_id]
  calc cutProjection A M N ≫ cutProjection A M N = cutProjection A M N ≫ e.symm y :=
        congrArg (cutProjection A M N ≫ ·) hp
    _ = e.symm y := by
        rw [cutProjection_comp_symm]
        congr 1
        set g : A ⊗ N ⟶ N := γ[A, N]
        calc coaction A M ≫ A ◁ y ≫ (α_ A N _).inv ≫ g ▷ _
            = (coaction A M ≫ A ◁ coaction A M) ⊗≫ A ◁ A ◁ e (𝟙 _) ⊗≫
                (A ◁ g ≫ g) ▷ ((Nᘁ : C) ⊗ M) := by
              simp only [y, g]
              monoidal
          _ = 𝟙 _ ⊗≫ coaction A M ⊗≫ (Δ[A] ▷ M ≫ (A ⊗ A) ◁ e (𝟙 _)) ⊗≫
                μ[A] ▷ N ▷ ((Nᘁ : C) ⊗ M) ≫ g ▷ ((Nᘁ : C) ⊗ M) := by
              rw [coaction_comp_coaction, action_action]
              monoidal
          _ = coaction A M ⊗≫ A ◁ e (𝟙 _) ⊗≫ (Δ[A] ≫ μ[A]) ▷ N ▷ ((Nᘁ : C) ⊗ M) ≫
                g ▷ ((Nᘁ : C) ⊗ M) := by
              rw [← whisker_exchange]
              monoidal
          _ = y := by
              rw [h]
              simp only [y, g]
              monoidal
    _ = _ := hp.symm

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The edge under the other evaluation of `N` is a vertex on the line of `N` acting on `M`. -/
theorem whiskerLeft_cutProjection_comp_evaluation (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    letI := TensorCat.twistedPairing θ N
    N ◁ cutProjection A M N ≫ (α_ N (Nᘁ : C) M).inv ≫ ε_ (Nᘁ : C) N ▷ M ≫ (λ_ M).hom =
      coaction A N ▷ ((Nᘁ : C) ⊗ M) ≫ (α_ A N _).hom ≫
        A ◁ ((α_ N (Nᘁ : C) M).inv ≫ ε_ (Nᘁ : C) N ▷ M ≫ (λ_ M).hom) ≫ γ[A, M] := by
  let _ := TensorCat.twistedPairing θ N
  set q : (N ⊗ (Nᘁ : C)) ⊗ A ⟶ 𝟙_ C :=
    (α_ N (Nᘁ : C) A).hom ≫ N ◁ dualActLeft γ[A, N] ≫ ε_ (Nᘁ : C) N
  have hq : γ[A, N] ▷ (Nᘁ : C) ≫ ε_ (Nᘁ : C) N = (α_ A N (Nᘁ : C)).hom ≫
      (β_ A (N ⊗ (Nᘁ : C))).hom ≫ (N ⊗ (Nᘁ : C)) ◁ θ.hom.app A ≫ q :=
    action_comp_twistedEvaluation γ[A, N] hθ.1
  calc _ = 𝟙 _ ⊗≫ (((ρ_ _).inv ≫ (N ⊗ (Nᘁ : C)) ◁ copairing A ≫ (α_ _ A A).inv) ▷ M ⊗≫
        ((N ⊗ (Nᘁ : C)) ⊗ A) ◁ γ[A, M] ≫ q ▷ M) ⊗≫ 𝟙 _ := by
        simp only [q, cutProjection, coaction]
        monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ _).inv ≫ (N ⊗ (Nᘁ : C)) ◁ copairing A ≫ (α_ _ A A).inv ≫ q ▷ A ≫
          (λ_ A).hom) ▷ M ⊗≫ γ[A, M] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ (N ⊗ (Nᘁ : C))).inv ≫ copairing A ▷ (N ⊗ (Nᘁ : C)) ≫
          (α_ A A (N ⊗ (Nᘁ : C))).hom ≫
            A ◁ ((α_ A N (Nᘁ : C)).inv ≫ γ[A, N] ▷ (Nᘁ : C) ≫ ε_ (Nᘁ : C) N) ≫
              (ρ_ A).hom) ▷ M ⊗≫ γ[A, M] := by
        rw [← whiskerRight_comp_rotate (copairing_braiding_twist A hθ hs).2 q, hq,
          Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [coaction]
        monoidal

end Duals

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C]

/-- A morphism `M ⊗ U ⟶ N` bent to `Nᘁ ⊗ M ⟶ Uᘁ` by the right duality. -/
def upperBend (M N U : C) : (M ⊗ U ⟶ N) ≃ₗ[k] ((Nᘁ : C) ⊗ M ⟶ (Uᘁ : C)) :=
  (tensorRightHomLinearEquiv M U (Uᘁ : C) N).trans
    (tensorLeftHomLinearEquiv M N (Nᘁ : C) (Uᘁ : C)).symm

variable {M N : C} [ModObj A M] [ModObj A N]

/-- The edge before a bent morphism is the bend of its average. -/
theorem cutProjection_comp_upperBend {U : C} (x : M ⊗ U ⟶ N) :
    cutProjection A M N ≫ upperBend k M N U x = upperBend k M N U (edgeAverage A M N x) := by
  refine (cutProjection_comp_symm A _).trans (congrArg _ ?_)
  simp only [tensorRightHomLinearEquiv, tensorRightHomEquiv, edgeAverage]
  calc _ = 𝟙 _ ⊗≫ (coaction A M ▷ 𝟙_ C ≫ (A ⊗ M) ◁ η_ U (Uᘁ : C)) ⊗≫
        (A ◁ x ≫ γ[A, N]) ▷ (Uᘁ : C) := by
        dsimp
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        dsimp
        monoidal

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A morphism `N ⊗ U ⟶ M` bent to `U ⟶ Nᘁ ⊗ M` by the duality of the twist. -/
def lowerBend (M N U : C) : (N ⊗ U ⟶ M) ≃ₗ[k] (U ⟶ (Nᘁ : C) ⊗ M) :=
  let _ := TensorCat.twistedPairing θ N
  tensorLeftHomLinearEquiv U (Nᘁ : C) N M

variable {θ}

/-- The edge after a morphism bent by the other duality is the bend of its average. -/
theorem lowerBend_comp_cutProjection (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {U : C} (x : N ⊗ U ⟶ M) :
    lowerBend k θ M N U x ≫ cutProjection A M N = lowerBend k θ M N U (edgeAverage A N M x) := by
  let _ := TensorCat.twistedPairing θ N
  set ev := (α_ N (Nᘁ : C) M).inv ≫ ε_ (Nᘁ : C) N ▷ M ≫ (λ_ M).hom
  have hsymm : ∀ y : U ⟶ (Nᘁ : C) ⊗ M, (lowerBend k θ M N U).symm y = N ◁ y ≫ ev := by
    intro y
    simp [lowerBend, tensorLeftHomLinearEquiv, tensorLeftHomEquiv, ev]
  rw [← LinearEquiv.symm_apply_eq, hsymm]
  calc N ◁ (lowerBend k θ M N U x ≫ cutProjection A M N) ≫ ev
      = N ◁ lowerBend k θ M N U x ≫
          coaction A N ▷ ((Nᘁ : C) ⊗ M) ≫ (α_ A N _).hom ≫ A ◁ ev ≫ γ[A, M] := by
        rw [← whiskerLeft_cutProjection_comp_evaluation A hθ hs]
        simp [ev]
    _ = coaction A N ▷ U ≫ (α_ A N U).hom ≫
          A ◁ (N ◁ lowerBend k θ M N U x ≫ ev) ≫ γ[A, M] := by
        rw [whisker_exchange_assoc]
        monoidal
    _ = _ := by
        rw [← hsymm, LinearEquiv.symm_apply_apply, edgeAverage]

end Linear

section Fields

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A}

/-- The boundary fields are the morphisms equal to their averages. -/
theorem mem_boundaryFields_iff_edgeAverage (h : Δ[A] ≫ μ[A] = 𝟙 A) {M N : Mod C A} {U : C}
    {x : M.X ⊗ U ⟶ N.X} : x ∈ boundaryFields k M N U ↔ edgeAverage A M.X N.X x = x :=
  ⟨edgeAverage_eq_self A h x, fun he => by
    rw [← he]
    exact whiskerLeft_edgeAverage A x⟩

variable [RightRigidCategory C]

/-- **The bends of the boundary fields are the morphisms fixed by the edge.** -/
theorem mem_boundaryFields_iff_upperBend (h : Δ[A] ≫ μ[A] = 𝟙 A) {M N : Mod C A} {U : C}
    {x : M.X ⊗ U ⟶ N.X} : x ∈ boundaryFields k M N U ↔
      cutProjection A M.X N.X ≫ upperBend k M.X N.X U x = upperBend k M.X N.X U x := by
  rw [mem_boundaryFields_iff_edgeAverage h, cutProjection_comp_upperBend,
    EmbeddingLike.apply_eq_iff_eq]

/-- **The bends by the other duality of the boundary fields are the morphisms fixed by the
edge.** -/
theorem mem_boundaryFields_iff_lowerBend [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (h : Δ[A] ≫ μ[A] = 𝟙 A) {M N : Mod C A}
    {U : C} {x : N.X ⊗ U ⟶ M.X} : x ∈ boundaryFields k N M U ↔
      lowerBend k θ M.X N.X U x ≫ cutProjection A M.X N.X = lowerBend k θ M.X N.X U x := by
  rw [mem_boundaryFields_iff_edgeAverage h,
    lowerBend_comp_cutProjection A k hA.isRibbon hA.symmetric, EmbeddingLike.apply_eq_iff_eq]

end Fields

end DefectTQFT.FrobeniusNetwork

end
