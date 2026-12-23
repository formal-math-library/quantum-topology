/-
The invariant in `C_A` of a figure at the seam as a surgery sum of `C` on pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value

/-!
# Figures at the seam in `C_A`

The surgery invariant in `C_A` of a figure at the seam of the book of a presentation, whose
diagrams over the slots have as values an operator natural in the objects at the slots, is with
any weight the anomaly of `C` times the surgery sum of `C` on pipes.  The average of a coupon has,
composed with a morphism of `C_A`, the weighted trace of the coupon.

## Main results

* `FieldTheoryResults.Orbifold.ribbonTrace_comp_averageMap`: the average under the weighted trace.
* `FieldTheoryResults.Orbifold.exists_isGraphInvariant_pipeSum`: the invariant.
-/

open Set CategoryTheory MonoidalCategory TensorCat Manifold RibbonGraphB
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord bookSchedule slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain bookChart)
open ReshetikhinTuraev (Component IsGraphInvariant anomalyFactor surgeryFactor)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

omit [IsIdempotentComplete C] in
/-- Composed with a morphism of `C_A`, the average of a morphism of `C` has the weighted trace of
that morphism. -/
theorem ribbonTrace_comp_averageMap {X Y : D.CrossingObject} (g : X ⟶ Y) (e : Y.X ⟶ X.X) :
    ribbonTrace θ ((g ≫ CrossingObject.averageMap e).1 ≫ X.weightSq) =
      ribbonTrace θ (g.1 ≫ e ≫ X.weightSq) := by
  have h := CrossingObject.averageMap_naturality g e (𝟙 X)
  rw [Category.comp_id] at h
  rw [← h, show ((𝟙 X : X ⟶ X).1 : X.X ⟶ X.X) = 𝟙 X.X from rfl, Category.comp_id,
    CrossingObject.ribbonTrace_averageMap, Category.assoc]

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {γ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {s : BookShears w} {slack : ℝ}

/-- **The invariant of `C_A` of figures at the seam through the pipes**: one screen for all
figures; when the diagrams over the slots have as values the operator `H`, the invariant with
weight `i` is the anomaly of `C` times `φ⁴` to the number of components plus one times the
surgery sum of `C` of the weighted traces of the braid and `H` on pipes. -/
theorem exists_isGraphInvariant_pipeSum (hC : IsModular k θ) (hD : D.IsSimple)
    (hA : IsModular k (orbifoldTwist D)) {r : k}
    (hr : D.sqrtDim r ^ 2 = premodularDim k (orbifoldTwist D))
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (p : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ p a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X X' : D.CrossingObject) (u : X ⟶ X') (f : X' ⟶ p a),
      φ a X (u ≫ f) = u.1 ≫ φ a X' f)
    (P : Presentation γ w t d V.orientation g) (Ch : BookChoices s slack)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) :
    letI : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
    ∃ (ec : Fin P.m ≃ Component w) (E : BookScene Ch) (t₂ : ℝ)
      (hπ : ∀ i, ec.symm (Component.mk w ((Braid.strandPerm w).symm i)) =
        ec.symm (Component.mk w i)),
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      t₂ ∈ Ioo (0 : ℝ) E.margin ∧
      ∀ F₀ : Figure D.CrossingObject, (∀ q : ℝ × ℝ × ℝ,
          (∃ z ∈ F₀.1, z.1 = q) ∨ (∃ r ∈ F₀.2, ∃ u, r.1 u = q) →
            q.2.2 ∈ Icc t₂ E.margin ∧ straightPoint q ∈ Z) →
      ∀ T : InManifold D.CrossingObject V.orientation,
        T.figure = Figure.image (𝓡∂ (2 + 1))
          (bookChart P.quot (bookWord w) (bookSchedule w).time) F₀ →
      ∀ (H : ∀ W : Fin n → D.CrossingObject, slotsObj W ⟶ slotsObj W),
        (∀ {W W' : Fin n → D.CrossingObject} (u : ∀ j, W j ⟶ W' j),
          H W ≫ slotsMap u = slotsMap u ≫ H W') →
      ∀ Ed : (col : Fin P.m → TensorCat.SimpleClass D.CrossingObject) →
          Diagram (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out)
            (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out),
        (∀ col, (Ed col).figure = F₀.map (seamBox E t₂) ⊔
          (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out).cylinder) →
        (∀ col, (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).inv ≫
            (Ed col).presentedVal hA.1.2 (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
            (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).hom =
          H (slotColours ec fun j => (col j).out)) →
      ∀ i : ℤ, IsGraphInvariant k (orbifoldTwist D) (D.sqrtDim r) T i
        (anomalyFactor k θ r i * (((D.phi ^ 4 : kˣ) : k) ^ (P.m + 1) *
          (surgeryFactor k θ r (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              slotTrace (Braid.strandPerm w).symm (slotsFunctor (C := D.CrossingObject) n)
                (fun W => slotBraid w W ≫ H W)
                (fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq)))
                (fun i => ec.symm (Component.mk w i)) P.base hπ
                fun j => ⟨p (col j), weightEndo (φ (col j))⟩))) := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := isFusion_crossingObject D hD
  obtain ⟨ec, E, t₂, hec, ht₂, hval⟩ :=
    exists_isGraphInvariant_slotClosure (θ := orbifoldTwist D) hA hr P Ch hZ hZd
  refine ⟨ec, E, t₂, fun i => congrArg ec.symm (mk_strandPerm_symm w i), hec, ht₂,
    fun F₀ hF₀ T hT H hH Ed hEd hH' i => ?_⟩
  have h₀ := hval F₀ hF₀ T hT Ed hEd
  have hbase : ∀ j, ec.symm (Component.mk w (P.base j)) = j := fun j => by
    obtain ⟨a, ha⟩ := Quotient.exists_rep (ec j)
    have h : ec.symm (Component.mk w a) = j := (congrArg ec.symm ha).trans (ec.symm_apply_apply j)
    have := hec a
    rw [h] at this
    exact (congrArg ec.symm (Quotient.sound this :
      Component.mk w (P.base j) = Component.mk w a)).trans h
  have key := surgerySum_eq_pipeSum hC hD hg p φ hφ w (fun i => ec.symm (Component.mk w i)) P.base
    (fun i => congrArg ec.symm (mk_strandPerm_symm w i)) hbase (fun i => (hec i).inv) H hH
    (ReshetikhinTuraev.braidClosureValue.signature w) (r := r)
  rw [← key, ← anomalyFactor_sqrtDim hg]
  obtain ⟨h₁, h₂, hF, m, L, Tb, ψ, Λ, κ, Fv, hsurg, hcol, hz⟩ := h₀
  refine ⟨h₁, h₂, hF, m, L, Tb, ψ, Λ, κ, Fv, hsurg, hcol, ?_⟩
  simp only [anomalyFactor, zpow_zero, one_mul] at hz
  rw [← hz]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun col _ => ?_))
  refine congrArg (fun f => _ * endScalar k (ribbonTrace (orbifoldTwist D) f)) ?_
  exact congrArg (fun f => CategoryStruct.comp _ (CategoryStruct.comp (slotBraid w _) f))
    (hH' col).symm

end FieldTheoryResults.Orbifold

end
