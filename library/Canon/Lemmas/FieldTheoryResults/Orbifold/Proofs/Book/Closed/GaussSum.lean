/-
The Gauss sum of `C_A` from open books of one manifold.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookPlans
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.CurlPresentations
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.SpineVectors

/-!
# The Gauss sum of `C_A`

The number of a book is `φ⁴` to the number of components plus one times the surgery sum of `C`
of the weighted traces of the braid on pipes.  Its ratio to the value in `C_A` of the manifold is
the power of `Δ / (Δ' φ⁴ tr ψ⁴)` for the signature.  So when it depends on the manifold alone,
two books of the 3-sphere with signatures that differ by one show that this ratio is one.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeNumber`: the number of a book.

## Main results

* `FieldTheoryResults.Orbifold.isGraphInvariant_void_slotClosure`: the closed value of an open book.
* `FieldTheoryResults.Orbifold.gaussSum_orbifoldTwist_mul_eq`: the relation of the Gauss sums.
-/

open Set CategoryTheory MonoidalCategory TensorCat Manifold RibbonGraphB DGGPR
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightDomain)
open ReshetikhinTuraev (Component IsGraphInvariant anomalyFactor surgeryFactor)
open ReshetikhinTuraev.braidClosureValue (signature)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Void

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {γ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}

/-- The surgery invariant of a closed manifold with no figure, read from an open book, is the
surgery sum of the traces of the braid on slots. -/
theorem isGraphInvariant_void_slotClosure (hθ : IsModular k θ)
    (hD₀ : D₀ ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation γ w t d V.orientation g) (T : InManifold C V.orientation)
    (hT : T.figure = (∅, ∅)) :
    ∃ ec : Fin P.m ≃ Component w,
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      IsGraphInvariant k θ D₀ T 0 (surgeryFactor k θ D₀ (signature w) P.m *
        ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          endScalar k (ribbonTrace θ
            (eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (col j).out)).symm ≫
              slotBraid w (slotColours ec fun j => (col j).out)))) := by
  obtain ⟨s, -, -, hchoice⟩ := Cell.exists_bookChoices w
  obtain ⟨Ch⟩ := hchoice 1 one_pos
  obtain ⟨ec, E, t₂, hec, -, hval⟩ :=
    exists_isGraphInvariant_slotClosure (θ := θ) hθ hD₀ P Ch (Z := ∅) isCompact_empty
      (empty_subset _)
  refine ⟨ec, hec, ?_⟩
  let A := fun (col : Fin P.m → TensorCat.SimpleClass C) =>
    slotBoundary (n := n) fun i => (col (ec.symm (Component.mk w i))).out
  have h := hval ((∅, ∅) : Figure C)
    (by rintro p (⟨z, hz, -⟩ | ⟨r, hr, -⟩) <;> exact False.elim ‹_›) T
    (by
      rw [hT]
      refine (Prod.ext (image_empty _) ?_).symm
      exact eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
    (fun col => (A col).cylinderDiagram) (fun col => by
      have hmap : Figure.map (seamBox E t₂) ((∅, ∅) : Figure C) = ⊥ :=
        Prod.ext (image_empty _) (eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
      rw [(A col).figure_cylinderDiagram, hmap]
      exact (bot_sup_eq _).symm)
  convert h using 4 with col
  rw [(isCentredEvaluation_presentedVal hθ.1.2).vertical (slotBoundary_isCentred _)
    (A col).isVertical_cylinderDiagram]
  have key : ∀ {a b c d : C} (u : a ⟶ b) (f : b ⟶ c) (i : d ≅ c),
      u ≫ f = u ≫ f ≫ i.inv ≫ 𝟙 d ≫ i.hom := fun u f i => by simp
  exact congrArg (fun f => endScalar k (ribbonTrace θ f)) (key _ _ (slotBoundaryIso _))

end Void

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

section Number

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {γ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

/-- **The number of a book**: `φ⁴` to the number of components plus one times the surgery sum of
`C` of the weighted traces of the braid on pipes with the beads of the weight. -/
def pipeNumber (r : k) [Fintype (TensorCat.SimpleClass C)]
    (p : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ p a) ≃ₗ[k] (X.X ⟶ a.out))
    (P : Presentation γ w t d V.orientation g) (ec : Fin P.m ≃ Component w) : k :=
  ((D.phi ^ 4 : kˣ) : k) ^ (P.m + 1) * (surgeryFactor k θ r (signature w) P.m *
    ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
      slotTrace (Braid.strandPerm w).symm (slotsFunctor (C := D.CrossingObject) n)
        (fun W => slotBraid w W ≫ 𝟙 (slotsObj W))
        (fun X f => endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq)))
        (fun i => ec.symm (Component.mk w i)) P.base
        (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
        fun j => ⟨p (col j), weightEndo (φ (col j))⟩)

end Number

/-- **The Gauss sum of `C_A`**: when the numbers of the books of each closed connected manifold
on at least two strands are one, the Gauss sum of `C` is that of `C_A` times `φ⁴ tr ψ⁴`. -/
theorem gaussSum_orbifoldTwist_mul_eq (hC : IsModular k θ) (hD : D.IsSimple)
    (hA : IsModular k (orbifoldTwist D)) {r : k}
    (hr : D.sqrtDim r ^ 2 = premodularDim k (orbifoldTwist D))
    (Z : RTTheory k (orbifoldTwist D) (D.sqrtDim r))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (p : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ p a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X X' : D.CrossingObject) (u : X ⟶ X') (f : X' ⟶ p a),
      φ a X (u ≫ f) = u.1 ≫ φ a X' f)
    (hbook : ∀ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)) [ConnectedSpace W.carrier], ∃ c : k,
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
          W.orientation (ContinuousMap.const W.carrier PUnit.unit)), 2 ≤ n →
        ∀ ec : Fin P.m ≃ Component w,
          (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) →
          pipeNumber r p φ P ec = c) :
    gaussSum k (orbifoldTwist D) (-1) *
        (((D.phi ^ 4 : kˣ) : k) *
          endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1) := by
  classical
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := isFusion_crossingObject D hD
  have hS : ∀ X : D.CrossingObject, Simple X → IsSimpleObject k X := fun X =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface D.CrossingObject)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0
  have hX : ConnectedSpace X.toBordismB.carrier := connectedSpace_plain_sphere
  obtain ⟨n₀, n₁, w₀, w₁, h₀, h₁, hσ, ⟨P₀⟩, ⟨P₁⟩⟩ := exists_presentations_signature X.toBordismB
  obtain ⟨T, hT, -, hZ⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  have hTe : T.figure = (∅, ∅) := Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)
  obtain ⟨ec₀, hec₀, hz₀⟩ := isGraphInvariant_void_slotClosure hA hr P₀ T hTe
  obtain ⟨ec₁, hec₁, hz₁⟩ := isGraphInvariant_void_slotClosure hA hr P₁ T hTe
  have e₀ := hZ _ hz₀
  have e₁ := hZ _ hz₁
  have hne := map_plain_sphere_ne_zero hA hS hr Z
  set c := ((D.phi ^ 4 : kˣ) : k) *
    endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) with hcdef
  obtain ⟨z, hb⟩ := hbook X.toBordismB
  have hC0 : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)}
      (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit))
      (ec : Fin P.m ≃ Component w),
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) →
      2 ≤ n →
      c ^ (P.m + 1) * surgeryFactor k θ r (signature w) P.m *
          ∑ x : Fin P.m → TensorCat.SimpleClass D.CrossingObject,
            (∏ j, ribbonScalarDim k (orbifoldTwist D) (x j).out) *
              endScalar k (ribbonTrace (orbifoldTwist D)
                (eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (x j).out)).symm ≫
                  slotBraid w (slotColours ec fun j => (x j).out))) = z := by
    intro n w P ec hec hn
    have hbase : ∀ j, ec.symm (Component.mk w (P.base j)) = j := fun j => by
      obtain ⟨a, ha⟩ := Quotient.exists_rep (ec j)
      have h : ec.symm (Component.mk w a) = j :=
        (congrArg ec.symm ha).trans (ec.symm_apply_apply j)
      have := hec a
      rw [h] at this
      exact (congrArg ec.symm (Quotient.sound this :
        Component.mk w (P.base j) = Component.mk w a)).trans h
    have key := sum_slotTrace_weightEndo hC hD p φ hφ w (fun i => ec.symm (Component.mk w i))
      P.base (fun i => congrArg ec.symm (mk_strandPerm_symm w i)) hbase (fun i => (hec i).inv)
      (fun W => 𝟙 (slotsObj W)) (fun g => by rw [Category.id_comp, Category.comp_id])
    have hp : pipeNumber r p φ P ec = z := hb n w P hn ec hec
    rw [← hp, pipeNumber, key, hcdef, mul_pow]
    simp only [Category.comp_id]
    unfold slotColours
    ring
  have hF : ∀ {a : k},
      Z.unit.hom ≫ Z.map X ≫ Z.unit.inv =
        (anomalyFactor k (orbifoldTwist D) (D.sqrtDim r) X.weight * a) •
          𝟙 (𝟙_ (ModuleCat.{v} k)) → a ≠ 0 := fun h ha => hne (h.trans (by simp [ha]))
  have he : ∀ {a b : k}, a • 𝟙 (𝟙_ (ModuleCat.{v} k)) = b • 𝟙 (𝟙_ (ModuleCat.{v} k)) → a = b :=
    fun {a b} h => by simpa using congrArg (fun f => f.hom (1 : k)) h
  have h' := he (e₁.symm.trans e₀)
  have hw : X.weight = 0 := rfl
  rw [hw, anomalyFactor, zpow_zero, one_mul, one_mul] at h'
  have hgne : gaussSum k θ (-1) ≠ 0 := fun h => by
    have := hC.gaussSum_mul_gaussSum k
    rw [h, mul_zero] at this
    exact (hC.isUnit_premodularDim k).ne_zero this.symm
  have hgne' : gaussSum k (orbifoldTwist D) (-1) ≠ 0 := fun h => by
    have := hA.gaussSum_mul_gaussSum k
    rw [h, mul_zero] at this
    exact (hA.isUnit_premodularDim k).ne_zero this.symm
  rw [hσ] at h'
  refine gaussSum_mul_eq_of_signatures
    (mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero) hgne hgne' ?_ h' (hF e₀)
  rw [← hσ]
  exact (hC0 P₁ ec₁ hec₁ h₁).trans (hC0 P₀ ec₀ hec₀ h₀).symm

end FieldTheoryResults.Orbifold

end
