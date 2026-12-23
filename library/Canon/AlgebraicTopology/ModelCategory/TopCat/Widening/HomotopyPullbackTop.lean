import Canon.AlgebraicTopology.ModelCategory.TopCat

namespace ModelCategoryTopCat.HomotopyPullbackWidening

open CategoryTheory Limits Topology.Homotopy unitInterval

/-- The indiscrete two-point space `{false, true}`: only `∅` and the whole space are open. -/
def indiscreteBool : TopCat.{0} := @TopCat.of Bool ⊤

/-- The collapse of the indiscrete two-point space to the one-point space. -/
def collapse : indiscreteBool ⟶ TopCat.of PUnit.{1} :=
  @TopCat.ofHom Bool PUnit ⊤ _ (@ContinuousMap.const Bool PUnit ⊤ _ PUnit.unit)

/-- The square `collapse : Y → ∗`, `𝟙 : Y → Y`, `𝟙 : ∗ → ∗`, `collapse : Y → ∗` on the
indiscrete two-point space `Y` is a homotopy pullback of spaces: both verticals are identities,
hence Serre fibrations, and the comparison map `Y → Y ×_∗ ∗` is an isomorphism, hence a weak
homotopy equivalence. The witness is degenerate as a square (identity verticals).
Catalogue: ht-def-homotopy-pullback-3. -/
theorem isHomotopyPullback_indiscreteBool :
    TopCat.IsHomotopyPullback collapse (𝟙 indiscreteBool) (𝟙 (TopCat.of PUnit.{1})) collapse := by
  have key : ∀ {X Y : DeltaGenerated.{0}} (φ : X ⟶ Y), IsIso φ →
      DeltaGenerated.weakHomotopyEquivalences φ := by
    intro X Y φ _
    have h1 : ∀ x, (inv φ).hom.hom (φ.hom.hom x) = x := fun x =>
      congrArg (fun g : X ⟶ X => g.hom.hom x) (IsIso.hom_inv_id φ)
    have h2 : ∀ y, φ.hom.hom ((inv φ).hom.hom y) = y := fun y =>
      congrArg (fun g : Y ⟶ Y => g.hom.hom y) (IsIso.inv_hom_id φ)
    refine ⟨Function.bijective_iff_has_inverse.2 ⟨ZerothHomotopy.lift
        (ZerothHomotopy.mk ∘ (inv φ).hom.hom)
        (fun _ _ p => ZerothHomotopy.sound (p.map (inv φ).hom.hom.continuous)), fun a => ?_,
        fun b => ?_⟩, fun n x => Function.bijective_iff_has_inverse.2 ⟨Quotient.map'
        (s₁ := GenLoop.Homotopic.setoid (Fin n) (φ.hom.hom x))
        (s₂ := GenLoop.Homotopic.setoid (Fin n) x)
        (fun q => (⟨(inv φ).hom.hom.comp q.1, fun t ht =>
          (congrArg (inv φ).hom.hom (q.2 t ht)).trans (h1 x)⟩ : Ω^ (Fin n) X x))
        (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (inv φ).hom.hom⟩), fun a => ?_, fun b => ?_⟩⟩
    · induction a with | mk x => exact congrArg ZerothHomotopy.mk (h1 x)
    · induction b with | mk y => exact congrArg ZerothHomotopy.mk (h2 y)
    · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun γ =>
        congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => h1 (γ.1 t)))
    · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (φ.hom.hom x)) b fun γ =>
        congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => h2 (γ.1 t)))
  have hw : 𝟙 indiscreteBool ≫ collapse = collapse ≫ 𝟙 (TopCat.of PUnit.{1}) := by
    simp only [Category.id_comp, Category.comp_id]
  refine ⟨fun n g H hH => ⟨H, hH, rfl⟩, fun n g H hH => ⟨H, hH, rfl⟩, hw, ?_⟩
  have hinv : pullback.lift (𝟙 indiscreteBool) collapse hw =
      inv (pullback.fst collapse (𝟙 (TopCat.of PUnit.{1}))) := by
    rw [← Category.comp_id (pullback.lift (𝟙 indiscreteBool) collapse hw),
      ← IsIso.hom_inv_id (pullback.fst collapse (𝟙 (TopCat.of PUnit.{1}))), ← Category.assoc,
      pullback.lift_fst, Category.id_comp]
  rw [hinv]
  exact key _ inferInstance

/-- The indiscrete two-point space is not weak Hausdorff: the image `{true}` of the one-point
compact Hausdorff space is not closed. So the square above lies outside the compactly generated
weak Hausdorff spaces of the source.
Catalogue: ht-def-homotopy-pullback-3. -/
theorem not_weakHausdorffSpace_indiscreteBool : ¬ WeakHausdorffSpace.{0} indiscreteBool := by
  intro h
  have hc := @WeakHausdorffSpace.isClosed_range Bool ⊤ h (CompHaus.of PUnit)
    (@ContinuousMap.const _ Bool _ ⊤ true)
  have ho := @IsClosed.isOpen_compl Bool ⊤ _ hc
  have hfalse : false ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ :=
    fun ⟨_, hx⟩ => Bool.noConfusion (show true = false from hx)
  have htrue : true ∈ Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true) :=
    ⟨PUnit.unit, rfl⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h1
  · rw [h0] at hfalse
    exact hfalse
  · have ht : true ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ := by
      rw [h1]
      exact Set.mem_univ true
    exact ht htrue

end ModelCategoryTopCat.HomotopyPullbackWidening
