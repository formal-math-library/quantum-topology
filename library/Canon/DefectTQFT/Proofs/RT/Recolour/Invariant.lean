/-
The surgery invariant under ribbon equivalences.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyCut
import Canon.Lemmas.DefectTQFT.RT.IsoGraph
import Canon.Lemmas.TensorCat.Equivalence.Modular

/-!
# The surgery invariant under ribbon equivalences

For a braided linear equivalence `F : C ⥤ D` that preserves the twists, a graph coloured by the
triples `(X, Y, F X ≅ Y)` has two images, coloured by `C` and by `D`.  A surgery presentation of
the graph gives them one number.

## Main results

* `DefectTQFT.IsoGraph.isRecolouring_fst`, `isRecolouring_snd`: the two projections
  are recolourings.
* `DefectTQFT.RT.exists_isGraphInvariant_fst_snd_of_presentation`: the common invariant, read
  from a given presentation.
* `DefectTQFT.RT.exists_isGraphInvariant_fst_snd`: the common invariant.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsRecolouring IsStrictOnObjects mapGraph mapDiagram)

noncomputable section

universe v₁ v₂ u₁ u₂

namespace DefectTQFT.IsoGraph

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] {F : C ⥤ D} [F.Braided]

/-- The first projection carries colours of diagrams strictly. -/
theorem isRecolouring_fst (θ : 𝟭 C ≅ 𝟭 C) :
    IsRecolouring (fst : IsoGraph F ⥤ C) (twist θ) θ where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := HEq.rfl
  map_evaluation _ := HEq.rfl
  map_twist _ := rfl

/-- The second projection carries colours of diagrams strictly. -/
theorem isRecolouring_snd {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : TensorCat.PreservesTwist F θ θ') :
    IsRecolouring (snd : IsoGraph F ⥤ D) (twist θ) θ' where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation X := heq_of_eq (snd_map_coevaluation X)
  map_evaluation X := heq_of_eq (snd_map_evaluation X)
  map_twist X := snd_map_twist h X

end DefectTQFT.IsoGraph

namespace DefectTQFT.RT

universe v u u'

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {C' : Type u'} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [RightRigidCategory C'] {F : C ⥤ C'} [F.Braided] [F.Additive] [F.Linear k]
  [F.IsEquivalence] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **The two images of a graph have one invariant, computed by any presentation**: it is the
surgery sum of the values of every family of recolourings of the presentation with the colours
carried to `C'`. -/
theorem exists_isGraphInvariant_fst_snd_of_presentation (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    {T : InManifold (IsoGraph F) o} {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary (IsoGraph F)) Boundary.empty}
    {κ : Fin m → Fin Λ.graph.ribbons} (hΛ : CGP.IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D
        (mapGraph (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects T) 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ' D
        (mapGraph (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects T) 0 z ∧
      ∀ [Fintype (TensorCat.SimpleClass C')] (f : (Fin m → TensorCat.SimpleClass C') → k),
        (∀ col, ∃ Λ' E, (Recolour.closed (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects
            Λ).IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy E ∧
          RibbonDiagramB.eval θ' E = f col • 𝟙 (𝟙_ C')) →
        z = ReshetikhinTuraev.surgeryFactor k θ' D ((L.linkingMatrix fun j =>
              (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
            ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ' (col j).out) * f col := by
  classical
  have hθ' := (TensorCat.isModular_iff_of_preservesTwist k F h).1 hθ
  let e : TensorCat.SimpleClass C ≃ TensorCat.SimpleClass C' :=
    TensorCat.SimpleClass.equivOfEquivalence F.asEquivalence
  have := hθ.1.1
  have := hθ'.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  let _ : Fintype (TensorCat.SimpleClass C') := Fintype.ofEquiv _ e
  have hiso : ∀ a : TensorCat.SimpleClass C, Nonempty (F.obj a.out ≅ (e a).out) := fun a =>
    (TensorCat.SimpleClass.nonempty_out_map_iso F a).map Iso.symm
  let X : TensorCat.SimpleClass C → IsoGraph F := fun a => ⟨a.out, (e a).out, (hiso a).some⟩
  choose Λ' hΛ' using fun col : Fin m → TensorCat.SimpleClass C =>
    Λ.exists_isRecolouring_of_annular κ hΛ.2.1 (fun j => (hΛ.2.2.1 j).1) fun j => X (col j)
  choose G hG using fun col => (Λ' col).exists_isPresentedBy_expression
  let R₁ := IsoGraph.isRecolouring_fst (F := F) θ
  let R₂ := IsoGraph.isRecolouring_snd (F := F) h
  let f : (Fin m → TensorCat.SimpleClass C) → k := fun col =>
    TensorCat.endScalar k (IsoGraph.fst.map (RibbonDiagramB.eval (IsoGraph.twist θ) (G col)) :
      𝟙_ C ⟶ 𝟙_ C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hu' : Function.Bijective (algebraMap k (End (𝟙_ C'))) := TensorCat.IsTensor.unit_end
  have hval : ∀ col, RibbonDiagramB.eval θ (mapDiagram R₁ (G col)) = f col • 𝟙 (𝟙_ C) := by
    intro col
    refine Eq.trans ?_ (TensorCat.endScalar_smul_id_eq hu _).symm
    refine (LatticeConjectures.Skein.eval_mapDiagram R₁ (G col)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hval' : ∀ col, RibbonDiagramB.eval θ' (mapDiagram R₂ (G col)) = f col • 𝟙 (𝟙_ C') := by
    intro col
    have e2 : f col = TensorCat.endScalar k
        (IsoGraph.snd.map (RibbonDiagramB.eval (IsoGraph.twist θ) (G col)) :
          𝟙_ C' ⟶ 𝟙_ C') :=
      (TensorCat.endScalar_unit_map k F _).symm
    rw [e2]
    refine Eq.trans ?_ (TensorCat.endScalar_smul_id_eq hu' _).symm
    refine (LatticeConjectures.Skein.eval_mapDiagram R₂ (G col)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  let σ := ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature
  have hrec : ∀ col, (Recolour.closed R₂.toIsStrictOnObjects Λ).IsRecolouring κ
      (fun j => (col j).out) (Recolour.closed R₂.toIsStrictOnObjects (Λ' (e.symm ∘ col))) :=
    fun col => by
      have hrec := Recolour.isRecolouring R₂.toIsStrictOnObjects (hΛ' (e.symm ∘ col))
        Recolour.empty_pts_eq_image Recolour.empty_pts_eq_image
      have e3 : (fun j => IsoGraph.snd.obj (X ((e.symm ∘ col) j))) = fun j => (col j).out :=
        funext fun j => congrArg (fun b : TensorCat.SimpleClass C' => b.out)
          (e.apply_symm_apply (col j))
      exact e3 ▸ hrec
  have hs : ReshetikhinTuraev.surgeryFactor k θ' D σ m =
      ReshetikhinTuraev.surgeryFactor k θ D σ m := by
    rw [ReshetikhinTuraev.surgeryFactor, ReshetikhinTuraev.surgeryFactor,
      TensorCat.gaussSum_map k F h]
  have hsum : ReshetikhinTuraev.surgeryFactor k θ D σ m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * f col =
      ReshetikhinTuraev.surgeryFactor k θ' D σ m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ' (col j).out) * f (e.symm ∘ col) := by
    rw [hs]
    congr 1
    refine Fintype.sum_equiv ((Equiv.refl (Fin m)).arrowCongr e) _ _ fun col => ?_
    congr 1
    · exact Finset.prod_congr rfl fun j _ =>
        (TensorCat.ribbonScalarDim_out_map k F h (col j)).symm
    · exact congrArg f (funext fun j => (e.symm_apply_apply (col j)).symm)
  refine ⟨ReshetikhinTuraev.surgeryFactor k θ D σ m *
      ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * f col,
    ⟨⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩, hD,
      inferInstance, m, L, Tb, φ, Recolour.closed R₁.toIsStrictOnObjects Λ, κ, f,
      Recolour.isSurgeryPresentation R₁.toIsStrictOnObjects hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed R₁.toIsStrictOnObjects (Λ' col), mapDiagram R₁ (G col),
        Recolour.isRecolouring R₁.toIsStrictOnObjects (hΛ' col) _ _,
        Recolour.isPresentedBy R₁ (hG col), hval col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩,
    ⟨⟨hθ', fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩,
      hD.trans (TensorCat.premodularDim_map k F h).symm, inferInstance, m, L, Tb, φ,
      Recolour.closed R₂.toIsStrictOnObjects Λ, κ,
      fun col => f (e.symm ∘ col),
      Recolour.isSurgeryPresentation R₂.toIsStrictOnObjects hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed R₂.toIsStrictOnObjects (Λ' (e.symm ∘ col)),
        mapDiagram R₂ (G (e.symm ∘ col)), hrec col, Recolour.isPresentedBy R₂ (hG _), hval' _⟩,
      hsum.trans (by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul])⟩,
    fun {inst} f' hf' => ?_⟩
  obtain rfl : inst = Fintype.ofEquiv _ e := Subsingleton.elim _ _
  refine hsum.trans (congrArg _ (Finset.sum_congr rfl fun col _ => congrArg _ ?_))
  obtain ⟨Λ₂, E₂, hΛ₂, hE₂, hv₂⟩ := hf' col
  have h1 := (hval' (e.symm ∘ col)).symm.trans ((eval_eq_of_isPresentedBy hθ'.1.2 (hrec col) hΛ₂
    (Recolour.isPresentedBy R₂ (hG _)) hE₂).trans hv₂)
  refine hu'.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h1

/-- **The two images of a graph have one invariant.** -/
theorem exists_isGraphInvariant_fst_snd (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (T : InManifold (IsoGraph F) o) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D
        (mapGraph (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects T) 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ' D
        (mapGraph (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects T) 0 z := by
  obtain ⟨m, L, Tb, φ, Λ, κ, hΛ⟩ := CGP.exists_isSurgeryPresentation T
  obtain ⟨z, h₁, h₂, -⟩ := exists_isGraphInvariant_fst_snd_of_presentation hθ hD h hΛ
  exact ⟨z, h₁, h₂⟩

end DefectTQFT.RT

end
