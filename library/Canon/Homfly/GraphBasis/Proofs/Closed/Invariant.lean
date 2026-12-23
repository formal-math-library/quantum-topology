/-
The graph invariant of a modular category does not depend on the presentation.
-/
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Homfly.GraphBasis.Proofs.Closed.Anomaly
import Canon.Homfly.GraphBasis.Proofs.Closed.Laws
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lyubashenko.Proofs.Bichrome.PresentationInvariance

/-!
# One graph invariant for every presentation

Over any field, the surgery formula of a modular category gives one number to diffeomorphic
connected closed manifolds with coloured graphs, whatever presentations compute it.  The link of
a presentation is read as loops of Kirby colour beside the rest of the presentation.

## Main results

* `SkeinStructure.GraphBasis.eval_eq_diagramValue`: an expression evaluates as its word.
* `SkeinStructure.GraphBasis.isGraphInvariant_unique_of_diffeomorphism`.
* `SkeinStructure.GraphBasis.isGraphInvariant_unique`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe x w v u

section Expression

open Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge (BracketedColour rowsReading forgetWord sliced sliced_eq_forget
  evalFunctor lineIso evaluation_map_sliced)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- A closed expression evaluates to the scalar of any word of its class. -/
theorem eval_eq_diagramValue
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (d : ClosedRibbonGraphDiagram C) (hd : sliced E = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) :
    RibbonDiagramB.eval (TensorCat.otherTwist C) E = diagramValue k d • 𝟙 (𝟙_ C) := by
  have h := evaluation_map_sliced (TensorCat.otherTwist C) (fun _ => rfl) E
  rw [hd, ← Iso.inv_comp_eq] at h
  refine h.symm.trans ?_
  have hev : evalFunctor.map (homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) =
      diagramValue k d • 𝟙 (𝟙_ C) :=
    (endScalar_smul_id (k := k) (X := 𝟙_ C) (d.eval _root_.id fun _ _ f => f)).symm
  have key : ∀ {A B : C} (i : A ≅ B) (c : k), i.inv ≫ (c • 𝟙 A) ≫ i.hom = c • 𝟙 B := fun i c => by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, i.inv_hom_id]
  exact (congrArg (fun f => (lineIso (C := C) FreeMonoidalCategory.unit).inv ≫ f ≫
      (lineIso (C := C) FreeMonoidalCategory.unit).hom) hev).trans
    (key (lineIso (C := C) FreeMonoidalCategory.unit) (diagramValue k d))

end Expression

section Modular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]

variable {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
open RibbonDiagramB.OtherBridge (rowsReading forgetWord sliced_eq_forget) in
/-- **The scalar of a recoloured presentation** is the value of the rest with the link as loops
of the new colours. -/
theorem eq_value_withLoops (h : CGP.IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation)
    (X : Fin n → C) {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
      RibbonGraphB.Boundary C) RibbonGraphB.Boundary.empty} (hG' : G.IsRecolouring κ X G')
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : G'.IsPresentedBy E) {c : k}
    (hc : RibbonDiagramB.eval (TensorCat.otherTwist C) E = c • 𝟙 (𝟙_ C)) :
    c = value k (withLoops (Lyubashenko.restGraph h R)
      (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink X
      (Lyubashenko.disjoint_framedLink_restGraph h R)) := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep (rowsReading.value E)
  obtain ⟨G₀, hiso, hdraw⟩ :=
    Lyubashenko.exists_isDrawing_withLoops h R X hG' hE d hd.symm
  have hw : (Lyubashenko.Bichrome.idTransfer C).mapDiagram (forgetWord d) = forgetWord d :=
    SlicedTangle.ext (Lyubashenko.Bichrome.slices_mapDiagram_idTransfer _)
  rw [(value_eq_of_isDrawing hiso hdraw).trans (congrArg (diagramValue k) hw)]
  exact (HasScalarEnd_o.bijective_smul_id (k := k) (X := 𝟙_ C)).1
    (hc.symm.trans (eval_eq_diagramValue E (forgetWord d) (sliced_eq_forget hd.symm)))

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
/-- **The surgery sum of a presentation** is the Kirby value of its rest with loops of a colour
that the rest lacks. -/
theorem sum_eq_kirbyValue [Fintype (Canon.SimpleClass C)] [Fintype (TensorCat.SimpleClass C)]
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation) {ρ : C}
    (hρ : ∀ i, (Lyubashenko.restGraph h R).1.loopColour i ≠ ρ)
    (F : (Fin n → TensorCat.SimpleClass C) → k)
    (hF : ∀ col : Fin n → TensorCat.SimpleClass C, ∃ G' E,
      G.IsRecolouring κ (fun j => (col j).out) G' ∧ G'.IsPresentedBy E ∧
        RibbonDiagramB.eval (TensorCat.otherTwist C) E = F col • 𝟙 (𝟙_ C)) :
    ∑ col, (∏ j, TensorCat.ribbonScalarDim k (TensorCat.otherTwist C) (col j).out) * F col =
      kirbyValue k ρ (withLoops (Lyubashenko.restGraph h R)
        (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink (fun _ => ρ)
        (Lyubashenko.disjoint_framedLink_restGraph h R)) := by
  classical
  have : IsEmpty {i // (Lyubashenko.restGraph h R).1.loopColour i = ρ} := ⟨fun i => hρ _ i.2⟩
  have hrest : ∀ f, recolour (Lyubashenko.restGraph h R) ρ f = Lyubashenko.restGraph h R :=
    fun f => (congrArg (setLoopColours _) (funext fun i => dif_neg (hρ i))).trans
      (setLoopColours_self _)
  rw [kirbyValue_withLoops]
  refine Eq.trans ?_ (Fintype.sum_unique _).symm
  rw [Fintype.prod_empty, one_mul, hrest, valueWithLoops_of_disjoint
    (Lyubashenko.disjoint_framedLink_restGraph h R)]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr TensorCat.otherSimpleClassEquiv.symm) _ _
    fun col => ?_
  obtain ⟨G', E, hG', hE, hc⟩ := hF col
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (eq_value_withLoops h R _ hG' hE hc)
  show TensorCat.ribbonScalarDim k (TensorCat.otherTwist C) (col j).out = qdim k (col j).out
  rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim, ReshetikhinTuraev.endScalar_eq_other]
  exact congrArg (fun f => endScalar k (leftQuantumTrace f)) (Category.id_comp _)

/-- A square root of the dimension is not zero. -/
theorem ne_zero_of_sq_eq [Fintype (Canon.SimpleClass C)] {D : k}
    (hD : D ^ 2 = Canon.gaussSum k C * gaussSumInv k C) : D ≠ 0 := fun h0 =>
  mul_ne_zero (Canon.gaussSum_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix)
    (gaussSumInv_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix)
    (by rw [← hD, h0, sq, zero_mul])

/-- The factor of the surgery formula in powers of `D` and of the anomaly. -/
theorem surgeryFactor_eq [Fintype (Canon.SimpleClass C)] {D : k}
    (hD : D ^ 2 = Canon.gaussSum k C * gaussSumInv k C) (σ : ℤ) (n : ℕ) :
    ReshetikhinTuraev.surgeryFactor k (TensorCat.otherTwist C) D σ n =
      D ^ (-1 - (n : ℤ)) * (D / gaussSumInv k C) ^ (-σ) := by
  rw [ReshetikhinTuraev.surgeryFactor, gaussSum_neg_one_eq, zpow_neg (D / gaussSumInv k C),
    div_zpow, inv_div, show -σ - (n : ℤ) - 1 = (-1 - (n : ℤ)) + -σ by ring,
    zpow_add₀ (ne_zero_of_sq_eq hD), zpow_neg D σ]
  ring

variable {D z z' : k} {M' : Type x} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
  [CompactSpace M'] [Nonempty M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {T' : RibbonGraphB.InManifold C o'}

open ReshetikhinTuraev (IsGraphInvariant) in
/-- **Diffeomorphic pairs have one invariant**, whatever presentations give it. -/
theorem isGraphInvariant_unique_of_diffeomorphism {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
    (hf : Lyubashenko.IsPairDiffeomorphism f T T')
    (hz : IsGraphInvariant k (TensorCat.otherTwist C) D T 0 z)
    (hz' : IsGraphInvariant k (TensorCat.otherTwist C) D T' 0 z') : z = z' := by
  classical
  have hD := IsGraphInvariant.sq_eq hz
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ := IsGraphInvariant.exists_presentation_zero hz
  obtain ⟨hfin', m', L', Tb', φ', Λ', κ', F', hP', hF', rfl⟩ :=
    IsGraphInvariant.exists_presentation_zero hz'
  have : Finite (Canon.SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  obtain rfl : hfin = hfin' := Subsingleton.elim _ _
  obtain ⟨R⟩ := hP.rest.exists_realisation
  obtain ⟨R'⟩ := hP'.rest.exists_realisation
  have := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨ρ, hρ⟩ := ((finite_range (Lyubashenko.restGraph hP R).1.loopColour).union
    (finite_range (Lyubashenko.restGraph hP' R').1.loopColour)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hρ
  rw [premodularDim_eq_gaussSum_mul] at hD
  rw [surgeryFactor_eq hD, surgeryFactor_eq hD, sum_eq_kirbyValue hP R hρ.1 F hF,
    sum_eq_kirbyValue hP' R' hρ.2 F' hF']
  exact Lyubashenko.normalisedValue_eq_of_isPairDiffeomorphism (redLaws_kirbyValue k ρ) hD hf
    hP hP' R R' trivial

open ReshetikhinTuraev (IsGraphInvariant) in
/-- **A graph in a connected closed manifold has at most one invariant.** -/
theorem isGraphInvariant_unique {S : RibbonGraphB.InManifold C o'}
    (hz : IsGraphInvariant k (TensorCat.otherTwist C) D S 0 z)
    (hz' : IsGraphInvariant k (TensorCat.otherTwist C) D S 0 z') : z = z' := by
  refine isGraphInvariant_unique_of_diffeomorphism (f := Diffeomorph.refl (𝓡 3) M' ∞)
    ⟨fun p => o'.preservesAt_id p, ?_, fun w hw => ⟨w, hw, rfl, ?_⟩, fun w hw => ⟨w, hw, rfl, ?_⟩⟩
    hz hz'
  · refine Eq.trans (image_id _).symm (image_congr fun e _ => ?_)
    obtain ⟨p, v, w, X⟩ := e
    simp [mfderiv_id]
    exact ⟨rfl, rfl⟩
  all_goals exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩

end Modular

end SkeinStructure.GraphBasis

end
