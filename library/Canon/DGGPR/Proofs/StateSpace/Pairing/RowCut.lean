/-
Cut values of closed graphs read at a cut along a row.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.Lemmas.RibbonDiagram.DeformationMoves
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Cut values along a row

A closed ribbon graph without red components has cut values at single edges.  When an expression
of it is a composite `a` followed by `b` through a row `R` with a projective colour, every such
value is the trace at `R` of `b` followed by `a`.

## Main results

* `Lyubashenko.cutValue_eq_trace_row`: the values at single edges are the value at the row.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe w v u

namespace Lyubashenko

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **A cut along a row.**  If a closed graph without red components is presented by `a` followed
by `b` through a row `R` with a projective colour, its value at every cut is the trace at `R` of
`b` followed by `a`. -/
theorem cutValue_eq_trace_row {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 0 → Fin G.graph.ribbons} {R : FreeMonoidalCategory (C × Bool)}
    (hR : RibbonDiagramB.Adm (isProjective C) R)
    (a : RibbonDiagramB C FreeMonoidalCategory.unit R)
    (b : RibbonDiagramB C R FreeMonoidalCategory.unit) (hG : G.IsPresentedBy (a.comp b))
    {V : C} {x : k} (hx : IsCutValueAt k θ hF Λ t G κ V x) :
    x = t ⟨RibbonDiagramB.obj R, RibbonDiagramB.mem_obj_of_adm ht.2.1 hR⟩
      (RibbonDiagramB.eval θ b ≫ RibbonDiagramB.eval θ a) := by
  obtain ⟨-, -, hV, T, f, hS, hf, rfl⟩ := hx
  obtain ⟨G', hrec, D', hD', hdef'⟩ := hS Fin.elim0
  obtain ⟨D, hD, hdef⟩ := hG
  have hGG : G.IsDeformableTo G' :=
    Diagram.isDeformableTo_of_figure_eq ((Diagram.isRecolouring_zero_iff G G' κ _).1 hrec).symm
  have hiso := RibbonDiagramB.isotopicB_of_isDeformableTo ht.1 hD' hD
    (hdef'.trans (hGG.symm.trans hdef.symm))
  -- the value at the edge
  have he : (λ_ V).inv ≫ powPoint Λ 0 ▷ V ≫ f =
      RibbonDiagramB.eval θ ((RibbonDiagramB.id (.of (V, true))).comp (T Fin.elim0)) := by
    change (λ_ V).inv ≫ 𝟙 (𝟙_ C) ▷ V ≫ f = 𝟙 V ≫ RibbonDiagramB.eval θ (T Fin.elim0)
    rw [← hf Fin.elim0, MonoidalCategory.id_whiskerRight]
    exact (congrArg ((λ_ V).inv ≫ ·) (Category.id_comp f)).trans (Category.id_comp _).symm
  rw [he]
  obtain ⟨ψ, hψ, hψv⟩ := RibbonDiagramB.exists_mem_marks_closure ht ⟨V, hV⟩
    ((RibbonDiagramB.id (.of (V, true))).comp (T Fin.elim0))
  -- the value at the row
  obtain ⟨φ₁, hφ₁⟩ := (RibbonDiagramB.marks_nonempty_iff (θ := θ) (hI := ht.2.1) a).2
    (RibbonDiagramB.hasAdm_of_adm_cod a hR)
  have hφ : φ₁.postcomp (RibbonDiagramB.eval θ b) ∈ RibbonDiagramB.marks θ ht.2.1 (a.comp b) :=
    Or.inl ⟨φ₁, hφ₁, rfl⟩
  have h₁ := RibbonDiagramB.Fac.equiv_of_cod (RibbonDiagramB.mem_obj_of_adm ht.2.1 hR)
    (φ := φ₁) (ψ := RibbonDiagramB.Fac.ofCod (RibbonDiagramB.mem_obj_of_adm ht.2.1 hR)
      (RibbonDiagramB.eval θ a))
    ((RibbonDiagramB.hom_of_mem_marks hφ₁).trans (RibbonDiagramB.Fac.hom_ofCod _ _).symm)
  rw [← hψv, ((RibbonDiagramB.equiv_of_isotopic ht.1 hiso ψ hψ _ hφ).trans
    (h₁.postcomp _)).val_eq ht (𝟙 (𝟙_ C))]
  refine congrArg (t ⟨_, RibbonDiagramB.mem_obj_of_adm ht.2.1 hR⟩) ?_
  change (𝟙 _ ≫ RibbonDiagramB.eval θ b) ≫ 𝟙 (𝟙_ C) ≫ RibbonDiagramB.eval θ a = _
  exact congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)

end Lyubashenko

end
