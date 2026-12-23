/-
The renormalised invariant of a closed sweep from the evaluation of the sweep without its last
cap.
-/
import Canon.Lemmas.CGP.Sweep.Isotopy
import Canon.Lemmas.RibbonDiagram.ClosureTrace

/-!
# The trace of a cut of a closed sweep

Let `t` be a trace on an ideal of a linear ribbon category and let a closed sweep end with the
cap of a colour `V₀` of the ideal.  If the evaluation of the sweep without its last cap is `z`
times that of the reference sweep of `V₀`, then `t (F(T)) = z * t (id_{V₀})` for every diagram
`T` with two ends coloured in the ideal whose closure is isotopic to the sweep.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- A sweep to the row `(V₀, -), (V₀, +)` followed by the cap has a marked evaluation, cut
along that row, on which a trace takes the value of the evaluation of the cap followed by that
of the sweep. -/
theorem Sweep.exists_mem_marks_comp_cap {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (hI : ModifiedTrace.IsIdeal I)
    {V₀ : C} (hV₀ : I V₀) (S : Sweep C [] [(V₀, false), (V₀, true)]) :
    ∃ φ ∈ marks θ hI (S.diagram.comp (Sweep.single (SweepStep.cap V₀ [])).diagram),
      Fac.val t φ (𝟙 (𝟙_ C)) =
        t ⟨obj (flatRow [(V₀, false), (V₀, true)]),
            mem_obj_of_adm hI (X := flatRow [(V₀, false), (V₀, true)]) (Or.inl hV₀)⟩
          (eval θ (SweepStep.cap V₀ []).diagram ≫ eval θ S.diagram) := by
  have hadm : Adm I (flatRow [(V₀, false), (V₀, true)]) := Or.inl hV₀
  refine ⟨_, Or.inr ⟨_, Or.inl ⟨_, Or.inl ⟨Fac.ofDom (mem_obj_of_adm hI hadm) _,
    Or.inl ⟨hadm, mem_obj_of_adm hI hadm, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have e : (eval θ (SweepStep.cap V₀ []).diagram ≫ 𝟙 _) ≫ 𝟙 _ ≫ eval θ S.diagram ≫ 𝟙 _ =
      eval θ (SweepStep.cap V₀ []).diagram ≫ eval θ S.diagram := by
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
  exact congrArg (t ⟨_, mem_obj_of_adm hI hadm⟩) e

/-- The value of a trace on a cut of a closed sweep whose evaluation, without the last cap, is
`z` times that of the reference sweep. -/
theorem Sweep.trace_eval_eq {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) {V₀ : C} (hV₀ : I V₀)
    (S : Sweep C [] [(V₀, false), (V₀, true)]) (z : k)
    (hz : eval θ S.diagram = z • eval θ (refSweep V₀).diagram) (P : I.FullSubcategory)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (P.obj, true))
      (FreeMonoidalCategory.of (P.obj, true)))
    (hT : IsotopicB (closure T) (S.append (Sweep.single (SweepStep.cap V₀ []))).diagram) :
    t P (eval θ T) = z * t ⟨V₀, hV₀⟩ (𝟙 V₀) := by
  -- the reference sweep
  have href : t ⟨obj (flatRow [(V₀, false), (V₀, true)]),
      mem_obj_of_adm ht.2.1 (X := flatRow [(V₀, false), (V₀, true)]) (Or.inl hV₀)⟩
      (eval θ (SweepStep.cap V₀ []).diagram ≫ eval θ (refSweep V₀).diagram) =
        t ⟨V₀, hV₀⟩ (𝟙 V₀) := by
    obtain ⟨φ, hφ, hφv⟩ := Sweep.exists_mem_marks_comp_cap (θ := θ) t ht.2.1 hV₀ (refSweep V₀)
    obtain ⟨ψ, hψ, hψv⟩ := exists_mem_marks_closure ht ⟨V₀, hV₀⟩
      (RibbonDiagramB.id (FreeMonoidalCategory.of (V₀, true)))
    have h := Fac.Equiv.val_eq ht
      (equiv_of_isotopic ht.1 (isotopic_closure_id_refSweep V₀) ψ hψ φ hφ) (𝟙 (𝟙_ C))
    exact hφv.symm.trans (h.symm.trans hψv)
  obtain ⟨φ, hφ, hφv⟩ := Sweep.exists_mem_marks_comp_cap (θ := θ) t ht.2.1 hV₀ S
  obtain ⟨ψ, hψ, hψv⟩ := exists_mem_marks_closure ht P T
  have h := Fac.Equiv.val_eq ht
    (equiv_of_isotopic ht.1 (hT.trans (Sweep.isotopic_diagram_append S _)) ψ hψ φ hφ) (𝟙 (𝟙_ C))
  refine hψv.symm.trans (h.trans (hφv.trans ?_))
  rw [hz, Linear.comp_smul, map_smul, smul_eq_mul, href]

end RibbonDiagramB
