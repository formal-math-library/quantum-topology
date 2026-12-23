/-
The action of the unit.
-/
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections

/-!
# The action of the unit

The module colour is first among the places of an action.  So the coCartesian transport of the
constant diagram at a vertex `b` over one point along the contraction to it is an action of the
unit on `b`: all its edges are coCartesian and it is `b` at the module colour.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isUnitAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace ActionNode

/-- The contraction of the places to the module colour. -/
def fromModule : (CategoryTheory.Functor.const ActionNode.{u}).obj ⊥ ⟶ 𝟭 ActionNode.{u} where
  app _ := homOfLE bot_le
  naturality _ _ _ := Subsingleton.elim _ _

/-- A place of the module colour has one member. -/
theorem arity_eq_one : ∀ {a : ActionNode.{u}}, a.IsModule → arity a = 1 := by
  intro a ha
  rcases a with _ | s
  · rfl
  · cases s
    · exact absurd rfl ha.1
    all_goals rfl

/-- The index is constant on chains of places of the module colour. -/
theorem index_eq_pt {d : SimplexCategoryᵒᵖ} (s : (nerve ActionNode.{u}).obj d)
    (hs : ∀ i, (s.obj i).IsModule) :
    indexNerve.app d s = (SSet.const (NFin.pt.{u} 1) : nerve ActionNode.{u} ⟶ _).app d s := by
  refine CategoryTheory.Functor.ext (fun i => congrArg FinPtd.of (arity_eq_one (hs i))) ?_
  intro i j f
  have key : ∀ (a b : ActionNode.{u}) (g : a ⟶ b), a.IsModule → b.IsModule →
      ∀ (ha : index.obj a = FinPtd.of 1) (hb : index.obj b = FinPtd.of 1),
        index.map g = eqToHom ha ≫ 𝟙 _ ≫ eqToHom hb.symm := by
    intro a b g ha hb
    rcases a with _ | s <;> rcases b with _ | t
    all_goals (try cases s) <;> (try cases t)
    all_goals
      intro ha' hb'
      first
        | exact absurd rfl ha.1
        | exact absurd rfl ha.2
        | exact absurd rfl hb.1
        | exact absurd rfl hb.2
        | exact funext fun x => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  exact key _ _ (s.map f) (hs i) (hs j) (congrArg FinPtd.of (arity_eq_one (hs i)))
    (congrArg FinPtd.of (arity_eq_one (hs j)))

end ActionNode

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : V _⦋0⦌}

/-- **There is an action of the unit.** -/
theorem exists_isUnitAction (hq : IsCoCartesianFibration q) (hb : q.app _ b = NFin.pt 1) :
    ∃ F, IsUnitAction q b F := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  let A := ActionNode.moduleChains.{u}
  let H : nerve ActionNode.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
    nerveHomotopy ActionNode.fromModule ≫ ActionNode.indexNerve
  have hA : ∀ {d} (x : ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) i,
      (((nerveHomotopy ActionNode.fromModule.{u}).app d (x.1.1, x.2)).obj i).IsModule := by
    rintro d ⟨⟨s, hs⟩, t⟩ i
    show ((transformationFunctor ActionNode.fromModule).obj
      ((stdSimplex.objEquiv t).toOrderHom i, s.obj i)).IsModule
    generalize (stdSimplex.objEquiv t).toOrderHom i = k
    fin_cases k
    · exact ⟨nofun, nofun⟩
    · exact hs (SimplexCategory.const ⦋0⦌ _ i)
  have hH : A.ι ▷ Δ[1] ≫ H = SSet.const (NFin.pt 1) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ActionNode.index_eq_pt _ (hA x)
  have hH₀ : ι₀ ≫ H = SSet.const b ≫ q := by
    rw [SSet.const_comp, hb, ι₀_nerveHomotopy_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
    exact ActionNode.index_eq_pt (d := d) _ fun _ => ⟨nofun, nofun⟩
  obtain ⟨G, hGq, hGA, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono A.ι (SSet.const b) H
    (SSet.const b) hH₀ (by rw [SSet.const_comp, hb, hH])
    (by rw [SSet.comp_const, SSet.comp_const]) fun k => by
      rw [SSet.comp_const]
      exact Eq.mpr (congrArg (IsCoCartesianEdge q)
        (const_app_one b (stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{u}) _⦋1⦌)))
        (isCoCartesianEdge_σ hq.1 _)
  refine ⟨ι₁ ≫ G, ?_, ?_, fun e => ?_⟩
  · rw [Category.assoc, hGq, ι₁_nerveHomotopy_assoc]
    rfl
  · rw [← ι₁_comp_assoc, hGA, SSet.comp_const]
  · refine isCoCartesianEdge_app_end hq.1 G e ?_ hGc
    rw [hG₀]
    exact (congrArg (IsCoCartesianEdge q) (const_app_one _ _)).mpr (isCoCartesianEdge_σ hq.1 _)

end FieldTheoryResults.DefectTriple

end
