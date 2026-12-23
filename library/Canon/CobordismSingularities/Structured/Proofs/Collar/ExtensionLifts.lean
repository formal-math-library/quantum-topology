import Canon.CobordismSingularities.Proofs.Excision.Class
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollapsedLifts

/-!
# Forgetting maps of classes of bordisms with fields with extensions

A map between classes for excision of bordisms with fields which commutes with pullbacks along
maps of parameters is a weak equivalence at every index, hence local, when members lift and lifts
given over closed collars of the boundary by those of the faces extend from the boundary.  This is
how forgetting identifications with links is shown to be an equivalence: they may be given on a
closed set of parameters and extend from it.

## Main results

* `CobordismSingularities.Collar.isWeakEquivalence_app_of_collar_extensions`.
* `CobordismSingularities.Collar.isLocal_of_collar_extensions`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)
open CobordismSingularities.Excision (IsExcisionClass)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n : ℕ} {D D' : FieldType n} {E : Local.Sub (fieldBord D')} {W : Local.Sub (fieldBord D)}

/-- The member of a family of a class at a parameter. -/
def classMember (hE : IsExcisionClass E) {d : Local.Index n} {l : ℕ}
    (x : (E.set d : SSet.{0}) _⦋l⦌) (s : TopologicalSimplex l) : (E.set d : SSet.{0}) _⦋0⦌ :=
  ⟨(Stage.fieldPullbacks D').pull (ContinuousMap.const _ s) x.1, hE.pull _ x.2⟩

/-- **Extensions from collars give levelwise equivalences** of classes of bordisms with fields. -/
theorem isWeakEquivalence_app_of_collar_extensions (hE : IsExcisionClass E)
    (hW : IsExcisionClass W) (p : E.toDiagram ⟶ W.toDiagram)
    (hp : ∀ {d : Local.Index n} {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
      (x : (E.set d : SSet.{0}) _⦋b⦌),
      ((p.app d).app _ ⟨(Stage.fieldPullbacks D').pull u x.1, hE.pull u x.2⟩).1 =
        (Stage.fieldPullbacks D).pull u ((p.app d).app _ x).1)
    (d : Local.Index n) (h₀ : Function.Surjective ((p.app d).app (op ⦋0⦌)))
    (h : ∀ (l : ℕ) (y : (W.set d : SSet.{0}) _⦋l + 1⦌)
      (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)) (x : Fin (l + 2) → (E.set d : SSet.{0}) _⦋l⦌),
      (∀ j, IsClosed (C j)) →
      (∀ s, (∃ j, s.1 j = 0) → (⋃ j, C j) ∈ nhds s) →
      (∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j, r j ⟨_, hs⟩ = t) →
      (∀ j, ((p.app d).app _ (x j)).1 = ((fieldBord D).obj d).map (SimplexCategory.δ j).op y.1) →
      (∀ j (s : C j), ((p.app d).app _ (classMember hE (x j) (r j s))).1 =
        (Stage.fieldPullbacks D).pull (ContinuousMap.const _ s.1) y.1) →
      (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        classMember hE (x j) (r j ⟨s, hs⟩) = classMember hE (x j') (r j' ⟨s, hs'⟩)) →
      ∃ x' : (E.set d : SSet.{0}) _⦋l + 1⦌, (p.app d).app _ x' = y ∧
        ∀ j, ((fieldBord D').obj d).map (SimplexCategory.δ j).op x'.1 = (x j).1) :
    HigherCat.IsWeakEquivalence (p.app d) := by
  have : SSet.KanComplex (E.set d : SSet.{0}) := hE.kanComplex d
  have : SSet.KanComplex (W.set d : SSet.{0}) := hW.kanComplex d
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
  refine isWeakEquivalence_of_collar_extensions
    (A := (E.set d : SSet.{0})) (B := (W.set d : SSet.{0})) (p.app d)
    (fun u y ↦ ⟨(Stage.fieldPullbacks D).pull u y.1, hW.pull u y.2⟩)
    (fun α y ↦ Subtype.ext ((Stage.fieldPullbacks D).pull_map α y.1))
    (fun v u y ↦ Subtype.ext ((Stage.fieldPullbacks D).pull_pull v u y.1))
    (classMember hE) (fun α x s ↦ Subtype.ext ?_)
    (fun x s ↦ Subtype.ext (hp _ x)) h₀
    fun l y C r x hC hnb hfix hface hmem hag ↦ ?_
  · exact (congrArg _ ((Stage.fieldPullbacks D').pull_map α x.1).symm).trans
      (((Stage.fieldPullbacks D').pull_pull _ _ _).trans
        (congrArg ((Stage.fieldPullbacks D').pull · x.1) (ContinuousMap.ext fun _ ↦ rfl)))
  · obtain ⟨x', hx', hf⟩ := h l y C r x hC hnb hfix (fun j ↦ congrArg Subtype.val (hface j))
      (fun j s ↦ congrArg Subtype.val (hmem j s)) hag
    exact ⟨x', hx', fun j ↦ Subtype.ext (hf j)⟩

/-- **Extensions from collars give local maps** of classes of bordisms with fields. -/
theorem isLocal_of_collar_extensions (hE : IsExcisionClass E)
    (hW : IsExcisionClass W) (p : E.toDiagram ⟶ W.toDiagram)
    (hp : ∀ {d : Local.Index n} {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
      (x : (E.set d : SSet.{0}) _⦋b⦌),
      ((p.app d).app _ ⟨(Stage.fieldPullbacks D').pull u x.1, hE.pull u x.2⟩).1 =
        (Stage.fieldPullbacks D).pull u ((p.app d).app _ x).1)
    (h₀ : ∀ d, Function.Surjective ((p.app d).app (op ⦋0⦌)))
    (h : ∀ d (l : ℕ) (y : (W.set d : SSet.{0}) _⦋l + 1⦌)
      (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)) (x : Fin (l + 2) → (E.set d : SSet.{0}) _⦋l⦌),
      (∀ j, IsClosed (C j)) →
      (∀ s, (∃ j, s.1 j = 0) → (⋃ j, C j) ∈ nhds s) →
      (∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j, r j ⟨_, hs⟩ = t) →
      (∀ j, ((p.app d).app _ (x j)).1 = ((fieldBord D).obj d).map (SimplexCategory.δ j).op y.1) →
      (∀ j (s : C j), ((p.app d).app _ (classMember hE (x j) (r j s))).1 =
        (Stage.fieldPullbacks D).pull (ContinuousMap.const _ s.1) y.1) →
      (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        classMember hE (x j) (r j ⟨s, hs⟩) = classMember hE (x j') (r j' ⟨s, hs'⟩)) →
      ∃ x' : (E.set d : SSet.{0}) _⦋l + 1⦌, (p.app d).app _ x' = y ∧
        ∀ j, ((fieldBord D').obj d).map (SimplexCategory.δ j).op x'.1 = (x j).1) :
    Local.IsLocal p :=
  Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_app_of_collar_extensions hE hW p hp d (h₀ d) (h d)

end CobordismSingularities.Collar
