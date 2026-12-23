import Canon.Lemmas.DerivedGeometry.QCohFibration.FamilyLocalization
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# CoCartesian sections over a category with an initial object

A coCartesian fibration over a category with an initial object has coCartesian sections.  So sheaves
on the prestacks of a functor on a category with a terminal object are the values of functors that
keep all pullbacks and tensor products and depend on the objects and lengths alone.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_section_of_isInitial`
* `DerivedGeometry.QCohFibration.exists_section`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A coCartesian fibration over a category with an initial object has a section with coCartesian
edges if there is an object over the initial one. -/
theorem IsCoCartesianFibration.exists_section_of_isInitial {J : Type u} [Category.{v} J]
    {X : SSet.{max u v}} {p : X ⟶ nerve J} (hp : IsCoCartesianFibration p) {i : J}
    (hi : Limits.IsInitial i) {x : X _⦋0⦌} (hx : p.app _ x = nerveEquiv.symm i) :
    ∃ s : nerve J ⟶ X, s ≫ p = 𝟙 _ ∧
      ∀ e : (nerve J) _⦋1⦌, IsCoCartesianEdge p (s.app _ e) := by
  let α : (Functor.const J).obj i ⟶ 𝟭 J := { app := hi.to }
  obtain ⟨G, hG, h₀, hc⟩ := hp.exists_coCartesian_homotopy (SSet.const x : nerve J ⟶ X)
    (nerveHomotopy α)
    ((ι₀_nerveHomotopy α).trans ((nerveMap_const i).trans
      ((congrArg SSet.const hx.symm).trans (SSet.const_comp x p).symm)))
  refine ⟨ι₁ ≫ G, ?_, fun e => isCoCartesianEdge_app_end hp.1 G e ?_ hc⟩
  · rw [Category.assoc, hG, ι₁_nerveHomotopy]
    rfl
  · rw [h₀]
    exact (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge p (X.map r.op x))
      (Subsingleton.elim _ _)).mpr (isCoCartesianEdge_σ hp.1 x)

end InfinityCat

namespace DerivedGeometry.QCohFibration

open InfinityCat Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]

/-- If `C` has a terminal object, the family of the categories `QCoh (G c)` has a section with
coCartesian edges. -/
theorem exists_section (G : C ⥤ Prestack k) {c : C} (hc : Limits.IsTerminal c) :
    ∃ s : nerve (Cᵒᵖ × FinPtd.{u + 1}) ⟶ total G, s ≫ proj G ≫ toPairs C = 𝟙 _ ∧
      ∀ e, IsCoCartesianEdge (proj G ≫ toPairs C) (s.app (op ⦋1⦌) e) := by
  have hp : IsCoCartesianFibration (proj G ≫ toPairs C) :=
    (isCoCartesianFibration_proj G).of_isPullback (t := 𝟙 _) (g := inv (toPairs C))
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
  let i : Cᵒᵖ × FinPtd.{u + 1} := (op c, FinPtd.of 0)
  have hi : Limits.IsInitial i := Limits.IsInitial.ofUniqueHom
    (fun j => ((hc.from j.1.unop).op, fun x => x.elim0)) fun j f => Prod.ext
      (Quiver.Hom.unop_inj (hc.hom_ext _ _)) (funext fun x => x.elim0)
  let x₁ := (inclusion G c).app (op ⦋0⦌) (structureSheaf (G.obj c)).1
  let f : (op c, FinPtd.of.{u + 1} 1) ⟶ i := (𝟙 _, fun _ => none)
  obtain ⟨e, -, he, -⟩ := hp.2 x₁ (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl)
  exact hp.exists_section_of_isInitial hi (x := (total G).δ 0 e)
    ((δ_naturality_apply (proj G ≫ toPairs C) 0 e).trans
      ((congrArg ((nerve (Cᵒᵖ × FinPtd.{u + 1})).δ 0) he).trans (ComposableArrows.ext₀ rfl)))

end DerivedGeometry.QCohFibration
