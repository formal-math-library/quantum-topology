import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.Checks.PointedMorita.Pointings
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase

/-!
# Algebras on open subsets have one pointing

The empty family of open subsets is initial among all finite families.  So a map from the operad
of open subsets of a space to a symmetric monoidal infinity-category lifts to its pointed objects:
the value on an open subset is pointed by the inclusion of the empty set.

## Main results

* `InfinityCat.IsPointedObjects.exists_lift_of_vertex`,
  `InfinityCat.IsPointedObjects.exists_lift_of_isInitial`
* `InfinityCat.IsPointedObjects.isOperadMap_of_comp`,
  `InfinityCat.IsPointedObjects.exists_isOperadMap_lift`
* `InfinityCat.IsPointedObjects.isInvertibleEdge_of_app`
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits FactorizationHomology

namespace InfinityCat

/-- The empty family of open subsets is initial. -/
def openFamInitial (X : Type u) [TopologicalSpace X] :
    IsInitial (⟨0, Fin.elim0⟩ : OpenFam X) :=
  IsInitial.ofUniqueHom (fun _ => ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩)
    fun _ _ => Subtype.ext (funext fun a => a.elim0)

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- A map to a symmetric monoidal infinity-category from the nerve of a category with an initial
object lifts to the pointed objects as soon as its value at the initial object has a pointing. -/
theorem IsPointedObjects.exists_lift_of_vertex (h : IsPointedObjects q q' U) {D : Type u}
    [Category.{0} D] {x₀ : D} (h₀ : IsInitial x₀) (A : nerve D ⟶ V) {o : V' _⦋0⦌}
    (ho : U.app _ o = A.app (op ⦋0⦌) (nerveEquiv.symm x₀)) :
    ∃ A' : nerve D ⟶ V', A' ≫ U = A ∧ A'.app (op ⦋0⦌) (nerveEquiv.symm x₀) = o ∧
      ∀ e, IsCoCartesianEdge q (A.app _ e) → IsCoCartesianEdge q' (A'.app _ e) := by
  have sq := IsPullback.of_hasPullback U A
  obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback sq o (nerveEquiv.symm x₀) ho
  obtain ⟨σ, hσ, hσ₀, -⟩ := (IsCoCartesianFibration.of_isPullback sq h.2.2.1
    ).exists_section_app_eq_of_isInitial h₀ hx₂
  have e₁ : (σ ≫ pullback.fst U A) ≫ U = A := by
    rw [Category.assoc, sq.w, ← Category.assoc, hσ, Category.id_comp]
  refine ⟨σ ≫ pullback.fst U A, e₁, (congrArg ((pullback.fst U A).app _) hσ₀).trans hx₁,
    fun e he => ?_⟩
  have h' := (h.2.2.2.1 ((σ ≫ pullback.fst U A).app _ e)).comp_of_app (q := q)
    ((congrArg (fun φ => IsCoCartesianEdge q (φ.app (op ⦋1⦌) e)) e₁).mpr he)
  exact (congrArg (fun φ => IsCoCartesianEdge φ _) h.2.1.1).mp h'

/-- A map to a symmetric monoidal infinity-category from the nerve of a category with an initial
object, which goes to the empty tensor product, lifts to the pointed objects. -/
theorem IsPointedObjects.exists_lift_of_isInitial (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {D : Type u} [Category.{0} D] {x₀ : D} (h₀ : IsInitial x₀)
    (A : nerve D ⟶ V)
    (hA : q.app _ (A.app (op ⦋0⦌) (nerveEquiv.symm x₀)) = NFin.pt 0) :
    ∃ A' : nerve D ⟶ V', A' ≫ U = A ∧
      ∀ e, IsCoCartesianEdge q (A.app _ e) → IsCoCartesianEdge q' (A'.app _ e) := by
  obtain ⟨o, ho⟩ := h.exists_app_eq_of_zero hq hA
  obtain ⟨A', h₁, -, h₂⟩ := h.exists_lift_of_vertex h₀ A ho
  exact ⟨A', h₁, h₂⟩

/-- A map to pointed objects is a map of operads if it is one without the pointings. -/
theorem IsPointedObjects.isOperadMap_of_comp (h : IsPointedObjects q q' U) {O : SSet.{u}}
    {p : O ⟶ NFin.{u}} {A : O ⟶ V'} (hA : IsOperadMap p q (A ≫ U)) : IsOperadMap p q' A := by
  have e : A ≫ q' = (A ≫ U) ≫ q := by rw [Category.assoc, h.2.1.1]
  refine ⟨e.trans hA.1, fun x hx => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun φ => NFin.IsInertEdge (φ.app (op ⦋1⦌) x)) e).mpr (hA.2 x hx).1
  · exact (congrArg (fun φ => IsCoCartesianEdge φ (A.app _ x)) h.2.1.1).mp
      ((h.2.2.2.1 (A.app _ x)).comp_of_app (q := q) (hA.2 x hx).2)

/-- **Algebras on open subsets have a pointing**: a map from the operad of open subsets of a space
to a symmetric monoidal infinity-category lifts to the pointed objects. -/
theorem IsPointedObjects.exists_isOperadMap_lift (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {X : Type u} [TopologicalSpace X] {A : nerve (OpenFam X) ⟶ V}
    (hA : IsOperadMap (OpenFam.proj X) q A) :
    ∃ A' : nerve (OpenFam X) ⟶ V', IsOperadMap (OpenFam.proj X) q' A' ∧ A' ≫ U = A ∧
      ∀ e, IsCoCartesianEdge q (A.app _ e) → IsCoCartesianEdge q' (A'.app _ e) := by
  obtain ⟨A', h₁, h₂⟩ := h.exists_lift_of_isInitial hq (openFamInitial X) A
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hA.1 _) _).trans rfl)
  exact ⟨A', h.isOperadMap_of_comp (h₁.symm ▸ hA), h₁, h₂⟩

/-- A morphism of pointed objects is an equivalence if it is one without the pointings. -/
theorem IsPointedObjects.isInvertibleEdge_of_app (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {e : V' _⦋1⦌} (he : V.IsInvertibleEdge (U.app _ e)) :
    V'.IsInvertibleEdge e := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  exact IsCoCartesianEdge.isInvertibleEdge_of_base h.2.2.1.1 (Edge.mk' e) (h.2.2.2.1 e) he

end InfinityCat
