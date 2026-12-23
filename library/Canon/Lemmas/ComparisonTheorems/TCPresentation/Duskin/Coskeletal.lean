/-
Extension of maps from boundaries of simplices to the Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The Duskin nerve is coskeletal

* `ComparisonTheorems.TCPresentation.hom_ext_of_boundary`: simplices of dimension at least three are
  determined by their boundaries.
* `ComparisonTheorems.TCPresentation.exists_boundary_extension`: boundaries of dimension at least four
  extend.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ}

/-- A boundary contains the simplices of smaller dimension. -/
theorem mem_boundary {m : ℕ} (hm : m < n) (s : (Δ[n] : SSet.{u}) _⦋m⦌) :
    s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
  rw [boundary_obj_eq_univ m n hm]
  trivial

/-- Diagrams on a simplex of dimension at least three that agree on the boundary are equal. -/
theorem ext_of_boundary (hn : 3 ≤ n) {X Y : Diagram (Δ[n] : SSet.{u}) B}
    (h : X.comap ∂Δ[n].ι = Y.comap ∂Δ[n].ι) : X = Y := by
  let P : (Δ[n] : SSet.{u}) _⦋0⦌ → (∂Δ[n] : SSet.{u}) _⦋0⦌ := fun x =>
    ⟨x, mem_boundary (by omega) x⟩
  let E : ∀ {x y : (Δ[n] : SSet.{u}) _⦋0⦌}, Edge x y → Edge (P x) (P y) := fun e =>
    .mk (⟨e.edge, mem_boundary (by omega) _⟩ : (∂Δ[n] : SSet.{u}) _⦋1⦌) (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  let T : ∀ {x y z : (Δ[n] : SSet.{u}) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z},
      Edge.CompStruct e f g → Edge.CompStruct (E e) (E f) (E g) := fun t =>
    .mk (⟨t.simplex, mem_boundary (by omega) _⟩ : (∂Δ[n] : SSet.{u}) _⦋2⦌) (Subtype.ext t.d₂)
      (Subtype.ext t.d₀) (Subtype.ext t.d₁)
  have h₁ : ∀ {V W : Diagram (∂Δ[n] : SSet.{u}) B}, V = W → ∀ {a b} (e : Edge a b),
      V.map e ≍ W.map e := by
    rintro V W rfl a b e
    rfl
  have h₂ : ∀ {V W : Diagram (∂Δ[n] : SSet.{u}) B}, V = W → ∀ {a b c} {e : Edge a b} {f : Edge b c}
      {g : Edge a c} (t : Edge.CompStruct e f g), V.comp t ≍ W.comp t := by
    rintro V W rfl a b c e f g t
    rfl
  exact Diagram.ext_heq (fun x => congrArg (fun V => Diagram.obj V (P x)) h)
    (fun e => h₁ h (E e)) fun t => h₂ h (T t)

/-- Simplices of the Duskin nerve of dimension at least three with the same boundary are equal. -/
theorem hom_ext_of_boundary (hn : 3 ≤ n) {φ ψ : Δ[n] ⟶ duskinNerve B}
    (h : ∂Δ[n].ι ≫ φ = ∂Δ[n].ι ≫ ψ) : φ = ψ := by
  obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective φ
  obtain ⟨Y, rfl⟩ := Diagram.homEquiv.surjective ψ
  refine congrArg _ (ext_of_boundary hn (Diagram.homEquiv.injective ?_))
  exact (toHom_comap _ X).trans (h.trans (toHom_comap _ Y).symm)

/-- A map from the boundary of a simplex of dimension at least four to the Duskin nerve extends to
the simplex. -/
theorem exists_boundary_extension (hn : 4 ≤ n) (φ : (∂Δ[n] : SSet.{max v w w'}) ⟶ duskinNerve B) :
    ∃ ψ : Δ[n] ⟶ duskinNerve B, ∂Δ[n].ι ≫ ψ = φ := by
  obtain ⟨V, rfl⟩ := Diagram.homEquiv.surjective φ
  have hA : ContainsEdges (∂Δ[n] : (Δ[n] : SSet.{max v w w'}).Subcomplex) :=
    mem_boundary (by omega)
  refine ⟨_, (toHom_comap _ _).symm.trans (congrArg Diagram.toHom (comap_extensionData hA V
    (fun h h' => V.comp (subTriangle hA h h' (mem_boundary (by omega) _))) (fun _ _ _ => rfl)
    fun _ _ _ _ _ _ hs => absurd (mem_boundary (by omega) _) hs))⟩

end ComparisonTheorems.TCPresentation
