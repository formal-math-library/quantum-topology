import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseExcision
import Canon.CobordismSingularities.Structured.Proofs.Descent.EmptyBase
import Canon.CobordismSingularities.Structured.Proofs.Descent.PointCase

/-!
# Descent for a class of families with values over a base

Let `W` be a class of bordisms with fields, kept by trimmings and containing all families without
points, whose values map to the base of a principal bundle over a Hausdorff CW complex.  A map
from the orbits of a diagram and the bundle to `W` which keeps the parts over subsets is local as
soon as it is so at the points onto whose orbits the bundle over a subset retracts and the members
of `W` over subsets glue over two open sets and pass along deformations of the bundle.

## Main results

* `CobordismSingularities.Collar.isLocal_homOfLE_within`: inclusions inside a class.
* `CobordismSingularities.Collar.isLocal_of_base_descent`: descent for a class.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Topology Canon.Bordism
open CobordismLow CobordismSingularities.Descent
open CobordismLow.Opens (fieldBord valueSub)
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

/-- An inclusion of two subdiagrams of a subdiagram is local when it is so in the whole. -/
theorem isLocal_homOfLE_within {N : ℕ} {E : Local.Diagram N} {W : Local.Sub E}
    {a b : Local.Sub W.toDiagram} {A B : Local.Sub E}
    (hab : a ≤ b) {hAB : A ≤ B} (hB : B ≤ W)
    (ha : ∀ {d : Local.Index N} {l : SimplexCategoryᵒᵖ} (z : (W.toDiagram.obj d).obj l),
      a.Mem z ↔ A.Mem z.1)
    (hb : ∀ {d : Local.Index N} {l : SimplexCategoryᵒᵖ} (z : (W.toDiagram.obj d).obj l),
      b.Mem z ↔ B.Mem z.1)
    (hl : Local.IsLocal (Local.Sub.homOfLE hAB)) :
    Local.IsLocal (Local.Sub.homOfLE hab) := by
  let u : a.toDiagram ⟶ A.toDiagram :=
    Local.Sub.lift (a.ι ≫ W.ι) A fun z => (ha _).1 z.2
  let v : b.toDiagram ⟶ B.toDiagram :=
    Local.Sub.lift (b.ι ≫ W.ι) B fun z => (hb _).1 z.2
  have : IsIso u := Local.Sub.isIso_lift _ _ _
    (fun {_ _} p q h => Subtype.ext (Subtype.ext h)) fun z hz =>
      ⟨⟨⟨z, hB z (hAB z hz)⟩, (ha _).2 hz⟩, rfl⟩
  have : IsIso v := Local.Sub.isIso_lift _ _ _
    (fun {_ _} p q h => Subtype.ext (Subtype.ext h)) fun z hz =>
      ⟨⟨⟨z, hB z hz⟩, (hb _).2 hz⟩, rfl⟩
  have e : Local.Sub.homOfLE hab ≫ v = u ≫ Local.Sub.homOfLE hAB := rfl
  refine (Local.isLocal_of_isIso v).of_comp_right ?_
  rw [e]
  exact (Local.isLocal_of_isIso u).comp hl

variable {n d : ℕ} {D : FieldType n} {F : Local.Diagram n}
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index n) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P B : Type} [TopologicalSpace P] [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] {π : C(P, B)}
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
  {W : Local.Sub (fieldBord D)} (hW : Tower.IsTrimClosed W)
  (h₀ : (valueSub D fun _ => False) ≤ W) (base : C(D.Value, B))
  {φ : orbits (d := d) F P ⟶ W.toDiagram}
  (hmaps : ∀ S, Local.Sub.MapsInto φ (orbitsOver F π (extSub S)) (valuesIn base W S))

include h hW h₀ in
/-- **Descent for a class.** A map to a class of families is local when it is local at the points
and the members over subsets glue and pass along deformations. -/
theorem isLocal_of_base_descent
    (hpoint : ∀ (T : Set B) (p₀ : overSet π h.map_smul T)
      (ψ : C(overSet π h.map_smul T, Matrix.orthogonalGroup (Fin d) ℝ))
      (L : C(I × overSet π h.map_smul T, overSet π h.map_smul T)),
      (∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, ψ (g • p) = g * ψ p) → ψ p₀ = 1 →
        (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) p, L (t, g • p) = g • L (t, p)) →
          (∀ p, L (0, p) = p) → (∀ p, L (1, p) = ψ p • p₀) →
            Local.IsLocal (overPoint hmaps (p₀ := p₀.1) p₀.2))
    (hex : ∀ T U V : Set B, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Local.Sub.homOfLE (overBase_cover_le base W U V T)))
    (hdeform : ∀ (A V : Set B) (hAV : A ⊆ V) (L : I × {p : P // π p ∈ V} → P), Continuous L →
      (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
        L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) →
      (∀ q, π (L q) ∈ V) → (∀ p, L (0, p) = p.1) → (∀ p, π (L (1, p)) ∈ A) →
      (∀ q, π q.2.1 ∈ A → π (L q) ∈ A) →
      Local.IsLocal (Local.Sub.homOfLE (overBase_mono base W hAV))) :
    Local.IsLocal φ := by
  have hmem : ∀ (S : Set B) {i : Local.Index n} {l : SimplexCategoryᵒᵖ}
      (z : (W.toDiagram.obj i).obj l),
      (valuesIn base W S).Mem z ↔ (overBase base W S).Mem z.1 := fun S {_ _} z =>
    ⟨fun hz => ⟨z.2, hz⟩, fun hz => hz.2⟩
  have hle : ∀ S, overBase base W S ≤ W := fun S _ _ _ hz => hz.1
  refine isLocal_of_descent hmaps (valuesIn_mono base W) (inter_valuesIn_le base W) h ?_ ?_ ?_ ?_
    (isLocal_iUnion_valuesIn base hW)
  · exact isLocal_valuesIn_empty base h₀ _ fun i l =>
      ⟨fun ⟨_, _, _, _, hu⟩ => hu (ExtSimplex.vertex 0)⟩
  · exact fun T hT hsec => Descent.isLocal_overMap_of_contractible hmaps h hT hsec (hpoint T)
  · exact fun T U V hU hV hT => isLocal_homOfLE_within _
      (hAB := overBase_cover_le base W U V T) (hle T)
      (fun z => or_congr (hmem _ z) (hmem _ z)) (hmem T) (hex T U V hU hV hT)
  · exact fun A V hAV L hLc hL hV hL₀ hL₁ hA => isLocal_homOfLE_within _ (hle V)
      (hmem A) (hmem V) (hdeform A V hAV L hLc hL hV hL₀ hL₁ hA)

end CobordismSingularities.Collar
