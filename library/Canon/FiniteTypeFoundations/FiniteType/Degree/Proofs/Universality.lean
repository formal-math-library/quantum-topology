/-
Brackets of disjoint Y-graphs and quotients read by a linear map.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs
import Canon.Lemmas.Manifold3.YBracketExists

/-!
# Brackets of Y-graphs and graded quotients

The lowest terms of the LMO invariant read the graded quotients of the Y-filtration.  To invert the
surgery map by this reading one needs that disjoint Y-graphs have a bracket, and that a linear map
with the right kernel and image identifies a quotient.

## Main results

* `FiniteTypeFoundations.exists_isSurgeryBracket`: disjoint Y-graphs have a bracket.
* `FiniteTypeFoundations.exists_quotient_linearEquiv`: a quotient read by a linear map.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord
open scoped Manifold ContDiff

variable {g f : ℕ}

/-- Disjoint Y-graphs in a member of a class have a surgery bracket. -/
theorem exists_isSurgeryBracket {M₀ : LagrangianClass g f} (c : yGraphClass M₀)
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) (P : Cobordism.InteriorPiece M) {k : ℕ}
    (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (hY : ∀ i, (G i).IsYGraph)
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier) :
    ∃ x : yFiltration M₀ k, IsSurgeryBracket M₀ P G x.1 := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, κ, hκ, hU, -⟩ := Clasper.GraphClasper.exists_isSurgeryTube_disjoint G hd
  have h : ∀ p : Finset (Fin k), ∃ (R : Cobordism g f) (d : yGraphClass M₀),
      Quot.mk _ R = d.1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) R := by
    intro p
    obtain ⟨d, ⟨R, hR, hR'⟩, -⟩ := existsUnique_yGraphClass_isSurgeryAlong c hM P
      (k := p.card) (G := fun a => G (p.equivFin.symm a)) (U := fun a => U (p.equivFin.symm a))
      (κ := fun a => κ (p.equivFin.symm a)) (fun a => ⟨hY _, hκ _⟩)
      fun a b hab => hU fun e => hab (p.equivFin.symm.injective (Subtype.ext e))
    refine ⟨R, d, hR, ?_⟩
    let e := (Equiv.sigmaCongrLeft (β := fun i : p => Fin (G i).numEdges × Bool) p.equivFin.symm)
    have h' : IsSurgeryRelBoundary
        (fun x : (Σ a : Fin p.card, Fin (G (p.equivFin.symm a)).numEdges × Bool) =>
          P.map ∘ κ (e x).1 (e x).2) M.param R.param := hR'
    have hk : (fun x : (Σ i : p, Fin (G i).numEdges × Bool) =>
        P.map ∘ κ (e (e.symm x)).1 (e (e.symm x)).2) = fun x => P.map ∘ κ x.1 x.2 :=
      funext fun x => congrArg (fun y : (Σ i : p, Fin (G i).numEdges × Bool) =>
        P.map ∘ κ y.1 y.2) (e.apply_symm_apply x)
    have h'' : IsSurgeryRelBoundary (fun x : (Σ i : p, Fin (G i).numEdges × Bool) =>
        P.map ∘ κ (e (e.symm x)).1 (e (e.symm x)).2) M.param R.param := h'.reindex e.symm
    rw [hk] at h''
    exact h''
  choose R W hR using h
  have hx : IsSurgeryBracket M₀ P G
      (∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1) :=
    ⟨U, κ, R, W, fun i => ⟨hY i, hκ i⟩, hU, hR, rfl⟩
  refine ⟨⟨_, ?_⟩, hx⟩
  cases k with
  | zero => exact Submodule.mem_top
  | succ k => exact Submodule.subset_span ⟨c, M, hM, P, G, hx⟩

/-- A diagram without struts with `i` vertices is a series without struts of internal degree
`i`. -/
theorem ofDiagram_mem_strutless {i l : ℕ} {D : Diagram (Fin i) (Fin l)}
    {col : Fin l → Fin g ⊕ Fin f} (h : DiagramSpace.IsSubstantial Set.univ D col) :
    JacobiSeries.ofDiagram ℚ D col ∈ strutless g f i := by
  classical
  refine ⟨JacobiSeries.ofDiagram ℚ D col, GradedCompletion.ext fun d => ?_⟩
  simp only [JacobiSeries.yPart, JacobiSeries.iDegreePart, LinearMap.comp_apply,
    GradedCompletion.component_mapL, JacobiSeries.ofDiagram,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [DiagramSpace.keep_of, if_pos (Nat.card_fin i), DiagramSpace.keep_of, if_pos h]
  · simp

/-- A linear map with the kernel `q` on the submodule `p` and the image `W` identifies the
quotient with `W`. -/
theorem exists_quotient_linearEquiv {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (p q : Submodule R A) (L : A →ₗ[R] B) (W : Submodule R B)
    (hker : ∀ x ∈ p, L x = 0 ↔ x ∈ q) (himage : p.map L = W) :
    ∃ e : (p ⧸ q.submoduleOf p) ≃ₗ[R] W, ∀ x : p, (e (Submodule.Quotient.mk x)).1 = L x.1 := by
  let T : p →ₗ[R] W :=
    (L.domRestrict p).codRestrict W fun x => himage ▸ Submodule.mem_map_of_mem x.2
  have hT : LinearMap.ker T = q.submoduleOf p := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      ← hker x x.2, Subtype.ext_iff]
    rfl
  have hsurj : Function.Surjective T := fun d => by
    obtain ⟨x, hx, hxd⟩ := Submodule.mem_map.mp (himage.ge d.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hxd⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hT.symm).trans (T.quotKerEquivOfSurjective hsurj),
    fun x => rfl⟩

end FiniteTypeFoundations

end
