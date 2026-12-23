/-
Extension of diagrams from horns of dimension two.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Horns of dimension two in the Duskin nerve

* `ComparisonTheorems.TCPresentation.ext_of_degenerate`: diagrams on a simplicial set without
  nondegenerate triangles are determined by their 1-cells.
* `ComparisonTheorems.TCPresentation.comap_two`: a 2-cell extends a horn of dimension two if its sides are
  the edges of the horn.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

/-- Diagrams on a simplicial set without nondegenerate triangles are determined by their
1-cells. -/
theorem ext_of_degenerate {K : SSet.{u}}
    (hK : ∀ s : K _⦋2⦌, ∃ e : K _⦋1⦌, s = K.σ 0 e ∨ s = K.σ 1 e) {X Y : Diagram K B}
    (h : ∀ x, X.obj x = Y.obj x) (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.map e ≍ Y.map e) :
    X = Y := by
  refine Diagram.ext_heq h h' fun {x y z e f g} t => ?_
  obtain ⟨s, hs | hs⟩ := hK t.simplex
  · have hf : f.edge = s := t.d₀.symm.trans ((congrArg (K.δ 0) hs).trans
      (K.δ_comp_σ_self_apply (i := 0) s))
    have hg : g.edge = s := t.d₁.symm.trans ((congrArg (K.δ 1) hs).trans
      (K.δ_comp_σ_succ_apply (i := 0) s))
    obtain rfl : y = x := src_eq_of_edge_eq (hf.trans hg.symm)
    obtain rfl : f = g := Edge.ext (hf.trans hg.symm)
    obtain rfl : e = .id y := Edge.ext (t.d₂.symm.trans ((congrArg (K.δ 2) (hs.trans
      (congrArg (K.σ 0) hf.symm))).trans (Edge.CompStruct.idComp f).d₂))
    have ht : t.simplex = K.σ 0 f.edge := hs.trans (congrArg (K.σ 0) hf.symm)
    exact heq_of_eq_leftUnitor (h _) (h _) (h' _) (h' _)
      (X.comp_of_eq_idComp t rfl ht (by rw [X.map_id]))
      (Y.comp_of_eq_idComp t rfl ht (by rw [Y.map_id]))
  · have he : e.edge = s := t.d₂.symm.trans ((congrArg (K.δ 2) hs).trans
      (K.δ_comp_σ_succ_apply (i := 1) s))
    have hg : g.edge = s := t.d₁.symm.trans ((congrArg (K.δ 1) hs).trans
      (K.δ_comp_σ_self_apply (i := 1) s))
    obtain rfl : y = z := tgt_eq_of_edge_eq (he.trans hg.symm)
    obtain rfl : e = g := Edge.ext (he.trans hg.symm)
    obtain rfl : f = .id y := Edge.ext (t.d₀.symm.trans ((congrArg (K.δ 0) (hs.trans
      (congrArg (K.σ 1) he.symm))).trans (Edge.CompStruct.compId e).d₀))
    have ht : t.simplex = K.σ 1 e.edge := hs.trans (congrArg (K.σ 1) he.symm)
    exact heq_of_eq_rightUnitor (h _) (h _) (h' _) (h' _)
      (X.comp_of_eq_compId t rfl ht (by rw [X.map_id]))
      (Y.comp_of_eq_compId t rfl ht (by rw [Y.map_id]))

variable {q : Fin 3}

/-- A horn of dimension two. -/
abbrev Horn₂ (q : Fin 3) : SSet.{u} :=
  (Λ[2, q] : (Δ[2] : SSet.{u}).Subcomplex)

/-- A vertex of a horn of dimension two. -/
def hornPt (i : Fin 3) : (Horn₂.{u} q) _⦋0⦌ :=
  ⟨obj₀Equiv.symm i, by rw [horn_obj_zero]; trivial⟩

/-- The triangles of a horn of dimension two are degenerate. -/
theorem exists_eq_σ_of_horn_two (s : (Horn₂.{u} q) _⦋2⦌) :
    ∃ e, s = (Horn₂ q).σ 0 e ∨ s = (Horn₂ q).σ 1 e := by
  obtain ⟨a, -, ha⟩ := (mem_horn_iff_notMem_range s.1 q).1 s.2
  have h₀₁ : s.1 0 ≤ s.1 1 := monotone_apply s.1 (by decide)
  have h₁₂ : s.1 1 ≤ s.1 2 := monotone_apply s.1 (by decide)
  have : s.1 0 = s.1 1 ∨ s.1 1 = s.1 2 := by
    have e₀ : s.1 0 ≠ a := fun h => ha ⟨0, h⟩
    have e₁ : s.1 1 ≠ a := fun h => ha ⟨1, h⟩
    have e₂ : s.1 2 ≠ a := fun h => ha ⟨2, h⟩
    omega
  rcases this with h | h
  · refine ⟨(Horn₂ q).δ 0 s, Or.inl (Subtype.ext (stdSimplex.ext _ _ fun b => ?_))⟩
    fin_cases b
    · exact h
    · rfl
    · rfl
  · refine ⟨(Horn₂ q).δ 2 s, Or.inr (Subtype.ext (stdSimplex.ext _ _ fun b => ?_))⟩
    fin_cases b
    · rfl
    · rfl
    · exact h.symm

variable (V : Diagram (Horn₂.{u} q) B)
  {f : V.obj (hornPt 0) ⟶ V.obj (hornPt 1)} {g : V.obj (hornPt 1) ⟶ V.obj (hornPt 2)}
  {h : V.obj (hornPt 0) ⟶ V.obj (hornPt 2)}

/-- A 2-cell extends a diagram on a horn of dimension two if its sides are the 1-cells on the edges
of the horn. -/
theorem comap_two (θ : f ≫ g ≅ h) (hf : ∀ e : Edge (hornPt 0) (hornPt 1), V.map e = f)
    (hg : ∀ e : Edge (hornPt 1) (hornPt 2), V.map e = g)
    (hh : ∀ e : Edge (hornPt 0) (hornPt 2), V.map e = h) :
    (SimplexData.two (X := fun i => V.obj (hornPt i)) θ).toDiagram.comap (Λ[2, q]).ι = V := by
  have pt : ∀ x : (Horn₂.{u} q) _⦋0⦌, hornPt (x.1 0) = x :=
    fun x => Subtype.ext (obj₀Equiv.symm_apply_apply x.1)
  refine ext_of_degenerate exists_eq_σ_of_horn_two (fun x => congrArg V.obj (pt x)) ?_
  intro x y e
  obtain ⟨i, rfl⟩ : ∃ i, hornPt i = x := ⟨_, pt x⟩
  obtain ⟨j, rfl⟩ : ∃ j, hornPt j = y := ⟨_, pt y⟩
  have hij : i ≤ j := le_of_edge (e.map (Λ[2, q]).ι)
  change SimplexData.twoMap (X := fun i => V.obj (hornPt i)) f g h hij ≍ V.map e
  have hid : ∀ i (e : Edge (hornPt.{u} (q := q) i) (hornPt i)), V.map e = 𝟙 _ := fun i e => by
    have : e = .id _ := Edge.ext (Subtype.ext ((stdEdge_edge (e.map (Λ[2, q]).ι)).symm.trans
      (congrArg Edge.edge (stdEdge_refl i))))
    rw [this, V.map_id]
  fin_cases i <;> fin_cases j
  · exact heq_of_eq (hid _ e).symm
  · exact heq_of_eq (hf e).symm
  · exact heq_of_eq (hh e).symm
  · exact absurd hij (by decide)
  · exact heq_of_eq (hid _ e).symm
  · exact heq_of_eq (hg e).symm
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact heq_of_eq (hid _ e).symm

end ComparisonTheorems.TCPresentation
