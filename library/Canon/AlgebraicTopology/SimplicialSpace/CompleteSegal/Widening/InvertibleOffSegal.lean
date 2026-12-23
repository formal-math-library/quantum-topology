import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Mathlib.Tactic.FinCases

namespace InvertibleOffSegal

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology

/-- Pointwise `rfl` for points of a subtype of maps out of `Fin n`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
macro "sub_fin_rfl" : tactic =>
  `(tactic| (apply Subtype.ext; apply funext; intro i; fin_cases i <;> rfl))

/-- The maps `Fin (n + 1) → Fin 3` that take at most two values.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
abbrev TwoColour (n : ℕ) : Type :=
  {v : Fin (n + 1) → Fin 3 // ∃ a b : Fin 3, ∀ i, v i = a ∨ v i = b}

/-- The discrete simplicial space of two-coloured simplices: restriction along `[m] → [n]`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
abbrev twoColour : SimplicialObject TopCat.{0} :=
  ({ obj := fun n => TwoColour n.unop.len
     map := fun f => TypeCat.ofHom fun v => ⟨v.1 ∘ f.unop.toOrderHom, by
       obtain ⟨a, b, h⟩ := v.2
       exact ⟨a, b, fun i => h _⟩⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete

/-- The vertex `a`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
def vtx (a : Fin 3) : twoColour _⦋0⦌ :=
  (⟨![a], a, a, fun i => Or.inl (by fin_cases i; rfl)⟩ : TwoColour 0)

/-- The edge `a → b`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
def edge (a b : Fin 3) : twoColour _⦋1⦌ :=
  (⟨![a, b], a, b, fun i => by fin_cases i <;> simp⟩ : TwoColour 1)

/-- The 2-simplex `a → b → a`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
def back (a b : Fin 3) : twoColour _⦋2⦌ :=
  (⟨![a, b, a], a, b, fun i => by fin_cases i <;> simp⟩ : TwoColour 2)

/-- Points joined in `A` have equal images under a continuous map to a discrete space.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem eq_of_mk_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {a a' : A} (h : ZerothHomotopy.mk a = ZerothHomotopy.mk a') (g : A → B) (hg : Continuous g) :
    g a = g a' := by
  obtain ⟨γ⟩ := (Quotient.exact h : Joined a a').map hg
  simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
    (x := 0) (y := 1)

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- Every 2-simplex `s` witnesses `[d₀ s] ∘ [d₂ s] = [d₁ s]` in the sense of `Composes`.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem composes_of_faces (X : SimplicialObject TopCat.{0}) (s : X _⦋2⦌) {x y z : X _⦋0⦌}
    {a : ZerothHomotopy (X.MappingSpace x y)} {b : ZerothHomotopy (X.MappingSpace y z)}
    {c : ZerothHomotopy (X.MappingSpace x z)} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₁, rfl⟩ := ha
  obtain ⟨h₂, rfl⟩ := hb
  obtain ⟨h₃, rfl⟩ := hc
  exact ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₁⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₃⟩, rfl, rfl, rfl,
    fun _ => ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₃).symm,
      (congrArg Prod.snd h₁).trans (congrArg Prod.fst h₂).symm,
      (congrArg Prod.snd h₂).trans (congrArg Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

/-- The declaration at the instance: in `twoColour` the edge `0 → 1` is invertible (it is no
identity, by the form of `edge`; that is not proved here);
its inverse is `1 → 0`, and the 2-simplices `(0, 1, 0)`, `(1, 0, 1)` witness the composites.
See more: Lurie, On the classification of topological field theories, Definition 2.1.20.
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem isInvertible_twoColour : twoColour.IsInvertible (edge 0 1) := by
  have hf : (twoColour.δ 1 (edge 0 1), twoColour.δ 0 (edge 0 1)) = (vtx 0, vtx 1) :=
    Prod.ext (by sub_fin_rfl) (by sub_fin_rfl)
  have hg : (twoColour.δ 1 (edge 1 0), twoColour.δ 0 (edge 1 0)) = (vtx 1, vtx 0) :=
    Prod.ext (by sub_fin_rfl) (by sub_fin_rfl)
  have hx : (twoColour.δ 1 (twoColour.σ 0 (vtx 0)), twoColour.δ 0 (twoColour.σ 0 (vtx 0))) =
      (vtx 0, vtx 0) :=
    Prod.ext (by sub_fin_rfl) (by sub_fin_rfl)
  have hy : (twoColour.δ 1 (twoColour.σ 0 (vtx 1)), twoColour.δ 0 (twoColour.σ 0 (vtx 1))) =
      (vtx 1, vtx 1) :=
    Prod.ext (by sub_fin_rfl) (by sub_fin_rfl)
  refine ⟨vtx 0, vtx 1, cls _ _ hf, cls _ _ hg, cls _ _ hx, cls _ _ hy, ⟨hf, rfl⟩, ⟨hx, rfl⟩,
    ⟨hy, rfl⟩, composes_of_faces _ (back 0 1) ?_ ?_ ?_, composes_of_faces _ (back 1 0) ?_ ?_ ?_⟩
  · rw [show twoColour.δ 2 (back 0 1) = edge 0 1 by sub_fin_rfl]; exact ⟨hf, rfl⟩
  · rw [show twoColour.δ 0 (back 0 1) = edge 1 0 by sub_fin_rfl]; exact ⟨hg, rfl⟩
  · rw [show twoColour.δ 1 (back 0 1) = twoColour.σ 0 (vtx 0) by sub_fin_rfl]; exact ⟨hx, rfl⟩
  · rw [show twoColour.δ 2 (back 1 0) = edge 1 0 by sub_fin_rfl]; exact ⟨hg, rfl⟩
  · rw [show twoColour.δ 0 (back 1 0) = edge 0 1 by sub_fin_rfl]; exact ⟨hf, rfl⟩
  · rw [show twoColour.δ 1 (back 1 0) = twoColour.σ 0 (vtx 1) by sub_fin_rfl]; exact ⟨hy, rfl⟩

/-- The test spaces `ℝⁿ` of the Delta-generated topology.

Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
abbrev D : ℕ → Type := fun n => Fin n → ℝ

/-- The assumption that the print bears and the declaration drops fails at the instance:
`twoColour` is not a Segal space. The spine `0 → 1 → 2` is a point of `X₁ ×ʰ_{X₀} X₁` whose
path component meets no image of `X₂ → X₁ ×ʰ_{X₀} X₁`: a 2-simplex with that spine would be
`(0, 1, 2)`, which takes three values.
See more: Lurie, On the classification of topological field theories, Definition 2.1.20.
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem not_isSegalSpace_twoColour : ¬ twoColour.IsSegalSpace := by
  intro h
  have : ∀ n, DiscreteTopology (twoColour.obj n) := fun _ => ⟨rfl⟩
  have hw := h 1
  unfold DeltaGenerated.weakHomotopyEquivalences at hw
  let e : {e : (Fin (1 + 1) → twoColour _⦋1⦌) × (Fin 1 → C(I, twoColour _⦋0⦌)) //
      ∀ i : Fin 1, e.2 i 0 = twoColour.δ 0 (e.1 i.castSucc) ∧
        e.2 i 1 = twoColour.δ 1 (e.1 i.succ)} :=
    ⟨(![edge 0 1, edge 1 2], fun _ => ContinuousMap.const I (vtx 1)), fun i => by
      fin_cases i
      exact ⟨by sub_fin_rfl, by sub_fin_rfl⟩⟩
  obtain ⟨c, hc⟩ := hw.1.2 (ZerothHomotopy.mk ((WithGeneratedByTopology.equiv (X := D)).symm e))
  induction c with
  | mk w =>
  let s : twoColour _⦋2⦌ := WithGeneratedByTopology.equiv (X := D) w
  have key : (twoColour.homotopySegalMap 1 s).1.1 = e.1.1 :=
    eq_of_mk_eq hc (fun z => (WithGeneratedByTopology.equiv (X := D) z).1.1)
      (continuous_fst.comp (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv (X := D))))
  have h₀ : (s : TwoColour 2).1 0 = 0 :=
    congrArg (fun z => ((z 0 : TwoColour 1).1 0)) key
  have h₁ : (s : TwoColour 2).1 1 = 1 :=
    congrArg (fun z => ((z 1 : TwoColour 1).1 0)) key
  have h₂ : (s : TwoColour 2).1 2 = 2 :=
    congrArg (fun z => ((z 1 : TwoColour 1).1 1)) key
  obtain ⟨a, b, hab⟩ := (s : TwoColour 2).2
  have k₀ := hab 0
  have k₁ := hab 1
  have k₂ := hab 2
  rw [h₀] at k₀
  rw [h₁] at k₁
  rw [h₂] at k₂
  revert k₀ k₁ k₂
  fin_cases a <;> fin_cases b <;> decide

end InvertibleOffSegal
