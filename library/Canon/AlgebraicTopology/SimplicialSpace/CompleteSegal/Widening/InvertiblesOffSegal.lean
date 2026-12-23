import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Mathlib.Tactic.FinCases

namespace InvertiblesOffSegal

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology

/-- Pointwise `rfl` for points of a subtype of maps out of `Fin n`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
macro "colour_ext_rfl" : tactic =>
  `(tactic| (apply Subtype.ext; apply funext; intro i; fin_cases i <;> rfl))

/-- The maps `Fin (n + 1) → Fin 3` that take at most two values.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
abbrev TwoColour (n : ℕ) : Type :=
  {v : Fin (n + 1) → Fin 3 // ∃ a b : Fin 3, ∀ i, v i = a ∨ v i = b}

/-- The discrete simplicial space of two-coloured simplices: restriction along `[m] → [n]`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
abbrev twoColour : SimplicialObject TopCat.{0} :=
  ({ obj := fun n => TwoColour n.unop.len
     map := fun f => TypeCat.ofHom fun v => ⟨v.1 ∘ f.unop.toOrderHom, by
       obtain ⟨a, b, h⟩ := v.2
       exact ⟨a, b, fun i => h _⟩⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete

/-- The vertex `a`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
def vtx (a : Fin 3) : twoColour _⦋0⦌ :=
  (⟨![a], a, a, fun i => Or.inl (by fin_cases i; rfl)⟩ : TwoColour 0)

/-- The edge `a → b`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
def edge (a b : Fin 3) : twoColour _⦋1⦌ :=
  (⟨![a, b], a, b, fun i => by fin_cases i <;> simp⟩ : TwoColour 1)

/-- The 2-simplex `a → b → a`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
def back (a b : Fin 3) : twoColour _⦋2⦌ :=
  (⟨![a, b, a], a, b, fun i => by fin_cases i <;> simp⟩ : TwoColour 2)

/-- Points joined in `A` have equal images under a continuous map to a discrete space.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
theorem eq_of_mk_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {a a' : A} (h : ZerothHomotopy.mk a = ZerothHomotopy.mk a') (g : A → B) (hg : Continuous g) :
    g a = g a' := by
  obtain ⟨γ⟩ := (Quotient.exact h : Joined a a').map hg
  simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
    (x := 0) (y := 1)

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- Every 2-simplex `s` witnesses `[d₀ s] ∘ [d₂ s] = [d₁ s]` in the sense of `Composes`.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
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

/-- Every edge `a → b` of `twoColour` is invertible.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
theorem isInvertible_edge (a b : Fin 3) : twoColour.IsInvertible (edge a b) := by
  have hf : (twoColour.δ 1 (edge a b), twoColour.δ 0 (edge a b)) = (vtx a, vtx b) :=
    Prod.ext (by colour_ext_rfl) (by colour_ext_rfl)
  have hg : (twoColour.δ 1 (edge b a), twoColour.δ 0 (edge b a)) = (vtx b, vtx a) :=
    Prod.ext (by colour_ext_rfl) (by colour_ext_rfl)
  have hx : (twoColour.δ 1 (twoColour.σ 0 (vtx a)), twoColour.δ 0 (twoColour.σ 0 (vtx a))) =
      (vtx a, vtx a) :=
    Prod.ext (by colour_ext_rfl) (by colour_ext_rfl)
  have hy : (twoColour.δ 1 (twoColour.σ 0 (vtx b)), twoColour.δ 0 (twoColour.σ 0 (vtx b))) =
      (vtx b, vtx b) :=
    Prod.ext (by colour_ext_rfl) (by colour_ext_rfl)
  refine ⟨vtx a, vtx b, cls _ _ hf, cls _ _ hg, cls _ _ hx, cls _ _ hy, ⟨hf, rfl⟩, ⟨hx, rfl⟩,
    ⟨hy, rfl⟩, composes_of_faces _ (back a b) ?_ ?_ ?_, composes_of_faces _ (back b a) ?_ ?_ ?_⟩
  · rw [show twoColour.δ 2 (back a b) = edge a b by colour_ext_rfl]; exact ⟨hf, rfl⟩
  · rw [show twoColour.δ 0 (back a b) = edge b a by colour_ext_rfl]; exact ⟨hg, rfl⟩
  · rw [show twoColour.δ 1 (back a b) = twoColour.σ 0 (vtx a) by colour_ext_rfl]; exact ⟨hx, rfl⟩
  · rw [show twoColour.δ 2 (back b a) = edge b a by colour_ext_rfl]; exact ⟨hg, rfl⟩
  · rw [show twoColour.δ 0 (back b a) = edge a b by colour_ext_rfl]; exact ⟨hf, rfl⟩
  · rw [show twoColour.δ 1 (back b a) = twoColour.σ 0 (vtx b) by colour_ext_rfl]; exact ⟨hy, rfl⟩

/-- The declaration at the instance: `Z` is all of `X₁` in `twoColour`.
See more: Lurie, On the classification of topological field theories, Definition 2.1.22, first
sentence.
Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
theorem invertibles_twoColour : twoColour.invertibles = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ?_
  have hf : f = edge ((f : TwoColour 1).1 0) ((f : TwoColour 1).1 1) := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rw [hf]
  exact isInvertible_edge _ _

/-- The test spaces `ℝⁿ` of the Delta-generated topology.

Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
abbrev D : ℕ → Type := fun n => Fin n → ℝ

/-- The assumption that the print bears and the declaration drops fails at the instance:
`twoColour` is not a Segal space (the spine `0 → 1 → 2` has no filler: `(0, 1, 2)` takes three
values).
See more: Lurie, On the classification of topological field theories, Definition 2.1.22, first
sentence.
Catalogue: qt-con-subspace-of-invertible-elements-of-a-segal-space. -/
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
      exact ⟨by colour_ext_rfl, by colour_ext_rfl⟩⟩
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

end InvertiblesOffSegal
