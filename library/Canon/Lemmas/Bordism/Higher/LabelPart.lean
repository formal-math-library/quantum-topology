import Canon.Lemmas.Bordism.Higher.NonemptyEndomorphism
import Canon.Lemmas.Bordism.Higher.StrSimplexPart

/-!
# Labels of families of structured bordisms over given intervals

In bordisms cut along two directions, whether there is a point with label in an open and closed
set over given intervals of the first direction and one interval of the second does not depend on
the parameter of the family.

## Main results

* `HigherBord.StableStrTuple.hasLabel_spatial_iff`: the invariance along the parameter.
-/

open Bundle

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n l : ℕ} {k : Fin (1 + 1) → ℕ} {m : ℕ}

/-- A set of points of the graph space has a label in `U` over the intervals `i` to `j` of the
first direction and the interval `u` of the second. -/
def HasLabel (I : ∀ x, IntSimplex (k x) l) (U : Set X) (i j : Fin (k 0 + 1))
    (u : Fin (k 1 + 1)) (G : Set (GraphInf F E (1 + 1) l)) : Prop :=
  ∃ z ∈ G, z.2.proj ∈ U ∧
    ((I 0).a i z.1.1.2.2 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < (I 0).b j z.1.1.2.2) ∧
      (I 1).a u z.1.1.2.2 < z.1.1.2.1 1 ∧ z.1.1.2.1 1 < (I 1).b u z.1.1.2.2

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
/-- A label over given intervals is a label over intervals that contain them. -/
theorem HasLabel.mono {I : ∀ x, IntSimplex (k x) l} {U : Set X} {i i' j j' : Fin (k 0 + 1)}
    {u : Fin (k 1 + 1)} {G : Set (GraphInf F E (1 + 1) l)} (hi : i' ≤ i) (hj : j ≤ j')
    (h : HasLabel I U i j u G) : HasLabel I U i' j' u G := by
  obtain ⟨z, hz, hzU, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨z, hz, hzU, ⟨((I 0).a_mono i' i hi _).trans_lt h1,
    h2.trans_le ((I 0).b_mono j j' hj _)⟩, h3⟩

/-- The selection of the intervals `i` to `j` of the first direction and `u` of the second. -/
def selectIntervals {i j : Fin (k 0 + 1)} (hij : i ≤ j) (u : Fin (k 1 + 1)) :
    ∀ x : Fin (1 + 1), Fin ((![1, 0] : Fin (1 + 1) → ℕ) x + 1) →o Fin (k x + 1)
  | ⟨0, _⟩ => ⟨![i, j], Fin.monotone_iff_le_succ.2 fun t => by fin_cases t; exact hij⟩
  | ⟨1, _⟩ => OrderHom.const _ u

/-- The graph of a family has a label in `U` over given intervals exactly when the part with
labels in `U`, cut down to the box of these intervals, is not empty. -/
theorem StrSimplex.hasLabel_iff (σ : StrSimplex F E r n (1 + 1) k l) {U : Set X} (hU : IsClopen U)
    {i j : Fin (k 0 + 1)} (hij : i ≤ j) (u : Fin (k 1 + 1)) :
    HasLabel σ.I U i j u σ.graphInf ↔
      ((σ.labelPart hU).reindex (selectIntervals hij u)).M.Nonempty := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, hzU, h0, h1⟩
    refine ⟨q.1.1, ⟨q.2.1, hzU⟩, fun x => ?_⟩
    fin_cases x
    · exact h0
    · exact h1
  · rintro ⟨x, ⟨hx, hxU⟩, hbox⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, hxU, hbox 0, hbox 1⟩

/-- Having a label in an open and closed set over given intervals does not depend on the
parameter. -/
theorem StableStrTuple.hasLabel_spatial_iff (p : StableStrTuple F E n (1 + 1) m k l) {U : Set X}
    (hU : IsClopen U) {i j : Fin (k 0 + 1)} (hij : i ≤ j) (u : Fin (k 1 + 1)) (β : Fin m)
    {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    HasLabel (p.spatial f).1.1 U i j u ((p.spatial f).1.2 β) ↔
      HasLabel p.1.1 U i j u (p.1.2 β) := by
  constructor
  · rintro ⟨z, hz, hzU, hbox⟩
    exact ⟨GraphInf.map f z, hz, hzU, hbox⟩
  · intro h
    obtain ⟨⟨r, hr⟩, -⟩ := p.2
    obtain ⟨σ, hI, hG⟩ := hr β
    rw [← hI, ← hG, σ.hasLabel_iff hU hij u] at h
    have hne : ((((σ.labelPart hU).reindex (selectIntervals hij u)).spatial f).M).Nonempty := by
      rw [Set.nonempty_iff_ne_empty] at h ⊢
      exact fun he => h (PBordSimplex.M_eq_empty_of_spatial_two rfl _ f he)
    obtain ⟨y, ⟨⟨hy, hyU⟩, hbox⟩⟩ := hne
    change HasLabel (fun x => (p.1.1 x).spatial f) U i j u (GraphInf.map f ⁻¹' p.1.2 β)
    rw [← hG, ← σ.graphInf_spatial f, ← hI]
    exact ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, hyU, hbox 0, hbox 1⟩

end HigherBord
