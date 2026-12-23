import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Lemmas.Skein.StripGraph.Inadmissible

/-!
# Edges of colour zero

Gilmer and Masbaum identify a coloured graph that has an edge of colour zero with the graph without
that edge.  The skein elements `Skein.StripGraph.IsColouredSkein` agree with this.

## Main results

* `Checks.eraseEdge G a`: the banded graph `G` without the edge `a`;
* `Checks.isColouredSkein_eraseEdge_iff`: the two graphs have the same skein element when the colour
  of `a` is zero.
-/

open Set Skein TemperleyLiebB

open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}
  (G : StripGraph F nV (nE + 1)) (a : Fin (nE + 1))

/-- A banded graph without the edge `a`. -/
def eraseEdge : StripGraph F nV nE where
  ends e := G.ends (a.succAbove e)
  disc := G.disc
  strip e := G.strip (a.succAbove e)
  valence_le v := (Finset.card_le_card_of_injOn (fun h => (a.succAbove h.1, h.2))
    (fun h hh => by simpa using hh) fun h _ h' _ e => by
      simpa [Prod.ext_iff] using e).trans (G.valence_le v)
  disc_homeomorph := G.disc_homeomorph
  disjoint_disc := G.disjoint_disc
  contMDiffOn_strip _ := G.contMDiffOn_strip _
  mfderivWithin_strip_injective _ := G.mfderivWithin_strip_injective _
  strip_injective _ _ q hq q' hq' h :=
    (G.strip_injective _ _ q hq q' hq' h).imp_left fun e => Fin.succAbove_right_injective e
  strip_inter_disc _ := G.strip_inter_disc _

variable {G a} {colour : Fin (nE + 1) → ℕ}

/-- An edge with a strand is not the edge of colour zero. -/
theorem exists_succAbove_eq (h : colour a = 0) {e : Fin (nE + 1)} (k : Fin (colour e)) :
    ∃ e', a.succAbove e' = e :=
  Fin.exists_succAbove_eq fun he => (h ▸ he ▸ k : Fin 0).elim0

/-- The half-edges at a vertex are those of the graph without the edge. -/
theorem mem_halfEdges_eraseEdge {v : Fin nV} {e : Fin nE} {b : Bool} :
    (e, b) ∈ (eraseEdge G a).halfEdges v ↔ (a.succAbove e, b) ∈ G.halfEdges v := by
  rw [StripGraph.halfEdges, StripGraph.halfEdges, Finset.mem_filter_univ, Finset.mem_filter_univ]
  rfl

/-- The cables of the other edges enter the disc of a vertex in the same points. -/
theorem vertexPoints_eraseEdge (h : colour a = 0) (v : Fin nV) :
    (eraseEdge G a).vertexPoints (fun e => colour (a.succAbove e)) v =
      G.vertexPoints colour v := by
  ext x
  constructor
  · rintro ⟨⟨e, b⟩, he, k, rfl⟩
    exact ⟨_, mem_halfEdges_eraseEdge.1 he, k, rfl⟩
  · rintro ⟨⟨e, b⟩, he, k, rfl⟩
    obtain ⟨e, rfl⟩ := exists_succAbove_eq h k
    exact ⟨_, mem_halfEdges_eraseEdge.2 he, k, rfl⟩

/-- A state of the coloured graph is a state of the graph without the edge of colour zero. -/
theorem isState_eraseEdge (h : colour a = 0) {D : ∀ e, Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsState colour D C) :
    (eraseEdge G a).IsState (fun e => colour (a.succAbove e)) (fun e => D (a.succAbove e)) C := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hC
  refine ⟨fun x hx => ?_, fun e b => h₂ _ b, fun e x hx => h₃ _ x hx, fun v x hx => ?_⟩
  · refine (h₁ hx).imp_right fun hx' => ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 hx'
    obtain ⟨i, -⟩ := h₃ e x ⟨hx, he⟩
    obtain ⟨e, rfl⟩ := i.elim (exists_succAbove_eq h) (exists_succAbove_eq h)
    exact mem_iUnion.2 ⟨e, he⟩
  · obtain ⟨⟨e, b⟩, he, ⟨e', b'⟩, he', hne, k, k', hk⟩ := h₄ v x hx
    obtain ⟨e, rfl⟩ := exists_succAbove_eq h k
    obtain ⟨e', rfl⟩ := exists_succAbove_eq h k'
    refine ⟨_, mem_halfEdges_eraseEdge.2 he, _, mem_halfEdges_eraseEdge.2 he', ?_, k, k', ?_⟩
    · rintro ⟨⟩
      exact hne rfl
    · rw [vertexPoints_eraseEdge h]
      exact hk

/-- The sums of the colours at a vertex agree. -/
theorem sum_halfEdges_eraseEdge (h : colour a = 0) (v : Fin nV) :
    ∑ e ∈ (eraseEdge G a).halfEdges v, colour (a.succAbove e.1) =
      ∑ e ∈ G.halfEdges v, colour e.1 := by
  simp only [StripGraph.halfEdges, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succAbove _ a]
  simp only [h, ite_self, Finset.sum_const_zero, zero_add]
  rfl

/-- The Jones–Wenzl idempotent on no strands is the empty diagram with coefficient one. -/
theorem repr_jonesWenzl_of_eq_zero (δ : ℂ) {n : ℕ} (h : n = 0) (D : Diagram n n) :
    (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) D = 1 := by
  subst h
  obtain rfl : Diagram.id 0 = D := Subtype.ext (funext fun i => i.elim (·.elim0) (·.elim0))
  exact Finsupp.single_eq_same

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ}
  {x : SkeinModule (thickenedOrientation o) ℂ A}

/-- The skein element of the coloured graph is one of the graph without the edge of colour zero. -/
theorem isColouredSkein_eraseEdge (h : colour a = 0) (hx : G.IsColouredSkein o A colour x) :
    (eraseEdge G a).IsColouredSkein o A (fun e => colour (a.succAbove e)) x := by
  obtain ⟨L, hL, rfl⟩ := hx
  have hD (D D' : Diagram (colour a) (colour a)) : D = D' :=
    Subtype.ext (funext fun i => i.elim (fun k => (h ▸ k : Fin 0).elim0)
      fun k => (h ▸ k : Fin 0).elim0)
  let φ (D : ∀ e, Diagram (colour (a.succAbove e)) (colour (a.succAbove e))) :
      ∀ e, Diagram (colour e) (colour e) := a.insertNth (Diagram.id _) D
  have hφa (D) (e : Fin nE) : φ D (a.succAbove e) = D e := Fin.insertNth_apply_succAbove _ _ _ _
  have hφ : Function.Bijective φ := Function.bijective_iff_has_inverse.2
    ⟨fun D e => D (a.succAbove e), fun D => funext (hφa D),
      fun D => Fin.insertNth_eq_iff.2 ⟨hD _ _, rfl⟩⟩
  refine ⟨fun D => L (φ D), fun D => ?_, (hφ.sum_comp _).symm.trans ?_⟩
  · obtain ⟨C, hC, hCL⟩ := hL (φ D)
    have hC' := isState_eraseEdge h hC
    rw [funext (hφa D)] at hC'
    exact ⟨C, hC', hCL⟩
  · refine Finset.sum_congr rfl fun D _ => ?_
    simp only [Fin.prod_univ_succAbove _ a, repr_jonesWenzl_of_eq_zero _ h, one_mul, hφa]

/-- **An edge of colour zero counts for nothing**: the coloured graph has the same skein element as
the graph without this edge. -/
theorem isColouredSkein_eraseEdge_iff (h : colour a = 0) :
    (eraseEdge G a).IsColouredSkein o A (fun e => colour (a.succAbove e)) x ↔
      G.IsColouredSkein o A colour x := by
  refine ⟨fun hx => ?_, isColouredSkein_eraseEdge h⟩
  obtain ⟨L, hL, -⟩ := id hx
  obtain ⟨C, hC, -⟩ := hL fun _ => Diagram.id _
  have hadm : ∀ v, ∀ e ∈ (eraseEdge G a).halfEdges v, 2 * colour (a.succAbove e.1) ≤
      ∑ e' ∈ (eraseEdge G a).halfEdges v, colour (a.succAbove e'.1) := fun _ _ he =>
    StripGraph.two_mul_le_sum_of_isState hC he
  have heven := StripGraph.even_sum_of_isState hC
  obtain ⟨y, hy, -⟩ := G.existsUnique_isColouredSkein o A colour
    (fun v e he => by
      rw [← sum_halfEdges_eraseEdge h]
      by_cases hea : e.1 = a
      · simp [hea, h]
      · obtain ⟨e', he'⟩ := Fin.exists_succAbove_eq hea
        rw [← he']
        exact hadm v (e', e.2) (mem_halfEdges_eraseEdge.2 (he' ▸ he)))
    (fun v => by
      rw [← sum_halfEdges_eraseEdge h]
      exact heven v)
  rwa [((eraseEdge G a).existsUnique_isColouredSkein o A _ hadm heven).unique hx
    (isColouredSkein_eraseEdge h hy)]

end Checks
