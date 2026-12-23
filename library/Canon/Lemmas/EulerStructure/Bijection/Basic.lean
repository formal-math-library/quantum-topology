/-
Turaev's bijection between the combinatorial and the smooth Euler structures.
-/
import Canon.Lemmas.EulerStructure.AddCycle
import Canon.Lemmas.EulerStructure.Bijection.Existence
import Canon.Lemmas.EulerStructure.Bijection.Tied

/-!
# The canonical correspondence is a bijection

On a compact manifold of dimension at least two, possibly with boundary, the correspondence of
Turaev between the combinatorial Euler structures of a `C¹` triangulation and the smooth Euler
structures of the manifold is the graph of a bijection.

## Main results

* `SmoothEulerStructure.IsCanonical.eq_right`: the smooth structure is unique.
* `SmoothEulerStructure.exists_isCanonical_left`: every smooth structure corresponds to a
  combinatorial one.
* `SmoothEulerStructure.exists_equiv_isCanonical_iff_of_boundary`: the bijection.
-/

universe u

open Set Filter Bundle AlgebraicTopology Module Topology Topology.CWComplex VectorFieldTrace
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {T : TriangulationB M} [cw : CWComplex (univ : Set M)] [fin : CWComplex.Finite (univ : Set M)]

/-- **A combinatorial Euler structure corresponds to at most one smooth one**, in dimension at
least two. -/
theorem IsCanonical.eq_right (hE : 1 < finrank ℝ E) {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    {e : EulerStructure M} {σ σ' : SmoothEulerStructure I M} (h : IsCanonical I T e σ)
    (h' : IsCanonical I T e σ') : σ = σ' := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨ξ, ξ', rfl, hξ, hp, hd⟩ := h.exists_differ hI h'
  induction σ using Quotient.inductionOn with
  | h u =>
    induction σ' using Quotient.inductionOn with
    | h u' =>
      refine Quotient.sound (homologous_of_tied hE u.2 u'.2 ((hd _ _ u.2 u'.2 rfl rfl).congr ?_))
      rw [sub_zero]
      exact EulerStructure.sub_mem_range_d_of_mk_eq_mk hξ.symm hp

/-- A triangulated manifold with a relative vector field has combinatorial Euler structures. -/
theorem nonempty_eulerStructure [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
    (hcell : ∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : Nonempty (EulerStructure M) := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨p, hpo, hp⟩ := TriangulationB.exists_forall_isBarycentre hcell
  suffices h : ∃ c : (intChains M).X 1, ((intChains M).d 1 0).hom c =
      signedCellSum fun i => pointChain (p i) by
    obtain ⟨c, hc⟩ := h
    exact ⟨.mk ⟨c, p, hpo, hc⟩⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · have : IsEmpty (Σ n, cell (univ : Set M) n) := ⟨fun c => hM.elim (p c)⟩
    exact ⟨0, by rw [map_zero, signedCellSum_eq_finsum, finsum_of_isEmpty]⟩
  have hb : ∀ s, ∃ x, s ∈ T.complex.faces → T.IsBarycentre s x := fun s => by
    by_cases hs : s ∈ T.complex.faces
    · obtain ⟨n, i, -, hi⟩ := hface s hs
      exact ⟨_, fun _ => hp ⟨n, i⟩ s hs hi⟩
    · exact ⟨x₀, fun h => (hs h).elim⟩
  choose b hb using hb
  -- the chain from the zeros of a perturbed singular field to those of the given field
  obtain ⟨v, hvc, hv⟩ := hT.exists_continuous_isCanonicalFieldOn
  obtain ⟨w₀, hw₀, hw₀b⟩ := exists_contMDiff_isOutward I M
  obtain ⟨η, w, -, hw, -, -, -, q, -, hdq⟩ := (exists_isTraceable_singular hT hI hvc hv
    hw₀.continuous hw₀b hb (O := fun _ => univ) fun _ _ => univ_mem).exists
  obtain ⟨R, c, hc⟩ := exists_chains (ι := Unit) (f := fun _ => u) (f' := fun _ => w)
    (O := fun _ => univ) (fun _ => .of_isRelativeVectorField hu) (fun _ => hw)
    (fun _ => isOpen_univ) fun _ x hx => (hx (mem_univ x)).elim
  obtain ⟨h1, h2, -⟩ := hc ()
  refine ⟨c u - c w - q, ?_⟩
  rw [map_sub, map_sub, h1, h2, hdq, zeroChain_eq_zero hu.2.1,
    signedCellSum_eq_finsum_faces hcell hface hpo hp hb]
  abel

/-- **Every smooth Euler structure corresponds to a combinatorial one**, in dimension at least
two. -/
theorem exists_isCanonical_left (hE : 1 < finrank ℝ E) {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
    (hcell : ∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) (σ : SmoothEulerStructure I M) :
    ∃ e : EulerStructure M, IsCanonical I T e σ := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  induction σ using Quotient.inductionOn with
  | h u =>
    obtain ⟨e₀⟩ := nonempty_eulerStructure hI hT hcell hface u.2
    obtain ⟨σ₀, h₀⟩ := exists_isCanonical hE hI hT hcell hface e₀
    induction σ₀ using Quotient.inductionOn with
    | h u₀ =>
      -- the difference of the given field from the one of the first structure
      obtain ⟨z, hz, huz⟩ := exists_forall_differ_homologous hE u.2 u₀.2
      obtain ⟨ζ, rfl⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 z hz
      obtain ⟨σ, h⟩ := exists_isCanonical hE hI hT hcell hface (e₀.addCycle ζ)
      obtain ⟨ξ, ξ₀, hξ, rfl, hp, hd⟩ := h.exists_differ hI h₀
      have h1 := EulerStructure.sub_mem_range_d_of_mk_eq_mk (η := ξ₀.addCycle ζ) hξ hp
      induction σ using Quotient.inductionOn with
      | h v =>
        have h2 : Homologous I v.1 u.1 := huz v.1 v.2
          ((hd v.1 u₀.1 v.2 u₀.2 rfl rfl).congr (by rwa [sub_sub]))
        exact ⟨_, (Quotient.sound h2 : (⟦v⟧ : SmoothEulerStructure I M) = ⟦u⟧) ▸ h⟩

/-- **Turaev's bijection.**  On a compact manifold of dimension at least two, possibly with
boundary, the correspondence between the combinatorial Euler structures of a `C¹` triangulation and
the smooth Euler structures is the graph of a bijection. -/
theorem exists_equiv_isCanonical_iff_of_boundary (hE : 1 < finrank ℝ E) {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
    (hcell : ∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) :
    ∃ Θ : EulerStructure M ≃ SmoothEulerStructure I M, ∀ e σ, IsCanonical I T e σ ↔ Θ e = σ := by
  choose Θ hΘ using exists_isCanonical hE hI hT hcell hface
  have h : Function.Bijective Θ := by
    refine ⟨fun e e' he => (hΘ e).eq_left hI (he ▸ hΘ e'), fun σ => ?_⟩
    obtain ⟨e, he⟩ := exists_isCanonical_left hE hI hT hcell hface σ
    exact ⟨e, (hΘ e).eq_right hE hI he⟩
  exact ⟨Equiv.ofBijective Θ h, fun e σ => ⟨(hΘ e).eq_right hE hI, fun h => h ▸ hΘ e⟩⟩

end SmoothEulerStructure
