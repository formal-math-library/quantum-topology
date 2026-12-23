import Canon.Lemmas.ComplementaryLemmas.ToricSectors.States
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Superselection

/-!
# The toric code as a many-body system with a scale of locality

The sites of the `L × L` torus are its vertices, each with the two qubits on the edges that leave it
to the right and upwards, and their distance is the number of steps between them. With a state
without charges as the vacuum, the toric code satisfies what superselection sectors need: its
Hamiltonian is a sum of operators on small balls, the vacuum has the lowest energy, and operators on
balls with room between them are uncorrelated. The states are the products of Pauli operators,
applied to the vacuum: they are the states with a definite charge everywhere.

The scale is half a step more than the `k` steps of a ball. The balls are the same, but two balls
whose centres are `2 k + 1` steps apart can share a vertex operator, whose parts in the two balls
are correlated, so `k` itself would be too small for the correlation length.

## Main definitions

* `ComplementaryLemmas.ToricSectors.Site`: the sites of the torus.
* `ComplementaryLemmas.ToricSectors.regionOperators`: the operators on the qubits of a region.
* `ComplementaryLemmas.ToricSectors.system`: the toric code as a system with a scale of locality.
-/

noncomputable section

open ToricCode Quantum InnerProductSpace Superselection Metric

namespace ComplementaryLemmas.ToricSectors

/-- A site of the `L × L` torus: a vertex with the two edges that leave it to the right and
upwards. -/
@[ext]
structure Site (L : ℕ) : Type where
  /-- The vertex of the site. -/
  vertex : ZMod L × ZMod L

variable {L : ℕ}

/-- The distance of two sites is the number of steps between them. -/
instance : PseudoMetricSpace (Site L) where
  dist s t := steps s.vertex t.vertex
  dist_self s := by simp
  dist_comm s t := by rw [steps_comm]
  dist_triangle s t u := mod_cast steps_triangle _ _ _

theorem dist_eq_steps (s t : Site L) : dist s t = steps s.vertex t.vertex := rfl

/-- The site of an edge. -/
def siteOf (e : ZMod L × ZMod L × Fin 2) : Site L := ⟨(e.1, e.2.1)⟩

/-- The scale of locality, half a step more than `k` steps. -/
def scale (k : ℕ) : ℝ := k + 1 / 2

theorem mem_closedBall_scale {k : ℕ} {s t : Site L} :
    s ∈ closedBall t (scale k) ↔ steps s.vertex t.vertex ≤ k := by
  rw [mem_closedBall, dist_eq_steps, scale]
  constructor
  · intro h
    by_contra hlt
    have : (k + 1 : ℝ) ≤ steps s.vertex t.vertex := by exact_mod_cast not_le.mp hlt
    linarith
  · intro h
    have : (steps s.vertex t.vertex : ℝ) ≤ k := by exact_mod_cast h
    linarith

variable [NeZero L]

open scoped Classical in
/-- The edges of the sites of a region. -/
def edgesOver (A : Set (Site L)) : Finset (ZMod L × ZMod L × Fin 2) :=
  Finset.univ.filter fun e => siteOf e ∈ A

theorem mem_edgesOver {A : Set (Site L)} {e : ZMod L × ZMod L × Fin 2} :
    e ∈ edgesOver A ↔ siteOf e ∈ A := by
  simp [edgesOver]

/-- The operators on the qubits of a region. -/
def regionOperators (A : Set (Site L)) : StarSubalgebra ℂ (Register L →L[ℂ] Register L) where
  carrier := {O | SupportedOn (edgesOver A) O}
  mul_mem' := SupportedOn.mul_same
  add_mem' := SupportedOn.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (supportedOn_one _).smul c
  star_mem' := SupportedOn.star

theorem mem_regionOperators {A : Set (Site L)} {O : Register L →L[ℂ] Register L} :
    O ∈ regionOperators A ↔ SupportedOn (edgesOver A) O := Iff.rfl

theorem regionOperators_mono : Monotone (regionOperators (L := L)) := fun _ _ h _ hO =>
  SupportedOn.mono (fun _ he => mem_edgesOver.mpr (h (mem_edgesOver.mp he))) hO

theorem commute_of_disjoint {A B : Set (Site L)} (h : Disjoint A B)
    {a b : Register L →L[ℂ] Register L} (ha : a ∈ regionOperators A) (hb : b ∈ regionOperators B) :
    Commute a b :=
  SupportedOn.commute_of_disjoint ha hb <| Finset.disjoint_left.mpr fun _ he he' =>
    Set.disjoint_left.mp h (mem_edgesOver.mp he) (mem_edgesOver.mp he')

/-- The operator that sees a charge acts on the sites of the edges of its pattern. -/
theorem check_mem {A : Set (Site L)} {t : Bool} {v : ZMod L × ZMod L}
    (h : ∀ e, pattern L t v e ≠ 0 → siteOf e ∈ A) : check L t v ∈ regionOperators A := by
  rw [mem_regionOperators, check_eq_string, string_eq_pauliString, supportedOn_pauliString_iff]
  intro e he
  have h0 : pattern L t v e = 0 := by_contra fun hne => he (mem_edgesOver.mpr (h e hne))
  cases t
  exacts [⟨h0, rfl⟩, ⟨rfl, h0⟩]

/-- The Hamiltonian of the toric code is a sum of operators on balls. -/
theorem hamiltonian_mem_span {k : ℕ} (hk : 1 ≤ k) : hamiltonian L 1 1 ∈ Submodule.span ℂ
    (⋃ x : Site L, (regionOperators (closedBall x (scale k)) : Set _)) := by
  have hmem (x : Site L) {O : Register L →L[ℂ] Register L}
      (h : O ∈ regionOperators (closedBall x (scale k))) : O ∈ Submodule.span ℂ
        (⋃ x : Site L, (regionOperators (closedBall x (scale k)) : Set _)) :=
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨x, h⟩)
  rw [hamiltonian, one_smul, one_smul]
  have key (t : Bool) (v : ZMod L × ZMod L) := hmem ⟨v⟩ (check_mem (t := t) (v := v) fun _ he =>
    mem_closedBall_scale.mpr ((steps_le_one_of_pattern he).trans hk))
  exact sub_mem (neg_mem (sum_mem fun s _ => key false s)) (sum_mem fun p _ => key true p)

theorem isSelfAdjoint_hamiltonian : IsSelfAdjoint (hamiltonian L 1 1) :=
  isSelfAdjoint_neg_smul_sum_sub_smul_sum 1 1 _ _
    (fun s => by rw [vertexOp_eq_pauliXString]; exact star_pauliXString _)
    (fun p => by rw [plaquetteOp_eq_pauliZString]; exact star_pauliZString _)

/-- States without charges have the lowest energy. -/
theorem energy_le {Ω ψ : Register L} (hΩ : IsChargeFree Ω) (hψ : ‖ψ‖ = 1) :
    (⟪Ω, hamiltonian L 1 1 Ω⟫_ℂ).re ≤ (⟪ψ, hamiltonian L 1 1 ψ⟫_ℂ).re := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ.1]; simp
  have key (A : Register L →L[ℂ] Register L) (hA : ‖A ψ‖ = ‖ψ‖) : (⟪ψ, A ψ⟫_ℂ).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hA, hψ, one_mul]))
  simp only [hamiltonian, one_smul, sub_apply, neg_apply, sum_apply, inner_sub_right,
    inner_neg_right, inner_sum, Complex.sub_re, Complex.neg_re, Complex.re_sum]
  refine sub_le_sub (neg_le_neg (Finset.sum_le_sum fun s _ => ?_)) (Finset.sum_le_sum fun p _ => ?_)
  · rw [hΩ.2.1 s, h1]
    exact key _ (by rw [vertexOp_eq_pauliXString, norm_pauliXString_apply])
  · rw [hΩ.2.2 p, h1]
    exact key _ (by rw [plaquetteOp_eq_pauliZString, norm_pauliZString_apply])

/-- The correlations of a state without charges fall off at once beyond touching balls. -/
theorem norm_correlation_le {k : ℕ} (hL : 2 * k + 2 ≤ L) {Ω : Register L} (hΩ : IsChargeFree Ω)
    (x y : Site L) {a b : Register L →L[ℂ] Register L}
    (ha : a ∈ regionOperators (closedBall x (scale k)))
    (hb : b ∈ regionOperators (closedBall y (scale k))) :
    ‖⟪Ω, a (b Ω)⟫_ℂ - ⟪Ω, a Ω⟫_ℂ * ⟪Ω, b Ω⟫_ℂ‖ ≤
      ‖a‖ * ‖b‖ * Real.exp (1 - (dist x y - 2 * scale k) / 1) := by
  rcases Nat.lt_or_ge (steps x.vertex y.vertex) (2 * k + 2) with h | h
  · have h1 : (1 : ℝ) ≤ 1 - (dist x y - 2 * scale k) / 1 := by
      have : (steps x.vertex y.vertex : ℝ) ≤ 2 * k + 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
      rw [dist_eq_steps, scale]
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp (1 - (dist x y - 2 * scale k) / 1) := by
      have := Real.add_one_le_exp (1 - (dist x y - 2 * scale k) / 1)
      linarith
    have hv (A : Register L →L[ℂ] Register L) (φ : Register L) : ‖⟪Ω, A φ⟫_ℂ‖ ≤ ‖A‖ * ‖φ‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hΩ.1, one_mul]
      exact A.le_opNorm φ
    have h3 : ‖⟪Ω, a (b Ω)⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := (hv a _).trans <|
      mul_le_mul_of_nonneg_left (by simpa [hΩ.1] using b.le_opNorm Ω) (norm_nonneg a)
    have h4 : ‖⟪Ω, a Ω⟫_ℂ * ⟪Ω, b Ω⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := by
      rw [norm_mul]
      exact mul_le_mul (by simpa [hΩ.1] using hv a Ω) (by simpa [hΩ.1] using hv b Ω)
        (norm_nonneg _) (norm_nonneg a)
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    have h6 := norm_sub_le ⟪Ω, a (b Ω)⟫_ℂ (⟪Ω, a Ω⟫_ℂ * ⟪Ω, b Ω⟫_ℂ)
    linarith
  · have hball (x : Site L) (e) (he : e ∈ edgesOver (closedBall x (scale k))) :
        steps (e.1, e.2.1) x.vertex ≤ k := mem_closedBall_scale.mp (mem_edgesOver.mp he)
    rw [inner_apply_apply_of_far hL h (hball x) (hball y) ha hb hΩ, sub_self, norm_zero]
    positivity

omit [NeZero L] in
/-- Two sites of a torus of length at least `2 m` are `m` steps apart. -/
theorem exists_steps_eq {m : ℕ} (hL : 2 * m ≤ L) : steps ((m : ZMod L), 0) 0 = m := by
  rw [steps_eq]
  simp [ZMod.valMinAbs_natCast_of_le_half (n := L) (a := m) (by omega)]

/-- The toric code on the `L × L` torus, with balls of `k` steps: the vacuum `Ω` is a ground state,
and the states are the products of Pauli operators, applied to it. -/
def system (k : ℕ) (hk : 1 ≤ k) (hL : 4 * k + 4 ≤ L) (Ω : Register L) (hΩ : IsChargeFree Ω) :
    LocalityData (Site L) (Register L) where
  regionOperators := regionOperators
  regionOperators_mono := regionOperators_mono
  commute_of_disjoint h _ ha _ hb := commute_of_disjoint h ha hb
  scale := scale k
  vacuum := Ω
  states := Set.range fun x => pauli x Ω
  vacuum_mem := ⟨0, by simp [pauli, pauliString_zero]⟩
  norm_eq_one := by
    rintro _ ⟨x, rfl⟩
    simp [pauli, pauliString, mul_apply_eq_comp, norm_pauliXString_apply, norm_pauliZString_apply,
      hΩ.1]
  hamiltonian := hamiltonian L 1 1
  isSelfAdjoint_hamiltonian := isSelfAdjoint_hamiltonian
  hamiltonian_mem_span := hamiltonian_mem_span hk
  energy_vacuum_le := energy_le hΩ
  exists_correlationLength := ⟨1, one_pos, by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [scale]
      linarith,
    fun x y _ ha _ hb => norm_correlation_le (by omega) hΩ x y ha hb⟩
  exists_far_sites := ⟨⟨((2 * k + 2 : ℕ), 0)⟩, ⟨0⟩, by
    rw [dist_eq_steps, exists_steps_eq (by omega), scale]
    push_cast
    linarith⟩

end ComplementaryLemmas.ToricSectors

end
