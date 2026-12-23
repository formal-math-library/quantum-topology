import Canon.Cluster.Scattering.Diagram
import Canon.Cluster.Scattering.Wall.Sanity
import Mathlib.Tactic.Positivity

/-!
# Tests for scattering diagrams

The notion does not depend on the positive linear function that measures degrees. Off the
singular locus the walls through a point have the same normal. The examples are the scattering
diagram of type `A₂`, with its three walls, the diagram of its two initial walls, and an
infinite diagram of lines through the origin, in which infinitely many walls have a wall
function other than `1`.
-/

namespace Cluster.DiagramSanity

open Matrix Cluster.WallSanity

section General

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A wall that is non-trivial to the order `N` is non-trivial to every higher order. -/
theorem nontrivialAt_mono (W : Wall B k) {N N' : ℕ} (h : N ≤ N') (hW : W.NontrivialAt N) :
    W.NontrivialAt N' := by
  obtain ⟨j, hj, hjN, hc⟩ := hW
  exact ⟨j, hj, hjN.trans h, hc⟩

/-- No wall is non-trivial to the order `0`: the degree of its normal is positive. -/
theorem not_nontrivialAt_zero (W : Wall B k) : ¬ W.NontrivialAt 0 := by
  rintro ⟨j, hj, hjN, -⟩
  have hdeg : W.normal.degree = 0 := by
    rcases Nat.eq_zero_or_pos W.normal.degree with h | h
    · exact h
    · have := Nat.mul_pos hj h
      omega
  exact normal_ne_zero W ((Finsupp.degree_eq_zero_iff _).mp hdeg)

/-- A wall with wall function `1` is trivial to every order. -/
theorem not_nontrivialAt_of_series_eq_one (W : Wall B k) (h : W.series = 1) (N : ℕ) :
    ¬ W.NontrivialAt N := by
  rintro ⟨j, hj, -, hc⟩
  apply hc
  rw [h, PowerSeries.coeff_one, if_neg hj.ne']

/-- The scattering diagram with a given finite set of walls. -/
def ofFinite (s : Set (Wall B k)) (hs : s.Finite) : ScatteringDiagram B k where
  walls := s
  finite_nontrivialAt _ := hs.subset fun _ h => h.1

/-- The notion of a scattering diagram does not depend on the positive linear function on `N`
that measures the degrees. For positive weights `d`, a set of walls is the set of walls of a
scattering diagram exactly when, for every `N`, only finitely many of its walls have a wall
function with a non-zero coefficient at a monomial `X ^ j`, `j ≥ 1`, of weighted degree
`j * ∑ i, d i * n₀ i` at most `N`. -/
theorem exists_walls_eq_iff_weighted (s : Set (Wall B k)) (d : ex → ℕ) (hd : ∀ i, 0 < d i) :
    (∃ 𝔇 : ScatteringDiagram B k, 𝔇.walls = s) ↔
      ∀ N, {W | W ∈ s ∧ ∃ j, 0 < j ∧ j * ∑ i, d i * W.normal i ≤ N ∧
        PowerSeries.coeff j W.series ≠ 0}.Finite := by
  have hle : ∀ n : ex →₀ ℕ, n.degree ≤ ∑ i, d i * n i := by
    intro n
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hd i)
  have hge : ∀ n : ex →₀ ℕ, ∑ i, d i * n i ≤ Finset.univ.sup d * n.degree := by
    intro n
    rw [Finsupp.degree_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  constructor
  · rintro ⟨𝔇, rfl⟩ N
    refine (𝔇.finite_nontrivialAt N).subset ?_
    rintro W ⟨hW, j, hj, hjN, hc⟩
    exact ⟨hW, j, hj, (Nat.mul_le_mul_left j (hle W.normal)).trans hjN, hc⟩
  · intro h
    refine ⟨⟨s, fun N => (h (Finset.univ.sup d * N)).subset ?_⟩, rfl⟩
    rintro W ⟨hW, j, hj, hjN, hc⟩
    refine ⟨hW, j, hj, ?_, hc⟩
    calc j * ∑ i, d i * W.normal i ≤ j * (Finset.univ.sup d * W.normal.degree) :=
          Nat.mul_le_mul_left j (hge W.normal)
      _ = Finset.univ.sup d * (j * W.normal.degree) := by ring
      _ ≤ Finset.univ.sup d * N := Nat.mul_le_mul_left _ hjN

/-- A point lies in the support of a diagram exactly when it lies on one of its walls. -/
theorem mem_support_iff (𝔇 : ScatteringDiagram B k) (x : ι → ℝ) :
    x ∈ 𝔇.support ↔ ∃ W ∈ 𝔇.walls, x ∈ W.support := by
  simp [ScatteringDiagram.support]

/-- The singular locus is contained in the support. -/
theorem singularLocus_subset_support (𝔇 : ScatteringDiagram B k) :
    𝔇.singularLocus ⊆ 𝔇.support := by
  intro x hx
  rw [mem_support_iff]
  rcases hx with hx | hx
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨W, hW, hx⟩ := hx
    exact ⟨W, hW, intrinsicFrontier_subset (isClosed_support W) hx⟩
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨W₁, hW₁, W₂, -, hx⟩ := hx
    exact ⟨W₁, hW₁, hx.1.1⟩

/-- The singular locus of a diagram with a single wall is the relative boundary of the wall. -/
theorem singularLocus_ofFinite_singleton (W : Wall B k) :
    (ofFinite {W} (Set.finite_singleton W)).singularLocus = intrinsicFrontier ℝ W.support := by
  ext x
  simp only [ScatteringDiagram.singularLocus, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, exists_eq_left, Set.inter_self]
  constructor
  · rintro (hx | ⟨-, h⟩)
    · exact hx
    · have := W.support_dim
      rw [Set.inter_self] at h
      omega
  · intro hx
    exact Or.inl hx

/-- In the plane, the origin is a singular point of a diagram as soon as two of its walls meet
in the origin only. -/
theorem zero_mem_singularLocus_of_inter_eq (hcard : Fintype.card ι = 2)
    (𝔇 : ScatteringDiagram B k) {W₁ W₂ : Wall B k} (h₁ : W₁ ∈ 𝔇.walls) (h₂ : W₂ ∈ 𝔇.walls)
    (h : W₁.support ∩ W₂.support = {0}) : (0 : ι → ℝ) ∈ 𝔇.singularLocus := by
  refine Or.inr ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨W₁, h₁, W₂, h₂, ?_, ?_⟩
  · rw [h]
    rfl
  · rw [h, Submodule.span_zero_singleton, finrank_bot, hcard]

/-- Two primitive vectors of `N⁺` with the same hyperplane are equal. -/
theorem eq_of_wallHyperplane_eq {n₁ n₂ : ex →₀ ℕ} (h₁ : Finset.univ.gcd n₁ = 1)
    (h₂ : Finset.univ.gcd n₂ = 1) (h : wallHyperplane n₁ = wallHyperplane n₂) : n₁ = n₂ := by
  classical
  have hsum : ∀ (n : ex →₀ ℕ) (i j : ex) (a b : ℝ),
      ∑ l : ex, (n l : ℝ) * (Pi.single (i : ι) a - Pi.single (j : ι) b : ι → ℝ) l =
        n i * a - n j * b := by
    intro n i j a b
    simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  have key : ∀ i j : ex, n₁ j * n₂ i = n₂ j * n₁ i := by
    intro i j
    have hx : (Pi.single (i : ι) (n₁ j : ℝ) - Pi.single (j : ι) (n₁ i : ℝ) : ι → ℝ) ∈
        wallHyperplane n₁ := by
      rw [mem_wallHyperplane_iff, hsum]
      ring
    rw [h, mem_wallHyperplane_iff, hsum] at hx
    have hx' : (n₁ j : ℝ) * n₂ i = n₂ j * n₁ i := by linarith
    exact_mod_cast hx'
  ext j
  have h3 : Finset.univ.gcd (fun i : ex => n₁ j * n₂ i) =
      Finset.univ.gcd (fun i : ex => n₂ j * n₁ i) :=
    congrArg _ (funext fun i => key i j)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, h₁, h₂] at h3
  simpa using h3

/-- The support of a wall spans the hyperplane of its normal. -/
theorem span_support (W : Wall B k) :
    Submodule.span ℝ W.support =
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W.normal : ι → ℝ)) := by
  have hle : Submodule.span ℝ W.support ≤
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W.normal : ι → ℝ)) :=
    Submodule.span_le.2 fun y hy => support_subset_wallHyperplane W hy
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := W.support_dim
  have h2 := finrank_ker_dotProduct (c := (Int.cast ∘ wallNormal W.normal : ι → ℝ)) (by
    intro h0
    apply wallNormal_ne_zero (normal_ne_zero W)
    funext i
    have := congrFun h0 i
    simpa using this)
  omega

/-- Off the singular locus, the walls of a scattering diagram through a point have the same
normal: two walls with different normals meet in codimension two, along a joint. -/
theorem normal_eq_of_notMem_singularLocus (𝔇 : ScatteringDiagram B k) {W₁ W₂ : Wall B k}
    (h₁ : W₁ ∈ 𝔇.walls) (h₂ : W₂ ∈ 𝔇.walls) {x : ι → ℝ} (hx₁ : x ∈ W₁.support)
    (hx₂ : x ∈ W₂.support) (hx : x ∉ 𝔇.singularLocus) : W₁.normal = W₂.normal := by
  by_contra hne
  have hU : ∀ W ∈ 𝔇.walls, x ∈ W.support →
      ∃ U ∈ nhds x, ∀ y ∈ Submodule.span ℝ W.support, y ∈ U → y ∈ W.support := by
    intro W hW hxW
    have hfW : x ∉ intrinsicFrontier ℝ W.support := fun h =>
      hx (Or.inl (Set.mem_biUnion hW h))
    rw [mem_intrinsicFrontier_iff_of_zero_mem (zero_mem_support W) (isClosed_support W)] at hfW
    push Not at hfW
    obtain ⟨U, hU, hUs⟩ := hfW hxW
    exact ⟨U, hU, hUs⟩
  obtain ⟨U₁, hU₁, hUs₁⟩ := hU W₁ h₁ hx₁
  obtain ⟨U₂, hU₂, hUs₂⟩ := hU W₂ h₂ hx₂
  have hc : ∀ W : Wall B k, (Int.cast ∘ wallNormal W.normal : ι → ℝ) ≠ 0 := by
    intro W h0
    apply wallNormal_ne_zero (normal_ne_zero W)
    funext i
    have := congrFun h0 i
    simpa using this
  have hxH₁ : x ∈ LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) :=
    support_subset_wallHyperplane W₁ hx₁
  have hxH₂ : x ∈ LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) :=
    support_subset_wallHyperplane W₂ hx₂
  have hspan : Submodule.span ℝ (W₁.support ∩ W₂.support) =
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) ⊓
        LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      exact ⟨support_subset_wallHyperplane W₁ hy.1, support_subset_wallHyperplane W₂ hy.2⟩
    · intro y hy
      have hcont : Filter.Tendsto (fun ε : ℝ => x + ε • y) (nhds 0) (nhds x) := by
        have hc' : Continuous fun ε : ℝ => x + ε • y := by fun_prop
        simpa using hc'.tendsto 0
      have hev := hcont.eventually (Filter.inter_mem hU₁ hU₂)
      obtain ⟨ε, hεpos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ x + ε • y ∈ U₁ ∩ U₂ := by
        have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + ε • y ∈ U₁ ∩ U₂ :=
          hev.filter_mono nhdsWithin_le_nhds
        have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        obtain ⟨ε, h4, h5⟩ := (h2.and h3).exists
        exact ⟨ε, h5, h4⟩
      have hz₁ : x + ε • y ∈ W₁.support :=
        hUs₁ _ (by rw [span_support]; exact Submodule.add_mem _ hxH₁ (Submodule.smul_mem _ ε hy.1))
          hε.1
      have hz₂ : x + ε • y ∈ W₂.support :=
        hUs₂ _ (by rw [span_support]; exact Submodule.add_mem _ hxH₂ (Submodule.smul_mem _ ε hy.2))
          hε.2
      have hy' : y = ε⁻¹ • ((x + ε • y) - x) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hεpos.ne', one_smul]
      rw [hy']
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨hz₁, hz₂⟩)
        (Submodule.subset_span ⟨hx₁, hx₂⟩))
  have hH : LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) ≠
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) := by
    intro hH
    apply hne
    apply eq_of_wallHyperplane_eq W₁.normal_primitive W₂.normal_primitive
    exact congrArg (fun H : Submodule ℝ (ι → ℝ) => (H : Set (ι → ℝ))) hH
  have hd₁ := finrank_ker_dotProduct (hc W₁)
  have hd₂ := finrank_ker_dotProduct (hc W₂)
  have hsup : LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) ⊔
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) = ⊤ := by
    have hlt : LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) <
        LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) ⊔
          LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) := by
      refine lt_of_le_of_ne le_sup_left fun heq => hH ?_
      have hle : LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)) ≤
          LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) := by
        rw [heq]
        exact le_sup_right
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    apply Submodule.eq_top_of_finrank_eq
    have h4 := Submodule.finrank_le
      (LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)) ⊔
        LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)))
    rw [Module.finrank_fintype_fun_eq_card] at h4 ⊢
    omega
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₁.normal : ι → ℝ)))
    (LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W₂.normal : ι → ℝ)))
  rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  apply hx
  refine Or.inr ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨W₁, h₁, W₂, h₂, ⟨hx₁, hx₂⟩, ?_⟩
  rw [hspan]
  omega

/-- The diagram without walls has empty support. -/
theorem support_ofFinite_empty :
    (ofFinite (∅ : Set (Wall B k)) Set.finite_empty).support = ∅ := by
  simp [ScatteringDiagram.support, ofFinite]

end General

/-- The scattering diagram of type `A₂`: the two coordinate axes and the ray of `(1, -1)`. -/
noncomputable def a2Diagram : ScatteringDiagram a2B ℚ :=
  ofFinite {a2Wall1, a2Wall2, a2Wall3} (Set.toFinite _)

/-- The diagram of the two initial walls of type `A₂`. -/
noncomputable def a2Initial : ScatteringDiagram a2B ℚ :=
  ofFinite {a2Wall1, a2Wall2} (Set.toFinite _)

/-- The first wall of type `A₂`, of degree `1`, is non-trivial from the order `1` on. -/
theorem a2Wall1_nontrivialAt_iff (N : ℕ) : a2Wall1.NontrivialAt N ↔ 1 ≤ N := by
  have hdeg : a2Wall1.normal.degree = 1 := by
    change (a2e 0).degree = 1
    simp [a2e]
  have hcoeff : ∀ j : ℕ, PowerSeries.coeff j a2Wall1.series ≠ 0 ↔ j = 0 ∨ j = 1 := by
    intro j
    change PowerSeries.coeff j (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 ↔ _
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases j with _ | _ | j <;> simp
  constructor
  · rintro ⟨j, hj, hjN, hc⟩
    rw [hdeg] at hjN
    omega
  · intro h
    exact ⟨1, one_pos, by rw [hdeg]; omega, (hcoeff 1).mpr (Or.inr rfl)⟩

/-- The third wall of type `A₂`, of degree `2`, is non-trivial from the order `2` on. -/
theorem a2Wall3_nontrivialAt_iff (N : ℕ) : a2Wall3.NontrivialAt N ↔ 2 ≤ N := by
  have hdeg : a2Wall3.normal.degree = 2 := by
    change (a2e 0 + a2e 1).degree = 2
    simp [a2e]
  have hcoeff : ∀ j : ℕ, PowerSeries.coeff j a2Wall3.series ≠ 0 ↔ j = 0 ∨ j = 1 := by
    intro j
    change PowerSeries.coeff j (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 ↔ _
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases j with _ | _ | j <;> simp
  constructor
  · rintro ⟨j, hj, hjN, hc⟩
    rw [hdeg] at hjN
    omega
  · intro h
    exact ⟨1, one_pos, by rw [hdeg]; omega, (hcoeff 1).mpr (Or.inr rfl)⟩

/-- The support of the diagram of type `A₂` is the union of the two axes and the ray. -/
theorem a2Diagram_support : a2Diagram.support =
    {x | x 0 = 0} ∪ {x | x 1 = 0} ∪ {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • ![1, -1]} := by
  ext x
  simp [mem_support_iff, a2Diagram, ofFinite, a2Wall1_support, a2Wall2_support, a2Wall3_support,
    or_assoc]

/-- The point `(-1, 1)`, on the ray opposite to the third wall, is not in the support. -/
theorem a2_notMem_support : ![-1, 1] ∉ a2Diagram.support := by
  rw [a2Diagram_support]
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and]
  refine ⟨⟨by simp, by simp⟩, fun t ht h => ?_⟩
  have := congrFun h 0
  simp at this
  linarith

/-- The interior of the positive chamber does not meet the support of the diagram of type
`A₂`. -/
theorem a2_notMem_support_of_pos {x : Fin 2 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    x ∉ a2Diagram.support := by
  rw [a2Diagram_support]
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and]
  refine ⟨⟨h0.ne', h1.ne'⟩, fun t ht h => ?_⟩
  have := congrFun h 1
  simp at this
  linarith

/-- The line `x₁ = 0` has no relative boundary. -/
theorem a2Wall1_intrinsicFrontier : intrinsicFrontier ℝ a2Wall1.support = ∅ := by
  have h : a2Wall1.support = {x : Fin 2 → ℝ | ![1, 0] ⬝ᵥ x = 0 ∧
      ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    rw [a2Wall1_support]
    ext x
    simp only [Set.mem_ofPred_eq, vec2_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
  rw [h, intrinsicFrontier_polyhedralCone (p := ![0, 1]) _ _ (by simp) (by simp)]
  simp

/-- The line `x₂ = 0` has no relative boundary. -/
theorem a2Wall2_intrinsicFrontier : intrinsicFrontier ℝ a2Wall2.support = ∅ := by
  have h : a2Wall2.support = {x : Fin 2 → ℝ | ![0, 1] ⬝ᵥ x = 0 ∧
      ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    rw [a2Wall2_support]
    ext x
    simp only [Set.mem_ofPred_eq, vec2_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
  rw [h, intrinsicFrontier_polyhedralCone (p := ![1, 0]) _ _ (by simp) (by simp)]
  simp

/-- The relative boundary of the ray of `(1, -1)` is the origin. -/
theorem a2Wall3_intrinsicFrontier : intrinsicFrontier ℝ a2Wall3.support = {0} := by
  have h : a2Wall3.support = {x : Fin 2 → ℝ | ![1, 1] ⬝ᵥ x = 0 ∧
      ∀ a ∈ ({![1, 0]} : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    rw [a2Wall3_support]
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, vec2_dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [ht]
    · rintro ⟨h1, h2⟩
      refine ⟨x 0, h2, ?_⟩
      funext i
      fin_cases i
      · simp
      · simp
        linarith
  rw [h, intrinsicFrontier_polyhedralCone (p := ![1, -1]) _ _ (by simp) (by simp)]
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left, vec2_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    funext i
    fin_cases i
    · simpa using h3
    · simp
      linarith
  · rintro rfl
    simp

/-- A point of the plane in the intersection of two walls whose span has codimension two is
the origin. -/
theorem eq_zero_of_finrank_span_add_two {s : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} (hx : x ∈ s)
    (h : Module.finrank ℝ (Submodule.span ℝ s) + 2 = Fintype.card (Fin 2)) : x = 0 := by
  have h0 : Module.finrank ℝ (Submodule.span ℝ s) = 0 := by
    simpa using h
  have hbot : Submodule.span ℝ s = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hxs : x ∈ Submodule.span ℝ s := Submodule.subset_span hx
  rw [hbot] at hxs
  simpa using hxs

/-- The two initial walls of type `A₂` meet in the origin only. -/
theorem a2Wall1_inter_a2Wall2 : a2Wall1.support ∩ a2Wall2.support = {0} := by
  rw [a2Wall1_support, a2Wall2_support]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    simp

/-- The singular locus of the diagram of the two initial walls of type `A₂` is the origin,
where the two lines meet. -/
theorem a2Initial_singularLocus : a2Initial.singularLocus = {0} := by
  ext x
  simp only [ScatteringDiagram.singularLocus, a2Initial, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨W, rfl | rfl, hx⟩ | ⟨W₁, -, W₂, -, hx, h⟩)
    · rw [a2Wall1_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [a2Wall2_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · exact eq_zero_of_finrank_span_add_two hx h
  · rintro rfl
    refine Or.inr ⟨a2Wall1, Or.inl rfl, a2Wall2, Or.inr rfl, ?_, ?_⟩
    · rw [a2Wall1_inter_a2Wall2]
      rfl
    · rw [a2Wall1_inter_a2Wall2, Submodule.span_zero_singleton, finrank_bot]
      simp

/-- The singular locus of the diagram of type `A₂` is the origin. -/
theorem a2Diagram_singularLocus : a2Diagram.singularLocus = {0} := by
  ext x
  simp only [ScatteringDiagram.singularLocus, a2Diagram, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨W, rfl | rfl | rfl, hx⟩ | ⟨W₁, -, W₂, -, hx, h⟩)
    · rw [a2Wall1_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [a2Wall2_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [a2Wall3_intrinsicFrontier] at hx
      exact hx
    · exact eq_zero_of_finrank_span_add_two hx h
  · rintro rfl
    refine Or.inl ⟨a2Wall3, Or.inr (Or.inr rfl), ?_⟩
    rw [a2Wall3_intrinsicFrontier]
    rfl

/-- The diagram of a single line has no singular points. -/
theorem singularLocus_ofFinite_a2Wall1 :
    (ofFinite {a2Wall1} (Set.toFinite _)).singularLocus = ∅ := by
  ext x
  simp only [ScatteringDiagram.singularLocus, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, exists_eq_left, Set.inter_self,
    Set.mem_empty_iff_false, iff_false, not_or, not_and]
  refine ⟨?_, fun _ h => ?_⟩
  · rw [a2Wall1_intrinsicFrontier]
    exact Set.notMem_empty x
  · have := a2Wall1.support_dim
    rw [Set.inter_self] at h
    rw [Fintype.card_fin] at this h
    linarith

/-- The singular locus of the diagram of the ray of `(1, -1)` alone is the origin, the boundary
of the ray. -/
theorem singularLocus_ofFinite_a2Wall3 :
    (ofFinite {a2Wall3} (Set.toFinite _)).singularLocus = {0} := by
  ext x
  simp only [ScatteringDiagram.singularLocus, ofFinite, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, exists_eq_left, Set.inter_self]
  rw [a2Wall3_intrinsicFrontier]
  constructor
  · rintro (hx | ⟨-, h⟩)
    · exact hx
    · have := a2Wall3.support_dim
      rw [Set.inter_self] at h
      rw [Fintype.card_fin] at this h
      linarith
  · intro hx
    exact Or.inl hx

/-- The line `x₁ + c x₂ = 0`, as a wall with normal `e₁ + c e₂` and wall function `1 + X`. -/
noncomputable def lineWall (c : ℕ) : Wall a2B ℚ :=
  mkWall a2B a2B_skew a2B_injective (a2e 0 + c • a2e 1) ∅ (1 + PowerSeries.X)
    (a2_gcd_eq_one 0 (by simp [a2e])) (by simp)
    ![-(c : ℝ), 1] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp)

/-- The normal of the line of `c` has degree `c + 1`. -/
theorem lineWall_degree (c : ℕ) : (lineWall c).normal.degree = c + 1 := by
  change (a2e 0 + c • a2e 1).degree = c + 1
  simp [a2e]
  omega

/-- Different lines are different walls. -/
theorem lineWall_injective : Function.Injective lineWall := by
  intro c c' h
  have h1 : (lineWall c).normal ⟨1, Finset.mem_univ 1⟩ =
      (lineWall c').normal ⟨1, Finset.mem_univ 1⟩ := by
    rw [h]
  change (a2e 0 + c • a2e 1) ⟨1, Finset.mem_univ 1⟩ =
    (a2e 0 + c' • a2e 1) ⟨1, Finset.mem_univ 1⟩ at h1
  simpa [a2e] using h1

/-- An infinite scattering diagram: the lines `x₁ + c x₂ = 0` for all natural numbers `c`, each
with the wall function `1 + X`. Only the lines with `c < N` are non-trivial to the order `N`. -/
noncomputable def lineDiagram : ScatteringDiagram a2B ℚ where
  walls := Set.range lineWall
  finite_nontrivialAt N := by
    refine ((Set.finite_lt_nat N).image lineWall).subset ?_
    rintro W ⟨⟨c, rfl⟩, j, hj, hjN, -⟩
    refine ⟨c, ?_, rfl⟩
    rw [lineWall_degree] at hjN
    have : 1 * (c + 1) ≤ j * (c + 1) := Nat.mul_le_mul_right _ hj
    change c < N
    omega

/-- The diagram of the lines has infinitely many walls. -/
theorem lineDiagram_walls_infinite : lineDiagram.walls.Infinite :=
  Set.infinite_range_of_injective lineWall_injective

/-- A scattering diagram may have infinitely many walls with a wall function other than `1`,
as the diagram of the lines `x₁ + c x₂ = 0` has: the finiteness is asked order by order, and
not once for all orders. -/
theorem exists_infinite_series_ne_one :
    ∃ 𝔇 : ScatteringDiagram a2B ℚ, {W | W ∈ 𝔇.walls ∧ W.series ≠ 1}.Infinite := by
  refine ⟨lineDiagram, lineDiagram_walls_infinite.mono ?_⟩
  rintro W ⟨c, rfl⟩
  refine ⟨⟨c, rfl⟩, ?_⟩
  change (1 + PowerSeries.X : PowerSeries ℚ) ≠ 1
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_one] at this

/-- The wall on the line `x₁ = 0` with the wall function `1 + (c + 1) X`. -/
noncomputable def scaledWall (c : ℕ) : Wall a2B ℚ :=
  mkWall a2B a2B_skew a2B_injective (a2e 0) ∅ (1 + PowerSeries.C (c + 1 : ℚ) * PowerSeries.X)
    (a2_gcd_eq_one 0 (by simp [a2e])) (by simp) ![0, 1]
    (by rw [a2_wallHyperplane]; simp [a2e]) (by simp)

/-- The set of all walls of type `A₂` is not a scattering diagram: infinitely many walls on
the line `x₁ = 0` are non-trivial to the order `1`. -/
theorem not_exists_walls_eq_univ : ¬ ∃ 𝔇 : ScatteringDiagram a2B ℚ, 𝔇.walls = Set.univ := by
  rintro ⟨𝔇, h⟩
  have hfin := 𝔇.finite_nontrivialAt 1
  have hinj : Function.Injective scaledWall := by
    intro c c' hc
    have h1 : PowerSeries.coeff 1 (scaledWall c).series =
        PowerSeries.coeff 1 (scaledWall c').series := by rw [hc]
    change PowerSeries.coeff 1 (1 + PowerSeries.C (c + 1 : ℚ) * PowerSeries.X) =
      PowerSeries.coeff 1 (1 + PowerSeries.C (c' + 1 : ℚ) * PowerSeries.X) at h1
    simp [PowerSeries.coeff_one] at h1
    exact_mod_cast h1
  apply (Set.infinite_range_of_injective hinj).mono _ hfin
  rintro W ⟨c, rfl⟩
  refine ⟨by rw [h]; trivial, 1, one_pos, ?_, ?_⟩
  · change 1 * (a2e 0).degree ≤ 1
    simp [a2e]
  · change PowerSeries.coeff 1 (1 + PowerSeries.C (c + 1 : ℚ) * PowerSeries.X) ≠ 0
    simp [PowerSeries.coeff_one]
    positivity

/-- The support of a scattering diagram is a union of cones: it contains the non-negative
multiples of its points. -/
theorem smul_mem_support {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    {k : Type*} [CommRing k] (𝔇 : ScatteringDiagram B k) {x : ι → ℝ} (hx : x ∈ 𝔇.support)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ 𝔇.support := by
  rw [mem_support_iff] at hx ⊢
  obtain ⟨W, hW, hxW⟩ := hx
  refine ⟨W, hW, ?_⟩
  have := add_smul_mem_support W hxW (zero_mem_support W) ht (le_refl (0 : ℝ))
  simpa using this

/-- The support of a scattering diagram with finitely many walls is closed. -/
theorem isClosed_support_ofFinite {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    {k : Type*} [CommRing k] (s : Set (Wall B k)) (hs : s.Finite) :
    IsClosed (ofFinite s hs).support := by
  have h : (ofFinite s hs).support = ⋃ W ∈ s, W.support := rfl
  rw [h]
  exact hs.isClosed_biUnion fun W _ => isClosed_support W

/-- The support of the diagram of the two initial walls of type `A₂` is the union of the two
coordinate axes; the point `(1, -1)` of the third wall is not in it. -/
theorem a2Initial_support : a2Initial.support = {x | x 0 = 0} ∪ {x | x 1 = 0} ∧
    ![1, -1] ∉ a2Initial.support := by
  have h : a2Initial.support = {x | x 0 = 0} ∪ {x | x 1 = 0} := by
    ext x
    simp [mem_support_iff, a2Initial, ofFinite, a2Wall1_support, a2Wall2_support]
  refine ⟨h, ?_⟩
  rw [h]
  simp

end Cluster.DiagramSanity
