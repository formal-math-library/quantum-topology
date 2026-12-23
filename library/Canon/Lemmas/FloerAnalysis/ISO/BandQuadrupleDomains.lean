/-
Multi-periodic domains of a quadruple with three families in common bands.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ISO.BandAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.BandSplit
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit

/-!
# Domains of a band quadruple

In a band quadruple the last three families are, in disjoint bands that hold no basepoint, the
cores and two families of graphs of mean zero.  A multi-periodic domain is then, outside the
bands, a periodic domain of the first two families.  So the quadruple is admissible when a set
outside the bands is a witness for the first two families, and points outside the bands that
filter the pair of the first two families filter the quadruple.

## Main results

* `FloerAnalysis.Isotopy.IsBandFamilies`: the families in bands.
* `FloerAnalysis.Isotopy.IsBandFamilies.isAdmissible`: admissibility.
* `FloerAnalysis.Isotopy.IsBandFamilies.sum_eq_zero`: the filtering points.
-/

open Set Topology Filter Function Manifold3

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The second family of the quadruple is the cores of the bands `G`, the third and the fourth
are the graphs of the functions `f`, of mean zero, and the bands hold no basepoint. -/
structure IsBandFamilies (M : MultiDiagram 4) (G : Fin M.d → ℝ × ℝ → M.Surface)
    (f : Fin M.d → Fin 2 → ℝ → ℝ) : Prop where
  /-- The bands. -/
  bands : IsBandSystem G
  /-- The functions are continuous. -/
  continuous : ∀ i j, Continuous (f i j)
  /-- The functions are periodic. -/
  periodic : ∀ i j, Periodic (f i j) (2 * Real.pi)
  /-- The graphs lie in the bands. -/
  bound : ∀ i j θ, f i j θ ∈ Ioo (-1 : ℝ) 1
  /-- The functions have mean zero. -/
  mean : ∀ i j, ∫ θ in (0 : ℝ)..2 * Real.pi, f i j θ = 0
  /-- The cores. -/
  core : (⋃ c, range (M.curve 1 c)) = bandGraph G fun _ _ => 0
  /-- The graphs. -/
  graph : ∀ j : Fin 2, (⋃ c, range (M.curve (![2, 3] j) c)) = bandGraph G fun i => f i j
  /-- The basepoints lie outside the bands. -/
  w_outside : ∀ m i, ∀ p ∈ bandStrip, G i p ≠ M.w m

namespace IsBandFamilies

variable {M : MultiDiagram 4} {G : Fin M.d → ℝ × ℝ → M.Surface} {f : Fin M.d → Fin 2 → ℝ → ℝ}
  {φ : M.Surface → ℤ}

/-- The families as indexed for graph splitting. -/
def index : Option (Option (Fin 2)) ≃ Fin 4 where
  toFun
    | none => 0
    | some none => 1
    | some (some j) => ![2, 3] j
  invFun := ![none, some none, some (some 0), some (some 1)]
  left_inv i := by
    match i with
    | none => rfl
    | some none => rfl
    | some (some 0) => rfl
    | some (some 1) => rfl
  right_inv i := by
    fin_cases i <;> rfl

variable (h : IsBandFamilies M G f)
include h

/-- A multi-periodic domain is split along the first family, the cores and the graphs. -/
theorem isGraphSplit (hφ : M.IsMultiPeriodicDomain φ) :
    IsGraphSplit G (⋃ c, range (M.curve 0 c)) f φ := by
  set C : Option (Option (Fin 2)) → Set M.Surface :=
    fun i => ⋃ c, range (M.curve (index i) c)
  refine isGraphSplit_of_forall_isSplit (C := C) rfl h.core h.graph
    (fun i => isClosed_familySet M.isCurveFamily_curve (index i)) (fun i j l h₁ h₂ h₃ => ?_)
    fun i => ?_
  · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx.1.1
    obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx.1.2
    obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx.2
    exact (M.no_triple_point _ _ _ (index.injective.ne h₁) (index.injective.ne h₂)
      (index.injective.ne h₃) k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩
  · have hu : (⋃ j ∈ {j | j ≠ i}, C j) =
        ⋃ l ∈ {l | l ≠ index i}, ⋃ c, range (M.curve l c) := by
      ext x
      simp only [C, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨j, hj, hx⟩ => ⟨_, index.injective.ne hj, hx⟩,
        fun ⟨l, hl, hx⟩ => ⟨index.symm l, fun e => hl (by rw [← e, Equiv.apply_symm_apply]), ?_⟩⟩
      rwa [Equiv.apply_symm_apply]
    rw [hu]
    exact hφ.isSplit (index i)

/-- The angles at which a graph is clear of the other families are dense. -/
theorem dense_clearAngles (i : Fin M.d) (j : Fin 2) :
    Dense (clearAngles G (⋃ c, range (M.curve 0 c)) f i j) := by
  have key : ∀ {T : Set M.Surface}, T.Finite → {θ | G i (θ, f i j θ) ∈ T}.Countable := by
    intro T hT
    refine Countable.mono (fun θ hθ => mem_iUnion₂.2 ⟨G i (θ, f i j θ), hθ, rfl⟩)
      (hT.countable.biUnion (t := fun x _ => {θ | G i (θ, f i j θ) = x}) fun x _ => ?_)
    rcases eq_empty_or_nonempty {θ | G i (θ, f i j θ) = x} with he | ⟨θ₀, hθ₀⟩
    · exact he ▸ countable_empty
    refine (countable_range fun k : ℤ => θ₀ + k * (2 * Real.pi)).mono fun θ hθ => ?_
    obtain ⟨-, -, k, hk⟩ := h.bands.eq_of_apply_eq i i (θ, f i j θ) (θ₀, f i j θ₀)
      ⟨mem_univ _, h.bound i j θ⟩ ⟨mem_univ _, h.bound i j θ₀⟩
      ((show G i (θ, f i j θ) = x from hθ).trans (show G i (θ₀, f i j θ₀) = x from hθ₀).symm)
    simp only at hk
    exact ⟨k, by simp only; linarith⟩
  have hmem : ∀ θ, G i (θ, f i j θ) ∈ ⋃ c, range (M.curve (![2, 3] j) c) := fun θ => by
    rw [h.graph]
    exact mem_iUnion.2 ⟨i, θ, rfl⟩
  have hne : ∀ l : Fin 2, (0 : Fin 4) ≠ ![2, 3] l ∧ (1 : Fin 4) ≠ ![2, 3] l := by decide
  have hmem0 : ∀ θ, f i j θ = 0 → G i (θ, f i j θ) ∈ ⋃ c, range (M.curve 1 c) := fun θ hθ => by
    rw [h.core]
    exact mem_iUnion.2 ⟨i, θ, by simp only [hθ]⟩
  have hmeml : ∀ l θ, f i l θ = f i j θ →
      G i (θ, f i j θ) ∈ ⋃ c, range (M.curve (![2, 3] l) c) := fun l θ hθ => by
    rw [h.graph]
    exact mem_iUnion.2 ⟨i, θ, by simp only [hθ]⟩
  have hA : {θ | G i (θ, f i j θ) ∈ ⋃ c, range (M.curve 0 c)}.Countable :=
    (key (M.finite_inter (hne j).1)).mono fun θ hθ => mem_inter hθ (hmem θ)
  have h0 : {θ | f i j θ = 0}.Countable :=
    (key (M.finite_inter (hne j).2)).mono fun θ hθ => mem_inter (hmem0 θ hθ) (hmem θ)
  have hne' : ∀ l j : Fin 2, l ≠ j → (![2, 3] l : Fin 4) ≠ ![2, 3] j := by decide
  have hl : ∀ l, l ≠ j → {θ | f i l θ = f i j θ}.Countable := fun l hlj =>
    (key (M.finite_inter (hne' l j hlj))).mono fun θ hθ => mem_inter (hmeml l θ hθ) (hmem θ)
  exact FloerAnalysis.dense_clearAngles hA h0 hl

/-- A point outside the bands is off the cores and the graphs. -/
theorem notMem_of_outside {x : M.Surface} (hx : ∀ i, ∀ p ∈ bandStrip, G i p ≠ x) :
    x ∉ (bandGraph G fun _ _ => 0) ∧ ∀ j, x ∉ bandGraph G fun i => f i j := by
  refine ⟨fun hm => ?_, fun j hm => ?_⟩ <;> obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hm
  · exact hx i (θ, 0) ⟨mem_univ _, by norm_num⟩ hθ
  · exact hx i (θ, f i j θ) ⟨mem_univ _, h.bound i j θ⟩ hθ

/-- A nowhere negative multi-periodic domain vanishes when points outside the bands witness the
first two families. -/
theorem eq_zero_of_nonneg {Q : Set M.Surface}
    (hQ : ∀ q ∈ Q, ∀ i, ∀ p ∈ bandStrip, G i p ≠ q)
    (hW : IsCircleWitness (range M.w) Q (M.curve 0) (M.curve 1)) (hφ : M.IsMultiPeriodicDomain φ)
    (hpos : ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), 0 ≤ φ p) {p : M.Surface}
    (hp : p ∉ ⋃ i, ⋃ c, range (M.curve i c)) : φ p = 0 := by
  have hall : ∀ i, p ∉ ⋃ c, range (M.curve i c) := fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
  have hb0 : (range M.w).Nonempty :=
    let ⟨m, _, _⟩ := M.component 0 p (hall 0)
    ⟨_, mem_range_self m⟩
  refine h.bands.eq_zero_of_nonneg h.continuous h.periodic h.bound h.mean
    (isClosed_familySet M.isCurveFamily_curve 0)
    (dense_compl_iUnion_range (M.isCurveFamily_curve 0))
    h.dense_clearAngles (b := range M.w) (Q := Q) (fun x hx => ?_) (fun ψ hψ hψb hψQ x hxA hx0 => ?_)
    (h.isGraphSplit hφ) (fun y hy => (hφ 0).2.1 y hy) (fun x hxA hx0 hxg => hpos x ?_)
    (hall 0) (h.core ▸ hall 1) fun j => h.graph j ▸ hall _
  · rcases hx with hx | hx
    · obtain ⟨m, rfl⟩ := hx
      exact ⟨M.w_notMem m 0, h.w_outside m⟩
    · exact ⟨fun hm => disjoint_left.1 hW.1 (Or.inr hx) (Or.inl hm), hQ x hx⟩
  · rw [← h.core] at hψ hx0
    exact hW.split_eq_zero hb0
      (fun y hy => (M.pair 0 1 (by decide)).exists_isCrossingChart hy) hψ hψb hψQ
      fun hm => hm.elim hxA hx0
  · intro hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    obtain ⟨o, rfl⟩ := index.surjective l
    match o with
    | none => exact hxA hl
    | some none => exact hx0 (h.core ▸ hl)
    | some (some j) => exact hxg j (h.graph j ▸ hl)

/-- **Admissibility of a band quadruple.** -/
theorem isAdmissible {Q : Set M.Surface} (hQ : ∀ q ∈ Q, ∀ i, ∀ p ∈ bandStrip, G i p ≠ q)
    (hW : IsCircleWitness (range M.w) Q (M.curve 0) (M.curve 1)) : M.IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (h.eq_zero_of_nonneg hQ hW hφ.neg
      (fun x hx => neg_nonneg.2 (hneg x hx)) hp))
  · by_contra hneg
    push Not at hneg
    exact hne (h.eq_zero_of_nonneg hQ hW hφ hneg hp)

/-- **Points outside the bands that filter the first pair filter the quadruple.** -/
theorem sum_eq_zero {z : Finset M.Surface} (hzA : ∀ x ∈ z, x ∉ ⋃ c, range (M.curve 0 c))
    (hz : ∀ x ∈ z, ∀ i, ∀ p ∈ bandStrip, G i p ≠ x)
    (hv : (M.pair 0 1 (by decide)).VanishesOnPeriodic z) (hφ : M.IsMultiPeriodicDomain φ) :
    ∑ p ∈ z, φ p = 0 := by
  obtain ⟨c, ψ, hψ, hφψ⟩ := exists_isSplit_sub_bandWeight h.bands h.continuous h.periodic h.bound
    (isClosed_familySet M.isCurveFamily_curve 0)
    (dense_compl_iUnion_range (M.isCurveFamily_curve 0)) (h.isGraphSplit hφ) h.dense_clearAngles
  have hout : ∀ x, x ∉ (⋃ c, range (M.curve 0 c)) → (∀ i, ∀ p ∈ bandStrip, G i p ≠ x) →
      φ x = ψ x := fun x hxA hx => by
    obtain ⟨h0, hg⟩ := h.notMem_of_outside hx
    have hw : ∀ i j, bandWeight G i (f i j) x = 0 := fun i j => by
      rw [bandWeight, dif_neg]
      rintro ⟨p, hp, e⟩
      exact hx i p hp e
    simp [hφψ x hxA h0 hg, hw]
  rw [Finset.sum_congr rfl fun x hx => hout x (hzA x hx) (hz x hx)]
  rw [← h.core] at hψ
  refine hv ψ (isPeriodicDomain_of_isSplit hψ fun y hy => ?_)
  obtain ⟨m, rfl⟩ := hy
  rw [← hout _ (M.w_notMem m 0) (h.w_outside m)]
  exact (hφ 0).2.1 _ (mem_range_self m)

end IsBandFamilies

end FloerAnalysis.Isotopy
