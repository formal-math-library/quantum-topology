/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerApplications.Based.TRI.MultiDiagramDomains
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.ISO.Step

/-!
# Domains of a band quadruple, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleDomains`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric Topology Filter Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based

open FloerAnalysis FloerAnalysis.Isotopy

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j : Fin n}

/-- The crossings of one family with the others have crossing charts. -/
theorem exists_isCrossingChart (i : Fin n) {p : D.Surface}
    (hp : p ∈ (⋃ c, range (D.curve i c)) ∩ ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) :
    ∃ c, Manifold3.IsCrossingChart univ (⋃ c, range (D.curve i c))
      (⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) p c := by
  obtain ⟨hpi, hpo⟩ := hp
  obtain ⟨j, hji, hpj⟩ := mem_iUnion₂.1 hpo
  obtain ⟨κ, δ, Ψ, h⟩ := exists_isCrossingData (i := i) (j := j) D.isCurveFamily_curve
    D.transverse
    (fun l₁ l₂ l₃ h₁ h₂ h₃ x hx₁ hx₂ hx₃ => by
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx₁
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx₂
      obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx₃
      exact (D.no_triple_point l₁ l₂ l₃ h₁ h₂ h₃ k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩)
    (Ne.symm hji) hpi hpj
  have hp0 := h.axes p h.mem_source
  refine ⟨_, CornerChart.isCrossingChart_onUniv h.target_eq h.mem_source
    (Complex.ext (hp0.2.1.1 hpj) (hp0.1.1 hpi)) fun x hx => ⟨(h.axes x hx).1, ?_⟩⟩
  refine ⟨fun hxo => ?_, fun hre => mem_biUnion hji ((h.axes x hx).2.1.2 hre)⟩
  obtain ⟨l, hli, hxl⟩ := mem_iUnion₂.1 hxo
  rcases eq_or_ne l j with rfl | hlj
  · exact (h.axes x hx).2.1.1 hxl
  · exact absurd hxl ((h.axes x hx).2.2 l hli hlj)

/-- A multi-periodic domain splits along each family and the union of the others. -/
theorem IsMultiPeriodicDomain.isSplit {D : MultiDiagram n} {φ : D.Surface → ℤ}
    (hφ : D.IsMultiPeriodicDomain φ) (i : Fin n) :
    IsSplit (⋃ c, range (D.curve i c)) (⋃ j ∈ {j | j ≠ i}, ⋃ c, range (D.curve j c)) φ := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact isSplit_of_isPeriodicDomain (isClosed_familySet D.isCurveFamily_curve i)
    ((Set.toFinite _).isClosed_biUnion fun l _ => isClosed_familySet D.isCurveFamily_curve l)
    (fun p hp => D.exists_isCrossingChart i hp) (hφ i)

/-- The negative of a multi-periodic domain is one. -/
theorem IsMultiPeriodicDomain.neg {D : MultiDiagram n} {φ : D.Surface → ℤ}
    (hφ : D.IsMultiPeriodicDomain φ) : D.IsMultiPeriodicDomain (-φ) := fun i => by
  refine isPeriodicDomain_of_isSplit (fun p => ?_) fun y hy => by simp [(hφ i).2.1 y hy]
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ.isSplit i p
  exact ⟨U, hU, hpU, -f, -g, hf.neg, hg.neg, fun x hx => by simp [hfg x hx, add_comm]⟩

/-- Two families meet in finitely many points. -/
theorem finite_inter {i j : Fin n} (h : i ≠ j) :
    ((⋃ c, range (D.curve i c)) ∩ ⋃ c, range (D.curve j c)).Finite :=
  finite_curves_inter (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.transverse i j h)

/-- **A periodic domain of a pair is multi-periodic.** -/
theorem isMultiPeriodicDomain_of_pair (h : i ≠ j) {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P) :
    D.IsMultiPeriodicDomain P := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set C : Fin n → Set D.Surface := fun m => ⋃ c, range (D.curve m c)
  have hsplit : IsSplit (C i) (C j) P := isSplit_of_isPeriodicDomain
    (isClosed_familySet D.isCurveFamily_curve i) (isClosed_familySet D.isCurveFamily_curve j)
    (fun y hy => exists_crossingChart (D.pair i j h) hy) hP
  intro l
  refine isPeriodicDomain_of_isSplit (fun p => ?_) hP.2.1
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hsplit p
  set O : Set D.Surface := ⋃ m ∈ {m | m ≠ l}, C m
  have hsub : ∀ m, m ≠ l → C m ⊆ O := fun m hm => subset_biUnion_of_mem (u := C) hm
  have hmono : ∀ {f : D.Surface → ℤ} {m}, m ≠ l → ContinuousOn f (U \ C m) →
      ContinuousOn f (U \ O) := fun hm hf => hf.mono (sdiff_subset_sdiff_right (hsub _ hm))
  by_cases hi : l = i
  · subst hi
    exact ⟨U, hU, hpU, f, g, hf, hmono h.symm hg, fun x hx =>
      hfg x ⟨hx.1, fun hx' => hx.2 (hx'.imp id fun hj => hsub j h.symm hj)⟩⟩
  by_cases hj : l = j
  · subst hj
    refine ⟨U, hU, hpU, g, f, hg, hmono h hf, fun x hx => ?_⟩
    rw [hfg x ⟨hx.1, fun hx' => hx.2 (hx'.symm.imp id fun hi' => hsub i h hi')⟩, add_comm]
  · exact ⟨U, hU, hpU, 0, fun x => f x + g x, continuousOn_const,
      (hmono (Ne.symm hi) hf).add (hmono (Ne.symm hj) hg), fun x hx => by
        rw [hfg x ⟨hx.1, fun hx' => hx.2 (Or.inr (hx'.elim (fun e => hsub i (Ne.symm hi) e)
          fun e => hsub j (Ne.symm hj) e))⟩]
        simp⟩

variable {D}

/-- The pairs of an admissible multi-diagram are admissible. -/
theorem IsAdmissible.pair (hD : D.IsAdmissible) (h : i ≠ j) : (D.pair i j h).IsAdmissible := by
  intro P hP hpos p hp
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))
  have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_familySet D.isCurveFamily_curve i).union
    (isClosed_familySet D.isCurveFamily_curve j))
  have hsub : ∀ x ∉ ⋃ l, ⋃ c, range (D.curve l c), x ∈ U := fun x hx =>
    ⟨mem_univ _, fun hm => hx (hm.elim (fun e => mem_iUnion.2 ⟨i, e⟩)
      fun e => mem_iUnion.2 ⟨j, e⟩)⟩
  by_contra hne
  obtain ⟨q, hq, hqD⟩ := D.dense_compl_curves.inter_open_nonempty _ hU.connectedComponentIn
    ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨-, r, hr, hneg⟩ := hD P (D.isMultiPeriodicDomain_of_pair h hP)
    ⟨q, hqD, by rwa [hP.1 p hp q hq]⟩
  exact absurd (hpos r (hsub r hr)) (not_le.2 hneg)

end MultiDiagram

namespace Isotopy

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

theorem eq_zero_of_nonneg {Q : Set M.Surface}
    (hQ : ∀ q ∈ Q, ∀ i, ∀ p ∈ bandStrip, G i p ≠ q)
    (hW : IsCircleWitness (range M.w) Q (M.curve 0) (M.curve 1)) (hφ : M.IsMultiPeriodicDomain φ)
    (hpos : ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), 0 ≤ φ p) {p : M.Surface}
    (hp : p ∉ ⋃ i, ⋃ c, range (M.curve i c)) : φ p = 0 := by
  have hall : ∀ i, p ∉ ⋃ c, range (M.curve i c) := fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
  have hb0 : (range M.w).Nonempty :=
    let ⟨m, _, _⟩ := M.component 0 p (hall 0)
    ⟨_, mem_range_self m⟩
  have : ConnectedSpace M.Surface := M.isOfType.connectedSpace
  refine h.bands.eq_zero_of_nonneg h.continuous h.periodic h.bound h.mean
    (isClosed_familySet M.isCurveFamily_curve 0)
    (dense_compl_iUnion_range (M.isCurveFamily_curve 0))
    h.dense_clearAngles (b := range M.w) (Q := Q) (fun x hx => ?_)
    (fun ψ hψ hψb hψQ x hxA hx0 => ?_)
    (h.isGraphSplit hφ) (fun y hy => (hφ 0).2.1 y hy) (fun x hxA hx0 hxg => hpos x ?_)
    (hall 0) (h.core ▸ hall 1) fun j => h.graph j ▸ hall _
  · rcases hx with hx | hx
    · obtain ⟨m, rfl⟩ := hx
      exact ⟨M.w_notMem m 0, h.w_outside m⟩
    · exact ⟨fun hm => disjoint_left.1 hW.1 (Or.inr hx) (Or.inl hm), hQ x hx⟩
  · rw [← h.core] at hψ hx0
    exact hW.split_eq_zero hb0
      (fun y hy => exists_crossingChart (M.pair 0 1 (by decide)) hy) hψ hψb hψQ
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

end IsBandFamilies

variable {D : BasedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- A band model gives families in bands. -/
theorem isBandFamilies_bandQuadruple {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']) :
    IsBandFamilies (bandQuadruple h) G fun _ j => wave (![u, u'] j) where
  bands := h.bands.isBandSystem
  continuous _ j := (contDiff_wave _).continuous
  periodic _ j := periodic_wave _
  bound _ j θ := by
    have hs := h.small j.succ
    fin_cases j <;> exact abs_lt.1 ((abs_wave_le _ θ).trans_lt (by simpa using hs))
  mean _ j := integral_wave _
  core := by
    refine iUnion_congr fun i => ?_
    show range (bandCurve G (![0, u, u'] 0) i) = _
    rw [Matrix.cons_val_zero, h.bands.range_bandCurve_zero]
  graph j := by
    refine iUnion_congr fun i => ?_
    fin_cases j
    · exact h.bands.range_bandCurve u i
    · exact h.bands.range_bandCurve u' i
  w_outside m i p hp e :=
    h.bands.notMem i p (abs_lt.2 hp.2) (Or.inl (Or.inl ⟨m, e.symm⟩))

/-- A band model is admissible. -/
theorem isAdmissible_bandQuadruple {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']) : (bandQuadruple h).IsAdmissible :=
  (isBandFamilies_bandQuadruple h).isAdmissible (Q := Q)
    (fun _ hq i p hp e => h.bands.notMem i p (abs_lt.2 hp.2) (Or.inr (e ▸ hq))) (by
      show IsCircleWitness (range D.w) Q D.lower (bandCurve G (![0, u, u'] 0))
      rw [Matrix.cons_val_zero]
      exact h.witness)

end Isotopy

end FarFloer.Based

end
