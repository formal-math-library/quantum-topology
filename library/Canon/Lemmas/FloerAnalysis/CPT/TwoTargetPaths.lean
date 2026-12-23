/-
Short paths between nearby points that respect two subsets.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Short paths respecting two subsets

Let `X` be a neighbourhood retract of a normed space and let `Ta`, `Tb` be closed subsets whose
images have continuous retractions near them.  Then nearby points `p`, `q` of `X` are joined by
paths `τ ↦ h (s, τ, p, q)` that depend continuously on `s ∈ [0, 1]` and on the two points, are
constant for `p = q`, and stay in `Tb` for `s = 0` and in `Ta` for `s = 1` if both points lie
there.  With these paths, maps of a strip with edges on `Tb` and `Ta` that are close to each other
are homotopic through such maps.
-/

open Set Topology Filter unitInterval

namespace FloerAnalysis.CPT

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine point `(1 - τ) a + τ b`. -/
def affinePoint (τ : ℝ) (a b : V) : V := (1 - τ) • a + τ • b

/-- The correction that moves the affine segment from `a` to `b` by the map `ρ`, less the linear
interpolation of the corrections at its two ends. -/
def segmentCorrection (ρ : V → V) (τ : ℝ) (a b : V) : V :=
  ρ (affinePoint τ a b) - affinePoint τ a b - affinePoint τ (ρ a - a) (ρ b - b)

/-- The affine segment with both corrections, weighted by `s` and `1 - s`. -/
def mixedSegment (ρa ρb : V → V) (s τ : ℝ) (a b : V) : V :=
  affinePoint τ a b + s • segmentCorrection ρa τ a b + (1 - s) • segmentCorrection ρb τ a b

/-- The mixed segment starts at `a`. -/
theorem mixedSegment_zero (ρa ρb : V → V) (s : ℝ) (a b : V) : mixedSegment ρa ρb s 0 a b = a := by
  simp [mixedSegment, segmentCorrection, affinePoint]

/-- The mixed segment ends at `b`. -/
theorem mixedSegment_one (ρa ρb : V → V) (s : ℝ) (a b : V) : mixedSegment ρa ρb s 1 a b = b := by
  simp [mixedSegment, segmentCorrection, affinePoint]

/-- The mixed segment between equal points is constant. -/
theorem mixedSegment_self (ρa ρb : V → V) (s τ : ℝ) (a : V) :
    mixedSegment ρa ρb s τ a a = a := by
  have h : ∀ v : V, affinePoint τ v v = v := fun v => by
    rw [affinePoint, ← add_smul, sub_add_cancel, one_smul]
  simp [mixedSegment, segmentCorrection, h]

/-- At `s = 1`, for two points fixed by `ρa`, the mixed segment is the image under `ρa` of the
affine segment. -/
theorem mixedSegment_left (ρa ρb : V → V) (τ : ℝ) {a b : V} (ha : ρa a = a) (hb : ρa b = b) :
    mixedSegment ρa ρb 1 τ a b = ρa (affinePoint τ a b) := by
  simp [mixedSegment, segmentCorrection, affinePoint, ha, hb]

/-- At `s = 0`, for two points fixed by `ρb`, the mixed segment is the image under `ρb` of the
affine segment. -/
theorem mixedSegment_right (ρa ρb : V → V) (τ : ℝ) {a b : V} (ha : ρb a = a) (hb : ρb b = b) :
    mixedSegment ρa ρb 0 τ a b = ρb (affinePoint τ a b) := by
  simp [mixedSegment, segmentCorrection, affinePoint, ha, hb]

/-- A condition that is open and holds over a compact family above a point holds over the whole
family above all nearby points. -/
theorem isOpen_setOf_forall_mem {K A : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace A] {W : Set (K × A)} (hW : IsOpen W) : IsOpen {a | ∀ k, (k, a) ∈ W} := by
  refine isOpen_iff_eventually.2 fun a ha => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun a k => (k, a) ∈ W) (x₀ := a) fun k _ =>
      (continuous_snd.prodMk continuous_fst).continuousAt.eventually_mem
        (hW.mem_nhds (x := (k, a)) (ha k))
  filter_upwards [this] with b hb k using hb k (mem_univ k)

/-- **Short paths respecting two subsets.**  Let `e : X → V` be a map into a normed space with a
continuous left inverse on an open set around the image, and let `ρa`, `ρb` map open sets around
`e '' Ta`, `e '' Tb` into these images and fix the images pointwise.  Then on an open set `N`
around the diagonal there are paths `τ ↦ h (s, τ, p, q)` from `p` to `q`, continuous in all the
variables, constant for `p = q`, in `Tb` for `s = 0` and in `Ta` for `s = 1` when both ends are. -/
theorem exists_twoTargetPaths {e : X → V} (he : Continuous e) {r : V → X} {U : Set V}
    (hU : IsOpen U) (hr : ContinuousOn r U) (hmem : ∀ x, e x ∈ U) (hinv : ∀ x, r (e x) = x)
    {Ta Tb : Set X} (hTa : IsClosed Ta) (hTb : IsClosed Tb) (ρa ρb : C(V, V)) {Ua Ub : Set V}
    (hUa : IsOpen Ua) (hUb : IsOpen Ub) (haU : MapsTo e Ta Ua) (hbU : MapsTo e Tb Ub)
    (hρa : MapsTo ρa Ua (e '' Ta)) (hρb : MapsTo ρb Ub (e '' Tb))
    (hfa : ∀ x ∈ Ta, ρa (e x) = e x) (hfb : ∀ x ∈ Tb, ρb (e x) = e x) :
    ∃ (N : Set (X × X)) (h : I × I × X × X → X),
      IsOpen N ∧ (∀ x, (x, x) ∈ N) ∧ ContinuousOn h {a | a.2.2 ∈ N} ∧
      (∀ s p q, (p, q) ∈ N → h (s, 0, p, q) = p ∧ h (s, 1, p, q) = q) ∧
      (∀ s τ x, h (s, τ, x, x) = x) ∧
      (∀ τ p q, (p, q) ∈ N → p ∈ Tb → q ∈ Tb → h (0, τ, p, q) ∈ Tb) ∧
      ∀ τ p q, (p, q) ∈ N → p ∈ Ta → q ∈ Ta → h (1, τ, p, q) ∈ Ta := by
  have hGc : Continuous fun a : I × I × X × X =>
      mixedSegment ρa ρb (a.1 : ℝ) (a.2.1 : ℝ) (e a.2.2.1) (e a.2.2.2) := by
    unfold mixedSegment segmentCorrection affinePoint
    fun_prop
  have hLc : Continuous fun a : (I × I) × X × X =>
      affinePoint (a.1.2 : ℝ) (e a.2.1) (e a.2.2) := by
    unfold affinePoint
    fun_prop
  obtain ⟨W, hW⟩ : ∃ W : Set ((I × I) × X × X), W =
      {a | mixedSegment ρa ρb (a.1.1 : ℝ) (a.1.2 : ℝ) (e a.2.1) (e a.2.2) ∈ U} ∩
        ({a | affinePoint (a.1.2 : ℝ) (e a.2.1) (e a.2.2) ∈ Ua} ∪ {a | a.2.1 ∈ Taᶜ} ∪
          {a | a.2.2 ∈ Taᶜ}) ∩
        ({a | affinePoint (a.1.2 : ℝ) (e a.2.1) (e a.2.2) ∈ Ub} ∪ {a | a.2.1 ∈ Tbᶜ} ∪
          {a | a.2.2 ∈ Tbᶜ}) := ⟨_, rfl⟩
  have hWopen : IsOpen W := by
    rw [hW]
    refine ((hU.preimage ?_).inter ?_).inter ?_
    · exact hGc.comp (f := fun a : (I × I) × X × X => (a.1.1, a.1.2, a.2)) (by fun_prop)
    · exact ((hUa.preimage hLc).union (hTa.isOpen_compl.preimage (by fun_prop))).union
        (hTa.isOpen_compl.preimage (by fun_prop))
    · exact ((hUb.preimage hLc).union (hTb.isOpen_compl.preimage (by fun_prop))).union
        (hTb.isOpen_compl.preimage (by fun_prop))
  have hdiag : ∀ x : X, ∀ k : I × I, (k, x, x) ∈ W := by
    intro x k
    have hline : affinePoint (k.2 : ℝ) (e x) (e x) = e x := by
      rw [affinePoint, ← add_smul, sub_add_cancel, one_smul]
    rw [hW]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [mixedSegment_self, hmem x]
    · by_cases hx : x ∈ Ta
      · exact Or.inl (Or.inl (by simpa [hline] using haU hx))
      · exact Or.inl (Or.inr hx)
    · by_cases hx : x ∈ Tb
      · exact Or.inl (Or.inl (by simpa [hline] using hbU hx))
      · exact Or.inl (Or.inr hx)
  refine ⟨{a | ∀ k, (k, a) ∈ W},
    fun a => r (mixedSegment ρa ρb (a.1 : ℝ) (a.2.1 : ℝ) (e a.2.2.1) (e a.2.2.2)),
    isOpen_setOf_forall_mem hWopen, hdiag, ?_, ?_, ?_, ?_, ?_⟩
  · refine hr.comp hGc.continuousOn fun a ha => ?_
    have h := ha (a.1, a.2.1)
    rw [hW] at h
    exact h.1.1
  · intro s p q _
    simp [mixedSegment_zero, mixedSegment_one, hinv]
  · intro s τ x
    simp [mixedSegment_self, hinv]
  · intro τ p q hpq hp hq
    have h := hpq (0, τ)
    rw [hW] at h
    obtain (hL | hL) | hL := h.2
    · obtain ⟨x, hx, hxe⟩ := hρb hL
      simpa [mixedSegment_right _ _ _ (hfb p hp) (hfb q hq), ← hxe, hinv] using hx
    · exact absurd hp hL
    · exact absurd hq hL
  · intro τ p q hpq hp hq
    have h := hpq (1, τ)
    rw [hW] at h
    obtain (hL | hL) | hL := h.1.2
    · obtain ⟨x, hx, hxe⟩ := hρa hL
      simpa [mixedSegment_left _ _ _ (hfa p hp) (hfa q hq), ← hxe, hinv] using hx
    · exact absurd hp hL
    · exact absurd hq hL

end FloerAnalysis.CPT
