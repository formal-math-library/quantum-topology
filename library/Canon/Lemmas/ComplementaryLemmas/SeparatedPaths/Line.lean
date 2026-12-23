import Canon.Geometry.Manifold.MorseTheory.Compactification
import Canon.Lemmas.ComplementaryLemmas.ZPath.Regular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Z-paths on the trivial line bundle over the line

Let `f` be a function on the trivial line bundle over the line one of whose critical loci is the
section `w = c`. A Z-path with vertical ends from this section to a point over another point of the
base has three segments, unless it meets a critical locus from which no flow-line leaves. So there
is at most one such path up to reparametrisations of its segments.

## Main results

* `ComplementaryLemmas.reparam_of_injOn`: two embedded paths in a line with the same ends differ by a
  reparametrisation.
* `ComplementaryLemmas.equivalent_of_verticalEnds`: uniqueness of the Z-path.
* `ComplementaryLemmas.lineZPath`: the Z-path that moves along the section and then down a fibre.
-/

open Set Bundle Manifold
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas

/-- Two paths with the same ends that a real function `u` embeds in the line are reparametrisations
of each other, provided that `u` separates their points. -/
theorem reparam_of_injOn {X : Type*} {σ τ : PathSegment X} (u : X → ℝ) (hσ : σ.lo ≤ σ.hi)
    (hτ : τ.lo ≤ τ.hi) (hσc : ContinuousOn (fun t ↦ u (σ.toFun t)) (Icc σ.lo σ.hi))
    (hτc : ContinuousOn (fun t ↦ u (τ.toFun t)) (Icc τ.lo τ.hi))
    (hσi : InjOn (fun t ↦ u (σ.toFun t)) (Icc σ.lo σ.hi))
    (hτi : InjOn (fun t ↦ u (τ.toFun t)) (Icc τ.lo τ.hi))
    (hu : ∀ s ∈ Icc σ.lo σ.hi, ∀ t ∈ Icc τ.lo τ.hi,
      u (σ.toFun s) = u (τ.toFun t) → σ.toFun s = τ.toFun t)
    (hlo : σ.toFun σ.lo = τ.toFun τ.lo) (hhi : σ.toFun σ.hi = τ.toFun τ.hi) : σ.Reparam τ := by
  -- it is enough to treat the case of two increasing functions
  have key : ∀ v : X → ℝ, (∀ s ∈ Icc σ.lo σ.hi, ∀ t ∈ Icc τ.lo τ.hi,
      v (σ.toFun s) = v (τ.toFun t) → σ.toFun s = τ.toFun t) →
      ContinuousOn (fun t ↦ v (σ.toFun t)) (Icc σ.lo σ.hi) →
      ContinuousOn (fun t ↦ v (τ.toFun t)) (Icc τ.lo τ.hi) →
      StrictMonoOn (fun t ↦ v (σ.toFun t)) (Icc σ.lo σ.hi) →
      StrictMonoOn (fun t ↦ v (τ.toFun t)) (Icc τ.lo τ.hi) → σ.Reparam τ := by
    intro v hv hc hc' hm hm'
    have hlo' : v (σ.toFun σ.lo) = v (τ.toFun τ.lo) := congrArg v hlo
    have hhi' : v (σ.toFun σ.hi) = v (τ.toFun τ.hi) := congrArg v hhi
    have h₁ : ∀ t ∈ Icc τ.lo τ.hi, ∃ s ∈ Icc σ.lo σ.hi, v (σ.toFun s) = v (τ.toFun t) :=
      fun t ht ↦ intermediate_value_Icc hσ hc
        ⟨hlo'.le.trans (hm'.monotoneOn ⟨le_rfl, hτ⟩ ht ht.1),
          (hm'.monotoneOn ht ⟨hτ, le_rfl⟩ ht.2).trans hhi'.ge⟩
    choose! φ hφ hφv using h₁
    refine ⟨φ, fun s hs t ht hst ↦ ?_, ?_, fun t ht ↦ (hv _ (hφ t ht) t ht (hφv t ht)).symm⟩
    · refine (hm.lt_iff_lt (hφ s hs) (hφ t ht)).1 ?_
      show v (σ.toFun (φ s)) < v (σ.toFun (φ t))
      rw [hφv s hs, hφv t ht]
      exact hm' hs ht hst
    · refine Subset.antisymm (image_subset_iff.2 hφ) fun s hs ↦ ?_
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hτ hc'
        ⟨hlo'.ge.trans (hm.monotoneOn ⟨le_rfl, hσ⟩ hs hs.1),
          (hm.monotoneOn hs ⟨hσ, le_rfl⟩ hs.2).trans hhi'.le⟩
      exact ⟨t, ht, hm.injOn (hφ t ht) hs ((hφv t ht).trans hts)⟩
  have hconst : ∀ {a b : ℝ} (g : ℝ → ℝ), a = b → StrictMonoOn g (Icc a b) := by
    rintro a b g rfl s hs t ht hst
    rw [Icc_self, mem_singleton_iff] at hs ht
    exact absurd hst (by rw [hs, ht]; exact lt_irrefl a)
  have hlo' : u (σ.toFun σ.lo) = u (τ.toFun τ.lo) := congrArg u hlo
  have hhi' : u (σ.toFun σ.hi) = u (τ.toFun τ.hi) := congrArg u hhi
  rcases hσc.strictMonoOn_of_injOn_Icc' hσ hσi with hm | hm <;>
    rcases hτc.strictMonoOn_of_injOn_Icc' hτ hτi with hm' | hm'
  · exact key u hu hσc hτc hm hm'
  · have h₁ := hm.monotoneOn ⟨le_rfl, hσ⟩ ⟨hσ, le_rfl⟩ hσ
    have h₂ := hm'.antitoneOn ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    simp only [hlo', hhi'] at h₁
    exact key u hu hσc hτc hm
      (hconst _ (hτi ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ (le_antisymm h₁ h₂)))
  · have h₁ := hm.antitoneOn ⟨le_rfl, hσ⟩ ⟨hσ, le_rfl⟩ hσ
    have h₂ := hm'.monotoneOn ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    simp only [← hlo', ← hhi'] at h₂
    exact key u hu hσc hτc
      (hconst _ (hσi ⟨le_rfl, hσ⟩ ⟨hσ, le_rfl⟩ (le_antisymm h₂ h₁))) hm'
  · exact key (fun x ↦ -u x) (fun s hs t ht h ↦ hu s hs t ht (neg_injective h)) hσc.neg hτc.neg
      hm.neg hm'.neg

/-- The trivial line bundle. -/
abbrev LineBundle (B : Type*) : Type _ := TotalSpace ℝ (Bundle.Trivial B ℝ)

/-- The coordinate in the fibre is continuous. -/
theorem LineBundle.continuous_snd {B : Type*} [TopologicalSpace B] :
    Continuous fun x : LineBundle B ↦ (x.2 : ℝ) :=
  (Bundle.Trivial.homeomorphProd B ℝ).continuous.snd

/-- The point of the bundle with two given coordinates depends continuously on them. -/
theorem LineBundle.continuous_mk {B : Type*} [TopologicalSpace B] :
    Continuous fun p : B × ℝ ↦ (⟨p.1, p.2⟩ : LineBundle B) :=
  (Bundle.Trivial.homeomorphProd B ℝ).symm.continuous

/-- Points of the bundle are equal when both coordinates are. -/
theorem LineBundle.ext {B : Type*} {x y : LineBundle B} (h₁ : x.proj = y.proj)
    (h₂ : (x.2 : ℝ) = y.2) : x = y := by
  cases x
  cases y
  cases h₁
  cases h₂
  rfl

section Uniqueness

variable {f ξ : LineBundle ℝ → ℝ} {h : ℝ → ℝ} {η : (b : ℝ) → TangentSpace 𝓘(ℝ) b}
  {x y : LineBundle ℝ} {c d : ℝ}

/-- The segments of a Z-path are embedded. -/
theorem isEmbedding_seg {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {f : TotalSpace F E → ℝ}
    {ξ : TotalSpace F E → F} {h : B → ℝ} {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E}
    (γ : ZPath J f ξ h η x y) (i : Fin γ.n) : (γ.seg i).IsEmbedding := by
  cases hv : γ.vertical i
  · exact (γ.horizontal i hv).1.1
  · exact (γ.flowLine i hv).1.1.1

/-- Horizontal segments keep the coordinate in the fibre, if the critical loci lie over two
values. -/
theorem snd_eq_of_horizontal {B : Type*} [TopologicalSpace B] {f : LineBundle B → ℝ}
    (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    {σ : PathSegment (LineBundle B)} (hσ : σ.IsHorizontal f) {s t : ℝ} (hs : s ∈ Icc σ.lo σ.hi)
    (ht : t ∈ Icc σ.lo σ.hi) : ((σ.toFun s).2 : ℝ) = (σ.toFun t).2 := by
  obtain ⟨⟨-, hc, -⟩, p, ⟨z, -, rfl⟩, hm⟩ := hσ
  have hconn : IsPreconnected ((fun t ↦ ((σ.toFun t).2 : ℝ)) '' Icc σ.lo σ.hi) :=
    isPreconnected_Icc.image _ (LineBundle.continuous_snd.comp_continuousOn hc)
  have hsub : ((fun t ↦ ((σ.toFun t).2 : ℝ)) '' Icc σ.lo σ.hi) ⊆ {c, d} := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf _ (connectedComponentIn_subset _ _ (hm ht))
  have hfin := (Set.toFinite {c, d}).subset hsub
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (Icc_infinite hlt) (hfin.subset (hconn.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩))
  · exact (Icc_infinite hlt) (hfin.subset (hconn.Icc_subset ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩))

/-- The segments of a Z-path with a vertical first segment are vertical and horizontal in turn. -/
theorem vertical_eq_decide (γ : ZPath 𝓘(ℝ) f ξ h η x y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true) :
    ∀ (j : ℕ) (hj : j < γ.n), γ.vertical ⟨j, hj⟩ = decide (Even j)
  | 0, _ => by simpa using h0
  | j + 1, hj => by
    rw [γ.alternate ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl, vertical_eq_decide γ h0 j (by omega)]
    by_cases hj : Even j <;> simp [hj, Nat.even_add_one]

/-- A Z-path that starts on the section `w = c` stays on it up to the beginning of its last segment,
if it does not end on `w = d`, if the critical points lie on the two sections, and if no flow-line
leaves from those on the second one. -/
theorem snd_lo_eq (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (hd : ∀ σ : PathSegment (LineBundle ℝ), σ.IsFlowLine ξ → σ.toFun σ.lo ∈ fiberwiseCriticalSet f →
      ((σ.toFun σ.lo).2 : ℝ) = d → σ.lo = σ.hi)
    (hx : (x.2 : ℝ) = c) (hy : (y.2 : ℝ) ≠ d) (γ : ZPath 𝓘(ℝ) f ξ h η x y) (i : ℕ)
    (hi : i < γ.n) : (((γ.seg ⟨i, hi⟩).toFun (γ.seg ⟨i, hi⟩).lo).2 : ℝ) = c := by
  have hmem : ∀ i : Fin γ.n, γ.vertical i = false → ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      (γ.seg i).toFun t ∈ fiberwiseCriticalSet f := by
    intro i hv t ht
    obtain ⟨-, p, ⟨z, -, rfl⟩, hm⟩ := (γ.horizontal i hv).1
    exact connectedComponentIn_subset _ _ (hm ht)
  have hcrit : ∀ (i : ℕ) (hi : i + 1 < γ.n),
      (γ.seg ⟨i + 1, hi⟩).toFun (γ.seg ⟨i + 1, hi⟩).lo ∈ fiberwiseCriticalSet f := by
    intro i hi
    cases hv : γ.vertical ⟨i + 1, hi⟩
    · exact hmem _ hv _ ⟨le_rfl, (isEmbedding_seg γ _).1⟩
    · have hv' := γ.alternate ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [hv, eq_comm, Bool.not_eq_true'] at hv'
      rw [← γ.chain ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl]
      exact hmem _ hv' _ ⟨(isEmbedding_seg γ _).1, le_rfl⟩
  have hstay : ∀ (k i : ℕ) (hi : i < γ.n), i + k + 1 = γ.n →
      (γ.seg ⟨i, hi⟩).toFun (γ.seg ⟨i, hi⟩).lo ∈ fiberwiseCriticalSet f →
      (((γ.seg ⟨i, hi⟩).toFun (γ.seg ⟨i, hi⟩).lo).2 : ℝ) = d → (y.2 : ℝ) = d := by
    intro k
    induction k with
    | zero =>
      intro i hi hn hc hw
      rw [← γ.finish ⟨i, hi⟩ (by simpa using hn), ← hw]
      cases hv : γ.vertical ⟨i, hi⟩
      · exact snd_eq_of_horizontal hf (γ.horizontal _ hv).1 ⟨(isEmbedding_seg γ _).1, le_rfl⟩
          ⟨le_rfl, (isEmbedding_seg γ _).1⟩
      · rw [← hd _ (γ.flowLine _ hv).1 hc hw]
    | succ k ih =>
      intro i hi hn hc hw
      refine ih (i + 1) (by omega) (by omega) (hcrit i (by omega)) ?_
      rw [← γ.chain ⟨i, hi⟩ ⟨i + 1, by omega⟩ rfl, ← hw]
      cases hv : γ.vertical ⟨i, hi⟩
      · exact snd_eq_of_horizontal hf (γ.horizontal _ hv).1 ⟨(isEmbedding_seg γ _).1, le_rfl⟩
          ⟨le_rfl, (isEmbedding_seg γ _).1⟩
      · rw [← hd _ (γ.flowLine _ hv).1 hc hw]
  cases i with
  | zero => rw [γ.start ⟨0, hi⟩ rfl, hx]
  | succ i =>
    exact (hf _ (hcrit i hi)).resolve_right fun hw ↦
      hy (hstay (γ.n - (i + 1) - 1) (i + 1) hi (by omega) (hcrit i hi) hw)

/-- Vertical segments before the last one are constant. -/
theorem lo_eq_hi_of_vertical (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (hd : ∀ σ : PathSegment (LineBundle ℝ), σ.IsFlowLine ξ → σ.toFun σ.lo ∈ fiberwiseCriticalSet f →
      ((σ.toFun σ.lo).2 : ℝ) = d → σ.lo = σ.hi)
    (hx : (x.2 : ℝ) = c) (hy : (y.2 : ℝ) ≠ d) (γ : ZPath 𝓘(ℝ) f ξ h η x y) (i : ℕ)
    (hi : i + 1 < γ.n) (hv : γ.vertical ⟨i, by omega⟩ = true) :
    (γ.seg ⟨i, by omega⟩).lo = (γ.seg ⟨i, by omega⟩).hi := by
  obtain ⟨⟨⟨hle, -, hinj⟩, b, hb⟩, -⟩ := (γ.flowLine _ hv).1
  have h₁ := snd_lo_eq hf hd hx hy γ i (by omega)
  have h₂ := snd_lo_eq hf hd hx hy γ (i + 1) hi
  rw [← γ.chain ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl] at h₂
  exact hinj ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ (LineBundle.ext
    ((hb _ ⟨le_rfl, hle⟩).trans (hb _ ⟨hle, le_rfl⟩).symm) (h₁.trans h₂.symm))

/-- A Z-path with vertical ends from the section `w = c` to a point over another point of the base
has three segments. -/
theorem n_eq_three (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (hd : ∀ σ : PathSegment (LineBundle ℝ), σ.IsFlowLine ξ → σ.toFun σ.lo ∈ fiberwiseCriticalSet f →
      ((σ.toFun σ.lo).2 : ℝ) = d → σ.lo = σ.hi)
    (hx : (x.2 : ℝ) = c) (hy : (y.2 : ℝ) ≠ d) (hxy : x.proj ≠ y.proj)
    (γ : ZPath 𝓘(ℝ) f ξ h η x y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true) : γ.n = 3 := by
  have hpar := vertical_eq_decide γ h0
  have hodd : Even (γ.n - 1) := by
    have := hpar (γ.n - 1) (Nat.sub_lt γ.pos one_pos)
    rw [h1] at this
    simpa using this.symm
  have hpos := γ.pos
  by_contra hn
  rcases (by rcases hodd with ⟨k, hk⟩; omega : γ.n = 1 ∨ 3 < γ.n) with h | h
  · obtain ⟨⟨⟨hle, -, -⟩, b, hb⟩, -⟩ := (γ.flowLine ⟨0, hpos⟩ h0).1
    exact hxy ((congrArg TotalSpace.proj (γ.start ⟨0, hpos⟩ rfl)).symm.trans
      ((hb _ ⟨le_rfl, hle⟩).trans ((hb _ ⟨hle, le_rfl⟩).symm.trans
        (congrArg TotalSpace.proj (γ.finish ⟨0, hpos⟩ (by simp [h]))))))
  · have hv : γ.vertical ⟨2, by omega⟩ = true := by rw [hpar]; rfl
    exact ((γ.flowLine _ hv).2 (by simp) (by simp; omega)).ne
      (lo_eq_hi_of_vertical hf hd hx hy γ 2 (by omega) hv)

/-- Two Z-paths with vertical ends from the section `w = c` to a point over another point of the
base are equivalent. -/
theorem equivalent_of_verticalEnds
    (hf : ∀ z ∈ fiberwiseCriticalSet f, (z.2 : ℝ) = c ∨ (z.2 : ℝ) = d)
    (hd : ∀ σ : PathSegment (LineBundle ℝ), σ.IsFlowLine ξ → σ.toFun σ.lo ∈ fiberwiseCriticalSet f →
      ((σ.toFun σ.lo).2 : ℝ) = d → σ.lo = σ.hi)
    (hx : (x.2 : ℝ) = c) (hy : (y.2 : ℝ) ≠ d) (hxy : x.proj ≠ y.proj)
    (γ γ' : ZPath 𝓘(ℝ) f ξ h η x y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true)
    (h0' : γ'.vertical ⟨0, γ'.pos⟩ = true)
    (h1' : γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true) : γ.Equivalent γ' := by
  have hn := n_eq_three hf hd hx hy hxy γ h0 h1
  have hn' := n_eq_three hf hd hx hy hxy γ' h0' h1'
  have hcp : Continuous fun z : LineBundle ℝ ↦ z.proj := FiberBundle.continuous_proj ℝ _
  -- the beginning and the end of every segment
  have hs : ∀ γ : ZPath 𝓘(ℝ) f ξ h η x y, ∀ hn : γ.n = 3, γ.vertical ⟨0, γ.pos⟩ = true →
      ((γ.seg ⟨0, by omega⟩).lo = (γ.seg ⟨0, by omega⟩).hi ∧
        (γ.seg ⟨0, by omega⟩).toFun (γ.seg ⟨0, by omega⟩).lo = x) ∧
      ((γ.seg ⟨1, by omega⟩).toFun (γ.seg ⟨1, by omega⟩).lo = x ∧
        (γ.seg ⟨1, by omega⟩).toFun (γ.seg ⟨1, by omega⟩).hi = ⟨y.proj, c⟩) ∧
      ((γ.seg ⟨2, by omega⟩).toFun (γ.seg ⟨2, by omega⟩).lo = ⟨y.proj, c⟩ ∧
        (γ.seg ⟨2, by omega⟩).toFun (γ.seg ⟨2, by omega⟩).hi = y) := by
    intro γ hn h0
    have hlo := lo_eq_hi_of_vertical hf hd hx hy γ 0 (by omega) h0
    have hst := γ.start ⟨0, by omega⟩ rfl
    have h01 := γ.chain ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    have h12 := γ.chain ⟨1, by omega⟩ ⟨2, by omega⟩ rfl
    have hfi := γ.finish ⟨2, by omega⟩ (by simp [hn])
    have hv : γ.vertical ⟨2, by omega⟩ = true := by rw [vertical_eq_decide γ h0]; rfl
    obtain ⟨⟨⟨hle, -, -⟩, b, hb⟩, -⟩ := (γ.flowLine _ hv).1
    have h2 : (γ.seg ⟨2, by omega⟩).toFun (γ.seg ⟨2, by omega⟩).lo = (⟨y.proj, c⟩ : LineBundle ℝ) :=
      LineBundle.ext ((hb _ ⟨le_rfl, hle⟩).trans ((hb _ ⟨hle, le_rfl⟩).symm.trans (by rw [hfi])))
        (snd_lo_eq hf hd hx hy γ 2 (by omega))
    exact ⟨⟨hlo, hst⟩, ⟨by rw [← h01, ← hlo, hst], by rw [h12, h2]⟩, h2, hfi⟩
  obtain ⟨⟨a₀, b₀⟩, ⟨a₁, b₁⟩, a₂, b₂⟩ := hs γ hn h0
  obtain ⟨⟨a₀', b₀'⟩, ⟨a₁', b₁'⟩, a₂', b₂'⟩ := hs γ' hn' h0'
  refine ⟨hn.trans hn'.symm, fun ⟨i, hi⟩ ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp only [Fin.cast_mk]
  · have hc : ∀ {σ : PathSegment (LineBundle ℝ)}, σ.lo = σ.hi → (Icc σ.lo σ.hi).Subsingleton :=
      fun h ↦ by rw [h, Icc_self]; exact subsingleton_singleton
    refine reparam_of_injOn (fun z ↦ z.2) a₀.le a₀'.le ((hc a₀).continuousOn _)
      ((hc a₀').continuousOn _)
      ((hc a₀).injOn _) ((hc a₀').injOn _) (fun s hs t ht _ ↦ ?_) (b₀.trans b₀'.symm)
      (by rw [← a₀, ← a₀', b₀, b₀'])
    rw [hc a₀ hs ⟨le_rfl, a₀.le⟩, hc a₀' ht ⟨le_rfl, a₀'.le⟩, b₀, b₀']
  · have hv : ∀ γ : ZPath 𝓘(ℝ) f ξ h η x y, ∀ hn : γ.n = 3, γ.vertical ⟨0, γ.pos⟩ = true →
        γ.vertical ⟨1, by omega⟩ = false := fun γ hn h0 ↦ by rw [vertical_eq_decide γ h0]; rfl
    have e := isEmbedding_seg γ ⟨1, by omega⟩
    have e' := isEmbedding_seg γ' ⟨1, by omega⟩
    have hc : ∀ t ∈ Icc (γ.seg ⟨1, by omega⟩).lo (γ.seg ⟨1, by omega⟩).hi,
        (((γ.seg ⟨1, by omega⟩).toFun t).2 : ℝ) = c := fun t ht ↦
      (snd_eq_of_horizontal hf (γ.horizontal _ (hv γ hn h0)).1 ht ⟨le_rfl, e.1⟩).trans
        (by rw [a₁, hx])
    have hc' : ∀ t ∈ Icc (γ'.seg ⟨1, by omega⟩).lo (γ'.seg ⟨1, by omega⟩).hi,
        (((γ'.seg ⟨1, by omega⟩).toFun t).2 : ℝ) = c := fun t ht ↦
      (snd_eq_of_horizontal hf (γ'.horizontal _ (hv γ' hn' h0')).1 ht ⟨le_rfl, e'.1⟩).trans
        (by rw [a₁', hx])
    exact reparam_of_injOn (fun z ↦ z.proj) e.1 e'.1 (hcp.comp_continuousOn e.2.1)
      (hcp.comp_continuousOn e'.2.1)
      (fun s hs t ht hst ↦ e.2.2 hs ht (LineBundle.ext hst ((hc s hs).trans (hc t ht).symm)))
      (fun s hs t ht hst ↦ e'.2.2 hs ht (LineBundle.ext hst ((hc' s hs).trans (hc' t ht).symm)))
      (fun s hs t ht hst ↦ LineBundle.ext hst ((hc s hs).trans (hc' t ht).symm))
      (a₁.trans a₁'.symm) (b₁.trans b₁'.symm)
  · have hv : ∀ γ : ZPath 𝓘(ℝ) f ξ h η x y, ∀ hn : γ.n = 3, γ.vertical ⟨0, γ.pos⟩ = true →
        γ.vertical ⟨2, by omega⟩ = true := fun γ hn h0 ↦ by rw [vertical_eq_decide γ h0]; rfl
    have e := isEmbedding_seg γ ⟨2, by omega⟩
    have e' := isEmbedding_seg γ' ⟨2, by omega⟩
    obtain ⟨⟨-, b, hb⟩, -⟩ := (γ.flowLine _ (hv γ hn h0)).1
    obtain ⟨⟨-, b', hb'⟩, -⟩ := (γ'.flowLine _ (hv γ' hn' h0')).1
    have hbb : b = b' := (hb _ ⟨le_rfl, e.1⟩).symm.trans
      ((congrArg TotalSpace.proj (a₂.trans a₂'.symm)).trans (hb' _ ⟨le_rfl, e'.1⟩))
    exact reparam_of_injOn (fun z ↦ z.2) e.1 e'.1
      (LineBundle.continuous_snd.comp_continuousOn e.2.1)
      (LineBundle.continuous_snd.comp_continuousOn e'.2.1)
      (fun s hs t ht hst ↦ e.2.2 hs ht (LineBundle.ext ((hb s hs).trans (hb t ht).symm) hst))
      (fun s hs t ht hst ↦ e'.2.2 hs ht (LineBundle.ext ((hb' s hs).trans (hb' t ht).symm) hst))
      (fun s hs t ht hst ↦ LineBundle.ext ((hb s hs).trans (hbb.trans (hb' t ht).symm)) hst)
      (a₂.trans a₂'.symm) (b₂.trans b₂'.symm)

end Uniqueness

section Existence

variable {f ξ : LineBundle ℝ → ℝ} {a b c w : ℝ}

/-- The segment in the fibre over `b` that runs with unit speed from `c` to `w`. -/
def fibreSegment {B : Type*} (b : B) (c w : ℝ) : PathSegment (LineBundle B) :=
  ⟨0, |w - c|, fun t ↦ ⟨b, c + SignType.sign (w - c) * t⟩⟩

/-- The segment on the section `w = c` that runs with unit speed from `a` down to `b`. -/
def sectionSegment (a b c : ℝ) : PathSegment (LineBundle ℝ) := ⟨0, a - b, fun t ↦ ⟨a - t, c⟩⟩

/-- The beginning of the segment in a fibre. -/
theorem fibreSegment_lo {B : Type*} (b : B) (c w : ℝ) :
    (fibreSegment b c w).toFun (fibreSegment b c w).lo = ⟨b, c⟩ :=
  LineBundle.ext rfl (by show c + SignType.sign (w - c) * 0 = c; ring)

/-- The end of the segment in a fibre. -/
theorem fibreSegment_hi {B : Type*} (b : B) (c w : ℝ) :
    (fibreSegment b c w).toFun (fibreSegment b c w).hi = ⟨b, w⟩ := by
  refine LineBundle.ext rfl ?_
  show c + SignType.sign (w - c) * |w - c| = w
  rw [sign_mul_abs]
  ring

/-- The end of the segment on the section. -/
theorem sectionSegment_hi (a b c : ℝ) :
    (sectionSegment a b c).toFun (sectionSegment a b c).hi = ⟨b, c⟩ :=
  LineBundle.ext (sub_sub_cancel a b) rfl

/-- The segment in a fibre is a flow-line of `-ξ`, if `ξ` points to its beginning. -/
theorem isFlowLine_fibreSegment {B : Type*} [TopologicalSpace B] {ξ : LineBundle B → ℝ} {b : B}
    (hξ : ∀ t ∈ Ioo 0 |w - c|,
    ξ ⟨b, c + SignType.sign (w - c) * t⟩ * SignType.sign (w - c) < 0) :
    (fibreSegment b c w).IsFlowLine ξ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ c + SignType.sign (w - c) * t)
      (SignType.sign (w - c) : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul ((SignType.sign (w - c) : SignType) : ℝ)).const_add c
  refine ⟨⟨⟨abs_nonneg _, ?_, fun s hs t ht hst ↦ ?_⟩, b, fun _ _ ↦ rfl⟩,
    PathSegment.isRegular_of_hasDerivAt (contDiff_const.add (contDiff_const.mul contDiff_id))
      (fun t _ ↦ hd t) fun h _ _ ↦ ?_, fun t ht ↦ ?_⟩
  · exact (LineBundle.continuous_mk.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  · have h : c + SignType.sign (w - c) * s = c + SignType.sign (w - c) * t :=
      congrArg (fun z : LineBundle B ↦ (z.2 : ℝ)) hst
    rcases eq_or_ne w c with rfl | hw
    · have h0 : ∀ r ∈ Icc (0 : ℝ) |w - w|, r = 0 := fun r hr ↦
        le_antisymm (hr.2.trans (by simp)) hr.1
      exact (h0 s hs).trans (h0 t ht).symm
    · have hs : ((SignType.sign (w - c) : SignType) : ℝ) ≠ 0 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.2 hw) with h | h <;> simp [h]
      exact mul_left_cancel₀ hs (add_left_cancel h)
  · rcases lt_or_gt_of_ne (abs_pos.1 h) with h | h <;> simp [h]
  · have h := hξ t ht
    have hne : ξ ⟨b, c + SignType.sign (w - c) * t⟩ ≠ 0 := left_ne_zero_of_mul h.ne
    refine ⟨-(SignType.sign (w - c) / ξ ⟨b, c + SignType.sign (w - c) * t⟩), ?_, ?_⟩
    · rw [neg_pos]
      rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [div_neg_of_neg_of_pos h₂ h₁, div_neg_of_pos_of_neg h₂ h₁]
    · show HasDerivAt (fun t : ℝ ↦ c + SignType.sign (w - c) * t)
        (-(-(SignType.sign (w - c) / ξ ⟨b, c + SignType.sign (w - c) * t⟩) *
          ξ ⟨b, c + SignType.sign (w - c) * t⟩)) t
      rw [neg_mul, neg_neg, div_mul_cancel₀ _ hne]
      exact hd t

/-- The segment on the section runs inside a critical locus. -/
theorem isHorizontal_sectionSegment (hab : b ≤ a)
    (hc : ∀ s : ℝ, (⟨s, c⟩ : LineBundle ℝ) ∈ fiberwiseCriticalSet f) :
    (sectionSegment a b c).IsHorizontal f := by
  have hcont : Continuous fun s : ℝ ↦ (⟨s, c⟩ : LineBundle ℝ) :=
    LineBundle.continuous_mk.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨sub_nonneg.2 hab, (hcont.comp (continuous_const.sub continuous_id)).continuousOn,
    fun s _ t _ hst ↦ ?_⟩, _, ⟨⟨a, c⟩, hc a, rfl⟩, fun t _ ↦
      (isPreconnected_range hcont).subset_connectedComponentIn ⟨a, rfl⟩ (range_subset_iff.2 hc)
        ⟨a - t, rfl⟩⟩
  have h : a - s = a - t := congrArg TotalSpace.proj hst
  linarith

/-- The segment on the section runs along a flow-line of `-η` in the base. -/
theorem isBaseFlowLine_sectionSegment {η : ℝ → ℝ} (hab : b < a) (hη : ∀ s ∈ Ioo b a, 0 < η s) :
    PathSegment.IsBaseFlowLine 𝓘(ℝ) η ⟨(sectionSegment a b c).lo, (sectionSegment a b c).hi,
      fun t ↦ ((sectionSegment a b c).toFun t).proj⟩ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ a - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub a
  refine ⟨sub_pos.2 hab, ⟨sub_nonneg.2 hab.le, (continuous_const.sub continuous_id).continuousOn,
    fun s _ t _ hst ↦ sub_right_injective hst⟩,
    PathSegment.isRegular_of_hasDerivAt (contDiff_const.sub contDiff_id) (fun t _ ↦ hd t)
      fun _ _ _ ↦ by norm_num, fun t ht ↦ ?_⟩
  have ht' : 0 < t ∧ t < a - b := ht
  have h := hη (a - t) ⟨by linarith, by linarith⟩
  refine ⟨(η (a - t))⁻¹, inv_pos.2 h, hasMFDerivAt_iff_hasFDerivAt.2
    (?_ : HasDerivAt (fun t : ℝ ↦ a - t) (-((η (a - t))⁻¹ * η (a - t))) t)⟩
  rw [inv_mul_cancel₀ h.ne']
  exact hd t

/-- The Z-path that runs along the section `w = c` from `a` down to `b` and then in the fibre over
`b` from `c` to `w`. Its first segment is constant. -/
def lineZPath {η : ℝ → ℝ} (hab : b < a) (hη : ∀ s ∈ Ioo b a, 0 < η s)
    (hc : ∀ s : ℝ, (⟨s, c⟩ : LineBundle ℝ) ∈ fiberwiseCriticalSet f)
    (hf : f ⟨b, w⟩ ≤ f ⟨b, c⟩) (hξ : ∀ t ∈ Ioo 0 |w - c|,
      ξ ⟨b, c + SignType.sign (w - c) * t⟩ * SignType.sign (w - c) < 0) :
    ZPath 𝓘(ℝ) f ξ id η ⟨a, c⟩ ⟨b, w⟩ where
  n := 3
  seg := ![fibreSegment a c c, sectionSegment a b c, fibreSegment b c w]
  vertical := ![true, false, true]
  pos := three_pos
  descending i := by
    fin_cases i
    · exact (congrArg f (fibreSegment_hi a c c)).le.trans (congrArg f (fibreSegment_lo a c c)).ge
    · show a - (a - b) ≤ a - 0
      linarith
    · exact (congrArg f (fibreSegment_hi b c w)).le.trans
        (hf.trans (congrArg f (fibreSegment_lo b c w)).ge)
  start i hi := by
    obtain rfl : i = 0 := Fin.ext hi
    exact fibreSegment_lo a c c
  finish i hi := by
    obtain rfl : i = 2 := Fin.ext (by simpa using hi)
    exact fibreSegment_hi b c w
  chain i j hij := by
    have h₁ : (fibreSegment a c c).toFun (fibreSegment a c c).hi =
        (sectionSegment a b c).toFun (sectionSegment a b c).lo :=
      (fibreSegment_hi a c c).trans (LineBundle.ext (sub_zero a).symm rfl)
    have h₂ : (sectionSegment a b c).toFun (sectionSegment a b c).hi =
        (fibreSegment b c w).toFun (fibreSegment b c w).lo :=
      (sectionSegment_hi a b c).trans (fibreSegment_lo b c w).symm
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | simp at hij
  alternate i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  flowLine i hi := by
    fin_cases i
    · exact ⟨isFlowLine_fibreSegment fun t ht ↦ absurd (ht.1.trans ht.2) (by simp), fun h ↦
        absurd rfl h⟩
    · exact absurd hi (by decide)
    · exact ⟨isFlowLine_fibreSegment hξ, fun _ h ↦ absurd rfl h⟩
  horizontal i hi := by
    fin_cases i
    · exact absurd hi (by decide)
    · exact ⟨isHorizontal_sectionSegment hab.le hc, sub_pos.2 hab,
        isBaseFlowLine_sectionSegment hab hη⟩
    · exact absurd hi (by decide)
  single i hi := absurd hi (by decide)

end Existence

/-- No flow-line of `-ξ` leaves the section `w = d`, if `ξ` points away from it nearby. -/
theorem lo_eq_hi_of_attracting {B : Type*} [TopologicalSpace B] {ξ : LineBundle B → ℝ} {d : ℝ}
    (hξ : ∀ z : LineBundle B, |(z.2 : ℝ) - d| < 1 → 0 ≤ ξ z * (z.2 - d))
    {σ : PathSegment (LineBundle B)}
    (hσ : σ.IsFlowLine ξ) (hd : ((σ.toFun σ.lo).2 : ℝ) = d) : σ.lo = σ.hi := by
  obtain ⟨⟨⟨hle, hc, hinj⟩, b, hb⟩, -, hder⟩ := hσ
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have hg : ContinuousOn (fun t ↦ ((σ.toFun t).2 : ℝ) - d) (Icc σ.lo σ.hi) :=
    (LineBundle.continuous_snd.comp_continuousOn hc).sub continuousOn_const
  -- a short piece of the segment stays close to the section
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ t ∈ Icc σ.lo σ.hi, t < σ.lo + ε →
      |((σ.toFun t).2 : ℝ) - d| < 1 := by
    have := Metric.continuousWithinAt_iff.1 (hg σ.lo ⟨le_rfl, hle⟩) 1 one_pos
    obtain ⟨ε, hε, h⟩ := this
    refine ⟨ε, hε, fun t ht hlt ↦ ?_⟩
    have := h ht (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith)
    simpa [Real.dist_eq, hd] using this
  obtain ⟨s, hs₀, hs₁⟩ : ∃ s, σ.lo < s ∧ s < min σ.hi (σ.lo + ε) :=
    exists_between (lt_min hlt (by linarith))
  have hs : s < σ.hi := hs₁.trans_le (min_le_left _ _)
  have hanti : AntitoneOn (fun t ↦ (((σ.toFun t).2 : ℝ) - d) ^ 2) (Icc σ.lo s) := by
    have hD : ∀ t ∈ Ioo σ.lo s, ∃ r ≤ 0,
        HasDerivAt (fun t ↦ (((σ.toFun t).2 : ℝ) - d) ^ 2) r t := by
      intro t ht
      obtain ⟨C, hC, h⟩ := hder t ⟨ht.1, ht.2.trans hs⟩
      have h' : HasDerivAt (fun t ↦ ((σ.toFun t).2 : ℝ)) (-(C * ξ (σ.toFun t))) t := h
      refine ⟨_, ?_, (h'.sub_const d).pow 2⟩
      have := mul_nonneg hC.le (hξ (σ.toFun t) (hnear t ⟨ht.1.le, (ht.2.trans hs).le⟩
        (ht.2.trans (hs₁.trans_le (min_le_right _ _)))))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      nlinarith
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((hg.mono (Icc_subset_Icc_right hs.le)).pow 2) ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      obtain ⟨r, -, h⟩ := hD t ht
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨r, hr, h⟩ := hD t ht
      rw [h.deriv]
      exact hr
  have h₀ := hanti ⟨le_rfl, hs₀.le⟩ ⟨hs₀.le, le_rfl⟩ hs₀.le
  simp only [hd, sub_self] at h₀
  have h₁ : ((σ.toFun s).2 : ℝ) - d = 0 := by nlinarith [sq_nonneg (((σ.toFun s).2 : ℝ) - d)]
  exact hs₀.ne (hinj ⟨le_rfl, hle⟩ ⟨hs₀.le, hs.le⟩ (LineBundle.ext
    ((hb _ ⟨le_rfl, hle⟩).trans (hb _ ⟨hs₀.le, hs.le⟩).symm) (hd.trans (sub_eq_zero.1 h₁).symm)))

end ComplementaryLemmas
