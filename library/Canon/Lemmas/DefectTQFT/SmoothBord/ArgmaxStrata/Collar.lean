/-
The strata of the largest functions along a collar.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Product
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Reverse
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.OrientedStratified.OpenProduct
import Canon.Lemmas.OrientedStratified.RevProduct

/-!
# Strata of the largest functions along a collar

If functions on an oriented manifold `N` of dimension `n + 1` are, along a collar
`M × [0, ∞) → N`, those on `M`, then in the interior of the collar the strata of the largest ones
are the products of those in `M` with the half line.

## Main definition

* `OrientedStratified.KeepsLargest`: a map keeps the largest functions and their order.

## Main results

* `OrientedStratified.isOrientedIsoAt_prodHalf_ofLargest`: collars that preserve the orientation.
* `OrientedStratified.isOrientedIsoAt_rev_prodHalf_ofLargest`: collars that reverse it.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u v w

namespace OrientedStratified

open Manifold MaximalAtlas

section

variable {M : Type*} [TopologicalSpace M] {N : Type*} {V : Type v} [Fintype V] [LinearOrder V]
  {W : Type w} [Fintype W] [LinearOrder W] {l : M → V → ℝ} {l' : N → W → ℝ} {f : M → N} {x : M}

/-- The map `f` carries the functions `l` that are largest at `x`, in their order, to the largest
ones among `l'`, and near `x` their differences to positive multiples. -/
def KeepsLargest (l : M → V → ℝ) (l' : N → W → ℝ) (f : M → N) (x : M) : Prop :=
  ∃ e : V → W, StrictMonoOn e (largest (l x)) ∧ largest (l' (f x)) = (largest (l x)).image e ∧
    ∃ μ : M → ℝ, ∀ᶠ y in 𝓝 x, ContinuousAt μ y ∧ 0 < μ y ∧
      ∀ v ∈ largest (l x), ∀ w ∈ largest (l x),
        l' (f y) (e v) - l' (f y) (e w) = μ y * (l y v - l y w)

omit [LinearOrder V] in
/-- The largest ones of numbers some of which are positive, when zeros are added. -/
theorem largest_extend {e : V → W} (he : Function.Injective e) {b : V → ℝ} (h : ∃ v, 0 < b v) :
    largest (Function.extend e b 0) = (largest b).image e := by
  obtain ⟨v₀, hv₀⟩ := h
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    have h1 := mem_largest.1 hw (e v₀)
    rw [he.extend_apply] at h1
    obtain ⟨v, rfl⟩ : w ∈ range e := by
      by_contra hw'
      rw [Function.extend_apply' _ _ _ hw'] at h1
      exact (hv₀.trans_le h1).false
    exact ⟨v, mem_largest.2 fun u => by
      simpa only [he.extend_apply] using mem_largest.1 hw (e u), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine mem_largest.2 fun w => ?_
    rw [he.extend_apply]
    by_cases hw : w ∈ range e
    · obtain ⟨u, rfl⟩ := hw
      rw [he.extend_apply]
      exact mem_largest.1 hv u
    · rw [Function.extend_apply' _ _ _ hw]
      exact hv₀.le.trans (mem_largest.1 hv v₀)

/-- Functions some of which are positive are carried to their extensions by zero. -/
theorem keepsLargest_of_extend {e : V → W} (he : StrictMono e) (hpos : ∃ v, 0 < l x v)
    (h : ∀ᶠ y in 𝓝 x, l' (f y) = Function.extend e (l y) 0) : KeepsLargest l l' f x :=
  ⟨e, he.strictMonoOn _, by rw [h.self_of_nhds, largest_extend he.injective hpos], 1,
    h.mono fun y hy => ⟨continuousAt_const, one_pos, fun v _ w _ => by
      simp [hy, he.injective.extend_apply]⟩⟩

/-- Functions are carried to the same ones under other names, if the largest keep their order. -/
theorem keepsLargest_of_equiv {e : V ≃ W} (he : StrictMonoOn e (largest (l x)))
    (h : ∀ᶠ y in 𝓝 x, ∀ v, l' (f y) (e v) = l y v) : KeepsLargest l l' f x := by
  refine ⟨e, he, Finset.ext fun w => ?_, 1, h.mono fun y hy => ⟨continuousAt_const, one_pos,
    fun v _ w _ => by rw [hy, hy, Pi.one_apply, one_mul]⟩⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_finset_image, mem_largest, e.surjective.forall, h.self_of_nhds]

theorem KeepsLargest.comp {L : Type*} [TopologicalSpace L] {g : L → M} {y : L}
    (h : KeepsLargest l l' f (g y)) (hg : ∀ᶠ z in 𝓝 y, ContinuousAt g z) :
    KeepsLargest (l ∘ g) l' (f ∘ g) y :=
  let ⟨e, he, h0, μ, hμ⟩ := h
  ⟨e, he, h0, μ ∘ g, by
    filter_upwards [hg, hg.self_of_nhds.eventually hμ] with z hz hz'
    exact ⟨hz'.1.comp hz, hz'.2⟩⟩

end

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  {o : Manifold.Orientation (𝓡 n) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N]
  [IsManifold (𝓡 (n + 1)) ∞ N] [T2Space N] [SecondCountableTopology N]
  {o' : Manifold.Orientation (𝓡 (n + 1)) N} {V : Type v} {W : Type w} [Fintype V] [LinearOrder V]
  [Fintype W] [LinearOrder W] {s : ℤˣ} {l : M → V → ℝ} {l' : N → W → ℝ} {f : M × ℝ → N}

/-- A local diffeomorphism from the product with the line that keeps the largest functions. -/
theorem isOrientedIsoAt_prodLine (h : ∀ x, IsTransverseAt (ofOrientation o) l x)
    (h' : ∀ x, IsTransverseAt (ofOrientation o') l' x) {q : M × (univ : Set ℝ)}
    (hf : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ f (q.1, q.2))
    (ho : (o.prod lineOrientation).PreservesAt o' f (q.1, q.2))
    (hl : KeepsLargest (fun r : M × ℝ => l r.1) l' f (q.1, q.2)) :
    (Stratification.ofLargest s (ofOrientation o) l h).prodLine.IsOrientedIsoAt
      (Stratification.ofLargest s (ofOrientation o') l' h') (fun r => f (r.1, r.2)) q := by
  have hc : Continuous fun r : M × (univ : Set ℝ) => (r.1, (r.2 : ℝ)) := by fun_prop
  obtain ⟨e, he, h0, μ, hμ⟩ := hl.comp (g := fun r : M × (univ : Set ℝ) => (r.1, (r.2 : ℝ)))
    (.of_forall fun _ => hc.continuousAt)
  exact (isOrientedIsoAt_prodLine_ofLargest h q).comp (isOrientedIsoAt_ofLargest
    (fun p => (h p.1).prodLine p.2) h' (isIsoAt_prodLine_ofOrientation hf ho) he h0 hμ)

theorem isLocalDiffeomorphAt_exp (t : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp t :=
  isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => Real.contDiff_exp.contDiffAt)
    (Real.hasDerivAt_exp t).hasFDerivAt ⟨fun _ _ h => mul_right_cancel₀ (Real.exp_ne_zero t) h,
      fun v => ⟨v / Real.exp t, div_mul_cancel₀ v (Real.exp_ne_zero t)⟩⟩

/-- In the interior of a collar that preserves the orientations and keeps the largest functions the
strata are products with the half line. -/
theorem isOrientedIsoAt_prodHalf_ofLargest (h : ∀ x, IsTransverseAt (ofOrientation o) l x)
    (h' : ∀ x, IsTransverseAt (ofOrientation o') l' x) {p : M × (Ici 0 : Set ℝ)}
    (hp : 0 < (p.2 : ℝ))
    (hf : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ f (p.1, p.2))
    (ho : (o.prod lineOrientation).PreservesAt o' f (p.1, p.2))
    (hl : KeepsLargest (fun r : M × ℝ => l r.1) l' f (p.1, p.2)) :
    (Stratification.ofLargest s (ofOrientation o) l h).prodHalf.IsOrientedIsoAt
      (Stratification.ofLargest s (ofOrientation o') l' h').toHalf (fun q => f (q.1, q.2)) p := by
  let q : M × (univ : Set ℝ) := (p.1, ⟨Real.log p.2, trivial⟩)
  have hq : Real.exp q.2 = (p.2 : ℝ) := Real.exp_log hp
  let E : M × ℝ → M × ℝ := Prod.map id Real.exp
  have hE : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ E (q.1, q.2) :=
    ((Diffeomorph.refl (𝓡 n) M ∞).isLocalDiffeomorph q.1).prodMap (isLocalDiffeomorphAt_exp q.2)
  have hEo : (o.prod lineOrientation).PreservesAt (o.prod lineOrientation) E (q.1, q.2) :=
    Orientation.PreservesAt.prodMap (p := (q.1, (q.2 : ℝ))) (Orientation.preservesAt_id o q.1)
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (Real.hasDerivAt_exp _) (Real.exp_pos _) _)
      mdifferentiableAt_id ((isLocalDiffeomorphAt_exp _).mdifferentiableAt (by simp))
  have hEq : E (q.1, q.2) = (p.1, (p.2 : ℝ)) := Prod.ext rfl hq
  rw [← hEq] at hf ho hl
  have hc : Continuous E := continuous_id.prodMap Real.continuous_exp
  have h1 := (isOrientedIsoAt_prodLine (s := s) h h' (f := f ∘ E) (hE.comp _ _ hf)
    (ho.comp hEo (hf.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp)))
    (hl.comp (.of_forall fun _ => hc.continuousAt))).toHalf
  have h2 := (Stratification.isOrientedIsoAt_expHalf _ q).of_comp_right
    (g := fun q => f (q.1, q.2)) h1
  rwa [show Stratification.expHalf q = p from Prod.ext rfl (Subtype.ext hq)] at h2

/-- In the interior of a collar that reverses the orientations and keeps the largest functions the
strata are products with the half line, with reversed orientations. -/
theorem isOrientedIsoAt_rev_prodHalf_ofLargest (h : ∀ x, IsTransverseAt (ofOrientation o) l x)
    (h' : ∀ x, IsTransverseAt (ofOrientation o') l' x) {p : M × (Ici 0 : Set ℝ)}
    (hp : 0 < (p.2 : ℝ))
    (hf : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ f (p.1, p.2))
    (ho : (o.prod lineOrientation).PreservesAt (-o') f (p.1, p.2))
    (hl : KeepsLargest (fun r : M × ℝ => l r.1) l' f (p.1, p.2)) :
    (Stratification.ofLargest s (ofOrientation o) l h).prodHalf.rev.IsOrientedIsoAt
      (Stratification.ofLargest s (ofOrientation o') l' h').toHalf (fun q => f (q.1, q.2)) p := by
  have hr : ∀ x, IsTransverseAt (ofOrientation (-o)) l x := fun x =>
    rev_ofOrientation o ▸ (h x).rev
  have h1 : (Stratification.ofLargest s (ofOrientation o) l h).rev.IsOrientedIsoAt
      (Stratification.ofLargest s (ofOrientation (-o)) l hr) id p.1 := by
    have := isOrientedIsoAt_rev_ofLargest (s := s) h p.1
    revert hr
    rw [← rev_ofOrientation o]
    exact fun _ => this
  have ho' : ((-o).prod lineOrientation).PreservesAt o' f (p.1, p.2) := by
    rw [Orientation.neg_prod]
    simpa [Orientation.neg_neg] using ho.neg_neg
  exact (Stratification.isOrientedIsoAt_rev_prodHalf _ p).of_comp_right ((h1.prodHalf p.2).comp
    (isOrientedIsoAt_prodHalf_ofLargest hr h' hp hf ho' hl))

end OrientedStratified

end
