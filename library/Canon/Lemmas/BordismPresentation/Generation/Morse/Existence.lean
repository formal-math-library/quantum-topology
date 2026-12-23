/-
Morse functions adapted to the collars of a bordism of any dimension.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric

/-!
# Morse functions on bordisms of any dimension

`BordismB.IsMorseOn` speaks of surfaces only.  `BordismPresentation.IsMorseFunctionOn` is the same
notion on a bordism `W` between closed manifolds of any dimension `m`, and every bordism has such
a function with pairwise distinct critical values: perturb the collar height away from the ends.

## Main definitions

* `BordismPresentation.IsMorseFunctionOn W f a b`: Morse function adapted to the collars, with
  values in `[a, b]`.

## Main results

* `BordismPresentation.IsMorseFunctionOn.finite_criticalPoints`,
  `BordismPresentation.IsMorseFunctionOn.isInteriorPoint`: finitely many critical points, all in
  the interior.
* `BordismPresentation.IsMorseFunctionOn.reverse`: `a + b - f` is one on the reversed bordism.
* `BordismPresentation.exists_isMorseFunctionOn`: existence, with distinct critical values.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The function `f` is a Morse function on `W` adapted to the collars, with values in `[a, b]`:
it is smooth, `a + s` near the incoming end and `b - s` near the outgoing end, strictly between
`a` and `b` off the boundary, and its critical points are non-degenerate. -/
structure IsMorseFunctionOn (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f
  /-- The interval of values is not reduced to a point. -/
  lt : a < b
  /-- Near the incoming end the function is the collar coordinate, shifted by `a`. -/
  inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    f (W.inCollar p) = a + p.1.1 0
  /-- Near the outgoing end the function is `b` minus the collar coordinate. -/
  outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    f (W.outCollar p) = b - p.1.1 0
  /-- Off the boundary the values lie strictly between `a` and `b`. -/
  mem_Ioo : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo a b
  /-- Every critical point is non-degenerate. -/
  nondegenerate : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x →
    Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) f x

namespace IsMorseFunctionOn

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- The critical points of a Morse function on a bordism are interior points. -/
theorem isInteriorPoint (h : IsMorseFunctionOn W f a b) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) : (𝓡∂ (m + 1)).IsInteriorPoint x :=
  (h.nondegenerate x hx).1

/-- A Morse function on a bordism has finitely many critical points. -/
theorem finite_criticalPoints (h : IsMorseFunctionOn W f a b) :
    {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x}.Finite :=
  finite_setOf_isCriticalPoint h.contMDiff h.nondegenerate

/-- On the reversed bordism `a + b - f` is a Morse function with the same critical points. -/
theorem reverse (h : IsMorseFunctionOn W f a b) :
    IsMorseFunctionOn W.reverse (fun x => a + b - f x) a b := by
  obtain ⟨ε, hε, hi⟩ := h.inCollar
  obtain ⟨ε', hε', ho⟩ := h.outCollar
  refine ⟨contMDiff_const.sub h.contMDiff, h.lt, ⟨ε', hε', fun p hp => ?_⟩,
    ⟨ε, hε, fun p hp => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · show a + b - f (W.outCollar p) = a + p.1.1 0
    rw [ho p hp]
    ring
  · show a + b - f (W.inCollar p) = b - p.1.1 0
    rw [hi p hp]
    ring
  · obtain ⟨h1, h2⟩ := h.mem_Ioo x hx
    exact ⟨by linarith, by linarith⟩
  · exact (Manifold.isNondegenerateCriticalPoint_const_sub_iff _).2
      (h.nondegenerate x ((Manifold.isCriticalPoint_const_sub_iff _).1 hx))

end IsMorseFunctionOn

/-- A function which is `a + s` and `b - s` at distance `s ≤ r` from the ends and takes values in
`(a, b)` at the other interior points takes them at all interior points. -/
theorem mem_Ioo_of_collars {W : BordismB M N} {f : W.carrier → ℝ} {r : ℝ} (hr : r ≤ 1 / 2)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < r → f (W.inCollar p) = 0 + p.1.1 0)
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < r →
      f (W.outCollar p) = 1 - p.1.1 0)
    (hout' : ∀ x, x ∉ W.collarNhd r → f x ∈ Ioo (0 : ℝ) 1) {x : W.carrier}
    (hx : x ∉ (𝓡∂ (m + 1)).boundary W.carrier) : f x ∈ Ioo (0 : ℝ) 1 := by
  by_cases hxA : x ∈ W.collarNhd r
  · rcases hxA with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p.1.1 0 < r := hp
      have h0 : 0 ≤ p.1.1 0 := p.1.2
      have hne : p.1.1 0 ≠ 0 := fun h => hx (by
        rw [W.boundary_eq]
        exact Or.inl ⟨p, h, rfl⟩)
      have hpos : 0 < p.1.1 0 := lt_of_le_of_ne h0 (Ne.symm hne)
      rw [hin p hp]
      exact ⟨by linarith, by linarith⟩
    · have hp' : p.1.1 0 < r := hp
      have h0 : 0 ≤ p.1.1 0 := p.1.2
      have hne : p.1.1 0 ≠ 0 := fun h => hx (by
        rw [W.boundary_eq]
        exact Or.inr ⟨p, h, rfl⟩)
      have hpos : 0 < p.1.1 0 := lt_of_le_of_ne h0 (Ne.symm hne)
      rw [hout p hp]
      exact ⟨by linarith, by linarith⟩
  · exact hout' x hxA

/-- **Every bordism has a Morse function adapted to its collars**, with values in `[0, 1]` and
pairwise distinct critical values. -/
theorem exists_isMorseFunctionOn (W : BordismB M N) :
    ∃ f : W.carrier → ℝ, IsMorseFunctionOn W f 0 1 ∧
      InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} := by
  have hin₀ : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 8 →
      W.collarHeight (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    rw [W.collarHeight_inCollar, collarHeightProfile_of_le hp.le, zero_add]
  have hout₀ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 8 →
      W.collarHeight (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [W.collarHeight_outCollar, collarHeightProfile_of_le hp.le]
  have hi : ∀ t : ℝ, 0 < t → ∀ x ∈ (W.collarNhd t)ᶜ, (𝓡∂ (m + 1)).IsInteriorPoint x :=
    fun t ht x hx => W.isInteriorPoint_of_notMem_collarNhd ht hx
  obtain ⟨f, hf, hfS, hfε, hfm⟩ := exists_contMDiff_forall_nondegenerate W.contMDiff_collarHeight
    (Z₀ := (W.collarNhd (1 / 32))ᶜ ∩ W.closedCollarNhd (1 / 16)) (C := (W.collarNhd (1 / 16))ᶜ)
    (S := W.closedCollarNhd (1 / 32))
    ((W.isClosed_closedCollarNhd _).isCompact.inter_left (W.isOpen_collarNhd _).isClosed_compl)
    (fun x hx => hi _ (by norm_num) x hx.1)
    (fun x hx hc => absurd hc (W.not_isCriticalPoint_of_mem_collarNhd hin₀ hout₀
      (W.closedCollarNhd_subset_collarNhd (by norm_num) hx.2)))
    (W.isOpen_collarNhd _).isClosed_compl.isCompact (fun x hx => hi _ (by norm_num) x hx)
    (W.isClosed_closedCollarNhd _)
    (disjoint_left.2 fun x hx hx' => hx (W.closedCollarNhd_subset_collarNhd (by norm_num) hx'))
    (ε := 1 / 128) (by norm_num)
  have hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 32 →
      f (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    rw [hfS _ (Or.inl ⟨p, le_of_lt hp, rfl⟩)]
    exact hin₀ p (by linarith)
  have hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 32 →
      f (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [hfS _ (Or.inr ⟨p, le_of_lt hp, rfl⟩)]
    exact hout₀ p (by linarith)
  have hnd : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) f x := by
    intro x hc
    refine hfm x ?_ hc
    have hA : x ∉ W.collarNhd (1 / 32) := fun h =>
      W.not_isCriticalPoint_of_mem_collarNhd hin hout h hc
    by_cases hB : x ∈ W.collarNhd (1 / 16)
    · exact Or.inl ⟨hA, W.collarNhd_subset_closedCollarNhd _ hB⟩
    · exact Or.inr hB
  obtain ⟨g, hg, hgS, hgε, -, hgnd, hginj⟩ := exists_injOn_criticalPoints hf hnd
    (W.isClosed_closedCollarNhd (1 / 64))
    (fun x hx => W.not_isCriticalPoint_of_mem_collarNhd hin hout
      (W.closedCollarNhd_subset_collarNhd (by norm_num) hx))
    (ε := 1 / 256) (by norm_num)
  have hgin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 64 →
      g (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    rw [hgS _ (Or.inl ⟨p, le_of_lt hp, rfl⟩), hin p (by linarith)]
  have hgout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 64 →
      g (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [hgS _ (Or.inr ⟨p, le_of_lt hp, rfl⟩), hout p (by linarith)]
  refine ⟨g, ⟨hg, zero_lt_one, ⟨1 / 64, by norm_num, hgin⟩, ⟨1 / 64, by norm_num, hgout⟩,
    fun x hx => mem_Ioo_of_collars (by norm_num) hgin hgout (fun y hy => ?_) hx, hgnd⟩, hginj⟩
  have h1 := W.collarHeight_mem_Icc_of_notMem_collarNhd (t := 1 / 64) (by norm_num) hy
  have h2 := abs_lt.1 (hfε y)
  have h3 := abs_lt.1 (hgε y)
  exact ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2, h2.2, h3.2]⟩

end BordismPresentation
