/-
Every function with the jumps of boundary paths is the domain of a class.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.SmallCircle
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Realisation of domains

On a connected closed surface with two crossing families of two or more curves, a function that
is constant near the points off the curves and jumps by the passages of boundary angles from `x`
to `y` and back is the domain of a class of Whitney disks from `x` to `y`.  Round a point off the
curves the boundary paths, and a small circle, are invisible to the additive invariants of paths
of the punctured surface, as jumps of functions of compact support there.

## Main results

* `FloerAnalysis.exists_isDomain_of_jumps`: the class with the given domain.
* `FloerAnalysis.exists_isDomain_of_hasCorners`: the class of a function with the right corners.
* `FloerAnalysis.exists_isDomain_add_const`: a class can be shifted by every constant.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)

include ha hb hab in
/-- Some point lies off two crossing families of curves. -/
theorem nonempty_offCurves [Nonempty S] : (offCurves (range ∘ a) (range ∘ b)).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨c, -, hc⟩ := exists_hasValueNear ha hb hab (f := fun _ => 0)
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ _ _ => hasJump_const 0)
    (fun _ _ _ => hasJump_const 0) x
  exact (mem_closure_iff_nhds.1 hc univ univ_mem).mono inter_subset_right

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A set of the punctured surface that stays away from the puncture has compact closure. -/
theorem isCompact_closure_puncture [CompactSpace S] [T2Space S] {o : S} {A : Set (puncture o)}
    {U : Set S} (hU : IsOpen U) (hoU : o ∈ U) (hA : ∀ p ∈ A, (p : S) ∉ U) :
    IsCompact (closure A) := by
  refine IsCompact.of_isClosed_subset (s := (Subtype.val : puncture o → S) ⁻¹' Uᶜ) ?_
    isClosed_closure
    (closure_minimal (fun p hp => hA p hp) (hU.isClosed_compl.preimage continuous_subtype_val))
  refine Subtype.isCompact_iff.2 ?_
  rw [image_preimage_eq_of_subset fun z hz => ?_]
  · exact hU.isClosed_compl.isCompact
  · exact ⟨⟨z, fun h => hz (mem_singleton_iff.1 h ▸ hoU)⟩, rfl⟩

variable [CompactSpace S]

/-- A small circle round a point of a closed surface is invisible to the additive invariants of
paths of the punctured surface. -/
theorem smallLoop_eq_zero {o : S} {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target)
    {G : Type u} [AddCommGroup G] {Θ : ∀ ⦃p q : puncture o⦄, Path p q → G}
    (hΘ : IsPathInvariant Θ) : Θ (smallLoop o ε hε hball) = 0 := by
  set c : Circle → puncture o := fun ζ => smallCircle o ε hε hball ζ with hc
  set K : Set S := (chartAt ℂ o).symm '' closedBall (chartAt ℂ o o) ε with hK
  set U : Set S := (chartAt ℂ o).symm '' ball (chartAt ℂ o o) ε
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ o).continuousOn_symm.mono hball)).isClosed
  have hU : IsOpen U := (chartAt ℂ o).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans hball)
  have hmem : ∀ p : puncture o, p ∉ ⋃ _ : Unit, range c → (p : S) ∈ K → (p : S) ∈ U := by
    rintro p hp ⟨w, hw, hwp⟩
    rcases (mem_closedBall.1 hw).lt_or_eq with h | h
    · exact ⟨w, h, hwp⟩
    · exfalso
      refine hp (mem_iUnion.2 ⟨(), ⟨((ε : ℂ)⁻¹ * (w - chartAt ℂ o o)), ?_⟩, Subtype.ext ?_⟩)
      · simp [Submonoid.unitSphere, ← dist_eq_norm, h, abs_of_pos hε, hε.ne']
      · simp [hc, smallCircle, hε.ne', hwp]
  have hc' : IsArrangement fun _ : Unit => c :=
    ⟨fun _ _ _ e => injective_coordCircle hε hball (congrArg Subtype.val e),
      fun _ => contMDiff_avoid (c := fun ζ => (smallCircle o ε hε hball ζ : S))
        (fun ζ => (smallCircle o ε hε hball ζ).2) (contMDiff_coordCircle hε.le hball),
      fun _ ζ => velocity_coordCircle_ne_zero hε hball ζ,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
  have h := hc'.sum_curvePath_eq_zero hΘ (f := fun p : puncture o => outside o ε p)
    (fun p hp => ?_) ?_ (s := fun _ => 2 * π) (t := fun _ => 0) (fun _ θ _ _ _ => ?_)
  · rw [Fintype.sum_unique] at h
    rw [← neg_eq_zero, ← hΘ.symm, ← h]
    refine IsPathInvariant.congr Θ _ _ fun r => ?_
    show smallCircle o ε hε hball (Circle.exp (2 * π * (unitInterval.symm r : ℝ))) = _
    rw [unitInterval.coe_symm_eq]
    exact congrArg (fun φ => smallCircle o ε hε hball (Circle.exp φ)) (by ring)
  · by_cases hpK : (p : S) ∈ K
    · filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
        (hU.mem_nhds (hmem p hp hpK))] with z hz
      simp [outside, show (z : S) ∈ K from image_mono ball_subset_closedBall hz, hpK, ← hK]
    · filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
        (hKc.isOpen_compl.mem_nhds hpK)] with z hz
      simp [outside, ← hK, show (z : S) ∉ K from hz, hpK]
  · refine isCompact_closure_puncture hU ⟨_, mem_ball_self hε,
      (chartAt ℂ o).left_inv (mem_chart_source ℂ o)⟩ fun p hp hpU => hp.2 ?_
    simp [outside, ← hK, show (p : S) ∈ K from image_mono ball_subset_closedBall hpU]
  · have hcc : crossCount θ (2 * π) 0 = -1 := by
      rw [crossCount_swap, show (2 * π) = 0 + 2 * π by ring, crossCount_add_two_pi]
    rw [hcc]
    exact (hasJump_avoid_iff (fun ζ => (smallCircle o ε hε hball ζ).2) _ θ _).2
      (hasJump_outside hε hball θ)

include ha hb hab in
/-- The boundary paths of jumps of a function are invisible to the additive invariants of paths
of the surface without a point off the curves. -/
theorem sum_boundary_eq_zero {o : S} (ho : o ∈ offCurves (range ∘ a) (range ∘ b))
    {s t s' t' : Fin d → ℝ} {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k)))
    {G : Type u} [AddCommGroup G] {Θ : ∀ ⦃p q : puncture o⦄, Path p q → G}
    (hΘ : IsPathInvariant Θ) :
    (∑ k, Θ (curvePath (avoid o (a k) ((ne_of_mem_offCurves ho).1 k))
        ((ha.continuous k).subtype_mk _) (s k) (t k))) +
      ∑ k, Θ (curvePath (avoid o (b k) ((ne_of_mem_offCurves ho).2 k))
        ((hb.continuous k).subtype_mk _) (s' k) (t' k)) = 0 := by
  set g : Fin d ⊕ Fin d → Circle → puncture o :=
    Sum.elim (fun k => avoid o (a k) ((ne_of_mem_offCurves ho).1 k))
      (fun k => avoid o (b k) ((ne_of_mem_offCurves ho).2 k))
  have hfin := finite_curves_inter ha hb hab
  have hinter : ∀ i j, i ≠ j → (range (g i) ∩ range (g j)).Finite := by
    intro i j hij
    have key : ∀ {c c' : Circle → S} (h : ∀ z, c z ≠ o) (h' : ∀ z, c' z ≠ o),
        (range c ∩ range c').Finite → (range (avoid o c h) ∩ range (avoid o c' h')).Finite := by
      intro c c' h h' hf
      refine (hf.preimage Subtype.val_injective.injOn).subset ?_
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      exact ⟨⟨z, rfl⟩, w, congrArg Subtype.val hw⟩
    rcases i with i | i <;> rcases j with j | j
    · exact key _ _ (by
        have h : range (a i) ∩ range (a j) = ∅ :=
          (ha.disjoint fun h => hij (congrArg Sum.inl h)).inter_eq
        rw [h]; exact finite_empty)
    · exact key _ _ (hfin.subset (inter_subset_inter (subset_iUnion (fun k => range (a k)) i)
        (subset_iUnion (fun k => range (b k)) j)))
    · exact key _ _ (hfin.subset (inter_comm _ _ ▸ inter_subset_inter
        (subset_iUnion (fun k => range (a k)) j) (subset_iUnion (fun k => range (b k)) i)))
    · exact key _ _ (by
        have h : range (b i) ∩ range (b j) = ∅ :=
          (hb.disjoint fun h => hij (congrArg Sum.inr h)).inter_eq
        rw [h]; exact finite_empty)
  have hoff : ∀ p : puncture o, p ∉ ⋃ i, range (g i) →
      (p : S) ∈ offCurves (range ∘ a) (range ∘ b) := by
    intro p hp h
    rcases h with h | h
    · obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
      exact hp (mem_iUnion.2 ⟨Sum.inl k, z, Subtype.ext hz⟩)
    · obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
      exact hp (mem_iUnion.2 ⟨Sum.inr k, z, Subtype.ext hz⟩)
  obtain ⟨U, hUf, hU, hoU⟩ := eventually_nhds_iff.1 (hf o ho)
  have hga : IsArrangement g := ⟨?_, ?_, ?_, hinter⟩
  rotate_left
  · rintro (k | k) z w hzw
    exacts [ha.injective k (congrArg Subtype.val hzw), hb.injective k (congrArg Subtype.val hzw)]
  · rintro (k | k)
    exacts [contMDiff_avoid _ (ha.contMDiff k), contMDiff_avoid _ (hb.contMDiff k)]
  · rintro (k | k) z
    exacts [ha.velocity_ne_zero k z, hb.velocity_ne_zero k z]
  have h := hga.sum_curvePath_eq_zero hΘ (f := fun p : puncture o => f p - f o) (fun p hp => ?_)
    (isCompact_closure_puncture hU hoU fun p hp hpU => hp.2 (sub_eq_zero.2 (hUf p hpU)))
    (s := Sum.elim s s') (t := Sum.elim t t') ?_
  · rw [Fintype.sum_sum_type] at h
    exact h
  · filter_upwards [continuous_subtype_val.continuousAt.eventually (hf _ (hoff p hp))] with z hz
    rw [hz]
  · rintro (k | k) θ hθ - -
    · have h := (hja k θ fun j ⟨z, hz⟩ => hθ (Sum.inr j) Sum.inr_ne_inl
        ⟨z, Subtype.ext hz⟩).sub (hasJump_const (c := a k) (θ := θ) (f o))
      rw [sub_zero] at h
      exact (hasJump_avoid_iff _ _ θ _).2 h
    · have h := (hjb k θ fun j ⟨z, hz⟩ => hθ (Sum.inl j) Sum.inl_ne_inr
        ⟨z, Subtype.ext hz⟩).sub (hasJump_const (c := b k) (θ := θ) (f o))
      rw [sub_zero] at h
      exact (hasJump_avoid_iff _ _ θ _).2 h

include ha hb hab in
/-- On a connected closed surface with two or more curves in each family a class can be shifted
by every constant: some class with the same ends has the domain raised by it. -/
theorem exists_isDomain_add_const [ConnectedSpace S] [Nonempty S] (hd : 2 ≤ d)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (c : ℤ) :
    ∃ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) φ' fun p => f p + c := by
  obtain ⟨o, ho⟩ := nonempty_offCurves ha hb hab
  obtain ⟨ε, hε, hball⟩ := (nhds_basis_closedBall).mem_iff.1
    ((chartAt ℂ o).open_target.mem_nhds (mem_chart_target ℂ o))
  obtain ⟨ψ, hψ⟩ := exists_isDomain_const ha hb hab hd ho hε hball
    (fun G _ Θ hΘ => smallLoop_eq_zero hε hball hΘ) hy.1 hy.2 c
  exact ⟨_, isDomain_juxtapose hx hy hy hf hψ⟩

include ha hb hab in
/-- On a connected closed surface with two crossing families of two or more curves every function
that is constant near the points off the curves and jumps by the passages of boundary angles from
`x` to `y` and back is the domain of a class from `x` to `y`. -/
theorem exists_isDomain_of_jumps [ConnectedSpace S] [Nonempty S] (hd : 2 ≤ d)
    {x y : SymmetricProductSpace S d} {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    {f : S → ℤ} (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) φ f := by
  obtain ⟨o, ho⟩ := nonempty_offCurves ha hb hab
  obtain ⟨φ, hφ⟩ := exists_isDomain_sub ha hb hab hd ho hs ht hs' ht'
    (fun G _ Θ hΘ => sum_boundary_eq_zero ha hb hab ho hf hja hjb hΘ) hf hja hjb
  obtain ⟨φ', hφ'⟩ := exists_isDomain_add_const ha hb hab hd
    ⟨⟨_, fun k => mem_range_self _, hs⟩, _, fun k => mem_range_self _, ht'⟩
    ⟨⟨_, fun k => mem_range_self _, ht⟩, _, fun k => mem_range_self _, hs'⟩ hφ (f o)
  exact ⟨_, hφ'.congr fun p _ => sub_add_cancel _ _⟩

include ha hb hab in
/-- On a connected closed surface with two crossing families of two or more curves every function
that is constant on the regions, with the corners of `x` less those of `y`, is the domain of a
class from `x` to `y`. -/
theorem exists_isDomain_of_hasCorners [ConnectedSpace S] [Nonempty S] (hd : 2 ≤ d)
    {x y : SymmetricProductSpace S d} {f : S → ℤ}
    (hf : ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, f w = f z)
    (hK : DomainBoundary.HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) φ f := by
  obtain ⟨sa, ta, sb, tb, hs, ht, hs', ht', hja, hjb⟩ :=
    DomainBoundary.exists_boundary ha hb hab hf hK hx hy
  refine exists_isDomain_of_jumps ha hb hab hd hs ht hs' ht' (fun p hp => ?_)
    (fun k θ h => hja k θ (by simpa using h)) (fun k θ h => hjb k θ (by simpa using h))
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  filter_upwards [((isOpen_offCurves (a := range ∘ a) (b := range ∘ b) ha.isClosed_range
    hb.isClosed_range).connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn hp)] with z hz
  exact hf p hp z hz

end FloerAnalysis
