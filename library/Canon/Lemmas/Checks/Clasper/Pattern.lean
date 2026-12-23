/-
Links of a pattern as proper embeddings of one-manifolds.
-/
import Canon.Clasper.Link
import Canon.Lemmas.Checks.Manifold.NeatCurve
import Canon.Lemmas.Checks.OneManifoldComponents

/-!
# Links of a pattern are proper embeddings of one-manifolds

The page calls a pair `(X, i)` of a compact oriented one-manifold `X` and an embedding `i` of its
boundary in the boundary of `M` a pattern, and a proper embedding of `X` in `M` that restricts to
`i` a link of the pattern.  `Clasper.Link` lists the components of `X` and writes the embedding out
on each of them.  The two say the same, in manifolds with boundary of every dimension.

## Main definitions

* `Checks.ClasperPattern.IsLinkOfPattern`: the page's definition, with Mathlib's smooth embeddings.

## Main results

* `Checks.ClasperPattern.exists_equiv`: the links of the pattern `(X, i)` are the values of
  `Clasper.Link` for a list of the components of `X`.
* `Checks.ClasperPattern.exists_pattern`: all end points and numbers of components occur.

## See more

* K. Habiro, *Claspers and finite type invariants of links*, §1.1
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.ClasperPattern

open CompactOrientedCurve OneManifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

variable (n) in
/-- **The page's definition.**  A link of the pattern `(X, i)` in `M` is a proper smooth embedding
of the compact oriented one-manifold `X` in `M`, one that maps the boundary and no other points to
the boundary, which restricts to `i` on the boundary. -/
structure IsLinkOfPattern (X : CompactOrientedCurve) (i : (𝓡∂ 1).boundary X.carrier → M)
    (γ : X.carrier → M) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ n) ∞ γ
  isBoundaryPoint_iff : ∀ x, (𝓡∂ n).IsBoundaryPoint (γ x) ↔ (𝓡∂ 1).IsBoundaryPoint x
  eq_boundary : ∀ x : (𝓡∂ 1).boundary X.carrier, γ x = i x

/-- The end points of the interval: `false` is the initial point. -/
def intervalEnd (b : Bool) : interval.carrier :=
  if b then (1 : unitInterval) else (0 : unitInterval)

/-- The two end points of the interval are different. -/
theorem intervalEnd_injective : Injective intervalEnd := fun b b' h => by
  have h1 := congrArg intervalVal h
  cases b <;> cases b'
  exacts [rfl, absurd (h1 : (0 : ℝ) = 1) zero_ne_one, absurd (h1 : (1 : ℝ) = 0) one_ne_zero, rfl]

variable {a c : ℕ} {X : CompactOrientedCurve} {α : Fin a → interval.carrier → X.carrier}
  {β : Fin c → circle.carrier → X.carrier}

/-- The end points of the intervals lie on the boundary. -/
theorem isBoundaryPoint_intervalEnd (h : AreComponents X α β) (j : Fin a) (b : Bool) :
    (𝓡∂ 1).IsBoundaryPoint (α j (intervalEnd b)) :=
  (h.isBoundaryPoint_arc_iff j _).2 (by cases b; exacts [.inl rfl, .inr rfl])

/-- All numbers of components and all end points occur: every list of end points is the restriction
of a map `i` on the boundary of a one-manifold with the given numbers of components. -/
theorem exists_pattern {S : Type*} (P : Fin a × Bool → S) (c : ℕ) :
    ∃ (X : CompactOrientedCurve) (α : Fin a → interval.carrier → X.carrier)
      (β : Fin c → circle.carrier → X.carrier) (h : AreComponents X α β)
      (i : (𝓡∂ 1).boundary X.carrier → S),
      ∀ j b, P (j, b) = i ⟨α j (intervalEnd b), isBoundaryPoint_intervalEnd h j b⟩ := by
  obtain ⟨X, α, β, h⟩ := exists_areComponents_of_numbers a c
  have hex : ∀ x : (𝓡∂ 1).boundary X.carrier, ∃ q : Fin a × Bool, α q.1 (intervalEnd q.2) = x := by
    rintro ⟨x, hx⟩
    rcases h.exists_eq x with ⟨j, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · rcases (h.isBoundaryPoint_arc_iff j t).1 hx with h0 | h0
      exacts [⟨(j, false), congrArg (α j) (Subtype.ext h0.symm)⟩,
        ⟨(j, true), congrArg (α j) (Subtype.ext h0.symm)⟩]
    · exact absurd hx (h.not_isBoundaryPoint_circle j _)
  choose q hq using hex
  refine ⟨X, α, β, h, P ∘ q, fun j b => congrArg P ?_⟩
  obtain ⟨h1, h2⟩ := h.arc_injective (hq ⟨α j (intervalEnd b), isBoundaryPoint_intervalEnd h j b⟩)
  exact Prod.ext h1.symm (intervalEnd_injective h2.symm)

/-- The circles with the period `2π` are locally diffeomorphic to the line. -/
theorem isLocalDiffeomorph_circle (h : AreComponents X α β) (j : Fin c) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun t => β j (circlePoint (t / (2 * Real.pi))) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have he : (fun t => β j (circlePoint (t / (2 * Real.pi)))) = (β j ∘ circlePoint) ∘ e :=
    funext fun t => congrArg (β j ∘ circlePoint) (div_eq_inv_mul t (2 * Real.pi))
  rw [he]
  exact fun t => IsLocalDiffeomorphAt.comp (𝓡∂ 1) X.carrier (e.toDiffeomorph.isLocalDiffeomorph t)
    (h.isLocalDiffeomorph_circle j _)

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M] {i : (𝓡∂ 1).boundary X.carrier → M}
  {P : Fin a × Bool → M}

/-- A link of a pattern has non-zero differential and is not tangent to the boundary. -/
theorem IsLinkOfPattern.isImmersion {γ : X.carrier → M} (hγ : IsLinkOfPattern n X i γ) :
    (∀ x, mfderiv (𝓡∂ 1) (𝓡∂ n) γ x ≠ 0) ∧
      ∀ x, (𝓡∂ 1).IsBoundaryPoint x → ∃ u : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ u ∧
        (∀ y ∈ (𝓡∂ n).boundary M, u y = 0) ∧ mfderiv (𝓡∂ 1) 𝓘(ℝ) (u ∘ γ) x ≠ 0 :=
  (NeatCurve.isImmersion_iff hγ.isSmoothEmbedding.contMDiff hγ.isBoundaryPoint_iff).1
    hγ.isSmoothEmbedding.isImmersion

/-- The components of a link of a pattern. -/
def toLink (h : AreComponents X α β)
    (hP : ∀ j b, P (j, b) = i ⟨α j (intervalEnd b), isBoundaryPoint_intervalEnd h j b⟩)
    {γ : X.carrier → M} (hγ : IsLinkOfPattern n X i γ) : Clasper.Link (𝓡∂ n) M P c where
  toFun j t := γ (β j (circlePoint (t / (2 * Real.pi))))
  contMDiff' j := hγ.isSmoothEmbedding.contMDiff.comp (isLocalDiffeomorph_circle h j).contMDiff
  periodic' j t := by
    have h1 : circlePoint ((t + 2 * Real.pi) / (2 * Real.pi)) = circlePoint (t / (2 * Real.pi)) :=
      circlePoint_eq_iff.2 ⟨1, by rw [add_div, div_self Real.two_pi_pos.ne', Int.cast_one]⟩
    simp only [h1]
  mfderiv_ne_zero' j t := (mfderiv_comp_eq_zero_iff (isLocalDiffeomorph_circle h j t)
    (hγ.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))).not.2 (hγ.isImmersion.1 _)
  injective' j j' s t hst := by
    obtain ⟨h1, h2⟩ := h.circle_injective (hγ.isSmoothEmbedding.isEmbedding.injective hst)
    obtain ⟨m, hm⟩ := circlePoint_eq_iff.1 h2
    refine ⟨h1, m, ?_⟩
    rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
    exact hm
  arc j t := γ (α j t)
  arc_zero' j := (hγ.eq_boundary _).trans (hP j false).symm
  arc_one' j := (hγ.eq_boundary _).trans (hP j true).symm
  arc_contMDiff' j := hγ.isSmoothEmbedding.contMDiff.comp
    (h.arc_isPart j).isLocalDiffeomorph.contMDiff
  arc_mfderiv_ne_zero' j t := (mfderiv_comp_eq_zero_iff ((h.arc_isPart j).isLocalDiffeomorph t)
    (hγ.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))).not.2 (hγ.isImmersion.1 _)
  arc_injective' j j' t t' ht := h.arc_injective (hγ.isSmoothEmbedding.isEmbedding.injective ht)
  arc_ne_circle' j t j' s hs := h.arc_ne_circle _ _ _ _
    (hγ.isSmoothEmbedding.isEmbedding.injective hs)
  arc_mem_boundary_iff' j t := (hγ.isBoundaryPoint_iff _).trans (h.isBoundaryPoint_arc_iff j t)
  arc_transverse' j t ht := by
    obtain ⟨u, hu, hub, hd⟩ := hγ.isImmersion.2 _ ((h.isBoundaryPoint_arc_iff j t).2 ht)
    exact ⟨u, hu, hub, (mfderiv_comp_eq_zero_iff ((h.arc_isPart j).isLocalDiffeomorph t)
      ((hu.comp hγ.isSmoothEmbedding.contMDiff).mdifferentiableAt (by simp))).not.2 hd⟩
  circle_mem_interior' j s := ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).2
    ((hγ.isBoundaryPoint_iff _).not.2 (h.not_isBoundaryPoint_circle j _))

/-- Every point lies on an interval or on a circle with period `2π`. -/
theorem exists_eq (h : AreComponents X α β) (x : X.carrier) :
    (∃ j t, α j t = x) ∨ ∃ j t, β j (circlePoint (t / (2 * Real.pi))) = x :=
  (h.exists_eq x).imp id fun ⟨j, t, _, ht⟩ =>
    ⟨j, t * (2 * Real.pi), by rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', ht]⟩

/-- A map whose values on the components are those of a link is a link of the pattern. -/
theorem isLinkOfPattern_of_link (h : AreComponents X α β)
    (hP : ∀ j b, P (j, b) = i ⟨α j (intervalEnd b), isBoundaryPoint_intervalEnd h j b⟩)
    (L : Clasper.Link (𝓡∂ n) M P c) {γ : X.carrier → M} (hα : ∀ j, γ ∘ α j = L.arc j)
    (hβ : ∀ j, (fun t => γ (β j (circlePoint (t / (2 * Real.pi))))) = L.toFun j) :
    IsLinkOfPattern n X i γ := by
  have hsm : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ γ := fun x => by
    rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩
    · refine contMDiffAt_of_comp ((h.arc_isPart j).isLocalDiffeomorph t) ?_
      rw [hα]
      exact L.arc_contMDiff j t
    · refine contMDiffAt_of_comp (p := fun t => β j (circlePoint (t / (2 * Real.pi))))
        (isLocalDiffeomorph_circle h j t) ?_
      exact (L.toLink.contMDiff j t).congr_of_eventuallyEq (.of_forall (congrFun (hβ j)))
  have hα' : ∀ j t, γ (α j t) = L.arc j t := fun j t => congrFun (hα j) t
  have hβ' : ∀ j t, γ (β j (circlePoint (t / (2 * Real.pi)))) = L.toFun j t := fun j t =>
    congrFun (hβ j) t
  have hinj : Injective γ := fun x y hxy => by
    rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩ <;>
      rcases exists_eq h y with ⟨j', t', rfl⟩ | ⟨j', t', rfl⟩
    · obtain ⟨rfl, rfl⟩ := L.arc_injective ((hα' j t).symm.trans (hxy.trans (hα' j' t')))
      rfl
    · exact absurd ((hα' j t).symm.trans (hxy.trans (hβ' j' t'))) (L.arc_ne_circle _ _ _ _)
    · exact absurd ((hα' j' t').symm.trans (hxy.symm.trans (hβ' j t))) (L.arc_ne_circle _ _ _ _)
    · obtain ⟨rfl, m, hm⟩ := L.toLink.injective ((hβ' j t).symm.trans (hxy.trans (hβ' j' t')))
      refine congrArg (β j) (circlePoint_eq_iff.2 ⟨m, ?_⟩)
      rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff Real.two_pi_pos.ne', hm]
  have hb : ∀ x, (𝓡∂ n).IsBoundaryPoint (γ x) ↔ (𝓡∂ 1).IsBoundaryPoint x := fun x => by
    rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩
    · rw [hα']
      exact (L.arc_mem_boundary_iff j t).trans (h.isBoundaryPoint_arc_iff j t).symm
    · rw [hβ']
      exact iff_of_false (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (L.circle_mem_interior j _)) (h.not_isBoundaryPoint_circle j _)
  refine ⟨⟨(NeatCurve.isImmersion_iff hsm hb).2 ⟨fun x => ?_, fun x hx => ?_⟩,
    (hsm.continuous.isClosedEmbedding hinj).isEmbedding⟩, hb, fun ⟨x, hx⟩ => ?_⟩
  · have hd := hsm.mdifferentiableAt (x := x) (by simp)
    rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩
    · exact fun h0 => L.arc_mfderiv_ne_zero j t ((mfderiv_congr (hα j)).symm.trans
        ((mfderiv_comp_eq_zero_iff ((h.arc_isPart j).isLocalDiffeomorph t) hd).2 h0))
    · exact fun h0 => L.toLink.mfderiv_ne_zero j t ((mfderiv_congr (hβ j)).symm.trans
        ((mfderiv_comp_eq_zero_iff (isLocalDiffeomorph_circle h j t) hd).2 h0))
  · rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩
    · obtain ⟨u, hu, hub, hd⟩ := L.arc_transverse' j t ((h.isBoundaryPoint_arc_iff j t).1 hx)
      refine ⟨u, hu, hub, fun h0 => hd ?_⟩
      have h1 : (u ∘ γ) ∘ α j = fun s => u (L.arc j s) := congrArg (u ∘ ·) (hα j)
      exact (mfderiv_congr h1).symm.trans ((mfderiv_comp_eq_zero_iff
        ((h.arc_isPart j).isLocalDiffeomorph t) ((hu.comp hsm).mdifferentiableAt (by simp))).2 h0)
    · exact absurd hx (h.not_isBoundaryPoint_circle j _)
  · rcases exists_eq h x with ⟨j, t, rfl⟩ | ⟨j, t, rfl⟩
    · obtain ⟨b, rfl⟩ : ∃ b, t = intervalEnd b := by
        rcases (h.isBoundaryPoint_arc_iff j t).1 hx with h0 | h0
        exacts [⟨false, Subtype.ext h0⟩, ⟨true, Subtype.ext h0⟩]
      refine (hα' j _).trans (Eq.trans ?_ (hP j b))
      cases b
      exacts [L.arc_zero j, L.arc_one j]
    · exact absurd hx (h.not_isBoundaryPoint_circle j _)

/-- **Agreement.**  Let the intervals `α` and the circles `β` be the components of `X`.  The links
of the pattern `(X, i)` are the links of the pattern with the end points `i` of the intervals: a
link corresponds to the list of its values on the components. -/
theorem exists_equiv (h : AreComponents X α β)
    (hP : ∀ j b, P (j, b) = i ⟨α j (intervalEnd b), isBoundaryPoint_intervalEnd h j b⟩) :
    ∃ e : {γ : X.carrier → M // IsLinkOfPattern n X i γ} ≃ Clasper.Link (𝓡∂ n) M P c,
      (∀ γ j t, (e γ).arc j t = γ.1 (α j t)) ∧
        ∀ γ j t, (e γ).toFun j t = γ.1 (β j (circlePoint (t / (2 * Real.pi)))) := by
  refine ⟨Equiv.ofBijective (fun γ => toLink h hP γ.2) ⟨fun γ γ' hγ => ?_, fun L => ?_⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · refine Subtype.ext (h.map_ext (fun j t => congrArg (fun L => L.arc j t) hγ) fun j t => ?_)
    have h1 := congrArg (fun L => L.toFun j (t * (2 * Real.pi))) hγ
    simp only [toLink, mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at h1
    exact h1
  · have hL : ∀ j, Periodic (fun t => L.toFun j (t * (2 * Real.pi))) 1 := fun j t => by
      change L.toFun j ((t + 1) * (2 * Real.pi)) = L.toFun j (t * (2 * Real.pi))
      rw [add_mul, one_mul, L.toLink.periodic j]
    obtain ⟨γ, hα, hβ⟩ := h.exists_map L.arc _ hL
    have hβ' : ∀ j t, γ (β j (circlePoint (t / (2 * Real.pi)))) = L.toFun j t := fun j t => by
      rw [hβ, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    exact ⟨⟨γ, isLinkOfPattern_of_link h hP L (fun j => funext (hα j)) fun j => funext (hβ' j)⟩,
      Clasper.Link.ext hα hβ'⟩

end Checks.ClasperPattern
