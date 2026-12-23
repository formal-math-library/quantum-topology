/-
Tangency of two links at a common point, and transport of crossings and runs between two links
that agree outside a column over a region of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Transport

/-!
# Two links that agree outside a column

Let `K` and `K'` be links in `ℝ³` with the same points outside the column over a set `C` of the
plane.  Outside the column the two links have the same crossings in their projections, and a run
of `K` that stays outside the column is also a run of `K'`, traversed in a definite direction.

## Main definitions and results

* `Diagram.Tan`: the link `K'` is tangent to the link `K` at a pair of parameter points, with
  the same or the opposite direction.
* `Diagram.mem_crossings_iff_of_carrier`: the crossings of the two projections correspond
  outside the column.
* `Diagram.exists_transport_run`: a run of `K` outside the column is a run of `K'`.
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

section Transport

variable {n n' : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {D : PlaneDiagram n} {E : PlaneDiagram n'} {C : Set (EuclideanSpace ℝ (Fin 2))}

/-- The link `K'` at the parameter point `y` is tangent to the link `K` at the parameter point
`x`, with the same direction if `σ = 1` and the opposite direction if `σ = -1`. -/
def Tan (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') (σ : ℝ)
    (x : Fin n × ℝ) (y : Fin n' × ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ deriv (K' y.1) y.2 = (σ * a) • deriv (K x.1) x.2

/-- The direction in which a link is tangent to another link at a pair of parameter points is
determined. -/
theorem Tan.unique {σ σ' : ℝ} {x : Fin n × ℝ} {y : Fin n' × ℝ} (h : Tan K K' σ x y)
    (h' : Tan K K' σ' x y) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) : σ = σ' := by
  obtain ⟨a, ha, h1⟩ := h
  obtain ⟨a', ha', h2⟩ := h'
  have h3 : (σ * a - σ' * a') • deriv (K x.1) x.2 = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have h4 : σ * a - σ' * a' = 0 := by
    rcases smul_eq_zero.1 h3 with h5 | h5
    · exact h5
    · exact absurd h5 (K.deriv_ne_zero x.1 x.2)
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · rfl
  · exfalso
    linarith
  · exfalso
    linarith
  · rfl

/-- Tangency of two links depends only on the points of the circles, not on the parameters
chosen for them. -/
theorem Tan.congr {σ : ℝ} {x x' : Fin n × ℝ} {y y' : Fin n' × ℝ} (h : Tan K K' σ x y)
    (hx : SameParam x.1 x'.1 x.2 x'.2) (hy : SameParam y.1 y'.1 y.2 y'.2) : Tan K K' σ x' y' := by
  obtain ⟨a, ha, h1⟩ := h
  obtain ⟨hx1, k, hk⟩ := hx
  obtain ⟨hy1, l, hl⟩ := hy
  refine ⟨a, ha, ?_⟩
  have e1 : deriv (K x'.1) x'.2 = deriv (K x.1) x.2 := by
    rw [← hx1]
    have hx2 : x.2 = x'.2 + k * (2 * Real.pi) := by linarith
    rw [hx2]
    exact ((Knot.Link.deriv_periodic_of_periodic (K.periodic x.1)).int_mul k x'.2).symm
  have e2 : deriv (K' y'.1) y'.2 = deriv (K' y.1) y.2 := by
    rw [← hy1]
    have hy2 : y.2 = y'.2 + l * (2 * Real.pi) := by linarith
    rw [hy2]
    exact ((Knot.Link.deriv_periodic_of_periodic (K'.periodic y.1)).int_mul l y'.2).symm
  rw [e1, e2, h1]

/-- The projections of tangent links are tangent. -/
theorem Tan.deriv_eq {σ : ℝ} {x : Fin n × ℝ} {y : Fin n' × ℝ} (h : Tan K K' σ x y)
    (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf K') :
    ∃ a : ℝ, 0 < a ∧ deriv (E y.1) y.2 = (σ * a) • deriv (D x.1) x.2 := by
  obtain ⟨a, ha, h1⟩ := h
  refine ⟨a, ha, ?_⟩
  have eD : D x.1 = fun s => vertProj (K x.1 s) := funext fun s => hD.1 x.1 s
  have eE : E y.1 = fun s => vertProj (K' y.1 s) := funext fun s => hE.1 y.1 s
  rw [eD, eE, deriv_vertProj_comp ((K.contDiff x.1).differentiable (by simp) x.2),
    deriv_vertProj_comp ((K'.contDiff y.1).differentiable (by simp) y.2), h1,
    ← vertProjL_apply, ← vertProjL_apply, map_smul]

/-- A crossing of the projection of `K'` outside the column over `C` is a crossing of the
projection of `K`, when the points of `K'` outside the column are points of `K`. -/
private theorem mem_crossings_of_carrier_aux (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K')
    (hC : ∀ p, vertProj p ∉ C → p ∈ K'.carrier → p ∈ K.carrier) {x : Fin n × ℝ}
    {y : Fin n' × ℝ} (hxy : K' y.1 y.2 = K x.1 x.2) (hx : D x.1 x.2 ∉ C)
    (h : E y.1 y.2 ∈ E.crossings) : D x.1 x.2 ∈ D.crossings := by
  have hED : E y.1 y.2 = D x.1 x.2 := by rw [hE.1, hD.1, hxy]
  -- a second parameter point of `E` over the point
  have key : ∃ j t, E j t = E y.1 y.2 ∧ ¬ SameParam j y.1 t y.2 := by
    obtain ⟨i, j, s, t, hs, ht, hne⟩ := h
    by_cases h1 : SameParam i y.1 s y.2
    · refine ⟨j, t, ht, fun h2 => hne ?_⟩
      obtain ⟨rfl, k, hk⟩ := h1
      obtain ⟨rfl, l, hl⟩ := h2
      exact ⟨rfl, k - l, by push_cast; linarith⟩
    · exact ⟨i, s, hs, h1⟩
  obtain ⟨j, t, hjt, hne⟩ := key
  have hne' : K' j t ≠ K' y.1 y.2 := fun h1 => hne (K'.injective h1)
  have hmem : K' j t ∈ K.carrier := by
    refine hC _ ?_ (Knot.Link.apply_mem_carrier K' j t)
    rw [← hE.1, hjt, hED]
    exact hx
  obtain ⟨i', s', hi'⟩ := Knot.Link.mem_carrier.1 hmem
  refine ⟨i', x.1, s', x.2, ?_, rfl, fun h1 => hne' ?_⟩
  · rw [hD.1, hi', ← hE.1, hjt, hED]
  · rw [← hi', hxy]
    exact PlaneDiagram.link_apply_eq_of_sameParam K h1

/-- (A) Crossings correspond where the two links agree. -/
theorem mem_crossings_iff_of_carrier (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf K')
    (hC : ∀ p, vertProj p ∉ C → (p ∈ K.carrier ↔ p ∈ K'.carrier)) {x : Fin n × ℝ}
    {y : Fin n' × ℝ} (hxy : K' y.1 y.2 = K x.1 x.2) (hx : D x.1 x.2 ∉ C) :
    E y.1 y.2 ∈ E.crossings ↔ D x.1 x.2 ∈ D.crossings := by
  have hED : E y.1 y.2 = D x.1 x.2 := by rw [hE.1, hD.1, hxy]
  constructor
  · exact mem_crossings_of_carrier_aux hD hE (fun p hp => (hC p hp).2) hxy hx
  · exact mem_crossings_of_carrier_aux hE hD (fun p hp => (hC p hp).1) hxy.symm (hED ▸ hx)

/-- (B) **Transport of a run of `K` outside `C` to `K'`.** -/
theorem exists_transport_run (hCc : IsClosed C)
    (hC : ∀ p, vertProj p ∉ C → (p ∈ K.carrier ↔ p ∈ K'.carrier)) {x : Fin n × ℝ}
    {y : Fin n' × ℝ} (hxy : K' y.1 y.2 = K x.1 x.2) {ρ L : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hL : 0 < L) (hout : ∀ t ∈ Icc 0 L, vertProj (K x.1 (x.2 + ρ * t)) ∉ C) :
    ∃ σ δ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧ Tan K K' (σ * ρ) x y ∧
      K' y.1 (y.2 + σ * δ) = K x.1 (x.2 + ρ * L) ∧
      Tan K K' (σ * ρ) (x.1, x.2 + ρ * L) (y.1, y.2 + σ * δ) ∧
      ∀ θ ∈ Ioo 0 δ, ∃ t ∈ Ioo 0 L, K' y.1 (y.2 + σ * θ) = K x.1 (x.2 + ρ * t) := by
  -- the run, as a curve
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => K x.1 (x.2 + ρ * t) with hγdef
  have hγ : ContDiff ℝ ∞ γ :=
    (K.contDiff x.1).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hγ' : ∀ t, HasDerivAt γ (ρ • deriv (K x.1) (x.2 + ρ * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x.2 + ρ * t) ρ t := by
      simpa using ((hasDerivAt_id t).const_mul ρ).const_add x.2
    have h2 : HasDerivAt (K x.1) (deriv (K x.1) (x.2 + ρ * t)) (x.2 + ρ * t) :=
      ((K.contDiff x.1).differentiable (by simp) _).hasDerivAt
    exact h2.scomp t h1
  have hγd : ∀ t, deriv γ t ≠ 0 := by
    intro t
    rw [(hγ' t).deriv]
    have hρ0 : ρ ≠ 0 := by rcases hρ with rfl | rfl <;> norm_num
    exact smul_ne_zero hρ0 (K.deriv_ne_zero x.1 _)
  -- the run stays outside the column a little before and after
  have hopen : IsOpen {t : ℝ | vertProj (γ t) ∉ C} := by
    have hcont : Continuous fun t : ℝ => vertProj (γ t) :=
      vertProjL.continuous.comp hγ.continuous
    exact hCc.isOpen_compl.preimage hcont
  obtain ⟨η, hη, hηout⟩ : ∃ η > 0, ∀ t ∈ Icc (-η) (L + η), vertProj (γ t) ∉ C := by
    obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hopen 0 (hout 0 ⟨le_rfl, hL.le⟩)
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hopen L (hout L ⟨hL.le, le_rfl⟩)
    refine ⟨min ε₁ ε₂ / 2, by positivity, fun t ht => ?_⟩
    have hm1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    have hm2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    rcases lt_or_ge t 0 with h0 | h0
    · refine h1 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1]
    · rcases le_or_gt t L with hL' | hL'
      · exact hout t ⟨h0, hL'⟩
      · refine h2 ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.2]
  have h0mem : (0 : ℝ) ∈ Icc (-η) (L + η) := ⟨by linarith, by linarith⟩
  have hLmem : L ∈ Icc (-η) (L + η) := ⟨by linarith, by linarith⟩
  have h0 : γ 0 = K' y.1 y.2 := by
    rw [hxy]
    simp [hγdef]
  -- the extended run lies in the component of `y`
  have hsub : ∀ t ∈ Icc (-η) (L + η), γ t ∈ range (K' y.1) := by
    have hpre : IsPreconnected (γ '' Icc (-η) (L + η)) :=
      isPreconnected_Icc.image _ hγ.continuous.continuousOn
    have hne : (γ '' Icc (-η) (L + η)).Nonempty := ⟨γ 0, 0, h0mem, rfl⟩
    have hcar : γ '' Icc (-η) (L + η) ⊆ K'.carrier := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hC _ (hηout t ht)).1 (Knot.Link.apply_mem_carrier K x.1 _)
    obtain ⟨j, hj⟩ := K'.exists_subset_range_of_subset_carrier hpre hne hcar
    obtain ⟨s, hs⟩ := hj ⟨0, h0mem, rfl⟩
    have hj' : j = y.1 := (K'.injective (hs.trans h0)).1
    subst hj'
    exact fun t ht => hj ⟨t, ht, rfl⟩
  obtain ⟨σ, ψ, hσ, hψc, hψm, hψ0, hψ, hψd⟩ :=
    Knot.Link.exists_transport hγ hγd (K'.contDiff y.1) (K'.periodic y.1)
      (K'.deriv_ne_zero y.1) (fun s t h => (K'.injective h).2) (a := -η) (b := L + η)
      (by linarith) (by linarith) (by linarith) h0 hsub
  -- tangency along the run
  have htan : ∀ t ∈ Ioo (-η) (L + η),
      Tan K K' (σ * ρ) (x.1, x.2 + ρ * t) (y.1, y.2 + σ * ψ t) := by
    intro t ht
    obtain ⟨c, hc, hcd⟩ := hψd t ht
    refine ⟨c, hc, ?_⟩
    rw [hcd, (hγ' t).deriv, smul_smul]
    congr 1
    ring
  refine ⟨σ, ψ L, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hψm h0mem hLmem hL
    rwa [hψ0] at h1
  · have h1 := htan 0 ⟨by linarith, by linarith⟩
    simpa [hψ0] using h1
  · exact (hψ L hLmem).symm
  · exact htan L ⟨by linarith, by linarith⟩
  · intro θ hθ
    have hcont : ContinuousOn ψ (Icc 0 L) :=
      hψc.mono (Icc_subset_Icc (by linarith) (by linarith))
    have hmem : θ ∈ ψ '' Ioo 0 L := by
      apply intermediate_value_Ioo hL.le hcont
      rwa [hψ0]
    obtain ⟨t, ht, rfl⟩ := hmem
    exact ⟨t, ht, (hψ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm⟩

end Transport

end Diagram
