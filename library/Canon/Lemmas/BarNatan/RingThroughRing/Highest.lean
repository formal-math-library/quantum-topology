/-
The highest component of a link, along a family of links in general position.
-/
import Canon.Diagram.Projection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The highest component of a link

Seen from above, a component of a link may lie over all the others wherever it crosses them.  This
stays so along a smooth family of links in general position: a crossing of two components is
transversal and does not appear or disappear, and the two points of the link there do not change
their order.

## Main definitions and results

* `AdditionalLemmas.IsHighest`: a component that lies over the others.
* `AdditionalLemmas.IsHighest.family`: it does so along a family in general position.
-/

open Set Filter Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas

variable {n : ℕ}

/-- The component `i` of the link `L` lies over all other components wherever it crosses them, if
`ε` is `1`, and under them if `ε` is `-1`. -/
def IsHighest (ε : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : Prop :=
  ∀ j ≠ i, ∀ s t, vertProj (L j s) = vertProj (L i t) → ε * L j s 2 < ε * L i t 2

/-- Two smooth plane curves that depend on a parameter and cross transversally still cross nearby
when the parameter changes. -/
theorem eventually_exists_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {f g : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {t s u : ℝ} (h : f (t, s) = g (t, u))
    (hl : LinearIndependent ℝ ![deriv (fun x => f (t, x)) s, deriv (fun x => g (t, x)) u])
    {V : Set (ℝ × ℝ × ℝ)} (hV : V ∈ 𝓝 (t, s, u)) :
    ∀ᶠ t' in 𝓝 t, ∃ s' u', (t', s', u') ∈ V ∧ f (t', s') = g (t', u') := by
  let F : ℝ × ℝ × ℝ → ℝ × E := fun q => (q.1, f (q.1, q.2.1) - g (q.1, q.2.2))
  have hF : ContDiff ℝ 1 F := contDiff_fst.prodMk ((hf.comp (contDiff_fst.prodMk
    (contDiff_fst.comp contDiff_snd))).sub (hg.comp (contDiff_fst.prodMk
      (contDiff_snd.comp contDiff_snd))))
  have hd : HasStrictFDerivAt F (fderiv ℝ F (t, s, u)) (t, s, u) :=
    hF.contDiffAt.hasStrictFDerivAt one_ne_zero
  -- the three partial derivatives
  have h1 : (fderiv ℝ F (t, s, u) (1, 0, 0)).1 = 1 := by
    have hγ : HasDerivAt (fun x : ℝ => (x, s, u)) (1, 0, 0) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_const t u))
    have h := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, s, u)) t hd.hasFDerivAt.fst hγ
    exact h.unique (hasDerivAt_id' t)
  have h2 : fderiv ℝ F (t, s, u) (0, 1, 0) = (0, deriv (fun x => f (t, x)) s) := by
    have hγ : HasDerivAt (fun x : ℝ => (t, x, u)) (0, 1, 0) s :=
      (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
    have h := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (t, x, u)) s hd.hasFDerivAt hγ
    have hs : DifferentiableAt ℝ (fun x => f (t, x)) s :=
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero).differentiableAt
    exact h.unique (HasDerivAt.prodMk (hasDerivAt_const s t) (hs.hasDerivAt.sub_const (g (t, u))))
  have h3 : fderiv ℝ F (t, s, u) (0, 0, 1) = (0, -deriv (fun x => g (t, x)) u) := by
    have hγ : HasDerivAt (fun x : ℝ => (t, s, x)) (0, 0, 1) u :=
      (hasDerivAt_const u t).prodMk ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))
    have h := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (t, s, x)) u hd.hasFDerivAt hγ
    have hs : DifferentiableAt ℝ (fun x => g (t, x)) u :=
      ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero).differentiableAt
    exact h.unique (HasDerivAt.prodMk (hasDerivAt_const u t) (hs.hasDerivAt.const_sub (f (t, s))))
  have hsurj : (fderiv ℝ F (t, s, u)).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, w⟩ -
    have hspan := hl.span_eq_top_of_card_eq_finrank' (by simp [hE])
    have hw : w - a • (fderiv ℝ F (t, s, u) (1, 0, 0)).2 ∈ Submodule.span ℝ
      (range ![deriv (fun x => f (t, x)) s, deriv (fun x => g (t, x)) u]) :=
        hspan ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      Submodule.mem_span_pair] at hw
    obtain ⟨b, c, hbc⟩ := hw
    refine ⟨a • (1, 0, 0) + b • (0, 1, 0) + (-c) • (0, 0, 1), ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_add, map_add, map_smul, map_smul, map_smul, h2, h3]
    refine Prod.ext ?_ ?_
    · simp [h1]
    · show a • (fderiv ℝ F (t, s, u) (1, 0, 0)).2 + b • _ + (-c) • -_ = w
      rw [neg_smul_neg, add_assoc, hbc, add_sub_cancel]
  have hmap := hd.map_nhds_eq_of_surj hsurj
  have h0 : F (t, s, u) = (t, 0) := Prod.ext rfl (sub_eq_zero.2 h)
  have hFV : F '' V ∈ 𝓝 (t, (0 : E)) := by
    rw [← h0, ← hmap]
    exact image_mem_map hV
  have hc : Tendsto (fun t' : ℝ => (t', (0 : E))) (𝓝 t) (𝓝 (t, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto t
  filter_upwards [hc hFV] with t' ht'
  obtain ⟨⟨t'', s', u'⟩, hq, hqe⟩ := ht'
  obtain ⟨rfl, h4⟩ := Prod.mk.inj hqe
  exact ⟨s', u', hq, sub_eq_zero.1 h4⟩

theorem contDiff_vertProj : ContDiff ℝ ∞ vertProj := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_euclidean.1 contDiff_id 0
  · exact contDiff_euclidean.1 contDiff_id 1

/-- Points of space with the same projection and the same height are equal. -/
theorem eq_of_vertProj_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : vertProj x = vertProj y)
    (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact congrFun (congrArg WithLp.ofLp h) 0
  · exact congrFun (congrArg WithLp.ofLp h) 1
  · exact h2

/-- **A component stays over the others** along a smooth family of links in general position. -/
theorem IsHighest.family
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t)) {ε : ℝ} (hε : ε ≠ 0)
    {i : Fin n} (h0 : IsHighest ε (Φ 0) i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsHighest ε (Φ t) i := by
  have hproj : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj (Φ p.1 j p.2) := fun j =>
    contDiff_vertProj.comp (hΦ j)
  have hz : ∀ j, Continuous fun p : ℝ × ℝ => ε * Φ p.1 j p.2 2 := fun j =>
    continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp (hΦ j).continuous)
  have hlt : ∀ {t j s u}, j ≠ i → vertProj (Φ t j s) = vertProj (Φ t i u) →
      ε * Φ t i u 2 ≤ ε * Φ t j s 2 → ε * Φ t i u 2 < ε * Φ t j s 2 := fun hj hp hle =>
    hle.lt_of_ne fun he =>
      hj ((Φ _).injective (eq_of_vertProj_eq hp (mul_left_cancel₀ hε he).symm)).1
  -- the times at which another component lies over the component `i`
  let K : Set ℝ := ⋃ j ∈ {j | j ≠ i}, Prod.fst '' {q : ℝ × ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ
    (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∧
      vertProj (Φ q.1 j q.2.1) = vertProj (Φ q.1 i q.2.2) ∧
        ε * Φ q.1 i q.2.2 2 ≤ ε * Φ q.1 j q.2.1 2}
  have hK : IsClosed K := by
    refine (toFinite _).isClosed_biUnion fun j _ => (IsCompact.image ?_ continuous_fst).isClosed
    have h1 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    have h2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2) := by fun_prop
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_eq ((hproj j).continuous.comp h1) ((hproj i).continuous.comp h2)).inter
        (isClosed_le ((hz i).comp h2) ((hz j).comp h1)))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ K → IsHighest ε (Φ t) i := by
    intro t ht hK j hj s u hp
    by_contra! hle
    obtain ⟨s', hs', hss⟩ := (((Φ t).periodic j).exists_mem_Ico₀ Real.two_pi_pos s)
    obtain ⟨u', hu', huu⟩ := (((Φ t).periodic i).exists_mem_Ico₀ Real.two_pi_pos u)
    rw [hss, huu] at hp hle
    exact hK (mem_biUnion hj
      ⟨(t, s', u'), ⟨⟨ht, ⟨hs'.1, hs'.2.le⟩, hu'.1, hu'.2.le⟩, hp, hle⟩, rfl⟩)
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ K → ∀ᶠ t' in 𝓝 t, ¬ IsHighest ε (Φ t') i := by
    intro t ht hK
    obtain ⟨j, hj, ⟨t', s, u⟩, ⟨-, hp, hle⟩, rfl⟩ := mem_iUnion₂.1 hK
    obtain ⟨D, hDp, -⟩ := hD t' ht
    have hl := D.transversal (i := j) (j := i) (s := s) (t := u) (by rw [hDp, hDp]; exact hp)
      fun h => hj h.1
    have hV : {q : ℝ × ℝ × ℝ | ε * Φ q.1 i q.2.2 2 < ε * Φ q.1 j q.2.1 2} ∈ 𝓝 (t', s, u) :=
      (isOpen_lt ((hz i).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)))
        ((hz j).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)))).mem_nhds
          (hlt hj hp hle)
    have e : ∀ k, D k = fun x => vertProj (Φ t' k x) := fun k => funext (hDp k)
    rw [e, e] at hl
    filter_upwards [eventually_exists_eq (by simp) ((hproj j).of_le (by simp))
      ((hproj i).of_le (by simp)) hp hl hV] with t'' ⟨s', u', h1, h2⟩ h3
    exact lt_asymm (h3 j hj s' u' h2) h1
  by_contra hno
  have htK : t ∈ K := by_contra fun h => hno (hmem t ht h)
  have h0K : (0 : ℝ) ∉ K := fun h =>
    (hopen 0 (left_mem_Icc.2 zero_le_one) h).self_of_nhds h0
  obtain ⟨t', ht', h1, h2⟩ := isPreconnected_Icc (interior {t | ¬ IsHighest ε (Φ t) i}) Kᶜ
    isOpen_interior hK.isOpen_compl (fun t ht => by
      by_cases h : t ∈ K
      · exact .inl (mem_interior_iff_mem_nhds.2 (hopen t ht h))
      · exact .inr h)
    ⟨t, ht, mem_interior_iff_mem_nhds.2 (hopen t ht htK)⟩ ⟨0, left_mem_Icc.2 zero_le_one, h0K⟩
  exact interior_subset h1 (hmem t' ht' h2)

end AdditionalLemmas

end
