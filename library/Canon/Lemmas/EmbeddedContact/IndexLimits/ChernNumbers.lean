/-
Relative Chern numbers are additive in broken limits.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.ZeroBoxes
import Canon.Lemmas.EmbeddedContact.IndexLimits.ZeroCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Heights

/-!
# Relative Chern numbers in broken limits

## Main results

* `EmbeddedContact.IsBrokenLimit.eventually_sum_chern_eq`: relative Chern numbers are additive in
  broken limits.
-/

open Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

variable [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → Parametrisation M}
  {d : ∀ n, K n → ℕ} {l : ℕ} {a : ℕ → Fin l → ℝ} {𝒞 : Fin l → Set (ℝ × M) →₀ ℕ}
  {r : Fin (l + 1) → Set M →₀ ℕ} {v : ∀ i, ↥(𝒞 i).support → Parametrisation M}

/-- **Relative Chern numbers are additive in broken limits**, for a section whose zeros along the
levels are transverse and lie at simple points. -/
theorem IsBrokenLimit.eventually_sum_chern_eq (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h : IsBrokenLimit α (complexStructure α J) Z c a 𝒞 r)
    (hψr : ∀ j, ∀ C ∈ (r j).support, ∀ y ∈ C, ψ y ≠ 0)
    (hv : ∀ i, IsResolution α (complexStructure α J) (r i.succ) (r i.castSucc) (𝒞 i) (v i))
    (hs : ∀ i k, ∀ z ∈ (v i k).interior, ψ ((v i k).map z).2 = 0 →
      zeroSign α (fun z => ((v i k).map z).2) (fun z => ψ ((v i k).map z).2) z ≠ 0)
    (hψ1 : ∀ i, ∀ q : ℝ × M, ψ q.2 = 0 → (fibre (v i) q).Subsingleton)
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n))
    {x' : ∀ i, ↥(𝒞 i).support → ℤ} (hx' : ∀ i k, HasRelativeChernNumber α ψ (v i k) (x' i k)) :
    ∀ᶠ n in atTop, ∀ x : K n → ℤ, (∀ k, HasRelativeChernNumber α ψ (u n k) (x k)) →
      ∑ k, d n k * x k = ∑ i, ∑ k : ↥(𝒞 i).support, 𝒞 i (k : Set (ℝ × M)) * x' i k := by
  classical
  choose F B R hB hBd hFB hy using fun i => (hv i).exists_boxes hα hJ he hψ hψα
    (fun k => (hx' i k).1) (hs i) (hψ1 i) (h.tendstoCurve i) hZ hc (hx' i)
  have hψo : IsOpen {y : M | ψ y ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := id) hψ.continuous
  obtain ⟨S, hS⟩ := h.exists_abs_sub_le fun j C hC => hψo.mem_nhdsSet.2 (hψr j C hC)
  -- all zeros lie in the boxes
  have h1 : ∀ᶠ n in atTop, ∀ i, ∀ q ∈ (Icc (-S) S ×ˢ {y : M | ψ y = 0}) \ ⋃ q ∈ F i, B i q,
      raise (a n i) q ∉ Z n := by
    refine eventually_all.2 fun i => (h.tendstoCurve i).eventually_notMem _ ?_ (subset_univ _) ?_
    · exact (isCompact_Icc.prod (isOpen_compl_iff.1 hψo).isCompact).diff
        (isOpen_biUnion fun q hq => (hB i q hq).1)
    · intro q hq
      by_contra h1
      obtain ⟨q', hq', h2⟩ := hFB i q ((hv i).currentWeight_ne_zero_iff.1 h1) hq.1.2
      exact hq.2 (mem_biUnion hq' h2)
  -- the levels are far apart
  have h2 : ∀ᶠ n in atTop, ∀ i j : Fin l, i < j → R i + R j < a n j - a n i :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((h.tendsto_sub i j hij).eventually_gt_atTop _).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hij
  filter_upwards [hS, h1, h2, eventually_all.2 hy] with n hS h1 h2 hy x hx
  choose y hyn hyd using fun i => hy i fun k => (hx k).1
  have h3 (k : K n) : x k = ∑ p : Σ i, ↥(F i), y p.1 p.2 k := by
    obtain ⟨-, -, _, hus, -⟩ := (hx k).1
    have hI := (u n k).isOpen_interior
    refine (hx k).eq_sum_of_hasZeroCount hα hJ hψ hψα (O := fun p : Σ i, ↥(F i) =>
      {z ∈ (u n k).interior | raise (-a n p.1) ((u n k).map z) ∈ B p.1 p.2})
      (fun p => ⟨?_, sep_subset _ _⟩) (fun p q hpq => ?_) (fun z hz h0 => ?_)
      fun p => hyn p.1 p.2 p.2.2 k
    · have hr : Continuous fun q : ℝ × M => raise (-a n p.1) q := by
        simp only [raise]
        fun_prop
      exact (hr.comp_continuousOn
        hus.continuousOn).isOpen_inter_preimage hI (hB p.1 p.2 p.2.2).1
    · have h3 {p q : Σ i, ↥(F i)} {z : (u n k).Domain} (hpq : p.1 < q.1)
          (hp : raise (-a n p.1) ((u n k).map z) ∈ B p.1 p.2)
          (hq : raise (-a n q.1) ((u n k).map z) ∈ B q.1 q.2) : False := by
        have h3 := abs_le.1 ((hB p.1 p.2 p.2.2).2 _ hp)
        have h4 := abs_le.1 ((hB q.1 q.2 q.2.2).2 _ hq)
        have h5 := h2 p.1 q.1 hpq
        simp only [raise] at h3 h4
        linarith [h3.2, h4.1]
      refine disjoint_left.2 fun z hp hq => ?_
      rcases lt_trichotomy p.1 q.1 with h4 | h4 | h4
      · exact h3 h4 hp.2 hq.2
      · obtain ⟨i, p⟩ := p
        obtain ⟨j, q⟩ := q
        obtain rfl : i = j := h4
        exact disjoint_left.1 (hBd i p.2 q.2 fun h => hpq (by rw [Subtype.ext h])) hp.2 hq.2
      · exact h3 h4 hq.2 hp.2
    · obtain ⟨i, hi⟩ := hS _ (hZ n k ⟨z, hz, rfl⟩) (not_not.2 h0)
      have h4 : raise (a n i) (raise (-a n i) ((u n k).map z)) = (u n k).map z := by simp [raise]
      by_contra! h5
      refine h1 i (raise (-a n i) ((u n k).map z)) ⟨⟨abs_le.1 hi, h0⟩, fun h6 => ?_⟩
        (h4.symm ▸ hZ n k ⟨z, hz, rfl⟩)
      obtain ⟨q, hq, h6⟩ := mem_iUnion₂.1 h6
      exact h5 ⟨i, q, hq⟩ ⟨hz, h6⟩
  simp only [h3, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hyd i]
  exact Finset.sum_coe_sort (F i) fun q => ∑ k, d n k * y i q k

end EmbeddedContact
