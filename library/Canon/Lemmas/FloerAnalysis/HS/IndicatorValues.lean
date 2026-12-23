/-
Values of lifted domains on the pieces of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.ISO.SideIndicator

/-!
# Values on a piece

Let `L` be a lift of a domain with coefficients `N` and let an open connected piece of the
surface meet, among the cuts of non-zero coefficient, listed ones only, each with an indicator of
a side.  Near a point of the piece off the listed cuts the domain is one integral combination of
the indicators.  So whatever is known of the domain near such points holds of the combination.

## Main results

* `FloerAnalysis.Isotopy.exists_sum_indicator_spec`: the combination on a piece.
* `FloerAnalysis.Isotopy.coeff_eq_zero_of_tips`: short paths kill the coefficients of a family.
-/

open Set Filter Topology

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {κ ι σ : Type*} [Fintype κ] [Fintype ι] [Fintype σ]
  {F : κ → CutFamily X ι} {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}

/-- **The combination on a piece.**  The coefficient `n c` vanishes with that of the cut `s c`;
near a point of the piece off the listed cuts every property that holds of the domain holds of
the combination. -/
theorem exists_sum_indicator_spec
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {T : Set X}
    (hT : IsOpen T) (hconn : IsPreconnected T) {s : σ → κ × ι} (hs : Function.Injective s)
    {g : σ → X → ℤ} (hg : ∀ c, IsSideIndicator T ((F (s c).1).curve (s c).2) (g c))
    (hcurve : ∀ c, IsPreconnected ((F (s c).1).curve (s c).2 ∩ T))
    (hrest : ∀ a i, (a, i) ∉ range s → N a i = 0 ∨ Disjoint ((F a).curve i) T) :
    ∃ (n : σ → ℤ) (e : ℤ), (∀ c, n c = 0 ↔ N (s c).1 (s c).2 = 0) ∧
      ∀ p ∈ T, (∀ c, p ∉ (F (s c).1).curve (s c).2) → ∀ P : ℤ → Prop,
        (∀ᶠ x in 𝓝 p, x ∉ ⋃ a, (F a).union → P (φ x)) → P (e + ∑ c, n c * g c p) := by
  classical
  set G : κ → ι → X → ℤ := fun a i => Function.extend s g (fun _ => 0) (a, i) with hG
  have hGs : ∀ c, G (s c).1 (s c).2 = g c := fun c => hs.extend_apply g (fun _ => 0) c
  have hG0 : ∀ a i, (a, i) ∉ range s → G a i = 0 := fun a i h =>
    Function.extend_apply' g (fun _ => (0 : X → ℤ)) (a, i) h
  have hind : ∀ a i, N a i ≠ 0 → IsSideIndicator T ((F a).curve i) (G a i) ∧
      IsPreconnected ((F a).curve i ∩ T) := by
    intro a i hN
    by_cases h : (a, i) ∈ range s
    · obtain ⟨c, hc⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc.symm
      exact ⟨(hGs c).symm ▸ hg c, hcurve c⟩
    · have hd := (hrest a i h).resolve_left hN
      rw [hG0 a i h, disjoint_iff_inter_eq_empty.1 hd]
      exact ⟨isSideIndicator_zero hd, isPreconnected_empty⟩
  obtain ⟨n, e, hn, hφ⟩ := exists_eq_sum_indicator hL hT hconn (g := G)
    (fun a i h => (hind a i h).1) fun a i h => (hind a i h).2
  refine ⟨fun c => n (s c).1 (s c).2, e, fun c => hn _ _, fun p hp hoff P hP => ?_⟩
  have hsum : ∀ x, ∑ a, ∑ i, n a i * G a i x = ∑ c, n (s c).1 (s c).2 * g c x := fun x => by
    rw [← Fintype.sum_prod_type' (f := fun a i => n a i * G a i x)]
    refine (Fintype.sum_of_injective s hs _ _ (fun ai h => ?_) fun c => ?_).symm
    · rw [hG0 ai.1 ai.2 h]; simp
    · rw [hGs c]
  have hev : ∀ᶠ x in 𝓝 p, x ∈ T ∧ ∀ c, g c x = g c p := by
    refine (hT.eventually_mem hp).and (eventually_all.2 fun c => ?_)
    have h := (hg c).continuousOn.continuousAt
      ((hT.sdiff ((F (s c).1).isCut (s c).2).isClosed).mem_nhds ⟨hp, hoff c⟩)
    exact h.eventually_mem ((isOpen_discrete {g c p}).mem_nhds rfl)
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hev.and hP)
  obtain ⟨x, hxU, hxD⟩ :=
    (dense_compl_iUnion (F := F)).inter_open_nonempty U hUo ⟨p, hpU⟩
  obtain ⟨⟨hxT, hxg⟩, hxP⟩ := hU x hxU
  convert hxP hxD using 1
  rw [hφ x hxT hxD, hsum]
  simp only [hxg]

/-- **Short paths kill a family.**  If for every cut of a family and each sign a path that misses
the other families runs from a zero of the domain to a point where it is non-negative and crosses
this cut once with that sign and the others of its family zero times, all coefficients of the
family are zero. -/
theorem coeff_eq_zero_of_tips
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {a : κ}
    (htips : ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x y, x ∉ ⋃ l, (F l).union ∧
      y ∉ ⋃ l, (F l).union ∧ φ x = 0 ∧ 0 ≤ φ y ∧ ∃ γ : Path x y,
        (∀ t, γ t ∉ otherCuts F a) ∧ crossing ((F a).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F a).isCut j) γ = 0) : N a = 0 := by
  classical
  funext i
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 ≤ (N a i : ℝ) * e := by
    intro e he
    obtain ⟨x, y, hx, hy, hx0, hy0, γ, hγ, hi, hj⟩ := htips i e he
    have h := sum_crossing_eq_sub hL hx hy γ hγ
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, hi, hx0] at h
    rw [h]
    simpa using hy0
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have : (N a i : ℝ) = 0 := by linarith
  exact_mod_cast this

end FloerAnalysis.Isotopy
