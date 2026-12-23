/-
Two cuts that cross once carry no periodic domain.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# A single crossing

If a cut of one family meets a cut of the other family at one point only, where they cross, and
meets no other cut there, every periodic lift has coefficient zero on it: along the second cut,
which is a loop through the crossing, the lift returns to its value while it jumps by the
coefficient.

## Main results

* `FloerAnalysis.Isotopy.IsPeriodicLift.coeff_eq_zero_of_single_crossing`: the statement.
-/

open Set Filter Topology Metric
open Manifold3 (IsCrossingChart)

noncomputable section

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : CutFamily X ι} {G : CutFamily X κ} {b : Set X}

/-- A cut function is continuous along its cut. -/
theorem IsCutFunction.continuousOn_cut {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) :
    ContinuousOn c C := by
  intro p hp
  obtain ⟨U, Up, Um, g, hU, hpU, -, -, -, -, -, -, hun, -, -, hg, -, hgm⟩ :=
    h.sides p hp univ univ_mem
  refine ((hg.continuousAt (hU.mem_nhds hpU)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU), self_mem_nhdsWithin] with x hx hxC
    exact (hgm x ⟨hx, fun hxp => (hun.subset (Or.inl hxp)).2 hxC⟩).symm
  · exact (hgm p ⟨hpU, fun hxp => (hun.subset (Or.inl hxp)).2 hp⟩).symm

/-- **A single crossing.**  A periodic lift has coefficient zero on a cut `i` of the first family
which meets a cut `j` of the second in one point, where they cross, when no other cut of the first
family meets `j` and `j` stays path connected without the crossing. -/
theorem IsPeriodicLift.coeff_eq_zero_of_single_crossing {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G b n m L) {i : ι} {j : κ} {p : X}
    (hp : F.curve i ∩ G.curve j = {p}) (hdis : ∀ k, k ≠ i → Disjoint (F.curve k) (G.curve j))
    (hch : ∃ c, IsCrossingChart univ F.union G.union p c)
    (hcon : IsPathConnected (G.curve j \ {p})) : n i = 0 := by
  classical
  obtain ⟨hpi, hpj⟩ := hp.symm.subset (mem_singleton p)
  obtain ⟨c, hct, hc0, hcax⟩ := hch
  set ψ : ℂ → X := fun z => (c.symm z : X) with hψ
  have hψc : ContinuousOn ψ (ball (0 : ℂ) 1) := by
    rw [← hct]
    exact continuous_subtype_val.comp_continuousOn c.continuousOn_symm
  have hψo : ∀ r ≤ (1 : ℝ), IsOpen (ψ '' ball 0 r) := fun r hr => by
    rw [hψ, ← image_image Subtype.val c.symm]
    exact isOpen_univ.isOpenMap_subtype_val _
      (c.symm.isOpen_image_of_subset_source isOpen_ball
        (by rw [c.symm_source, hct]; exact ball_subset_ball hr))
  have hp1 : ψ 0 = p := hc0
  -- a neighbourhood with these two cuts only
  set N₀ : Set X := ((⋃ k ∈ ({i}ᶜ : Set ι), F.curve k) ∪ ⋃ k ∈ ({j}ᶜ : Set κ), G.curve k)ᶜ
  have hN₀ : N₀ ∈ 𝓝 p := by
    refine (((Set.toFinite _).isClosed_biUnion fun k _ => (F.isCut k).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun k _ => (G.isCut k).isClosed)).isOpen_compl.mem_nhds ?_
    rintro (h | h) <;> obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 h
    exacts [hk (F.eq_of_mem hpk hpi), hk (G.eq_of_mem hpk hpj)]
  obtain ⟨U, Up, Um, g, hU, hpU, hUN, hUp, hUm, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    (F.isCut i).sides p hpi N₀ hN₀
  obtain ⟨r, hr, hr1, hrU⟩ : ∃ r > 0, r ≤ (1 : ℝ) ∧ ψ '' ball 0 r ⊆ U := by
    have h := (hψc.continuousAt (ball_mem_nhds (0 : ℂ) one_pos)).preimage_mem_nhds
      (hp1.symm ▸ hU.mem_nhds hpU)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
      image_subset_iff.2 ((ball_subset_ball (min_le_left _ _)).trans hrU)⟩
  have hbd : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  -- the two half discs
  have hoff : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → ψ z ∈ U \ F.curve i := fun z hz hz0 =>
    ⟨hrU (mem_image_of_mem ψ hz), fun h => hz0 ((hcax z (hbd hz)).1.1 (F.mem_union.2 ⟨i, h⟩))⟩
  have hhalf : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < ε * z.im} ⊆ Up ∨
      ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < ε * z.im} ⊆ Um := by
    intro ε hε
    have hconv : Convex ℝ {z : ℂ | z ∈ ball (0 : ℂ) r ∧ 0 < ε * z.im} :=
      (convex_ball 0 r).inter ((convex_Ioi (0 : ℝ)).linear_preimage (ε • Complex.imLm))
    refine (hconv.isPreconnected.image ψ (hψc.mono fun z hz => hbd hz.1)).subset_or_subset hUp hUm
      hd ?_
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    rw [hun]
    exact hoff z hz fun h => by simp [h] at hz0
  set zp : ℂ := ((r / 2 : ℝ) : ℂ) * Complex.I with hzp
  have hseg : ∀ t : ℝ, |t| ≤ r / 2 → ((t : ℂ) * Complex.I) ∈ ball (0 : ℂ) r := fun t ht => by
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one]
    linarith
  have hzp' : zp ∈ ball (0 : ℂ) r := hseg _ (by rw [abs_of_pos (by linarith)])
  have hzm' : -zp ∈ ball (0 : ℂ) r := by simpa using hzp'
  have hp' : ψ zp ∈ ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < (1 : ℝ) * z.im} :=
    ⟨zp, ⟨hzp', by simp [hzp]; linarith⟩, rfl⟩
  have hm' : ψ (-zp) ∈ ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < (-1 : ℝ) * z.im} :=
    ⟨-zp, ⟨hzm', by simp [hzp]; linarith⟩, rfl⟩
  have hnot : ∀ V W : Set X, Disjoint V W → p ∈ closure W → W ⊆ U \ F.curve i →
      ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < (1 : ℝ) * z.im} ⊆ V →
      ψ '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < (-1 : ℝ) * z.im} ⊆ V → False := by
    intro V W hVW hpW hWU h1 h2
    obtain ⟨_, ⟨z, hz, rfl⟩, hzW⟩ := mem_closure_iff.1 hpW _ (hψo r hr1)
      (hp1 ▸ mem_image_of_mem ψ (mem_ball_self hr))
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact disjoint_left.1 hVW (h2 ⟨z, ⟨hz, by linarith⟩, rfl⟩) hzW
    · have hmem : ψ z ∈ F.union := (hcax z (hbd hz)).1.2 h
      obtain ⟨k, hk⟩ := F.mem_union.1 hmem
      rcases eq_or_ne k i with rfl | hne
      · exact (hWU hzW).2 hk
      · exact hUN (hrU ⟨z, hz, rfl⟩) (Or.inl (mem_iUnion₂.2 ⟨k, hne, hk⟩))
    · exact disjoint_left.1 hVW (h1 ⟨z, ⟨hz, by linarith⟩, rfl⟩) hzW
  have hopp : (ψ zp ∈ Up ∧ ψ (-zp) ∉ Up) ∨ (ψ zp ∉ Up ∧ ψ (-zp) ∈ Up) := by
    rcases hhalf 1 (Or.inl rfl) with h1 | h1 <;> rcases hhalf (-1) (Or.inr rfl) with h2 | h2
    · exact (hnot Up Um hd hclm (fun x hx => hun.subset (Or.inr hx)) h1 h2).elim
    · exact Or.inl ⟨h1 hp', fun h => disjoint_left.1 hd h (h2 hm')⟩
    · exact Or.inr ⟨fun h => disjoint_left.1 hd h (h1 hp'), h2 hm'⟩
    · exact (hnot Um Up hd.symm hclp (fun x hx => hun.subset (Or.inl hx)) h1 h2).elim
  -- the segment of the second cut through the crossing and the way back
  have hsegG : ∀ t : ℝ, |t| ≤ r / 2 → ψ ((t : ℂ) * Complex.I) ∈ G.curve j := fun t ht => by
    have hm : ψ ((t : ℂ) * Complex.I) ∈ G.union := (hcax _ (hbd (hseg t ht))).2.2 (by simp)
    obtain ⟨k, hk⟩ := G.mem_union.1 hm
    rcases eq_or_ne k j with rfl | hne
    · exact hk
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩))
        (hUN (hrU (mem_image_of_mem ψ (hseg t ht))))
  have habs : ∀ t : unitInterval, |(2 * (t : ℝ) - 1) * (r / 2)| ≤ r / 2 := fun t => by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < r / 2 by linarith)]
    exact mul_le_of_le_one_left (by linarith)
      (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  let σ : Path (ψ (-zp)) (ψ zp) :=
    { toFun := fun t => ψ ((((2 * (t : ℝ) - 1) * (r / 2) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := hψc.comp_continuous (by fun_prop) fun t => hbd (hseg _ (habs t))
      source' := by congr 1; simp [hzp]
      target' := by congr 1; norm_num [hzp] }
  have hne0 : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → ψ z ≠ p := fun z hz hz0 h =>
    (hoff z hz hz0).2 (h ▸ hpi)
  obtain ⟨τ, hτ⟩ := hcon.joinedIn (ψ zp)
    ⟨by simpa [hzp] using hsegG (r / 2) (by rw [abs_of_pos (by linarith)]),
      hne0 zp hzp' (by simp [hzp]; linarith)⟩
    (ψ (-zp))
    ⟨by simpa [hzp] using hsegG (-(r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]),
      hne0 _ hzm' (by simp [hzp]; linarith)⟩
  set γ := σ.trans τ
  have hγ : ∀ t, γ t ∈ G.curve j := fun t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hsegG _ (habs _), (hτ _).1]
  -- the value comes back
  have hm : Continuous fun t => G.combo m (γ t) := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    rcases eq_or_ne k j with rfl | hne
    · exact (G.isCut k).continuousOn_cut.comp_continuous γ.continuous hγ
    · exact (G.isCut k).continuousOn.comp_continuous γ.continuous fun t h =>
        hne (G.eq_of_mem h (hγ t))
  let l : C(unitInterval, ℝ) := ⟨fun t => L (γ t) - G.combo m (γ t),
    (L.continuous.comp γ.continuous).sub hm⟩
  have hl : ∀ t, (l t : AddCircle (1 : ℝ)) = (F.combo n (γ t) : AddCircle (1 : ℝ)) := fun t => by
    show ((L (γ t) - G.combo m (γ t) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub, ← hL.1 (γ t), AddCircle.coe_add, add_sub_cancel_right]
  have hsum := sum_mul_crossing F n γ l hl
  rw [show l 1 = l 0 by simp [l], sub_self, Finset.sum_eq_single i
    (fun k _ hk => by
      rw [crossing_eq_zero (F.isCut k) γ fun t h => disjoint_left.1 (hdis k hk) h (hγ t), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), crossing_trans,
    crossing_eq_zero (F.isCut i) τ fun t h => (hτ t).2 (hp.subset ⟨h, (hτ t).1⟩), add_zero] at hsum
  have hσU : ∀ t, σ t ∈ U := fun t => hrU (mem_image_of_mem ψ (hseg _ (habs t)))
  rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [crossing_eq_one (F.isCut i) hg hgp hgm σ hσU h2 h1, mul_one] at hsum
    exact_mod_cast hsum
  · rw [crossing_eq_neg_one (F.isCut i) hg hgp hgm σ hσU h2 h1, mul_neg_one, neg_eq_zero] at hsum
    exact_mod_cast hsum

end FloerAnalysis.Isotopy
