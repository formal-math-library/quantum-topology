/-
The complement of a simple closed curve in a connected surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# The pieces beside a simple closed curve

No tameness is assumed: the curve has a strip, and every piece of its complement contains one of
the two halves of the strip. So the complement is connected or has two pieces, and then the
closures of both meet the curve at each of its points.

## Main results

* `Canon.exists_pieces_compl_curve`
-/

open Set Function Topology Filter

namespace Canon

/-- **The pieces.** The complement of a simple closed curve is connected, or is two connected open
sets whose closures both meet the curve at the base point. -/
theorem exists_pieces_compl_curve {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (hX : HasPlaneCharts X) {γ : ℝ → X} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    IsPathConnected (range γ)ᶜ ∨ ∃ Q Q' : Set X, IsOpen Q ∧ IsOpen Q' ∧ Disjoint Q Q' ∧
      Q ∪ Q' = (range γ)ᶜ ∧ IsPathConnected Q ∧ IsPathConnected Q' ∧
      γ 0 ∈ closure Q ∧ γ 0 ∈ closure Q' := by
  have := hX.locallyPathConnectedSpace
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := exists_curveStrip hX hγ hper hinj
  set F := range γ
  have hFc : IsClosed F :=
    (show IsCompact (range γ) by
      rw [← hper.image_Icc one_pos 0]
      exact isCompact_Icc.image hγ).isClosed
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  set N := Θ '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  -- the strip is open
  have hNo : IsOpen N := by
    have hR : HasPlaneCharts (ℝ × ℝ) := fun z =>
      ⟨Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph, mem_univ z⟩
    rw [show N = ⋃ a : ℝ, Θ '' (Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ Ioo (-1 : ℝ) 1) by
      refine subset_antisymm ?_ (iUnion_subset fun a => image_mono (prod_mono_left (subset_univ _)))
      rintro _ ⟨p, hp, rfl⟩
      exact mem_iUnion.2 ⟨p.1, p, ⟨⟨by linarith, by linarith⟩, hp.2⟩, rfl⟩]
    refine isOpen_iUnion fun a => isOpen_image_of_planeCharts hR hX (isOpen_Ioo.prod isOpen_Ioo)
      hΘ.continuousOn fun p hp q hq e => ?_
    obtain ⟨n, hn⟩ := hΘi p q (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩) (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩) e
    have h1 : |(n : ℝ)| < 1 := by
      have e1 : q.1 = p.1 + n := congrArg Prod.fst hn
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hn, hn0]
    simp
  -- the halves miss the curve
  have hoff : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → p.2 ≠ 0 → Θ p ∉ F := by
    rintro p hp hp0 ⟨s, hs⟩
    obtain ⟨n, hn⟩ := hΘi p (s, 0) hp (by simp) (hs.symm.trans (hΘ0 s).symm)
    exact hp0 ((mul_eq_zero.1 (congrArg Prod.snd hn).symm).resolve_left (zpow_ne_zero n hε0))
  set Ω : Bool → Set X := fun b => Θ '' (univ ×ˢ cond b (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 0))
  have hΩc : ∀ b, IsConnected (Ω b) := fun b => by
    refine (isConnected_univ.prod ?_).image Θ hΘ.continuousOn
    cases b
    exacts [isConnected_Ioo (by norm_num), isConnected_Ioo zero_lt_one]
  have hΩF : ∀ b, Ω b ⊆ Fᶜ := by
    rintro b _ ⟨p, ⟨-, hp⟩, rfl⟩
    cases b
    · exact hoff p (abs_le.2 ⟨hp.1.le, (hp.2.trans one_pos).le⟩) hp.2.ne
    · exact hoff p (abs_le.2 ⟨((neg_one_lt_zero (R := ℝ)).trans hp.1).le, hp.2.le⟩) hp.1.ne'
  have hΩ0 : ∀ b, γ 0 ∈ closure (Ω b) := fun b => by
    rw [← hΘ0 0]
    refine image_closure_subset_closure_image hΘ ⟨(0, 0), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ]
    refine ⟨trivial, ?_⟩
    cases b <;> simp [closure_Ioo]
  choose x hx using fun b => (hΩc b).nonempty
  set C : Bool → Set X := fun b => connectedComponentIn Fᶜ (x b)
  have hΩC : ∀ b, Ω b ⊆ C b := fun b =>
    (hΩc b).isPreconnected.subset_connectedComponentIn (hx b) (hΩF b)
  have hCo : ∀ b, IsOpen (C b) := fun b => hFc.isOpen_compl.connectedComponentIn
  have hCp : ∀ b, IsPathConnected (C b) := fun b =>
    (hCo b).isConnected_iff_isPathConnected.1 ⟨⟨_, hΩC b (hx b)⟩,
      isPreconnected_connectedComponentIn⟩
  have hall : ∀ y ∈ Fᶜ, y ∈ C true ∪ C false := by
    intro y hy
    set D := connectedComponentIn Fᶜ y
    have hyD : y ∈ D := mem_connectedComponentIn hy
    obtain ⟨z, hzD, hzF⟩ : (closure D ∩ F).Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hno
      have hcl : closure D ⊆ D :=
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hyD) (disjoint_left.1 hno)
      have hclopen : IsClopen D :=
        ⟨closure_subset_iff_isClosed.1 hcl, hFc.isOpen_compl.connectedComponentIn⟩
      have hD : D = univ := hclopen.eq_univ ⟨y, hyD⟩
      exact connectedComponentIn_subset Fᶜ y (hD.ge (mem_univ (γ 0))) (mem_range_self 0)
    obtain ⟨s, rfl⟩ := hzF
    have hzN : γ s ∈ N := ⟨(s, 0), ⟨trivial, by norm_num⟩, hΘ0 s⟩
    obtain ⟨w, ⟨p, ⟨-, hp⟩, rfl⟩, hwD⟩ := mem_closure_iff.1 hzD N hNo hzN
    have hp0 : p.2 ≠ 0 := fun h0 => connectedComponentIn_subset Fᶜ y hwD
      ⟨p.1, by rw [← hΘ0, ← h0]⟩
    obtain ⟨b, hb⟩ : ∃ b, Θ p ∈ Ω b := by
      rcases hp0.lt_or_gt with h | h
      exacts [⟨false, p, ⟨trivial, hp.1, h⟩, rfl⟩, ⟨true, p, ⟨trivial, h, hp.2⟩, rfl⟩]
    have hDC : D = C b := by
      exact (connectedComponentIn_eq hwD).trans (connectedComponentIn_eq (hΩC b hb)).symm
    cases b
    exacts [Or.inr (hDC ▸ hyD), Or.inl (hDC ▸ hyD)]
  have hU : C true ∪ C false = Fᶜ := subset_antisymm
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) hall
  by_cases hd : Disjoint (C true) (C false)
  · exact Or.inr ⟨_, _, hCo true, hCo false, hd, hU, hCp true, hCp false,
      closure_mono (hΩC true) (hΩ0 true), closure_mono (hΩC false) (hΩ0 false)⟩
  · obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 hd
    refine Or.inl ?_
    rw [← hU, show C false = C true from (connectedComponentIn_eq hw').trans
      (connectedComponentIn_eq hw).symm, union_self]
    exact hCp true

end Canon
