/-
A Montesinos link with k rational tangles has no bridge position with fewer than k maxima.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Montesinos.Invariance
import Canon.Bridge.Proofs.Montesinos.MaximaPosition
import Canon.Bridge.Proofs.Montesinos.TangleMontesinos
import Canon.Knot.LinkBridgeNumber
import Canon.Knot.MontesinosLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Montesinos.Bridge.Reflections
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem

/-!
# The lower bound for the bridge number of Montesinos links

The diagram of `M(e; r₁, …, rₖ)` has a colouring by the reflections of the dual of the geometric
representation of the Coxeter group of the `k`-gon with labels the denominators.  It goes over
to the diagram of a bridge position, on which as many colours as there are maxima generate; each
is a reflection, and fewer than `k` of these fix a common non-zero vector.

## Main results

* `Knot.MontesinosBridge.exists_cycle_matrix`: the Coxeter matrix of the polygon.
* `Knot.IsMontesinosLink.length_le_of_isotopicB`
* `Knot.IsMontesinosLink.linkBridgeNumber_eq_length_of_exists`: a Morse position with at most
  `k` maxima gives the bridge number `k`.
-/

noncomputable section

open scoped Manifold
open Module Canon

namespace Knot.MontesinosBridge

/-- A Coxeter matrix on a cycle of at least three letters with prescribed entries, at least `2`,
between neighbours. -/
theorem exists_cycle_matrix {k : ℕ} (hk : 3 ≤ k) (α : Fin k → ℕ) (hα : ∀ i, 2 ≤ α i) :
    ∃ W : CoxeterMatrix (Fin k),
      ∀ i j : Fin k, (j : ℕ) = (i + 1 : ℕ) % k → W i j = α i := by
  have : NeZero k := ⟨by omega⟩
  let step : Fin k → Fin k → Prop := fun i j => (j : ℕ) = (i + 1 : ℕ) % k
  have hirr : ∀ i, ¬ step i i := fun i h => by
    have := i.2
    rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h' | h'
    · rw [show step i i ↔ (i : ℕ) = (i + 1 : ℕ) % k from Iff.rfl, Nat.mod_eq_of_lt h'] at h
      omega
    · rw [show step i i ↔ (i : ℕ) = (i + 1 : ℕ) % k from Iff.rfl,
        show (i : ℕ) + 1 = k by omega, Nat.mod_self] at h
      omega
  have hanti : ∀ i j, step i j → ¬ step j i := fun i j h h' => by
    simp only [step] at h h'
    have := i.2
    have := j.2
    rw [h, Nat.mod_add_mod] at h'
    rcases Nat.lt_or_ge ((i : ℕ) + 1 + 1) k with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'
      omega
    · have h3 : ((i : ℕ) + 1 + 1) % k = (i : ℕ) + 1 + 1 - k := by
        rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
  classical
  refine ⟨{
    M := Matrix.of fun i j =>
      if i = j then 1 else if step i j then α i else if step j i then α j else 0
    isSymm := Matrix.IsSymm.ext fun i j => ?_
    diagonal := fun i => by simp
    off_diagonal := fun i j hij => by
      simp only [Matrix.of_apply, if_neg hij]
      have := hα i
      have := hα j
      split_ifs <;> omega }, fun i j h => ?_⟩
  · simp only [Matrix.of_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [if_neg hij, if_neg hij.symm]
      split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (hanti _ _ h1)
  · show (if i = j then 1 else if step i j then α i else if step j i then α j else 0) = α i
    rw [if_neg (fun e : i = j => hirr i (e ▸ h)), if_pos h]

end Knot.MontesinosBridge

namespace Knot

open MontesinosBridge

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The lower bound.**  A link of `ℝ³` that is, in the 3-sphere, a Montesinos link with `k ≥ 3`
rational tangles has no isotopic Morse link with fewer than `k` maxima. -/
theorem IsMontesinosLink.length_le_of_isotopicB {e : ℤ} {r : List ℚ}
    (hL : IsMontesinosLink e r L.toSphere) (hr : 3 ≤ r.length) (hiso : L.IsotopicB L')
    (hM : L'.IsMorse) {b : ℕ} (hb : (⋃ i, heightMaxima (L'.component i)).encard ≤ b) :
    r.length ≤ b := by
  classical
  obtain ⟨hr0, hden, o, hdia⟩ := hL
  obtain ⟨L₀, hL₀, hrep⟩ := Diagram.PD.isDiagramOfSphere_iff_represents.1 hdia
  obtain ⟨D, hD, hgen⟩ := Link.exists_represents_generators hiso hM hb
  -- transfer of colourings between the two codes
  have hequiv : (Diagram.montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      D.toUnorientedDiagram :=
    .trans _ _ _ (.symm _ _ (.rel _ _ (.inl
      (Diagram.PD.isIso_toLinkDiagram_toUnoriented _ o))))
      (hrep.reidemeisterEquiv hD (Link.isIsotopic_toPeriodOne
        (Link.isotopic_toSphere_iff.1 hL₀)).symm).toUnoriented
  obtain ⟨T⟩ := hequiv.nonempty_colouringTransfer
  -- the reflections of the polygon
  obtain ⟨W, hW⟩ := exists_cycle_matrix hr (fun i => r[(i : ℕ)].den)
    fun i => hden _ (List.getElem_mem _)
  obtain ⟨s, hrel, hfix, h0⟩ := exists_dual_reflections W
  have hss : ∀ i, s i * s i = 1 := fun i => by simpa using hrel i i
  have hne : ∀ i, s i ≠ 1 := fun i hi => by
    have h := finrank_le_card (MonoidHom.id _) ((Finset.univ.erase i).image s)
      (fun x hx => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        exact hfix j)
      (C := Set.range s)
      (fun x hx => by
        obtain ⟨j, rfl⟩ := hx
        by_cases hji : j = i
        · rw [hji, hi]
          exact one_mem _
        · exact Subgroup.subset_closure (by
            simp only [Finset.coe_image, Set.mem_image]
            exact ⟨j, by simp [hji], rfl⟩))
      fun f hf => h0 f fun j => hf _ ⟨j, rfl⟩
    rw [Subspace.dual_finrank_eq, finrank_finsupp_self, Fintype.card_fin] at h
    have := h.trans Finset.card_image_le
    simp at this
    omega
  let M : InvolutionClass (Dual ℝ (Fin r.length →₀ ℝ) ≃ₗ[ℝ] Dual ℝ (Fin r.length →₀ ℝ)) :=
    { carrier := {x | ∃ i c, x = c * s i * c⁻¹}
      mul_self := by
        rintro x ⟨i, c, rfl⟩
        calc c * s i * c⁻¹ * (c * s i * c⁻¹) = c * (s i * s i) * c⁻¹ := by group
          _ = 1 := by rw [hss, mul_one, mul_inv_cancel]
      ne_one := by
        rintro x ⟨i, c, rfl⟩ h
        refine hne i ?_
        have h' := congrArg (fun y => c⁻¹ * y * c) h
        simpa [mul_assoc] using h'
      conj_mem := by
        rintro x ⟨i, c, rfl⟩ g
        exact ⟨i, g * c, by group⟩ }
  have hk : 0 < r.length := by omega
  let t : ℕ → (Dual ℝ (Fin r.length →₀ ℝ) ≃ₗ[ℝ] Dual ℝ (Fin r.length →₀ ℝ)) := fun j =>
    s ⟨j % r.length, Nat.mod_lt _ hk⟩
  have ht : Diagram.IsMontesinosTuple M e r t 1 := by
    refine ⟨fun j _ => ?_, by simp [t], fun j hj => ?_⟩
    · rw [mul_one]
      exact ⟨⟨⟨j % r.length, Nat.mod_lt _ hk⟩, 1, by simp [t]⟩,
        ⟨⟨j % r.length, Nat.mod_lt _ hk⟩, 1, by simp [t]⟩⟩
    · have hj' : (⟨j % r.length, Nat.mod_lt _ hk⟩ : Fin r.length) = ⟨j, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      have := hrel ⟨j, hj⟩ ⟨(j + 1) % r.length, Nat.mod_lt _ hk⟩
      rw [hW ⟨j, hj⟩ ⟨(j + 1) % r.length, Nat.mod_lt _ hk⟩ rfl] at this
      simp only [t, hj', one_zpow, zpow_natCast]
      exact this
  obtain ⟨a, a', -, -, hex⟩ := Diagram.exists_montesinosEndSlots e r hr0 hden
  obtain ⟨C, hC⟩ := hex M t 1 ht
  set C' := T.equiv M C
  -- the colouring on the bridge position is a Wirtinger labelling
  have hlab : D.IsWirtingerLabelling C'.slot := by
    refine ⟨C'.slot_edge, C'.slot_over, fun c => ?_⟩
    have h : C'.slot (c, 2) = C'.slot (c, 1) * C'.slot (c, 0) * C'.slot (c, 1) := C'.slot_under c
    rw [M.inv_eq (C'.slot_mem (c, 1))]
    split_ifs <;> exact h
  obtain ⟨S, hSb, hSsub, hSgen⟩ := hgen _ C'.slot C'.circle hlab
  have hcard := card_le_card_of_conjugates hfix h0 (MonoidHom.id _) S
    (fun x hx => by
      rcases hSsub hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [C'.slot_mem y, C'.circle_mem y])
    fun i => ⟨s i, by
      have hmem : s i ∈ Subgroup.closure C'.colours := by
        rw [T.closure_colours]
        refine Subgroup.subset_closure (Or.inl ⟨a i, ?_⟩)
        rw [(hC i).1]
        simp [t, Nat.mod_eq_of_lt i.2]
      exact (Subgroup.closure_le _).2 hSgen hmem, rfl⟩
  rw [Fintype.card_fin] at hcard
  exact hcard.trans hSb

/-- A Montesinos link with `k ≥ 3` rational tangles that has a Morse position with at most `k`
maxima has bridge number `k`. -/
theorem IsMontesinosLink.linkBridgeNumber_eq_length_of_exists {e : ℤ} {r : List ℚ}
    (hL : IsMontesinosLink e r L.toSphere) (hr : 3 ≤ r.length)
    (h : ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧ L'.IsMorse ∧
      (⋃ i, heightMaxima (L'.component i)).encard ≤ r.length) :
    linkBridgeNumber L = r.length := by
  obtain ⟨L', hiso, hM, hle⟩ := h
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  have hmem : b ∈ {b : ℕ | ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧ (⋃ i, heightMaxima (L'.component i)).encard = b} :=
    ⟨L', hiso, hM, hb.symm⟩
  refine le_antisymm ((Nat.sInf_le hmem).trans (by exact_mod_cast hb.trans_le hle)) ?_
  obtain ⟨L'', hiso', hM', hb'⟩ := Nat.sInf_mem ⟨b, hmem⟩
  exact hL.length_le_of_isotopicB hr hiso' hM' hb'.le

end Knot

end
