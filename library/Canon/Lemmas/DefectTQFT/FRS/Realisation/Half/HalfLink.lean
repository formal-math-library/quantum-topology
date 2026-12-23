/-
Linking left of a vertical of a rectangle over the line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Rim

/-!
# Linking in the left part of a rectangle

A map of the part of the square left of a vertical which sends the vertical to the line and the
rest above it carries a set of the square, retracted to that part, to the set above: points of the
left part are linked in one exactly when their images are linked in the other.

## Main results

* `DefectTQFT.FRS.exists_halfRetract`: the way back, onto the left part.
* `DefectTQFT.FRS.mem_connectedComponentIn_halfLink`: linking.
-/

open Set Filter RibbonGraphB Function
open scoped Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- The left part of the square. -/
def leftSquare (ℓ : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ unitSquare | x.1 ≤ ℓ}

theorem isCompact_leftSquare (ℓ : ℝ) : IsCompact (leftSquare ℓ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_const)

variable {Q : ℝ × ℝ → Plane} {ℓ : ℝ} {H : Set Plane} {K : Set (ℝ × ℝ)}
  (hQc : ContinuousOn Q (leftSquare ℓ)) (hQi : InjOn Q (leftSquare ℓ)) (hℓ : ℓ ∈ Icc (0 : ℝ) 1)
  (hline : ∀ x ∈ leftSquare ℓ, Q x 0 = 0 ↔ x.1 = ℓ) (hH : IsClosed H)
  (hK : ∀ x ∈ leftSquare ℓ, x ∈ K ↔ Q x ∈ H) (hKℓ : ∀ t ∈ Icc (0 : ℝ) 1, (ℓ, t) ∈ K)
  (hcover : ∀ z ∈ H, z 0 ≠ 0 → z ∈ Q '' leftSquare ℓ)
include hQc hQi hℓ hline hH hK hKℓ hcover

/-- The way back: the inverse of the map, with the rest of the line sent to the ends of the
vertical. -/
theorem exists_halfRetract :
    ∃ π : Plane → ℝ × ℝ, ContinuousOn π H ∧ MapsTo π H (K ∩ leftSquare ℓ) ∧
      (∀ x ∈ K ∩ leftSquare ℓ, π (Q x) = x) ∧
      ∀ z ∈ H, (z 0 = 0 → (π z).1 = ℓ) ∧ (z 0 ≠ 0 → Q (π z) = z) := by
  classical
  set L := leftSquare ℓ
  have hvL : ∀ t ∈ Icc (0 : ℝ) 1, (ℓ, t) ∈ L := fun t ht => ⟨⟨hℓ, ht⟩, le_rfl⟩
  set v : ℝ → ℝ := fun t => Q (ℓ, t) 1 with hv
  have hvc : ContinuousOn v (Icc 0 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      (hQc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => hvL t ht)
  obtain ⟨lo, hi, hlh, hrange⟩ : ∃ lo hi, lo ≤ hi ∧ v '' Icc 0 1 = Icc lo hi := by
    have himg := hvc.image_Icc zero_le_one
    exact ⟨_, _, nonempty_Icc.1 (himg ▸ (nonempty_Icc.2 zero_le_one).image v), himg⟩
  set g : Plane → Plane := fun z => if z 0 = 0 then !₂[0, max lo (min hi (z 1))] else z with hg
  -- where the line is met
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (!₂[0, v t] : Plane) = Q (ℓ, t) := fun t ht => by
    ext i
    fin_cases i
    · simpa using ((hline _ (hvL t ht)).2 rfl).symm
    · simp [hv]
  have hid : ∀ x ∈ L, g (Q x) = Q x := fun x hx => by
    by_cases h0 : Q x 0 = 0
    · have he : x = (ℓ, x.2) := Prod.ext ((hline x hx).1 h0) rfl
      have hm : v x.2 ∈ Icc lo hi := hrange ▸ mem_image_of_mem v hx.1.2
      rw [he] at h0 ⊢
      simp only [hg, if_pos h0]
      rw [← hpt _ hx.1.2]
      simp [min_eq_right hm.2, max_eq_right hm.1]
    · simp [hg, h0]
  have hgmem : ∀ z ∈ H, ∃ x ∈ K ∩ L, Q x = g z ∧ (z 0 = 0 → x.1 = ℓ) := fun z hz => by
    by_cases h0 : z 0 = 0
    · have hm : max lo (min hi (z 1)) ∈ Icc lo hi :=
        ⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩
      obtain ⟨t, ht, hte⟩ := hrange.ge hm
      exact ⟨(ℓ, t), ⟨hKℓ t ht, hvL t ht⟩, by simp only [hg, if_pos h0, ← hte, hpt t ht],
        fun _ => rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hcover z hz h0
      exact ⟨x, ⟨(hK x hx).2 hz, hx⟩, (hid x hx).symm, fun h => absurd h h0⟩
  have hgc : ContinuousOn g H := by
    have hcl : IsClosed (Q '' L) := ((isCompact_leftSquare ℓ).image_of_continuousOn hQc).isClosed
    have h1 : ContinuousOn g (H ∩ Q '' L) := continuousOn_id.congr (by
      rintro _ ⟨-, x, hx, rfl⟩
      exact hid x hx)
    have h2 : ContinuousOn g (H ∩ {z | z 0 = 0}) := by
      refine Continuous.continuousOn (f := fun z : Plane =>
        (!₂[0, max lo (min hi (z 1))] : Plane)) ?_ |>.congr fun z hz => ?_
      · fun_prop
      · exact if_pos (show z 0 = 0 from hz.2)
    refine (h1.union_of_isClosed h2 (hH.inter hcl)
      (hH.inter (isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const))).mono
      fun z hz => ?_
    by_cases h0 : z 0 = 0
    · exact Or.inr ⟨hz, h0⟩
    · exact Or.inl ⟨hz, hcover z hz h0⟩
  have hinv : ∀ z ∈ H, ∀ x ∈ L, Q x = g z → invFunOn Q L (g z) = x := fun z _ x hx e => by
    rw [← e, hQi.leftInvOn_invFunOn hx]
  refine ⟨fun z => invFunOn Q L (g z), (continuousOn_invFunOn_image (isCompact_leftSquare ℓ) hQc
      hQi).comp hgc fun z hz => ?_, fun z hz => ?_, fun x hx => ?_, fun z hz => ⟨fun h0 => ?_,
      fun h0 => ?_⟩⟩
  · obtain ⟨x, hx, he, -⟩ := hgmem z hz
    exact ⟨x, hx.2, he⟩
  · obtain ⟨x, hx, he, -⟩ := hgmem z hz
    show invFunOn Q L (g z) ∈ K ∩ L
    rwa [hinv z hz x hx.2 he]
  · show invFunOn Q L (g (Q x)) = x
    rw [hid x hx.2, hQi.leftInvOn_invFunOn hx.2]
  · obtain ⟨x, hx, he, hx0⟩ := hgmem z hz
    show (invFunOn Q L (g z)).1 = ℓ
    rw [hinv z hz x hx.2 he]
    exact hx0 h0
  · obtain ⟨x, hx, he, -⟩ := hgmem z hz
    show Q (invFunOn Q L (g z)) = z
    rw [hinv z hz x hx.2 he, he]
    simp [hg, h0]

/-- **Points of the left part are linked in the square exactly when their images are linked.** -/
theorem mem_connectedComponentIn_halfLink (hsq : K ⊆ unitSquare) {x y : ℝ × ℝ}
    (hx : x ∈ K ∩ leftSquare ℓ) (hy : y ∈ K ∩ leftSquare ℓ) :
    y ∈ connectedComponentIn K x ↔ Q y ∈ connectedComponentIn H (Q x) := by
  obtain ⟨π, hπc, hπm, hπ, -⟩ := exists_halfRetract hQc hQi hℓ hline hH hK hKℓ hcover
  constructor
  · intro hxy
    -- retract the square to its left part
    set p : ℝ × ℝ → ℝ × ℝ := fun q => (min q.1 ℓ, q.2) with hp
    have hpm : MapsTo (Q ∘ p) K H := fun q hq => by
      have hqs := hsq hq
      have hpL : p q ∈ leftSquare ℓ :=
        ⟨⟨⟨le_min hqs.1.1 hℓ.1, (min_le_left _ _).trans hqs.1.2⟩, hqs.2⟩, min_le_right _ _⟩
      refine (hK _ hpL).1 ?_
      show (min q.1 ℓ, q.2) ∈ K
      rcases le_total q.1 ℓ with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        exact hKℓ _ hqs.2
    have hpc : ContinuousOn (Q ∘ p) K :=
      hQc.comp ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨⟨le_min (hsq hq).1.1 hℓ.1, (min_le_left _ _).trans (hsq hq).1.2⟩,
          (hsq hq).2⟩, min_le_right _ _⟩
    have := mem_connectedComponentIn_image hpc hpm hxy
    have e : ∀ {q}, q ∈ K ∩ leftSquare ℓ → (Q ∘ p) q = Q q := fun {q} hq => by
      simp [hp, min_eq_left hq.2.2]
    rwa [e hx, e hy] at this
  · intro hxy
    have := mem_connectedComponentIn_image hπc (hπm.mono_right inter_subset_left) hxy
    rwa [hπ x hx, hπ y hy] at this

end DefectTQFT.FRS

end
