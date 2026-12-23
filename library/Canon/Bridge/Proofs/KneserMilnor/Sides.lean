/-
The sides of a bicollared sphere and the complement of a ball in the three-sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.SphereInversion
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sides of bicollared spheres

* `KneserMilnor.exists_sides`: a connected space less a bicollared sphere is connected or consists
  of the two sides of the sphere.
* `KneserMilnor.not_isPreconnected_compl_sphere`: in a simply connected space every bicollared
  sphere separates.
* `KneserMilnor.not_isPreconnected_compl_sphere_of_homeomorph`: so it does in the three-sphere.
* `KneserMilnor.image_inversionDisc_ball`: the chart about the pole on the unit ball.
* `KneserMilnor.exists_ball_compl`: in a three-sphere the outside of a ball with coordinates is
  again a ball with coordinates.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

variable {X : Type*} [TopologicalSpace X] {c : S2 × ℝ → X}

private theorem connectedSpace_sphere : ConnectedSpace S2 :=
  Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

/-- The middle sphere of a bicollar is compact. -/
theorem isCompact_range_middle (hc : Continuous c) : IsCompact (range fun v : S2 => c (v, 0)) :=
  isCompact_range (hc.comp (continuous_id.prodMk continuous_const))

omit [TopologicalSpace X] in
/-- A part of a bicollar beside the middle sphere misses it. -/
theorem bicollar_notMem_middle (hc : Injective c) {v : S2} {t : ℝ} (ht : t ≠ 0) :
    c (v, t) ∉ range fun w : S2 => c (w, 0) :=
  fun ⟨_, hw⟩ => ht (congrArg Prod.snd (hc hw)).symm

/-- A connected space less a bicollared sphere is connected, or consists of two connected sides
which contain the two halves of the bicollar. -/
theorem exists_sides [T2Space X] [PreconnectedSpace X] (hc : IsOpenEmbedding c)
    (hsep : ¬IsPreconnected (range fun v : S2 => c (v, 0))ᶜ) :
    ∃ P N : Set X, IsOpen P ∧ IsOpen N ∧ Disjoint P N ∧ P ∪ N = (range fun v : S2 => c (v, 0))ᶜ ∧
      IsPreconnected P ∧ IsPreconnected N ∧ (∀ v t, 0 < t → c (v, t) ∈ P) ∧
      ∀ v t, t < 0 → c (v, t) ∈ N := by
  have := connectedSpace_sphere
  set S := range fun v : S2 => c (v, 0)
  have hS : IsClosed S := (isCompact_range_middle hc.continuous).isClosed
  -- a half of the bicollar lies in one part of an open partition of the complement
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J → ∀ A B : Set X, IsOpen A → IsOpen B →
      Disjoint A B → A ∪ B = Sᶜ → c '' univ ×ˢ J ⊆ A ∨ c '' univ ×ˢ J ⊆ B := by
    intro J hJ h0 A B hA hB hAB hu
    refine ((isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn
      ).subset_or_subset hA hB hAB ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact hu ▸ bicollar_notMem_middle hc.injective fun h : q.2 = 0 => h0 (h ▸ hq)
  -- no part of an open partition of the complement is apart from both halves
  have hboth : ∀ A B : Set X, IsOpen A → IsOpen B → Disjoint A B → A ∪ B = Sᶜ →
      (∀ v t, t ≠ 0 → c (v, t) ∈ A) → B = ∅ := by
    intro A B hA hB hAB hu hcA
    have hcov : A ∪ range c ∪ B = univ := eq_univ_of_forall fun x => by
      by_cases hx : x ∈ S
      · obtain ⟨v, rfl⟩ := hx
        exact .inl (.inr (mem_range_self _))
      · exact (hu.symm ▸ hx : x ∈ A ∪ B).imp .inl id
    have hd : Disjoint (A ∪ range c) B := by
      refine disjoint_union_left.2 ⟨hAB, disjoint_left.2 ?_⟩
      rintro _ ⟨⟨v, t⟩, rfl⟩ hB'
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact disjoint_left.1 hAB (hcA v t ht.ne) hB'
      · exact (hu ▸ mem_union_right A hB' : c (v, (0 : ℝ)) ∈ Sᶜ) ⟨v, rfl⟩
      · exact disjoint_left.1 hAB (hcA v t ht.ne') hB'
    rcases isPreconnected_univ.subset_or_subset (hA.union hc.isOpen_range) hB hd hcov.ge with
      h | h
    · exact eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hd (h (mem_univ x)) hx
    · obtain ⟨v⟩ := (inferInstance : Nonempty S2)
      exact absurd (h (mem_univ (c (v, 0)))) (disjoint_left.1 hd (.inr (mem_range_self _)))
  rw [IsPreconnected] at hsep
  push Not at hsep
  obtain ⟨A, B, hA, hB, hsub, ⟨a, ha⟩, ⟨b, hb⟩, hAB⟩ := hsep
  set A' := A ∩ Sᶜ
  set B' := B ∩ Sᶜ
  have hA' : IsOpen A' := hA.inter hS.isOpen_compl
  have hB' : IsOpen B' := hB.inter hS.isOpen_compl
  have hd : Disjoint A' B' := disjoint_left.2 fun x hx hx' =>
    (hAB.subset ⟨hx.2, hx.1, hx'.1⟩).elim
  have hu : A' ∪ B' = Sᶜ := by
    rw [← union_inter_distrib_right]
    exact inter_eq_right.2 hsub
  -- each part has one of the halves and is connected
  have hpart : ∀ (P N : Set X) (J : Set ℝ), IsOpen P → IsOpen N → Disjoint P N → P ∪ N = Sᶜ →
      IsPreconnected J → c '' univ ×ˢ J ⊆ P → (∀ v t, t ≠ 0 → t ∈ J ∨ c (v, t) ∈ N) →
      IsPreconnected P := by
    intro P N J hP hN hPN hu hJ hp hn U V hU hV hPUV hne hne'
    by_contra h
    have hd' : Disjoint (P ∩ U) (P ∩ V) :=
      disjoint_left.2 fun x hx hx' => h ⟨x, hx.1, hx.2, hx'.2⟩
    have hu' : P ∩ U ∪ P ∩ V = P := by rw [← inter_union_distrib_left, inter_eq_left.2 hPUV]
    have hJc := (isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn
    rcases hJc.subset_or_subset (hP.inter hU) (hP.inter hV) hd' (hp.trans hu'.ge) with h' | h'
    · refine hne'.ne_empty (hboth (N ∪ P ∩ U) (P ∩ V) (hN.union (hP.inter hU)) (hP.inter hV)
        (disjoint_union_left.2 ⟨hPN.symm.mono_right inter_subset_left, hd'⟩) ?_
        fun v t ht => (hn v t ht).elim (fun htJ => .inr (h' ⟨(v, t), ⟨mem_univ _, htJ⟩, rfl⟩)) .inl)
      rw [union_assoc, hu', union_comm, hu]
    · refine hne.ne_empty (hboth (N ∪ P ∩ V) (P ∩ U) (hN.union (hP.inter hV)) (hP.inter hU)
        (disjoint_union_left.2 ⟨hPN.symm.mono_right inter_subset_left, hd'.symm⟩) ?_
        fun v t ht => (hn v t ht).elim (fun htJ => .inr (h' ⟨(v, t), ⟨mem_univ _, htJ⟩, rfl⟩)) .inl)
      rw [union_assoc, union_comm (P ∩ V), hu', union_comm, hu]
  have hb' : b ∈ B' := ⟨hb.2, hb.1⟩
  have ha' : a ∈ A' := ⟨ha.2, ha.1⟩
  have fin : ∀ P N : Set X, IsOpen P → IsOpen N → Disjoint P N → P ∪ N = Sᶜ →
      c '' univ ×ˢ Ioi 0 ⊆ P → c '' univ ×ˢ Iio 0 ⊆ N → ∃ P N : Set X, IsOpen P ∧ IsOpen N ∧
        Disjoint P N ∧ P ∪ N = Sᶜ ∧ IsPreconnected P ∧ IsPreconnected N ∧
        (∀ v t, 0 < t → c (v, t) ∈ P) ∧ ∀ v t, t < 0 → c (v, t) ∈ N :=
    fun P N hP hN hPN hu hp hn => ⟨P, N, hP, hN, hPN, hu,
      hpart P N (Ioi 0) hP hN hPN hu isPreconnected_Ioi hp fun v t ht => ht.lt_or_gt.symm.imp id
        fun h => hn ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩,
      hpart N P (Iio 0) hN hP hPN.symm (by rw [union_comm, hu]) isPreconnected_Iio hn
        fun v t ht => ht.lt_or_gt.imp id fun h => hp ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩, fun v t ht => hp ⟨(v, t), ⟨mem_univ _, ht⟩, rfl⟩,
      fun v t ht => hn ⟨(v, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  rcases hhalf (Ioi 0) isPreconnected_Ioi (by simp) A' B' hA' hB' hd hu with hp | hp <;>
    rcases hhalf (Iio 0) isPreconnected_Iio (by simp) A' B' hA' hB' hd hu with hn | hn
  · exact absurd hb' (by simp [hboth A' B' hA' hB' hd hu fun v t ht => ht.lt_or_gt.elim
      (fun h => hn ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩) fun h => hp ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩])
  · exact fin A' B' hA' hB' hd hu hp hn
  · exact fin B' A' hB' hA' hd.symm (by rw [union_comm, hu]) hp hn
  · exact absurd ha' (by simp [hboth B' A' hB' hA' hd.symm (by rw [union_comm, hu]) fun v t ht =>
      ht.lt_or_gt.elim (fun h => hn ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩)
        fun h => hp ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩])

/-- In a simply connected and locally path connected space every bicollared sphere separates: the
circle-valued map which turns once across the bicollar lifts to the line. -/
theorem not_isPreconnected_compl_sphere [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hc : IsOpenEmbedding c) :
    ¬IsPreconnected (range fun v : S2 => c (v, 0))ᶜ := by
  classical
  intro hpre
  have := connectedSpace_sphere
  obtain ⟨v₀⟩ := (inferInstance : Nonempty S2)
  let θ : ℝ → ℝ := fun t => Real.pi * (max (-1) (min 1 t) + 1)
  have hθ : Continuous θ := by fun_prop
  have hθmem : ∀ t, θ t ∈ Icc 0 (2 * Real.pi) := fun t => by
    have h1 : max (-1 : ℝ) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h2 : (-1 : ℝ) ≤ max (-1) (min 1 t) := le_max_left _ _
    constructor <;> nlinarith [Real.pi_pos]
  set K := c '' univ ×ˢ Icc (-1 : ℝ) 1
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  let f₀ : X → Circle := Function.extend c (fun q => Circle.exp (θ q.2)) fun _ => 1
  have hfc : ∀ q, f₀ (c q) = Circle.exp (θ q.2) := fun q => hc.injective.extend_apply _ _ q
  have hfK : ∀ x ∉ K, f₀ x = 1 := fun x hx => by
    by_cases h : ∃ q, c q = x
    · obtain ⟨⟨v, t⟩, rfl⟩ := h
      rw [hfc]
      have ht : t < -1 ∨ 1 < t := by
        by_contra h
        push Not at h
        exact hx ⟨(v, t), ⟨mem_univ v, h⟩, rfl⟩
      rcases ht with ht | ht
      · simp [θ, min_eq_right (by linarith : t ≤ 1), max_eq_left ht.le]
      · refine Circle.exp_eq_one.2 ⟨1, ?_⟩
        simp [θ, min_eq_left ht.le]
        ring
    · exact Function.extend_apply' _ _ _ h
  have hf : Continuous f₀ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [← hc.continuousAt_iff]
      exact ((Circle.exp.continuous.comp (hθ.comp continuous_snd)).continuousAt).congr
        (.of_forall fun q => (hfc q).symm)
    · exact (continuousAt_const.congr (eventually_of_mem (hK.isOpen_compl.mem_nhds fun h =>
        hx (image_subset_range c _ h)) fun y hy => (hfK y hy).symm))
  obtain ⟨e₀, he₀⟩ : ∃ e : ℝ, Circle.exp e = f₀ (c (v₀, -1)) := ⟨θ (-1), (hfc (v₀, -1)).symm⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f₀, hf⟩ (c (v₀, -1)) e₀ he₀
  have hF' : ∀ x, Circle.exp (F x) = f₀ x := fun x => congrFun hF x
  -- across the bicollar the lift grows by a full turn
  let k : ℝ → ℝ := fun t => (F (c (v₀, t)) - θ t) / (2 * Real.pi)
  have hk : ∀ t, ∃ m : ℤ, k t = m := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hF' (c (v₀, t))).trans (hfc (v₀, t)))
    exact ⟨m, by simp only [k, hm]; field_simp; ring⟩
  have hkc : Continuous k := by
    exact ((F.continuous.comp (hc.continuous.comp (continuous_const.prodMk continuous_id))).sub
      hθ).div_const _
  have hconst : k 1 = k (-1) := by
    by_contra hne
    obtain ⟨m, hm⟩ := hk (-1)
    obtain ⟨n, hn⟩ := hk 1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmn : n < m := by rw [hm, hn] at hlt; exact_mod_cast hlt
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hkc.continuousOn
        (show (n : ℝ) + 1 / 2 ∈ Icc (k 1) (k (-1)) by
          rw [hm, hn]; constructor <;> linarith [(Int.cast_le (R := ℝ)).2 (Int.add_one_le_iff.2 hmn),
            Int.cast_add (R := ℝ) n 1, Int.cast_one (R := ℝ)])
      obtain ⟨l, hl⟩ := hk t
      rw [hl] at ht
      have h2 : ((2 * l : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact absurd (Int.cast_injective h2) (by omega)
    · have hmn : m < n := by rw [hm, hn] at hlt; exact_mod_cast hlt
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hkc.continuousOn
        (show (m : ℝ) + 1 / 2 ∈ Icc (k (-1)) (k 1) by
          rw [hm, hn]; constructor <;> linarith [(Int.cast_le (R := ℝ)).2 (Int.add_one_le_iff.2 hmn),
            Int.cast_add (R := ℝ) m 1, Int.cast_one (R := ℝ)])
      obtain ⟨l, hl⟩ := hk t
      rw [hl] at ht
      have h2 : ((2 * l : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact absurd (Int.cast_injective h2) (by omega)
  have hjump : F (c (v₀, 1)) = F (c (v₀, -1)) + 2 * Real.pi := by
    have h1 : θ 1 = 2 * Real.pi := by simp [θ]; ring
    have h2 : θ (-1) = 0 := by simp [θ]
    have := hconst
    simp only [k, h1, h2] at this
    field_simp at this
    linarith
  -- but off the sphere the lift avoids the odd multiples of π
  have hodd : ∀ x ∈ (range fun v : S2 => c (v, 0))ᶜ, F x ≠ F (c (v₀, -1)) + Real.pi := by
    intro x hx he
    have h1 : f₀ (c (v₀, -1)) = 1 := by rw [hfc]; simp [θ]
    have h2 : f₀ x = Circle.exp Real.pi := by
      rw [← hF', he, Circle.exp_add, hF', h1, one_mul]
    by_cases h : x ∈ range c
    · obtain ⟨⟨v, t⟩, rfl⟩ := h
      rw [hfc] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have ht : t ≠ 0 := fun ht => hx ⟨v, by rw [ht]⟩
      obtain ⟨hl, hu⟩ := hθmem t
      have hm0 : m = 0 := by
        have h3 : (-1 : ℝ) < m := by
          by_contra h; push Not at h; nlinarith [Real.pi_pos]
        have h4 : (m : ℝ) < 1 := by
          by_contra h; push Not at h; nlinarith [Real.pi_pos]
        have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
        have h6 : m < (1 : ℤ) := by exact_mod_cast h4
        omega
      subst hm0
      have h7 : max (-1 : ℝ) (min 1 t) = 0 := by
        simp only [θ, Int.cast_zero, zero_mul, add_zero] at hm
        nlinarith [Real.pi_pos]
      rcases lt_or_gt_of_ne ht with h' | h'
      · have : max (-1 : ℝ) (min 1 t) < 0 :=
          max_lt (by norm_num) ((min_le_right _ _).trans_lt h')
        linarith
      · have : 0 < max (-1 : ℝ) (min 1 t) :=
          (lt_min one_pos h').trans_le (le_max_right _ _)
        linarith
    · rw [hfK x fun h' => h (image_subset_range c _ h'), eq_comm, Circle.exp_eq_one] at h2
      obtain ⟨m, hm⟩ := h2
      have h3 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        nlinarith [Real.pi_pos]
      exact absurd (Int.cast_injective h3) (by omega)
  obtain ⟨x, hx, hxe⟩ := hpre.intermediate_value
    (show c (v₀, -1) ∈ _ from bicollar_notMem_middle hc.injective (by norm_num))
    (show c (v₀, 1) ∈ _ from bicollar_notMem_middle hc.injective one_ne_zero)
    F.continuous.continuousOn
    (show F (c (v₀, -1)) + Real.pi ∈ Icc (F (c (v₀, -1))) (F (c (v₀, 1))) by
      rw [hjump]; constructor <;> linarith [Real.pi_pos])
  exact hodd x hx hxe

open Canon in
/-- In a three-sphere every bicollared sphere separates. -/
theorem not_isPreconnected_compl_sphere_of_homeomorph (e : X ≃ₜ sphere
    (0 : EuclideanSpace ℝ (Fin 4)) 1) (hc : IsOpenEmbedding c) :
    ¬IsPreconnected (range fun v : S2 => c (v, 0))ᶜ := by
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  intro h
  refine not_isPreconnected_compl_sphere (e.isOpenEmbedding.comp hc) ?_
  convert (h.image e e.continuous.continuousOn) using 1
  rw [image_compl_eq e.bijective, ← range_comp]
  rfl

open Canon Canon.SphereThree in
/-- The chart about the pole carries the open unit ball onto the outside of a closed ball about
the origin. -/
theorem image_inversionDisc_ball {a : ℝ} (ha : 0 < a) :
    inversionDisc a '' ball 0 1 = (toSphereThree '' closedBall 0 a)ᶜ := by
  have hinv : ∀ v : E3, v ≠ 0 → inversionDisc a v = toSphereThree ((a / ‖v‖ ^ 2) • v) :=
    fun v hv => inversionDisc_apply ha.ne' hv
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    rw [mem_ball_zero_iff] at hv
    rw [mem_closedBall_zero_iff] at hw
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [inversionDisc_zero] at hwv
      exact range_toSphereThree.le ⟨w, hwv⟩ rfl
    rw [hinv v hv0] at hwv
    have hn := norm_pos_iff.2 hv0
    rw [toSphereThree_injective hwv, norm_smul, Real.norm_of_nonneg (by positivity)] at hw
    field_simp at hw
    nlinarith
  · intro hy
    rcases eq_or_ne y northPole with rfl | hne
    · exact ⟨0, by simp, inversionDisc_zero a⟩
    obtain ⟨w, rfl⟩ := range_toSphereThree.ge hne
    have hw : a < ‖w‖ := by
      by_contra h
      exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
    have hwn := norm_pos_iff.2 hw0
    have hp : (a / ‖w‖ ^ 2) • w ≠ 0 := smul_ne_zero (by positivity) hw0
    refine ⟨(a / ‖w‖ ^ 2) • w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      exact hw
    · rw [hinv _ hp, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      congr 1
      convert one_smul ℝ w
      field_simp

open Canon Canon.SphereThree in
/-- In a three-sphere the outside of a ball with coordinates is a ball with coordinates which avoid
the centre of the first, and has the same boundary sphere. -/
theorem exists_ball_compl (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {i : E3 → X}
    (hi : IsOpenEmbedding i) :
    ∃ k : E3 → X, IsOpenEmbedding k ∧ i 0 ∉ range k ∧ k '' closedBall 0 1 = (i '' ball 0 1)ᶜ ∧
      k '' sphere 0 1 = i '' sphere 0 1 := by
  have hS : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hk := isOpenEmbedding_inversionDisc (c := 1) one_ne_zero
  have hchart : ∀ x ∈ (univ : Set SphereThree),
      ∃ k : E3 → SphereThree, IsOpenEmbedding k ∧ x ∈ range k := fun x _ => by
    rcases em (x = northPole) with rfl | hx
    · exact ⟨_, hk, 0, inversionDisc_zero 1⟩
    · exact ⟨_, isOpenEmbedding_toSphereThree, range_toSphereThree.ge hx⟩
  obtain ⟨g, -, σ, hσ, hg⟩ := exists_isMove_ball isOpen_univ isPreconnected_univ hchart
    (e.isOpenEmbedding.comp hi) (subset_univ _) hk (subset_univ _)
  have hinv : ∀ v : E3, v ≠ 0 → inversionDisc 1 v = toSphereThree ((1 / ‖v‖ ^ 2) • v) :=
    fun v hv => inversionDisc_apply one_ne_zero hv
  have hball := image_inversionDisc_ball (a := 1) one_pos
  have hsph : inversionDisc 1 '' sphere 0 1 = toSphereThree '' sphere 0 1 :=
    image_congr fun v hv => by
      rw [mem_sphere_zero_iff_norm] at hv
      have hv0 : v ≠ 0 := by rintro rfl; norm_num at hv
      rw [hinv v hv0, hv]
      norm_num
  have hσn : ∀ v : E3, ‖σ • v‖ = ‖v‖ := fun v => by rcases hσ with rfl | rfl <;> simp
  have himg : ∀ T : Set E3, T ⊆ closedBall 0 1 → (∀ v, σ • v ∈ T ↔ v ∈ T) →
      g '' (e '' (i '' T)) = inversionDisc 1 '' T := by
    intro T hT hTσ
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨σ • v, (hTσ v).2 hv, (hg v (hT hv)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : σ • v ∈ T := (hTσ v).2 hv
      refine ⟨_, ⟨_, ⟨σ • v, hv', rfl⟩, rfl⟩, (hg _ (hT hv')).trans ?_⟩
      rw [smul_smul, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul]
  refine ⟨(e.trans g).symm ∘ toSphereThree,
    (e.trans g).symm.isOpenEmbedding.comp isOpenEmbedding_toSphereThree, ?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 : (e.trans g) (i 0) = northPole := by
      rw [Homeomorph.trans_apply]
      exact (hg 0 (by simp)).trans (by rw [smul_zero, inversionDisc_zero])
    rw [← hv, comp_apply, Homeomorph.apply_symm_apply] at h0
    exact range_toSphereThree.le ⟨v, rfl⟩ h0
  · have h1 : (e.trans g) '' (i '' ball 0 1)ᶜ = toSphereThree '' closedBall 0 1 := by
      rw [image_compl_eq (e.trans g).bijective, show ⇑(e.trans g) = g ∘ e from rfl, image_comp,
        himg _ ball_subset_closedBall (fun v => by simp [hσn]), hball, compl_compl]
    rw [image_comp, ← h1, Homeomorph.image_symm, preimage_image_eq _ (e.trans g).injective]
  · have h2 : (e.trans g) '' (i '' sphere 0 1) = toSphereThree '' sphere 0 1 := by
      rw [show ⇑(e.trans g) = g ∘ e from rfl, image_comp,
        himg _ sphere_subset_closedBall (fun v => by simp [hσn]), hsph]
    rw [image_comp, ← h2, Homeomorph.image_symm, preimage_image_eq _ (e.trans g).injective]

end KneserMilnor
