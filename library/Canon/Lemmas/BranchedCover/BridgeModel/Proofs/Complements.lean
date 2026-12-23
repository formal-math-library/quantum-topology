/-
The equator less finitely many disjoint arcs and discs of the plane is connected.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Sides
import Canon.Lemmas.Jordan.ArcFamilyStraightening
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Connected pieces of the equator

Finitely many compact logarithmically trivial sets, such as arcs and discs, any two disjoint or
nested,
do not separate the plane, hence not the equator, whose part outside the lower cap is connected.
An open disc less such a union in it is connected, and every point of its
boundary is a limit of points outside it.

## Main results

* `BranchedCover.BridgeModel.isPreconnected_equator_diff`.
* `BranchedCover.BridgeModel.isPreconnected_image_ball_diff`.
* `BranchedCover.BridgeModel.mem_closure_compl_range`, `BranchedCover.BridgeModel.isOpen_image_ball`.
-/

open Set Metric Manifold Topology Filter

noncomputable section

namespace BranchedCover.BridgeModel

/-- The equator of the 3-sphere, where the two hemispheres meet. -/
def equator : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  range (ClosedBall.hemisphere (n := 3) 1) ∩ range (ClosedBall.hemisphere (n := 3) (-1))

theorem mem_equator_iff {s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    s ∈ equator ↔ ∃ x : ClosedBall 3, ‖x.val‖ = 1 ∧ ClosedBall.hemisphere 1 x = s := by
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, (hemisphere_mem_range_iff (by decide) x).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, (hemisphere_mem_range_iff (by decide) x).2 hx⟩

theorem equatorPoint_mem_equator (z : ℂ) : equatorPoint z ∈ equator :=
  mem_equator_iff.2 ⟨_, by rw [ClosedBall.val_mk, norm_dir], rfl⟩

/-- The lower half of the unit sphere is the image of the plane. -/
theorem exists_dir_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (h2 : v 2 < 0) :
    ∃ z : ℂ, dir z = v := by
  refine ⟨⟨v 0 / -v 2, v 1 / -v 2⟩, ?_⟩
  have hne : (-v 2) ≠ 0 := by linarith
  have e : (!₂[v 0 / -v 2, v 1 / -v 2, -1] : EuclideanSpace ℝ (Fin 3)) = (-v 2)⁻¹ • v := by
    ext i
    fin_cases i <;> simp [h2.ne] <;> field_simp
  rw [dir, e, norm_smul, hv, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), inv_inv,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The upper closed half of the unit sphere of space is connected. -/
theorem isPreconnected_cap :
    IsPreconnected {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ 0 ≤ x.val 2} := by
  let τ : ℂ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[u.re, u.im, √(1 - ‖u‖ ^ 2)]
  have hτ : ∀ u, ‖u‖ ≤ 1 → ‖τ u‖ = 1 := fun u hu => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [τ, Real.norm_eq_abs, sq_abs]
    simp
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg u]), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have hτc : Continuous τ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have h : {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ 0 ≤ x.val 2} =
      range fun u : closedBall (0 : ℂ) 1 =>
        ClosedBall.mk (τ u) (hτ u (mem_closedBall_zero_iff.1 u.2)).le := by
    ext x
    constructor
    · rintro ⟨hx, h2⟩
      have hn := congrArg (· ^ 2) hx
      simp only [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
        sq_abs] at hn
      have hu : ‖(⟨x.val 0, x.val 1⟩ : ℂ)‖ ^ 2 = x.val 0 ^ 2 + x.val 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hu1 : ‖(⟨x.val 0, x.val 1⟩ : ℂ)‖ ≤ 1 :=
        (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [hu, sq_nonneg (x.val 2)])
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hu1⟩, ClosedBall.ext ?_⟩
      rw [ClosedBall.val_mk]
      ext i
      fin_cases i
      · simp [τ]
      · simp [τ]
      · simp only [τ, hu]
        simp [show 1 - (x.val 0 ^ 2 + x.val 1 ^ 2) = x.val 2 ^ 2 by linarith, Real.sqrt_sq h2]
    · rintro ⟨u, rfl⟩
      exact ⟨hτ u (mem_closedBall_zero_iff.1 u.2), by simp [τ]⟩
  rw [h]
  exact isPreconnected_range (continuous_induced_rng.2 (hτc.comp continuous_subtype_val))

/-- A compact logarithmically trivial set of the plane does not separate the equator. -/
theorem isPreconnected_equator_diff {K : Set ℂ} (hK : Jordan.IsLogTrivial K) (hKc : IsCompact K) :
    IsPreconnected (equator \ equatorPoint '' K) := by
  -- the point at infinity of the first axis, and the upper cap
  let N : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    ‖(!₂[1, 0, -t] : EuclideanSpace ℝ (Fin 3))‖⁻¹ • !₂[1, 0, -t]
  have hne : ∀ t : ℝ, (!₂[1, 0, -t] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun t h => by
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have hN1 : ∀ t, ‖N t‖ = 1 := fun t => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne t))]
  have hNc : Continuous N := by
    have h : Continuous fun t : ℝ => (!₂[1, 0, -t] : EuclideanSpace ℝ (Fin 3)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact (h.norm.inv₀ fun t => norm_ne_zero_iff.2 (hne t)).smul h
  let q : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t =>
    ClosedBall.hemisphere 1 (ClosedBall.mk (N t) (hN1 t).le)
  have hqc : Continuous q :=
    (ClosedBall.continuous_hemisphere 1).comp (continuous_induced_rng.2 hNc)
  have hqdir : ∀ t : ℝ, 0 < t → q t = equatorPoint ((t⁻¹ : ℝ) : ℂ) := fun t ht => by
    refine congrArg (ClosedBall.hemisphere 1) (ClosedBall.ext ?_)
    show N t = dir ((t⁻¹ : ℝ) : ℂ)
    have e : (!₂[1, 0, -t] : EuclideanSpace ℝ (Fin 3)) =
        t • !₂[((t⁻¹ : ℝ) : ℂ).re, ((t⁻¹ : ℝ) : ℂ).im, -1] := by
      ext i
      fin_cases i <;> simp [ht.ne']
    simp only [N, dir, e, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
    congr 1
    field_simp
  set O := equatorPoint '' Kᶜ
  have hqO : q 0 ∈ closure O := by
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    refine mem_closure_of_tendsto ((hqc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (|R| + 1)⁻¹ by positivity)] with t ht
    rw [hqdir t ht.1]
    refine mem_image_of_mem equatorPoint (fun hmem => ?_ : ((t⁻¹ : ℝ) : ℂ) ∈ Kᶜ)
    have h1 := hR _ hmem
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht.1.le)] at h1
    have h2 : |R| + 1 < t⁻¹ := (lt_inv_comm₀ ht.1 (by positivity)).1 ht.2
    linarith [le_abs_self R]
  have hO : IsPreconnected O :=
    (hK.isPreconnected_compl hKc).image _ continuous_equatorPoint.continuousOn
  set T := ClosedBall.hemisphere (n := 3) 1 '' {x | ‖x.val‖ = 1 ∧ 0 ≤ x.val 2}
  have hT : IsPreconnected T :=
    isPreconnected_cap.image _ (ClosedBall.continuous_hemisphere 1).continuousOn
  have hqT : q 0 ∈ T := ⟨ClosedBall.mk (N 0) (hN1 0).le,
    ⟨by rw [ClosedBall.val_mk]; exact hN1 0, by rw [ClosedBall.val_mk]; simp [N]⟩, rfl⟩
  have hcap : ∀ s ∈ T, s ∈ equator \ equatorPoint '' K := by
    rintro _ ⟨x, ⟨hx, h2⟩, rfl⟩
    refine ⟨mem_equator_iff.2 ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, -, e⟩
    obtain rfl : ClosedBall.mk (dir z) (norm_dir z).le = x := ClosedBall.hemisphere_injective 1 e
    rw [ClosedBall.val_mk] at h2
    exact (dir_two_neg z).not_ge h2
  have hset : equator \ equatorPoint '' K = (O ∪ {q 0}) ∪ T := by
    ext s
    constructor
    · rintro ⟨hs, hsK⟩
      obtain ⟨x, hx, rfl⟩ := mem_equator_iff.1 hs
      rcases lt_or_ge (x.val 2) 0 with h2 | h2
      · obtain ⟨z, hz⟩ := exists_dir_eq hx h2
        have e : equatorPoint z = ClosedBall.hemisphere 1 x :=
          (hemisphere_eq_equatorPoint 1 hz.symm).symm
        exact Or.inl (Or.inl ⟨z, fun hzK => hsK ⟨z, hzK, e⟩, e⟩)
      · exact Or.inr ⟨x, ⟨hx, h2⟩, rfl⟩
    · rintro ((⟨z, hz, rfl⟩ | h) | h)
      · exact ⟨equatorPoint_mem_equator z,
          fun ⟨w, hw, e⟩ => hz (equatorPoint_injective e ▸ hw)⟩
      · rw [mem_singleton_iff] at h
        subst h
        exact hcap _ hqT
      · exact hcap _ h
  rw [hset]
  refine IsPreconnected.union (q 0) (Or.inr rfl) hqT ?_ hT
  exact hO.subset_closure subset_union_left
    (union_subset subset_closure (singleton_subset_iff.2 hqO))

/-- An open disc less a compact logarithmically trivial set in it is connected. -/
theorem isPreconnected_image_ball_diff {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : IsEmbedding Δ)
    {K : Set ℂ} (hK : Jordan.IsLogTrivial K) (hKc : IsCompact K)
    (hsub : K ⊆ Δ '' {z | ‖(z : ℂ)‖ < 1}) :
    IsPreconnected (Δ '' {z | ‖(z : ℂ)‖ < 1} \ K) := by
  let e : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  let G : ℂ → ℂ := fun u => Δ ⟨e u, ball_subset_closedBall (e u).2⟩
  have hG : IsEmbedding G := hΔ.comp
    ((IsEmbedding.inclusion ball_subset_closedBall).comp e.isEmbedding)
  have hGr : range G = Δ '' {z | ‖(z : ℂ)‖ < 1} := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, mem_ball_zero_iff.1 (e u).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm ⟨z, mem_ball_zero_iff.2 hz⟩, by simp [G]⟩
  have hinv : ∀ v ∈ K, G (Function.invFun G v) = v := fun v hv =>
    Function.invFun_eq (hGr ▸ hsub hv : v ∈ range G)
  have hinvc : ContinuousOn (Function.invFun G) K :=
    hG.continuousOn_iff.2 (continuousOn_id.congr hinv)
  have hlog : Jordan.IsLogTrivial (G ⁻¹' K) := fun f hf hf0 => by
    have hmaps : MapsTo (Function.invFun G) K (G ⁻¹' K) := fun v hv =>
      show G (Function.invFun G v) ∈ K from (hinv v hv).symm ▸ hv
    have h := (hK (fun v => f (Function.invFun G v)) (hf.comp hinvc hmaps)
      fun v hv => hf0 _ (hmaps hv)).comp hG.continuous.continuousOn (mapsTo_preimage G K)
    exact h.congr fun u _ => by simp only [Function.leftInverse_invFun hG.injective u]
  have hc : IsCompact (G ⁻¹' K) := hG.isInducing.isCompact_preimage'
    hKc (hGr ▸ hsub)
  have := (hlog.isPreconnected_compl hc).image G hG.continuous.continuousOn
  rwa [← preimage_compl, image_preimage_eq_inter_range, hGr, inter_comm] at this

/-- Finitely many compact logarithmically trivial sets any two of which are disjoint or nested
have a logarithmically trivial union. -/
theorem isLogTrivial_laminar {ι : Type*} (s : Finset ι) {A : ι → Set ℂ}
    (hA : ∀ i ∈ s, Jordan.IsLogTrivial (A i)) (hc : ∀ i ∈ s, IsCompact (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, Disjoint (A i) (A j) ∨ A i ⊆ A j ∨ A j ⊆ A i) :
    Jordan.IsLogTrivial (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa using Jordan.isLogTrivial_empty
    by_cases hsub : ∃ b ∈ s, b ≠ a ∧ A a ⊆ A b
    · obtain ⟨b, hb, hba, hab⟩ := hsub
      have h : (⋃ i ∈ s, A i) = ⋃ i ∈ s.erase a, A i := by
        refine subset_antisymm (iUnion₂_subset fun i hi => ?_)
          (biUnion_subset_biUnion_left fun i hi => (Finset.mem_erase.1 hi).2)
        by_cases e : i = a
        · subst e
          exact hab.trans (subset_biUnion_of_mem (u := A) (Finset.mem_erase.2 ⟨hba, hb⟩))
        · exact subset_biUnion_of_mem (u := A) (Finset.mem_erase.2 ⟨e, hi⟩)
      rw [h]
      exact ih _ (Finset.erase_ssubset ha) (fun i hi => hA i (Finset.mem_of_mem_erase hi))
        (fun i hi => hc i (Finset.mem_of_mem_erase hi))
        fun i hi j hj => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    · push Not at hsub
      let t := s.filter fun i => Disjoint (A i) (A a)
      rcases (A a).eq_empty_or_nonempty with h0 | hne
      · have h : (⋃ i ∈ s, A i) = ⋃ i ∈ s.erase a, A i := by
          refine subset_antisymm (iUnion₂_subset fun i hi => ?_)
            (biUnion_subset_biUnion_left fun i hi => (Finset.mem_erase.1 hi).2)
          by_cases e : i = a
          · subst e
            simp [h0]
          · exact subset_biUnion_of_mem (u := A) (Finset.mem_erase.2 ⟨e, hi⟩)
        rw [h]
        exact ih _ (Finset.erase_ssubset ha) (fun i hi => hA i (Finset.mem_of_mem_erase hi))
          (fun i hi => hc i (Finset.mem_of_mem_erase hi))
          fun i hi j hj => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
      have hts : t ⊂ s := Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
        ⟨a, ha, fun h => hne.ne_empty (disjoint_self.1 (Finset.mem_filter.1 h).2)⟩
      have h : (⋃ i ∈ s, A i) = A a ∪ ⋃ i ∈ t, A i := by
        refine subset_antisymm (iUnion₂_subset fun i hi => ?_) (union_subset
          (subset_biUnion_of_mem (u := A) ha)
          (biUnion_subset_biUnion_left (Finset.filter_subset _ _)))
        by_cases e : i = a
        · exact e ▸ subset_union_left
        rcases hd i hi a ha with h | h | h
        · exact (subset_biUnion_of_mem (u := A)
            (Finset.mem_filter.2 ⟨hi, h⟩ : i ∈ t)).trans subset_union_right
        · exact h.trans subset_union_left
        · exact absurd h (hsub i hi e)
      rw [h]
      refine (hA a ha).union (ih t hts (fun i hi => hA i (hts.subset hi))
        (fun i hi => hc i (hts.subset hi))
        fun i hi j hj => hd i (hts.subset hi) j (hts.subset hj)) (hc a ha).isClosed
        (t.finite_toSet.isClosed_biUnion fun i hi => (hc i (hts.subset hi)).isClosed) ?_
      exact disjoint_iUnion₂_right.2 fun i hi => (Finset.mem_filter.1 hi).2.symm

/-- The open part of a disc in the plane is open. -/
theorem isOpen_image_ball {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : IsEmbedding Δ) :
    IsOpen (Δ '' {z | ‖(z : ℂ)‖ < 1}) := by
  classical
  let f : ℂ → ℂ := fun w => if h : w ∈ closedBall (0 : ℂ) 1 then Δ ⟨w, h⟩ else 0
  have hf : ∀ z : closedBall (0 : ℂ) 1, f z = Δ z := fun z => dif_pos z.2
  have hfc : ContinuousOn f (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact hΔ.continuous.congr fun z => (hf z).symm
  have hfi : InjOn f (ball 0 1) := fun v hv w hw e => by
    rw [show f v = Δ ⟨v, ball_subset_closedBall hv⟩ from hf ⟨v, _⟩,
      show f w = Δ ⟨w, ball_subset_closedBall hw⟩ from hf ⟨w, _⟩] at e
    exact congrArg Subtype.val (hΔ.injective e)
  have h : Δ '' {z | ‖(z : ℂ)‖ < 1} = f '' ball 0 1 := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_ball_zero_iff.2 hz, hf z⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, (hf ⟨w, _⟩).symm⟩
  rw [h]
  exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hfc hfi

/-- The open part of a disc in the plane is dense in it. -/
theorem range_subset_closure_image_ball {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : Continuous Δ) :
    range Δ ⊆ closure (Δ '' {z | ‖(z : ℂ)‖ < 1}) := by
  have h : closure {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = univ := by
    have hset : Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
      ext w
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ mem_ball_zero_iff.2 hz, fun hw =>
        ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hset, closure_ball _ one_ne_zero]
    exact eq_univ_of_forall fun z => z.2
  rw [← image_univ, ← h]
  exact image_closure_subset_closure_image hΔ

/-- A point of the boundary of a disc in the plane is a limit of points outside the disc. -/
theorem mem_closure_compl_range {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : IsEmbedding Δ)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) : Δ z ∈ closure (range Δ)ᶜ := by
  rw [closure_compl, mem_compl_iff]
  intro hint
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨z⟩
  let g : ℂ → ℂ := fun v => ((Function.invFun Δ v : closedBall (0 : ℂ) 1) : ℂ)
  have hinv : ∀ v ∈ interior (range Δ), Δ (Function.invFun Δ v) = v := fun v hv =>
    Function.invFun_eq (interior_subset hv : v ∈ range Δ)
  have hgc : ContinuousOn g (interior (range Δ)) :=
    continuous_subtype_val.comp_continuousOn
      (hΔ.continuousOn_iff.2 (continuousOn_id.congr hinv))
  have hgi : InjOn g (interior (range Δ)) := fun v hv w hw e => by
    rw [← hinv v hv, ← hinv w hw, Subtype.ext e]
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_interior hgc hgi
  have hsub : g '' interior (range Δ) ⊆ closedBall 0 1 :=
    image_subset_iff.2 fun v _ => (Function.invFun Δ v).2
  have hzin : (z : ℂ) ∈ g '' interior (range Δ) :=
    ⟨Δ z, hint, congrArg Subtype.val (Function.leftInverse_invFun hΔ.injective z)⟩
  have := interior_maximal hsub hopen hzin
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  exact this.ne hz

end BranchedCover.BridgeModel
