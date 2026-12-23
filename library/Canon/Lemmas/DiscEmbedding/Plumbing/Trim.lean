/-
Plumbed discs trimmed near their rims, and families with disjoint discs as one family.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Trimmed discs

A disc loses a collar of its rim when its thickening is read through a contraction of `ℂ × ℂ`.
Finitely many families whose open discs are disjoint, though their rims may meet, have disjoint
closed discs after this, and so form one family of plumbed discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_trim`: the discs less a collar.
* `DiscEmbedding.PlumbedDiscs.exists_sigma`: families with disjoint discs as one family.
* `DiscEmbedding.PlumbedDiscs.exists_trim_sigma`: families with disjoint open discs, trimmed.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]

/-- **Trimming.**  The discs of radius `c`, read as unit discs through the multiplication by `c`;
all boxes at the double points must fit inside. -/
theorem exists_trim {ι : Type*} (D : PlumbedDiscs J M ι) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hpairs : ∀ z ∈ D.pairs, ‖z.1.2‖ + D.radius < c ∧ ‖z.2.2‖ + D.radius < c) :
    ∃ D' : PlumbedDiscs J M ι, D'.radius = D.radius / c ∧
      (∀ i p, D'.toFun i p = D.toFun i (c • p)) ∧
      (∀ i, D'.disc i = (fun x => D.toFun i (x, 0)) '' closedBall 0 c) ∧
      (∀ z, z ∈ D'.pairs ↔
        ∃ w ∈ D.pairs, z = ((w.1.1, c⁻¹ • w.1.2), (w.2.1, c⁻¹ • w.2.2))) ∧
      (∀ w ∈ D.pairs, D'.sign ((w.1.1, c⁻¹ • w.1.2), (w.2.1, c⁻¹ • w.2.2)) = D.sign w) ∧
      ∀ ν o, D.PreservesOrientation ν o → D'.PreservesOrientation ν o := by
  classical
  have hn : ∀ x : ℂ, ‖c • x‖ = c * ‖x‖ := fun x => by rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hn' : ∀ x : ℂ, ‖c⁻¹ • x‖ = ‖x‖ / c := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_eq_div]
  have hflip : ∀ b (x : ℂ), sheetFlip b (c • x) = c • sheetFlip b x := fun b x => by
    cases b <;> simp [sheetFlip]
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ := c • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  have hL : ∀ p, L p = c • p := fun _ => rfl
  have hmaps : MapsTo L (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (D.radius / c))
      (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := fun p ⟨h1, h2⟩ => by
    rw [mem_ball_zero_iff] at h1 h2
    rw [lt_div_iff₀ hc] at h2
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    · rw [hL, Prod.smul_fst, hn]
      nlinarith [norm_nonneg p.1]
    · rw [hL, Prod.smul_snd, hn]
      linarith
  have hd : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (D.radius / c),
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (L p) := fun i p hp =>
    ((D.contMDiffOn i).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (hmaps hp))).mdifferentiableAt (by simp)
  have hLd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) L p := fun p =>
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  set g : ι × ℂ → ι × ℂ := fun a => (a.1, c⁻¹ • a.2)
  set g' : ι × ℂ → ι × ℂ := fun a => (a.1, c • a.2)
  have hgg : ∀ w, Prod.map g' g' (Prod.map g g w) = w := fun w => by
    simp only [g, g', Prod.map, smul_inv_smul₀ hc.ne', Prod.mk.eta]
  refine ⟨{
      toFun := fun i p => D.toFun i (L p)
      radius := D.radius / c
      pairs := D.pairs.image (Prod.map g g)
      sign := fun z => D.sign (Prod.map g' g' z)
      radius_pos := div_pos D.radius_pos hc
      contMDiffOn := fun i => (D.contMDiffOn i).comp L.contDiff.contMDiff.contMDiffOn hmaps
      bijective_mfderiv := fun i p hp => ?_
      mem_interior := fun i p hp => D.mem_interior i _ (hmaps hp)
      norm_pairs := fun z hz => ?_
      separated := fun z hz z' hz' => ?_
      plumbed := fun z hz a b ha hb => ?_
      eq_imp := fun i j x hx y hy v w hv hw he => ?_ }, rfl, fun _ _ => rfl, fun i => ?_,
    fun z => ?_, fun w _ => congrArg D.sign (hgg w), fun ν o ho i p hp => ?_⟩
  · rw [show (fun p => D.toFun i (L p)) = D.toFun i ∘ L from rfl,
      mfderiv_comp p (hd i p hp) (hLd p), L.hasFDerivAt.hasMFDerivAt.mfderiv]
    refine (D.bijective_mfderiv i _ (hmaps hp)).comp ?_
    exact ⟨smul_right_injective (ℂ × ℂ) hc.ne', fun q => ⟨c⁻¹ • q, smul_inv_smul₀ hc.ne' q⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    simp only [Prod.map_fst, Prod.map_snd, g, hn', ← add_div, div_lt_one hc]
    exact hpairs w hw
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨h1, h2, h3⟩ := D.separated w hw w' hw'
    simp only [Prod.map_fst, Prod.map_snd, g, ← smul_sub, hn', ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hc]
    exact ⟨fun h h' => h1 h fun he => h' (he ▸ rfl), fun h h' => h2 h fun he => h' (he ▸ rfl), h3⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    rw [lt_div_iff₀ hc] at ha hb
    have h := D.plumbed u hu (c • a) (c • b) (by rw [hn]; linarith) (by rw [hn]; linarith)
    simp only [hL, hgg, Prod.map_fst, Prod.map_snd, g, Prod.smul_mk, smul_add,
      smul_inv_smul₀ hc.ne', ← hflip]
    exact h
  · rw [lt_div_iff₀ hc] at hv hw
    rw [mem_closedBall_zero_iff] at hx hy
    simp only [hL, Prod.smul_mk] at he
    rcases D.eq_imp i j (c • x) (mem_closedBall_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg x]))
      (c • y) (mem_closedBall_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg y]))
      (c • v) (c • w) (by rw [hn]; linarith) (by rw [hn]; linarith) he with
      ⟨h1, h2, h3⟩ | ⟨u, hu, h⟩
    · exact Or.inl ⟨h1, smul_right_injective ℂ hc.ne' h2, smul_right_injective ℂ hc.ne' h3⟩
    · have key : ∀ x a : ℂ, ‖c • x - a‖ < D.radius → ‖x - c⁻¹ • a‖ < D.radius / c := fun x a h =>
        by rw [lt_div_iff₀ hc, mul_comm, ← hn, smul_sub, smul_inv_smul₀ hc.ne']; exact h
      exact Or.inr ⟨_, Finset.mem_image_of_mem _ hu, h.imp
        (fun h => ⟨h.1, h.2.1, key _ _ h.2.2.1, key _ _ h.2.2.2⟩)
        (fun h => ⟨h.1, h.2.1, key _ _ h.2.2.1, key _ _ h.2.2.2⟩)⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨c • x, ?_, by simp [hL]⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [hn]
      nlinarith
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨c⁻¹ • x, ?_, by simp only [hL, Prod.smul_mk, smul_inv_smul₀ hc.ne', smul_zero]⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [hn', div_le_one hc]
  · simp [Finset.mem_image, Prod.map, g, eq_comm]
  · exact Manifold.Orientation.PreservesAt.comp (g := D.toFun i) (f := L) (ho i _ (hmaps hp))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos ν
        (by
          rw [L.fderiv, show L.det = LinearMap.det (c • (LinearMap.id : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) from rfl,
            LinearMap.det_smul, LinearMap.det_id, mul_one]
          positivity)) (hd i p hp) (hLd p)

/-- Finitely many families with disjoint discs are one family. -/
theorem exists_sigma [T2Space M] {α : Type*} [Finite α] {ι : α → Type*} [∀ a, Finite (ι a)]
    (D : ∀ a, PlumbedDiscs J M (ι a))
    (hd : Pairwise fun a b => Disjoint (D a).support (D b).support) :
    ∃ E : PlumbedDiscs J M (Σ a, ι a), (∀ a i, E.toFun ⟨a, i⟩ = (D a).toFun i) ∧
      (∀ a, E.radius ≤ (D a).radius) ∧
      (∀ z, z ∈ E.pairs ↔
        ∃ a, ∃ w ∈ (D a).pairs, z = ((⟨a, w.1.1⟩, w.1.2), (⟨a, w.2.1⟩, w.2.2))) ∧
      (∀ a, ∀ w ∈ (D a).pairs,
        E.sign ((⟨a, w.1.1⟩, w.1.2), (⟨a, w.2.1⟩, w.2.2)) = (D a).sign w) ∧
      ∀ ν o, (∀ a, (D a).PreservesOrientation ν o) → E.PreservesOrientation ν o := by
  classical
  have := Fintype.ofFinite α
  set φ : ∀ a, (ι a × ℂ) × (ι a × ℂ) → ((Σ a, ι a) × ℂ) × ((Σ a, ι a) × ℂ) := fun a w =>
    ((⟨a, w.1.1⟩, w.1.2), (⟨a, w.2.1⟩, w.2.2))
  set P := Finset.univ.biUnion fun a => (D a).pairs.image (φ a)
  have hP : ∀ {z}, z ∈ P ↔ ∃ a, ∃ w ∈ (D a).pairs, z = φ a w := by
    simp [P, eq_comm]
  set sgn : ((Σ a, ι a) × ℂ) × ((Σ a, ι a) × ℂ) → Bool := fun z =>
    if h : ∃ j : ι z.1.1.1, z.2.1 = ⟨z.1.1.1, j⟩
      then (D z.1.1.1).sign ((z.1.1.2, z.1.2), (h.choose, z.2.2)) else true
  have hsgn : ∀ a w, sgn (φ a w) = (D a).sign w := fun a w => by
    have hex : ∃ j : ι a, (φ a w).2.1 = ⟨a, j⟩ := ⟨w.2.1, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hex]
    congr
    exact (sigma_mk_injective hex.choose_spec).symm
  obtain ⟨ρ, hρ, -, hρD⟩ := Plumbing.exists_radius_le (fun a => (D a).radius)
    (fun a => (D a).radius_pos) one_pos
  have hsub : ∀ a, ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ ⊆
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (D a).radius := fun a =>
    prod_mono_right (ball_subset_ball (hρD a))
  obtain ⟨E, hEρ, hE, hEP, hEs⟩ := Plumbing.exists_plumbedDiscs_of_core (J := J)
    (fun s : Σ a, ι a => (D s.1).toFun s.2) hρ P sgn
    (fun s => ((D s.1).contMDiffOn s.2).mono (hsub s.1))
    (fun s p hp => (D s.1).bijective_mfderiv s.2 p (hsub s.1 hp))
    (fun s p hp => (D s.1).mem_interior s.2 p (hsub s.1 hp))
    (fun z hz => by
      obtain ⟨a, w, hw, rfl⟩ := hP.1 hz
      have := (D a).norm_pairs w hw
      constructor <;> simp only [φ] <;> linarith [(D a).radius_pos])
    (by
      rintro ⟨⟨z, hz⟩, b⟩ ⟨⟨z', hz'⟩, b'⟩ h
      obtain ⟨a, w, hw, rfl⟩ := hP.1 hz
      obtain ⟨a', w', hw', rfl⟩ := hP.1 hz'
      obtain rfl : a = a' := by cases b <;> cases b' <;> simp [φ] at h <;> exact h.1.1
      obtain ⟨h1, h2, h3⟩ := (D a).separated w hw w' hw'
      obtain ⟨-, -, h3'⟩ := (D a).separated w' hw' w hw
      have hr := (D a).radius_pos
      cases b <;> cases b' <;> simp [φ] at h <;> obtain ⟨hi, hx⟩ := h
      · by_contra hne
        have := h2 hi fun he => hne (by simp [he])
        simp [hx] at this
        linarith
      · have := h3' hi.symm
        simp [hx] at this
        linarith
      · have := h3 hi
        simp [hx] at this
        linarith
      · by_contra hne
        have := h1 hi fun he => hne (by simp [he])
        simp [hx] at this
        linarith)
    (fun z hz => by
      obtain ⟨a, w, hw, rfl⟩ := hP.1 hz
      filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (D a).radius_pos] with p hp
      rw [mem_ball_zero_iff] at hp
      rw [hsgn]
      exact (D a).plumbed w hw _ _ ((norm_fst_le p).trans_lt hp) ((norm_snd_le p).trans_lt hp))
    (by
      rintro ⟨a, i⟩ ⟨b, j⟩ x hx y hy he
      obtain rfl : a = b := by
        by_contra hne
        exact disjoint_left.1 (hd hne) (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
          (mem_iUnion.2 ⟨j, y, hy, he.symm⟩)
      have h0 : ‖(0 : ℂ)‖ < (D a).radius := by simpa using (D a).radius_pos
      rcases eq_cases hx hy h0 h0 he with ⟨rfl, h, -⟩ | ⟨⟨⟨i', u⟩, j', v⟩, hw, h⟩
      · exact Or.inl ⟨rfl, h⟩
      · refine Or.inr ⟨φ a ((i', u), (j', v)), hP.2 ⟨a, _, hw, rfl⟩, ?_⟩
        simp only [sheetFlip_zero, add_zero] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩)
  refine ⟨E, fun a i => congrFun hE ⟨a, i⟩, fun a => hEρ.trans (hρD a),
    fun z => hEP ▸ hP, fun a w _ => hEs ▸ hsgn a w, fun ν o ho s p hp => ?_⟩
  rw [hE]
  exact ho s.1 s.2 p (hsub s.1 ⟨hp.1, ball_subset_ball hEρ hp.2⟩)

/-- **One family from finitely many.**  When the open discs of the families are disjoint, all
discs trimmed by any factor close to `1` form one family. -/
theorem exists_trim_sigma [T2Space M] {α : Type*} [Finite α] {ι : α → Type*}
    [∀ a, Finite (ι a)] (D : ∀ a, PlumbedDiscs J M (ι a))
    (hd : Pairwise fun a b => Disjoint (⋃ i, (fun x => (D a).toFun i (x, 0)) '' ball 0 1)
      (⋃ i, (fun x => (D b).toFun i (x, 0)) '' ball 0 1)) :
    ∃ c₀ < (1 : ℝ), ∀ c : ℝ, c₀ < c → c < 1 → ∃ E : PlumbedDiscs J M (Σ a, ι a),
      (∀ a i p, E.toFun ⟨a, i⟩ p = (D a).toFun i (c • p)) ∧
      (∀ a, E.radius ≤ (D a).radius / c) ∧
      (∀ z, z ∈ E.pairs ↔ ∃ a, ∃ w ∈ (D a).pairs,
        z = ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2))) ∧
      (∀ a, ∀ w ∈ (D a).pairs, E.sign ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) =
        (D a).sign w) ∧
      ∀ ν o, (∀ a, (D a).PreservesOrientation ν o) → E.PreservesOrientation ν o := by
  obtain ⟨r, hr, hr2, hrD⟩ := Plumbing.exists_radius_le
    (fun s : Σ a, (D a).pairs =>
      min (1 - ‖s.2.1.1.2‖ - (D s.1).radius) (1 - ‖s.2.1.2.2‖ - (D s.1).radius))
    (fun s => by
      have := (D s.1).norm_pairs _ s.2.2
      exact lt_min (by linarith) (by linarith)) one_half_pos
  refine ⟨1 - r, by linarith, fun c hc hc1 => ?_⟩
  have hc0 : 0 < c := by linarith
  choose T hTr hTf hTd hTp hTs hTo using fun a => exists_trim (D a) hc0 hc1.le fun z hz => by
    have := hrD ⟨a, z, hz⟩
    simp only [le_min_iff] at this
    constructor <;> linarith
  obtain ⟨E, hEf, hEr, hEp, hEs, hEo⟩ := exists_sigma T fun a b hne => (hd hne).mono
    (iUnion_mono fun i => hTd a i ▸ image_mono (closedBall_subset_ball hc1))
    (iUnion_mono fun i => hTd b i ▸ image_mono (closedBall_subset_ball hc1))
  refine ⟨E, fun a i p => (congrFun (hEf a i) p).trans (hTf a i p),
    fun a => hTr a ▸ hEr a, fun z => ?_, fun a w hw => ?_,
    fun ν o ho => hEo ν o fun a => hTo a ν o (ho a)⟩
  · rw [hEp]
    refine exists_congr fun a => ⟨fun ⟨u, hu, hz⟩ => ?_, fun ⟨w, hw, hz⟩ =>
      ⟨_, (hTp a _).2 ⟨w, hw, rfl⟩, hz⟩⟩
    obtain ⟨w, hw, rfl⟩ := (hTp a u).1 hu
    exact ⟨w, hw, hz⟩
  · exact (hEs a _ ((hTp a _).2 ⟨w, hw, rfl⟩)).trans (hTs a w hw)

end DiscEmbedding.PlumbedDiscs
