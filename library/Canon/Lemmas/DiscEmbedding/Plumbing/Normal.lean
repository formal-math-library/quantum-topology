import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.DiscEmbedding.Plumbing.Crossing
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The plumbing normal form of thickened immersed discs

Finitely many thickened discs in the interior of a four-manifold whose cores have only transverse
double points in the open discs, with the two thickenings at a double point inducing the same
orientation, become plumbed discs after a change of their fibres over small balls about the
preimages of the double points: the cores and the thickenings near the boundary circles stay.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.Plumbing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The preimages of the double points of a family of thickened discs, in pairs of both orders. -/
def coincidences (h : ι → ℂ × ℂ → M) : Set ((ι × ℂ) × (ι × ℂ)) :=
  {z | z.1 ≠ z.2 ∧ ‖z.1.2‖ ≤ 1 ∧ ‖z.2.2‖ ≤ 1 ∧ h z.1.1 (z.1.2, 0) = h z.2.1 (z.2.2, 0)}

/-- Thickened discs in the interior with transverse double points in the open discs, no triple
points, and thickenings inducing one orientation at each double point. -/
structure IsTransverseFamily (J : ModelWithCorners ℝ EM HM) (h : ι → ℂ × ℂ → M) (r₀ : ℝ) :
    Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r₀
  /-- The maps are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (ball 0 2 ×ˢ ball 0 r₀)
  /-- The differentials are bijective. -/
  bijective_mfderiv : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) p)
  /-- The thickened discs lie in the interior. -/
  mem_interior : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀, h i p ∈ J.interior M
  /-- Coincidences are in the open discs. -/
  norm_lt : ∀ z ∈ coincidences h, ‖z.1.2‖ < 1
  /-- The two sheets at a double point are transverse. -/
  transverse : ∀ z ∈ coincidences h, ∀ u w : ℂ,
    (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.1.1) (z.1.2, 0) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.2.1) (z.2.2, 0) (w, 0) → u = 0 ∧ w = 0
  /-- The two thickenings at a double point induce one orientation. -/
  oriented : ∀ z ∈ coincidences h, ∀ A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ,
    (∀ v, (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.2.1) (z.2.2, 0) v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J (h z.1.1) (z.1.2, 0) (A v)) → 0 < LinearMap.det A
  /-- There are no triple points. -/
  unique : ∀ z ∈ coincidences h, ∀ z' ∈ coincidences h, z.1 = z'.1 → z.2 = z'.2

namespace IsTransverseFamily

variable {h : ι → ℂ × ℂ → M} {r₀ : ℝ}

omit [TopologicalSpace M] in
/-- The reversed pair of a coincidence is one. -/
theorem swap_mem {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ coincidences h) :
    (z.2, z.1) ∈ coincidences h :=
  ⟨hz.1.symm, hz.2.2.1, hz.2.1, hz.2.2.2.symm⟩

/-- Coincidences are in the domain. -/
theorem mem_domain (H : IsTransverseFamily J h r₀) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ :=
  ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self H.radius_pos⟩

/-- A thickened disc is injective near each point of the disc. -/
theorem exists_injOn (H : IsTransverseFamily J h r₀) (i : ι) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ∃ N ∈ 𝓝 (x, (0 : ℂ)), InjOn (h i) N :=
  Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    (((H.contMDiffOn i).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (H.mem_domain hx))).of_le (by simp))
    (H.bijective_mfderiv i _ (H.mem_domain hx)).1

variable [T2Space M] [IsManifold J ∞ M]

/-- There are finitely many double points. -/
theorem finite_coincidences [Finite ι] (H : IsTransverseFamily J h r₀) :
    (coincidences h).Finite := by
  have hK : ∀ i j, ({p : ℂ × ℂ | ((i, p.1), (j, p.2)) ∈ coincidences h}).Finite := fun i j => by
    set P := {p : ℂ × ℂ | ((i, p.1), (j, p.2)) ∈ coincidences h}
    suffices hh : (P ∩ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1).Finite from
      hh.subset fun p hp => ⟨hp, mem_closedBall_zero_iff.2 hp.2.1, mem_closedBall_zero_iff.2 hp.2.2.1⟩
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).induction_on
      (p := fun s => (P ∩ s).Finite) (by simp) (fun s t hst ht => ht.subset (by gcongr))
      (fun s t hs ht => by rw [inter_union_distrib_left]; exact hs.union ht) fun q hq => ?_
    obtain ⟨hq1, hq2⟩ : ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 :=
      ⟨mem_closedBall_zero_iff.1 hq.1, mem_closedBall_zero_iff.1 hq.2⟩
    suffices hev : ∀ᶠ p in 𝓝 q, p ∈ P → p = q from
      ⟨_, mem_nhdsWithin_of_mem_nhds hev, (finite_singleton q).subset fun p hp => hp.2 hp.1⟩
    by_cases hqP : q ∈ P
    · exact (eventually_eq_of_crossing (isOpen_ball.prod isOpen_ball) (H.contMDiffOn i)
        (H.contMDiffOn j) (H.mem_domain hq1) (H.mem_domain hq2)
        (H.bijective_mfderiv i _ (H.mem_domain hq1)) (H.bijective_mfderiv j _ (H.mem_domain hq2))
        hqP.2.2.2 (H.transverse _ hqP)).mono fun p hp hpP => hp hpP.2.2.2
    have hc : ∀ (k : ι) {y : ℂ}, ‖y‖ ≤ 1 → ContinuousAt (fun y => h k (y, 0)) y := fun k y hy =>
      ((H.contMDiffOn k).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds (H.mem_domain hy))).comp
          (f := fun y : ℂ => (y, (0 : ℂ))) (continuous_id.prodMk continuous_const).continuousAt
    by_cases he : h i (q.1, 0) = h j (q.2, 0)
    · obtain ⟨rfl, hxy⟩ : i = j ∧ q.1 = q.2 := by
        by_contra hne
        exact hqP ⟨fun h' => hne ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩, hq1, hq2, he⟩
      obtain ⟨N, hN, hinj⟩ := H.exists_injOn i hq1
      have hN' := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (f := fun y : ℂ => (y, (0 : ℂ))) hN
      filter_upwards [continuousAt_fst.preimage_mem_nhds hN',
        continuousAt_snd.preimage_mem_nhds (hxy ▸ hN')] with p hp1 hp2 hp
      exact absurd (Prod.ext rfl (congrArg Prod.fst (hinj hp1 hp2 hp.2.2.2)) :
        ((i, p.1) : ι × ℂ) = (i, p.2)) hp.1
    · have hopen := isClosed_diagonal (X := M).isOpen_compl
      have hcont : ContinuousAt (fun p : ℂ × ℂ => (h i (p.1, 0), h j (p.2, 0))) q :=
        ((hc i hq1).comp (f := Prod.fst) continuousAt_fst).prodMk
          ((hc j hq2).comp (f := Prod.snd) continuousAt_snd)
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds he)] with p hp hpP
      exact absurd hpP.2.2.2 hp
  refine (Set.finite_iUnion fun ij : ι × ι =>
    (hK ij.1 ij.2).image fun p => ((ij.1, p.1), (ij.2, p.2))).subset fun z hz => ?_
  exact mem_iUnion.2 ⟨(z.1.1, z.2.1), (z.1.2, z.2.2), hz, rfl⟩

omit [T2Space M] [IsManifold J ∞ M] in
/-- Each double point is chosen in one order, extending any choice made for some of them. -/
theorem exists_pairs (H : IsTransverseFamily J h r₀) (hfin : (coincidences h).Finite)
    {P₀ : Finset ((ι × ℂ) × (ι × ℂ))} (hP₀ : ∀ z ∈ P₀, z ∈ coincidences h ∧ (z.2, z.1) ∉ P₀) :
    ∃ P : Finset ((ι × ℂ) × (ι × ℂ)), P₀ ⊆ P ∧
      (∀ z ∈ P, z ∈ coincidences h ∧ (z.2, z.1) ∉ P) ∧
      (∀ z ∈ coincidences h, z ∈ P ∨ (z.2, z.1) ∈ P) ∧
      Injective fun s : P × Bool => if s.2 then s.1.1.1 else s.1.1.2 := by
  classical
  set W : ι × ℂ → ι × ℂ → Prop := WellOrderingRel
  set P := P₀ ∪ hfin.toFinset.filter fun z => W z.1 z.2 ∧ z ∉ P₀ ∧ (z.2, z.1) ∉ P₀
  have hmem : ∀ z, z ∈ P ↔
      z ∈ P₀ ∨ z ∈ coincidences h ∧ W z.1 z.2 ∧ z ∉ P₀ ∧ (z.2, z.1) ∉ P₀ := fun z => by
    simp [P]
  have hcoinc : ∀ z ∈ P, z ∈ coincidences h ∧ (z.2, z.1) ∉ P := fun z hz => by
    rcases (hmem z).1 hz with h' | ⟨hc, hW, hn, hn'⟩
    · exact ⟨(hP₀ z h').1, fun h'' => ((hmem _).1 h'').elim (hP₀ z h').2 fun h3 => h3.2.2.2 h'⟩
    · exact ⟨hc, fun h'' => ((hmem _).1 h'').elim hn' fun h3 => asymm_of W hW h3.2.1⟩
  refine ⟨P, Finset.subset_union_left, hcoinc, fun z hz => ?_, ?_⟩
  · by_cases h1 : z ∈ P₀
    · exact Or.inl ((hmem z).2 (Or.inl h1))
    by_cases h2 : (z.2, z.1) ∈ P₀
    · exact Or.inr ((hmem _).2 (Or.inl h2))
    rcases trichotomous_of W z.1 z.2 with h' | h' | h'
    exacts [Or.inl ((hmem z).2 (Or.inr ⟨hz, h', h1, h2⟩)), absurd h' hz.1,
      Or.inr ((hmem _).2 (Or.inr ⟨swap_mem hz, h', h2, h1⟩))]
  · rintro ⟨⟨z, hz⟩, b⟩ ⟨⟨z', hz'⟩, b'⟩ heq
    obtain ⟨hzc, hzs⟩ := hcoinc z hz
    obtain ⟨hzc', -⟩ := hcoinc z' hz'
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
    · have h2 : z.1 = z'.1 := H.unique _ (swap_mem hzc) _ (swap_mem hzc') heq
      simp [Prod.ext h2 heq]
    · have h2 : z.1 = z'.2 := H.unique _ (swap_mem hzc) _ hzc' heq
      exact absurd (by rwa [heq, h2, Prod.mk.eta]) hzs
    · have h2 : z.2 = z'.1 := H.unique _ hzc _ (swap_mem hzc') heq
      exact absurd (by rwa [heq, h2, Prod.mk.eta]) hzs
    · have h2 : z.2 = z'.2 := H.unique _ hzc _ hzc' heq
      simp [Prod.ext heq h2]

end IsTransverseFamily

/-- An isometry that is the identity or the conjugation is the change of coordinates of a sign. -/
theorem exists_sheetFlip_eq {R : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hR : R = LinearIsometryEquiv.refl ℝ ℂ ∨ R = Complex.conjLIE) :
    ∃ b, ∀ z, R z = sheetFlip b z := by
  rcases hR with rfl | rfl
  · exact ⟨true, fun z => by simp [sheetFlip]⟩
  · exact ⟨false, fun z => by simp [sheetFlip]⟩

variable [T2Space M] [IsManifold J ∞ M] [Finite ι] {h : ι → ℂ × ℂ → M} {r₀ : ℝ}

/-- **The plumbing normal form, relative to pairs that are plumbed already.** A transverse family
of thickened discs, some of whose double points are plumbed already, becomes a family of plumbed
discs with the same discs, keeping those pairs with their signs.  The thickenings are unchanged
near the boundary circles and at distance `ε` from the other double points. -/
theorem exists_plumbedDiscs_rel (H : IsTransverseFamily J h r₀)
    (P₀ : Finset ((ι × ℂ) × (ι × ℂ))) (s₀ : (ι × ℂ) × (ι × ℂ) → Bool)
    (hP₀ : ∀ z ∈ P₀, z ∈ coincidences h ∧ (z.2, z.1) ∉ P₀) {r₁' : ℝ} (hr₁' : 0 < r₁')
    (hplumb : ∀ z ∈ P₀, ∀ a b : ℂ, ‖a‖ < r₁' → ‖b‖ < r₁' →
      h z.1.1 (z.1.2 + a, b) = h z.2.1 (z.2.2 + sheetFlip (s₀ z) b, sheetFlip (s₀ z) a))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D : PlumbedDiscs J M ι, D.radius ≤ r₀ ∧
      (∀ i (x : ℂ), D.toFun i (x, 0) = h i (x, 0)) ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ → D.toFun i (x, v) = h i (x, v)) ∧
      (∀ i (x v : ℂ), (∀ z ∈ coincidences h, z ∉ P₀ → (z.2, z.1) ∉ P₀ → z.1.1 = i →
        ε₀ ≤ dist x z.1.2) → D.toFun i (x, v) = h i (x, v)) ∧
      (∀ z ∈ P₀, z ∈ D.pairs ∧ D.sign z = s₀ z) ∧
      (∀ z ∈ D.pairs, z ∈ coincidences h) ∧
      ∀ z ∈ coincidences h, z ∈ D.pairs ∨ (z.2, z.1) ∈ D.pairs := by
  classical
  obtain ⟨P, hP₀P, hPc, hPall, hinj⟩ := H.exists_pairs H.finite_coincidences hP₀
  set e : P × Bool → ι × ℂ := fun s => if s.2 then s.1.1.1 else s.1.1.2 with he
  have he1 : ∀ s, ‖(e s).2‖ < 1 := by
    rintro ⟨⟨z, hz⟩, b⟩
    cases b
    · simpa [he] using H.norm_lt _ (IsTransverseFamily.swap_mem (hPc z hz).1)
    · simpa [he] using H.norm_lt _ (hPc z hz).1
  set S : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  -- straighten at each pair
  have hcross : ∀ z : P, ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ,
      (∃ b, (z.1 ∈ P₀ → b = s₀ z.1) ∧ ∀ w, R w = sheetFlip b w) ∧
      ∀ r > (0 : ℝ), ∃ Ψ₁ Ψ₂ : ℂ × ℂ → ℂ × ℂ,
      (ContDiff ℝ ∞ Ψ₁ ∧ ContDiff ℝ ∞ Ψ₂) ∧
      (∀ x : ℂ, Ψ₁ (x, 0) = (x, 0) ∧ Ψ₂ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Ψ₁ (x, 0)) ∧ Bijective (fderiv ℝ Ψ₂ (x, 0))) ∧
      (∀ p, r ≤ ‖p.1‖ → Ψ₁ p = p ∧ Ψ₂ p = p) ∧
      (z.1 ∈ P₀ → ∀ p, Ψ₁ p = p ∧ Ψ₂ p = p) ∧
      ∀ᶠ p in 𝓝 0, h z.1.1.1 ((z.1.1.2, 0) + Ψ₁ p) =
        h z.1.2.1 ((z.1.2.2, 0) + Ψ₂ (R p.2, R p.1)) := by
    rintro ⟨z, hz⟩
    obtain ⟨hzc, -⟩ := hPc z hz
    by_cases hz₀ : z ∈ P₀
    · obtain ⟨R, hR⟩ : ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, R w = sheetFlip (s₀ z) w := by
        cases s₀ z
        exacts [⟨Complex.conjLIE, fun w => by simp [sheetFlip]⟩,
          ⟨LinearIsometryEquiv.refl ℝ ℂ, fun w => by simp [sheetFlip]⟩]
      refine ⟨R, ⟨s₀ z, fun _ => rfl, hR⟩, fun r _ => ⟨id, id, ⟨contDiff_id, contDiff_id⟩,
        fun x => ⟨rfl, rfl⟩, fun x => by simp [bijective_id], fun p _ => ⟨rfl, rfl⟩,
        fun _ p => ⟨rfl, rfl⟩, ?_⟩⟩
      filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hr₁'] with p hp
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
      obtain ⟨u, v⟩ := p
      simpa [hR] using hplumb z hz₀ u v hp.1 hp.2
    obtain ⟨R, hR, hΨ⟩ := exists_crossing hS (H.contMDiffOn z.1.1) (H.contMDiffOn z.2.1)
      (H.mem_domain hzc.2.1) (H.mem_domain hzc.2.2.1)
      (H.bijective_mfderiv _ _ (H.mem_domain hzc.2.1))
      (H.bijective_mfderiv _ _ (H.mem_domain hzc.2.2.1)) hzc.2.2.2
      (H.transverse _ hzc) (H.oriented _ hzc)
    obtain ⟨b, hb⟩ := exists_sheetFlip_eq hR
    refine ⟨R, ⟨b, fun h' => absurd h' hz₀, hb⟩, fun r hr => ?_⟩
    obtain ⟨Ψ₁, Ψ₂, e1, e2, e3, e4, e5⟩ := hΨ r hr
    exact ⟨Ψ₁, Ψ₂, e1, e2, e3, e4, fun h' => absurd h' hz₀, e5⟩
  choose R hRb hΨex using hcross
  choose sgn hsgn₀ hsgn using hRb
  -- disjoint balls
  obtain ⟨r, hr, hr1, hrsep⟩ := exists_radius_le
    (fun st : (P × Bool) × (P × Bool) => if (e st.1).1 = (e st.2).1 ∧ st.1 ≠ st.2
      then dist (e st.1).2 (e st.2).2 / 5 else 1)
    (fun st => by
      show 0 < ite _ _ _
      split_ifs with hc
      · refine div_pos (dist_pos.2 fun h2 => hc.2 (hinj (Prod.ext hc.1 h2))) (by norm_num)
      · exact one_pos) (c := 1) one_pos
  obtain ⟨r', hr', hr'rε, hr'n⟩ := exists_radius_le (fun s => (1 - ‖(e s).2‖) / 4)
    (fun s => by linarith [he1 s]) (c := min r ε₀) (lt_min hr hε₀)
  obtain ⟨hr'r, hr'ε⟩ := le_min_iff.1 hr'rε
  have hsep : ∀ s t, (e s).1 = (e t).1 → s ≠ t → 4 * r' < dist (e s).2 (e t).2 := fun s t h1 h2 => by
    have := hrsep (s, t)
    simp only [if_pos (And.intro h1 h2)] at this
    linarith
  have hout : ∀ s, ∀ x : ℂ, dist x (e s).2 ≤ 3 * r' → ‖x‖ < 1 := fun s x hx => by
    have := norm_le_norm_add_norm_sub' x (e s).2
    rw [← dist_eq_norm] at this
    linarith [hr'n s]
  choose Ψ₁ Ψ₂ hsm hcore hbij hid hΨ₀ hev using fun z => hΨex z r' hr'
  set Ψ : P × Bool → ℂ × ℂ → ℂ × ℂ := fun s => if s.2 then Ψ₁ s.1 else Ψ₂ s.1 with hΨdef
  have hcomb : ∀ i, ∃ Φ : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ Φ ∧ (∀ x : ℂ, Φ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Φ (x, 0))) ∧
      (∀ (s : {s : P × Bool // (e s).1 = i}) p, dist p.1 (e s.1).2 < 2 * r' →
        Φ p = ((e s.1).2, 0) + Ψ s.1 (p - ((e s.1).2, 0))) ∧
      ∀ p, (∀ s : {s : P × Bool // (e s).1 = i}, r' ≤ dist p.1 (e s.1).2) → Φ p = p := fun i =>
    exists_combination (fun s : {s : P × Bool // (e s).1 = i} => (e s.1).2) (fun s => Ψ s.1)
      (fun s t hst => hsep _ _ (s.2.trans t.2.symm) fun h' => hst (Subtype.ext h')) hr'
      (fun s => by simp only [hΨdef]; split_ifs; exacts [(hsm _).1, (hsm _).2])
      (fun s x => by simp only [hΨdef]; split_ifs; exacts [(hcore _ x).1, (hcore _ x).2])
      (fun s x => by simp only [hΨdef]; split_ifs; exacts [(hbij _ x).1, (hbij _ x).2])
      fun s p hp => by simp only [hΨdef]; split_ifs; exacts [(hid _ p hp).1, (hid _ p hp).2]
  choose Φ hΦs hΦ0 hΦb hΦnear hΦout using hcomb
  obtain ⟨r₁, hr₁0, hr₁, hΦid⟩ : ∃ r₁, 0 ≤ r₁ ∧ r₁ < (1 : ℝ) ∧
      ∀ i p, r₁ ≤ ‖(p : ℂ × ℂ).1‖ → Φ i p = p := by
    obtain ⟨d, hd, hd1, hds⟩ := exists_radius_le (fun s => 1 - ‖(e s).2‖ - 2 * r')
      (fun s => by linarith [hr'n s, he1 s]) (c := 1) one_pos
    refine ⟨1 - d, by linarith, by linarith, fun i p hp => hΦout i p fun s => ?_⟩
    have := norm_le_norm_add_norm_sub' p.1 (e s.1).2
    rw [← dist_eq_norm] at this
    linarith [hds s.1]
  -- a thin tube on which the changed maps are regular
  obtain ⟨η, hη, hηr, hreg⟩ : ∃ η, 0 < η ∧ η ≤ r₀ ∧ ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η,
      Φ i p ∈ S ∧ Bijective (fderiv ℝ (Φ i) p) := by
    have hex : ∀ i, ∃ δ, 0 < δ ∧ ∀ x v : ℂ, ‖x‖ ≤ 1 → ‖v‖ < δ →
        Φ i (x, v) ∈ S ∧ Bijective (fderiv ℝ (Φ i) (x, v)) := fun i => by
      set O := Φ i ⁻¹' S ∩
        fderiv ℝ (Φ i) ⁻¹' range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ))
      have hO : IsOpen O := (hS.preimage (hΦs i).continuous).inter
        (ContinuousLinearEquiv.isOpen.preimage ((hΦs i).continuous_fderiv (by simp)))
      obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
        (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open hO
        (fun p ⟨hp1, hp2⟩ => by
          obtain ⟨x, v⟩ := p
          obtain rfl : v = 0 := hp2
          exact ⟨by rw [mem_preimage, hΦ0]; exact H.mem_domain (mem_closedBall_zero_iff.1 hp1),
            ⟨(LinearEquiv.ofBijective (fderiv ℝ (Φ i) (x, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
              (hΦb i x)).toContinuousLinearEquiv, rfl⟩⟩)
      refine ⟨δ, hδ, fun x v hx hv => ?_⟩
      have hmem : (x, v) ∈ thickening δ (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) :=
        mem_thickening_iff.2 ⟨(x, 0), ⟨mem_closedBall_zero_iff.2 hx, rfl⟩,
          by simp [Prod.dist_eq, hv]⟩
      obtain ⟨h1, ⟨E, hE⟩⟩ := hsub hmem
      exact ⟨h1, hE ▸ E.bijective⟩
    choose δ hδ hδp using hex
    obtain ⟨η, hη, hηr, hηδ⟩ := exists_radius_le δ hδ H.radius_pos
    refine ⟨η, hη, hηr, fun i p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ : ‖p.1‖ < 2 ∧ ‖p.2‖ < η :=
      ⟨mem_ball_zero_iff.1 hp.1, mem_ball_zero_iff.1 hp.2⟩
    rcases le_or_gt ‖p.1‖ 1 with hc | hc
    · exact hδp i p.1 p.2 hc (hp2.trans_le (hηδ i))
    · have hev1 : Φ i =ᶠ[𝓝 p] id :=
        eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst.norm).mem_nhds
          (show r₁ < ‖p.1‖ by linarith)) fun q hq => hΦid i q hq.le
      refine ⟨by rw [hΦid i p (by linarith)]; exact ⟨hp.1, ball_subset_ball hηr hp.2⟩, ?_⟩
      rw [hev1.fderiv_eq, fderiv_id]
      exact bijective_id
  -- the plumbings on small boxes
  set G : ι → ℂ × ℂ → M := fun i p => h i (Φ i p) with hG
  obtain ⟨ρ, hρ, hswap⟩ : ∃ ρ, 0 < ρ ∧ ∀ z : P, ∀ u v : ℂ,
      ‖u‖ < ρ → ‖v‖ < ρ → G z.1.1.1 (z.1.1.2 + u, v) =
        G z.1.2.1 (z.1.2.2 + R z v, R z u) := by
    choose d hd hdp using fun z => Metric.eventually_nhds_iff.1 (hev z)
    obtain ⟨ρ, hρ, hρ1, hρd⟩ := exists_radius_le d hd hr'
    refine ⟨ρ, hρ, fun z u v hu hv => ?_⟩
    have hur : ‖u‖ < 2 * r' := by linarith
    have hvr : ‖R z v‖ < 2 * r' := by
      rw [LinearIsometryEquiv.norm_map]; linarith
    have h1 := hΦnear z.1.1.1 ⟨(z, true), by simp [he]⟩ (z.1.1.2 + u, v)
      (by simpa [he, dist_eq_norm] using hur)
    have h2 := hΦnear z.1.2.1 ⟨(z, false), by simp [he]⟩ (z.1.2.2 + R z v, R z u)
      (by simpa [he, dist_eq_norm] using hvr)
    simp only [he, hΨdef, ↓reduceIte, Bool.false_eq_true, Prod.mk_sub_mk, add_sub_cancel_left,
      sub_zero] at h1 h2
    simp only [hG, h1, h2]
    exact hdp z (by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (hu.trans_le (hρd z)) (hv.trans_le (hρd z)))
  -- no other coincidences
  have hGc : ∀ i, ContinuousOn (G i) (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η) := fun i =>
    (H.contMDiffOn i).continuousOn.comp (hΦs i).continuous.continuousOn fun p hp => (hreg i p hp).1
  have hGs : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (G i) (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η) :=
    fun i => (H.contMDiffOn i).comp (hΦs i).contMDiff.contMDiffOn fun p hp => (hreg i p hp).1
  have hGb : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (G i) p) := by
    intro i p hp
    show Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i ∘ Φ i) p)
    rw [mfderiv_comp p (((H.contMDiffOn i).contMDiffAt
      (hS.mem_nhds (hreg i p hp).1)).mdifferentiableAt (by simp))
      ((hΦs i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (H.bijective_mfderiv i _ (hreg i p hp).1).comp (hreg i p hp).2
  have hG0 : ∀ i (x : ℂ), G i (x, 0) = h i (x, 0) := fun i x => by simp [hG, hΦ0]
  set sign : (ι × ℂ) × (ι × ℂ) → Bool := fun z => if hz : z ∈ P then sgn ⟨z, hz⟩ else true
  have hswap0 : ∀ z ∈ P, ∀ᶠ q : ℂ × ℂ in 𝓝 0, G z.1.1 (z.1.2 + q.1, q.2) =
      G z.2.1 (z.2.2 + sheetFlip (sign z) q.2, sheetFlip (sign z) q.1) := fun z hz => by
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hρ] with q hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
    simp only [sign, dif_pos hz, ← hsgn ⟨z, hz⟩]
    exact hswap ⟨z, hz⟩ _ _ hq.1 hq.2
  have hdouble : ∀ i j, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      G i (x, 0) = G j (y, 0) → (i = j ∧ x = y) ∨
        ∃ z ∈ P, (z.1 = (i, x) ∧ z.2 = (j, y)) ∨ (z.1 = (j, y) ∧ z.2 = (i, x)) := by
    intro i j x hx y hy he
    rw [hG0, hG0] at he
    by_cases hsame : (i, x) = (j, y)
    · exact Or.inl (Prod.ext_iff.1 hsame)
    rcases hPall ((i, x), (j, y))
      ⟨hsame, mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy, he⟩ with hz | hz
    · exact Or.inr ⟨_, hz, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨_, hz, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨D, hrad, hfun, hpairs, hsign⟩ := exists_plumbedDiscs_of_core (J := J) G hη P sign hGs hGb
    (fun i p hp => H.mem_interior i _ (hreg i p hp).1)
    (fun z hz => ⟨H.norm_lt z (hPc z hz).1, H.norm_lt _ (IsTransverseFamily.swap_mem (hPc z hz).1)⟩)
    hinj hswap0 hdouble
  refine ⟨D, hrad.trans hηr, fun i x => by rw [hfun, hG0], ⟨r₁, hr₁, fun i x v hx => ?_⟩,
    fun i x v hx => ?_, fun z hz => ⟨hpairs.symm ▸ hP₀P hz, ?_⟩,
    fun z hz => (hPc z (hpairs ▸ hz)).1, fun z hz => hpairs.symm ▸ hPall z hz⟩
  · rw [hfun]
    show h i (Φ i (x, v)) = h i (x, v)
    rw [hΦid i (x, v) hx]
  · rw [hfun]
    show h i (Φ i (x, v)) = h i (x, v)
    congr 1
    by_cases hnear : ∃ s : {s : P × Bool // (e s).1 = i}, dist x (e s.1).2 < 2 * r'
    · obtain ⟨s, hs⟩ := hnear
      obtain ⟨⟨⟨z, hz⟩, b⟩, hsi⟩ := s
      rw [hΦnear i ⟨(⟨z, hz⟩, b), hsi⟩ (x, v) hs]
      by_cases hzP : z ∈ P₀
      · cases b <;> simp [hΨdef, hΨ₀ ⟨z, hz⟩ hzP]
      · have hn : (z.2, z.1) ∉ P₀ := fun h' => (hPc z hz).2 (hP₀P h')
        have hfar : r' ≤ dist x (e (⟨z, hz⟩, b)).2 := hr'ε.trans <| by
          cases b
          · exact hx _ (IsTransverseFamily.swap_mem (hPc z hz).1) hn (by simpa using hzP) hsi
          · exact hx _ (hPc z hz).1 hzP hn hsi
        have h1 : r' ≤ ‖((x, v) - ((e (⟨z, hz⟩, b)).2, (0 : ℂ))).1‖ := by
          simpa [dist_eq_norm] using hfar
        cases b
        · simp only [hΨdef, Bool.false_eq_true, ↓reduceIte, (hid ⟨z, hz⟩ _ h1).2]
          simp
        · simp only [hΨdef, ↓reduceIte, (hid ⟨z, hz⟩ _ h1).1]
          simp
    · simp only [not_exists, not_lt] at hnear
      exact hΦout i (x, v) fun s => by linarith [hnear s]
  · rw [hsign]
    show sign z = s₀ z
    simp only [sign, dif_pos (hP₀P hz)]
    exact hsgn₀ ⟨z, hP₀P hz⟩ hz

/-- **The plumbing normal form.** A transverse family of thickened discs becomes a family of
plumbed discs with the same discs, the thickenings being unchanged near the boundary circles;
every double point is plumbed. -/
theorem exists_plumbedDiscs (H : IsTransverseFamily J h r₀) :
    ∃ D : PlumbedDiscs J M ι, D.radius ≤ r₀ ∧
      (∀ i (x : ℂ), D.toFun i (x, 0) = h i (x, 0)) ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ → D.toFun i (x, v) = h i (x, v)) ∧
      (∀ z ∈ D.pairs, z ∈ coincidences h) ∧
      ∀ z ∈ coincidences h, z ∈ D.pairs ∨ (z.2, z.1) ∈ D.pairs := by
  obtain ⟨D, h1, h2, h3, -, -, h4, h5⟩ := exists_plumbedDiscs_rel H ∅ (fun _ => true) (by simp)
    one_pos (by simp) one_pos
  exact ⟨D, h1, h2, h3, h4, h5⟩

end DiscEmbedding.Plumbing
