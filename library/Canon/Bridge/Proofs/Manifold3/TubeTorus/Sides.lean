/-
A bicollared torus in the open solid torus around the core, read in the product of the torus and
the line.
-/
import Canon.Lemmas.Manifold3.SeparatingTorus.Degree
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition

/-!
# A torus around the core of the open solid torus

In polar coordinates the open solid torus without its core is the product of the torus and the
line. A bicollared torus bounding a compact connected set with the core inside separates the two
ends there, so its projection to the torus is a homotopy equivalence.

## Main results

* `Manifold3.TubeTorus.exists_thin_collar`
* `Manifold3.TubeTorus.exists_homotopy_inverse_projection`
-/

noncomputable section

open Set Metric Topology Function Filter Canon

namespace Manifold3.TubeTorus

open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

/-- A bicollar can be thinned into an open set that holds its middle, keeping the sides. -/
theorem exists_thin_collar {N : Type*} [TopologicalSpace N] {e : Torus × ℝ → N}
    (he : IsOpenEmbedding e) {O : Set N} (hO : IsOpen O) (h0 : ∀ x, e (x, 0) ∈ O) :
    ∃ e₁ : Torus × ℝ → N, IsOpenEmbedding e₁ ∧ range e₁ ⊆ O ∧ (∀ x, e₁ (x, 0) = e (x, 0)) ∧
      ∀ x t, ∃ s, e₁ (x, t) = e (x, s) ∧ (0 ≤ s ↔ 0 ≤ t) := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
    (isCompact_singleton (x := (0 : ℝ))) (hO.preimage he.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
      exact h0 x)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  let g : ℝ → ℝ := fun t => δ * (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hg : IsOpenEmbedding g := (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hg0 : g 0 = 0 := by simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  have hgm : StrictMono g := fun a b hab =>
    mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab :) hδ
  refine ⟨e ∘ Prod.map id g, he.comp (IsOpenEmbedding.id.prodMap hg), ?_,
    fun x => congrArg (fun t => e (x, t)) hg0,
    fun x t => ⟨g t, rfl, by simpa only [hg0] using hgm.le_iff_le (a := 0) (b := t)⟩⟩
  rintro _ ⟨⟨x, t⟩, rfl⟩
  refine huv ⟨hu (mem_univ x), hδv ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  show |δ * (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)| < δ
  rw [abs_mul, abs_of_pos hδ]
  exact mul_lt_of_lt_one_right hδ (abs_lt.2 (orderIsoIooNegOneOne ℝ t).2)

/-- The angles and the logarithm of the radius of a point off the core. -/
def polar (p : Circle × ℂ) : Torus × ℝ := ((p.1, direction p.2), Real.log ‖p.2‖)

/-- The point with given angles and logarithm of the radius. -/
def unpolar (x : Torus × ℝ) : Circle × ℂ := (x.1.1, Real.exp x.2 • (x.1.2 : ℂ))

theorem unpolar_snd_ne_zero (x : Torus × ℝ) : (unpolar x).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (Circle.coe_ne_zero _)

theorem norm_unpolar_snd (x : Torus × ℝ) : ‖(unpolar x).2‖ = Real.exp x.2 := by
  simp [unpolar, Circle.norm_coe]

theorem unpolar_polar {p : Circle × ℂ} (hp : p.2 ≠ 0) : unpolar (polar p) = p := by
  refine Prod.ext rfl ?_
  show Real.exp (Real.log ‖p.2‖) • (direction p.2 : ℂ) = p.2
  rw [Real.exp_log (norm_pos_iff.2 hp), coe_direction hp, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

theorem polar_unpolar (x : Torus × ℝ) : polar (unpolar x) = x := by
  refine Prod.ext (Prod.ext rfl (Circle.ext ?_)) ?_
  · show (direction (unpolar x).2 : ℂ) = x.1.2
    rw [coe_direction (unpolar_snd_ne_zero x), norm_unpolar_snd]
    show (Real.exp x.2)⁻¹ • (Real.exp x.2 • (x.1.2 : ℂ)) = x.1.2
    rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  · show Real.log ‖(unpolar x).2‖ = x.2
    rw [norm_unpolar_snd, Real.log_exp]

theorem continuousOn_polar : ContinuousOn polar {p | p.2 ≠ 0} := by
  refine (continuousOn_fst.prodMk (contMDiffOn_direction.continuousOn.comp continuousOn_snd
    fun p hp => hp)).prodMk ?_
  exact (continuous_norm.comp continuous_snd).continuousOn.log fun p hp => norm_ne_zero_iff.2 hp

theorem continuous_unpolar : Continuous unpolar := by unfold unpolar; fun_prop

theorem isOpenEmbedding_unpolar : IsOpenEmbedding unpolar :=
  OpenPartialHomeomorph.isOpenEmbedding
    { toFun := unpolar
      invFun := polar
      source := univ
      target := {p | p.2 ≠ 0}
      map_source' := fun x _ => unpolar_snd_ne_zero x
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => polar_unpolar x
      right_inv' := fun _ hp => unpolar_polar hp
      open_source := isOpen_univ
      open_target := isOpen_ne.preimage continuous_snd
      continuousOn_toFun := continuous_unpolar.continuousOn
      continuousOn_invFun := continuousOn_polar } rfl

theorem range_unpolar : range unpolar = {p | p.2 ≠ 0} :=
  Subset.antisymm (range_subset_iff.2 unpolar_snd_ne_zero) fun p hp => ⟨polar p, unpolar_polar hp⟩

/-- An open connected set stays so when read in polar coordinates, off the core. -/
theorem isPreconnected_preimage_unpolar {s : Set (Circle × ℂ)} (hs : IsPreconnected s)
    (h0 : ∀ p ∈ s, p.2 ≠ 0) : IsPreconnected (unpolar ⁻¹' s) := by
  rwa [← isOpenEmbedding_unpolar.isInducing.isPreconnected_image,
    image_preimage_eq_of_subset (by rw [range_unpolar]; exact h0)]

theorem locallyConnectedSpace_circle_prod : LocallyConnectedSpace (Circle × ℂ) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  inferInstance

variable {e : Torus × ℝ → Circle × ℂ} {V : Set (Circle × ℂ)}

/-- The positive half of the collar is inside, the negative half outside. -/
theorem collar_mem (he : IsOpenEmbedding e) (_hV : IsClosed V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) (y : Torus) (t : ℝ) :
    (0 < t → e (y, t) ∈ interior V) ∧ (t < 0 → e (y, t) ∈ Vᶜ) ∧ e (y, 0) ∉ interior V := by
  refine ⟨fun ht => ?_, fun ht h => ((hside (y, t)).1 h).not_gt ht, fun h => ?_⟩
  · by_contra h
    have hm : e (y, t) ∈ frontier V := ⟨subset_closure ((hside (y, t)).2 ht.le), h⟩
    obtain ⟨z, hz⟩ := hfr.subset hm
    exact ht.ne (congrArg Prod.snd (he.injective hz))
  · exact (hfr.superset ⟨y, rfl⟩ : e (y, 0) ∈ frontier V).2 h

/-- The inside of the torus without the core is connected. -/
theorem isPreconnected_interior_diff_core (he : IsOpenEmbedding e) (h0 : ∀ p, (e p).2 ≠ 0)
    (hV : IsCompact V) (hVc : IsPreconnected V) (hcore : univ ×ˢ {0} ⊆ interior V)
    (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => e (x, 0)) :
    IsPreconnected (interior V ∩ {p | p.2 ≠ 0}) := by
  have := locallyConnectedSpace_circle_prod
  set D := interior V ∩ {p : Circle × ℂ | p.2 ≠ 0} with hD
  have hDo : IsOpen D := isOpen_interior.inter (isOpen_ne.preimage continuous_snd)
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) isOpen_interior hcore
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set P : Set (Circle × ℂ) := e '' (univ ×ˢ Ioi 0)
  set Q : Set (Circle × ℂ) := unpolar '' (univ ×ˢ Iio (Real.log δ))
  have hP : IsPreconnected P :=
    (isPreconnected_univ.prod isPreconnected_Ioi).image _ he.continuous.continuousOn
  have hQ : IsPreconnected Q :=
    (isPreconnected_univ.prod isPreconnected_Iio).image _ continuous_unpolar.continuousOn
  have hPD : P ⊆ D := by
    rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(collar_mem he hV.isClosed hside hfr y t).1 ht, h0 _⟩
  have htube : ∀ p : Circle × ℂ, ‖p.2‖ < δ → p ∈ interior V := fun p hp =>
    huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2 hp)⟩
  have hQD : Q ⊆ D := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    refine ⟨htube _ ?_, unpolar_snd_ne_zero x⟩
    rw [norm_unpolar_snd]
    exact (Real.exp_lt_exp.2 hx).trans_eq (Real.exp_log hδ)
  have hQmem : ∀ p : Circle × ℂ, ‖p.2‖ < δ → p.2 ≠ 0 → p ∈ Q := fun p hp hp0 =>
    ⟨polar p, ⟨mem_univ _, Real.log_lt_log (norm_pos_iff.2 hp0) hp⟩, unpolar_polar hp0⟩
  have hedge : ∀ p ∈ range e, p ∈ V → p ∈ D → p ∈ P := by
    rintro _ ⟨⟨y, t⟩, rfl⟩ hV' hD'
    refine ⟨(y, t), ⟨mem_univ _, ((hside (y, t)).1 hV').lt_of_ne fun h => ?_⟩, rfl⟩
    obtain rfl : 0 = t := h
    exact (collar_mem he hV.isClosed hside hfr y 0).2.2 hD'.1
  -- each component meets the collar or the small tube
  have hmeet : ∀ x ∈ D, (connectedComponentIn D x ∩ P).Nonempty ∨
      (connectedComponentIn D x ∩ Q).Nonempty := by
    intro x hx
    by_contra h
    simp only [not_or, not_nonempty_iff_eq_empty] at h
    set K := connectedComponentIn D x
    have hKD : K ⊆ D := connectedComponentIn_subset _ _
    have hcl : IsClosed K := by
      refine closure_eq_iff_isClosed.1 (Subset.antisymm (fun y hy => ?_) subset_closure)
      have hyV : y ∈ V :=
        closure_minimal (hKD.trans (inter_subset_left.trans interior_subset)) hV.isClosed hy
      have hy0 : y.2 ≠ 0 := fun h0' => by
        obtain ⟨k, hk1, hk⟩ := mem_closure_iff.1 hy {p | ‖p.2‖ < δ}
          (isOpen_lt (by fun_prop) continuous_const) (by simpa [h0'] using hδ)
        exact h.2.subset ⟨hk, hQmem k hk1 (hKD hk).2⟩
      have hyi : y ∈ interior V := by
        by_contra hi
        obtain ⟨z, hz⟩ := hfr.subset (show y ∈ frontier V from ⟨subset_closure hyV, hi⟩)
        obtain ⟨k, hk1, hk⟩ := mem_closure_iff.1 hy (range e) he.isOpen_range ⟨_, hz⟩
        exact h.1.subset ⟨hk, hedge k hk1 (interior_subset (hKD hk).1) (hKD hk)⟩
      obtain ⟨k, hk1, hk⟩ := mem_closure_iff.1 hy _ hDo.connectedComponentIn
        (mem_connectedComponentIn (show y ∈ D from ⟨hyi, hy0⟩))
      rw [show K = connectedComponentIn D y from
        (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hk1).symm]
      exact mem_connectedComponentIn ⟨hyi, hy0⟩
    have hu := (IsClopen.eq_univ ⟨hcl, hDo.connectedComponentIn⟩
      ⟨x, mem_connectedComponentIn hx⟩).superset (mem_univ ((1 : Circle), (0 : ℂ)))
    exact (hKD hu).2 rfl
  have y₀ : Torus := 1
  set p₀ := e (y₀, 1)
  have hp₀ : p₀ ∈ P := ⟨(y₀, 1), ⟨mem_univ _, show (0 : ℝ) < 1 from one_pos⟩, rfl⟩
  set KP := connectedComponentIn D p₀
  have hPK : P ⊆ KP := hP.subset_connectedComponentIn hp₀ hPD
  set q₀ := unpolar (y₀, Real.log δ - 1)
  have hq₀ : q₀ ∈ Q := ⟨(y₀, Real.log δ - 1), ⟨mem_univ _, show Real.log δ - 1 < Real.log δ by linarith⟩, rfl⟩
  set KQ := connectedComponentIn D q₀
  have hQK : Q ⊆ KQ := hQ.subset_connectedComponentIn hq₀ hQD
  have hcomp : ∀ x ∈ D, x ∈ KP ∨ x ∈ KQ := fun x hx => by
    rcases hmeet x hx with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
    · refine Or.inl ?_
      rw [show KP = connectedComponentIn D x from
        (connectedComponentIn_eq (hPK hk')).trans (connectedComponentIn_eq hk).symm]
      exact mem_connectedComponentIn hx
    · refine Or.inr ?_
      rw [show KQ = connectedComponentIn D x from
        (connectedComponentIn_eq (hQK hk')).trans (connectedComponentIn_eq hk).symm]
      exact mem_connectedComponentIn hx
  suffices heq : KP = KQ by
    have : KP = D := Subset.antisymm (connectedComponentIn_subset _ _) fun x hx =>
      (hcomp x hx).elim id fun h => heq.symm ▸ h
    rw [← this]
    exact isPreconnected_connectedComponentIn
  by_contra hne
  have hdisj : ∀ z, z ∈ KP → z ∉ KQ := fun z hz hz' =>
    hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  obtain ⟨z, hzV, ⟨hz1, hz2⟩⟩ := hVc (KP ∪ range e) (KQ ∪ {p | ‖p.2‖ < δ})
    (hDo.connectedComponentIn.union he.isOpen_range)
    (hDo.connectedComponentIn.union (isOpen_lt (by fun_prop) continuous_const))
    (fun x hxV => by
      by_cases hi : x ∈ interior V
      · by_cases hx0 : x.2 = 0
        · exact Or.inr (Or.inr (by simpa [hx0] using hδ))
        · exact (hcomp x ⟨hi, hx0⟩).imp Or.inl Or.inl
      · obtain ⟨w, hw⟩ := hfr.subset (show x ∈ frontier V from ⟨subset_closure hxV, hi⟩)
        exact Or.inl (Or.inr ⟨_, hw⟩))
    ⟨p₀, interior_subset (hPD hp₀).1, Or.inl (hPK hp₀)⟩
    ⟨q₀, interior_subset (hQD hq₀).1, Or.inl (hQK hq₀)⟩
  have hzP : z ∈ D → z ∈ KP := fun hzD => hz1.elim id fun h => hPK (hedge z h hzV hzD)
  rcases hz2 with h | h
  · exact hdisj z (hzP (connectedComponentIn_subset _ _ h)) h
  · rcases eq_or_ne z.2 0 with h' | h'
    · rcases hz1 with h'' | ⟨w, rfl⟩
      · exact (connectedComponentIn_subset _ _ h'').2 h'
      · exact h0 w h'
    · exact hdisj z (hzP ⟨htube z h, h'⟩) (hQK (hQmem z h h'))

/-- The outside of the torus is connected. -/
theorem isPreconnected_compl (he : IsOpenEmbedding e) (hV : IsCompact V)
    (hcore : univ ×ˢ {0} ⊆ interior V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) : IsPreconnected Vᶜ := by
  have := locallyConnectedSpace_circle_prod
  set P : Set (Circle × ℂ) := e '' (univ ×ˢ Iio 0)
  have hP : IsPreconnected P :=
    (isPreconnected_univ.prod isPreconnected_Iio).image _ he.continuous.continuousOn
  have hPV : P ⊆ Vᶜ := by
    rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    exact (collar_mem he hV.isClosed hside hfr y t).2.1 ht
  have hp₀ : e (1, -1) ∈ P := ⟨(1, -1), ⟨mem_univ _, show (-1 : ℝ) < 0 from neg_one_lt_zero⟩, rfl⟩
  set KP := connectedComponentIn Vᶜ (e (1, -1))
  have hPK : P ⊆ KP := hP.subset_connectedComponentIn hp₀ hPV
  suffices Vᶜ ⊆ KP by
    rw [subset_antisymm this (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  intro x hx
  set K := connectedComponentIn Vᶜ x
  have hKV : K ⊆ Vᶜ := connectedComponentIn_subset _ _
  suffices (K ∩ P).Nonempty by
    obtain ⟨k, hk, hk'⟩ := this
    rw [show KP = K from (connectedComponentIn_eq (hPK hk')).trans
      (connectedComponentIn_eq hk).symm]
    exact mem_connectedComponentIn hx
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed K := by
    refine closure_eq_iff_isClosed.1 (Subset.antisymm (fun y hy => ?_) subset_closure)
    by_cases hyV : y ∈ V
    · exfalso
      have hyi : y ∉ interior V := fun hi => by
        obtain ⟨k, hk1, hk⟩ := mem_closure_iff.1 hy _ isOpen_interior hi
        exact hKV hk (interior_subset hk1)
      obtain ⟨w, hw⟩ := hfr.subset (show y ∈ frontier V from ⟨subset_closure hyV, hyi⟩)
      obtain ⟨_, ⟨⟨y', t⟩, rfl⟩, hk⟩ := mem_closure_iff.1 hy (range e) he.isOpen_range ⟨_, hw⟩
      exact h.subset ⟨hk, (y', t), ⟨mem_univ _,
        show t < 0 from not_le.1 fun ht => hKV hk ((hside (y', t)).2 ht)⟩, rfl⟩
    · obtain ⟨k, hk1, hk⟩ := mem_closure_iff.1 hy _ hV.isClosed.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hyV)
      rw [show K = connectedComponentIn Vᶜ y from
        (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hk1).symm]
      exact mem_connectedComponentIn hyV
  have hu := (IsClopen.eq_univ ⟨hcl, hV.isClosed.isOpen_compl.connectedComponentIn⟩
    ⟨x, mem_connectedComponentIn hx⟩).superset (mem_univ ((1 : Circle), (0 : ℂ)))
  exact hKV hu (interior_subset (hcore ⟨mem_univ _, rfl⟩))

/-- The projection of a torus around the core to the torus of angles is a homotopy equivalence,
with an inverse that takes the second circle to a curve with coprime exponents. -/
theorem exists_homotopy_inverse_projection (he : IsOpenEmbedding e) (h0 : ∀ p, (e p).2 ≠ 0)
    (hV : IsCompact V) (hVc : IsPreconnected V) (hcore : univ ×ˢ {0} ⊆ interior V)
    (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => e (x, 0))
    (g : C(Torus, Torus)) (hg : ∀ y, g y = (polar (e (y, 0))).1) :
    ∃ h : C(Torus, Torus),
      (∃ p q : ℤ, IsCoprime p q ∧ ∀ z : Circle, h (1, z) = torusCurve p q z) ∧
      (h.comp g).Homotopic (ContinuousMap.id _) ∧ (g.comp h).Homotopic (ContinuousMap.id _) := by
  let e' : Torus × ℝ → Torus × ℝ := polar ∘ e
  have hue : unpolar ∘ e' = e := funext fun p => unpolar_polar (h0 p)
  have he' : IsOpenEmbedding e' :=
    (IsOpenEmbedding.of_comp_iff e' isOpenEmbedding_unpolar).1 (hue.symm ▸ he)
  have heq : ∀ p, unpolar (e' p) = e p := congrFun hue
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) isOpen_interior hcore
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  obtain ⟨C, hC⟩ := (hV.image (continuous_norm.comp continuous_snd)).bddAbove
  set R := max (-Real.log δ) (Real.log (max C 1))
  have hlow : ∀ x : Torus × ℝ, x.2 < -R → unpolar x ∈ interior V := fun x hx =>
    huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2 (by
      rw [norm_unpolar_snd, ← Real.exp_log hδ]
      exact Real.exp_lt_exp.2 (hx.trans_le (neg_le.1 (le_max_left _ _)))))⟩
  have hhigh : ∀ x : Torus × ℝ, R < x.2 → unpolar x ∈ Vᶜ := fun x hx h => by
    have h1 := hC ⟨_, h, rfl⟩
    simp only [Function.comp_apply, norm_unpolar_snd] at h1
    have h2 : Real.exp (Real.log (max C 1)) < Real.exp x.2 :=
      Real.exp_lt_exp.2 ((le_max_right _ _).trans_lt hx)
    rw [Real.exp_log (lt_max_of_lt_right one_pos)] at h2
    linarith [le_max_left C 1]
  obtain ⟨h, ⟨p, q, hpq, hz⟩, h₁, h₂⟩ := SeparatingTorus.exists_homotopy_inverse he'
    (A := unpolar ⁻¹' interior V) (B := unpolar ⁻¹' Vᶜ)
    (isOpen_interior.preimage continuous_unpolar)
    (hV.isClosed.isOpen_compl.preimage continuous_unpolar)
    (by
      convert isPreconnected_preimage_unpolar
        (isPreconnected_interior_diff_core he h0 hV hVc hcore hside hfr) (fun p hp => hp.2) using 1
      exact Set.ext fun x => ⟨fun h => ⟨h, unpolar_snd_ne_zero x⟩, fun h => h.1⟩)
    (isPreconnected_preimage_unpolar (isPreconnected_compl he hV hcore hside hfr)
      fun p hp h => hp (interior_subset (hcore ⟨mem_univ _, h⟩)))
    ((disjoint_compl_right.mono_left interior_subset).preimage _)
    (fun y t ht => by
      rw [mem_preimage, heq]; exact (collar_mem he hV.isClosed hside hfr y t).1 ht)
    (fun y t ht => by
      rw [mem_preimage, heq]; exact (collar_mem he hV.isClosed hside hfr y t).2.1 ht)
    (fun y => by rw [mem_preimage, heq]; exact (collar_mem he hV.isClosed hside hfr y 0).2.2)
    (R := R) hlow hhigh g hg
  exact ⟨h, ⟨p, q, hpq, fun z => hz z⟩, h₁, h₂⟩

end Manifold3.TubeTorus
