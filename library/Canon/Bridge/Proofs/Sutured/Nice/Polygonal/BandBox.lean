/-
Boxes read off a band.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerBox
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides

/-!
# Boxes read off a band

An oriented band can be taken inside any neighbourhood of its core, and read backwards it gives a
positive chart at each point of the core, with either side upward.  At a point of the core in the
closure of a component cut along it the side upward can be chosen in the component.

## Main results

* `Sutured.Nice.exists_orientedBand_subset`, `Sutured.Nice.exists_bandBox`.
* `Sutured.Nice.exists_componentBox`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open scoped Manifold ContDiff

namespace Sutured.Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- An oriented band after a change of heights with positive derivative is oriented. -/
theorem isOrientedBand_comp {e : ℝ × ℝ → S} (he : IsOrientedBand o e) {g g' : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hd : ∀ x, HasDerivAt g (g' x) x) (hpos : ∀ x, 0 < g' x) :
    IsOrientedBand o fun q : ℝ × ℝ => e (q.1, g q.2) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, g q.2)
  have hAs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ A :=
    (contDiff_fst.prodMk (hg.comp contDiff_snd)).contMDiff
  have hAd : ∀ q, HasFDerivAt A
      (((ContinuousLinearMap.id ℝ ℝ).prodMap (g' q.2 • ContinuousLinearMap.id ℝ ℝ))) q := fun q =>
    (hasFDerivAt_fst.prodMk ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)).congr_fderiv
      (by ext <;> simp [mul_comm])
  have hp : ∀ q, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace pairOrientation) o
      (e ∘ A) q := fun q => by
    refine PreservesOrientationAt.comp (he.2 (A q)) ?_
      (he.1.contMDiff.mdifferentiableAt (by simp)) (hAs.mdifferentiableAt (by simp))
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, (hAd q).fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    show 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (g' q.2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
    simpa using hpos q.2
  have hmono : StrictMono g := strictMono_of_hasDerivAt_pos hd hpos
  refine ⟨⟨he.1.contMDiff.comp hAs, fun x s => he.1.periodic x (g s), fun p q h => ?_,
    fun q => (hp q).bijective⟩, hp⟩
  obtain ⟨h2, n, hn⟩ := he.1.injective_mod _ _ h
  exact ⟨hmono.injective h2, n, hn⟩

variable (o) in
/-- A simple closed curve has an oriented band inside each of its neighbourhoods. -/
theorem exists_orientedBand_subset [T2Space S] (γ : SimpleClosedCurve (𝓡 2) S) {U : Set S}
    (hU : IsOpen U) (h : γ.range ⊆ U) :
    ∃ e, IsOrientedBand o e ∧ (∀ t, e (t, (0 : ℝ)) = γ t) ∧ range e ⊆ U := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, hpos⟩ := γ.exists_band o pairOrientation
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage he.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩
      exact h ⟨t, (hcore t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨_, isOrientedBand_comp ⟨he, hpos⟩ (g := fun s => ε / 2 * Real.arctan s)
    (contDiff_const.mul Real.contDiff_arctan) (fun x => (Real.hasDerivAt_arctan x).const_mul _)
    (fun x => by positivity), fun t => by simp [hcore], ?_⟩
  rintro _ ⟨⟨t, s⟩, rfl⟩
  show e (t, _) ∈ U
  have hint := he.apply_add_int (Int.fract t) (ε / 2 * Real.arctan s) ⌊t⌋
  rw [Int.fract_add_floor] at hint
  rw [hint]
  refine huv ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hball ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
  have h3 : |Real.arctan s| < 2 := abs_lt.2
    ⟨by linarith [Real.pi_le_four, Real.neg_pi_div_two_lt_arctan s],
      by linarith [Real.pi_le_four, Real.arctan_lt_pi_div_two s]⟩
  nlinarith

/-- A band read backwards about a point of its core, either side upward. -/
theorem exists_bandBox [T2Space S] {e : ℝ × ℝ → S} (he : IsOrientedBand o e) (t : ℝ) (v : Bool)
    {U : Set S} (hU : IsOpen U) (htU : e (t, 0) ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))), 0 < ε ∧ ε ≤ δ ∧
      IsPositiveChart o c ∧ c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧ c.source ⊆ U ∧
      (∀ z ∈ c.source, z ∈ (range fun t => e (t, (0 : ℝ))) ↔ c z 1 = 0) ∧
      ∀ w ∈ c.target, c.symm w = e (t + sgn v * w 0, sgn v * w 1) := by
  -- the core and a parallel of it are a system without crossings
  set e' : ℝ × ℝ → S := fun q => e (q.1, q.2 + 1)
  have he' : IsOrientedBand o e' := isOrientedBand_comp he (g := fun s => s + 1)
    (contDiff_id.add contDiff_const) (fun x => (hasDerivAt_id x).add_const 1) fun _ => one_pos
  let H : CurveSystem S 1 0 :=
    ⟨fun _ => range fun t => e (t, (0 : ℝ)), fun _ => range fun t => e' (t, (0 : ℝ)), Fin.elim0⟩
  have hcr : H.crossings = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨-, a, ha⟩ := mem_iUnion.1 hz.1
    obtain ⟨-, b, hb⟩ := mem_iUnion.1 hz.2
    have h := (he.1.injective_mod _ _ (ha.trans hb.symm)).1
    norm_num at h
  let G : H.CurveFrame o :=
    { isTransverse := fun p hp => absurd hp (hcr ▸ notMem_empty p)
      band := fun a _ => bif a then e else e'
      isOrientedBand := fun a _ => by cases a; exacts [he', he]
      range_core := fun a _ => by cases a <;> rfl
      disjoint := fun a i j hij => absurd (Subsingleton.elim i j) hij }
  have hu : t ∉ G.times true (0 : Fin 1) := fun h => by
    have h' : G.core true (0 : Fin 1) t ∈ H.crossings := h
    rw [hcr] at h'
    exact h'
  obtain ⟨R, hR⟩ := G.exists_sideMem hu v
  obtain ⟨ε, c, hε, hεδ, hcp, hct, hcU, hcc, hcs, -⟩ := G.exists_boxChart hu hR hU htU hδ
  refine ⟨ε, c, hε, hεδ, hcp, hct, hcU, fun z hz => ?_, hcs⟩
  rw [← (hcc z hz).1]
  show _ ↔ z ∈ ⋃ _ : Fin 1, range fun t => e (t, (0 : ℝ))
  rw [iUnion_const]

/-- About a point of the core in the closure of a component off a set that near the point is the
core, a box with the component upward. -/
theorem exists_componentBox [T2Space S] {e : ℝ × ℝ → S} (he : IsOrientedBand o e) (t : ℝ)
    {B O : Set S} {a : S}
    (hnear : ∀ᶠ z in 𝓝 (e (t, 0)),
      (z ∈ B ↔ z ∈ (range fun t => e (t, (0 : ℝ)))) ∧ (z ∈ O ↔ z ∉ B))
    (hcl : e (t, 0) ∈ closure (connectedComponentIn O a)) {U : Set S} (hU : IsOpen U)
    (htU : e (t, 0) ∈ U) :
    ∃ (ε : ℝ) (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))), 0 < ε ∧
      IsPositiveChart o c ∧ c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧ c.source ⊆ U ∧
      (∀ z ∈ c.source, z ∈ B ↔ c z 1 = 0) ∧ c.symm 0 = e (t, 0) ∧
      ∀ z ∈ c.source, 0 < c z 1 → z ∈ connectedComponentIn O a := by
  set C := connectedComponentIn O a
  have hec := he.1.contMDiff.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hec.continuousAt.preimage_mem_nhds hnear)
  set P := ball (t, (0 : ℝ)) δ
  have hopen : IsOpen (e '' P) := he.1.isLocalDiffeomorph.isOpenMap _ isOpen_ball
  have htP : e (t, 0) ∈ e '' P := mem_image_of_mem e (mem_ball_self hδ)
  obtain ⟨_, ⟨q, hq, rfl⟩, hqC⟩ := mem_closure_iff.1 hcl _ hopen htP
  have hmem : ∀ p ∈ P, (e p ∈ O ↔ p.2 ≠ 0) := fun p hp => by
    rw [(hball hp).2, (hball hp).1, not_iff_not]
    exact ⟨fun ⟨x, hx⟩ => ((he.1.injective_mod (x, 0) p hx).1).symm,
      fun h => ⟨p.1, congrArg e (Prod.ext rfl h.symm)⟩⟩
  obtain ⟨v, hv⟩ := exists_sgn_mul_pos ((hmem q hq).1 (connectedComponentIn_subset _ _ hqC))
  set T := P ∩ {p | 0 < sgn v * p.2}
  have hTC : e '' T ⊆ C := by
    show e '' T ⊆ connectedComponentIn O a
    rw [connectedComponentIn_eq hqC]
    refine IsPreconnected.subset_connectedComponentIn ?_ (mem_image_of_mem e ⟨hq, hv⟩) ?_
    · exact ((convex_ball _ δ).inter (convex_halfSpace_gt (f := fun p : ℝ × ℝ => sgn v * p.2)
        ⟨fun p p' => mul_add _ _ _, fun r p => mul_left_comm _ _ _⟩ 0)).isPreconnected.image _
        hec.continuousOn
    · rintro _ ⟨p, hp, rfl⟩
      exact (hmem p hp.1).2 fun h => by
        have hp2 : 0 < sgn v * p.2 := hp.2
        rw [h, mul_zero] at hp2
        exact lt_irrefl _ hp2
  obtain ⟨ε, c, hε, -, hcp, hct, hcU, hcc, hcs⟩ :=
    exists_bandBox he t v (hU.inter hopen) ⟨htU, htP⟩ one_pos
  refine ⟨ε, c, hε, hcp, hct, hcU.trans inter_subset_left, fun z hz => ?_, ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨-, p, hp, rfl⟩ := hcU hz
    exact (hball hp).1.trans (hcc _ hz)
  · rw [hcs 0 (by rw [hct]; simp [hε])]
    simp
  · obtain ⟨-, p, hp, hpz⟩ := hcU hz
    have h := hcs (c z) (c.map_source hz)
    rw [c.left_inv hz] at h
    refine hpz ▸ hTC (mem_image_of_mem e ⟨hp, ?_⟩)
    show 0 < sgn v * p.2
    rw [(he.1.injective_mod _ _ (hpz.trans h)).1, ← mul_assoc, sgn_mul_self, one_mul]
    exact hz1

end Sutured.Nice
