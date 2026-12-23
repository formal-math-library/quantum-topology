/-
The crossing of straight bands with the middle discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalCircles.CollarBlend
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalCircles.Setting
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam.Strips
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NullCircles
import Canon.Other.Proofs.Lemmas.Topology.Plane.EmbeddingExtension

/-!
# The crossing of straight bands with the discs

In the interior the middle discs and bands straight against them cross in the circles of their
meetings, off the arcs: about each circle an annulus of the disc times the height is the tube, the
heights are the band of the discs and the bicollar of the bands is made to agree with the annuli.

## Main results

* `SkeinStructure.Guts.exists_circle_annulus`: an annulus about a simple closed curve of the plane.
* `SkeinStructure.Guts.exists_circle_annuli`: separated annuli about the circles in a disc.
* `SkeinStructure.Guts.DiscSystem.exists_interior_discs`: the middle discs in the interior.
* `SkeinStructure.Guts.exists_crossing`: the crossing.
-/

open Set Metric Function Topology
open Canon (HasPlaneCharts)
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A simple closed curve of the plane has an annulus about it in a given neighbourhood. -/
theorem exists_circle_annulus (γ : C(Circle, ℂ)) (hγ : Injective γ) {W : Set ℂ} (hW : IsOpen W)
    (hγW : range γ ⊆ W) :
    ∃ κ : Circle × ℝ → ℂ, IsOpenEmbedding κ ∧ range κ ⊆ W ∧
      range (fun u => κ (u, 0)) = range γ := by
  let γ' : C(Circle, (univ : Set ℂ)) := ⟨fun u => ⟨γ u, trivial⟩, by fun_prop⟩
  have hY : HasPlaneCharts (univ : Set ℂ) := fun x =>
    ⟨(Homeomorph.Set.univ ℂ).toOpenPartialHomeomorph, mem_univ _⟩
  have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  obtain ⟨g, hg, hgs⟩ := exists_disc_of_circle hY γ' (fun u v h => hγ (congrArg Subtype.val h))
    ((id_nullhomotopic _).comp_left γ')
  obtain ⟨Ψ, hΨ, hΨg⟩ := Canon.exists_isOpenEmbedding_eqOn_closedBall
    (G := fun z => (g z : ℂ)) (continuous_subtype_val.comp_continuousOn hg.continuousOn)
    fun a ha b hb h => hg.injOn ha hb (Subtype.ext h)
  have hΨs : Ψ '' sphere 0 1 = range γ := by
    rw [image_congr fun z hz => hΨg (sphere_subset_closedBall hz), hgs]
    rfl
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (hW.preimage hΨ.continuous) fun z hz => hγW (hΨs.le (mem_image_of_mem Ψ hz))
  set δ' := min (δ / 2) (1 / 2)
  have hδ' : 0 < δ' := lt_min (by linarith) (by norm_num)
  let r : ℝ → ℝ := fun b => 1 + δ' * (b / (1 + |b|))
  have hb : ∀ b : ℝ, |b / (1 + |b|)| < 1 := fun b => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |b|), div_lt_one (by positivity)]
    linarith
  have hr : ∀ b, |r b - 1| < δ' := fun b => by
    simp only [r, add_sub_cancel_left, abs_mul, abs_of_pos hδ']
    exact mul_lt_of_lt_one_right hδ' (hb b)
  have hr0 : ∀ b, 0 < r b := fun b => by
    linarith [(abs_lt.1 (hr b)).1, min_le_right (δ / 2) (1 / 2 : ℝ)]
  have hrc : Continuous r := continuous_const.add (continuous_const.mul
    (continuous_id.div (continuous_const.add continuous_abs) fun b => by positivity))
  have hri : Injective r := fun b b' h => by
    have e : b / (1 + |b|) = b' / (1 + |b'|) :=
      mul_left_cancel₀ hδ'.ne' (add_left_cancel h)
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    rcases le_total 0 b with h1 | h1 <;> rcases le_total 0 b' with h2 | h2
    all_goals
      first
        | rw [abs_of_nonneg h1, abs_of_nonneg h2] at e; nlinarith
        | rw [abs_of_nonneg h1, abs_of_nonpos h2] at e; nlinarith
        | rw [abs_of_nonpos h1, abs_of_nonneg h2] at e; nlinarith
        | rw [abs_of_nonpos h1, abs_of_nonpos h2] at e; nlinarith
  let p : Circle × ℝ → ℂ := fun q => (r q.2 : ℂ) * (q.1 : ℂ)
  have hpn : ∀ q, ‖p q‖ = r q.2 := fun q => by
    simp only [p, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hr0 _)]
  have hpc : Continuous p := (Complex.continuous_ofReal.comp (hrc.comp continuous_snd)).mul
    (continuous_subtype_val.comp continuous_fst)
  have hpi : Injective p := fun q q' h => by
    have h2 : q.2 = q'.2 := hri (by rw [← hpn, ← hpn, h])
    refine Prod.ext (Circle.ext ?_) h2
    have h' : (r q.2 : ℂ) * (q.1 : ℂ) = (r q'.2 : ℂ) * (q'.1 : ℂ) := h
    rw [h2] at h'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr0 _).ne') h'
  have hpW : ∀ q, Ψ (p q) ∈ W := fun q => hδW (mem_thickening_iff.2
    ⟨q.1, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), by
      rw [dist_eq_norm, show p q - (q.1 : ℂ) = ((r q.2 - 1 : ℝ) : ℂ) * (q.1 : ℂ) by
        simp only [p]; push_cast; ring, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      linarith [hr q.2, min_le_left (δ / 2) (1 / 2 : ℝ)]⟩)
  have hcharts : HasPlaneCharts (Circle × ℝ) := fun q => by
    let e₀ : Circle × ℝ → ℂ := fun q => (Real.exp q.2 : ℂ) * (q.1 : ℂ)
    have hn : ∀ q, ‖e₀ q‖ = Real.exp q.2 := fun q => by
      simp [e₀, Circle.norm_coe]
    let f₀ : ({0}ᶜ : Set ℂ) → Circle × ℝ := fun w =>
      (⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
        simp [Submonoid.unitSphere, norm_ne_zero_iff.2 w.2]⟩, Real.log ‖(w : ℂ)‖)
    have hh : ∀ q, e₀ q ∈ ({0}ᶜ : Set ℂ) := fun q h => by
      have := hn q; rw [mem_singleton_iff.1 h, norm_zero] at this
      exact (Real.exp_pos _).ne this
    let Φ : Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
      { toFun := fun q => ⟨e₀ q, hh q⟩
        invFun := f₀
        left_inv := fun q => by
          refine Prod.ext (Circle.ext ?_) ?_
          · show e₀ q / (‖e₀ q‖ : ℂ) = q.1
            rw [hn]
            exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
          · show Real.log ‖e₀ q‖ = q.2
            rw [hn, Real.log_exp]
        right_inv := fun w => Subtype.ext (by
          show (Real.exp (Real.log ‖(w : ℂ)‖) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = w
          rw [Real.exp_log (norm_pos_iff.2 w.2), mul_comm,
            div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2))])
        continuous_toFun := by fun_prop
        continuous_invFun := Continuous.prodMk (Continuous.subtype_mk
          (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
            fun w => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)) _)
          (continuous_subtype_val.norm.log fun w => norm_ne_zero_iff.2 w.2) }
    have : Nonempty (Circle × ℝ) := ⟨q⟩
    exact ⟨((isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
      Φ.isOpenEmbedding).toOpenPartialHomeomorph _, mem_univ _⟩
  have hc := hΨ.continuous.comp hpc
  refine ⟨Ψ ∘ p, .of_continuous_injective_isOpenMap hc (hΨ.injective.comp hpi) fun U hU =>
    Canon.isOpen_image_of_planeCharts hcharts Canon.hasPlaneCharts_plane hU hc.continuousOn
      (hΨ.injective.comp hpi).injOn, range_subset_iff.2 hpW, ?_⟩
  rw [← hΨs]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), by simp [p, r]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, by simp [p, r]⟩

/-- Circles among disjoint closed pieces of a disc, off its rim, have disjoint annuli that meet
the pieces in their middles alone. -/
theorem exists_circle_annuli {a b : ℕ} {α : Fin a → C(I, closedBall (0 : ℂ) 1)}
    {γ : Fin b → C(Circle, closedBall (0 : ℂ) 1)} (hγ : ∀ j, IsEmbedding (γ j))
    (hγγ : Pairwise fun j j' => Disjoint (range (γ j)) (range (γ j')))
    (hαγ : ∀ j j', Disjoint (range (α j)) (range (γ j')))
    (hin : ∀ j u, ‖((γ j u : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) :
    ∃ κ : Fin b → Circle × ℝ → closedBall (0 : ℂ) 1, (∀ j, IsOpenEmbedding (κ j)) ∧
      (∀ j q, ‖((κ j q : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) ∧
      Pairwise (fun j j' => Disjoint (range (κ j)) (range (κ j'))) ∧
      (∀ j q, κ j q ∈ (⋃ j, range (α j)) ∪ ⋃ j, range (γ j) → q.2 = 0) ∧
      ∀ j, range (fun u => κ j (u, 0)) = range (γ j) := by
  let piece : Fin a ⊕ Fin b → Set ℂ := Sum.elim
    (fun j => Subtype.val '' range (α j)) fun j => Subtype.val '' range (γ j)
  have hne : ∀ s, (piece s).Nonempty ∧ IsClosed (piece s) := by
    rintro (j | j)
    exacts [⟨(range_nonempty _).image _,
      ((isCompact_range (α j).continuous).image continuous_subtype_val).isClosed⟩,
      ⟨(range_nonempty _).image _,
      ((isCompact_range (γ j).continuous).image continuous_subtype_val).isClosed⟩]
  let W : Fin b → Set ℂ := fun j =>
    ball 0 1 ∩ ⋂ s : {s : Fin a ⊕ Fin b // s ≠ .inr j},
      {z | infDist z (piece (.inr j)) < infDist z (piece s)}
  have hW : ∀ j, IsOpen (W j) := fun j => isOpen_ball.inter
    (isOpen_iInter_of_finite fun s => isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _))
  have hdis : ∀ s j, s ≠ .inr j → Disjoint (piece (.inr j)) (piece s) := by
    rintro (i | i) j h
    · exact (disjoint_image_iff Subtype.val_injective).2 (hαγ i j).symm
    · exact (disjoint_image_iff Subtype.val_injective).2 (hγγ fun e => h (e ▸ rfl))
  have hγW : ∀ j, piece (.inr j) ⊆ W j := fun j z hz => by
    refine ⟨?_, mem_iInter.2 fun s => ?_⟩
    · obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hz
      exact mem_ball_zero_iff.2 (hin j u)
    · show infDist z _ < infDist z _
      rw [infDist_zero_of_mem hz]
      exact ((hne s).2.notMem_iff_infDist_pos (hne s).1).1
        (disjoint_left.1 (hdis s.1 j s.2) hz)
  choose k hk hkW hk0 using fun j => exists_circle_annulus
    ⟨fun u => (γ j u : ℂ), by fun_prop⟩ (Subtype.val_injective.comp (hγ j).injective) (hW j)
    (range_subset_iff.2 fun u => hγW j ⟨_, mem_range_self u, rfl⟩)
  have hball : ∀ j q, k j q ∈ closedBall (0 : ℂ) 1 := fun j q =>
    ball_subset_closedBall (hkW j (mem_range_self q)).1
  refine ⟨fun j q => ⟨k j q, hball j q⟩, fun j => ⟨(hk j).isEmbedding.codRestrict _ _, ?_⟩,
    fun j q => mem_ball_zero_iff.1 (hkW j (mem_range_self q)).1, fun j j' hjj' => ?_,
    fun j q hq => ?_, fun j => ?_⟩
  · convert (hk j).isOpen_range.preimage continuous_subtype_val using 1
    ext z
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  · show Disjoint _ _
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    have h1 : infDist (k j q) (piece (.inr j)) < infDist (k j q) (piece (.inr j')) :=
      mem_iInter.1 (hkW j (mem_range_self q)).2 ⟨.inr j', fun h => hjj' (Sum.inr.inj h).symm⟩
    have h2 : infDist (k j' q') (piece (.inr j')) < infDist (k j' q') (piece (.inr j)) :=
      mem_iInter.1 (hkW j' (mem_range_self q')).2 ⟨.inr j, fun h => hjj' (Sum.inr.inj h)⟩
    rw [show k j' q' = k j q from congrArg Subtype.val hq'] at h2
    exact lt_asymm h1 h2
  · have hall : ∀ s, k j q ∈ piece s → s = .inr j := fun s hs => by
      by_contra h
      have := mem_iInter.1 (hkW j (mem_range_self q)).2 ⟨s, h⟩
      change infDist (k j q) _ < infDist (k j q) _ at this
      rw [infDist_zero_of_mem hs] at this
      exact (infDist_nonneg.trans_lt this).false
    have hqj : k j q ∈ piece (.inr j) := by
      rcases hq with hq | hq <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 hq
      · exact absurd (hall (.inl i) ⟨_, mem_range_self u, congrArg Subtype.val hu⟩) (by simp)
      · have := hall (.inr i) ⟨_, mem_range_self u, congrArg Subtype.val hu⟩
        exact this ▸ ⟨_, mem_range_self u, congrArg Subtype.val hu⟩
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hqj
    obtain ⟨v, hv⟩ := (hk0 j).ge (mem_range_self u)
    exact (congrArg Prod.snd ((hk j).injective (hv.trans hu))).symm
  · ext z
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := (hk0 j).le (mem_range_self u)
      exact ⟨v, Subtype.ext (hv.trans (congrArg Subtype.val hu))⟩
    · obtain ⟨v, hv⟩ := (hk0 j).ge (mem_range_self u)
      exact ⟨v, Subtype.ext (hv.trans (congrArg Subtype.val hu))⟩

/-- An injective map of a sum of spaces times another is an open embedding if its restrictions to
the summands are. -/
theorem isOpenEmbedding_sigma_prod {J A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {f : (Σ _ : J, A) × B → Y} (hi : Injective f)
    (h : ∀ p, IsOpenEmbedding fun r : A × B => f (⟨p, r.1⟩, r.2)) : IsOpenEmbedding f := by
  have hf : IsOpenEmbedding (f ∘ Homeomorph.sigmaProdDistrib.symm) :=
    .of_continuous_injective_isOpenMap (continuous_sigma fun p => (h p).continuous)
      (hi.comp (Homeomorph.injective _)) (isOpenMap_sigma.2 fun p => (h p).isOpenMap)
  convert hf.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding using 1
  funext r
  simp

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The middle discs in the interior are the open discs, with their heights about them. -/
theorem DiscSystem.exists_interior_discs (hN : IsOpen (TopManifold.boundary 3 X)ᶜ)
    (D : DiscSystem P m) :
    ∃ (g : (Σ _ : Fin m, ball (0 : ℂ) 1) × ℝ → ↥(TopManifold.boundary 3 X)ᶜ)
      (Φ : (Σ _ : Fin m, ball (0 : ℂ) 1) ≃ₜ
        (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ)),
      IsOpenEmbedding g ∧
      (∀ w t, (g (w, t) : X) = D.slab w.1 (⟨(w.2 : ℂ), ball_subset_closedBall w.2.2⟩, t)) ∧
      ∀ w, g (w, 0) = Φ w := by
  let in_ : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := inclusion ball_subset_closedBall
  have hin : IsOpenEmbedding in_ := by
    refine ⟨IsEmbedding.inclusion ball_subset_closedBall, ?_⟩
    rw [range_inclusion]
    exact isOpen_ball.preimage continuous_subtype_val
  let g₀ : (Σ _ : Fin m, ball (0 : ℂ) 1 × ℝ) → X := fun w => D.slab w.1 (in_ w.2.1, w.2.2)
  have hg₀ : IsOpenEmbedding g₀ := by
    refine .of_continuous_injective_isOpenMap (continuous_sigma fun i =>
      (D.isOpenEmbedding_slab i).continuous.comp (hin.prodMap IsOpenEmbedding.id).continuous) ?_
      (isOpenMap_sigma.2 fun i =>
        ((D.isOpenEmbedding_slab i).comp (hin.prodMap IsOpenEmbedding.id)).isOpenMap)
    rintro ⟨i, z, t⟩ ⟨i', z', t'⟩ h
    obtain ⟨rfl, h⟩ := DiscSystem.eq_of_slab_eq h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (hin.injective h1) h2))
  have hoff : ∀ (w : Σ _ : Fin m, ball (0 : ℂ) 1) (t : ℝ),
      D.slab w.1 (in_ w.2, t) ∈ (TopManifold.boundary 3 X)ᶜ := fun w t h => by
    have h1 : ‖((w.2 : ℂ))‖ = 1 := (D.slab_mem_boundary_iff _ _).1 h
    linarith [mem_ball_zero_iff.1 w.2.2]
  let g : (Σ _ : Fin m, ball (0 : ℂ) 1) × ℝ → ↥(TopManifold.boundary 3 X)ᶜ := fun q =>
    ⟨D.slab q.1.1 (in_ q.1.2, q.2), hoff _ _⟩
  have hg : IsOpenEmbedding g :=
    .of_comp _ hN.isOpenEmbedding_subtypeVal (hg₀.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding)
  let j : (Σ _ : Fin m, ball (0 : ℂ) 1) →
      (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ) := fun w =>
    ⟨g (w, 0), DiscSystem.slab_mem_middle_iff.2 rfl⟩
  have hj : IsEmbedding j := (hg.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict
      (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ)
      fun w => DiscSystem.slab_mem_middle_iff.2 rfl
  have hjs : Surjective j := fun ⟨⟨x, hxN⟩, hx⟩ => by
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : t = 0 := ht
    have hz : (z : ℂ) ∈ ball 0 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => hxN ((D.slab_mem_boundary_iff i _).2 h))
    exact ⟨⟨i, z, hz⟩, rfl⟩
  exact ⟨g, hj.toHomeomorphOfSurjective hjs, hg, fun w t => rfl, fun w => rfl⟩

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- **The crossing.** Straight bands and the middle discs cross in the interior off the arcs in the
circles with given annuli. -/
theorem exists_crossing [T2Space X] (hM : TopManifold.IsTopologicalManifold 3 X)
    (hsub : P ⊆ TopManifold.boundary 3 X) (D : DiscSystem P m) (H : IsBandFamily P a q) {ε : ℝ}
    (hε : 0 < ε) (hwidth : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ),
      |t| ≤ ε → (D.slab i (z, t) ∈ bandUnion a q ↔ D.slab i (z, 0) ∈ bandUnion a q))
    {A : Fin m → Set (closedBall (0 : ℂ) 1)} {b : Fin m → ℕ}
    {κ : ∀ i, Fin (b i) → Circle × ℝ → closedBall (0 : ℂ) 1}
    (hκ : ∀ i j, IsOpenEmbedding (κ i j))
    (hκ1 : ∀ i j p, ‖((κ i j p : closedBall (0 : ℂ) 1) : ℂ)‖ < 1)
    (hκd : ∀ i, Pairwise fun j j' => Disjoint (range (κ i j)) (range (κ i j')))
    (hκA : ∀ i j u, κ i j (u, 0) ∉ A i)
    (hκZ : ∀ i j p, D.slab i (κ i j p, 0) ∈ bandUnion a q → p.2 = 0)
    (hZ : ∀ i z, D.slab i (z, 0) ∈ bandUnion a q ↔ z ∈ A i ∨ ∃ j u, κ i j (u, 0) = z) :
    ∃ _ : Canon.Crossing (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ)
        (Subtype.val ⁻¹' bandUnion a q)
        (Subtype.val ⁻¹' ⋃ i, (fun z => D.slab i (z, 0)) '' A i)ᶜ,
      ∀ p ∈ (Subtype.val ⁻¹' D.middle ∩ Subtype.val ⁻¹' bandUnion a q ∩
          (Subtype.val ⁻¹' ⋃ i, (fun z => D.slab i (z, 0)) '' A i)ᶜ :
            Set ↥(TopManifold.boundary 3 X)ᶜ),
        ∃ γ : C(Circle, ↥(TopManifold.boundary 3 X)ᶜ), Injective γ ∧ p ∈ range γ ∧
          range γ ⊆ Subtype.val ⁻¹' D.middle ∩ Subtype.val ⁻¹' bandUnion a q ∩
            (Subtype.val ⁻¹' ⋃ i, (fun z => D.slab i (z, 0)) '' A i)ᶜ := by
  classical
  set N : Set X := (TopManifold.boundary 3 X)ᶜ with hNdef
  set S : Set ↥N := Subtype.val ⁻¹' D.middle with hSdef
  set T : Set ↥N := Subtype.val ⁻¹' bandUnion a q with hTdef
  set G : Set ↥N := Subtype.val ⁻¹' ⋃ i, (fun z => D.slab i (z, 0)) '' A i with hGdef
  have hN : IsOpen N := isOpen_compl_boundary hM
  obtain ⟨hTch, c, hc, hc0, hcT⟩ : HasPlaneCharts T ∧ ∃ c : T × ℝ → ↥N, IsOpenEmbedding c ∧
      (∀ y, c (y, 0) = y) ∧ ∀ y s, (c (y, s) : X) ∈ bandUnion a q ↔ s = 0 :=
    H.exists_interior_collar hM hsub
  obtain ⟨g, Φ, hg, hgX, hgΦ⟩ : ∃ (g : (Σ _ : Fin m, ball (0 : ℂ) 1) × ℝ → ↥N)
      (Φ : (Σ _ : Fin m, ball (0 : ℂ) 1) ≃ₜ S), IsOpenEmbedding g ∧
      (∀ w t, (g (w, t) : X) = D.slab w.1 (⟨(w.2 : ℂ), ball_subset_closedBall w.2.2⟩, t)) ∧
      ∀ w, g (w, 0) = Φ w := D.exists_interior_discs hN
  have hG : ∀ (x : ↥N) i z (t : ℝ), (x : X) = D.slab i (z, t) → (x ∈ G ↔ t = 0 ∧ z ∈ A i) := by
    intro x i z t hx
    simp only [hGdef, mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i', z', hz', he⟩
      obtain ⟨rfl, h⟩ := DiscSystem.eq_of_slab_eq (he.trans hx)
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      exact ⟨rfl, hz'⟩
    · rintro ⟨rfl, hz⟩
      exact ⟨i, z, hz, hx.symm⟩
  have hGcl : ∀ (U : Set ↥N), IsOpenEmbedding (inclusion (inter_subset_left : U ∩ Gᶜ ⊆ U)) := by
    intro U
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    have hAc : IsClosed G := by
      refine (IsClosed.preimage continuous_subtype_val ?_ : IsClosed G)
      refine isClosed_iUnion_of_finite fun i => ?_
      have hAi : A i = {z | D.slab i (z, 0) ∈ bandUnion a q} \
          ⋃ j, range (κ i j) := by
        ext z
        constructor
        · intro hz
          refine ⟨(hZ i z).2 (.inl hz), fun h => ?_⟩
          obtain ⟨j, p, rfl⟩ := mem_iUnion.1 h
          have hp : p.2 = 0 := hκZ i j p ((hZ i _).2 (.inl hz))
          exact hκA i j p.1 (by rwa [← hp])
        · rintro ⟨hz, hn⟩
          exact ((hZ i z).1 hz).resolve_right fun ⟨j, u, h⟩ => hn (mem_iUnion.2 ⟨j, _, h⟩)
      rw [hAi]
      have hB : IsClosed (bandUnion a q) :=
        ((isClosed_iUnion_of_finite fun i => (isCompact_range (a i).continuous).isClosed).union
          (isClosed_iUnion_of_finite fun j => (isCompact_range (q j).continuous).isClosed))
      refine (IsCompact.image ?_ ((D.isOpenEmbedding_slab i).continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact ((hB.preimage ((D.isOpenEmbedding_slab i).continuous.comp
        (continuous_id.prodMk continuous_const))).sdiff
          (isOpen_iUnion fun j => (hκ i j).isOpen_range)).isCompact
    convert hAc.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  -- the heights and the annuli
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let θ : ℝ → ℝ := fun t => ε * (line t : ℝ)
  have hθ : IsOpenEmbedding θ := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.comp line.isOpenEmbedding)
  have hθ0 : θ 0 = 0 := by
    show ε * ((Homeomorph.unitBall (0 : ℝ) : ℝ)) = 0
    simp
  have hθle : ∀ t, |θ t| ≤ ε := fun t => by
    show |ε * _| ≤ ε
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_lt.2 (line t).2).le
  have hθz : ∀ t, θ t = 0 → t = 0 := fun t h => hθ.injective (h.trans hθ0.symm)
  let kb : ∀ p : (Σ i, Fin (b i)), Circle × ℝ → ball (0 : ℂ) 1 := fun p r =>
    ⟨(κ p.1 p.2 r : ℂ), mem_ball_zero_iff.2 (hκ1 p.1 p.2 r)⟩
  have hkb : ∀ p, IsOpenEmbedding (kb p) := fun p => by
    refine ⟨(IsEmbedding.subtypeVal.comp (hκ p.1 p.2).isEmbedding).codRestrict _ _, ?_⟩
    convert (hκ p.1 p.2).isOpen_range.preimage
      (continuous_inclusion (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))) using 1
    ext z
    exact ⟨fun ⟨r, hr⟩ => ⟨r, Subtype.ext (congrArg Subtype.val hr :)⟩,
      fun ⟨r, hr⟩ => ⟨r, Subtype.ext (congrArg Subtype.val hr :)⟩⟩
  let Wt := Σ _ : (Σ i, Fin (b i)), Circle × ℝ
  let e : Wt × ℝ → ↥N := fun r => g (⟨r.1.1.1, kb r.1.1 (r.1.2.1, r.2)⟩, θ r.1.2.2)
  have heX : ∀ (w : Wt) (s : ℝ),
      (e (w, s) : X) = D.slab w.1.1 (κ w.1.1 w.1.2 (w.2.1, s), θ w.2.2) := fun w s => hgX _ _
  have hei : Injective e := by
    rintro ⟨⟨⟨i, j⟩, u, t⟩, s⟩ ⟨⟨⟨i', j'⟩, u', t'⟩, s'⟩ h
    have h' := congrArg Subtype.val h
    rw [heX, heX] at h'
    obtain ⟨rfl, h'⟩ := DiscSystem.eq_of_slab_eq h'
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h'
    obtain rfl : t = t' := hθ.injective h2
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hκd i hne) (mem_range_self (u, s)) ⟨(u', s'), h1.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (hκ i j).injective h1
    rfl
  have he : IsOpenEmbedding e := by
    let swap₂ : (Circle × ℝ) × ℝ ≃ₜ (Circle × ℝ) × ℝ :=
      { toFun := fun r => ((r.1.1, r.2), r.1.2)
        invFun := fun r => ((r.1.1, r.2), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine isOpenEmbedding_sigma_prod hei fun p => ?_
    show IsOpenEmbedding (g ∘ Prod.map (Sigma.mk p.1 ∘ kb p) θ ∘ swap₂)
    exact hg.comp (((IsOpenEmbedding.sigmaMk (i := p.1)).comp (hkb p)).prodMap hθ |>.comp
      swap₂.isOpenEmbedding)
  have heT : ∀ w s, e (w, s) ∈ T ↔ s = 0 := fun w s => by
    show (e (w, s) : X) ∈ bandUnion a q ↔ _
    rw [heX, hwidth _ _ _ (hθle _)]
    refine ⟨hκZ _ _ _, ?_⟩
    rintro rfl
    exact (hZ _ _).2 (.inr ⟨_, _, rfl⟩)
  -- the bicollar of the bands
  let η : Wt → ℝ := fun w => max 0 (min 1 (2 - |w.2.2|))
  obtain ⟨R, ς, hR, hR0, hRT, hςc, hς1, hRe⟩ : ∃ (R : T × ℝ → ↥N) (ς : Wt → ℝ),
      IsOpenEmbedding R ∧ (∀ y, R (y, 0) = y) ∧ (∀ y s, R (y, s) ∈ T → s = 0) ∧ Continuous ς ∧
      (∀ w, ς w = 1 ∨ ς w = -1) ∧
      ∀ w (h : e (w, 0) ∈ T) (s : ℝ), |s| ≤ η w → R (⟨_, h⟩, s) = e (w, ς w * s) := by
    rcases isEmpty_or_nonempty Wt with hW | hW
    · exact ⟨c, fun _ => 1, hc, hc0, fun y s => (hcT y s).1, continuous_const, fun _ => .inl rfl,
        fun w => isEmptyElim w⟩
    refine exists_collar_blend hTch (fun x _ => ?_) hc hc0 hcT he heT ?_
      (fun w => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
      (K := ⋃ p, Sigma.mk p '' (univ ×ˢ Icc (-2 : ℝ) 2)) ?_ fun w hw => ?_
    · obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)),
          (x : X) ∈ Ψ.source := not_not.1 ((hM.mem_boundary_iff x).not.1 x.2)
      have : Nonempty ↥N := ⟨x⟩
      exact ⟨(hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ, by simpa using hΨ⟩
    · exact continuous_const.max (continuous_const.min (continuous_const.sub
        (continuous_abs.comp (continuous_sigma fun _ => continuous_snd))))
    · exact isCompact_iUnion fun p => (isCompact_univ.prod isCompact_Icc).image continuous_sigmaMk
    · have h2 : 2 < |w.2.2| := lt_of_not_ge fun h => hw (mem_iUnion.2
        ⟨w.1, w.2, ⟨trivial, abs_le.1 h⟩, rfl⟩)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hς : ∀ p u (t : ℝ), ς ⟨p, (u, t)⟩ = ς ⟨p, (u, 0)⟩ := fun p u t => by
    have hc' : Continuous fun t : ℝ => ς ⟨p, (u, t)⟩ :=
      hςc.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))
    by_contra hne
    have h0 : (0 : ℝ) ∈ uIcc (ς ⟨p, (u, t)⟩) (ς ⟨p, (u, 0)⟩) := by
      rcases hς1 ⟨p, (u, t)⟩ with h | h <;> rcases hς1 ⟨p, (u, 0)⟩ with h' | h' <;>
        rw [h, h'] at hne ⊢ <;> simp at hne ⊢
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc'.continuousOn h0
    change ς ⟨p, (u, s)⟩ = 0 at hs
    rcases hς1 ⟨p, (u, s)⟩ with h | h <;> rw [h] at hs <;> norm_num at hs
  -- the circles
  have hmem : ∀ x, x ∈ S ∩ T ∩ Gᶜ ↔
      ∃ p : Σ _ : (Σ i, Fin (b i)), Circle, x = e (⟨p.1, (p.2, 0)⟩, 0) := by
    refine fun x => ⟨fun ⟨⟨hxS, hxT⟩, hxG⟩ => ?_, ?_⟩
    · obtain ⟨⟨i, z⟩, hz⟩ := Φ.surjective ⟨x, hxS⟩
      have hx : (x : X) = D.slab i (⟨(z : ℂ), ball_subset_closedBall z.2⟩, 0) := by
        rw [← hgX ⟨i, z⟩ 0, hgΦ, hz]
      have hxT' : (x : X) ∈ bandUnion a q := hxT
      rw [hx] at hxT'
      rcases (hZ i _).1 hxT' with h | ⟨j, u, h⟩
      · exact absurd ((hG x i _ 0 hx).2 ⟨rfl, h⟩) hxG
      · refine ⟨⟨⟨i, j⟩, u⟩, Subtype.ext ?_⟩
        rw [heX, hθ0, hx, h]
    · rintro ⟨p, rfl⟩
      have hx := heX ⟨p.1, (p.2, 0)⟩ 0
      dsimp only at hx
      rw [hθ0] at hx
      refine ⟨⟨?_, (heT _ _).2 rfl⟩, fun h => hκA _ _ _ ((hG _ _ _ _ hx).1 h).2⟩
      show (_ : X) ∈ D.middle
      rw [hx]
      exact DiscSystem.slab_mem_middle_iff.2 rfl
  let π : (Σ _ : (Σ i, Fin (b i)), Circle) → (S ∩ T ∩ Gᶜ : Set ↥N) := fun p =>
    ⟨e (⟨p.1, (p.2, 0)⟩, 0), (hmem _).2 ⟨p, rfl⟩⟩
  have hπc : Continuous π := (continuous_sigma fun p => he.continuous.comp
    ((continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_const)).subtype_mk _
  have hπb : Bijective π := by
    refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
    · rintro ⟨p, u⟩ ⟨p', u'⟩ h
      have h' := congrArg Prod.fst (he.injective (congrArg Subtype.val h :))
      obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. ▸ h'
      obtain ⟨rfl, -⟩ := Prod.mk.injEq .. ▸ eq_of_heq h'
      rfl
    · obtain ⟨p, rfl⟩ := (hmem x).1 hx
      exact ⟨p, rfl⟩
  let πh := hπc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hπb)
  have hM' : IsCompact (S ∩ T ∩ Gᶜ) := by
    have h := isCompact_range (continuous_subtype_val.comp hπc)
    convert h using 1
    rw [range_comp, hπb.2.range_eq, image_univ, Subtype.range_coe]
  -- the tube
  let flip : Wt × ℝ ≃ₜ Wt × ℝ :=
    { toFun := fun r => (r.1, ς r.1 * r.2)
      invFun := fun r => (r.1, ς r.1 * r.2)
      left_inv := fun r => Prod.ext rfl (by rcases hς1 r.1 with h | h <;> simp [h])
      right_inv := fun r => Prod.ext rfl (by rcases hς1 r.1 with h | h <;> simp [h])
      continuous_toFun := continuous_fst.prodMk ((hςc.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((hςc.comp continuous_fst).mul continuous_snd) }
  let lift : (Σ _ : (Σ i, Fin (b i)), Circle) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → Wt × ℝ :=
    fun r => (⟨r.1.1, (r.1.2, (r.2.1 : ℝ))⟩, (r.2.2 : ℝ))
  have hval : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hlift : IsOpenEmbedding lift := by
    have hi : Injective lift := by
      rintro ⟨⟨p, u⟩, a, b⟩ ⟨⟨p', u'⟩, a', b'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨rfl, h1⟩ := Sigma.mk.injEq .. ▸ h1
      obtain ⟨rfl, h1⟩ := Prod.mk.injEq .. ▸ eq_of_heq h1
      exact Prod.ext rfl (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    refine isOpenEmbedding_sigma_prod hi fun p => ?_
    show IsOpenEmbedding (Prod.map (fun r : Circle × ℝ => (⟨p, r⟩ : Wt)) id ∘
      Prod.map (Prod.map id (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)) Subtype.val ∘
      (Homeomorph.prodAssoc Circle (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)).symm)
    have h1 : IsOpenEmbedding fun r : Circle × ℝ => (⟨p, r⟩ : Wt) :=
      @IsOpenEmbedding.sigmaMk _ (fun _ : (Σ i, Fin (b i)) => Circle × ℝ) _ p
    exact (h1.prodMap IsOpenEmbedding.id).comp
      (((IsOpenEmbedding.id.prodMap hval).prodMap hval).comp
        (Homeomorph.prodAssoc Circle (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)).symm.isOpenEmbedding)
  refine ⟨{
    left := fun r => g (Φ.symm (inclusion inter_subset_left r.1), θ r.2)
    right := fun r => R (inclusion inter_subset_left r.1, r.2)
    tube := fun r => e (flip (lift (πh.symm r.1, r.2)))
    isCompact_inter := hM'
    isOpenEmbedding_left := hg.comp
      ((Φ.symm.isOpenEmbedding.comp (hGcl S)).prodMap (hθ.comp hval))
    isOpenEmbedding_right := hR.comp ((hGcl T).prodMap hval)
    isOpenEmbedding_tube := he.comp (flip.isOpenEmbedding.comp (hlift.comp
      (πh.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)))
    left_zero := fun x => by
      show g (Φ.symm _, θ 0) = _
      rw [hθ0, hgΦ, Φ.apply_symm_apply]
    right_zero := fun x => hR0 _
    tube_zero := fun x => ?_
    range_left := ?_
    range_right := ?_
    left_tube := ?_
    right_tube := ?_ }, fun p hp => ?_⟩
  · have := congrArg Subtype.val (πh.apply_symm_apply x)
    show e (_, ς _ * 0) = _
    rw [mul_zero]
    exact this
  · rintro _ ⟨⟨x, t⟩, rfl⟩ h
    obtain ⟨⟨i, z⟩, hz⟩ := Φ.surjective (inclusion inter_subset_left x)
    dsimp only at h
    rw [← hz, Φ.symm_apply_apply] at h
    obtain ⟨ht, hA⟩ := (hG _ _ _ _ (hgX ⟨i, z⟩ (θ t))).1 h
    refine x.2.2 ((hG _ _ _ _ ?_).2 ⟨rfl, hA⟩)
    rw [← hgX ⟨i, z⟩ 0, hgΦ, hz]
  · rintro _ ⟨⟨x, t⟩, rfl⟩ h
    have hG' : ∀ y ∈ G, y ∈ T := fun y hy => by
      obtain ⟨i, z, hz, he'⟩ := mem_iUnion.1 hy |>.imp fun _ h => h
      show (y : X) ∈ bandUnion a q
      rw [← he']
      exact (hZ i z).2 (.inl hz)
    have ht : (t : ℝ) = 0 := hRT _ _ (hG' _ h)
    dsimp only at h
    rw [ht, hR0] at h
    exact x.2.2 h
  · intro x t s
    obtain ⟨⟨p, u⟩, hp⟩ : ∃ r, r = πh.symm x := ⟨_, rfl⟩
    show ∃ h : e (flip (lift (πh.symm x, (⟨0, _⟩, s)))) ∈ S ∩ Gᶜ, _
    rw [← hp]
    set sg := ς ⟨p, (u, 0)⟩ * (s : ℝ)
    have hx : e (flip (lift (⟨p, u⟩, (⟨0, by simp⟩, s)))) = e (⟨p, (u, 0)⟩, sg) := rfl
    have hΦ : e (⟨p, (u, 0)⟩, sg) = Φ ⟨p.1, kb p (u, sg)⟩ := by
      rw [← hgΦ]
      show g (_, θ 0) = _
      rw [hθ0]
    have hX' := heX ⟨p, (u, 0)⟩ sg
    dsimp only at hX'
    rw [hθ0] at hX'
    have hin : e (⟨p, (u, 0)⟩, sg) ∈ S ∩ Gᶜ := by
      refine ⟨hΦ ▸ (Φ _).2, fun h => ?_⟩
      have hA := ((hG _ _ _ _ hX').1 h).2
      have hsg : sg = 0 := hκZ _ _ (u, sg) ((hZ _ _).2 (.inl hA))
      rw [hsg] at hA
      exact hκA _ _ _ hA
    refine ⟨hx ▸ hin, ?_⟩
    show g (Φ.symm ⟨e (flip (lift (⟨p, u⟩, (⟨0, _⟩, s)))), _⟩, θ t) = _
    rw [show (⟨e (flip (lift (⟨p, u⟩, (⟨0, by simp⟩, s)))), (hx ▸ hin).1⟩ : S) =
      Φ ⟨p.1, kb p (u, sg)⟩ from Subtype.ext hΦ, Φ.symm_apply_apply]
    show _ = g (⟨p.1, kb p (u, ς ⟨p, (u, (t : ℝ))⟩ * s)⟩, θ t)
    rw [hς p u t]
  · intro x t s
    obtain ⟨⟨p, u⟩, hp⟩ : ∃ r, r = πh.symm x := ⟨_, rfl⟩
    show ∃ h : e (flip (lift (πh.symm x, (t, ⟨0, _⟩)))) ∈ T ∩ Gᶜ, _
    rw [← hp]
    have hw : e (flip (lift (⟨p, u⟩, (t, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))))) =
        e (⟨p, (u, (t : ℝ))⟩, 0) := by
      show e (_, ς _ * 0) = _
      rw [mul_zero]
    have hin : e (⟨p, (u, (t : ℝ))⟩, 0) ∈ T ∩ Gᶜ :=
      ⟨(heT _ _).2 rfl, fun h => hκA _ _ _ ((hG _ _ _ _ (heX _ _)).1 h).2⟩
    refine ⟨hw ▸ hin, ?_⟩
    show R (⟨_, _⟩, (s : ℝ)) = e (_, ς ⟨p, (u, (t : ℝ))⟩ * s)
    rw [show (⟨e (flip (lift (⟨p, u⟩, (t, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))))), (hw ▸ hin).1⟩ : T) =
      ⟨_, hin.1⟩ from Subtype.ext hw]
    refine hRe _ _ _ ((abs_lt.2 s.2).le.trans ?_)
    exact le_max_of_le_right (le_min le_rfl (by
      show (1 : ℝ) ≤ 2 - |(t : ℝ)|
      linarith [abs_lt.2 t.2]))
  · obtain ⟨⟨r, u₀⟩, rfl⟩ := (hmem p).1 hp
    refine ⟨⟨fun u => e (⟨r, (u, 0)⟩, 0), he.continuous.comp
      ((continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)⟩,
      fun u v h => ?_, ⟨u₀, rfl⟩, range_subset_iff.2 fun u => (hmem _).2 ⟨⟨r, u⟩, rfl⟩⟩
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Prod.mk.inj (he.injective h)).1).2)).1

end SkeinStructure.Guts

end
