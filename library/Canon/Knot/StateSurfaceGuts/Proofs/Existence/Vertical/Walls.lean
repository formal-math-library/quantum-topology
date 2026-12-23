/-
Two-sided walls across the balls of a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Lemmas.SkeinStructure.Guts.ChordCollar
import Canon.Lemmas.SkeinStructure.Guts.CollarMatch
import Canon.Lemmas.SkeinStructure.Guts.FrontierAnnuli

/-!
# Walls across the balls

A two-sided surface that is a product near the sides in proper arcs cuts each ball in two-sided
discs: its product neighbourhood is matched over the ends with that of the arcs in the slabs, so
that it fits between the sides.

## Main results

* `SkeinStructure.Guts.mem_sphere_iff_of_isOpenEmbedding`: a two-sided disc open in a ball meets
  the sphere in its rim.
* `SkeinStructure.Guts.DiscSystem.exists_wallCollar`.
-/

open Set Metric Topology Filter BallCut TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- A disc times the line open in a ball meets the sphere over the rim alone. -/
theorem mem_sphere_iff_of_isOpenEmbedding {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    {c : closedBall (0 : ℂ) 1 × ℝ → B} (hc : IsOpenEmbedding c)
    (p : closedBall (0 : ℂ) 1 × ℝ) : (c p : X) ∈ T ↔ ‖(p.1 : ℂ)‖ = 1 := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨L, hL, hLr, -⟩ := exists_line_squeeze one_pos
  have hL1 : ∀ t, |L t| < 1 := fun t => abs_lt.2 (hLr.subset (mem_range_self t))
  let ζ : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ × ℝ) 1 := fun x =>
    ⟨((x.1 : ℂ), L x.2), mem_closedBall_zero_iff.2
      (norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 x.1.2, (hL1 x.2).le⟩)⟩
  have hζ : IsOpenEmbedding ζ := by
    refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val
      (IsEmbedding.subtypeVal.prodMap hL.isEmbedding), ?_⟩
    · exact ((continuous_subtype_val.comp continuous_fst).prodMk
        (hL.continuous.comp continuous_snd)).subtype_mk _
    · have : range ζ =
          {y : closedBall (0 : ℂ × ℝ) 1 | (y : ℂ × ℝ).2 ∈ Ioo (-1 : ℝ) 1} := by
        ext y
        refine ⟨?_, fun hy => ?_⟩
        · rintro ⟨x, rfl⟩
          exact abs_lt.1 (hL1 x.2)
        · obtain ⟨t, ht⟩ := hLr.symm.subset (show (y : ℂ × ℝ).2 ∈ Ioo (-1 : ℝ) 1 from hy)
          exact ⟨(⟨(y : ℂ × ℝ).1, mem_closedBall_zero_iff.2
            (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 y.2)).1⟩, t),
            Subtype.ext (Prod.ext rfl ht)⟩
      rw [this]
      exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  rw [ha, ← boundary_cylinder, ← Function.comp_apply (f := a) (g := c),
    mem_boundary_iff_of_isOpenEmbedding (a.isOpenEmbedding.comp hc),
    ← mem_boundary_iff_of_isOpenEmbedding hζ, boundary_cylinder]
  show ‖((p.1 : ℂ), L p.2)‖ = 1 ↔ _
  rw [Prod.norm_def, Real.norm_eq_abs]
  refine ⟨fun h => ?_, fun h => by rw [h]; exact max_eq_left (hL1 p.2).le⟩
  rcases max_choice ‖(p.1 : ℂ)‖ |L p.2| with h' | h' <;> rw [h'] at h
  exacts [h, absurd h (hL1 p.2).ne]

namespace DiscSystem

variable {P : Set X} {m : ℕ} 

/-- The window about the height of a side meets the cut in an interval. -/
theorem isPreconnected_window (b : Bool) :
    IsPreconnected {τ : ℝ | |τ| < 1 / 3 ∧ height b + τ ∉ Ioo (-1 : ℝ) 1} := by
  cases b
  · convert (isPreconnected_Ioc : IsPreconnected (Ioc (-(1 / 3) : ℝ) 0)) using 1
    ext τ
    simp only [height, Bool.false_eq_true, if_false, mem_ofPred_eq, mem_Ioo, mem_Ioc, abs_lt,
      not_and, not_lt]
    exact ⟨fun h => ⟨h.1.1, not_lt.1 fun hτ => by linarith [h.2 (by linarith), h.1.2]⟩,
      fun h => ⟨⟨h.1, by linarith⟩, fun h' => by linarith⟩⟩
  · convert (isPreconnected_Ico : IsPreconnected (Ico (0 : ℝ) (1 / 3))) using 1
    ext τ
    simp only [height, if_true, mem_ofPred_eq, mem_Ioo, mem_Ico, abs_lt, not_and, not_lt]
    exact ⟨fun h => ⟨by linarith [h.2 (by linarith [h.1.1])], h.1.2⟩,
      fun h => ⟨⟨by linarith, h.2⟩, fun _ => by linarith⟩⟩

/-- **A two-sided surface straight at the sides cuts the balls in two-sided discs.**  The surface
is the middle of `e`, the disc `Q` a component of its part in the balls, with the arcs `α` on
sides for all its points on sides. -/
theorem exists_wallCollar [T2Space X] (D : DiscSystem P m) {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [LocallyConnectedSpace A] {e : A × ℝ → X}
    (he : IsOpenEmbedding e) {x₀ : X}
    {Q : Set X} (hQ : connectedComponentIn ((range fun a => e (a, 0)) ∩ D.cut) x₀ = Q)
    (φ : closedBall (0 : ℂ) 1 ≃ₜ Q) {n : ℕ} (w : Fin n → Fin m × Bool)
    (α : Fin n → C(I, closedBall (0 : ℂ) 1)) (hα : ∀ k, IsEmbedding (α k))
    (hrim : ∀ k s, ‖(α k s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1)
    (hαQ : ∀ k u, D.side (w k).1 (w k).2 (α k u) ∈ Q)
    (hαd : Pairwise fun k l => w k = w l → Disjoint (range (α k)) (range (α l)))
    (hside : ∀ x ∈ Q, ∀ i b z, D.side i b z = x → ∃ k, w k = (i, b) ∧ z ∈ range (α k))
    (hprod : ∀ k, ∃ U, IsOpen U ∧ range (α k) ⊆ U ∧ ∀ z ∈ U, ∀ t,
      |t - height (w k).2| < 1 →
        (D.slab (w k).1 (z, t) ∈ (range fun a => e (a, 0)) ↔ z ∈ range (α k))) :
    ∃ c : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding c ∧
      range c ⊆ connectedComponentIn D.cut x₀ ∧
      IsOpen (Subtype.val ⁻¹' range c : Set D.cut) ∧ (range fun z => c (z, 0)) = Q := by
  let e₀ : A → X := fun a => e (a, 0)
  have he₀ : IsEmbedding e₀ := he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hQsub : Q ⊆ range e₀ ∩ D.cut := hQ ▸ connectedComponentIn_subset _ _
  obtain ⟨z₀⟩ : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨a₀, -⟩ := (hQsub (φ z₀).2).1
  have : Nonempty A := ⟨a₀⟩
  -- separated neighbourhoods of the arcs
  have hinj : ∀ k l u v, D.side (w k).1 (w k).2 (α k u) = D.side (w l).1 (w l).2 (α l v) →
      k = l ∧ u = v := by
    intro k l u v h
    have hi : (w k).1 = (w l).1 := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) (mem_range_self _) ⟨_, h.symm⟩
    rcases hw : w k with ⟨i, b⟩
    rcases hw' : w l with ⟨i', b'⟩
    rw [hw, hw'] at h hi
    obtain rfl : i = i' := hi
    obtain ⟨hz, hb⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> first | rfl | exact absurd hb (by norm_num [height])
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (hαd hkl (hw.trans hw'.symm)) (mem_range_self u) (hz ▸ mem_range_self v)
    exact ⟨rfl, (hα k).injective hz⟩
  obtain ⟨N, hNo, hαN, hNd⟩ := exists_disjoint_nhds
    (fun k => isCompact_range
      ((D.isOpenEmbedding_slab (w k).1).continuous.comp ((α k).continuous.prodMk continuous_const) :
        Continuous fun u => D.side (w k).1 (w k).2 (α k u)))
    (fun k l hkl => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ =>
      hkl (hinj k l u v (hu.trans hv.symm)).1)
  choose U hUo hαU hUiff using hprod
  have hV : ∀ k, ∃ ψ : I × ℝ → closedBall (0 : ℂ) 1, IsOpenEmbedding ψ ∧
      range ψ ⊆ U k ∩ D.side (w k).1 (w k).2 ⁻¹' N k ∧ ∀ u, ψ (u, 0) = α k u := fun k =>
    exists_chord_collar (α k) (hα k) (hrim k)
      ((hUo k).inter ((hNo k).preimage
        ((D.isOpenEmbedding_slab _).continuous.comp (continuous_id.prodMk continuous_const))))
      (fun z hz => ⟨hαU k hz, by obtain ⟨u, rfl⟩ := hz; exact hαN k ⟨u, rfl⟩⟩)
  choose ψ hψ hψU hψ0 using hV
  -- the coordinates near the ends
  let Ψ : (Fin n × I × Ioo (-1 : ℝ) 1) × ℝ → X := fun x => D.slab (w x.1.1).1
    (ψ x.1.1 (x.1.2.1, x.2), height (w x.1.1).2 + x.1.2.2)
  have hwin : ∀ x : (Fin n × I × Ioo (-1 : ℝ) 1) × ℝ,
      |height (w x.1.1).2 + x.1.2.2 - height (w x.1.1).2| < 1 := fun x => by
    rw [add_sub_cancel_left]
    exact abs_lt.2 x.1.2.2.2
  have hΨi : Function.Injective Ψ := by
    rintro ⟨⟨k, u, τ⟩, v⟩ ⟨⟨l, u', τ'⟩, v'⟩ h
    simp only [Ψ] at h
    have hi : (w k).1 = (w l).1 := by
      by_contra hne
      exact disjoint_left.1 (D.disjoint_range hne) (mem_range_self _) ⟨_, h.symm⟩
    have hkl : k = l := by
      by_contra hkl
      have h1 := (hψU k (mem_range_self (u, v))).2
      have h2 := (hψU l (mem_range_self (u', v'))).2
      rcases hw : w k with ⟨i, b⟩
      rcases hw' : w l with ⟨i', b'⟩
      rw [hw] at h hi h1
      rw [hw'] at h hi h2
      obtain rfl : i = i' := hi
      obtain ⟨hz, hb⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)
      obtain rfl : b = b' := by
        have := τ.2
        have := τ'.2
        cases b <;> cases b' <;> simp only [height, mem_Ioo, Bool.false_eq_true, if_false,
          if_true] at * <;> first | rfl | (exfalso; linarith)
      exact disjoint_left.1 (hNd hkl) h1 (by rw [hz]; exact h2)
    subst hkl
    obtain ⟨hz, hb⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hψ k).injective hz)
    obtain rfl : τ = τ' := Subtype.ext (add_left_cancel hb)
    rfl
  have hΨ : IsOpenEmbedding Ψ := by
    have hk : ∀ k, IsOpenEmbedding fun x : (I × Ioo (-1 : ℝ) 1) × ℝ =>
        D.slab (w k).1 (ψ k (x.1.1, x.2), height (w k).2 + x.1.2) := fun k => by
      have h1 : IsOpenEmbedding fun x : (I × Ioo (-1 : ℝ) 1) × ℝ => ((x.1.1, x.2), x.1.2) :=
        ((Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl I).prodCongr
          (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)).isOpenEmbedding
      exact (D.isOpenEmbedding_slab _).comp (((hψ k).prodMap
        ((Homeomorph.addLeft (height (w k).2)).isOpenEmbedding.comp
          isOpen_Ioo.isOpenEmbedding_subtypeVal)).comp h1)
    refine .of_continuous_injective_isOpenMap ?_ hΨi ?_
    · exact (continuous_prod_of_discrete_left.2 fun k => (hk k).continuous :
        Continuous fun x : Fin n × ((I × Ioo (-1 : ℝ) 1) × ℝ) => D.slab (w x.1).1
          (ψ x.1 (x.2.1.1, x.2.2), height (w x.1).2 + x.2.1.2)).comp
        (Homeomorph.prodAssoc (Fin n) (I × Ioo (-1 : ℝ) 1) ℝ).continuous
    · intro O hO
      rw [show Ψ '' O = ⋃ k, (fun x : (I × Ioo (-1 : ℝ) 1) × ℝ =>
        D.slab (w k).1 (ψ k (x.1.1, x.2), height (w k).2 + x.1.2)) ''
          {x | ((k, x.1), x.2) ∈ O} from ?_]
      · exact isOpen_iUnion fun k => (hk k).isOpenMap _ (hO.preimage (by fun_prop))
      · ext y
        simp only [mem_image, mem_iUnion, mem_ofPred_eq, Prod.exists, Ψ]
  have hΨe : ∀ x, Ψ x ∈ range e₀ ↔ x.2 = 0 := by
    rintro ⟨⟨k, u, τ⟩, v⟩
    refine (hUiff k _ (hψU k (mem_range_self _)).1 _ (hwin ((k, u, τ), v))).trans ?_
    constructor
    · rintro ⟨u', hu'⟩
      exact ((Prod.mk.inj ((hψ k).injective ((hψ0 k u').trans hu'))).2).symm
    · intro (hv : v = 0)
      exact ⟨u, by simp only [hv, hψ0]⟩
  have hζex : ∀ x : Fin n × I × Ioo (-1 : ℝ) 1, ∃ a, e₀ a = Ψ (x, 0) := fun x =>
    (hΨe (x, 0)).2 rfl
  choose ζ hζ using hζex
  have hζemb : IsOpenEmbedding ζ := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · rw [he₀.continuous_iff, show e₀ ∘ ζ = fun x => Ψ (x, 0) from funext hζ]
      exact hΨ.continuous.comp (by fun_prop)
    · intro x y h
      exact congrArg Prod.fst (hΨi ((hζ x).symm.trans ((congrArg e₀ h).trans (hζ y))))
    · intro O hO
      rw [show ζ '' O = e₀ ⁻¹' (Ψ '' (O ×ˢ univ)) from ?_]
      · exact (hΨ.isOpenMap _ (hO.prod isOpen_univ)).preimage he₀.continuous
      · ext a
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(x, 0), ⟨hx, trivial⟩, (hζ x).symm⟩
        · rintro ⟨⟨x, v⟩, ⟨hx, -⟩, h⟩
          obtain rfl : v = 0 := (hΨe (x, v)).1 (h ▸ mem_range_self a)
          exact ⟨x, hx, he₀.injective ((hζ x).trans h)⟩
  let cl : ℝ → Set (Fin n × I × Ioo (-1 : ℝ) 1) := fun r =>
    univ ×ˢ (univ ×ˢ {τ : Ioo (-1 : ℝ) 1 | |(τ : ℝ)| ≤ r})
  have hclc : ∀ r < 1, IsCompact (cl r) := fun r hr => by
    refine isCompact_univ.prod (isCompact_univ.prod ?_)
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert (isCompact_Icc : IsCompact (Icc (-r) r)) using 1
    ext t
    exact ⟨fun ⟨τ, hτ, e⟩ => e ▸ abs_le.1 hτ,
      fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
  let op : ℝ → Set (Fin n × I × Ioo (-1 : ℝ) 1) := fun r => {x | |(x.2.2 : ℝ)| < r}
  have hopo : ∀ r, IsOpen (op r) := fun r => isOpen_lt (by fun_prop) continuous_const
  -- a width inside the product neighbourhood
  obtain ⟨η, hη, hηe⟩ : ∃ η > 0, ∀ x ∈ cl (1 / 2), ∀ v : ℝ, |v| ≤ η → Ψ (x, v) ∈ range e := by
    obtain ⟨_, Y, -, hY, hsub, hY0, hXY⟩ := generalized_tube_lemma (hclc (1 / 2) (by norm_num))
      (isCompact_singleton (x := (0 : ℝ))) (he.isOpen_range.preimage hΨ.continuous) (fun x hx => by
        obtain ⟨x, v⟩ := x
        obtain rfl : v = 0 := hx.2
        obtain ⟨a, ha⟩ := (hΨe (x, 0)).2 rfl
        exact ⟨(a, 0), ha⟩)
    obtain ⟨η, hη, hηY⟩ := Metric.isOpen_iff.1 hY 0 (hY0 rfl)
    refine ⟨η / 2, half_pos hη, fun x hx v hv => hXY ⟨hsub hx, hηY ?_⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  let E : X → A × ℝ := (he.toOpenPartialHomeomorph e).symm
  have hEe : ∀ p, E (e p) = p := fun p => he.toOpenPartialHomeomorph_left_inv e
  have heE : ∀ y ∈ range e, e (E y) = y := by rintro _ ⟨p, rfl⟩; rw [hEe]
  have hEc : ContinuousOn E (range e) := by
    have h := (he.toOpenPartialHomeomorph e).continuousOn_symm
    simpa using h
  let f : (Fin n × I × Ioo (-1 : ℝ) 1) → ℝ → ℝ := fun x v => (E (Ψ (x, η * v))).2
  have hηv : ∀ v : ℝ, |v| ≤ 1 → |η * v| ≤ η := fun v hv => by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hv
  have hf0 : ∀ x ∈ cl (1 / 2), ∀ v : ℝ, |v| ≤ 1 → v ≠ 0 → f x v ≠ 0 := by
    intro x hx v hv hv0 h
    have h' := heE _ (hηe x hx _ (hηv v hv))
    have : Ψ (x, η * v) ∈ range e₀ := ⟨(E (Ψ (x, η * v))).1, by
      show e (_, (0 : ℝ)) = _
      rw [← h]
      exact h'⟩
    exact mul_ne_zero hη.ne' hv0 ((hΨe _).1 this)
  have hfc : ContinuousOn (fun y : (Fin n × I × Ioo (-1 : ℝ) 1) × ℝ => f y.1 y.2)
      (cl (1 / 2) ×ˢ Icc (-1) 1) :=
    (continuous_snd.comp_continuousOn (hEc.comp (hΨ.continuous.comp (by fun_prop)).continuousOn
      fun y hy => hηe _ hy.1 _ (hηv _ (abs_le.2 hy.2))))
  have hside' : ∀ k, ∃ g : ℝ, (g = 1 ∨ g = -1) ∧
      ∀ x ∈ cl (1 / 2), x.1 = k → ∀ v : ℝ, 0 < v → v ≤ 1 → 0 < f x (g * v) ∧ f x (g * -v) < 0 := by
    intro k
    let x₀ : (Fin n × I × Ioo (-1 : ℝ) 1) := (k, 0, ⟨0, by norm_num⟩)
    have hx₀ : x₀ ∈ cl (1 / 2) := ⟨trivial, trivial, by show |(0 : ℝ)| ≤ 1 / 2; norm_num⟩
    have hsame : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Icc (-1) 1 \ {0} →
        ∀ x ∈ cl (1 / 2), x.1 = k → ∀ v ∈ J, ∀ y ∈ cl (1 / 2), y.1 = k → ∀ v' ∈ J,
          0 < f x v → 0 < f y v' := by
      intro J hJ hJs x hx hxk v hv y hy hyk v' hv' hpos
      have hτ : IsPreconnected {τ : Ioo (-1 : ℝ) 1 | |(τ : ℝ)| ≤ 1 / 2} := by
        rw [← IsInducing.subtypeVal.isPreconnected_image]
        convert (isPreconnected_Icc : IsPreconnected (Icc (-(1 / 2) : ℝ) (1 / 2))) using 1
        ext t
        exact ⟨fun ⟨τ, hτ, e⟩ => e ▸ abs_le.1 hτ,
          fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
      have himg := (((isPreconnected_singleton (x := k)).prod
        ((isPreconnected_univ (α := I)).prod hτ)).prod hJ).image _ (hfc.mono fun y hy =>
          ⟨⟨trivial, hy.1.2⟩, (hJs hy.2).1⟩)
      by_contra! hle
      obtain ⟨y', hy', hy0⟩ := himg.Icc_subset
        (mem_image_of_mem _ (show (y, v') ∈ _ from ⟨⟨hyk, hy.2⟩, hv'⟩))
        (mem_image_of_mem _ (show (x, v) ∈ _ from ⟨⟨hxk, hx.2⟩, hv⟩)) ⟨hle, hpos.le⟩
      exact hf0 y'.1 ⟨trivial, hy'.1.2⟩ y'.2 (abs_le.2 (hJs hy'.2).1) (hJs hy'.2).2 hy0
    have hconst : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Icc (-1) 1 \ {0} →
        ∀ v₁ ∈ J, 0 < f x₀ v₁ → ∀ x ∈ cl (1 / 2), x.1 = k → ∀ v ∈ J, 0 < f x v :=
      fun J hJ hJs v₁ hv₁ h x hx hxk v hv => hsame J hJ hJs x₀ hx₀ rfl v₁ hv₁ x hx hxk v hv h
    have hconst' : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Icc (-1) 1 \ {0} →
        ∀ v₁ ∈ J, f x₀ v₁ < 0 → ∀ x ∈ cl (1 / 2), x.1 = k → ∀ v ∈ J, f x v < 0 :=
      fun J hJ hJs v₁ hv₁ h x hx hxk v hv =>
        (hf0 x hx v (abs_le.2 (hJs hv).1) (hJs hv).2).lt_or_gt.resolve_right fun hpos =>
          (hsame J hJ hJs x hx hxk v hv x₀ hx₀ rfl v₁ hv₁ hpos).not_gt h
    have hP : Ioc (0 : ℝ) 1 ⊆ Icc (-1) 1 \ {0} := fun v hv => ⟨⟨by linarith [hv.1], hv.2⟩, hv.1.ne'⟩
    have hN : Ico (-1 : ℝ) 0 ⊆ Icc (-1) 1 \ {0} := fun v hv =>
      ⟨⟨hv.1, by linarith [hv.2]⟩, hv.2.ne⟩
    have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
    have h2 : (-1 : ℝ) ∈ Ico (-1) 0 := ⟨le_rfl, by norm_num⟩
    -- both signs occur near the middle
    have hboth : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
        ∃ x ∈ cl (1 / 2), x.1 = k ∧ ∃ v : ℝ, |v| ≤ 1 ∧ v ≠ 0 ∧ 0 < sg * f x v := by
      intro sg hsg
      let O : Set ((Fin n × I × Ioo (-1 : ℝ) 1) × ℝ) :=
        {x | x.1.1 = k ∧ |(x.1.2.2 : ℝ)| < 1 / 2 ∧ |x.2| < η}
      have hO : IsOpen O :=
        ((isOpen_discrete {k}).preimage (continuous_fst.comp continuous_fst)).and
          ((isOpen_lt (by fun_prop) continuous_const).and
            (isOpen_lt (by fun_prop) continuous_const))
      have hN0 : e ⁻¹' (Ψ '' O) ∈ 𝓝 (ζ x₀, (0 : ℝ)) :=
        ((hΨ.isOpenMap O hO).preimage he.continuous).mem_nhds
          ⟨(x₀, 0), ⟨rfl, by show |(0 : ℝ)| < 1 / 2; norm_num, by simpa using hη⟩, (hζ x₀).symm⟩
      have hline : ∀ᶠ r in 𝓝 (0 : ℝ), (ζ x₀, sg * r) ∈ e ⁻¹' (Ψ '' O) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually hN0
      obtain ⟨r, ⟨⟨x, v⟩, ⟨hxk, hxτ, hxv⟩, hxe⟩, hr⟩ :=
        ((hline.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      have hE : f x (v / η) = sg * r := by
        show (E (Ψ (x, η * (v / η)))).2 = _
        rw [mul_div_cancel₀ _ hη.ne', hxe, hEe]
      have hv0 : v ≠ 0 := by
        rintro rfl
        obtain ⟨a, ha⟩ := (hΨe (x, 0)).2 rfl
        have := congrArg Prod.snd (he.injective (ha.trans hxe))
        rcases hsg with rfl | rfl <;> simp at this <;> linarith
      refine ⟨x, ⟨trivial, trivial, hxτ.le⟩, hxk, v / η, ?_, div_ne_zero hv0 hη.ne', ?_⟩
      · rw [abs_div, abs_of_pos hη, div_le_one hη]
        exact hxv.le
      · rw [hE, ← mul_assoc, hsg2, one_mul]
        exact hr
    rcases lt_or_gt_of_ne (hf0 x₀ hx₀ 1 (by simp) one_ne_zero) with hs | hs <;>
      rcases lt_or_gt_of_ne (hf0 x₀ hx₀ (-1) (by simp) (by norm_num)) with hs' | hs'
    · obtain ⟨x, hx, hxk, v, hv, hv0, hpos⟩ := hboth 1 (Or.inl rfl)
      rw [one_mul] at hpos
      rcases hv0.lt_or_gt with h | h
      · exact absurd hpos (hconst' _ isPreconnected_Ico hN _ h2 hs' x hx hxk v
          ⟨(abs_le.1 hv).1, h⟩).not_gt
      · exact absurd hpos (hconst' _ isPreconnected_Ioc hP _ h1 hs x hx hxk v
          ⟨h, (abs_le.1 hv).2⟩).not_gt
    · refine ⟨-1, Or.inr rfl, fun x hx hxk v h0 h1' => ⟨?_, ?_⟩⟩ <;>
        simp only [neg_one_mul, neg_neg]
      · exact hconst _ isPreconnected_Ico hN _ h2 hs' x hx hxk _ ⟨by linarith, by linarith⟩
      · exact hconst' _ isPreconnected_Ioc hP _ h1 hs x hx hxk _ ⟨h0, h1'⟩
    · refine ⟨1, Or.inl rfl, fun x hx hxk v h0 h1' => ⟨?_, ?_⟩⟩ <;> simp only [one_mul]
      · exact hconst _ isPreconnected_Ioc hP _ h1 hs x hx hxk _ ⟨h0, h1'⟩
      · exact hconst' _ isPreconnected_Ico hN _ h2 hs' x hx hxk _ ⟨by linarith, by linarith⟩
    · obtain ⟨x, hx, hxk, v, hv, hv0, hneg⟩ := hboth (-1) (Or.inr rfl)
      rw [neg_one_mul, neg_pos] at hneg
      rcases hv0.lt_or_gt with h | h
      · exact absurd hneg (hconst _ isPreconnected_Ico hN _ h2 hs' x hx hxk v
          ⟨(abs_le.1 hv).1, h⟩).not_gt
      · exact absurd hneg (hconst _ isPreconnected_Ioc hP _ h1 hs x hx hxk v
          ⟨h, (abs_le.1 hv).2⟩).not_gt
  choose g hg hgf using hside'
  let scale : (Fin n × I × Ioo (-1 : ℝ) 1) → ℝ → ℝ := fun x r => η * (g x.1 * r)
  have hgabs : ∀ k, |g k| = 1 := fun k => by rcases hg k with h | h <;> simp [h]
  have hscale : ∀ x r, |r| ≤ 1 → |scale x r| ≤ η := fun x r hr => by
    refine hηv _ ?_
    rw [abs_mul, hgabs, one_mul]
    exact hr
  -- the collar matched over the ends
  obtain ⟨K, hK0, hKΨ⟩ : ∃ K : A × ℝ ≃ₜ A × ℝ, (∀ a, K (a, 0) = (a, 0)) ∧
      ∀ x ∈ cl (1 / 3), ∀ r : ℝ, |r| ≤ 1 / 2 → e (K (ζ x, r)) = Ψ (x, scale x r) := by
    rcases isEmpty_or_nonempty (Fin n × I × Ioo (-1 : ℝ) 1) with hW | hW
    · exact ⟨Homeomorph.refl _, fun a => rfl, fun x => isEmptyElim x⟩
    let G : A → (Fin n × I × Ioo (-1 : ℝ) 1) := (hζemb.toOpenPartialHomeomorph ζ).symm
    have hGζ : ∀ x, G (ζ x) = x := fun x => hζemb.toOpenPartialHomeomorph_left_inv ζ
    have hGc : ContinuousOn G (range ζ) := by
      have h := (hζemb.toOpenPartialHomeomorph ζ).continuousOn_symm
      simpa using h
    let s : A × ℝ → A × ℝ := fun y => E (Ψ (G y.1, scale (G y.1) y.2))
    have hsζ : ∀ x r, s (ζ x, r) = E (Ψ (x, scale x r)) := fun x r => by simp only [s, hGζ]
    let Z : Set A := ζ '' cl (1 / 2)
    let Z₀ : Set A := ζ '' cl (1 / 3)
    have hZ : IsClosed Z := ((hclc _ (by norm_num)).image hζemb.continuous).isClosed
    have hZ₀ : IsClosed Z₀ := ((hclc _ (by norm_num)).image hζemb.continuous).isClosed
    have hgc : Continuous fun k : Fin n => g k := continuous_of_discreteTopology
    obtain ⟨K, hK0, hKs⟩ := exists_homeomorph_collar_match (s := s) hZ hZ₀ (by
        refine interior_maximal (t := ζ '' op (1 / 2)) (image_mono ?_) (hζemb.isOpenMap _ (hopo _))
          |>.trans' (image_mono ?_)
        · exact fun x hx => ⟨trivial, trivial, (show |(x.2.2 : ℝ)| < 1 / 2 from hx).le⟩
        · exact fun x hx => (show |(x.2.2 : ℝ)| ≤ 1 / 3 from hx.2.2).trans_lt (by norm_num))
      (by
        refine hEc.comp (hΨ.continuous.comp_continuousOn ?_) ?_
        · have hG' : ContinuousOn (fun y : A × ℝ => G y.1) (Z ×ˢ Icc (-1) 1) :=
            hGc.comp continuousOn_fst fun y hy => image_subset_range _ _ hy.1
          exact hG'.prodMk (continuousOn_const.mul
            (((hgc.comp continuous_fst).comp_continuousOn hG').mul continuousOn_snd))
        · rintro ⟨_, r⟩ ⟨⟨x, hx, rfl⟩, hr⟩
          simp only [hGζ]
          exact hηe x hx _ (hscale x r (abs_le.2 hr)))
      (by
        rintro ⟨_, r⟩ ⟨⟨x, hx, rfl⟩, hr⟩ ⟨_, r'⟩ ⟨⟨x', hx', rfl⟩, hr'⟩ h
        rw [hsζ, hsζ] at h
        have h' := congrArg e h
        rw [heE _ (hηe x hx _ (hscale x r (abs_le.2 hr))),
          heE _ (hηe x' hx' _ (hscale x' r' (abs_le.2 hr')))] at h'
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (hΨi h')
        have : g x.1 ≠ 0 := fun h0 => by simpa [h0] using hgabs x.1
        rw [mul_left_cancel₀ this (mul_left_cancel₀ hη.ne' h2)])
      (by
        let O : Set ((Fin n × I × Ioo (-1 : ℝ) 1) × ℝ) :=
          (fun y : (Fin n × I × Ioo (-1 : ℝ) 1) × ℝ => (y.1, scale y.1 y.2)) ''
            ((ζ ⁻¹' interior Z) ×ˢ Ioo (-1) 1)
        have hO : IsOpen O := by
          rw [show O = {y | ζ y.1 ∈ interior Z ∧ y.2 * (g y.1.1 / η) ∈ Ioo (-1 : ℝ) 1} from ?_]
          · exact (isOpen_interior.preimage (hζemb.continuous.comp continuous_fst)).inter
              (isOpen_Ioo.preimage (continuous_snd.mul (((hgc.comp continuous_fst).comp
                continuous_fst).div_const η)))
          · ext ⟨x, v⟩
            have hgg : g x.1 * g x.1 = 1 := by rcases hg x.1 with h | h <;> simp [h]
            constructor
            · rintro ⟨⟨x', r⟩, ⟨hx, hr⟩, h⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              refine ⟨hx, ?_⟩
              show η * (g x'.1 * r) * (g x'.1 / η) ∈ _
              rw [show η * (g x'.1 * r) * (g x'.1 / η) = r by
                field_simp
                linear_combination r * hgg]
              exact hr
            · rintro ⟨hx, hr⟩
              exact ⟨(x, v * (g x.1 / η)), ⟨hx, hr⟩, Prod.ext rfl (by
                show η * (g x.1 * (v * (g x.1 / η))) = v
                field_simp
                linear_combination v * hgg)⟩
        rw [show s '' (interior Z ×ˢ Ioo (-1) 1) = e ⁻¹' (Ψ '' O) from ?_]
        · exact (hΨ.isOpenMap _ hO).preimage he.continuous
        ext p
        constructor
        · rintro ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
          obtain ⟨x, hx, rfl⟩ := interior_subset ha
          refine ⟨(x, scale x r), ⟨(x, r), ⟨ha, hr⟩, rfl⟩, ?_⟩
          rw [hsζ, heE _ (hηe x hx _ (hscale x r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)))]
        · rintro ⟨_, ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩, h⟩
          exact ⟨(ζ x, r), ⟨hx, hr⟩, by rw [hsζ, h, hEe]⟩)
      (by
        rintro _ ⟨x, hx, rfl⟩
        rw [hsζ, show scale x 0 = 0 by simp [scale], ← hζ x]
        exact hEe (ζ x, 0))
      (by
        rintro ⟨_, r⟩ ⟨⟨x, hx, rfl⟩, hr⟩
        simp only [hsζ]
        constructor <;> intro h
        · exact (hgf x.1 x hx rfl r h hr.2).1
        · have := (hgf x.1 x hx rfl (-r) (by linarith) (by linarith [hr.1])).2
          rwa [neg_neg] at this)
    refine ⟨K, hK0, fun x hx r hr => ?_⟩
    rw [hKs _ (mem_image_of_mem ζ hx) r hr, hsζ, heE]
    exact hηe x ⟨trivial, trivial, (show |(x.2.2 : ℝ)| ≤ 1 / 3 from hx.2.2).trans (by norm_num)⟩
      _ (hscale x r (by linarith))
  have hQc : IsCompact Q := isCompact_iff_compactSpace.2 φ.compactSpace
  let Qa : Set A := e₀ ⁻¹' Q
  have hQa : IsClosed Qa := hQc.isClosed.preimage he₀.continuous
  have hslab : ∀ (x : (Fin n × I × Ioo (-1 : ℝ) 1)) v, Ψ (x, v) ∈ D.cut ↔
      height (w x.1).2 + x.2.2 ∉ Ioo (-1 : ℝ) 1 := fun x v => slab_mem_cut_iff _ _
  have hcore : ∀ x ∈ op (1 / 3), Ψ (x, 0) ∈ D.cut → ζ x ∈ Qa := by
    rintro ⟨k, u, τ⟩ hx hcut
    let S : Set ℝ := {τ : ℝ | |τ| < 1 / 3 ∧ height (w k).2 + τ ∉ Ioo (-1 : ℝ) 1}
    let F : I × ℝ → X := fun p => D.slab (w k).1 (α k p.1, height (w k).2 + p.2)
    have hF : IsPreconnected (F '' (univ ×ˢ S)) :=
      (isPreconnected_univ.prod (isPreconnected_window _)).image F
        ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)).continuousOn
    have hsub : F '' (univ ×ˢ S) ⊆ range e₀ ∩ D.cut := by
      rintro _ ⟨⟨u', τ'⟩, ⟨-, hτ'⟩, rfl⟩
      refine ⟨(hUiff k _ (hαU k (mem_range_self u')) _ ?_).2 (mem_range_self u'),
        (slab_mem_cut_iff _ _).2 hτ'.2⟩
      rw [add_sub_cancel_left]
      linarith [hτ'.1]
    have h0 : D.side (w k).1 (w k).2 (α k u) ∈ F '' (univ ×ˢ S) :=
      ⟨(u, 0), ⟨trivial, by simp only [S, mem_ofPred_eq, abs_zero, add_zero]; exact
        ⟨by norm_num, by cases (w k).2 <;> norm_num [height]⟩⟩, by simp [F, side]⟩
    have := (hF.subset_connectedComponentIn h0 hsub) (show e₀ (ζ (k, u, τ)) ∈ F '' (univ ×ˢ S) from
      ⟨(u, τ), ⟨trivial, hx, (hslab (k, u, τ) 0).1 hcut⟩, by rw [hζ]; simp [F, Ψ, hψ0]⟩)
    rwa [connectedComponentIn_eq (x := x₀) (hQ.symm ▸ hαQ k u) |>.symm, hQ] at this
  let Qm : Set A := Qa \ ζ '' op (1 / 3)
  have hQm : IsCompact Qm := (hQa.sdiff (hζemb.isOpenMap _ (hopo _))).isCompact
  have hmid : ∀ a ∈ Qm, e₀ a ∈ interior D.cut := by
    intro a ha
    refine mem_interior_iff_mem_nhds.2 (cut_mem_nhds fun i hi => ha.2 ?_)
    obtain ⟨b, z, hz⟩ := exists_side_eq_of_mem (hQsub ha.1).2 hi
    obtain ⟨k, hk, u, rfl⟩ := hside _ ha.1 i b z hz
    refine ⟨(k, u, ⟨0, by norm_num⟩), by show |(0 : ℝ)| < 1 / 3; norm_num, he₀.injective ?_⟩
    rw [hζ, ← hz]
    simp [Ψ, hψ0, hk, side]
  obtain ⟨δ, hδ, hδ2, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ a ∈ Qm, ∀ r : ℝ, |r| < δ → e (K (a, r)) ∈ interior D.cut := by
    obtain ⟨_, Y, -, hY, hsub, hY0, hXY⟩ := generalized_tube_lemma hQm
      (isCompact_singleton (x := (0 : ℝ)))
      (isOpen_interior.preimage (he.continuous.comp K.continuous)) (fun x hx => by
        obtain ⟨a, r⟩ := x
        obtain rfl : r = 0 := hx.2
        rw [mem_preimage, Function.comp_apply, hK0]
        exact hmid a hx.1)
    obtain ⟨δ, hδ, hδY⟩ := Metric.isOpen_iff.1 hY 0 (hY0 rfl)
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun a ha r hr =>
      hXY (a := (a, r)) ⟨hsub ha, hδY ?_⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact hr.trans_le (min_le_left _ _)
  have hin : ∀ a ∈ Qa, ∀ r : ℝ, |r| < δ → e (K (a, r)) ∈ D.cut := by
    intro a ha r hr
    by_cases h : a ∈ ζ '' op (1 / 3)
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hKΨ x ⟨trivial, trivial, show |(x.2.2 : ℝ)| ≤ 1 / 3 from le_of_lt hx⟩ r (by linarith)]
      have := (hQsub ha).2
      rw [hζ] at this
      exact (hslab x _).2 ((hslab x 0).1 this)
    · exact interior_subset (hδm a ⟨ha, h⟩ r hr)
  -- the disc times the line
  obtain ⟨L, hL, hLr, hL0⟩ := exists_line_squeeze hδ
  have hφA : ∀ z, ∃ a, e₀ a = φ z := fun z => (hQsub (φ z).2).1
  choose φA hφA using hφA
  have hφAe : IsEmbedding φA := IsEmbedding.of_comp
    (he₀.continuous_iff.2 (by
      rw [show e₀ ∘ φA = fun z => (φ z : X) from funext hφA]
      exact continuous_subtype_val.comp φ.continuous)) he₀.continuous
    (by rw [show e₀ ∘ φA = fun z => (φ z : X) from funext hφA]
        exact IsEmbedding.subtypeVal.comp φ.isEmbedding)
  let c : closedBall (0 : ℂ) 1 × ℝ → X := fun p => e (K (φA p.1, L p.2))
  have hc : IsEmbedding c :=
    he.isEmbedding.comp (K.isEmbedding.comp (hφAe.prodMap hL.isEmbedding))
  have hrange : range c = (fun p => e (K p)) '' (Qa ×ˢ Ioo (-δ) δ) := by
    rw [← hLr, show Qa = range φA from ?_, ← range_prodMap, ← range_comp]
    · rfl
    ext a
    refine ⟨fun ha => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := φ.surjective ⟨e₀ a, ha⟩
      exact ⟨z, he₀.injective (by rw [hφA, hz])⟩
    · rintro ⟨z, rfl⟩
      show e₀ (φA z) ∈ Q
      rw [hφA]
      exact (φ z).2
  have hmidc : (range fun z => c (z, 0)) = Q := by
    have : (fun z => c (z, 0)) = fun z => (φ z : X) := funext fun z => by
      simp only [c, hL0, hK0]
      exact hφA z
    rw [this, show (fun z => (φ z : X)) = Subtype.val ∘ φ from rfl, range_comp,
      φ.surjective.range_eq, image_univ, Subtype.range_coe]
  refine ⟨c, hc, ?_, ?_, hmidc⟩
  · have hpre : IsPreconnected (range c) := by
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_range hc.continuous
    have hx₀' : x₀ ∈ range c := by
      have hmem : x₀ ∈ Q := hQ ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1
        (hQ.symm ▸ ⟨_, (φ z₀).2⟩))
      obtain ⟨z, hz⟩ := hmidc.symm.subset hmem
      exact ⟨(z, 0), hz⟩
    refine hpre.subset_connectedComponentIn hx₀' (hrange ▸ ?_)
    rintro _ ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
    exact hin a ha r (abs_lt.2 hr)
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨y, hy⟩ hyc
    rw [mem_preimage, hrange] at hyc
    obtain ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩ := hyc
    have hr' : |r| < δ := abs_lt.2 hr
    rw [hrange]
    by_cases h : a ∈ ζ '' op (1 / 3)
    · obtain ⟨x, hx, rfl⟩ := h
      let O : Set ((Fin n × I × Ioo (-1 : ℝ) 1) × ℝ) :=
        {y | |(y.1.2.2 : ℝ)| < 1 / 3 ∧ |y.2| < η * δ}
      have hO : IsOpen O := (isOpen_lt (by fun_prop) continuous_const).and
        (isOpen_lt (by fun_prop) continuous_const)
      have hxy : e (K (ζ x, r)) ∈ Ψ '' O := by
        rw [hKΨ x ⟨trivial, trivial, show |(x.2.2 : ℝ)| ≤ 1 / 3 from le_of_lt hx⟩ r (by linarith)]
        refine ⟨(x, scale x r), ⟨hx, ?_⟩, rfl⟩
        show |η * (g x.1 * r)| < η * δ
        rw [abs_mul, abs_mul, hgabs, one_mul, abs_of_pos hη]
        exact mul_lt_mul_of_pos_left hr' hη
      refine mem_of_superset (((hΨ.isOpenMap _ hO).preimage continuous_subtype_val).mem_nhds hxy) ?_
      rintro ⟨_, hy'⟩ ⟨⟨x', v⟩, ⟨hτ, hv⟩, rfl⟩
      have hgg : g x'.1 * g x'.1 = 1 := by rcases hg x'.1 with h | h <;> simp [h]
      have hr1 : |v * (g x'.1 / η)| < δ := by
        rw [abs_mul, abs_div, hgabs, abs_of_pos hη, mul_one_div, div_lt_iff₀ hη]
        linarith
      refine ⟨(ζ x', v * (g x'.1 / η)), ⟨hcore x' hτ ((hslab x' 0).2 ((hslab x' v).1 hy')),
        abs_lt.1 hr1⟩, ?_⟩
      show e (K _) = Ψ (x', v)
      rw [hKΨ x' ⟨trivial, trivial, show |(x'.2.2 : ℝ)| ≤ 1 / 3 from le_of_lt hτ⟩ _ (by linarith),
        show scale x' (v * (g x'.1 / η)) = v by
          show η * (g x'.1 * (v * (g x'.1 / η))) = v
          field_simp
          linear_combination v * hgg]
    · let O : Set A := e₀ ⁻¹' interior D.cut
      have haO : a ∈ O := hmid a ⟨ha, h⟩
      have hOo : IsOpen O := isOpen_interior.preimage he₀.continuous
      let C : Set A := connectedComponentIn O a
      have hCQ : C ⊆ Qa := by
        intro b hb
        have hpre : IsPreconnected (e₀ '' C) :=
          isPreconnected_connectedComponentIn.image _ he₀.continuous.continuousOn
        have := hpre.subset_connectedComponentIn
          (mem_image_of_mem e₀ (mem_connectedComponentIn haO))
          (show e₀ '' C ⊆ range e₀ ∩ D.cut by
            rintro _ ⟨b, hb, rfl⟩
            exact ⟨mem_range_self b, interior_subset (connectedComponentIn_subset O a hb : b ∈ O)⟩)
          (mem_image_of_mem e₀ hb)
        have hae : e₀ a ∈ connectedComponentIn (range e₀ ∩ D.cut) x₀ := hQ.symm ▸ ha
        rwa [← connectedComponentIn_eq hae, hQ] at this
      have hN : IsOpen ((fun p => e (K p)) '' (C ×ˢ Ioo (-δ) δ)) :=
        (he.comp K.isOpenEmbedding).isOpenMap _ (hOo.connectedComponentIn.prod isOpen_Ioo)
      refine mem_of_superset ((hN.preimage continuous_subtype_val).mem_nhds
        (mem_image_of_mem _ (mk_mem_prod (mem_connectedComponentIn haO) hr))) ?_
      rintro ⟨_, -⟩ ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hCQ hp.1, hp.2⟩, rfl⟩

end DiscSystem

end SkeinStructure.Guts

end
