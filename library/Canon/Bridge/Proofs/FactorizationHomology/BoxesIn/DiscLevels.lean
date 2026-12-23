import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Levels

/-!
# Levels of chains of disjoint boxes in nested discs

An open set with a point, its centre, is conical if it can be scaled towards the centre so that the
flats are preserved.  Enlarging a conical set to one with the same centre is a weak equivalence of
levels of chains of disjoint boxes.

## Main definitions

* `FactorizationHomology.ConicalScaling`: the scalings of a set towards a centre.

## Main results

* `FactorizationHomology.ConicalScaling.isWeakEquivalence_level`
-/

open CategoryTheory Set InfinityCat Topology
open Canon (IsWeakEquivalence ChainLevel)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

/-- If both composites of three maps in a row are weak equivalences, so is the map in the middle. -/
theorem isWeakEquivalence_of_composites {W X Y Z : SSet} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    (hfg : IsWeakEquivalence (f ≫ g)) (hgh : IsWeakEquivalence (g ≫ h)) :
    IsWeakEquivalence g := by
  refine fun K hK => ⟨fun x y e => (hfg K hK).1 ?_, fun y => ?_⟩
  · rw [MonoidalClosed.pre_map, NatTrans.comp_app, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, e]
  · obtain ⟨x, hx⟩ := (hgh K hK).2 y
    rw [MonoidalClosed.pre_map, NatTrans.comp_app, SSet.mapπ₀_comp_apply] at hx
    exact ⟨_, hx⟩

variable {n : ℕ} (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))

/-- A *scaling* of a set `V` in `ℝⁿ` towards a point `p`, its centre: the points of `V` have a
distance from the centre, which is multiplied by `t` under the scaling by `t`, and scaling preserves
the flats. -/
structure ConicalScaling (V : Set (Fin n → ℝ)) (p : Fin n → ℝ) where
  /-- The distance from the centre. -/
  radius : V → ℝ
  continuous_radius : Continuous radius
  radius_nonneg : ∀ x, 0 ≤ radius x
  mem : p ∈ V
  radius_centre : radius ⟨p, mem⟩ = 0
  exists_subset : ∀ W, IsOpen W → p ∈ W → ∃ s > 0, ∀ x : V, radius x < s → x.1 ∈ W
  /-- The scaling by a number. -/
  scale : Ioc (0 : ℝ) 1 → V → V
  continuous_scale : Continuous fun q : Ioc (0 : ℝ) 1 × V => scale q.1 q.2
  scale_one : ∀ x, scale 1 x = x
  injective_scale : ∀ t, Function.Injective (scale t)
  radius_scale : ∀ t x, radius (scale t x) = t * radius x
  mem_flat_iff : ∀ t x, ∀ T ∈ 𝒯, (∀ d ∈ T, (scale t x).1 d ∈ S d) ↔ ∀ d ∈ T, x.1 d ∈ S d

variable {S 𝒯}

namespace ConicalScaling

/-- Coordinates in a convex set in which the flats are cones scale a set. -/
def ofConvex {V K : Set (Fin n → ℝ)} (e : V ≃ₜ K) (hK : Convex ℝ K) {p : Fin n → ℝ} (hp : p ∈ V)
    (he : ∀ t : ℝ, 0 < t → ∀ x y : V, (e y : Fin n → ℝ) = e ⟨p, hp⟩ + t • (e x - e ⟨p, hp⟩) →
      ∀ T ∈ 𝒯, (∀ d ∈ T, y.1 d ∈ S d) ↔ ∀ d ∈ T, x.1 d ∈ S d) : ConicalScaling S 𝒯 V p :=
  let f : V → Fin n → ℝ := fun x => e x - e ⟨p, hp⟩
  have hf : Continuous f := (continuous_subtype_val.comp e.continuous).sub continuous_const
  let g (t : Ioc (0 : ℝ) 1) (x : V) : K :=
    ⟨e ⟨p, hp⟩ + (t : ℝ) • f x, hK.add_smul_sub_mem (e _).2 (e x).2 ⟨t.2.1.le, t.2.2⟩⟩
  { radius := fun x => ‖f x‖
    continuous_radius := hf.norm
    radius_nonneg := fun _ => norm_nonneg _
    mem := hp
    radius_centre := by simp [f]
    exists_subset := fun W hW hpW => by
      obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.1 ((hW.preimage
        (continuous_subtype_val.comp e.symm.continuous)).mem_nhds
          (show e ⟨p, hp⟩ ∈ _ from show (e.symm _).1 ∈ W by rwa [e.symm_apply_apply]))
      refine ⟨s, hs, fun x hx => ?_⟩
      have := h (show e x ∈ _ from (dist_eq_norm (e x : Fin n → ℝ) _).trans_lt hx)
      rwa [mem_preimage, Function.comp_apply, e.symm_apply_apply] at this
    scale := fun t x => e.symm (g t x)
    continuous_scale := e.symm.continuous.comp ((continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).smul (hf.comp continuous_snd))).subtype_mk _)
    scale_one := fun x => e.injective (by simp [g, f])
    injective_scale := fun t x y h => e.injective (Subtype.ext (sub_left_injective
      (smul_right_injective _ t.2.1.ne' (add_left_cancel
        (congrArg Subtype.val (e.symm.injective h))))))
    radius_scale := fun t x => by
      simp [f, g, norm_smul, abs_of_pos t.2.1]
    mem_flat_iff := fun t x => he t t.2.1 x _ (by rw [e.apply_symm_apply]) }

variable {U V : Set (Fin n → ℝ)} {p : Fin n → ℝ} (c : ConicalScaling S 𝒯 V p) {s : ℝ}

/-- The points at a distance less than `s` from the centre. -/
def ball (s : ℝ) : Set (Fin n → ℝ) :=
  Subtype.val '' {x : V | c.radius x < s}

theorem isOpen_ball (hV : IsOpen V) : IsOpen (c.ball s) :=
  hV.isOpenMap_subtype_val _ (isOpen_lt c.continuous_radius continuous_const)

theorem ball_subset : c.ball s ⊆ V :=
  Subtype.coe_image_subset _ _

theorem mem_ball_iff (x : V) : x.1 ∈ c.ball s ↔ c.radius x < s := by
  simp [ball]

/-- Around the centre there are small balls. -/
theorem exists_ball_subset (hU : IsOpen U) (hp : p ∈ U) : ∃ s > 0, c.ball s ⊆ U := by
  obtain ⟨s, hs, h⟩ := c.exists_subset U hU hp
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- The factor by which a point at distance `r` is squeezed. -/
theorem squeeze_mem {r t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (1 + t * r / s)⁻¹ ∈ Ioc (0 : ℝ) 1 := by
  have h : 1 ≤ 1 + t * r / s := le_add_of_nonneg_right (by positivity)
  exact ⟨inv_pos.2 (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

/-- The set squeezed towards its centre. -/
def squeeze (hs : 0 < s) (t : I) (x : V) : V :=
  c.scale ⟨(1 + t * c.radius x / s)⁻¹, squeeze_mem hs t.2.1 (c.radius_nonneg x)⟩ x

theorem radius_squeeze (hs : 0 < s) (t : I) (x : V) :
    c.radius (c.squeeze hs t x) = c.radius x / (1 + t * c.radius x / s) := by
  rw [squeeze, c.radius_scale, inv_mul_eq_div]

theorem injective_squeeze (hs : 0 < s) (t : I) : Function.Injective (c.squeeze hs t) := by
  intro x y h
  have h₁ := congrArg c.radius h
  rw [c.radius_squeeze hs, c.radius_squeeze hs] at h₁
  have hp (x : V) : 0 < 1 + t * c.radius x / s := by
    have := c.radius_nonneg x
    have := t.2.1
    positivity
  rw [div_eq_div_iff (hp x).ne' (hp y).ne'] at h₁
  have h₂ : c.radius x = c.radius y := by
    have e : c.radius x * (1 + t * c.radius y / s) =
      c.radius x + c.radius x * c.radius y * t / s := by ring
    have e' : c.radius y * (1 + t * c.radius x / s) =
      c.radius y + c.radius x * c.radius y * t / s := by ring
    linarith
  simp only [squeeze, h₂] at h
  exact c.injective_scale _ h

variable {L : Set (RnBox n)} (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)

include hL honce

/-- Small balls have the levels of the whole set. -/
theorem isWeakEquivalence_level_ball (hV : IsOpen V) (hs : 0 < s) (k : ℕ) :
    IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L (c.ball_subset (s := s)) k) := by
  classical
  let h : I × (Fin n → ℝ) → Fin n → ℝ := fun q =>
    if hq : q.2 ∈ V then (c.squeeze hs q.1 ⟨q.2, hq⟩).1 else q.2
  have hh : ∀ (t : I) (x : V), h (t, x.1) = (c.squeeze hs t x).1 := fun t x => dif_pos x.2
  refine BoxesInOne.isWeakEquivalence_level_of_isotopy hL honce (P := {c.ball s})
    image_singleton.symm _ (by rintro _ rfl; exact c.isOpen_ball hV) hV h ?_ ?_ ?_ ?_ ?_ ?_ ?_ k
  · rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous fun q : (univ ×ˢ V : Set (I × (Fin n → ℝ))) => (⟨q.1.2, q.2.2⟩ : V) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have h₂ : Continuous fun q : (univ ×ˢ V : Set (I × (Fin n → ℝ))) =>
        (1 + (q.1.1 : ℝ) * c.radius ⟨q.1.2, q.2.2⟩ / s)⁻¹ :=
      (continuous_const.add (((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).mul (c.continuous_radius.comp h₁)).div_const
          _)).inv₀ fun q => (add_pos_of_pos_of_nonneg one_pos
            (div_nonneg (mul_nonneg q.1.1.2.1 (c.radius_nonneg _)) hs.le)).ne'
    exact (continuous_subtype_val.comp (c.continuous_scale.comp ((h₂.subtype_mk fun q =>
      squeeze_mem hs q.1.1.2.1 (c.radius_nonneg _)).prodMk h₁))).congr
        fun q => (hh q.1.1 ⟨q.1.2, q.2.2⟩).symm
  · intro x hx
    rw [hh 0 ⟨x, hx⟩]
    simp [squeeze, c.scale_one]
  · intro t x hx y hy hxy
    exact congrArg Subtype.val (c.injective_squeeze hs t
      (Subtype.ext ((hh t ⟨x, hx⟩).symm.trans (hxy.trans (hh t ⟨y, hy⟩)))))
  · intro t x hx T hT
    rw [hh t ⟨x, hx⟩]
    exact c.mem_flat_iff _ ⟨x, hx⟩ T hT
  · intro t x hx
    show h (t, x) ∈ V
    rw [hh t ⟨x, hx⟩]
    exact Subtype.coe_prop _
  · rintro t _ rfl x hx
    show h (t, x) ∈ _
    have hx' := (c.mem_ball_iff ⟨x, c.ball_subset hx⟩).1 hx
    have hr := c.radius_nonneg ⟨x, c.ball_subset hx⟩
    rw [hh t ⟨x, c.ball_subset hx⟩, mem_ball_iff, squeeze, c.radius_scale]
    exact (mul_le_of_le_one_left hr (squeeze_mem hs t.2.1 hr).2).trans_lt hx'
  · refine fun F _ hF => ⟨_, rfl, fun x hx => ?_⟩
    have hr := c.radius_nonneg ⟨x, hF hx⟩
    show h (1, x) ∈ _
    rw [hh 1 ⟨x, hF hx⟩, mem_ball_iff, c.radius_squeeze hs, Set.Icc.coe_one,
      div_lt_iff₀ (by positivity)]
    have : s * (1 + 1 * c.radius ⟨x, hF hx⟩ / s) = s + c.radius ⟨x, hF hx⟩ := by field_simp
    rw [this]
    linarith

/-- **Enlarging a conical set to one with the same centre is a weak equivalence of levels.** -/
theorem isWeakEquivalence_level (c : ConicalScaling S 𝒯 U p) (c' : ConicalScaling S 𝒯 V p)
    (h : U ⊆ V) (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k) := by
  obtain ⟨s, hs, hsU⟩ := c'.exists_ball_subset hU c.mem
  obtain ⟨t, ht, htV⟩ := c.exists_ball_subset (c'.isOpen_ball hV)
    ((c'.mem_ball_iff ⟨p, c'.mem⟩).2 (by rwa [c'.radius_centre]))
  let g {U V : Set (Fin n → ℝ)} (h : U ⊆ V) := BoxesInOne.levelMap S 𝒯 L h k
  have hfg : IsWeakEquivalence (g htV ≫ g hsU) := c.isWeakEquivalence_level_ball hL honce hU ht k
  have hgh : IsWeakEquivalence (g hsU ≫ g h) := c'.isWeakEquivalence_level_ball hL honce hV hs k
  exact (isWeakEquivalence_of_composites hfg hgh).comp_iff_right.1 hgh

end ConicalScaling

end FactorizationHomology
