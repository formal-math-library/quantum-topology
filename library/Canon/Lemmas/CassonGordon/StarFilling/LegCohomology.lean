/-
The rational cohomology of a leg of a star.
-/
import Canon.Lemmas.CassonGordon.Gadget.Leg
import Canon.Lemmas.CassonGordon.StarFilling.Covered

/-!
# The rational cohomology of a leg of a star

The image of the plane of a leg under a map whose fibres are the orbits of the kernel of the
character has no rational cohomology in degrees one and two, the image of a small ball round the
corner none in degree one, and that of an outer part `R < |z₂|` is read by the loop round `z₂`.

## Main results

* `CassonGordon.Leg.cocyclesOn_range_le`: the whole leg.
* `CassonGordon.Leg.cocyclesOn_image_inner_le`: the corner.
* `CassonGordon.Leg.mem_coboundariesOn_image_outer`, `CassonGordon.Leg.loopValue_eq_of_snd_eq`:
  the outer part.
-/

open Set Function Topology AlgebraicTopology
open Knot.CassonGordon.SquareSurface

noncomputable section

namespace CassonGordon.Leg

variable {G : Type} [CommGroup G] {L : Leg G}

/-- The second coordinate is real linear. -/
theorem snd_add_smul (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 4)) :
    snd (a • v + b • w) = a • snd v + b • snd w := by
  simp [snd, map_add, map_smul]

/-- A vector with nonzero second coordinate is not the origin. -/
theorem ne_zero_of_snd_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : snd v ≠ 0) : v ≠ 0 :=
  fun e => hv (by rw [e]; simp [snd])

/-- The part of the plane with long second coordinate. -/
def outer (L : Leg G) (R : ℝ) : Set L.Plane := {v | R < ‖snd (v : EuclideanSpace ℝ (Fin 4))‖}

/-- The part of the plane near the origin. -/
def inner (L : Leg G) (ε : ℝ) : Set L.Plane := {v | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < ε}

/-- The loop `z ↦ (a z, c z ^ n)` in the plane, for `c ≠ 0`. -/
def planeLoop (L : Leg G) (a : ℂ → ℂ) (ha : Continuous a) (c : ℂ) (hc : c ≠ 0) (n : ℤ) :
    C(Circle, L.Plane) :=
  ⟨fun z => ⟨pairEquiv (a z, c * (z : ℂ) ^ n), Or.inl (ne_zero_of_snd_ne_zero (by
    rw [snd_pairEquiv]
    exact mul_ne_zero hc (zpow_ne_zero _ (Circle.coe_ne_zero z))))⟩, by
    refine Continuous.subtype_mk (pairEquiv.continuous.comp ((ha.comp continuous_subtype_val).prodMk
      (continuous_const.mul ?_))) _
    exact (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).zpow₀ _
      fun z => Or.inl (Circle.coe_ne_zero z)⟩

variable {X : Type} [TopologicalSpace X] (P : C(L.Plane, X)) (hP : IsLocalHomeomorph P)
  (hfib : ∀ v v', P v = P v' ↔ ∃ h ∈ L.char.ker, h • v' = v)

include hfib in
/-- The preimage of the image of an invariant part. -/
theorem preimage_image_eq {T : Set L.Plane}
    (hT : ∀ (h : Multiplicative (ZMod L.order)), ∀ v ∈ T, h • v ∈ T) : P ⁻¹' (P '' T) = T :=
  subset_antisymm (fun v ⟨w, hw, e⟩ => by
    obtain ⟨h, -, rfl⟩ := (hfib v w).1 e.symm
    exact hT _ w hw) (subset_preimage_image _ _)

/-- The outer part is invariant. -/
theorem smul_mem_outer (R : ℝ) (h : Multiplicative (ZMod L.order)) (v : L.Plane)
    (hv : v ∈ L.outer R) : h • v ∈ L.outer R := by
  show R < ‖snd ((h • v : L.Plane) : EuclideanSpace ℝ (Fin 4))‖
  rw [coe_smul, snd_rot, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  exact hv

/-- The inner part is invariant. -/
theorem smul_mem_inner (ε : ℝ) (h : Multiplicative (ZMod L.order)) (v : L.Plane)
    (hv : v ∈ L.inner ε) : h • v ∈ L.inner ε := by
  show ‖((h • v : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ < ε
  rw [coe_smul, LinearIsometryEquiv.norm_map]
  exact hv

/-- If the order is not one the plane is the punctured space. -/
def planeHomeomorph (hN : L.order ≠ 1) :
    L.Plane ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  Homeomorph.setCongr (s := (L.points : Set (EuclideanSpace ℝ (Fin 4)))) (Set.ext fun _ =>
    ⟨fun hv => hv.resolve_right hN, fun hv => Or.inl hv⟩)

/-- The plane has no cohomology in degrees one and two. -/
theorem exists_primitive_plane (hN : L.order ≠ 1) {j : ℕ} (hj : j = 0 ∨ j = 1)
    {φ : singularCochain L.Plane ℚ (j + 1)}
    (hφ : φ ∈ singularCocyclesB ℚ L.Plane ℚ (j + 1)) :
    ∃ b, φ = singularCoboundary ℚ L.Plane ℚ j b := by
  have := subsingleton_singularCohomology_compl_zero (j := j + 1) (by omega)
  have hzero : ∀ c : singularCohomologyB ℚ L.Plane ℚ (j + 1), c = 0 := fun c => by
    have h : singularCohomologyB.map ℚ ℚ (j + 1) (ContinuousMap.id L.Plane) c = c := by
      rw [singularCohomologyB.map_id, LinearMap.id_apply]
    rw [show ContinuousMap.id L.Plane =
      (⟨(planeHomeomorph hN).symm, (planeHomeomorph hN).symm.continuous⟩ :
        C(↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))), L.Plane)).comp
        ⟨planeHomeomorph hN, (planeHomeomorph hN).continuous⟩ from
        ContinuousMap.ext fun v => ((planeHomeomorph hN).symm_apply_apply v).symm,
      singularCohomologyB.map_comp, LinearMap.comp_apply,
      @Subsingleton.elim _ this (singularCohomologyB.map ℚ ℚ (j + 1) _ c) 0, map_zero] at h
    exact h.symm
  have hz := hzero (Submodule.Quotient.mk ⟨φ, hφ⟩)
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hz)
  exact ⟨b, hb.symm⟩

include hP hfib in
/-- **The leg has no cohomology in degrees one and two.** -/
theorem cocyclesOn_range_le (hN : L.order ≠ 1) {j : ℕ} (hj : j = 0 ∨ j = 1) :
    cocyclesOn (range P) (j + 1) ≤ coboundariesOn (range P) (j + 1) := fun η hη => by
  obtain ⟨b, hb⟩ := exists_primitive_plane hN hj
    (singularCochainMap_mem_cocyclesB P mem_range_self hη)
  refine mem_coboundariesOn_of_covered L.char.ker P hP hfib subset_rfl ⟨b, ?_⟩
  rw [hb, sub_self]
  exact isVanishingOn_zero _ _

include hP hfib in
/-- **The corner has no first cohomology.** -/
theorem cocyclesOn_image_inner_le (hN : L.order ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    cocyclesOn (P '' L.inner ε) 1 ≤ coboundariesOn (P '' L.inner ε) 1 := fun η hη => by
  have hpre := preimage_image_eq P hfib (T := L.inner ε) (smul_mem_inner ε)
  refine mem_coboundariesOn_of_covered L.char.ker P hP hfib (image_subset_range _ _) ?_
  have hφ := singularCochainMap_mem_cocyclesOn P hη
  rw [hpre] at hφ ⊢
  have hne : ∀ v : L.Plane, (v : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun v =>
    v.2.resolve_right hN
  have hpos : ∀ v : L.Plane, 0 < ε / (1 + ‖(v : EuclideanSpace ℝ (Fin 4))‖) := fun v =>
    div_pos hε (by positivity)
  have hi : ∀ v : L.Plane, ‖(ε / (1 + ‖(v : EuclideanSpace ℝ (Fin 4))‖)) •
      (v : EuclideanSpace ℝ (Fin 4))‖ < ε := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (hpos v).le, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (v : EuclideanSpace ℝ (Fin 4))]
  have hcl : Continuous fun v : L.Plane => (ε / (1 + ‖(v : EuclideanSpace ℝ (Fin 4))‖)) •
      (v : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_const.div (continuous_const.add continuous_subtype_val.norm) fun v =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne').smul continuous_subtype_val
  let i : C(L.Plane, L.inner ε) :=
    ⟨fun v => ⟨⟨_, Or.inl (smul_ne_zero (hpos v).ne' (hne v))⟩, hi v⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hcl _) hi⟩
  obtain ⟨b, hb⟩ := exists_primitive_plane hN (Or.inl rfl)
    (singularCochainMap_mem_cocyclesB ((subsetInclusion (L.inner ε)).comp i) (fun v => (i v).2) hφ)
  refine mem_coboundariesOn_succ.2 (exists_primitive_of_homotopy i (subsetInclusion _) ?_ hφ hb)
  -- radial segments
  let c : unitInterval × L.inner ε → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (ε / (1 + ‖((p.2 : L.Plane) : EuclideanSpace ℝ (Fin 4))‖)) + p.1
  have hc : ∀ p, 0 < c p := fun p => by
    rcases eq_or_lt_of_le p.1.2.1 with h | h
    · simp only [c, ← h, sub_zero, one_mul, add_zero]
      exact hpos _
    · nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) (hpos p.2).le]
  have hccont : Continuous c := by
    refine (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.div ?_ fun p => by positivity))).add
      (continuous_subtype_val.comp continuous_fst)
    fun_prop
  have hmem : ∀ p : unitInterval × L.inner ε,
      ‖c p • ((p.2 : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ < ε := fun p => by
    have h1 := hi (p.2 : L.Plane)
    rw [norm_smul, Real.norm_of_nonneg (hpos _).le] at h1
    have h2 : ‖((p.2 : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ < ε := p.2.2
    rw [norm_smul, Real.norm_of_nonneg (hc p).le]
    simp only [c, add_mul, mul_assoc]
    rcases eq_or_lt_of_le p.1.2.1 with h | h
    · rw [← h]
      simpa using h1
    · nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_pos.2 h1).le, mul_pos h (sub_pos.2 h2)]
  exact ⟨{
    toFun := fun p => ⟨⟨c p • ((p.2 : L.Plane) : EuclideanSpace ℝ (Fin 4)),
      Or.inl (smul_ne_zero (hc p).ne' (hne _))⟩, hmem p⟩
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (hccont.smul (by fun_prop)) _) hmem
    map_zero_left := fun v => Subtype.ext (Subtype.ext (by simp [c, i]))
    map_one_left := fun v => Subtype.ext (Subtype.ext (by simp [c])) }⟩

/-- The segment between two maps into the outer part with equal second coordinates. -/
theorem homotopic_outer_of_snd_eq {Y : Type} [TopologicalSpace Y] {R : ℝ} (hR : 0 ≤ R)
    {f f' : C(Y, L.outer R)}
    (h : ∀ y, snd (((f y : L.outer R) : L.Plane) : EuclideanSpace ℝ (Fin 4)) /
        (‖snd (((f y : L.outer R) : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) =
      snd (((f' y : L.outer R) : L.Plane) : EuclideanSpace ℝ (Fin 4)) /
        (‖snd (((f' y : L.outer R) : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ : ℂ)) :
    f.Homotopic f' := by
  let V : Y → EuclideanSpace ℝ (Fin 4) := fun y => ((f y : L.outer R) : L.Plane)
  let V' : Y → EuclideanSpace ℝ (Fin 4) := fun y => ((f' y : L.outer R) : L.Plane)
  have hlt : ∀ (p : unitInterval × Y), R < ‖snd ((1 - (p.1 : ℝ)) • V p.2 + (p.1 : ℝ) • V' p.2)‖ := by
    intro p
    have h1 : R < ‖snd (V p.2)‖ := (f p.2).2
    have h2 : R < ‖snd (V' p.2)‖ := (f' p.2).2
    set u := snd (V p.2) / (‖snd (V p.2)‖ : ℂ) with hu
    have e1 : snd (V p.2) = (‖snd (V p.2)‖ : ℂ) * u := by
      rw [hu, mul_div_cancel₀ _ (by exact_mod_cast (hR.trans_lt h1).ne')]
    have e2 : snd (V' p.2) = (‖snd (V' p.2)‖ : ℂ) * u := by
      rw [hu, h p.2, mul_div_cancel₀ _ (by exact_mod_cast (hR.trans_lt h2).ne')]
    have hn : ‖u‖ = 1 := by
      rw [hu, norm_div, Complex.norm_real, norm_norm, div_self (hR.trans_lt h1).ne']
    rw [snd_add_smul, Complex.real_smul, Complex.real_smul, e1, e2, ← mul_assoc, ← mul_assoc,
      ← add_mul, norm_mul, hn, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by
        nlinarith [p.1.2.1, p.1.2.2, hR])]
    rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
    · rw [← h0]
      simpa using h1
    · nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_pos.2 h1).le, mul_pos h0 (sub_pos.2 h2)]
  exact ⟨{
    toFun := fun p => ⟨⟨_, Or.inl (ne_zero_of_snd_ne_zero
      (norm_pos_iff.1 (hR.trans_lt (hlt p))))⟩, hlt p⟩
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    map_zero_left := fun v => Subtype.ext (Subtype.ext (by simp [V, V']))
    map_one_left := fun v => Subtype.ext (Subtype.ext (by simp [V, V'])) }⟩

/-- **Loops with the same second coordinate** have the same values on the outer part. -/
theorem loopValue_eq_of_snd_eq {R : ℝ} (hR : 0 ≤ R) {f f' : C(Circle, L.Plane)}
    (hf : ∀ z, f z ∈ L.outer R) (hf' : ∀ z, f' z ∈ L.outer R)
    (h : ∀ z, snd ((f z : L.Plane) : EuclideanSpace ℝ (Fin 4)) /
        (‖snd ((f z : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) =
      snd ((f' z : L.Plane) : EuclideanSpace ℝ (Fin 4)) /
        (‖snd ((f' z : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ : ℂ))
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn (P '' L.outer R) 1) :
    loopValue (P.comp f) η = loopValue (P.comp f') η := by
  rw [← loopValue_singularCochainMap, ← loopValue_singularCochainMap]
  exact loopValue_eq_of_homotopic hf hf'
    (homotopic_outer_of_snd_eq hR h) (cocyclesOn_anti (subset_preimage_image _ _) 1
      (singularCochainMap_mem_cocyclesOn P hη))

include hP hfib in
/-- **The outer part is read by the loop round the second coordinate.** -/
theorem mem_coboundariesOn_image_outer {R R' : ℝ} (hR : 0 ≤ R) (hR' : R < R')
    {η : singularCochain X ℚ 1} (hη : η ∈ cocyclesOn (P '' L.outer R) 1)
    (h0 : loopValue (P.comp (L.planeLoop 0 continuous_const (R' : ℂ)
      (by exact_mod_cast (hR.trans_lt hR').ne') 1)) η = 0) :
    η ∈ coboundariesOn (P '' L.outer R) 1 := by
  refine mem_coboundariesOn_of_covered L.char.ker P hP hfib (image_subset_range _ _) ?_
  have hφ := singularCochainMap_mem_cocyclesOn P hη
  rw [preimage_image_eq P hfib (T := L.outer R) (smul_mem_outer R)] at hφ ⊢
  set f := L.planeLoop 0 continuous_const (R' : ℂ) (by exact_mod_cast (hR.trans_lt hR').ne') 1
  have hf : ∀ z, f z ∈ L.outer R := fun z => by
    show R < ‖snd (pairEquiv (_, _))‖
    rw [snd_pairEquiv, zpow_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hR.trans hR'.le)]
    exact hR'
  have hunit : ∀ v : L.outer R, snd ((v : L.Plane) : EuclideanSpace ℝ (Fin 4)) /
      (‖snd ((v : L.Plane) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
    fun v => by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (hR.trans_lt v.2).ne']
  have hsc : Continuous fun v : L.outer R => snd ((v : L.Plane) : EuclideanSpace ℝ (Fin 4)) :=
    contDiff_snd.continuous.comp (by fun_prop)
  let r : C(L.outer R, Circle) :=
    ⟨fun v => ⟨_, hunit v⟩, Continuous.subtype_mk
      (hsc.div (Complex.continuous_ofReal.comp hsc.norm)
        fun v => Complex.ofReal_ne_zero.2 (hR.trans_lt v.2).ne') hunit⟩
  refine mem_coboundariesOn_of_loopValue_eq_zero f hf r
    (homotopic_outer_of_snd_eq hR fun v => ?_) hφ (by rwa [loopValue_singularCochainMap])
  show snd (pairEquiv (_, (R' : ℂ) * ((r v : Circle) : ℂ) ^ (1 : ℤ))) /
    (‖snd (pairEquiv (_, (R' : ℂ) * ((r v : Circle) : ℂ) ^ (1 : ℤ)))‖ : ℂ) = _
  rw [snd_pairEquiv, zpow_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hR.trans hR'.le),
    mul_div_cancel_left₀ _ (by exact_mod_cast (hR.trans_lt hR').ne')]
  rfl

end CassonGordon.Leg
