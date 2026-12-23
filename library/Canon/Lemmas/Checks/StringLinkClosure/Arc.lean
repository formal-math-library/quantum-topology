/-
The loops of a longitude and a meridian of a string link, read on a tube of the closure.
-/
import Canon.Lemmas.Checks.StringLinkClosure.Complement
import Canon.Lemmas.Checks.StringLinkClosure.Loops
import Canon.Lemmas.Checks.StringLinkClosure.Meridian
import Canon.Lemmas.Checks.StringLinkClosure.Slide
import Canon.Lemmas.Knot.PeripheralLoops

/-!
# Longitudes and meridians of a string link on a tube of the closure

Carried along an arc to its string, the loop of a meridian of a string link becomes a power of the
meridian of a tube of the closure, and the loop of a longitude the parallel of the tube times such
a power.

## Main definitions and results

* `Checks.StringLinkClosure.bottom`, `Checks.StringLinkClosure.face`: the bottom face of the
  cylinder in the complements of a string link and of its closure.
* `Checks.StringLinkClosure.exists_path_tube`: the two loops on a tube.
-/

open Set Real DiscStringLink Metric Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.StringLinkClosure

variable {n : ℕ} {p : Fin n ↪ openDisc} (γ : DiscStringLink p) {b : ℂ} {a : Fin n → C(I, ℂ)}

/-- The two faces of the cylinder agree in the 3-sphere. -/
theorem point_one (z : ℂ) : point (z, 1) = point (z, 0) :=
  point_eq_iff.2 ⟨rfl, 1, by simp⟩

/-- The strings run along the closure. -/
theorem point_curve (j : Fin n) (s : I) : point (γ.curve j s) = link γ j (2 * π * s) := by
  rw [link_eq_point, mul_div_cancel_left₀ _ (by positivity)]
  rcases eq_or_lt_of_le s.2.2 with h | h
  · rw [h, Int.fract_one, γ.curve_zero, γ.curve_one]
    exact point_one _
  · rw [Int.fract_eq_self.2 ⟨s.2.1, h⟩]

/-- A tube of the closure contains a short slide of a string to a parallel and a small disc around
its end point. -/
theorem exists_mem_tube (ha : IsArcSystem (centres p) b a) {j : Fin n} {τ τ₀ : I} (hτ : τ ≠ 1)
    {K : C(I × I, ℂ × ℝ)} (hK : LinkHomotopy.IsParallel γ.curve a j τ K) (h₀ : τ₀ ≠ 1)
    (T : Knot.Tube (link γ)) :
    ∃ u v : I, u ≠ 0 ∧ (v : ℝ) = 1 - u * (1 - τ) ∧ τ₀ ≤ v ∧ v ≠ 1 ∧
      (∀ r s : I, point (K (u * r, s)) ∈ range (T j)) ∧ ∀ r s : I,
        point (p j + (r : ℝ) * (a j v - p j) * Circle.exp (2 * π * s), 0) ∈ range (T j) := by
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ (Subtype.ext e)
  let V : C(I, I) := ⟨fun u => ⟨1 - (u : ℝ) * (1 - τ), by nlinarith [u.2.1, u.2.2, τ.2.1, τ.2.2],
    by nlinarith [u.2.1, τ.2.2]⟩, by fun_prop⟩
  have hV0 : V 0 = 1 := Subtype.ext (by simp [V])
  have near : ∀ F : C(I × I × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ z, F (0, z) ∈ range (T j)) → ∀ᶠ u in 𝓝 (0 : I), ∀ z, F (u, z) ∈ range (T j) :=
    fun F hF => (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I))
      (P := fun u z => F (u, z) ∈ range (T j)) fun z _ =>
        ((T.isOpenMap j).isOpen_range.preimage F.continuous).mem_nhds (hF z)).mono
          fun u h z => h z (mem_univ z)
  have h₁ := near ⟨fun y => point (K (y.1 * y.2.1, y.2.2)), continuous_point.comp (by fun_prop)⟩
    fun z => by
      show point (K (0 * z.1, z.2)) ∈ range (T j)
      rw [zero_mul, hK.start, point_curve]
      exact ⟨_, T.core j _⟩
  have h₂ := near ⟨fun y => point (p j + (y.2.1 : ℝ) * (a j (V y.1) - p j) *
    Circle.exp (2 * π * y.2.2), 0), continuous_point.comp (by fun_prop)⟩ fun z => by
      show point (p j + (z.1 : ℝ) * (a j (V 0) - p j) * Circle.exp (2 * π * z.2), 0) ∈ range (T j)
      rw [hV0, (ha.2.1 j).2, show centres p j = (p j : ℂ) from rfl, sub_self, mul_zero, zero_mul,
        add_zero, ← show γ.curve j ((0 : I) : ℝ) = ((p j : ℂ), 0) from γ.curve_zero j, point_curve]
      exact ⟨_, T.core j _⟩
  have h₃ : ∀ᶠ u in 𝓝 (0 : I), τ₀ < V u :=
    V.continuous.continuousAt.eventually_const_lt (by
      rw [hV0]
      exact lt_of_le_of_ne le_top h₀)
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, hu⟩ := (((h₁.and (h₂.and h₃)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  refine ⟨u, V u, hu, rfl, hu3.le, fun e => hu (Subtype.ext ?_), fun r s => hu1 (r, s),
    fun r s => hu2 (r, s)⟩
  have h : (1 : ℝ) - u * (1 - τ) = 1 := congrArg Subtype.val e
  exact (mul_eq_zero.1 (by linarith : (u : ℝ) * (1 - τ) = 0)).resolve_right (by linarith)

/-- The bottom face in the complement of the string link. -/
def bottom : C(puncturedDisc (centres p), complement γ.curve) :=
  ⟨fun z => ⟨((z : ℂ), 0), LinkHomotopy.face_mem_complement γ.isSmoothStringLink_curve z.2
    (Or.inl rfl)⟩, (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- The bottom face in the complement of the closure. -/
def face : C(puncturedDisc (centres p), (link γ).complement) :=
  (toComplement γ).comp (bottom γ)

/-- **The loops of a longitude and of a meridian, read on a tube of the closure.** -/
theorem exists_path_tube (ha : IsArcSystem (centres p) b a) (hb : ‖b‖ = 1) {j : Fin n} {τ τ₀ : I}
    (hτ : τ ≠ 1) {K : C(I × I, ℂ × ℝ)} (hK : LinkHomotopy.IsParallel γ.curve a j τ K)
    (h₀ : LinkHomotopy.Plane.IsMeridianAt (centres p) (a j) j τ₀) (T : Knot.Tube (link γ))
    {x : complement γ.curve} (l : Path x x) (hl : ∀ t : I, (l t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else (b, 4 * (1 - t))) :
    ∃ (v : I) (q : Path (T.basePoint j) (toComplement γ x)), τ₀ ≤ v ∧ v ≠ 1 ∧
      (∀ m : Path (toComplement γ x) (toComplement γ x),
        (∀ t : I, (m t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          point (meridianCurve (a j) (p j) v t, 0)) →
        (link γ).IsMeridian j (fromPath (Path.Homotopic.Quotient.mk m)) ∧
          ∃ e : ℤ, fromPath (Path.Homotopic.Quotient.mk m) =
            fundamentalGroupMulEquivOfPath q (T.meridianClass j) ^ e) ∧
      ∃ e : ℤ, fromPath (Path.Homotopic.Quotient.mk (l.map (toComplement γ).continuous)) =
        fundamentalGroupMulEquivOfPath q (T.parallelClass j) *
          fundamentalGroupMulEquivOfPath q (T.meridianClass j) ^ e := by
  obtain ⟨u, v, hu, hv, hv0, hv1, hU1, hU2⟩ := exists_mem_tube γ ha hτ hK (h₀.ne_one ha) T
  obtain ⟨l', hll, hl'⟩ := exists_homotopic_slide γ.isSmoothStringLink_curve
    (fun i => mem_ball_zero_iff.1 (p i).2) ha hb hτ hK l hl hu hv
  have hKu : K (u, 0) = (a j v, 0) ∧ K (u, 1) = (a j v, 1) := by
    obtain ⟨w, hw, h0, h1⟩ := hK.ends u
    rw [show v = w from Subtype.ext (hv.trans hw.symm)]
    exact ⟨h0, h1⟩
  have hx : (x : ℂ × ℝ) = (b, 0) := by
    rw [← l.source, hl, if_pos (by norm_num)]
    norm_num [(ha.2.1 j).1]
  have hd : a j v - p j ≠ 0 := sub_ne_zero.2 fun e =>
    hv1 (ha.2.2.1 j (e.trans (ha.2.1 j).2.symm))
  have hle : ‖a j v - p j‖ ≤ ‖a j τ₀ - p j‖ := mem_closedBall_iff_norm.1 (h₀.2.2.2 v hv0)
  -- the arc, the circle and the parallel
  have harc : ∀ s : I, a j (s * v) ∈ puncturedDisc (centres p) := fun s =>
    LinkHomotopy.Plane.arc_mem_puncturedDisc ha j fun e => hv1 (le_antisymm le_top (by
      rw [← e]
      exact mul_le_of_le_one_left v.2.1 s.2.2))
  let y : (link γ).complement := face γ ⟨a j v, by simpa using harc 1⟩
  let A : Path (toComplement γ x) y :=
    { toFun := fun s => face γ ⟨a j (s * v), harc s⟩
      continuous_toFun := (face γ).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := Subtype.ext (congrArg point (by simp [bottom, hx, (ha.2.1 j).1]))
      target' := Subtype.ext (congrArg point (by simp [bottom])) }
  have hA : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (A.extend s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      point (a j (projIcc 0 1 zero_le_one (s * v)), 0) := fun {s} hs => by
    have e : projIcc 0 1 zero_le_one (s * v) = (⟨s, hs⟩ * v : I) :=
      projIcc_of_mem zero_le_one (⟨s, hs⟩ * v : I).2
    rw [A.extend_apply hs, e]
    rfl
  have hcirc : ∀ s : I, (p j : ℂ) + (a j v - p j) * Circle.exp (2 * π * s) ∈
      puncturedDisc (centres p) := fun s =>
    h₀.sphere_subset (norm_pos_iff.2 hd) hle (by
      rw [mem_sphere_iff_norm, show centres p j = (p j : ℂ) from rfl, add_sub_cancel_left, norm_mul,
        Circle.norm_coe, mul_one])
  let c : Path y y :=
    { toFun := fun s => face γ ⟨_, hcirc s⟩
      continuous_toFun := (face γ).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := Subtype.ext (congrArg point (by simp [bottom]))
      target' := Subtype.ext (congrArg point (by simp [bottom])) }
  let d : Path y y :=
    { toFun := fun s => toComplement γ ⟨K (u, s), hK.mem u s hu⟩
      continuous_toFun := (toComplement γ).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := Subtype.ext (congrArg point hKu.1)
      target' := Subtype.ext ((congrArg point hKu.2).trans (point_one _)) }
  obtain ⟨δ, hδc, hδd⟩ := T.exists_path_forall_transport_eq_zpow j (y := y) (by
    have h := hU1 1 0
    rwa [mul_one, hKu.1] at h)
  have hδ : ∀ f : FundamentalGroup (link γ).complement y, fundamentalGroupMulEquivOfPath A.symm f =
      fundamentalGroupMulEquivOfPath (δ.symm.trans A.symm) (fundamentalGroupMulEquivOfPath δ f) :=
    fun f => by
      rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply]
  refine ⟨v, δ.symm.trans A.symm, hv0, hv1, fun m hm => ?_, ?_⟩
  · have e := fromPath_of_thirds A c m fun t => Subtype.ext (by
      have h0 := t.2.1
      have h1 := t.2.2
      rw [hm t, meridianCurve]
      split_ifs with h2 h3
      · rw [hA ⟨by linarith, by linarith⟩]
      · rw [c.extend_apply ⟨by linarith, by linarith⟩]
        rfl
      · rw [hA ⟨by linarith, by linarith⟩])
    rw [e]
    refine ⟨isMeridian_circle γ j hd (fun i hi h => h₀.2.2.1 i hi
      (closedBall_subset_closedBall hle h)) c (fun s => rfl) A.symm, ?_⟩
    obtain ⟨k, hk⟩ := hδc c ⟨fun z => ⟨_, hU2 (unitInterval.symm z.1) z.2⟩,
      (continuous_point.comp (by fun_prop)).subtype_mk _⟩ (fun r => Subtype.ext (by simp))
        (fun s => by
          show point (p j + ((unitInterval.symm 0 : I) : ℝ) * (a j v - p j) *
            Circle.exp (2 * π * s), 0) = point (p j + (a j v - p j) * Circle.exp (2 * π * s), 0)
          rw [unitInterval.symm_zero, Icc.coe_one, Complex.ofReal_one, one_mul])
        fun s => Subtype.ext (by simp)
    exact ⟨k, by rw [hδ, hk, map_zpow]⟩
  · let w : Path (toComplement γ x) (toComplement γ x) :=
      { toFun := fun s => toComplement γ ⟨(b, 1 - s), LinkHomotopy.wall_mem_complement
          γ.isSmoothStringLink_curve (fun i => mem_ball_zero_iff.1 (p i).2) hb
            ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩
        continuous_toFun := (toComplement γ).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
        source' := Subtype.ext (by
          show point (b, 1 - ((0 : I) : ℝ)) = point x
          rw [hx, Icc.coe_zero, sub_zero, point_one])
        target' := Subtype.ext (by
          show point (b, 1 - ((1 : I) : ℝ)) = point x
          rw [hx, Icc.coe_one, sub_self]) }
    have e := fromPath_of_quarters A d (wall_homotopic_refl γ hb w ⟨fun s => 1 - s, by fun_prop⟩
      fun s => rfl) (l'.map (toComplement γ).continuous) fun t => Subtype.ext (by
        have h0 := t.2.1
        have h1 := t.2.2
        show point (l' t) = _
        rw [hl' t]
        split_ifs with h2 h3 h4
        · rw [hA ⟨by linarith, by linarith⟩]
        · rw [d.extend_apply ⟨by linarith, by linarith⟩]
          exact congrArg (fun z => point (K (u, z))) (projIcc_of_mem _ _)
        · rw [hA ⟨by linarith, by linarith⟩, point_one]
        · rw [w.extend_apply ⟨by linarith, by linarith⟩]
          show point (b, _) = point (b, _)
          congr 2
          ring)
    obtain ⟨k, hk⟩ := hδd d ⟨fun z => ⟨_, hU1 z.1 z.2⟩,
      (continuous_point.comp (by fun_prop)).subtype_mk _⟩ ⟨fun s => 2 * π * s, by fun_prop⟩
        (by simp) (fun r => Subtype.ext (by
          obtain ⟨w, -, h0, h1⟩ := hK.ends (u * r)
          show point (K (u * r, 0)) = point (K (u * r, 1))
          rw [h0, h1, point_one])) (fun s => by
            show point (K (u * 0, s)) = _
            rw [mul_zero, hK.start]
            exact point_curve γ j s) fun s => by
              show point (K (u * 1, s)) = point (K (u, s))
              rw [mul_one]
    refine ⟨k, ?_⟩
    rw [show Path.Homotopic.Quotient.mk (l.map (toComplement γ).continuous) =
      Path.Homotopic.Quotient.mk (l'.map (toComplement γ).continuous) from
        Quotient.sound (hll.map (toComplement γ)), e, hδ, hk, map_mul, map_zpow]

end Checks.StringLinkClosure
