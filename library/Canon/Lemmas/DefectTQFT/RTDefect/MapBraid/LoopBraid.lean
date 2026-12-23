/-
The braid of a map of the sphere that permutes the marked points.
-/
import Canon.Lemmas.Braid.SphereMotion.Generation
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.BraidMap
import Canon.Lemmas.Topology.SphereMappingClass.Alexander
import Canon.Lemmas.Topology.SphereReflectionIsotopy

/-!
# The braid of a map of the marked sphere

A map of the sphere that preserves orientation and permutes the marked points acts on the loops
around these points like a braid.

## Main results

* `DefectTQFT.RTDefect.exists_isotopic_exchangeWord`: up to isotopy such maps are products of
  exchanges.
* `DefectTQFT.RTDefect.exists_braid_of_isotopic`: what they do to loops.
-/

open OnePoint Set Surface.Planar Braid.SphereMotion
open Braid (BraidGroup artinRepresentation)

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-! ### Exchanges are half twists -/

/-- A damped turn moves no point further than the diameter of its disc. -/
theorem norm_turn_sub_self_le (a : ℂ) (θ : ℝ) {r s : ℝ} (hrs : r < s) (hs : 0 ≤ s) (z : ℂ) :
    ‖turn a θ r s z - z‖ ≤ 2 * s := by
  rcases le_total s ‖z - a‖ with h | h
  · rw [turn_of_ge hrs h, sub_self, norm_zero]
    positivity
  · have h1 := norm_sub_le (turn a θ r s z - a) (z - a)
    rw [sub_sub_sub_cancel_right, norm_turn_sub] at h1
    linarith

/-- The first part of an exchange: the two points have turned through the angle `φ`. -/
def partialExchange (i : ℕ) (φ : ℝ) : ℂ ≃ₜ ℂ :=
  let A := (Homeomorph.addRight (-(i + 1 / 2 : ℂ))).trans (Homeomorph.mulRight₀ 2 two_ne_zero)
  A⁻¹ * ((((turnHomeo 1 (-φ) (1 / 2) (3 / 5)).trans
    (turnHomeo (-1) (-φ) (1 / 2) (3 / 5))).trans (turnHomeo 0 φ (8 / 5) 2)) * A)

theorem partialExchange_pi (i : ℕ) : partialExchange i Real.pi = exchange i :=
  rfl

theorem partialExchange_apply (i : ℕ) (φ : ℝ) (z : ℂ) : partialExchange i φ z =
    turn 0 φ (8 / 5) 2 (turn (-1) (-φ) (1 / 2) (3 / 5) (turn 1 (-φ) (1 / 2) (3 / 5)
      ((z - (i + 1 / 2)) * 2))) / 2 + (i + 1 / 2) := by
  show turn 0 φ (8 / 5) 2 (turn (-1) (-φ) (1 / 2) (3 / 5) (turn 1 (-φ) (1 / 2) (3 / 5)
      ((z + -(i + 1 / 2)) * 2))) * 2⁻¹ + - -(i + 1 / 2 : ℂ) = _
  ring_nf

/-- The turning points move like those of the half twist. -/
theorem partialExchange_natCast (i : Fin (N - 1)) (φ : ℝ) (k : Fin N) :
    partialExchange i φ k = Braid.Straighten.twist (Braid.Straighten.centre (i, false)) φ k := by
  have hc : Braid.Straighten.centre (i, false) = ((i : ℕ) : ℂ) + 1 / 2 := rfl
  have hself (a : ℂ) (θ r s : ℝ) : turn a θ r s a = a := by simp [turn]
  rw [partialExchange_apply, hc]
  by_cases h1 : (k : ℕ) = i
  · rw [h1, Braid.Straighten.twist_of_ge _ (by norm_num),
      show (((i : ℕ) : ℂ) - (((i : ℕ) : ℂ) + 1 / 2)) * 2 = -1 by ring,
      turn_of_ge (a := 1) (by norm_num) (by norm_num), hself,
      turn_of_le (by norm_num) (by norm_num)]
    ring
  by_cases h2 : (k : ℕ) = i + 1
  · rw [h2, Braid.Straighten.twist_of_ge _ (by
        push_cast
        norm_num [add_sub_add_left_eq_sub]), Nat.cast_add_one,
      show (((i : ℕ) : ℂ) + 1 - (((i : ℕ) : ℂ) + 1 / 2)) * 2 = 1 by ring, hself,
      turn_of_ge (a := -1) (by norm_num) (by norm_num), turn_of_le (by norm_num) (by norm_num)]
    ring
  · have h3 : (3 : ℝ) ≤ |2 * ((k : ℕ) - (i : ℕ) : ℝ) - 1| := by
      have h4 : (3 : ℤ) ≤ |2 * ((k : ℕ) - (i : ℕ) : ℤ) - 1| := by
        rw [le_abs]
        omega
      exact_mod_cast h4
    have h4 : (((k : ℕ) : ℂ) - (((i : ℕ) : ℂ) + 1 / 2)) * 2 =
        ((2 * ((k : ℕ) - (i : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    have h5 (a : ℝ) (ha : |a| ≤ 1) : 2 ≤ ‖((2 * ((k : ℕ) - (i : ℕ) : ℝ) - 1 : ℝ) : ℂ) - a‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (2 * ((k : ℕ) - (i : ℕ) : ℝ) - 1) a
      linarith
    have h6 := h5 1 (by simp)
    have h7 := h5 (-1) (by simp)
    have h8 := h5 0 (by simp)
    rw [h4, turn_of_ge (a := 1) (by norm_num) (by push_cast at h6 ⊢; linarith),
      turn_of_ge (a := -1) (by norm_num) (by push_cast at h7 ⊢; linarith),
      turn_of_ge (a := 0) (by norm_num) (by simpa using h8), ← h4, Braid.Straighten.twist_of_le]
    · ring
    · have h9 := congrArg norm h4
      rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs] at h9
      linarith

/-- The exchange follows the rotation of two neighbouring points. -/
theorem follows_partialExchange (i : Fin (N - 1)) :
    Follows (fun t : unitInterval => (partialExchange i (Real.pi * t)).onePointCongr)
      ((Braid.rotPath N i true 1).map (toPlane N).continuous) := by
  refine ⟨continuous_map_of_norm_sub_le (T := unitInterval)
    (G := fun p => partialExchange i (Real.pi * p.1) p.2) (C := 4) ?_ fun p => ?_, ?_, fun _ => rfl,
    fun t k => ?_⟩
  · have h1 := continuous_profile (1 / 2) (3 / 5)
    have h2 := continuous_profile (8 / 5) 2
    simp only [partialExchange_apply, turn]
    fun_prop
  · rw [partialExchange_apply]
    generalize Real.pi * p.1 = φ
    set w := (p.2 - (((i : ℕ) : ℂ) + 1 / 2)) * 2 with hw
    have h1 := norm_turn_sub_self_le 1 (-φ) (r := 1 / 2) (s := 3 / 5) (by norm_num)
      (by norm_num) w
    set w1 := turn 1 (-φ) (1 / 2) (3 / 5) w
    have h2 := norm_turn_sub_self_le (-1) (-φ) (r := 1 / 2) (s := 3 / 5) (by norm_num)
      (by norm_num) w1
    set w2 := turn (-1) (-φ) (1 / 2) (3 / 5) w1
    have h3 := norm_turn_sub_self_le 0 φ (r := 8 / 5) (s := 2) (by norm_num) (by norm_num) w2
    set w3 := turn 0 φ (8 / 5) 2 w2
    have h4 : ‖(w3 - w2) + (w2 - w1) + (w1 - w)‖ ≤ _ := norm_add₃_le
    have h5 : w3 / 2 + (((i : ℕ) : ℂ) + 1 / 2) - p.2 = ((w3 - w2) + (w2 - w1) + (w1 - w)) / 2 := by
      rw [hw]
      ring
    rw [h5, norm_div, Complex.norm_two]
    linarith
  · refine Homeomorph.ext fun x => ?_
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
      show partialExchange i _ z = z
      rw [partialExchange_apply]
      simp [turn]
  · rw [← (follows_rotPath i true 1).apply t k]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    show partialExchange i _ ((natConf 1).1 k) = Braid.Straighten.twist _ _ ((natConf 1).1 k)
    rw [natConf_apply]
    exact partialExchange_natCast i _ _

/-- The exchange of two neighbouring points is isotopic to their half twist. -/
theorem isotopicThrough_exchange (i : Fin (N - 1)) :
    Homeomorph.IsotopicThrough (planeGroup (natPoints N)) (letterSphere (i, false))
      (exchange i).onePointCongr := by
  have h := (follows_partialExchange i).isotopicThrough (follows_rotPath i true 1) (range_natConf 1)
    (range_natConf _)
  rw [twistSphere_one] at h
  simpa [partialExchange_pi] using h

variable {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}

/-- The two half twists of neighbouring points are inverse to each other. -/
theorem letterSphere_true (i : Fin (N - 1)) :
    letterSphere (i, true) = (letterSphere (i, false))⁻¹ := by
  refine Homeomorph.ext fun x => ?_
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    show Braid.Straighten.twist _ (Braid.turnAngle true 1) z =
      Braid.Straighten.twist _ (-Braid.turnAngle false 1) z
    simp [Braid.turnAngle, Braid.Straighten.centre]

/-- Words in half twists are isotopic to products of exchanges. -/
theorem exists_isotopicThrough_exchangeWord (w : List (Fin (N - 1) × Bool)) :
    ∃ u, Homeomorph.IsotopicThrough (planeGroup (natPoints N)) (wordSphere w)
      (exchangeWord N u).onePointCongr := by
  have hmul (f g : ℂ ≃ₜ ℂ) : (f * g).onePointCongr = f.onePointCongr * g.onePointCongr :=
    Homeomorph.onePointCongr_trans g f
  induction w with
  | nil =>
    rw [wordSphere_nil]
    refine ⟨1, ?_⟩
    rw [map_one]
    exact Homeomorph.onePointCongr_refl ▸ .refl (one_mem _)
  | cons a w ih =>
    obtain ⟨u, h⟩ := ih
    have hi (i : Fin (N - 1)) := isotopicThrough_exchange i
    rw [wordSphere_cons]
    obtain ⟨i, _ | _⟩ := a
    · refine ⟨u * .of i, ?_⟩
      rw [map_mul, hmul, exchangeWord, FreeGroup.lift_apply_of]
      exact h.mul (hi i)
    · refine ⟨u * (.of i)⁻¹, ?_⟩
      rw [letterSphere_true, map_mul, hmul, map_inv, exchangeWord, FreeGroup.lift_apply_of]
      exact h.mul (hi i).inv

/-! ### Maps that move infinity -/

/-- The sphere can be moved with the marked points fixed so that an unmarked point goes to `∞`. -/
theorem exists_isotopicThrough_apply_infty {p : OnePoint ℂ} (hp : ∀ k : Fin N, p ≠ (k : ℂ)) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, E p = ∞ ∧ Homeomorph.IsotopicThrough
      (Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) '' natPoints N)) E 1 := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, rfl, .refl (one_mem _)⟩
  | coe z =>
  obtain ⟨s, hs⟩ := ((finite_range fun k : Fin N => (k : ℂ)).insert z).exists_notMem
  rw [mem_insert_iff, not_or, mem_range, not_exists] at hs
  obtain ⟨hsz, hs⟩ := hs
  let e : Fin N → ℂ := fun k => (k - s)⁻¹
  have he : Function.Injective e := fun k l h => by
    have h := inv_injective h
    rw [sub_left_inj] at h
    exact Fin.ext (by exact_mod_cast h)
  obtain ⟨δ, hδ⟩ := (finite_range e).countable.isPathConnected_compl_of_one_lt_rank
    (by simp) |>.joinedIn (z - s)⁻¹ (by
      rintro ⟨k, hk⟩
      have h := inv_injective hk
      rw [sub_left_inj] at h
      exact hp k (congrArg _ h.symm)) 0 (by
      rintro ⟨k, hk⟩
      exact hs k (sub_eq_zero.1 (inv_eq_zero.1 hk)))
  let γ : Path (⟨Fin.snoc e ((z - s)⁻¹), Fin.snoc_injective_iff.2 ⟨he, δ.source ▸ hδ 0⟩⟩ :
      ConfigurationSpace.Tuples (N + 1))
      ⟨Fin.snoc e 0, Fin.snoc_injective_iff.2 ⟨he, δ.target ▸ hδ 1⟩⟩ :=
    ⟨⟨fun t => ⟨Fin.snoc e (δ t), Fin.snoc_injective_iff.2 ⟨he, hδ t⟩⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩, by simp, by simp⟩
  obtain ⟨A, hA⟩ := exists_follows γ
  let m : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (Homeomorph.addRight (-s)).onePointCongr.trans MarkedSurface.sphereInv
  have hm {w : ℂ} (hw : s ≠ w) : m w = ((w - s)⁻¹ : ℂ) := by
    show MarkedSurface.sphereInv ((w + -s : ℂ) : OnePoint ℂ) = _
    rw [← sub_eq_add_neg, MarkedSurface.sphereInv_coe (sub_ne_zero.2 hw.symm)]
  have hlast (t : unitInterval) : A t ((z - s)⁻¹ : ℂ) = (δ t : OnePoint ℂ) := by
    simpa [γ] using hA.apply t (Fin.last N)
  have hcast (t : unitInterval) (k : Fin N) : A t (e k) = (e k : OnePoint ℂ) := by
    simpa [γ] using hA.apply t k.castSucc
  refine ⟨m⁻¹ * (A 1 * m), ?_, (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => m.symm (A p.1 (m p.2)),
    m.symm.continuous.comp (hA.continuous.comp (continuous_fst.prodMk
      (m.continuous.comp continuous_snd)))⟩, fun x => ?_, fun x => rfl,
    fun t => ⟨m⁻¹ * (A t * m), ?_, fun x => rfl⟩⟩).symm⟩
  · show m.symm (A 1 (m z)) = ∞
    rw [hm hsz, hlast, δ.target, Homeomorph.symm_apply_eq]
    rfl
  · show m.symm (A 0 (m x)) = x
    rw [hA.zero]
    exact m.symm_apply_apply x
  · refine (EqOn.image_eq (f₂ := id) ?_).trans (image_id _)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hk : s ≠ k := fun h => hs k h.symm
    show m.symm (A t (m _)) = _
    rw [Homeomorph.symm_apply_eq, id, hm hk]
    exact hcast t k

/-- **Maps of the marked sphere are products of exchanges** up to isotopy, if they preserve
orientation. -/
theorem exists_isotopic_exchangeWord {F : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hF : Homeomorph.IsotopicThrough ⊤ F 1) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ k : Fin N, F (k : ℂ) = (σ k : ℂ)) :
    ∃ u, Homeomorph.IsotopicThrough
      (Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) '' natPoints N)) F
        (exchangeWord N u).onePointCongr := by
  have hFm : F ∈ Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) '' natPoints N) := by
    show F '' (((↑) : ℂ → OnePoint ℂ) '' range _) = ((↑) : ℂ → OnePoint ℂ) '' range _
    rw [← range_comp, ← range_comp]
    exact (congrArg range (funext hσ)).trans
      (σ.surjective.range_comp fun k : Fin N => ((k : ℂ) : OnePoint ℂ))
  obtain ⟨E, hE, hE1⟩ := exists_isotopicThrough_apply_infty (N := N) (p := F ∞) fun k h =>
    infty_ne_coe _ (F.injective (h.trans (by rw [hσ, Equiv.apply_symm_apply] :
      ((k : ℂ) : OnePoint ℂ) = F (σ.symm k : ℂ))))
  have h1 := hE1.symm.mul (.refl hFm)
  rw [one_mul] at h1
  have hEF : E * F ∈ planeGroup (natPoints N) := mem_planeGroup.2 ⟨hE, h1.mem_right⟩
  have h2 : (E * F).IsotopicB (Homeomorph.refl _) := Sphere.isotopicThrough_top_iff.1 (by
    have h := (h1.mono_group le_top).symm.trans hF
    exact h)
  obtain ⟨w, hw⟩ := exists_wordSphere_isotopic h2 hEF
  obtain ⟨u, h3⟩ := exists_isotopicThrough_exchangeWord w
  exact ⟨u, h1.trans ((hw.trans h3).mono_group inf_le_right)⟩

open Path.Homotopic.Quotient in
/-- **The braid of a map.**  A map of the sphere that preserves orientation and permutes the marked
points is isotopic to a product of exchanges, and it acts on the loops around these points by the
automorphism of the braid of this product. -/
theorem exists_braid_of_isotopic {F : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hF : Homeomorph.IsotopicThrough ⊤ F 1) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ k : Fin N, F (k : ℂ) = (σ k : ℂ)) {g : C(Unmarked N, Unmarked N)}
    (hg : ∀ a, (g a : OnePoint ℂ) = F a) :
    ∃ (u : FreeGroup (Fin (N - 1))) (ε : Path.Homotopic.Quotient (above N) (g (above N))),
      Homeomorph.IsotopicThrough (Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) '' natPoints N)) F
        (exchangeWord N u).onePointCongr ∧
      (∀ k, BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ u) k = σ k) ∧
        ∀ w, ε.trans ((wordPath N w).map g) =
          (wordPath N (artinRepresentation N (FreeGroup.lift BraidGroup.σ u) w)).trans ε := by
  obtain ⟨u, h⟩ := exists_isotopic_exchangeWord hF hσ
  obtain rfl | hN : N = 0 ∨ 1 ≤ N := by omega
  · obtain ⟨Φ, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 hF.symm
    let p : Path (above 0) (g (above 0)) := {
      toFun := fun t => ⟨Φ (t, above 0), fun k => k.elim0⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (h0 _)
      target' := Subtype.ext ((h1 _).trans (hg _).symm) }
    refine ⟨u, mk p, h, fun k => k.elim0, fun w => ?_⟩
    obtain rfl := Subsingleton.elim w 1
    rw [map_one, wordPath_one, refl_trans]
    exact trans_refl _
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  have hB := isBraidMap_exchangeWord hV u
  obtain ⟨b, hb⟩ := exists_unmarkedMap hB.apply_natCast
  obtain ⟨Φ, h0, h1, hΦ⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  have hmem (t : unitInterval) (x : OnePoint ℂ) :
      Φ (t, x) ∈ ((↑) : ℂ → OnePoint ℂ) '' natPoints N ↔
        x ∈ ((↑) : ℂ → OnePoint ℂ) '' natPoints N := by
    obtain ⟨k, hk, hkx⟩ := hΦ t
    have hk : k '' (((↑) : ℂ → OnePoint ℂ) '' natPoints N) = _ := hk
    rw [← hkx]
    nth_rw 1 [← hk]
    exact k.injective.mem_set_image
  let H : b.Homotopy g := {
    toFun := fun p => ⟨Φ (p.1, p.2), fun k hk => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (hmem p.1 p.2).1 ⟨_, ⟨k, rfl⟩, hk.symm⟩
      exact p.2.2 j hj.symm⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun a => Subtype.ext ((h0 a).trans (hb a).symm)
    map_one_left := fun a => Subtype.ext ((h1 a).trans (hg a).symm) }
  obtain ⟨ε, hε⟩ := (hV.bijective (above N) (b (above N))).surjective 1
  refine ⟨u, ε.trans (mk (H.evalAt _)), h, fun k => ?_, fun w => ?_⟩
  · have h2 := isPreconnected_univ.constant_of_mapsTo (T := ((↑) : ℂ → OnePoint ℂ) '' natPoints N)
      (((finite_range _).image _).isDiscrete)
      (f := fun t : unitInterval => Φ (t, ((k : ℂ) : OnePoint ℂ))) (by fun_prop)
      (fun t _ => (hmem t _).2 ⟨_, ⟨k, rfl⟩, rfl⟩) (mem_univ 0) (mem_univ 1)
    simp only [h0, h1, hB.apply_natCast, hσ] at h2
    exact Fin.ext (by exact_mod_cast coe_injective h2)
  · obtain ⟨p, hp⟩ := mk_surjective (wordPath N w)
    have h2 : ((wordPath N w).map b).trans (mk (H.evalAt _)) =
        (mk (H.evalAt _)).trans ((wordPath N w).map g) := by
      rw [← hp]
      exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
    have h3 : ε.trans ((wordPath N w).map b) =
        (wordPath N (artinRepresentation N (FreeGroup.lift BraidGroup.σ u) w)).trans ε := by
      refine (hV.bijective _ _).injective ?_
      rw [hV.trans, hV.trans, hε, one_mul, mul_one, hV.wordPath]
      exact hB.loop hb rfl rfl (hV.wordPath w)
    rw [trans_assoc, ← h2, ← trans_assoc, h3, trans_assoc]

end DefectTQFT.RTDefect
