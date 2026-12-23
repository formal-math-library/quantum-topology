/-
Slopes of the curves on the torus and on the once-punctured torus.
-/
import Canon.Lemmas.Links3.Surface.TorusCurveClass
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.Slopes

/-!
# Slopes on the tori

Every essential curve of the torus is isotopic to the image of `z ↦ (z ^ p, z ^ q)` for a coprime
pair, unique up to sign, and curves of two slopes meet at least as often as their determinant says.
The curves of the once-punctured torus have the same slopes: an isotopy of the torus that ends at a
straight curve becomes one of the punctured torus when translations bring the puncture back.

## Main results

* `FurtherTheorems.CurveGraphDiameter.slopes_torus`
* `FurtherTheorems.CurveGraphDiameter.slopes_puncturedTorus`
-/

open Function Set Surface Topology
open Published3 (exists_torusClass isEssentialCurve_torus)

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- The closed curve `z ↦ (z ^ p, z ^ q)` on the torus, a subgroup. -/
def line (v : ℤ × ℤ) : Set (Circle × Circle) := range fun z : Circle => (z ^ v.1, z ^ v.2)

/-- The opposite pair gives the same curve. -/
theorem line_neg (v : ℤ × ℤ) : line (-v) = line v := by
  ext x
  exact ⟨fun ⟨z, hz⟩ => ⟨z⁻¹, by simpa using hz⟩, fun ⟨z, hz⟩ => ⟨z⁻¹, by simpa using hz⟩⟩

/-- Curves isotopic to those of coprime pairs `v` and `w` have at least `|det v w|` common
points. -/
theorem natAbs_det_le {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2)
    {C D : Set (Circle × Circle)} (hC : IsotopicB (line v) C) (hD : IsotopicB (line w) D) :
    ((det v w).natAbs : ℕ∞) ≤ (C ∩ D).encard := by
  obtain ⟨F, hF, hFe, hF0, rfl⟩ := hC
  obtain ⟨K, hK, hKe, hK0, rfl⟩ := hD
  let i : ∀ u : ℤ × ℤ, Circle → line u := fun u z => ⟨_, z, rfl⟩
  have hi : ∀ u, Continuous (i u) := fun u => Continuous.subtype_mk (by fun_prop) _
  have hs : ∀ u, Surjective (i u) := by
    rintro u ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  have hinj : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 → Injective (i u) := fun u hu z z' h =>
    Torus.slopeMap_injective hu (congrArg Subtype.val h)
  have h := Torus.natAbs_le_encard_of_homotopy (A := fun x => F (x.1, i v x.2))
    (B := fun x => K (x.1, i w x.2)) (hF.comp (continuous_fst.prodMk ((hi v).comp continuous_snd)))
    (hK.comp (continuous_fst.prodMk ((hi w).comp continuous_snd))) (fun z => hF0 _)
    (fun z => hK0 _) hv ((hFe 1).injective.comp (hinj v hv)) ((hKe 1).injective.comp (hinj w hw))
  rw [← (hs v).range_comp fun x => F (1, x), ← (hs w).range_comp fun x => K (1, x), det_eq]
  exact h

/-- The intersection number of two members of classes of slopes `v` and `w` is at least
`|det v w|`. -/
theorem natAbs_det_le_geometricIntersection {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (hw : IsCoprime w.1 w.2) {C D : Set (Circle × Circle)} (hC : IsotopicB (line v) C)
    (hD : IsotopicB (line w) D) : ((det v w).natAbs : ℕ∞) ≤ geometricIntersection C D :=
  le_geometricIntersection_of_ambientIsotopic fun _ _ h h' => natAbs_det_le hv hw
    (hC.trans (.of_ambientIsotopic h)) (hD.trans (.of_ambientIsotopic h'))

/-- The curves of two slopes are isotopic only if the slopes agree up to sign. -/
theorem det_eq_zero_of_isotopicB {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2)
    (h : IsotopicB (line v) (line w)) : det v w = 0 := by
  have h1 := natAbs_det_le_geometricIntersection hv hw (.refl _) h.symm
  rw [line, geometricIntersection_torus_slope_eq_zero hv (by ring)] at h1
  simpa using h1

/-- The classes of the torus are its slopes, and slopes of determinant one meet once. -/
theorem slopes_torus : JoinsClasses (Circle × Circle) 1 ∧ HasSlopes (Circle × Circle) 1 ∧
    MeetAtLeast (Circle × Circle) 1 := by
  refine properties_of_slopes (R := fun a v => IsCoprime v.1 v.2 ∧ line v ∈ a) (fun a => ?_)
    (fun a v h => h.1) (fun v hv => ⟨_, hv, isEssentialCurve_torus hv, rfl⟩)
    (fun a v h => ⟨h.1.neg_neg, line_neg v ▸ h.2⟩)
    (fun a b v ha hb => EssentialCurveClass.eq_of_mem ha.2 hb.2) (fun a v w hv hw =>
      det_eq_zero_of_isotopicB hv.1 hw.1 (EssentialCurveClass.isotopicB_of_mem hv.2 hw.2))
    (fun a b v w ha hb C hC D hD => natAbs_det_le_geometricIntersection ha.1 hb.1
      (EssentialCurveClass.isotopicB_of_mem ha.2 hC) (EssentialCurveClass.isotopicB_of_mem hb.2 hD))
    fun a b v w ha hb hvw => ⟨_, ha.2, _, hb.2, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨p, q, h, hpq⟩ := exists_torusClass hC
    refine ⟨(p, q), h, isEssentialCurve_torus h, ?_⟩
    exact ((EssentialCurveClass.mk_eq_mk_iff hC _).2 (IsotopicB.of_ambientIsotopic
      (CurveClass.mk_eq_mk_iff.1 hpq).ambientIsotopic)).symm
  · rw [line, line, geometricIntersection_torus_slope ha.1 hb.1, ← det_eq, hvw]
    exact Nat.cast_one.le

/-! ### The once-punctured torus -/

/-- An isotopy that keeps a curve off a point is an isotopy of the surface punctured there. -/
theorem isotopicB_preimage_val {X : Type*} [TopologicalSpace X] {p : X} {G : unitInterval → X ≃ₜ X}
    (hG : Continuous fun x : unitInterval × X => G x.1 x.2) (h0 : G 0 = Homeomorph.refl X)
    {C : Set X} (hC : ∀ t, p ∉ G t '' C) :
    IsotopicB (Subtype.val ⁻¹' C : Set ↥({p}ᶜ : Set X)) (Subtype.val ⁻¹' (G 1 '' C)) := by
  have hc : Continuous fun x : unitInterval × (Subtype.val ⁻¹' C : Set ↥({p}ᶜ : Set X)) =>
      G x.1 x.2 := hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))
  let F : unitInterval × (Subtype.val ⁻¹' C : Set ↥({p}ᶜ : Set X)) → ↥({p}ᶜ : Set X) := fun x =>
    ⟨G x.1 x.2, fun e => hC x.1 ⟨_, x.2.2, e⟩⟩
  refine ⟨F, hc.subtype_mk _, fun t => ?_, fun x => Subtype.ext (by simp [F, h0]), ?_⟩
  · refine IsEmbedding.of_comp ((hc.comp (Continuous.prodMk_right t)).subtype_mk _)
      continuous_subtype_val ?_
    exact (G t).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, x.2, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have hxp : x ≠ p := fun e => hC 0 ⟨x, hx, by simp [h0, e]⟩
      exact ⟨⟨⟨x, hxp⟩, hx⟩, Subtype.ext hxy⟩

/-- The homomorphism of the torus onto the circle whose kernel is the curve of the coprime pair
`v`. -/
def height (v : ℤ × ℤ) : Circle × Circle →* Circle where
  toFun x := x.1 ^ (-v.2) * x.2 ^ v.1
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_mul_mul_comm]

/-- A section of this homomorphism. -/
theorem exists_section {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    ∃ s : Circle → Circle × Circle, Continuous s ∧ s 1 = 1 ∧ ∀ z, height v (s z) = z := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨fun z => (z ^ (-b), z ^ a), by fun_prop, by simp, fun z => ?_⟩
  show (z ^ (-b)) ^ (-v.2) * (z ^ a) ^ v.1 = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, neg_mul_neg, add_comm, hab, zpow_one]

/-- The curves parallel to that of the coprime pair `v`. -/
def level (v : ℤ × ℤ) (w : Circle) : Set (Circle × Circle) := {x | height v x = w}

/-- A translation carries parallel curves to parallel curves. -/
theorem image_level (v : ℤ × ℤ) (w : Circle) (c : Circle × Circle) :
    Homeomorph.mulRight c '' level v w = level v (w * height v c) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (map_mul _ y c).trans (congrArg (· * _) hy)
  · intro hx
    refine ⟨x * c⁻¹, ?_, by simp⟩
    show height v (x * c⁻¹) = w
    rw [map_mul, map_inv, show height v x = _ from hx, mul_inv_cancel_right]

/-- The curve of a coprime pair is the kernel. -/
theorem line_eq {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) : line v = level v 1 :=
  Torus.range_slopeMap_eq_kernel hv

/-- A parallel curve is a translate. -/
theorem exists_image_line {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (w : Circle) :
    ∃ c : Circle × Circle, Homeomorph.mulRight c '' line v = level v w := by
  obtain ⟨s, -, -, hs⟩ := exists_section hv
  exact ⟨s w, by rw [line_eq hv, image_level, hs, one_mul]⟩

/-- Parallel curves are isotopic on the torus. -/
theorem isotopicB_level {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (w : Circle) :
    IsotopicB (line v) (level v w) := by
  obtain ⟨c, hc⟩ := exists_image_line hv w
  rw [← hc]
  have h := ambientIsotopic_torus_translate (line v) (Complex.arg c.1) (Complex.arg c.2)
  rw [Circle.exp_arg, Circle.exp_arg] at h
  exact .of_ambientIsotopic h

/-- The parallel curves that miss the puncture are essential in the punctured torus. -/
theorem isEssentialCurve_preimage_level {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) {w : Circle}
    (hw : w ≠ 1) :
    IsEssentialCurve (Subtype.val ⁻¹' level v w : Set ↥({1}ᶜ : Set (Circle × Circle))) := by
  obtain ⟨c, hc⟩ := exists_image_line hv w
  have h := (isEssentialCurve_torus hv).image (Homeomorph.mulRight c)
  exact (hc ▸ h : IsEssentialCurve (level v w)).preimage_val fun h1 =>
    hw ((map_one _).symm.trans h1).symm

/-- A point of the circle other than `1` has an angle between `0` and `2 π`. -/
theorem exists_exp_eq {w : Circle} (hw : w ≠ 1) :
    ∃ θ ∈ Ioo 0 (2 * Real.pi), Circle.exp θ = w := by
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  rcases lt_trichotomy (Complex.arg w) 0 with h | h | h
  · exact ⟨Complex.arg w + 2 * Real.pi, ⟨by linarith, by linarith⟩, by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩
  · exact absurd (by rw [← Circle.exp_arg w, h, Circle.exp_zero]) hw
  · exact ⟨Complex.arg w, ⟨h, by linarith⟩, Circle.exp_arg w⟩

/-- Parallel curves that miss the puncture are isotopic on the punctured torus. -/
theorem isotopicB_preimage_level {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) {w w' : Circle} (hw : w ≠ 1)
    (hw' : w' ≠ 1) :
    IsotopicB (Subtype.val ⁻¹' level v w : Set ↥({1}ᶜ : Set (Circle × Circle)))
      (Subtype.val ⁻¹' level v w') := by
  obtain ⟨s, hs, hs1, hsv⟩ := exists_section hv
  obtain ⟨θ, hθ, rfl⟩ := exists_exp_eq hw
  obtain ⟨θ', hθ', rfl⟩ := exists_exp_eq hw'
  let c : unitInterval → Circle × Circle := fun t => s (Circle.exp (t * (θ' - θ)))
  have hc : ∀ t, Homeomorph.mulRight (c t) '' level v (Circle.exp θ) =
      level v (Circle.exp (θ + t * (θ' - θ))) := fun t => by rw [image_level, hsv, Circle.exp_add]
  have h := isotopicB_preimage_val (p := (1 : Circle × Circle))
    (G := fun t => Homeomorph.mulRight (c t)) (C := level v (Circle.exp θ))
    (continuous_snd.mul (hs.comp (f := fun x : unitInterval × (Circle × Circle) =>
      Circle.exp (x.1 * (θ' - θ))) (by fun_prop)))
    (Homeomorph.ext fun x => by simp [c, hs1]) fun t h1 => ?_
  · rwa [hc, Icc.coe_one, one_mul, add_sub_cancel] at h
  · rw [hc] at h1
    have h2 : Circle.exp (θ + t * (θ' - θ)) = Circle.exp 0 :=
      (Eq.trans (map_one (height v)).symm h1).symm.trans Circle.exp_zero.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    obtain ⟨h3, h4⟩ := (convex_Ioo 0 (2 * Real.pi)).add_smul_sub_mem hθ hθ' t.2
    simp only [smul_eq_mul, hm, zero_add] at h3 h4
    have h5 := (mul_pos_iff_of_pos_right Real.two_pi_pos).1 h3
    have h6 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    norm_cast at h5 h6
    omega

/-- Every essential curve of the punctured torus is isotopic to a parallel curve of a slope. -/
theorem exists_isotopicB_preimage_level {C : Set ↥({1}ᶜ : Set (Circle × Circle))}
    (hC : IsEssentialCurve C) : ∃ (v : ℤ × ℤ) (w : Circle), IsCoprime v.1 v.2 ∧ w ≠ 1 ∧
      IsotopicB C (Subtype.val ⁻¹' level v w) := by
  obtain ⟨p, q, h, hpq⟩ := exists_torusClass hC.image_val
  obtain ⟨G, hG, h0, h1⟩ := (CurveClass.mk_eq_mk_iff.1 hpq).ambientIsotopic
  -- translate back the image of the puncture
  let H : unitInterval → Circle × Circle ≃ₜ Circle × Circle := fun t =>
    (G t).trans (Homeomorph.mulRight (G t 1)⁻¹)
  have hmem : ∀ t, 1 ∉ H t '' (Subtype.val '' C) := by
    rintro t ⟨_, ⟨x, -, rfl⟩, hx⟩
    exact x.2 ((G t).injective (mul_inv_eq_one.1 hx))
  have hH := isotopicB_preimage_val (G := H)
    (hG.mul (hG.comp (continuous_fst.prodMk continuous_const)).inv)
    (Homeomorph.ext fun x => by simp [H, h0]) hmem
  have h2 : H 1 '' (Subtype.val '' C) = level (p, q) (height (p, q) (G 1 1)⁻¹) := by
    refine (image_comp (Homeomorph.mulRight (G 1 1)⁻¹) (G 1) _).trans ?_
    rw [h1]
    exact (congrArg _ (line_eq (v := (p, q)) h)).trans (by rw [image_level, one_mul])
  rw [preimage_image_eq _ Subtype.val_injective, h2] at hH
  refine ⟨(p, q), _, h, fun hw => hmem 1 ?_, hH⟩
  rw [h2, hw]
  exact map_one _

/-- The classes of the once-punctured torus are the slopes, and slopes of determinant one meet
once. -/
theorem slopes_puncturedTorus : JoinsClasses ↥({1}ᶜ : Set (Circle × Circle)) 1 ∧
    HasSlopes ↥({1}ᶜ : Set (Circle × Circle)) 1 ∧
      MeetAtLeast ↥({1}ᶜ : Set (Circle × Circle)) 1 := by
  let R : EssentialCurveClass ↥({1}ᶜ : Set (Circle × Circle)) → ℤ × ℤ → Prop := fun a v =>
    IsCoprime v.1 v.2 ∧ ∃ w ≠ 1, Subtype.val ⁻¹' level v w ∈ a
  -- members are isotopic on the torus to the curve of the slope
  have hiso : ∀ a v, R a v → ∀ C ∈ a, IsotopicB (line v) (Subtype.val '' C) := by
    rintro a v ⟨hv, w, hw, ha⟩ C hC
    have h := (EssentialCurveClass.isotopicB_of_mem ha hC).image_of_isEmbedding
      IsEmbedding.subtypeVal
    refine (isotopicB_level hv w).trans ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2] at h
    exact fun x hx h1 => hw (hx.symm.trans (by rw [mem_singleton_iff.1 h1, map_one]))
  refine properties_of_slopes (R := R) (fun a => ?_) (fun a v h => h.1) (fun v hv => ⟨_, hv, -1,
    Torus.neg_one_ne_one, isEssentialCurve_preimage_level hv Torus.neg_one_ne_one, rfl⟩) ?_ ?_
    (fun a v w hv hw => ?_) (fun a b v w ha hb C hC D hD => ?_) fun a b v w ha hb hvw => ?_
  · obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨v, w, hv, hw, h⟩ := exists_isotopicB_preimage_level hC
    exact ⟨v, hv, w, hw, EssentialCurveClass.mem_of_isotopicB ⟨hC, rfl⟩
      (isEssentialCurve_preimage_level hv hw) h⟩
  · rintro a v ⟨hv, w, hw, ha⟩
    refine ⟨hv.neg_neg, w⁻¹, inv_ne_one.2 hw, ?_⟩
    have h : ∀ x, height (-v) x = (height v x)⁻¹ := fun x => by
      simp [height, zpow_neg, mul_comm]
    simpa only [level, h, inv_inj] using ha
  · rintro a b v ⟨hv, w, hw, ha⟩ ⟨-, w', hw', hb⟩
    exact EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_of_isotopicB ha
      (isEssentialCurve_preimage_level hv hw') (isotopicB_preimage_level hv hw hw')) hb
  · obtain ⟨C, hC⟩ := a.exists_mk
    exact det_eq_zero_of_isotopicB hv.1 hw.1 ((hiso a v hv C hC).trans (hiso a w hw C hC).symm)
  · refine le_geometricIntersection fun C' D' h h' => ?_
    have hC' := (hiso a v ha C hC).trans
      ((IsotopicB.of_ambientIsotopic h.ambientIsotopic).image_of_isEmbedding IsEmbedding.subtypeVal)
    have hD' := (hiso b w hb D hD).trans
      ((IsotopicB.of_ambientIsotopic h'.ambientIsotopic).image_of_isEmbedding
        IsEmbedding.subtypeVal)
    have := natAbs_det_le ha.1 hb.1 hC' hD'
    rwa [← image_inter Subtype.val_injective, Subtype.val_injective.encard_image] at this
  · obtain ⟨z, -, hz⟩ := id ha.2
    obtain ⟨z', -, hz'⟩ := id hb.2
    refine ⟨_, hz, _, hz', (geometricIntersection_le_encard_inter_self _ _).trans
      (encard_le_one_iff.2 fun x y hx hy => Subtype.ext ?_)⟩
    have hd : v.1 * w.2 - v.2 * w.1 = 1 := (det_eq v w).symm.trans hvw
    have h1 := Torus.ncard_range_slopeMap_inter ha.1 hb.1 (by rw [hd]; exact one_ne_zero)
    rw [hd, Int.natAbs_one] at h1
    obtain ⟨u, hu⟩ := ncard_eq_one.1 h1
    have h2 : ∀ t, height v t = 1 → height w t = 1 → t = u := fun t hv hw =>
      hu.subset ⟨(line_eq ha.1).ge hv, (line_eq hb.1).ge hw⟩
    have h3 := (h2 (x * (y : Circle × Circle)⁻¹)
      (by rw [map_mul, map_inv, show height v x = z from hx.1, show height v y = z from hy.1,
        mul_inv_cancel])
      (by rw [map_mul, map_inv, show height w x = z' from hx.2, show height w y = z' from hy.2,
        mul_inv_cancel])).trans (h2 1 (map_one _) (map_one _)).symm
    exact mul_inv_eq_one.1 h3

end FurtherTheorems.CurveGraphDiameter
