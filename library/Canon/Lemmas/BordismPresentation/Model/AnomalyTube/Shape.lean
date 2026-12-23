/-
A bubble with one positive twist is doubled into the product of the square and the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.AnomalyTube.Tube
import Canon.Lemmas.BordismPresentation.Model.BubbleShape
import Canon.Lemmas.BordismPresentation.Model.LegTwists

/-!
# The shape of the bubble with one positive twist

In a standard model of a pair of pants the isomorphism which is a Dehn twist on the first leg and
the identity on the second is the radial turn about the first centre, so the map of the tube
presents the product of the segment and the cylinder over the circle as the shape doubled along
this isomorphism.  This product is the shape of the identity.

## Main results

* `BordismPresentation.Model.Anomaly.exists_isDoubledShape`: the doubled shape.
-/

open Set Real Function
open scoped Manifold ContDiff
open Manifold (halfLineMk)
open BordismB BordismB.PlanarBalance BordismB.TwoBordism
open BordismPresentation.Fold (left right)

noncomputable section

namespace BordismPresentation.Model.Anomaly

variable {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}

/-- The coordinate of a point of a standard pair of pants, as a point of the set of the model. -/
def pantsPoint (h : IsStandardPants m ι) (p : m.carrier) : pantsSet :=
  ⟨ι p, h.2.1.le (mem_range_self p)⟩

theorem pantsPoint_inl (h : IsStandardPants m ι) (w : Circle) :
    (pantsPoint h (m.inCollar (halfLineMk 0, Sum.inl w)) : ℂ) + 1 / 4 = 1 / 12 * w := by
  refine (congrArg (· + 1 / 4) (h.2.2.1 (halfLineMk 0, w))).trans ?_
  simp [halfLineMk]
  ring

theorem pantsPoint_inr (h : IsStandardPants m ι) (w : Circle) :
    (pantsPoint h (m.inCollar (halfLineMk 0, Sum.inr w)) : ℂ) - 1 / 4 = 1 / 12 * w := by
  refine (congrArg (· - 1 / 4) (h.2.2.2.1 (halfLineMk 0, w))).trans ?_
  simp [halfLineMk]

theorem pantsPoint_outCollar (h : IsStandardPants m ι) (w : Circle) :
    (pantsPoint h (m.outCollar (halfLineMk 0, w)) : ℂ) = w := by
  refine (h.2.2.2.2 (halfLineMk 0, w)).trans ?_
  simp [halfLineMk]

/-- A point lies on one of the two legs exactly when it is a point of the incoming end. -/
theorem on_leg_iff (h : IsStandardPants m ι) (p : m.carrier) :
    (‖(pantsPoint h p : ℂ) + 1 / 4‖ = 1 / 12 ∨ ‖(pantsPoint h p : ℂ) - 1 / 4‖ = 1 / 12) ↔
      ∃ x, p = m.inCollar (halfLineMk 0, x) := by
  have hc : ∀ (z : ℂ), ‖z‖ = 1 / 12 → ∃ w : Circle, z = 1 / 12 * w := fun z hz =>
    ⟨⟨12 * z, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, hz]; norm_num)⟩,
      show z = 1 / 12 * (12 * z) by ring⟩
  have hn : ∀ w : Circle, ‖(1 / 12 : ℂ) * w‖ = 1 / 12 := fun w => by
    rw [norm_mul, Circle.norm_coe]; norm_num
  constructor
  · rintro (hp | hp) <;> obtain ⟨w, hw⟩ := hc _ hp
    · exact ⟨Sum.inl w, h.1.1 (add_right_cancel (hw.trans (pantsPoint_inl h w).symm))⟩
    · exact ⟨Sum.inr w, h.1.1 (sub_left_injective (hw.trans (pantsPoint_inr h w).symm))⟩
  · rintro ⟨w | w, rfl⟩
    · exact Or.inl ((congrArg norm (pantsPoint_inl h w)).trans (hn w))
    · exact Or.inr ((congrArg norm (pantsPoint_inr h w)).trans (hn w))

/-- The isomorphism of the pants with the twist on the first leg, in the model. -/
theorem legsDiffeo_twist (h : IsStandardPants m ι) {G : ℝ → ℝ}
    (hG : ∀ r, legRadius 1 ≤ r → G r = 1)
    {D : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)}
    (hD : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm (u, Circle.exp (2 * π * G (legRadius u)) * w))
    (x : m.carrier) :
    ι (legsDiffeo m D (CollarDiffeo.refl _) x) = radialTurn (-1 / 4) G (-(2 * π), ι x) := by
  have e := legsDiffeo_eq_radialTurn h hG (i := 1) (j := 0) (px := D)
    (py := CollarDiffeo.refl (BordismB.cylinder circle))
    (fun u w => by rw [hD]; norm_num) (fun u w => by simp) x
  simpa [radialTurn] using e

/-- **The doubled shape.**  The bubble with the positive twist on the first leg has, by the map
of the tube, the shape of the identity of the cylinder over the circle. -/
theorem exists_isDoubledShape (h : IsStandardPants m ι) {G : ℝ → ℝ} {a : ℝ}
    (hGc : Continuous G) (ha : 1 / 12 ≤ a) (hG₀ : ∀ r ≤ a, G r = 0)
    (hG₁ : ∀ r, legRadius 1 ≤ r → G r = 1)
    {D : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)}
    (hD : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm (u, Circle.exp (2 * π * G (legRadius u)) * w)) :
    ∃ Φ, IsDoubledShape (legsDiffeo m D (CollarDiffeo.refl _))
      (cylinderShape (S := BordismB.cylinder circle) id) Φ := by
  have hG : IsLegProfile G :=
    ⟨hGc, hG₀ _ ha, fun r hr => hG₁ r (legRadius_one_mem.2.le.trans hr)⟩
  let c₁ := (cylinderDiffeomorph circle).symm
  let T : Icc (0 : ℝ) 1 × m.carrier → (ℝ × ℝ) × Circle := fun p =>
    tubeMap hG (p.1, pantsPoint h p.2)
  let Φ : Icc (0 : ℝ) 1 × m.carrier → Icc (0 : ℝ) 1 × (BordismB.cylinder circle).carrier :=
    fun p => (⟨(T p).1.1, (tubeMap_mem hG _).1⟩, c₁ (⟨(T p).1.2, (tubeMap_mem hG _).2⟩, (T p).2))
  have hpt : Continuous (pantsPoint h) := h.1.2.1.continuous.subtype_mk _
  have hTc : Continuous T :=
    (continuous_tubeMap hG).comp (continuous_fst.prodMk (hpt.comp continuous_snd))
  have hΦ : ∀ p q, Φ p = Φ q ↔ T p = T q := fun p q => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₂, e₃⟩ := Prod.mk.inj (c₁.injective e₂)
      exact Prod.ext (Prod.ext (congrArg Subtype.val e₁) (congrArg Subtype.val e₂)) e₃
    · simp only [Φ, e]
  have hin : ∀ y : Circle, (BordismB.cylinder circle).inCollar (halfLineMk 0, y) =
      c₁ (left, y) := fun y => cylinderInCollar_zero y
  have hout : ∀ y : Circle, (BordismB.cylinder circle).outCollar (halfLineMk 0, y) =
      c₁ (right, y) := fun y => cylinderOutCollar_zero y
  have hwaist : ∀ (s : Icc (0 : ℝ) 1) (y : Circle) (a b : Icc (0 : ℝ) 1),
      squareLoop (turn s) = ((a : ℝ), (b : ℝ)) →
      Φ (s, m.outCollar (halfLineMk 0, y)) = (a, c₁ (b, y)) := fun s y a b hab => by
    have e : T (s, m.outCollar (halfLineMk 0, y)) = (((a : ℝ), (b : ℝ)), y) :=
      (tubeMap_waist hG s (pantsPoint_outCollar h y)).trans (by rw [hab])
    simp only [Φ, e]
  have hmap : IsDoubledMap (legsDiffeo m D (CollarDiffeo.refl _)) Φ := fun p q => by
    obtain ⟨s, p⟩ := p
    obtain ⟨t, q⟩ := q
    rw [hΦ, tubeMap_eq_iff]
    have hj : pantsPoint h p = pantsPoint h q ↔ p = q :=
      ⟨fun e => h.1.1 (congrArg Subtype.val e), fun e => e ▸ rfl⟩
    have hL : ∀ x y : m.carrier,
        (pantsPoint h y : ℂ) = radialTurn (-1 / 4) G (-(2 * π), (pantsPoint h x : ℂ)) ↔
          y = legsDiffeo m D (CollarDiffeo.refl _) x := fun x y =>
      ⟨fun e => h.1.1 (e.trans (legsDiffeo_twist h hG₁ hD x).symm),
        fun e => e ▸ legsDiffeo_twist h hG₁ hD x⟩
    have hs0 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 ↔ s = left :=
      fun s => ⟨fun e => Subtype.ext e, fun e => by rw [e]⟩
    have hs1 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 1 ↔ s = right :=
      fun s => ⟨fun e => Subtype.ext e, fun e => by rw [e]⟩
    refine or_congr (by simp only [Prod.ext_iff, hj]) (or_congr ?_ (or_congr ?_ ?_))
    · dsimp only
      rw [hj, on_leg_iff h]
      exact ⟨fun ⟨e, x, hx⟩ => ⟨x, hx, e ▸ hx⟩, fun ⟨x, hx, hx'⟩ => ⟨hx.trans hx'.symm, x, hx⟩⟩
    · dsimp only
      rw [hL, hs0, hs1, Prod.ext_iff]
    · dsimp only
      rw [hL, hs0, hs1, Prod.ext_iff]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩
  refine ⟨Φ, ?_, ?_, hmap, fun u s y hs => ?_, fun u s y hs => ?_, fun u s y hs => ?_,
    fun u s y hs => ?_⟩
  · exact (Continuous.subtype_mk (continuous_fst.comp (continuous_fst.comp hTc)) _).prodMk
      (c₁.continuous.comp ((Continuous.subtype_mk
        (continuous_snd.comp (continuous_fst.comp hTc)) _).prodMk (continuous_snd.comp hTc)))
  · rintro ⟨a', c⟩
    obtain ⟨⟨b, w⟩, rfl⟩ := c₁.surjective c
    obtain ⟨⟨s, z⟩, hz⟩ := exists_tubeMap_eq hG a'.2 b.2 w
    obtain ⟨p, hp⟩ : (z : ℂ) ∈ range ι := h.2.1.ge z.2
    refine ⟨(s, p), ?_⟩
    have e : T (s, p) = (((a' : ℝ), (b : ℝ)), w) :=
      (congrArg (fun q => tubeMap hG (s, q)) (Subtype.ext hp)).trans hz
    simp only [Φ, e]
    rfl
  · exact (hwaist s y left u (by rw [hs]; exact squareLoop_left u.2.1 u.2.2)).symm
  · exact (hwaist s y right u (by rw [hs]; exact squareLoop_right u.2.1 u.2.2)).symm
  · rw [hwaist s y u left (by rw [hs]; exact squareLoop_bottom u.2.1 u.2.2)]
    exact congrArg (Prod.mk u) (hin y)
  · have e : turn (s : ℝ) = turn (1 / 8 - (u : ℝ) / 4) := by
      rcases hs with hs | hs
      · rw [hs]
      · rw [hs, show (9 / 8 - (u : ℝ) / 4) = 1 / 8 - (u : ℝ) / 4 + 1 by ring, turn_add, turn_one,
          mul_one]
    rw [hwaist s y u right (by rw [e]; exact squareLoop_top u.2.1 u.2.2)]
    exact congrArg (Prod.mk u) (hout y)

end BordismPresentation.Model.Anomaly
