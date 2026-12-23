/-
Group algebra of two tori in a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.StarAlgebra

/-!
# Stars of two tori

In a group let `e`, `d`, `b` and `e'`, `d'`, `b'` be named after the tubes and loops of two tori
in a row, `a` after the tube joining them and `z₀`, `z₁`, `z₂` after the necks.  The lantern at
the middle neck gives the star of the first torus, and the lantern of the second torus after a
multiplication gives the star of the second.  Together they show that the two half twists move
`a` alike, so that the crossed tube made with `d` crosses the other loop as the one made with `e`
does.

## Main results

* `BordismPresentation.MappingClass.flip_eq_thereBack`: the third curve of a lantern.
* `BordismPresentation.MappingClass.neck_star`, `tube_star`: the two stars.
* `BordismPresentation.MappingClass.half_conj_eq`: the half twists move `a` alike.
* `BordismPresentation.MappingClass.crossedRight_braid`: the crossing.
* `BordismPresentation.MappingClass.crossedLeft_braid`: its reversal.
-/

namespace BordismPresentation.MappingClass

variable {G : Type*} [Group G] {a b b' c d d' e e' f u x y z₀ z₁ z₂ Z : G}

/-- In a lantern with `u` for the product of two outer curves, a curve which braids with `b` is
the other inner one moved by the product there and back of `u` and `b`. -/
theorem flip_eq_thereBack (he : e * b * e = b * e * b) (hf : f * b * f = b * f * b)
    (hue : Commute u e) (hcb : Commute c b) (hZ : Commute Z (u * b * u⁻¹))
    (hl : e * f * c = Z * u) : f = b * u * b * e * (b * u * b)⁻¹ := by
  have h : e * f * b * (e * f)⁻¹ = u * b * u⁻¹ :=
    calc e * f * b * (e * f)⁻¹ = e * f * c * (c⁻¹ * b * c) * (e * f * c)⁻¹ := by group
      _ = Z * (u * b * u⁻¹) * Z⁻¹ := by
          rw [mul_assoc c⁻¹, ← hcb.eq, inv_mul_cancel_left, hl]; group
      _ = _ := by rw [hZ.eq, mul_inv_cancel_right]
  have h1 : f * b * f⁻¹ = b⁻¹ * f * b :=
    calc f * b * f⁻¹ = b⁻¹ * (b * f * b) * f⁻¹ := by group
      _ = b⁻¹ * f * b := by rw [← hf]; group
  have h2 : e⁻¹ * b * e = b * e * b⁻¹ :=
    calc e⁻¹ * b * e = e⁻¹ * (b * e * b) * b⁻¹ := by group
      _ = b * e * b⁻¹ := by rw [← he]; group
  calc f = b * (f * b * f⁻¹) * b⁻¹ := by rw [h1]; group
    _ = b * (e⁻¹ * (e * f * b * (e * f)⁻¹) * e) * b⁻¹ := by group
    _ = b * (e⁻¹ * u * b * (u⁻¹ * e)) * b⁻¹ := by rw [h]; group
    _ = b * u * (e⁻¹ * b * e) * u⁻¹ * b⁻¹ := by
        rw [hue.inv_right.symm.eq, hue.inv_left.eq]; group
    _ = _ := by rw [h2]; group

/-- The braid relation is preserved by homomorphisms. -/
theorem braid_map {H : Type*} [Group H] (f : G →* H) (h : x * y * x = y * x * y) :
    f x * f y * f x = f y * f x * f y := by
  rw [← map_mul, ← map_mul, h, map_mul, map_mul]

/-- A product with two commuting factors in either order. -/
theorem half_comm (h : Commute x y) : b * (x * y) * b * (y * x) = b * (x * y) * b * (x * y) := by
  rw [h.eq]

/-- Two chains of three with the ends exchanged have the same fourth power. -/
theorem pow_four_comm (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hxy : Commute x y) : (x * b * y) ^ 4 = (y * b * x) ^ 4 := by
  rw [pow_four_chain hx hy hxy, pow_four_chain hy hx hxy.symm, hxy.eq]

/-- **The star of the first torus**, from the lantern at its neck. -/
theorem neck_star (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b)
    (ha : a * b * a = b * a * b) (hde : Commute d e) (hda : Commute d a) (hea : Commute e a)
    (hz₁ : Commute z₁ (e * d * (d' * e'))) (hz₀ : Commute z₀ z₁)
    (hz₀' : Commute z₀ (d' * e')) (he' : Commute e' d')
    (hH : b * (d * e) * b * (e * d) * (b * (d * e) * b * (e * d)) = z₀ * z₁)
    (hl : z₁ * a * (b * (d * e) * b * (e * d) * a * (b * (d * e) * b * (e * d))⁻¹) =
      e * d * (d' * e')) :
    (d * a * e * b) ^ 3 = z₀ * e' * d' := by
  rw [half_comm hde] at hH hl
  have hs := star_eq hd he ha hde hda hea
  have hu : Commute (d * e) a := hda.mul_left hea
  have hK : b * (d * e) * b * (d * e) * a * (b * (d * e) * b * (d * e))⁻¹ =
      b * (d * e) * b * a * (b * (d * e) * b)⁻¹ := by
    calc _ = b * (d * e) * b * (d * e * a * (d * e)⁻¹) * (b * (d * e) * b)⁻¹ := by group
      _ = _ := by rw [hu.eq, mul_inv_cancel_right]
  rw [hK] at hl
  rw [hH] at hs
  generalize b * (d * e) * b * a * (b * (d * e) * b)⁻¹ = K at hl hs
  have hl' : a * K * z₁ = e * d * (d' * e') := by
    calc a * K * z₁ = z₁⁻¹ * (z₁ * a * K) * z₁ := by group
      _ = _ := by rw [hl, mul_assoc, ← hz₁.eq, inv_mul_cancel_left]
  have e₁ : d * e * (d * e * a * b) ^ 3 = d * e * (z₀ * e' * d') := by
    rw [← hs, hz₀.eq, ← mul_assoc, hl', hde.eq, mul_assoc z₀ e', he'.eq, mul_assoc (e * d),
      hz₀'.eq]
  rw [← mul_left_cancel e₁, mul_assoc d a e, ← hea.eq, ← mul_assoc]

/-- **The star of the second torus**, from its lantern after a multiplication and the chain of
its right tube, its loop and the joining tube. -/
theorem tube_star (hd : d' * b' * d' = b' * d' * b') (he : e' * b' * e' = b' * e' * b')
    (ha : a * b' * a = b' * a * b') (hf : f * b' * f = b' * f * b') (hde : Commute d' e')
    (hda : Commute d' a) (hea : Commute e' a) (hcb : Commute c b')
    (hzb : Commute (z₂ * e) b') (hzd : Commute (z₂ * e) (d' * a))
    (hdc : Commute d c)
    (hH : b' * (d' * a) * b' * (a * d') * (b' * (d' * a) * b' * (a * d')) = d * c)
    (hl : e' * f * c = z₂ * d' * a * e) (hze : Commute e (d' * a)) :
    (d' * a * e' * b') ^ 3 = z₂ * e * d := by
  rw [half_comm hda] at hH
  have hu : Commute (d' * a) e' := hde.mul_left hea.symm
  have hl' : e' * f * c = z₂ * e * (d' * a) := by
    rw [hl, mul_assoc z₂ e, hze.eq, mul_assoc z₂ d', mul_assoc z₂]
  have hfl := flip_eq_thereBack he hf hu hcb
    ((hzd.mul_right hzb).mul_right hzd.inv_right) hl'
  have hs := star_eq hd ha he hda hde hea.symm
  rw [← hfl, hH] at hs
  refine mul_left_cancel (a := d' * a) ?_
  calc d' * a * (d' * a * e' * b') ^ 3 = e' * f * (d * c) := hs.symm
    _ = e' * f * c * d := by rw [hdc.eq, ← mul_assoc]
    _ = _ := by rw [hl', hzd.eq, mul_assoc]

/-- **The half twists of the two tori move the joining tube alike.** -/
theorem half_conj_eq (hd : d' * b' * d' = b' * d' * b') (he : e' * b' * e' = b' * e' * b')
    (ha : a * b' * a = b' * a * b') (hde : Commute d' e')
    (hda : Commute d' a) (hea : Commute e' a) (hz : Commute z₁ (e * d * (d' * e')))
    (hzD : Commute z₂ (e * d))
    (hl : z₁ * a * f = e * d * (d' * e')) (hed : Commute (e * d) (d' * e'))
    (hH : b' * (d' * e') * b' * (e' * d') * (b' * (d' * e') * b' * (e' * d')) = z₁ * z₂)
    (hS : (d' * a * e' * b') ^ 3 = z₂ * e * d) :
    b' * (d' * e') * b' * (e' * d') * a * (b' * (d' * e') * b' * (e' * d'))⁻¹ = f := by
  rw [half_comm hde] at hH ⊢
  have hu : Commute (d' * e') a := hda.mul_left hea
  have hs := star_eq hd he ha hde hda hea
  rw [hH, mul_assoc d' e' a, hea.eq, ← mul_assoc d' a e', hS] at hs
  calc b' * (d' * e') * b' * (d' * e') * a * (b' * (d' * e') * b' * (d' * e'))⁻¹
      = b' * (d' * e') * b' * (d' * e' * a * (d' * e')⁻¹) * (b' * (d' * e') * b')⁻¹ := by group
    _ = b' * (d' * e') * b' * a * (b' * (d' * e') * b')⁻¹ := by
        rw [hu.eq, mul_inv_cancel_right]
    _ = a⁻¹ * (a * (b' * (d' * e') * b' * a * (b' * (d' * e') * b')⁻¹) * (z₁ * z₂)) *
          (z₁ * z₂)⁻¹ := by group
    _ = a⁻¹ * (d' * e' * (e * d) * z₂) * (z₁ * z₂)⁻¹ := by
        rw [hs, mul_assoc z₂ e d, hzD.eq, ← mul_assoc (d' * e')]
    _ = a⁻¹ * z₁⁻¹ * (e * d * (d' * e')) := by
        rw [← hed.eq]
        calc _ = a⁻¹ * ((e * d * (d' * e')) * (z₁⁻¹ * 1)) := by group
          _ = _ := by rw [mul_one, ← hz.inv_left.eq]; group
    _ = f := by rw [← hl]; group

/-- **The crossed tube of the right tubes crosses the loop** when that of the left tubes does. -/
theorem crossedRight_braid (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b)
    (hd' : d' * b' * d' = b' * d' * b') (he' : e' * b' * e' = b' * e' * b')
    (hde : Commute d e) (hde' : Commute d' e')
    (hbb : Commute b b') (hdb : Commute d b') (heb : Commute e b')
    (hdb' : Commute d' b) (heb' : Commute e' b) (hdd : Commute d d') (hed : Commute e d')
    (hee : Commute e e')
    (hK : b' * (d' * e') * b' * (e' * d') * a * (b' * (d' * e') * b' * (e' * d'))⁻¹ =
      b * (d * e) * b * (e * d) * a * (b * (d * e) * b * (e * d))⁻¹)
    (hc : (e * b * a) ^ 4 * e'⁻¹ * b' * ((e * b * a) ^ 4 * e'⁻¹) =
      b' * ((e * b * a) ^ 4 * e'⁻¹) * b') :
    (d * b * a) ^ 4 * d'⁻¹ * b' * ((d * b * a) ^ 4 * d'⁻¹) =
      b' * ((d * b * a) ^ 4 * d'⁻¹) * b' := by
  obtain ⟨hb, h1, h2⟩ := half_spec hd he hde
  obtain ⟨hb', h1', h2'⟩ := half_spec hd' he' hde'
  rw [half_comm hde, half_comm hde'] at hK
  have hue : Commute (d * e) e := hde.mul_left (Commute.refl e)
  have hud : Commute (d * e) d := (Commute.refl d).mul_left hde.symm
  have hue' : Commute (d' * e') e' := hde'.mul_left (Commute.refl e')
  let H := b * (d * e) * b * (d * e)
  let H' := b' * (d' * e') * b' * (d' * e')
  have hHd : SemiconjBy H d e := SemiconjBy.mul_left h1 hud
  have hH'e : SemiconjBy H' e' d' := SemiconjBy.mul_left h2' hue'
  have hHb : Commute H b := hb
  have hH'b : Commute H' b' := hb'
  have hH'x : ∀ w : G, Commute b' w → Commute d' w → Commute e' w → Commute H' w :=
    fun w p q r => ((p.mul_left (q.mul_left r)).mul_left p).mul_left (q.mul_left r)
  have hHx : ∀ w : G, Commute b w → Commute d w → Commute e w → Commute H w :=
    fun w p q r => ((p.mul_left (q.mul_left r)).mul_left p).mul_left (q.mul_left r)
  let φ := MulAut.conj (H⁻¹ * H')
  have step : ∀ {w w' w'' : G}, SemiconjBy H' w w' → SemiconjBy H w'' w' → φ w = w'' :=
    fun {w w' w''} p q => by
      show H⁻¹ * H' * w * (H⁻¹ * H')⁻¹ = w''
      calc _ = H⁻¹ * (H' * w * H'⁻¹) * H := by group
        _ = H⁻¹ * w' * H := by rw [p.eq, mul_inv_cancel_right]
        _ = _ := by rw [mul_assoc, ← q.eq, inv_mul_cancel_left]
  have φe : φ e = d := step (hH'x e heb.symm hed.symm hee.symm) hHd
  have φb : φ b = b := step (hH'x b hbb.symm hdb' heb') hHb
  have φe' : φ e' = d' := step hH'e (hHx d' hdb'.symm hdd hed)
  have φb' : φ b' = b' := step hH'b (hHx b' hbb hdb heb)
  have φa : φ a = a := by
    show H⁻¹ * H' * a * (H⁻¹ * H')⁻¹ = a
    calc _ = H⁻¹ * (H' * a * H'⁻¹) * H := by group
      _ = _ := by simp only [H, H', hK]; group
  have h := congrArg φ hc
  simpa only [map_mul, map_pow, map_inv, φe, φb, φe', φb', φa] using h

/-- **The mirror image** of the crossing: the chain read from the other end. -/
theorem crossedLeft_braid (hd : d * b * d = b * d * b) (ha : b * a * b = a * b * a)
    (ha' : a * b' * a = b' * a * b') (hd' : b' * d' * b' = d' * b' * d') (hda : Commute d a)
    (hdb : Commute d b') (hdd : Commute d d') (hbb : Commute b b') (hbd : Commute b d')
    (had : Commute a d')
    (hc : (d * b * a) ^ 4 * d'⁻¹ * b' * ((d * b * a) ^ 4 * d'⁻¹) =
      b' * ((d * b * a) ^ 4 * d'⁻¹) * b') :
    (d' * b' * a) ^ 4 * d⁻¹ * b * ((d' * b' * a) ^ 4 * d⁻¹) =
      b * ((d' * b' * a) ^ 4 * d⁻¹) * b := by
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := exists_reverse hd ha ha' hd' hda hdb hdd hbb hbd had
  have h := congrArg (MulAut.conj g) hc
  simpa only [map_mul, map_pow, map_inv, MulAut.conj_apply, g1, g2, g3, g4, g5] using h

end BordismPresentation.MappingClass
