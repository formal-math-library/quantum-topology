/-
Group algebra of three commuting elements which braid with a fourth.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ChainAlgebra

/-!
# The star and the reversal of a chain

In a group let `x`, `y`, `v` commute with one another and braid with `b`, as the twists of the
curves which cross one loop of a row of tori do.  With `T = b * (x * y) * b` the lantern with
`v` and `T * v * T⁻¹` and the chain of `x`, `b`, `y` combine to the star `(v * (x * y) * b) ^ 3`,
which is symmetric in `x`, `y` and `v`.  Five elements in a chain are reversed by a conjugation.

## Main results

* `BordismPresentation.MappingClass.pow_four_chain`: `(x * b * y) ^ 4` is the square of the half
  twist.
* `BordismPresentation.MappingClass.star_eq`: the star as a lantern times a chain.
* `BordismPresentation.MappingClass.exists_reverse`: the reversal of a chain of five.
-/

namespace BordismPresentation.MappingClass

variable {G : Type*} [Group G] {b x y v : G}

/-- The product there and back of two tubes commutes with their product. -/
theorem commute_thereBack_pair (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hxy : Commute x y) : Commute (b * (x * y) * b) (x * y) := by
  obtain ⟨-, h1, h2⟩ := half_spec hx hy hxy
  show b * (x * y) * b * (x * y) = x * y * (b * (x * y) * b)
  rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc, hxy.symm.eq]

/-- The fourth power of a chain of three is the square of its half twist. -/
theorem pow_four_chain (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hxy : Commute x y) :
    (x * b * y) ^ 4 = b * (x * y) * b * (x * y) * (b * (x * y) * b * (x * y)) := by
  obtain ⟨-, h1, -⟩ := half_spec hx hy hxy
  have h : x * b * y * (x * b * y) = b * (x * y) * b * (y * y) := by
    calc x * b * y * (x * b * y) = x * b * (y * x) * b * y := by group
      _ = x * (b * (x * y) * b) * y := by rw [hxy.symm.eq]; group
      _ = b * (x * y) * b * y * y := by
          obtain ⟨-, -, h2⟩ := half_spec hx hy hxy
          rw [← h2]
      _ = _ := mul_assoc _ _ _
  have hc := commute_thereBack_pair hx hy hxy
  have hy2 : y * y * (b * (x * y) * b) = b * (x * y) * b * (x * x) := by
    calc y * y * (b * (x * y) * b) = y * (y * (b * (x * y) * b)) := mul_assoc _ _ _
      _ = y * (b * (x * y) * b * x) := congrArg _ h1.symm
      _ = y * (b * (x * y) * b) * x := (mul_assoc _ _ _).symm
      _ = b * (x * y) * b * x * x := congrArg (· * x) h1.symm
      _ = _ := mul_assoc _ _ _
  generalize b * (x * y) * b = T at h hc hy2 ⊢
  calc (x * b * y) ^ 4 = x * b * y * (x * b * y) * (x * b * y * (x * b * y)) := by
        simp only [pow_succ, pow_zero, one_mul]; group
    _ = T * (y * y * T) * (y * y) := by rw [h]; group
    _ = T * T * (x * x * (y * y)) := by rw [hy2]; group
    _ = T * (T * (x * y)) * (x * y) := by
        rw [show x * x * (y * y) = x * y * (x * y) by rw [hxy.mul_mul_mul_comm]]; group
    _ = T * (x * y * T) * (x * y) := congrArg (fun t => T * t * (x * y)) hc.eq
    _ = _ := by group

/-- The half twist keeps the loop and exchanges the tubes, and its square commutes with them. -/
theorem half_sq_commute (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hxy : Commute x y) :
    Commute (b * (x * y) * b * (x * y) * (b * (x * y) * b * (x * y))) x ∧
      Commute (b * (x * y) * b * (x * y) * (b * (x * y) * b * (x * y))) b ∧
        Commute (b * (x * y) * b * (x * y) * (b * (x * y) * b * (x * y))) y := by
  obtain ⟨hb, h1, h2⟩ := half_spec hx hy hxy
  have hu := commute_thereBack_pair hx hy hxy
  have hux : Commute (x * y) x := (Commute.refl x).mul_left hxy.symm
  have huy : Commute (x * y) y := hxy.mul_left (Commute.refl y)
  have hb' : Commute (b * (x * y) * b * (x * y)) b := hb
  refine ⟨?_, hb'.mul_left hb', ?_⟩
  · generalize b * (x * y) * b = T at h1 h2 hu ⊢
    have hX : T * (x * y) * x = y * (T * (x * y)) := by
      rw [mul_assoc, hux.eq, ← mul_assoc, h1, mul_assoc]
    have hY : T * (x * y) * y = x * (T * (x * y)) := by
      rw [mul_assoc, huy.eq, ← mul_assoc, h2, mul_assoc]
    show _ * x = x * _
    rw [mul_assoc, hX, ← mul_assoc, hY, mul_assoc]
  · generalize b * (x * y) * b = T at h1 h2 hu ⊢
    have hX : T * (x * y) * x = y * (T * (x * y)) := by
      rw [mul_assoc, hux.eq, ← mul_assoc, h1, mul_assoc]
    have hY : T * (x * y) * y = x * (T * (x * y)) := by
      rw [mul_assoc, huy.eq, ← mul_assoc, h2, mul_assoc]
    show _ * y = y * _
    rw [mul_assoc, hY, ← mul_assoc, hX, mul_assoc]

/-- With `T` the product there and back of `x * y` and `b`, the product `v * T * v * T * (x * y)`
is a third power. -/
theorem star_step (hv : v * b * v = b * v * b) (huv : Commute (x * y) v) :
    v * (b * (x * y) * b) * v * (b * (x * y) * b) * (x * y) = (v * b * (x * y)) ^ 3 := by
  generalize x * y = u at huv ⊢
  calc v * (b * u * b) * v * (b * u * b) * u = v * b * u * (b * v * b) * u * b * u := by group
    _ = v * b * u * v * b * (v * u) * b * u := by rw [← hv]; group
    _ = v * b * u * v * b * (u * v) * b * u := by rw [huv.eq]
    _ = _ := by simp only [pow_succ, pow_zero, one_mul]; group

/-- The star commutes with the product of two of its elements. -/
theorem commute_star_pair (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hv : v * b * v = b * v * b) (hxy : Commute x y) (hxv : Commute x v) (hyv : Commute y v) :
    Commute (x * y) ((v * b * (x * y)) ^ 3) := by
  have hu : Commute (x * y) v := hxv.mul_left hyv
  rw [← star_step hv hu]
  have hT : Commute (x * y) (b * (x * y) * b) := (commute_thereBack_pair hx hy hxy).symm
  exact (((hu.mul_right hT).mul_right hu).mul_right hT).mul_right (Commute.refl _)

/-- **The star as a lantern times a chain.** -/
theorem star_eq (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hv : v * b * v = b * v * b) (hxy : Commute x y) (hxv : Commute x v) (hyv : Commute y v) :
    v * (b * (x * y) * b * v * (b * (x * y) * b)⁻¹) *
        (b * (x * y) * b * (x * y) * (b * (x * y) * b * (x * y))) =
      x * y * (x * y * v * b) ^ 3 := by
  have hT := commute_thereBack_pair hx hy hxy
  have hu : Commute (x * y) v := hxv.mul_left hyv
  have hC := commute_star_pair hx hy hv hxy hxv hyv
  have hC' : (x * y * v * b) ^ 3 = (v * b * (x * y)) ^ 3 := by
    calc (x * y * v * b) ^ 3 = x * y * (v * b * (x * y)) ^ 3 * (x * y)⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = _ := by rw [hC.eq, mul_inv_cancel_right]
  rw [hC', hC.eq, ← star_step hv hu]
  generalize b * (x * y) * b = T at hT ⊢
  calc _ = v * T * v * (T⁻¹ * (T * (x * y))) * (T * (x * y)) := by group
    _ = v * T * v * (x * y * T) * (x * y) := by group
    _ = _ := by rw [← hT.eq]; group

section Reverse

variable {c₁ c₂ c₃ c₄ c₅ : G}

/-- **A chain of five is reversed by a conjugation.** -/
theorem exists_reverse (h12 : c₁ * c₂ * c₁ = c₂ * c₁ * c₂) (h23 : c₂ * c₃ * c₂ = c₃ * c₂ * c₃)
    (h34 : c₃ * c₄ * c₃ = c₄ * c₃ * c₄) (h45 : c₄ * c₅ * c₄ = c₅ * c₄ * c₅)
    (h13 : Commute c₁ c₃) (h14 : Commute c₁ c₄) (h15 : Commute c₁ c₅) (h24 : Commute c₂ c₄)
    (h25 : Commute c₂ c₅) (h35 : Commute c₃ c₅) :
    ∃ g : G, g * c₁ * g⁻¹ = c₅ ∧ g * c₂ * g⁻¹ = c₄ ∧ g * c₃ * g⁻¹ = c₃ ∧
      g * c₄ * g⁻¹ = c₂ ∧ g * c₅ * g⁻¹ = c₁ := by
  -- the half twist of the six points, grown one point at a time
  let D₂ := c₂ * c₁
  let D₃ := c₃ * D₂
  let D₄ := c₄ * D₃
  let D₅ := c₅ * D₄
  have a22 : SemiconjBy D₂ c₂ c₁ :=
    show c₂ * c₁ * c₂ = c₁ * (c₂ * c₁) by rw [← h12, mul_assoc]
  have a32 : SemiconjBy D₃ c₂ c₁ := (SemiconjBy.mul_left h13.symm a22)
  have a33 : SemiconjBy D₃ c₃ c₂ :=
    show c₃ * (c₂ * c₁) * c₃ = c₂ * (c₃ * (c₂ * c₁)) by
      calc _ = c₃ * c₂ * (c₁ * c₃) := by group
        _ = c₃ * c₂ * c₃ * c₁ := by rw [h13.eq]; group
        _ = _ := by rw [← h23]; group
  have a42 : SemiconjBy D₄ c₂ c₁ := SemiconjBy.mul_left h14.symm a32
  have a43 : SemiconjBy D₄ c₃ c₂ := SemiconjBy.mul_left h24.symm a33
  have a44 : SemiconjBy D₄ c₄ c₃ :=
    show c₄ * (c₃ * (c₂ * c₁)) * c₄ = c₃ * (c₄ * (c₃ * (c₂ * c₁))) by
      calc _ = c₄ * c₃ * (c₂ * c₁ * c₄) := by group
        _ = c₄ * c₃ * (c₄ * (c₂ * c₁)) := by rw [(h24.mul_left h14).eq]
        _ = c₄ * c₃ * c₄ * (c₂ * c₁) := by group
        _ = _ := by rw [← h34]; group
  have a52 : SemiconjBy D₅ c₂ c₁ := SemiconjBy.mul_left h15.symm a42
  have a53 : SemiconjBy D₅ c₃ c₂ := SemiconjBy.mul_left h25.symm a43
  have a54 : SemiconjBy D₅ c₄ c₃ := SemiconjBy.mul_left h35.symm a44
  have a55 : SemiconjBy D₅ c₅ c₄ :=
    show c₅ * (c₄ * (c₃ * (c₂ * c₁))) * c₅ = c₄ * (c₅ * (c₄ * (c₃ * (c₂ * c₁)))) by
      calc _ = c₅ * c₄ * (c₃ * (c₂ * c₁) * c₅) := by group
        _ = c₅ * c₄ * (c₅ * (c₃ * (c₂ * c₁))) := by rw [(h35.mul_left (h25.mul_left h15)).eq]
        _ = c₅ * c₄ * c₅ * (c₃ * (c₂ * c₁)) := by group
        _ = _ := by rw [← h45]; group
  -- two successive descending products carry the first element to the last
  have pair : ∀ {a c : G} {P : G}, a * c * a = c * a * c → SemiconjBy P c₁ a →
      SemiconjBy (a * c * P) c₁ c := fun {a c P} h hP =>
    SemiconjBy.mul_left (show a * c * a = c * (a * c) by rw [h, mul_assoc]) hP
  have p₁ : SemiconjBy (c₁ * D₂) c₁ c₂ :=
    show c₁ * (c₂ * c₁) * c₁ = c₂ * (c₁ * (c₂ * c₁)) by
      calc _ = c₁ * c₂ * c₁ * c₁ := by group
        _ = c₂ * c₁ * c₂ * c₁ := by rw [h12]
        _ = _ := by group
  have e₂ : D₂ * D₃ = c₂ * c₃ * (c₁ * D₂) := by
    calc D₂ * D₃ = c₂ * (c₁ * c₃) * D₂ := by simp only [D₂, D₃]; group
      _ = _ := by rw [h13.eq]; group
  have e₃ : D₃ * D₄ = c₃ * c₄ * (c₂ * c₃ * (c₁ * D₂)) := by
    calc D₃ * D₄ = c₃ * (D₂ * c₄) * D₃ := by simp only [D₂, D₃, D₄]; group
      _ = c₃ * c₄ * (D₂ * D₃) := by rw [(h24.mul_left h14).eq]; simp only [D₂]; group
      _ = _ := by rw [e₂]
  have e₄ : D₄ * D₅ = c₄ * c₅ * (c₃ * c₄ * (c₂ * c₃ * (c₁ * D₂))) := by
    calc D₄ * D₅ = c₄ * (D₃ * c₅) * D₄ := by simp only [D₂, D₃, D₄, D₅]; group
      _ = c₄ * c₅ * (D₃ * D₄) := by
        rw [(h35.mul_left (h25.mul_left h15)).eq]; simp only [D₂, D₃]; group
      _ = _ := by rw [e₃]
  -- the half twists of three, four, five and six points
  let g₂ := c₁ * D₂
  let g₃ := g₂ * D₃
  let g₄ := g₃ * D₄
  have b21 : SemiconjBy g₂ c₁ c₂ := p₁
  have b22 : SemiconjBy g₂ c₂ c₁ := SemiconjBy.mul_left rfl a22
  have b31 : SemiconjBy g₃ c₁ c₃ := by
    show SemiconjBy (c₁ * D₂ * D₃) c₁ c₃
    rw [mul_assoc, e₂]
    exact SemiconjBy.mul_left h13 (pair h23 p₁)
  have b32 : SemiconjBy g₃ c₂ c₂ := b21.mul_left a32
  have b33 : SemiconjBy g₃ c₃ c₁ := b22.mul_left a33
  have b41 : SemiconjBy g₄ c₁ c₄ := by
    show SemiconjBy (g₂ * D₃ * D₄) c₁ c₄
    rw [mul_assoc, e₃]
    exact SemiconjBy.mul_left (h14.mul_left (h24.mul_left h14)) (pair h34 (pair h23 p₁))
  have b42 : SemiconjBy g₄ c₂ c₃ := b31.mul_left a42
  have b43 : SemiconjBy g₄ c₃ c₂ := b32.mul_left a43
  have b44 : SemiconjBy g₄ c₄ c₁ := b33.mul_left a44
  have b51 : SemiconjBy (g₄ * D₅) c₁ c₅ := by
    show SemiconjBy (g₃ * D₄ * D₅) c₁ c₅
    rw [mul_assoc, e₄]
    exact SemiconjBy.mul_left
      ((h15.mul_left (h25.mul_left h15)).mul_left (h35.mul_left (h25.mul_left h15)))
      (pair h45 (pair h34 (pair h23 p₁)))
  have move : ∀ {k a a' : G}, SemiconjBy k a a' → k * a * k⁻¹ = a' := fun {k a a'} h => by
    rw [h.eq, mul_inv_cancel_right]
  exact ⟨g₄ * D₅, move b51, move (b41.mul_left a52), move (b42.mul_left a53),
    move (b43.mul_left a54), move (b44.mul_left a55)⟩

end Reverse

end BordismPresentation.MappingClass
