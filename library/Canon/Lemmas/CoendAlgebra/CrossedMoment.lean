/-
The field goal through the coend algebra of crossed sets.
-/
import Canon.Lemmas.CoendAlgebra.CrossedCoend

/-!
# Commuting the coend of crossed sets through a field goal

The coend algebra of the crossed sets of a group is commutative for the crossing in which a
strand passes the first leg of a component by the braiding and the second by the inverse
braiding.  The map to the unit that picks the pairs `(s, 1)` is an algebra map, and followed by
the unit it does not commute through this crossing for `S₃`.

## Main definitions

* `CategoryTheory.CrossedRel.coendCounit`: the map `(s, c) ↦ 1` on the pairs with `c = 1`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- The product of the coend of crossed sets commutes through the field goal. -/
theorem whiskerLeft_coendι_coendMul (V : CrossedRel G) [HasRightDual V] :
    coend G ◁ coendι V ≫ coendMul =
      ((α_ (coend G) (Vᘁ : CrossedRel G) V).inv ≫
        (β_ (coend G) (Vᘁ : CrossedRel G)).hom ▷ V ≫ (α_ (Vᘁ : CrossedRel G) (coend G) V).hom ≫
        (Vᘁ : CrossedRel G) ◁ (β_ V (coend G)).inv ≫
        (α_ (Vᘁ : CrossedRel G) V (coend G)).inv) ≫
        coendι V ▷ coend G ≫ coendMul := by
  refine hom_ext fun p q => ?_
  obtain ⟨p₁, d, v'⟩ := p
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, rel_braiding_inv, exists_tensor, exists_eq_left',
    and_assoc, exists_and_left]
  constructor
  · rintro ⟨x, ⟨v, hd, hb, hm⟩, hx⟩
    obtain ⟨hc, rfl⟩ := (rel_coendMul _ _ _).1 hx
    replace hm : v' = x.move • v := hm
    refine ⟨⟨p₁.twist * x.base * p₁.twist⁻¹, x.move * p₁.twist⁻¹⟩,
      ⟨p₁.twist • v, smul_rel (ε_ V Vᘁ) p₁.twist hd, ?_, ?_⟩, (rel_coendMul _ _ _).2 ⟨?_, ?_⟩⟩
    · rw [V.deg_smul, ← hb]
    · change v' = (x.move * p₁.twist⁻¹) • p₁.twist • v
      rw [smul_smul, inv_mul_cancel_right, ← hm]
    · have hw : V.deg v' = x.move * x.base * x.move⁻¹ := by rw [hm, V.deg_smul, ← hb]
      simp only [CoendPt.twist, CoendPt.smul_move, hw, hc]
      group
    · have hw : V.deg v' = x.move * x.base * x.move⁻¹ := by rw [hm, V.deg_smul, ← hb]
      refine CoendPt.ext ?_ ?_
      · simp only [CoendPt.mul, CoendPt.twist, CoendPt.smul_base, hw, hc]
        group
      · simp only [CoendPt.mul, CoendPt.twist, hc]
        group
  · rintro ⟨x, ⟨v₂, hd, hb, hm⟩, hx⟩
    obtain ⟨hc, rfl⟩ := (rel_coendMul _ _ _).1 hx
    have hd' := smul_rel (ε_ V Vᘁ) p₁.twist⁻¹ hd
    have hm' : v' = x.move • v₂ := hm
    have hw : V.deg v' = x.move * x.base * x.move⁻¹ := by rw [hm', V.deg_smul, ← hb]
    have hx1 : p₁.move = x.move := by
      simp only [CoendPt.twist, CoendPt.smul_move, hw] at hc
      calc p₁.move = (x.move * x.base * x.move⁻¹) * ((x.move * x.base * x.move⁻¹)⁻¹ * p₁.move *
            (x.move * x.base * x.move⁻¹)⁻¹⁻¹) * (x.move * x.base * x.move⁻¹)⁻¹ := by group
        _ = x.move := by rw [hc]; group
    refine ⟨⟨p₁.twist⁻¹ * x.base * p₁.twist, x.move * p₁.twist⟩, ⟨p₁.twist⁻¹ • v₂, ?_, ?_, ?_⟩,
      (rel_coendMul _ _ _).2 ⟨?_, ?_⟩⟩
    · have h3 : Hom.rel (ε_ V Vᘁ) ((p₁.twist⁻¹ • p₁.twist • d, p₁.twist⁻¹ • v₂) :
        (Vᘁ : CrossedRel G).α × V.α) PUnit.unit := hd'
      rwa [inv_smul_smul] at h3
    · rw [V.deg_smul, ← hb, inv_inv]
    · change v' = (x.move * p₁.twist) • p₁.twist⁻¹ • v₂
      rw [smul_smul, mul_inv_cancel_right, hm']
    · change x.move * p₁.twist = p₁.move * p₁.twist
      rw [hx1]
    · refine CoendPt.ext ?_ ?_
      · simp only [CoendPt.mul, CoendPt.twist, CoendPt.smul_base, hw, hx1]
        group
      · exact hx1.symm


/-- The map of the coend to the unit that picks the pairs `(s, 1)`. -/
def coendCounit : coend G ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun p _ => p.move = 1, fun {p _} h => by
      change p.base⁻¹ * p.move * p.base * p.move⁻¹ = 1
      rw [h]
      group,
    fun g p _ h => by
      change g * p.move * g⁻¹ = 1
      rw [h]
      group⟩ : Hom (coend G) (𝟙_ (CrossedRel G)))

/-- The map `coendCounit` sends the unit to the unit. -/
theorem coendOne_coendCounit : coendOne (G := G) ≫ coendCounit = 𝟙 _ :=
  hom_ext fun _ _ => ⟨fun _ => rfl, fun _ => ⟨⟨1, 1⟩, rfl, rfl⟩⟩

/-- The map `coendCounit` is multiplicative. -/
theorem coendMul_coendCounit :
    coendMul ≫ coendCounit (G := G) =
      (coendCounit ⊗ₘ coendCounit) ≫ (λ_ (𝟙_ (CrossedRel G))).hom := by
  refine hom_ext fun p m => ⟨?_, ?_⟩
  · rintro ⟨q, ⟨h, rfl⟩, hq⟩
    have h1 : p.1.move = 1 := hq
    refine ⟨(PUnit.unit, PUnit.unit), ⟨h1, ?_⟩, rfl⟩
    change p.2.move = 1
    rw [h, CoendPt.twist, h1]
    group
  · rintro ⟨q, ⟨h₁, h₂⟩, -⟩
    refine ⟨p.1.mul p.2, ⟨?_, rfl⟩, h₁⟩
    rw [show p.2.move = 1 from h₂, CoendPt.twist, show p.1.move = 1 from h₁]
    group

end CategoryTheory.CrossedRel
