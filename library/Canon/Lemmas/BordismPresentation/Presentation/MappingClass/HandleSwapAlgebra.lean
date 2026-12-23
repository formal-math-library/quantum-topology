/-
Algebra of the swap of two neighbouring handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.StarAlgebra

/-!
# Algebra of the swap of two handles

In a group let `f`, `q`, `a`, `p`, `c` be a chain, let `u` branch off at `p`, and let `S` cross
`q` and have with `f` and `k` the star of `a`, `c`, `u`, `p` for product, as the twists of three
tori in a row and of the curve behind the middle one do.  Then `S` is `c` moved by a word in the
twists of the first two tori.  In a category that word carries one insertion of a torus to the
other.

## Main results

* `BordismPresentation.MappingClass.crossing_eq_conj`: the curve behind the middle torus.
* `BordismPresentation.MappingClass.insertion_word`: the word after an insertion.
-/

open CategoryTheory

namespace BordismPresentation.MappingClass

section Group

variable {G : Type*} [Group G] {x y f q u p k a c S : G}

/-- Braiding elements are conjugate, one way. -/
theorem conj_eq_of_braid (h : x * y * x = y * x * y) : x * y * x⁻¹ = y⁻¹ * x * y :=
  calc x * y * x⁻¹ = y⁻¹ * (y * x * y) * x⁻¹ := by group
    _ = y⁻¹ * x * y := by rw [← h]; group

/-- Braiding elements are conjugate, the other way. -/
theorem inv_conj_eq_of_braid (h : x * y * x = y * x * y) : x⁻¹ * y * x = y * x * y⁻¹ :=
  calc x⁻¹ * y * x = x⁻¹ * (y * x * y) * y⁻¹ := by group
    _ = y * x * y⁻¹ := by rw [← h]; group

/-- A commuting element fixes under conjugation. -/
theorem conj_eq_of_commute (h : Commute x y) : x * y * x⁻¹ = y := by
  rw [h.eq, mul_inv_cancel_right]

/-- **The curve behind the middle torus** is the second joining tube moved by the twists of the
first two tori. -/
theorem crossing_eq_conj (hfq : f * q * f = q * f * q) (hqa : q * a * q = a * q * a)
    (hap : a * p * a = p * a * p) (hup : u * p * u = p * u * p) (hcp : c * p * c = p * c * p)
    (hqS : q * S * q = S * q * S) (hqu : Commute q u) (hqp : Commute q p) (hqc : Commute q c)
    (hua : Commute u a) (huc : Commute u c) (hac : Commute a c) (hfk : Commute f k)
    (hkq : Commute k q) (hka : Commute k a) (hkc : Commute k c) (hku : Commute k u)
    (hkp : Commute k p) (hstar : (a * c * u * p) ^ 3 = f * k * S) :
    S = f⁻¹ * q⁻¹ * f * a⁻¹ * q * p⁻¹ * u⁻¹ * a * p * c *
      (f⁻¹ * q⁻¹ * f * a⁻¹ * q * p⁻¹ * u⁻¹ * a * p)⁻¹ := by
  have hacu : Commute (a * c) u := hua.symm.mul_left huc.symm
  have htp : p * (a * c) * p * a = c * (p * (a * c) * p) :=
    (half_spec (e := c) hap hcp hac).2.1
  -- the product there and back of `a * c` and `p` moves `q` and `a`
  have hTq : p * (a * c) * p * q * (p * (a * c) * p)⁻¹ = q⁻¹ * a⁻¹ * p * a * q :=
    calc _ = p * (a * (c * (p * q * p⁻¹) * c⁻¹) * a⁻¹) * p⁻¹ := by group
      _ = p * (q⁻¹ * a * q) * p⁻¹ := by
          rw [conj_eq_of_commute hqp.symm, conj_eq_of_commute hqc.symm,
            conj_eq_of_braid hqa.symm]
      _ = (p * q * p⁻¹)⁻¹ * (p * a * p⁻¹) * (p * q * p⁻¹) := by group
      _ = _ := by rw [conj_eq_of_commute hqp.symm, conj_eq_of_braid hap.symm]; group
  have hTa : p * (a * c) * p * a * (p * (a * c) * p)⁻¹ = c := by
    rw [htp, mul_inv_cancel_right]
  have hTu : p * (a * c) * p * (u * p * u⁻¹) * (p * (a * c) * p)⁻¹ = u⁻¹ * p * u :=
    calc _ = p * (a * c * (p * (u * p * u⁻¹) * p⁻¹) * (a * c)⁻¹) * p⁻¹ := by group
      _ = p * u * p⁻¹ := by
          rw [show p * (u * p * u⁻¹) * p⁻¹ = p * u * p * u⁻¹ * p⁻¹ by group, ← hup,
            show u * p * u * u⁻¹ * p⁻¹ = u by group, conj_eq_of_commute hacu]
      _ = _ := conj_eq_of_braid hup.symm
  generalize hT : p * (a * c) * p = T at hTq hTa hTu
  -- the braid of `S` with `q`, and the star
  have hS : S = q * (S * q * S⁻¹) * q⁻¹ := by
    calc S = q * S * q * S⁻¹ * q⁻¹ := by rw [hqS]; group
      _ = _ := by group
  have hW : (a * c * u * p) ^ 3 = a * c * (u * T * u * T) :=
    calc _ = a * c * (u * p * (a * c)) ^ 3 * (a * c)⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = _ := by rw [← star_step hup hacu, hT, ← mul_assoc, mul_inv_cancel_right]
  have hkW : Commute k ((a * c * u * p) ^ 3) :=
    (((hka.mul_right hkc).mul_right hku).mul_right hkp).pow_right 3
  have hSW : S = f⁻¹ * (a * c * (u * T * u * T)) * k⁻¹ := by
    rw [← hW, mul_assoc, ← hkW.inv_left.eq, hstar, hfk.eq]
    group
  have hq : S * q * S⁻¹ =
      f⁻¹ * (a * c * (u * (T * (u * (T * q * T⁻¹) * u⁻¹) * T⁻¹) * u⁻¹) * (a * c)⁻¹) * f :=
    calc S * q * S⁻¹ =
          f⁻¹ * (a * c * (u * T * u * T) * (k⁻¹ * q * k⁻¹⁻¹) *
            (a * c * (u * T * u * T))⁻¹) * f := by rw [hSW]; group
      _ = _ := by rw [conj_eq_of_commute hkq.inv_left]; group
  have hR : T * (u * (T * q * T⁻¹) * u⁻¹) * T⁻¹ =
      q⁻¹ * a⁻¹ * (p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ * a * p * u * c * p) * a * q :=
    calc _ = T * ((u * q * u⁻¹)⁻¹ * ((u * a * u⁻¹)⁻¹ * (u * p * u⁻¹) * (u * a * u⁻¹)) *
          (u * q * u⁻¹)) * T⁻¹ := by rw [hTq]; group
      _ = (T * q * T⁻¹)⁻¹ * ((T * a * T⁻¹)⁻¹ * (T * (u * p * u⁻¹) * T⁻¹) * (T * a * T⁻¹)) *
          (T * q * T⁻¹) := by
          rw [conj_eq_of_commute hqu.symm, conj_eq_of_commute hua]; group
      _ = q⁻¹ * a⁻¹ * p⁻¹ * (a * ((q * c * q⁻¹)⁻¹ *
          ((q * u * q⁻¹)⁻¹ * (q * p * q⁻¹) * (q * u * q⁻¹)) * (q * c * q⁻¹)) * a⁻¹) *
            p * a * q := by
          rw [hTq, hTa, hTu]; group
      _ = q⁻¹ * a⁻¹ * p⁻¹ * ((a * c * a⁻¹)⁻¹ * ((a * u * a⁻¹)⁻¹ * (a * p * a⁻¹) *
          (a * u * a⁻¹)) * (a * c * a⁻¹)) * p * a * q := by
          rw [conj_eq_of_commute hqc, conj_eq_of_commute hqu, conj_eq_of_commute hqp]; group
      _ = _ := by
          rw [conj_eq_of_commute hac, conj_eq_of_commute hua.symm, conj_eq_of_braid hap]; group
  have hY : c * u * (p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ * a * p * u * c * p) * (c * u)⁻¹ =
      p⁻¹ * u⁻¹ * a * p * c * (p⁻¹ * u⁻¹ * a * p)⁻¹ := by
    have hP : c * u * p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ = p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ * u * c :=
      calc _ = c * (u * p * u⁻¹)⁻¹ * c⁻¹ * p⁻¹ := by
            rw [mul_assoc _ c⁻¹ u⁻¹, ← huc.inv_inv.eq]; group
        _ = c * p⁻¹ * u⁻¹ * (p * c * p⁻¹)⁻¹ := by rw [conj_eq_of_braid hup]; group
        _ = c * p⁻¹ * (u⁻¹ * c⁻¹) * p⁻¹ * c := by rw [conj_eq_of_braid hcp.symm]; group
        _ = (c * p * c⁻¹)⁻¹ * (u⁻¹ * p⁻¹ * c) := by rw [huc.inv_inv.eq]; group
        _ = p⁻¹ * c⁻¹ * (p * u * p⁻¹)⁻¹ * c := by rw [conj_eq_of_braid hcp]; group
        _ = _ := by rw [conj_eq_of_braid hup.symm]; group
    calc _ = c * u * p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ * a * (c * u * p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹)⁻¹ := by group
      _ = p⁻¹ * (u * c)⁻¹ * (p⁻¹ * (u * (c * a * c⁻¹) * u⁻¹) * p) * (u * c) * p := by
          rw [hP]; group
      _ = p⁻¹ * u⁻¹ * ((c⁻¹ * a * c⁻¹⁻¹) * (c⁻¹ * p * c) * (c⁻¹ * a * c⁻¹⁻¹)⁻¹) * u * p := by
          rw [conj_eq_of_commute hac.symm, conj_eq_of_commute hua,
            inv_conj_eq_of_braid hap.symm, huc.eq]
          group
      _ = _ := by
          rw [conj_eq_of_commute hac.symm.inv_left, inv_conj_eq_of_braid hcp]; group
  calc S = q * (f⁻¹ * (a * ((c * u * q * (c * u)⁻¹)⁻¹ * ((c * u * a * (c * u)⁻¹)⁻¹ *
        (c * u * (p⁻¹ * c⁻¹ * u⁻¹ * p⁻¹ * a * p * u * c * p) * (c * u)⁻¹) *
          (c * u * a * (c * u)⁻¹)) * (c * u * q * (c * u)⁻¹)) * a⁻¹) * f) * q⁻¹ := by
        refine hS.trans ?_
        rw [hq, hR]
        group
    _ = q * (f⁻¹ * ((a * q * a⁻¹)⁻¹ *
        (p⁻¹ * u⁻¹ * a * p * c * (p⁻¹ * u⁻¹ * a * p)⁻¹) * (a * q * a⁻¹)) * f) * q⁻¹ := by
        rw [conj_eq_of_commute (hqc.symm.mul_left hqu.symm),
          conj_eq_of_commute (hac.symm.mul_left hua), hY]
        group
    _ = (q * f * q⁻¹)⁻¹ * a⁻¹ * q * (p⁻¹ * u⁻¹ * a * p * c * (p⁻¹ * u⁻¹ * a * p)⁻¹) *
        q⁻¹ * a * (q * f * q⁻¹) := by
        rw [conj_eq_of_braid hqa.symm]
        group
    _ = _ := by rw [conj_eq_of_braid hfq.symm]; group

end Group

section Category

variable {C : Type*} [Category C] {X Y : C} {i₀ i₁ : X ⟶ Y} {f' q' : Aut X}
  {f q u p a : Aut Y}

/-- **The word after an insertion** of a torus before another is an insertion after it, between
twists. -/
theorem insertion_word (hfq : f * q * f = q * f * q) (hqa : q * a * q = a * q * a)
    (hap : a * p * a = p * a * p) (hup : u * p * u = p * u * p) (hfu : Commute f u)
    (hfp : Commute f p) (hfa : Commute f a) (hqu : Commute q u) (hqp : Commute q p)
    (hua : Commute u a) (hA : i₀ ≫ q.hom = i₀) (hB : i₀ ≫ (q * a).hom = i₁ ≫ (p * a).hom)
    (hC : i₀ ≫ (q⁻¹ * a⁻¹).hom = i₀ ≫ (q * a).hom) (h₀ : i₀ ≫ u.hom = f'.hom ≫ i₀)
    (hf : i₁ ≫ f.hom = f'.hom ≫ i₁) (hq : i₁ ≫ q.hom = q'.hom ≫ i₁) :
    i₀ ≫ ((f⁻¹ * q⁻¹ * f * a⁻¹ * q * p⁻¹ * u⁻¹ * a * p)⁻¹).hom =
      (f' * q' * f').hom ≫ i₁ ≫ (f * q * a).hom := by
  have hcat : ∀ (i : X ⟶ Y) (x y : Aut Y), i ≫ (x * y).hom = (i ≫ y.hom) ≫ x.hom :=
    fun i x y => (Category.assoc _ _ _).symm
  have hX : p⁻¹ * a⁻¹ * (u * p * a) = u * p * a * u⁻¹ * p⁻¹ :=
    calc _ = p⁻¹ * (a⁻¹ * u) * p * a := by group
      _ = p⁻¹ * u * (a⁻¹ * p * a) := by rw [← hua.inv_right.eq]; group
      _ = p⁻¹ * u * p * a * p⁻¹ := by rw [inv_conj_eq_of_braid hap]; group
      _ = u * p * (u⁻¹ * a) * p⁻¹ := by rw [inv_conj_eq_of_braid hup.symm]; group
      _ = _ := by rw [hua.inv_left.eq]; group
  have hqf : Commute (u⁻¹ * p⁻¹) (q * f) :=
    (hqu.symm.mul_right hfu.symm).inv_left.mul_left (hqp.symm.mul_right hfp.symm).inv_left
  have e₁ : (f⁻¹ * q⁻¹ * f * a⁻¹ * q * p⁻¹ * u⁻¹ * a * p)⁻¹ =
      u * p * a * q * f * u⁻¹ * p⁻¹ * q * (q⁻¹ * a⁻¹) * q⁻¹ :=
    calc _ = p⁻¹ * a⁻¹ * u * p * q⁻¹ * a * (f⁻¹ * q * f) := by group
      _ = p⁻¹ * a⁻¹ * u * p * (q⁻¹ * a * q) * f * q⁻¹ := by
          rw [inv_conj_eq_of_braid hfq]; group
      _ = p⁻¹ * a⁻¹ * u * p * a * q * (a⁻¹ * f) * q⁻¹ := by
          rw [← conj_eq_of_braid hqa.symm]; group
      _ = p⁻¹ * a⁻¹ * (u * p * a) * (q * f) * a⁻¹ * q⁻¹ := by
          rw [← hfa.inv_right.eq]; group
      _ = u * p * a * (u⁻¹ * p⁻¹ * (q * f)) * a⁻¹ * q⁻¹ := by rw [hX]; group
      _ = _ := by rw [hqf.eq]; group
  have e₂ : u * p * a * q * f * u⁻¹ * p⁻¹ * q * (p * a) =
      f * q * (p⁻¹ * u) * (p * a) * (q * f) :=
    calc _ = u * p * a * (q * f * (u⁻¹ * (p⁻¹ * q * p⁻¹⁻¹))) * a := by group
      _ = u * p * a * (q * f * q) * u⁻¹ * a := by
          rw [conj_eq_of_commute hqp.symm.inv_left, hqu.symm.inv_left.eq]; group
      _ = u * p * a * f * q * (f * (u⁻¹ * a)) := by rw [← hfq]; group
      _ = u * p * a * f * (q * u⁻¹) * a * f := by rw [(hfu.inv_right.mul_right hfa).eq]; group
      _ = f * (u * p * a) * (q * u⁻¹) * a * f := by
          rw [((hfu.mul_right hfp).mul_right hfa).eq]
      _ = f * u * p * (a * q * a) * u⁻¹ * f := by
          rw [mul_assoc _ (q * u⁻¹) a, mul_assoc q u⁻¹ a, hua.inv_left.eq]
          group
      _ = f * ((u * p) * q) * a * q * u⁻¹ * f := by rw [← hqa]; group
      _ = f * q * (u * p) * (a * (q * u⁻¹)) * f := by rw [← (hqu.mul_right hqp).eq]; group
      _ = f * q * (u * p) * (a * u⁻¹) * (q * f) := by rw [hqu.inv_right.eq]; group
      _ = f * q * (u * p * u⁻¹) * a * (q * f) := by rw [← hua.inv_left.eq]; group
      _ = _ := by rw [conj_eq_of_braid hup]; group
  have hA' : i₀ ≫ (q⁻¹).hom = i₀ := by
    conv_lhs => rw [← hA]
    exact (Category.assoc _ _ _).trans (by rw [aut_inv_hom, q.hom_inv_id, Category.comp_id])
  calc _ = i₀ ≫ (u * p * a * q * f * u⁻¹ * p⁻¹ * q * (q⁻¹ * a⁻¹) * q⁻¹).hom := by rw [e₁]
    _ = i₁ ≫ (u * p * a * q * f * u⁻¹ * p⁻¹ * q * (p * a)).hom := by
        rw [hcat, hA', hcat, hC, hB, ← hcat]
    _ = f'.hom ≫ q'.hom ≫ i₁ ≫ (f * q * (p⁻¹ * u) * (p * a)).hom := by
        rw [e₂, hcat _ _ (q * f), hcat _ q f, hf, Category.assoc _ i₁, hq]
        simp only [Category.assoc]
    _ = f'.hom ≫ q'.hom ≫ f'.hom ≫ i₁ ≫ (f * q * a).hom := by
        refine congrArg (fun z => f'.hom ≫ q'.hom ≫ z) ?_
        rw [hcat _ _ (p * a), ← hB, ← hcat,
          show f * q * (p⁻¹ * u) * (q * a) = f * q * p⁻¹ * (q * a) * u by
            rw [mul_assoc _ _ u, ← (hqu.symm.mul_right hua).eq]; group,
          hcat _ _ u, h₀, Category.assoc]
        refine congrArg (f'.hom ≫ ·) ?_
        rw [hcat _ _ (q * a), hB, ← hcat]
        exact congrArg (fun z : Aut Y => i₁ ≫ z.hom) (by group)
    _ = _ := by simp

end Category

end BordismPresentation.MappingClass
