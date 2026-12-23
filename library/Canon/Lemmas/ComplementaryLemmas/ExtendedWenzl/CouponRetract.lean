/-
The two coupons on upward points in Blanchet's category.
-/
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.Coupon
import Canon.Lemmas.Homfly.SUNSkein.CouponUnit
import Canon.Lemmas.Homfly.SUNSkein.LevelOne

/-!
# The unit object as a retract of `N` upward points

The coupon into which `N` upward points go has a right inverse up to order, the coupon out of which
they come. The other composite is the antisymmetriser. For `N = 2`, `K = 1` this is the identity.

## Main results

* `ComplementaryLemmas.coupon_comp_couponBack`, `ComplementaryLemmas.couponBack_comp_coupon`: the composites.
* `ComplementaryLemmas.isIso_coupon`: the coupon is an isomorphism for `N = 2`, `K = 1`.
* `ComplementaryLemmas.isIso_besideCopies`: so are copies of an isomorphism beside an identity.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB Homfly SUNSkeinCategory

noncomputable section

universe w v u

namespace ComplementaryLemmas

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory

section Category

variable {D : Type u} [Category.{v} D]

/-- Two morphisms around an isomorphism. -/
theorem comp_comp_eq {A B U V : D} (r : A ≅ B) (c : B ⟶ U) (c' : U ⟶ B) {e : U ⟶ V} {e' : V ⟶ U}
    (h : e ≫ e' = 𝟙 U) : (r.hom ≫ c ≫ e) ≫ e' ≫ c' ≫ r.inv = r.hom ≫ (c ≫ c') ≫ r.inv := by
  simp [reassoc_of% h]

/-- Endomorphisms that agree under two isomorphisms. -/
theorem conj_eq {A B T : D} (p : A ≅ T) (q : B ≅ T) {a : A ⟶ A} {b : B ⟶ B} {t : T ⟶ T}
    (ha : a ≫ p.hom = p.hom ≫ t) (hb : b ≫ q.hom = q.hom ≫ t) :
    (p ≪≫ q.symm).hom ≫ b ≫ (p ≪≫ q.symm).inv = a := by
  simp [reassoc_of% hb, ← reassoc_of% ha]

variable [MonoidalCategory D] {X Y : D} {N : ℕ} (c : tensorPow X N ⟶ 𝟙_ D) (l n : ℕ)

/-- To put copies of a morphism to the left of `f` is to compose with them. -/
theorem besideCopies_eq_comp (f : tensorPow X n ⟶ Y) :
    besideCopies c l f = besideCopies c l (𝟙 (tensorPow X n)) ≫ f := by
  simp [besideCopies, MonoidalCategory.tensorHom_def]

/-- Copies of an isomorphism are an isomorphism. -/
instance isIso_couponCopies [IsIso c] : IsIso (couponCopies c l) := by
  induction l with
  | zero => exact inferInstanceAs (IsIso (𝟙 (𝟙_ D)))
  | succ l ih =>
    exact inferInstanceAs (IsIso ((QuantumSl2.tensorPowAdd X N (N * l)).inv ≫
      (c ⊗ₘ couponCopies c l) ≫ (λ_ (𝟙_ D)).hom))

/-- Copies of an isomorphism beside an identity are an isomorphism. -/
instance isIso_besideCopies [IsIso c] : IsIso (besideCopies c l (𝟙 (tensorPow X n))) :=
  inferInstanceAs (IsIso ((QuantumSl2.tensorPowAdd X (N * l) n).inv ≫
    (couponCopies c l ⊗ₘ 𝟙 (tensorPow X n)) ≫ (λ_ (tensorPow X n)).hom))

end Category

section Field

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The class of the coupon out of which `N` upward points come. -/
def couponBackClass : 𝟙_ (purifiedCouponSkein k N x s) ⟶
    (tangleClass (k := k) (N := N) x s).obj (tensorPow (wordObj k [false]) N) :=
  Functor.LaxMonoidal.ε (skeinClass x s) ≫ (skeinClass x s).map (CouponSkeinCategory.couponOut x s)

/-- The coupon out of which `N` upward points come, as a morphism of `H^{N,K}`. -/
def couponBack : 𝟙_ (SUNSkeinCategory k N x s) ⟶ tensorPow (upwardPoint (N := N) x s) N :=
  (toPurified k N x s).preimage (Functor.OplaxMonoidal.η (toPurified k N x s) ≫
    couponBackClass x s ≫ (upwardRowIso x s N).inv)

/-- The class of the pair of coupons. -/
theorem couponClass_comp_couponBackClass : couponClass x s ≫ couponBackClass x s =
    (tangleClass (k := k) (N := N) x s).map (antisymmetriser x s (wordObj k [false]) N) := by
  refine Eq.trans ?_ (((skeinClass x s).map_comp (CouponSkeinCategory.couponIn x s)
    (CouponSkeinCategory.couponOut x s)).symm.trans (congrArg (skeinClass x s).map
      ((CouponSkeinCategory.couponIn_comp_couponOut x s).trans
        (CouponSkeinCategory.combValue_eq_lift_map x s _))))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.Monoidal.η_ε_assoc _ _))

/-- A pair of coupons is the antisymmetriser. -/
theorem coupon_comp_couponBack :
    coupon x s ≫ couponBack x s = antisymmetriser x s (upwardPoint (N := N) x s) N := by
  refine (toPurified k N x s).map_injective ?_
  rw [Functor.map_comp, coupon, couponBack, Functor.map_preimage, Functor.map_preimage]
  refine (comp_comp_eq _ _ _ (Functor.Monoidal.ε_η _)).trans ?_
  rw [couponClass_comp_couponBackClass]
  exact conj_eq _ _
    (map_antisymmetriser (toPurified k N x s) (W := upwardPoint x s) (Iso.refl _) x s N)
    (map_antisymmetriser (tangleClass x s) (W := wordObj k [false]) (Iso.refl _) x s N)

variable {x s}

/-- A Young morphism becomes zero where the object of its diagram is zero. -/
theorem skeinClass_map_youngMorphism {μ : YoungDiagram} (hμ : μ ∈ completionLabels s)
    (h0 : 𝟙 (young (k := k) (N := N) x s μ) = 0) :
    (skeinClass (k := k) (N := N) x s).map
      (youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ) = 0 := by
  let X := CouponSkeinCategory.obj (k := k) (N := N) x s [false]
  let T := skeinCompletion (k := k) (N := N) x s
  let p := youngMorphism x s X μ
  have hy : p ≫ p = p := youngMorphism_comp_self_of_mem x s X
    (CouponSkeinCategory.map_crossing x s) hμ
  let P : completedCouponSkein k N x s :=
    TensorCat.idempotentCompletion.mk (tensorPow X μ.cells.card) p hy
  let i : P ⟶ T.obj (tensorPow X μ.cells.card) :=
    ⟨p, show p ≫ p ≫ 𝟙 _ = p by rw [Category.comp_id, hy]⟩
  let r : T.obj (tensorPow X μ.cells.card) ⟶ P :=
    ⟨p, show 𝟙 _ ≫ p ≫ p = p by rw [Category.id_comp, hy]⟩
  have hri : r ≫ i = T.map p := Idempotents.Karoubi.Hom.ext hy
  have h1 : ∀ Z, (young (k := k) (N := N) x s μ).obj = Z → 𝟙 Z = 0 := by
    rintro _ rfl
    exact ((toPurified k N x s).map_id _).symm.trans
      ((congrArg (toPurified k N x s).map h0).trans (Functor.map_zero _ _ _))
  have h2 : 𝟙 ((sunNegligibleIdeal k N x s).quotientFunctor.obj P) = 0 := h1 _ (young_obj x s hμ hy)
  change (sunNegligibleIdeal k N x s).quotientFunctor.map (T.map p) = 0
  rw [← hri, Functor.map_comp, ← Category.id_comp
    ((sunNegligibleIdeal k N x s).quotientFunctor.map i), h2, Limits.zero_comp, Limits.comp_zero]

end Field

variable {N K : ℕ} {x s : ℂˣ}

/-- The closed pair of coupons is the identity. -/
theorem couponBack_comp_coupon (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    couponBack (N := N) x s ≫ coupon x s = 𝟙 _ := by
  have h : couponBackClass (N := N) x s ≫ couponClass x s = 𝟙 _ := by
    have h1 : (skeinClass x s).map (CouponSkeinCategory.couponOut (k := ℂ) (N := N) x s) ≫
        (skeinClass x s).map (CouponSkeinCategory.couponIn x s) = 𝟙 _ :=
      ((skeinClass x s).map_comp _ _).symm.trans ((congrArg (skeinClass x s).map
        (CouponSkeinCategory.couponOut_comp_couponIn hN hK hxs hx)).trans
          ((skeinClass x s).map_id _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))).trans ?_)
    exact Functor.Monoidal.ε_η _
  refine (toPurified ℂ N x s).map_injective ?_
  rw [Functor.map_comp, coupon, couponBack, Functor.map_preimage, Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h]
  exact (Functor.Monoidal.η_ε _).trans ((toPurified ℂ N x s).map_id _).symm

/-- At `N = 2`, `K = 1` the antisymmetriser of two points is the identity. -/
theorem antisymmetriser_two_eq_one (hxs : x ^ 2 = s⁻¹) (hx : IsPrimitiveRoot x 12) :
    antisymmetriser x s (upwardPoint (N := 2) x s) 2 = 1 := by
  have h2 : (s : ℂ) + (↑s⁻¹ : ℂ) ≠ 0 := fun h => by
    have h1 : x ^ 8 = 1 := by
      have h3 : (s⁻¹ ^ 2 : ℂˣ) = -1 := Units.ext (by
        have h4 := congrArg ((↑s⁻¹ : ℂ) * ·) h
        simp only [mul_add, Units.inv_mul, mul_zero] at h4
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        linear_combination h4)
      rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by group, hxs, h3, neg_one_sq]
    exact absurd (hx.dvd_of_pow_eq_one 8 h1) (by decide)
  let F := skeinClass (k := ℂ) (N := 2) x s
  let X := CouponSkeinCategory.obj (k := ℂ) (N := 2) x s [false]
  let p : tensorPow X 2 ⟶ tensorPow X 2 := youngMorphism x s X (.ofRowLens [2] (by decide))
  let g : tensorPow X 2 ⟶ tensorPow X 2 := antisymmetriser x s X 2
  have hp : F.map p = 0 := skeinClass_map_youngMorphism
    (mem_completionLabels_of_card_le_two h2 (by decide)) (id_young_row_two_eq_zero hxs hx)
  have hg : F.map g = 𝟙 _ := by
    have h : p + g = 𝟙 _ := youngMorphism_row_two_add_antisymmetriser x s X h2
    rw [← F.map_id, ← h, F.map_add, hp, zero_add]
  have h5 := map_antisymmetriser F (W := X) (Iso.refl _) x s 2
  have h6 := map_antisymmetriser (toPurified ℂ 2 x s) (W := upwardPoint x s) (Iso.refl _) x s 2
  refine (toPurified ℂ 2 x s).map_injective ?_
  have h7 : antisymmetriser x s (F.obj X) 2 = 𝟙 _ := by
    rw [← cancel_epi (powImageIso F (Iso.refl (F.obj X)) 2).hom, ← h5]
    exact (congrArg (· ≫ _) hg).trans (by simp)
  rw [← cancel_mono (powImageIso (toPurified ℂ 2 x s) (Iso.refl _) 2).hom, h6]
  exact (congrArg (_ ≫ ·) h7).trans ((Category.comp_id _).trans
    ((congrArg (· ≫ _) ((toPurified ℂ 2 x s).map_id _)).trans (Category.id_comp _)).symm)

/-- At `N = 2`, `K = 1` the coupon is an isomorphism. -/
theorem isIso_coupon (hxs : x ^ 2 = s⁻¹) (hx : IsPrimitiveRoot x 12) :
    IsIso (coupon (N := 2) x s) :=
  ⟨couponBack x s, (coupon_comp_couponBack x s).trans (antisymmetriser_two_eq_one hxs hx),
    couponBack_comp_coupon (K := 1) le_rfl le_rfl hxs hx⟩

end ComplementaryLemmas

end
