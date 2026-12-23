/-
Tests for Rouquier's divided powers `E_s^(n)`.
-/
import Canon.KacMoody.HalfDividedPower
import Canon.Lemmas.KacMoody.HalfNilIdempotent
import Canon.Lemmas.KacMoody.HalfThreeStrands
import Canon.Lemmas.KacMoody.HalfTwoStrand
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for the divided powers `E_s^(n)`

The tests are about `KacMoody.B.dividedPowerE`, the object `(E_s^n, b_n)` of the idempotent
completion of Rouquier's category `B`.

* Values: `E_s^(n)` is cut out of `E_s^n`; `E_s^(0)` is the unit object and `E_s^(1)` is `E_s`;
  the idempotent of `E_s^(2)` is `x₁ ; τ`, the dot on the first strand followed by the crossing,
  and over `ℚ` it is not the dot on the second strand followed by the crossing.
* The nil affine Hecke algebra: the endomorphisms of `E_s^n` are the nil Hecke ring of `n`
  strands, and the idempotent of `E_s^(n)` corresponds to the flip of the idempotent
  `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of Khovanov and Lauda.
* The decompositions `E_s^n ≃ n! · E_s^(n)` of Rouquier's Lemma 4.1 for `n = 2` and `n = 3`:
  `E_s E_s` is a biproduct of two copies of `E_s^(2)` and `E_s^3` is a biproduct of six copies
  of `E_s^(3)`, in the idempotent completion.
* Over `ℚ` no `E_s^(n)` is a zero object, and for one colour `E_s^(2)` is not isomorphic to
  `E_s E_s`: the summand is proper.
-/

namespace KacMoody.B

universe u w v₁ u₁

open CategoryTheory PresentedBicategory Bicategory Limits

section Karoubi

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- In a preadditive category, let `e` be an idempotent of `X` and let `a`, `c` be endomorphisms
of `X` with `a ≫ c = 𝟙 - e` and `c ≫ a = e`. Then `X` is a biproduct of two copies of the image
of `e` in the idempotent completion. -/
theorem exists_binaryBicone_of_split {X : C} (e a c : X ⟶ X) (he : e ≫ e = e)
    (h₁ : a ≫ c = 𝟙 X - e) (h₂ : c ≫ a = e) :
    ∃ b : BinaryBicone (⟨X, e, he⟩ : Idempotents.Karoubi C) ⟨X, e, he⟩,
      b.pt = (Idempotents.toKaroubi C).obj X ∧ Nonempty b.IsBilimit := by
  have hec : e ≫ c = c - c ≫ e := by
    rw [← h₂, Category.assoc, h₁, Preadditive.comp_sub, Category.comp_id, h₂]
  have hae : a ≫ e = a - e ≫ a := by
    rw [← h₂, ← Category.assoc, h₁, Preadditive.sub_comp, Category.id_comp, h₂]
  have h0 : e ≫ a ≫ e = 0 := by
    rw [hae, Preadditive.comp_sub, ← Category.assoc, he, sub_self]
  have h0' : e ≫ c ≫ e = 0 := by
    rw [← Category.assoc, hec, Preadditive.sub_comp, Category.assoc, he, sub_self]
  have h1 : a ≫ e ≫ c = 𝟙 X - e := by
    rw [hec, Preadditive.comp_sub, h₁, ← Category.assoc, h₁, Preadditive.sub_comp,
      Category.id_comp, he, sub_self, sub_zero]
  refine ⟨{ pt := (Idempotents.toKaroubi C).obj X
            fst := ⟨e, by simp [he]⟩
            snd := ⟨a ≫ e, by simp [he]⟩
            inl := ⟨e, by simp [he]⟩
            inr := ⟨e ≫ c, by simp [← Category.assoc, he]⟩
            inl_fst := Idempotents.Karoubi.hom_ext _ _ he
            inl_snd := Idempotents.Karoubi.hom_ext _ _ h0
            inr_fst := Idempotents.Karoubi.hom_ext _ _ (by
              show (e ≫ c) ≫ e = 0
              rw [Category.assoc, h0'])
            inr_snd := Idempotents.Karoubi.hom_ext _ _ (by
              show (e ≫ c) ≫ a ≫ e = e
              rw [Category.assoc, ← Category.assoc c, h₂, he, he]) }, rfl, ⟨?_⟩⟩
  refine isBinaryBilimitOfTotal _ (Idempotents.Karoubi.hom_ext _ _ ?_)
  show e ≫ e + (a ≫ e) ≫ e ≫ c = 𝟙 X
  rw [he, Category.assoc, ← Category.assoc e, he, h1]
  abel

/-- In a preadditive category, let `e` be an idempotent of `X` and let `η j`, `θ j` be
endomorphisms of `X`, for `j` in a finite set, with `θ i ≫ η j = e` for `i = j` and `0`
otherwise, and with `∑ j, η j ≫ θ j = 𝟙`. Then `X` is a biproduct of copies of the image of
`e`, one for each `j`, in the idempotent completion. -/
theorem exists_bicone_of_factor {J : Type} [Fintype J] [DecidableEq J] {X : C} (e : X ⟶ X)
    (he : e ≫ e = e) (η θ : J → (X ⟶ X)) (h : ∀ i j, θ i ≫ η j = if i = j then e else 0)
    (hsum : ∑ j, η j ≫ θ j = 𝟙 X) :
    ∃ b : Bicone fun _ : J => (⟨X, e, he⟩ : Idempotents.Karoubi C),
      b.pt = (Idempotents.toKaroubi C).obj X ∧ Nonempty b.IsBilimit := by
  have hj : ∀ j, η j ≫ e ≫ θ j = η j ≫ θ j := by
    intro j
    have h1 : η j ≫ θ j = (η j ≫ θ j) ≫ ∑ i, η i ≫ θ i := by rw [hsum, Category.comp_id]
    rw [Preadditive.comp_sum] at h1
    rw [h1, Finset.sum_eq_single j]
    · rw [Category.assoc, ← Category.assoc (θ j), h j j, if_pos rfl]
    · intro i _ hij
      rw [Category.assoc, ← Category.assoc (θ j), h j i, if_neg (Ne.symm hij), Limits.zero_comp,
        Limits.comp_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine ⟨{ pt := (Idempotents.toKaroubi C).obj X
            π := fun j => ⟨η j ≫ e, by simp [he]⟩
            ι := fun j => ⟨e ≫ θ j, by simp [← Category.assoc, he]⟩
            ι_π := fun i j => Idempotents.Karoubi.hom_ext _ _ (by
              show (e ≫ θ i) ≫ η j ≫ e = _
              rw [Category.assoc, ← Category.assoc (θ i), h i j]
              by_cases hij : i = j
              · subst hij
                rw [if_pos rfl, dif_pos rfl, he, he]
                rfl
              · rw [if_neg hij, dif_neg hij, Limits.zero_comp, Limits.comp_zero]
                rfl) }, rfl, ⟨?_⟩⟩
  refine isBilimitOfTotal _ (Idempotents.Karoubi.hom_ext _ _ ?_)
  rw [Idempotents.Karoubi.sum_hom]
  show ∑ j, (η j ≫ e) ≫ e ≫ θ j = 𝟙 X
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, ← Category.assoc e, he, hj j]

end Karoubi

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The divided power `E_s^(n)` is cut out of the power `E_s^n`. -/
theorem dividedPowerE_X (s : I) (n : ℕ) : (dividedPowerE k Q s n).X = power k Q s n := rfl

/-- The divided power `E_s^(0)` is the unit object of `B`. -/
theorem dividedPowerE_zero (s : I) :
    dividedPowerE k Q s 0 = (Idempotents.toKaroubi _).obj (𝟙 (obj k Q)) :=
  Idempotents.Karoubi.ext rfl (by
    show divIdem k Q s 0 ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact halfDivCell_zero s)

/-- The divided power `E_s^(1)` is the generating object `E_s`. -/
theorem dividedPowerE_one (s : I) :
    dividedPowerE k Q s 1 = (Idempotents.toKaroubi _).obj (E k Q s) :=
  Idempotents.Karoubi.ext rfl (by
    show divIdem k Q s 1 ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact halfDivCell_one s)

/-- The idempotent that cuts `E_s^(2)` out of `E_s E_s` is `b_2 = x₁ ; τ`: the dot on the first
strand followed by the crossing. -/
theorem dividedPowerE_two_p (s : I) :
    (dividedPowerE k Q s 2).p = (E k Q s ◁ dot k Q s) ≫ cross k Q s s :=
  halfDivCell_two s

/-- For one colour over `ℚ`, the idempotent of `E^(2)` is not the dot on the second strand
followed by the crossing: the staircase of dots of `b_2` starts on the first strand. -/
theorem dividedPowerE_two_p_ne :
    (dividedPowerE ℚ (fun _ _ : Unit => 0) () 2).p ≠
      (dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () () :=
  halfDivCell_two_ne two_ne_zero _

/-- The endomorphisms of `E_s^n` are the nil Hecke ring of `n` strands, the ring
`KLRAlgebra Q (n s)`: there is a linear bijection which sends the identity to `1`, a composite
`η ; θ` to the product of the images of `θ` and `η`, and the idempotent of the divided power
`E_s^(n)` to the flip of the idempotent `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of Khovanov and Lauda. -/
theorem exists_linearEquiv_end_dividedPowerE (s : I) (n : ℕ) :
    ∃ e : (power k Q s n ⟶ power k Q s n) ≃ₗ[k] KLRAlgebra Q (n • ({s} : Multiset I)),
      e (𝟙 _) = 1 ∧ (∀ η θ : power k Q s n ⟶ power k Q s n, e (η ≫ θ) = e θ * e η) ∧
        e (dividedPowerE k Q s n).p = KLRAlgebra.psi Q _ (KLRAlgebra.nilIdem Q s n) :=
  exists_linearEquiv_end_replicate Q s n

/-- Rouquier's Lemma 4.1 for `n = 2`: in the idempotent completion of `B`, the object `E_s E_s`
is a biproduct of two copies of the divided power `E_s^(2)`. -/
theorem exists_binaryBicone_dividedPowerE_two (s : I) :
    ∃ b : BinaryBicone (dividedPowerE k Q s 2) (dividedPowerE k Q s 2),
      b.pt = (Idempotents.toKaroubi _).obj (E k Q s ≫ E k Q s) ∧ Nonempty b.IsBilimit := by
  have h2 : divIdem k Q s 2 = (E k Q s ◁ dot k Q s) ≫ cross k Q s s := halfDivCell_two s
  refine exists_binaryBicone_of_split (divIdem k Q s 2) (cross k Q s s)
    (-((E k Q s ◁ dot k Q s) ≫ cross k Q s s ≫ (dot k Q s ▷ E k Q s))) _ ?_ ?_
  · rw [h2]
    exact halfCross_comp_split (Q := Q) (fun _ _ => subset_rfl) s
  · rw [h2]
    exact halfSplit_comp_cross (Q := Q) (fun _ _ => subset_rfl) s

/-- Rouquier's Lemma 4.1 for `n = 3`: in the idempotent completion of `B`, the object `E_s^3`
is a biproduct of six copies of the divided power `E_s^(3)`. -/
theorem exists_bicone_dividedPowerE_three (s : I) :
    ∃ b : Bicone fun _ : Fin 6 => dividedPowerE k Q s 3,
      b.pt = (Idempotents.toKaroubi _).obj (power k Q s 3) ∧ Nonempty b.IsBilimit :=
  exists_bicone_of_factor (divIdem k Q s 3) _ (threeProj k Q s) (threeIncl k Q s)
    (threeIncl_comp_threeProj k Q s) (sum_threeProj_comp_threeIncl k Q s)

/-- Over `ℚ`, no divided power `E_s^(n)` is a zero object, for any matrix `Q`. -/
theorem not_isZero_dividedPowerE {I : Type u} (Q : I → I → MvPolynomial (Fin 2) ℚ) (s : I)
    (n : ℕ) : ¬IsZero (dividedPowerE ℚ Q s n) := fun h =>
  halfDivCell_ne_zero Q s n (Idempotents.Karoubi.hom_ext_iff.1 (h.eq_of_src (𝟙 _) 0))

/-- For one colour over a field, no endomorphisms `f`, `g` of `E E` in `B` have `f ≫ g = b_2`
and `g ≫ f = 𝟙`: in the two-strand model a one-sided inverse of a matrix is two-sided. -/
theorem not_exists_comp_eq_halfDivCell_two {k : Type} [Field k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    (f g : (halfWord (List.replicate 2 ()) : ((PresentedBicategory.mk ()) :
      PresentedBicategory k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ())
        HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ⟶
          halfWord (List.replicate 2 ()))
    (h1 : f ≫ g = halfDivCell () 2) (h2 : g ≫ f = 𝟙 _) : False := by
  obtain ⟨mf, hmf, rfl⟩ := exists_cell f
  obtain ⟨mg, hmg, rfl⟩ := exists_cell g
  rw [cell_comp_cell] at h1 h2
  have e1 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h1)
  have e2 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h2)
  rw [map_sub, map_mul, sub_eq_zero] at e1 e2
  rw [map_one] at e2
  have e3 := mul_eq_one_comm.1 e2
  rw [e3] at e1
  have h3 := congrFun (congrFun e1 1) 1
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, twoX, twoT,
    List.range_succ] at h3

/-- For one colour over `ℚ`, the divided power `E^(2)` is not isomorphic to `E E` in the
idempotent completion of `B`: it is a proper direct summand. -/
theorem isEmpty_iso_dividedPowerE_two :
    IsEmpty (dividedPowerE ℚ (fun _ _ : Unit => 0) () 2 ≅
      (Idempotents.toKaroubi _).obj (power ℚ (fun _ _ : Unit => 0) () 2)) :=
  ⟨fun φ => not_exists_comp_eq_halfDivCell_two (fun _ _ : Unit => 0) φ.hom.f φ.inv.f
    (congrArg Idempotents.Karoubi.Hom.f φ.hom_inv_id)
    (congrArg Idempotents.Karoubi.Hom.f φ.inv_hom_id)⟩

end KacMoody.B
