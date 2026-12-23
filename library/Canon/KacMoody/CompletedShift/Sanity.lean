/-
Tests for the grading shifts of the completed categories of 1-morphisms.
-/
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.DividedPower.Letter.Sanity
import Canon.KacMoody.DividedPower.RankOne
import Canon.KacMoody.IdempotentCompletion
import Canon.Bicategory.ShiftedIdempotentCompletion.Sanity
import Canon.KacMoody.Grading.Sanity
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.RankOne

/-!
# Tests for `KacMoody.U.completedShift`

* On the image of an idempotent of `f{u}` it gives the image on `f{u + t}`; shifting by zero
  changes nothing and shifts add.
* The maps `f{t} ⟶ g` are the 2-morphisms `f ⟶ g` of degree `t`.
* It is the shift of the idempotent completion `KacMoody.U.idempotentCompletion`.
* It translates every summand, leaves every entry of a matrix and of an idempotent alone, is
  additive, respects direct sums and is an equivalence with inverse the shift by `-t`.
* For `sl₂` over `ℚ` the shift by `1` of the dot `E 1_{-1}{2} ⟶ E 1_{-1}{0}` is the dot again,
  and is not zero.
* `E_i E_i 1_λ ≅ E_i^(2) 1_λ{d_i} ⊕ E_i^(2) 1_λ{-d_i}`, and for `sl₂` over a field
  `E 1_{-2}{t}` is isomorphic to `E 1_{-2}` only for `t = 0`.
-/

namespace KacMoody.CompletedShiftTests

open CategoryTheory CategoryTheory.Bicategory

universe u v w

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- The shift by `t` of `f{u}` cut by an idempotent `e` is `f{u + t}` cut by `e`. -/
theorem completedShift_idemObj (lam mu : X) (u t : ℤ)
    (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (e : f ⟶ f) (he : e ≫ e = e) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ hd : e ∈ Grading.deg f f 0,
      (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj (Shifted.idemObj f u e he hd) =
        Shifted.idemObj f (u + t) e he hd :=
  fun _ => rfl

/-- Shifting by zero fixes every shifted 1-morphism, and shifting by `s`, then by `t`, is shifting
by `s + t`. -/
theorem completedShift_add (lam mu : X) (u s t : ℤ)
    (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.completedShift k α h Q c C hα hQ0 hQ lam mu 0).obj (Shifted.shiftObj f u) =
        Shifted.shiftObj f u ∧
      (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj
          ((U.completedShift k α h Q c C hα hQ0 hQ lam mu s).obj (Shifted.shiftObj f u)) =
        (U.completedShift k α h Q c C hα hQ0 hQ lam mu (s + t)).obj (Shifted.shiftObj f u) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have H : ∀ a b : ℤ, a = b → Shifted.shiftObj f a = Shifted.shiftObj f b := by
    rintro a b rfl
    rfl
  exact ⟨H _ _ (add_zero u), H _ _ (add_assoc u s t)⟩

/-- It is the grading shift of `U̇`, the second component of `U.idempotentCompletion`. -/
theorem completedShift_eq_idempotentCompletion (lam mu : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.completedShift k α h Q c C hα hQ0 hQ lam mu t =
      (U.idempotentCompletion k α h Q c C hα hQ0 hQ).2.1
        (FormalSums.of ⟨U.obj k α h Q c lam⟩) (FormalSums.of ⟨U.obj k α h Q c mu⟩) t :=
  rfl

/-- The summand of `HOM(f, g)` at `t`, the maps `f{t} ⟶ g`, is the group of the 2-morphisms
`f ⟶ g` of degree `t`. -/
theorem hom_completedShift_equiv (lam mu : X) (t : ℤ)
    (f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (((U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj (Shifted.shiftObj f 0) ⟶
        Shifted.shiftObj g 0) ≃ Grading.deg f g t) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let a : Shifted (U k α h Q c) := Shifted.mk (U.obj k α h Q c lam)
  let b : Shifted (U k α h Q c) := Shifted.mk (U.obj k α h Q c mu)
  let f' : a ⟶ b := Shifted.Hom.mk f (0 + t)
  let g' : a ⟶ b := Shifted.Hom.mk g 0
  let e : (f' ⟶ g') ≃ Grading.deg f g t :=
    { toFun := fun φ => ⟨φ.1, Grading.mem_of_eq (show 0 + t - 0 = t by simp) φ.2⟩
      invFun := fun x => ⟨x.1, Grading.mem_of_eq (show t = 0 + t - 0 by simp) x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcomm : ∀ x : f' ⟶ g', matOfMap (𝟙 f') ≫ matOfMap x ≫ matOfMap (𝟙 g') = matOfMap x :=
    fun x => by
      rw [matOfMap_comp, matOfMap_comp, Category.id_comp, Category.comp_id]
  exact ⟨{ toFun := fun φ => e (φ.f PUnit.unit PUnit.unit)
           invFun := fun x => ⟨matOfMap (e.symm x), hcomm _⟩
           left_inv := fun φ => by
             ext ⟨⟩ ⟨⟩
             exact e.symm_apply_apply _
           right_inv := fun x => e.apply_symm_apply x }⟩

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- `E_i E_i 1_λ` is the sum of the shifts by `d_i` and by `-d_i` of `E_i^(2) 1_λ`. -/
theorem E_E_iso (i : I) (lam : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, 1), (1, i, 1)] lam
          (lam + α i + α i) hw' ≅
      (U.completedShift k α h Q c C hα hQ0 hQ lam (lam + α i + α i) (C.d i)).obj
          (U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw) ⊞
        (U.completedShift k α h Q c C hα hQ0 hQ lam (lam + α i + α i) (-(C.d i : ℤ))).obj
          (U.dividedPower k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U.dividedPower_eq_divPowObj, U.translate_dividedPower, U.translate_dividedPower]
  exact DividedPower.U_divObj_E_E_iso k α h Q c C hα hQ0 hQ i lam hw' hw

/-- Every summand of every object is translated by `t`, and the entries of the idempotent and
those of a morphism are the same 2-morphisms of `U` as before. -/
theorem completedShift_entries (lam mu : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (P R : Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
        Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu)))) (φ : P ⟶ R),
      ((U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj P).X =
          ⟨P.X.ι, fun i => Shifted.Hom.mk (P.X.X i).hom ((P.X.X i).shift + t)⟩ ∧
        (∀ i j, (((U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj P).p i j).1 =
          (P.p i j).1) ∧
        ∀ i j, (((U.completedShift k α h Q c C hα hQ0 hQ lam mu t).map φ).f i j).1 =
          (φ.f i j).1 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun P R φ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Shifting is additive on morphisms and takes a direct sum to the direct sum of the shifts. -/
theorem completedShift_additive_biprod (lam mu : X) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := Limits.hasBinaryBiproducts_of_finite_biproducts (Idempotents.Karoubi (Mat_
      ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu))))
    (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).Additive ∧
      ∀ P R, Nonempty ((U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj (P ⊞ R) ≅
        (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj P ⊞
          (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).obj R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := Limits.hasBinaryBiproducts_of_finite_biproducts (Idempotents.Karoubi (Mat_
    ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c mu))))
  have hadd : (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).Additive :=
    ⟨Idempotents.Karoubi.Hom.ext (Mat_.hom_ext _ _ fun _ _ => Subtype.ext rfl)⟩
  refine ⟨hadd, fun P R => ?_⟩
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts
    (U.completedShift k α h Q c C hα hQ0 hQ lam mu t)
  exact ⟨Functor.mapBiprod _ P R⟩

/-- Shifting by `0` is the identity and shifting by `s`, then by `t`, is shifting by `s + t`,
naturally; so each shift is an equivalence of categories, with inverse the opposite shift. -/
theorem completedShift_isEquivalence (lam mu : X) (s t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.completedShift k α h Q c C hα hQ0 hQ lam mu 0 ≅ 𝟭 _) ∧
      Nonempty (U.completedShift k α h Q c C hα hQ0 hQ lam mu s ⋙
          U.completedShift k α h Q c C hα hQ0 hQ lam mu t ≅
        U.completedShift k α h Q c C hα hQ0 hQ lam mu (s + t)) ∧
      (U.completedShift k α h Q c C hα hQ0 hQ lam mu t).IsEquivalence := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let G := fun u => U.completedShift k α h Q c C hα hQ0 hQ lam mu u
  have h0 : Nonempty (G 0 ≅ 𝟭 _) := ShiftedIdempotentCompletionSanity.nonempty_shift_zero_iso k
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx)
    (FormalSums.of ⟨U.obj k α h Q c lam⟩) (FormalSums.of ⟨U.obj k α h Q c mu⟩)
  have hadd : ∀ a b, Nonempty (G (a + b) ≅ G a ⋙ G b) := fun a b =>
    ShiftedIdempotentCompletionSanity.nonempty_shift_add_iso k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx)
      (FormalSums.of ⟨U.obj k α h Q c lam⟩) (FormalSums.of ⟨U.obj k α h Q c mu⟩) a b
  obtain ⟨e0⟩ := h0
  obtain ⟨e1⟩ := hadd t (-t)
  obtain ⟨e2⟩ := hadd (-t) t
  refine ⟨⟨e0⟩, (hadd s t).map Iso.symm, ?_⟩
  exact (CategoryTheory.Equivalence.mk (G t) (G (-t))
    (e0.symm ≪≫ eqToIso (congrArg G (add_neg_cancel t).symm) ≪≫ e1)
    (e2.symm ≪≫ eqToIso (congrArg G (neg_add_cancel t)) ≪≫ e0)).isEquivalence_functor

end General

/-- For `sl₂` over `ℚ` the dot is a morphism from `E 1_{-1}{2}` to `E 1_{-1}{0}`; its shift by
`1`, from `E 1_{-1}{3}` to `E 1_{-1}{1}`, is the dot and is not zero. -/
theorem completedShift_dot :
    letI := U.grading ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) sl2CartanDatum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ∃ φ : Shifted.shiftObj (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
        (-1) (-1 + RankOne.root ()) rfl) 2 ⟶
      Shifted.shiftObj (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) ()
        (-1) (-1 + RankOne.root ()) rfl) 0,
      (φ.f PUnit.unit PUnit.unit).1 =
          U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) ∧
        (((U.completedShift ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
              sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
              (fun i j hij => absurd (Subsingleton.elim i j) hij) (-1) (-1 + RankOne.root ())
              1).map φ).f PUnit.unit PUnit.unit).1 =
          U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) ∧
        U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) ≠ 0 := by
  let _ := U.grading ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) sl2CartanDatum
    (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  let a : Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)) :=
    Shifted.mk (U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1))
  let b : Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)) := Shifted.mk
    (U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + RankOne.root ()))
  let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
    (-1 + RankOne.root ()) rfl
  let f : a ⟶ b := Shifted.Hom.mk E 2
  let g : a ⟶ b := Shifted.Hom.mk E 0
  let d : f ⟶ g :=
    ⟨U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1),
      (Sanity.U_dot_mem_deg_iff _).2 (sub_zero 2)⟩
  refine ⟨⟨matOfMap d, by
    change matOfMap (𝟙 f) ≫ matOfMap d ≫ matOfMap (𝟙 g) = matOfMap d
    rw [matOfMap_comp, matOfMap_comp, Category.id_comp, Category.comp_id]⟩, rfl, rfl, ?_⟩
  intro h0
  have h1 := congrArg (RankOne.characterU (k := ℚ) (fun _ _ => 0) 1 1 _ _) h0
  erw [map_zero, RankOne.characterU_dot] at h1
  exact one_ne_zero h1

section SL2

variable (k : Type w) [Field k]

open DividedPower in
/-- For `sl₂` over a field, `E 1_{-2}` shifted by `t` is isomorphic to `E 1_{-2}` only for
`t = 0`. -/
theorem sl2_E_iso_iff (t : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty ((U.completedShift k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out (-2) 0 t).obj
        (U.dividedPower k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-2) 0
          (by simp [QuantumGroup.Udot.wtDiv])) ≅
      karOfIdem (B := Shifted (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1)))
        (a := Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) (-2)))
        (b := Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) 0))
        (Shifted.Hom.mk (U.E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) () (-2) 0 rfl) 0) (𝟙 _)
        (Category.id_comp _)) ↔ t = 0 := by
  let _ := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out
  have e := U.translate_dividedPower (k := k) (α := fun _ : Unit => (2 : ℤ))
    (h := fun _ => AddMonoidHom.id ℤ) (Q := standardDatum k sl2Datum) (c := fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-2) 0
    (by simp [QuantumGroup.Udot.wtDiv]) t
  exact (iff_of_eq (congrArg (fun P => Nonempty (P ≅ _)) e)).trans (U_divObj_sl2_E_iso_iff k t)

end SL2

end KacMoody.CompletedShiftTests
