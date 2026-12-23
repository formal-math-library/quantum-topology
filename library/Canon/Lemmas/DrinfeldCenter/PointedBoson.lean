/-
Invertible objects of the Drinfeld centre that lie over the unit object.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.Center.ForgetMultiplicity
import Canon.Lemmas.Center.InductionCount
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.RankBound
import Canon.TensorCat.Invertible
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Invertible objects of the Drinfeld centre over the unit object

* `TensorCat.DrinfeldCenter.braiding_self_eq_id_of_forget_iso_unit`: an object of the Drinfeld
  centre whose underlying object is isomorphic to the unit object braids trivially with itself.
* `TensorCat.exists_prime_order_tensorPow`: an invertible object of a fusion category that is not
  the unit object has a tensor power of prime order.
* `TensorCat.braiding_tensorPow_self_eq_id`, `TensorCat.exists_prime_order_boson`: the tensor
  powers of an object that braids trivially with itself do so too; hence an invertible object
  of a braided fusion category, not the unit, that braids trivially with itself has a power of
  prime order with the same properties.
* `TensorCat.DrinfeldCenter.exists_ne_unit_forgetMult_unit_ne_zero`: in the Drinfeld centre of a
  fusion category with more than one class of simple objects, some simple object other than the
  unit has the unit object of the category in its underlying object.
* `TensorCat.DrinfeldCenter.exists_boson_of_isPointed`: if the Drinfeld centre of a fusion
  category of dimension greater than one is pointed, it has an invertible object of prime order,
  not the unit, whose braiding with itself is the identity.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For an isomorphism `u` of an object `X` with the unit object, the two ways of removing one
factor of `X ⊗ X` through `u` agree. -/
theorem whiskerLeft_comp_rightUnitor_eq_of_iso_unit {X : C} (u : X ≅ 𝟙_ C) :
    X ◁ u.hom ≫ (ρ_ X).hom = u.hom ▷ X ≫ (λ_ X).hom := by
  rw [← cancel_mono u.hom, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    ← leftUnitor_naturality, ← Category.assoc, ← Category.assoc, whisker_exchange,
    unitors_equal]

/-- **An object of the Drinfeld centre over the unit braids trivially with itself.** If the
underlying object of `g` is isomorphic to the unit object, the braiding of `g` with itself, the
half-braiding of `g` at its own underlying object, is the identity. -/
theorem DrinfeldCenter.braiding_self_eq_id_of_forget_iso_unit (g : DrinfeldCenter C)
    (u : (DrinfeldCenter.forget C).obj g ≅ 𝟙_ C) : (β_ g g).hom = 𝟙 (g ⊗ g) := by
  apply Center.Hom.ext
  change ((show Center C from g).2.β (show Center C from g).1).hom = 𝟙 _
  have u' : (show Center C from g).1 ≅ 𝟙_ C := u
  have h := (show Center C from g).2.naturality u'.hom
  rw [HalfBraiding.β_unit_hom, ← Category.assoc,
    whiskerLeft_comp_rightUnitor_eq_of_iso_unit u'] at h
  rw [← cancel_mono (u'.hom ▷ (show Center C from g).1), ← h]
  simp

/-- The tensor power `g^{⊗(b + a)}` is the product of the powers `g^{⊗a}` and `g^{⊗b}`. -/
theorem nonempty_tensorPow_add_iso (g : C) (a b : ℕ) :
    Nonempty (BraidRep.tensorPow g (b + a) ≅
      BraidRep.tensorPow g a ⊗ BraidRep.tensorPow g b) := by
  induction a with
  | zero => exact ⟨(λ_ _).symm⟩
  | succ a ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerLeftIso g e ≪≫ (α_ _ _ _).symm⟩

/-- The `l`-th tensor power of `g^{⊗m}` is `g^{⊗(m l)}`. -/
theorem nonempty_tensorPow_tensorPow_iso (g : C) (m l : ℕ) :
    Nonempty (BraidRep.tensorPow (BraidRep.tensorPow g m) l ≅ BraidRep.tensorPow g (m * l)) := by
  induction l with
  | zero => exact ⟨Iso.refl _⟩
  | succ l ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_tensorPow_add_iso g m (m * l)
    exact ⟨whiskerLeftIso _ e ≪≫ e'.symm⟩

/-- An object with an invertible right factor cancelled: if `X ⊗ Z ≅ Z` for an invertible
object `Z`, then `X` is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_tensor_iso {X Z : C} (hZ : IsInvertible Z) (e : X ⊗ Z ≅ Z) :
    Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨Y, _, -, hη⟩ := hZ
  exact ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X (asIso (η_ Z Y)) ≪≫ (α_ X Z Y).symm ≪≫
    whiskerRightIso e Y ≪≫ (asIso (η_ Z Y)).symm⟩

end Monoidal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- An invertible object of a fusion category is simple. -/
theorem IsInvertible.simple {X : C} (hX : IsInvertible X) : Simple X := by
  have := IsFusion.simple_unit k C
  have := hX.simple_tensor_left k (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

omit [IsAlgClosed k] in
include k in
/-- The tensor powers of an invertible object of a fusion category are invertible. -/
theorem IsInvertible.tensorPow {g : C} (hg : IsInvertible g) (n : ℕ) :
    IsInvertible (BraidRep.tensorPow g n) := by
  rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k] at hg ⊢
  induction n with
  | zero => exact FrobeniusPerron.FPdim_unit k
  | succ n ih =>
    change FPdim (g ⊗ BraidRep.tensorPow g n) = 1
    rw [FrobeniusPerron.FPdim_tensor k, hg, ih, one_mul]

include k in
/-- An invertible object of a fusion category has finite order: some positive tensor power of
it is isomorphic to the unit object. -/
theorem IsInvertible.exists_tensorPow_iso_unit {g : C} (hg : IsInvertible g) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (BraidRep.tensorPow g n ≅ 𝟙_ C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hs : ∀ n, Simple (BraidRep.tensorPow g n) := fun n => (hg.tensorPow k n).simple k
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => @SimpleClass.mk C _ _ (BraidRep.tensorPow g n) (hs n))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := hs i
  have := hs (i + d + 1)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp h
  obtain ⟨e'⟩ := nonempty_tensorPow_add_iso g (d + 1) i
  refine ⟨d + 1, Nat.succ_pos d, ?_⟩
  have e'' : BraidRep.tensorPow g (d + 1) ⊗ BraidRep.tensorPow g i ≅ BraidRep.tensorPow g i :=
    e'.symm ≪≫ e.symm
  exact nonempty_iso_unit_of_tensor_iso (hg.tensorPow k i) e''

include k in
/-- **A power of prime order.** An invertible object `g` of a fusion category that is not
isomorphic to the unit object has a tensor power `g^{⊗m}`, again invertible and not isomorphic
to the unit object, whose `l`-th tensor power is isomorphic to the unit object for a prime
number `l`. -/
theorem exists_prime_order_tensorPow {g : C} (hg : IsInvertible g)
    (hg1 : IsEmpty (g ≅ 𝟙_ C)) :
    ∃ m l : ℕ, l.Prime ∧ IsInvertible (BraidRep.tensorPow g m) ∧
      IsEmpty (BraidRep.tensorPow g m ≅ 𝟙_ C) ∧
      Nonempty (BraidRep.tensorPow (BraidRep.tensorPow g m) l ≅ 𝟙_ C) := by
  classical
  have hex := hg.exists_tensorPow_iso_unit k
  set n := Nat.find hex with hn
  obtain ⟨hn0, ⟨en⟩⟩ := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → m < n → IsEmpty (BraidRep.tensorPow g m ≅ 𝟙_ C) :=
    fun m hm0 hmn => ⟨fun e => Nat.find_min hex hmn ⟨hm0, ⟨e⟩⟩⟩
  have hn1 : n ≠ 1 := by
    intro h1
    rw [← hn, h1] at en
    exact hg1.false ((ρ_ g).symm ≪≫ en)
  have hl : (n.minFac).Prime := Nat.minFac_prime hn1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n / n.minFac * n.minFac = n := Nat.div_mul_cancel hdvd
  have hm0 : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le hn0) hl.pos
  have hmn : n / n.minFac < n := Nat.div_lt_self hn0 hl.one_lt
  refine ⟨n / n.minFac, n.minFac, hl, hg.tensorPow k _, hmin _ hm0 hmn, ?_⟩
  obtain ⟨e⟩ := nonempty_tensorPow_tensorPow_iso g (n / n.minFac) n.minFac
  rw [hmul] at e
  exact ⟨e ≪≫ en⟩

end Fusion

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If `g` braids trivially with itself, the double braiding of `g` with each of its tensor
powers is the identity. -/
theorem braiding_tensorPow_comp_braiding {g : C} (h : (β_ g g).hom = 𝟙 (g ⊗ g)) (m : ℕ) :
    (β_ g (BraidRep.tensorPow g m)).hom ≫ (β_ (BraidRep.tensorPow g m) g).hom = 𝟙 _ := by
  induction m with
  | zero =>
    change (β_ g (𝟙_ C)).hom ≫ (β_ (𝟙_ C) g).hom = 𝟙 _
    simp
  | succ m ih =>
    change (β_ g (g ⊗ BraidRep.tensorPow g m)).hom ≫
      (β_ (g ⊗ BraidRep.tensorPow g m) g).hom = 𝟙 _
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom, h]
    simp only [id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, ih]
    simp

/-- If `X` and `Y` braid trivially with themselves and their double braiding is the identity,
then `X ⊗ Y` braids trivially with itself. -/
theorem braiding_tensor_self_eq_id {X Y : C} (hX : (β_ X X).hom = 𝟙 (X ⊗ X))
    (hY : (β_ Y Y).hom = 𝟙 (Y ⊗ Y)) (hXY : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom = 𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
  have hYX : (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := by
    rw [← cancel_epi (β_ X Y).hom, ← Category.assoc, hXY, Category.id_comp, Category.comp_id]
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom, hX, hY]
  simp only [id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_id, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id, Category.comp_id]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp, hYX]
  simp

/-- **Powers of a boson.** If `g` braids trivially with itself, so does each of its tensor
powers. -/
theorem braiding_tensorPow_self_eq_id {g : C} (h : (β_ g g).hom = 𝟙 (g ⊗ g)) (m : ℕ) :
    (β_ (BraidRep.tensorPow g m) (BraidRep.tensorPow g m)).hom = 𝟙 _ := by
  induction m with
  | zero =>
    change (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  | succ m ih => exact braiding_tensor_self_eq_id h ih (braiding_tensorPow_comp_braiding h m)

end Braided

section BraidedFusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

include k in
/-- **A boson of prime order.** In a braided fusion category, an invertible object that is not
the unit object and braids trivially with itself has a tensor power of prime order with the
same properties. -/
theorem exists_prime_order_boson {g : C} (hg : IsInvertible g) (hg1 : IsEmpty (g ≅ 𝟙_ C))
    (hβ : (β_ g g).hom = 𝟙 (g ⊗ g)) :
    ∃ (g' : C) (l : ℕ), l.Prime ∧ IsInvertible g' ∧ IsEmpty (g' ≅ 𝟙_ C) ∧
      Nonempty (BraidRep.tensorPow g' l ≅ 𝟙_ C) ∧ (β_ g' g').hom = 𝟙 (g' ⊗ g') := by
  obtain ⟨m, l, hl, hm, hm1, hml⟩ := exists_prime_order_tensorPow k hg hg1
  exact ⟨BraidRep.tensorPow g m, l, hl, hm, hm1, hml, braiding_tensorPow_self_eq_id hβ m⟩

end BraidedFusion

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- An invertible object of the Drinfeld centre has an invertible underlying object. -/
theorem isInvertible_forget_obj {g : DrinfeldCenter C} (hg : IsInvertible g) :
    IsInvertible ((forget C).obj g) := by
  obtain ⟨y, p, hε, hη⟩ := hg
  exact ⟨(forget C).obj y, CenterInduction.forgetPairing g y,
    inferInstanceAs (IsIso ((forget C).map (ε_ g y))),
    inferInstanceAs (IsIso ((forget C).map (η_ g y)))⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The underlying object of a tensor power of an object of the Drinfeld centre over the unit
object is isomorphic to the unit object. -/
theorem nonempty_forget_tensorPow_iso_unit {g : DrinfeldCenter C}
    (u : (forget C).obj g ≅ 𝟙_ C) (n : ℕ) :
    Nonempty ((forget C).obj (BraidRep.tensorPow g n) ≅ 𝟙_ C) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerRightIso u _ ≪≫ λ_ _ ≪≫ e⟩

omit [CharZero k] in
/-- **A simple object of the centre over the unit.** Let `C` be a fusion category over an
algebraically closed field of characteristic zero with a simple object that is not the unit
object. Then some class of simple objects of the Drinfeld centre, other than the class of the
unit, has the unit object of `C` in its underlying object: the sum of the squares of the
multiplicities of the unit in the underlying objects is the number of classes of `C`. -/
theorem exists_ne_unit_forgetMult_unit_ne_zero [IsFusion k (DrinfeldCenter C)]
    (hC : ∃ x : SimpleClass C, x ≠ SimpleClass.unit k C) :
    ∃ z : SimpleClass (DrinfeldCenter C), z ≠ SimpleClass.unit k (DrinfeldCenter C) ∧
      CenterInduction.forgetMult k z (SimpleClass.unit k C) ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  by_contra hcon
  push Not at hcon
  have h1 := CenterInduction.sum_forgetMult_mul_forgetMult' k (SimpleClass.unit k C)
    (SimpleClass.unit k C)
  have hL : ∑ z : SimpleClass (DrinfeldCenter C),
      CenterInduction.forgetMult k z (SimpleClass.unit k C) *
        CenterInduction.forgetMult k z (SimpleClass.unit k C) = 1 := by
    rw [Finset.sum_eq_single (SimpleClass.unit k (DrinfeldCenter C))
      (fun z _ hz => by rw [hcon z hz, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      CenterInduction.forgetMult_unit, if_pos rfl]
  have hR : ∑ t : SimpleClass C, ∑ u : SimpleClass C,
      fusionCoeff k (SimpleClass.dual k t).out (SimpleClass.unit k C).out u.out *
        fusionCoeff k u.out t.out (SimpleClass.unit k C).out = Fintype.card (SimpleClass C) := by
    rw [Fintype.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (SimpleClass.dual k t)
      (fun u _ hu => by
        rw [SimpleClass.fusionCoeff_unit_right k hsplit, if_neg (Ne.symm hu), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
      SimpleClass.fusionCoeff_unit_right k hsplit, if_pos rfl,
      SimpleClass.fusionCoeff_unit_of_split k hsplit,
      if_pos (SimpleClass.dual_dual_of_split k hsplit t).symm]
  rw [hL, hR] at h1
  obtain ⟨x, hx⟩ := hC
  have h2 : 1 < Fintype.card (SimpleClass C) :=
    Fintype.one_lt_card_iff.mpr ⟨x, SimpleClass.unit k C, hx⟩
  omega

/-- **The pointed case.** Let `C` be a fusion category over an algebraically closed field of
characteristic zero, of Frobenius–Perron dimension greater than `1`, whose Drinfeld centre is
pointed. Then the centre has an invertible object `g`, not the unit object, of prime order `l`,
whose braiding with itself is the identity; it lies over the unit object of `C`. -/
theorem exists_boson_of_isPointed (hpt : IsPointed (DrinfeldCenter C))
    (h1 : 1 < FPdimCat k C) :
    ∃ (g : DrinfeldCenter C) (l : ℕ), l.Prime ∧ IsInvertible g ∧
      IsEmpty (g ≅ 𝟙_ (DrinfeldCenter C)) ∧
      Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)) ∧
      (β_ g g).hom = 𝟙 (g ⊗ g) ∧ Nonempty ((forget C).obj g ≅ 𝟙_ C) := by
  classical
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero k
  -- a class of simple objects other than the unit
  have hC : ∃ x : SimpleClass C, x ≠ SimpleClass.unit k C := by
    by_contra hcon
    push Not at hcon
    have : Unique (SimpleClass C) := ⟨⟨SimpleClass.unit k C⟩, hcon⟩
    rw [FPdimCat, finsum_unique] at h1
    have h2 : (default : SimpleClass C) = SimpleClass.unit k C := hcon _
    rw [h2, FrobeniusPerron.FPdim_unit_out k] at h1
    norm_num at h1
  obtain ⟨z, hz, hm⟩ := exists_ne_unit_forgetMult_unit_ne_zero k hC
  -- its representative is invertible and lies over the unit
  have hinv : IsInvertible z.out := hpt z.out inferInstance
  have hFs : Simple ((forget C).obj z.out) := (isInvertible_forget_obj hinv).simple k
  obtain ⟨f, hf⟩ : ∃ f : (SimpleClass.unit k C).out ⟶ (forget C).obj z.out, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hm
    unfold CenterInduction.forgetMult
    have : Subsingleton ((SimpleClass.unit k C).out ⟶ (forget C).obj z.out) :=
      ⟨fun a b => by rw [hcon a, hcon b]⟩
    exact Module.finrank_zero_of_subsingleton
  have hiso : IsIso f := by
    have := IsLocallyFinite.hasKernels k C
    exact isIso_of_hom_simple hf
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have u : (forget C).obj z.out ≅ 𝟙_ C := (asIso f).symm ≪≫ eu
  have hz1 : IsEmpty (z.out ≅ 𝟙_ (DrinfeldCenter C)) := ⟨fun e => hz (by
    obtain ⟨eu'⟩ := SimpleClass.nonempty_unit_out_iso k (C := DrinfeldCenter C)
    exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ eu'.symm⟩)⟩
  obtain ⟨m, l, hl, hgm, hgm1, hgl⟩ := exists_prime_order_tensorPow k hinv hz1
  obtain ⟨um⟩ := nonempty_forget_tensorPow_iso_unit u m
  exact ⟨BraidRep.tensorPow z.out m, l, hl, hgm, hgm1, hgl,
    braiding_self_eq_id_of_forget_iso_unit _ um, ⟨um⟩⟩

end DrinfeldCenter

end TensorCat
