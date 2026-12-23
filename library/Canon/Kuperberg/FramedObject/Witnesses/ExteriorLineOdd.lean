/-
Two circles and the odd integrals of the exterior algebra of a line.
-/
import Canon.Kuperberg.FramedObject.Witnesses.PrimitiveVector
import Canon.Lemmas.Kuperberg.ExteriorLine
import Canon.Lemmas.Kuperberg.TypedCodeValue

/-!
# Two circles and the odd integrals of the exterior algebra of a line

For the exterior algebra on one odd generator `x`, with its odd integrals, Kuperberg's rule gives
one lower and one upper circle their intersection number. A crossing counts `1` if it carries an
even power of the antipode, and `-1` if it carries an odd one.

## Main results

* `Kuperberg.ExteriorLine.contraction_oddSystem`: the contraction for two circles.
* `Kuperberg.ExteriorLine.isCodeValue_oddSystem_iff`: the scalar of the rule for two circles.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonObj ComonObj HopfObj

namespace Kuperberg.ExteriorLine

open ExteriorPlane (Super IntMat intMono_id)

attribute [local instance] ExteriorPlane.symmetric hopfObj

section IntMat

variable {X Y : Super ℚ} {f g : X ⟶ Y} {M N : X.ι → Y.ι → ℤ}

theorem intMat_add (hf : IntMat f M) (hg : IntMat g N) : IntMat (f + g) fun i j => M i j + N i j :=
  fun i j => (congrArg₂ (· + ·) (hf i j) (hg i j)).trans (Int.cast_add _ _).symm

theorem intMat_smul (m : ℤ) (hf : IntMat f M) : IntMat (m • f) fun i j => m * M i j := fun i j => by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact (congrArg ((m : ℚ) * ·) (hf i j)).trans (Int.cast_mul _ _).symm

theorem intMat_zero : IntMat (0 : X ⟶ Y) fun _ _ => 0 := fun _ _ => Int.cast_zero.symm

end IntMat

/-- The antipode is an involution. -/
theorem antipodeHom_comp_self : (antipodeHom ≫ antipodeHom : line ⟶ line) = 𝟙 line :=
  (intMono_antipodeHom.comp intMono_antipodeHom).eq (intMono_id line) (by decide +kernel)

/-- The coadjoint action of the counit is trivial. -/
private theorem coadjointEnd_counit_eq {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (H : C) [HopfObj H] :
    (coadjointEnd ε[H] ε[H] : H ⟶ H) = 𝟙 H := by
  first
  | (simp [coadjointEnd]; done)
  | (simp [coadjointEnd, tensorHom_def]; done)
  | (simp only [coadjointEnd, tensorHom_def, whisker_exchange, whisker_exchange_assoc,
      Category.assoc]
     simp
     done)
  | (have h : Δ[H] ▷ H ≫ ε[H] ▷ H ▷ H = (λ_ H).inv ▷ H := by
      rw [← comp_whiskerRight, ComonObj.counit_comul]
     simp [coadjointEnd, tensorHom_def, reassoc_of% h]
     done)

private theorem antipode_zpow_two {S : Aut line} (hS : S.hom = antipodeHom) :
    S ^ (2 : ℤ) = 1 := by
  rw [zpow_two]
  exact Iso.ext (show S.hom ≫ S.hom = 𝟙 line by rw [hS, antipodeHom_comp_self])

/-- The tilt is trivial. -/
private theorem tilt_eq {S : Aut line} (hS : S.hom = antipodeHom) :
    (coadjointEnd counitHom (antipodeHom ≫ counitHom) ≫ (S ^ (-2 : ℤ)).hom : line ⟶ line) =
      𝟙 line := by
  have h : S ^ (-2 : ℤ) = 1 := by rw [zpow_neg, antipode_zpow_two hS, inv_one]
  have h' : antipodeHom ≫ counitHom = counitHom :=
    (intMono_antipodeHom.comp_intMat intMat_counitHom).eq intMat_counitHom (by decide +kernel)
  rw [h, h']
  exact (Category.comp_id _).trans (coadjointEnd_counit_eq line)

/-- Only the parity of the exponent of the antipode counts at a crossing. -/
private theorem crossing_eq_ite {S T : Aut line} (hS : S.hom = antipodeHom)
    (hT : T.hom = coadjointEnd counitHom (antipodeHom ≫ counitHom) ≫ (S ^ (-2 : ℤ)).hom)
    (n t : ℤ) : (T ^ t).hom ≫ (S ^ n).hom = if Even n then 𝟙 line else antipodeHom := by
  have h := antipode_zpow_two hS
  have hT' : T = 1 := Iso.ext (hT.trans (tilt_eq hS))
  rw [hT', one_zpow]
  refine (Category.id_comp _).trans ?_
  split_ifs with hn
  · obtain ⟨r, rfl⟩ := hn
    show (S ^ (r + r)).hom = (1 : Aut line).hom
    rw [← two_mul, zpow_mul, h, one_zpow]
  · obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.1 hn
    rw [zpow_add, zpow_mul, h, one_zpow, one_mul, zpow_one, hS]

/-- A crossing between the odd cointegral and the odd integral counts `1`, and `-1` if it carries an
odd power of the antipode `S`. Here `T` is the tilt. -/
theorem topVector_crossing_topForm {S T : Aut line} (hS : S.hom = antipodeHom)
    (hT : T.hom = coadjointEnd counitHom (antipodeHom ≫ counitHom) ≫ (S ^ (-2 : ℤ)).hom)
    (n t : ℤ) :
    (topVector ≫ (T ^ t).hom ≫ (S ^ n).hom) ≫ topForm =
      (Int.negOnePow n : ℤ) • 𝟙 oddLine := by
  rw [crossing_eq_ite hS hT n t]
  by_cases hn : Even n
  · rw [if_pos hn, Int.negOnePow_even n hn, Category.comp_id, Units.val_one, one_smul]
    exact topVector_topForm
  · rw [if_neg hn, Int.negOnePow_odd n (Int.not_even_iff_odd.1 hn)]
    exact ((intMat_topVector.comp intMono_antipodeHom).comp intMat_topForm).eq
      (intMat_smul _ (intMono_id oddLine)) (by decide +kernel)

/-- The contraction for one lower and one upper circle is their intersection number, in whatever
order they meet. Here `S` is the antipode and `T` the tilt. -/
theorem contraction_oddSystem {X : Type*} [DecidableEq X] {S T : Aut line}
    (hS : S.hom = antipodeHom)
    (hT : T.hom = coadjointEnd counitHom (antipodeHom ≫ counitHom) ≫ (S ^ (-2 : ℤ)).hom)
    (m m' : ℤ) {L U : List X} (hLU : L.Perm U) (n t : X → ℤ) :
    oddSystem.contraction oneHom counitHom (fun x => (T ^ t x).hom ≫ (S ^ n x).hom)
        [(m, L)] [(m', U)] (by simpa using hLU) =
      (L.map fun x => (Int.negOnePow (n x) : ℤ)).sum • 𝟙 (oddLine ⊗ 𝟙_ (Super ℚ)) := by
  have hf : ∀ x, η[line] ≫ (T ^ t x).hom ≫ (S ^ n x).hom = η[line] := fun x => by
    rw [crossing_eq_ite hS hT]
    split_ifs
    · exact Category.comp_id _
    · exact (intMat_oneHom.comp intMono_antipodeHom).eq intMat_oneHom (by decide +kernel)
  have he : oddSystem.twistedCointegral counitHom m ≫ Δ[line] =
      oddSystem.twistedCointegral counitHom m ≫ (ρ_ line).inv ≫ line ◁ η[line] +
        oddSystem.twistedCointegral counitHom m ≫ (λ_ line).inv ≫ η[line] ▷ line := by
    rw [twistedCointegral_eq]
    exact (intMat_topVector.comp intMat_comulHom).eq (intMat_add
      (intMat_topVector.comp ((ExteriorPlane.intMono_rightUnitor_inv line).comp_intMat
        (intMat_oneHom.whiskerLeft line)))
      (intMat_topVector.comp ((ExteriorPlane.intMono_leftUnitor_inv line).comp_intMat
        (intMat_oneHom.whiskerRight line)))) (by decide +kernel)
  have he' : oddSystem.twistedCointegral counitHom m ≫ ε[line] = 0 := by
    rw [twistedCointegral_eq]
    exact (intMat_topVector.comp intMat_counitHom).eq intMat_zero (by decide +kernel)
  refine Eq.trans (by apply TypedIntegrals.contraction_of_primitive <;> assumption)
    (?_ : (∑ i : Fin L.length, (oddSystem.twistedCointegral counitHom m ≫
      (T ^ t (L.get i)).hom ≫ (S ^ n (L.get i)).hom) ≫
        oddSystem.twistedIntegral oneHom m') ▷ 𝟙_ (Super ℚ) = _)
  rw [twistedCointegral_eq, twistedIntegral_eq]
  have h (i : Fin L.length) : (topVector ≫ (T ^ t (L.get i)).hom ≫ (S ^ n (L.get i)).hom) ≫
      topForm = (Int.negOnePow (n (L.get i)) : ℤ) • 𝟙 oddLine :=
    topVector_crossing_topForm hS hT _ _
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, ← Int.cast_smul_eq_zsmul ℚ,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Int.cast_smul_eq_zsmul]
  exact congrArg (· • _) (Fin.sum_univ_fun_getElem L fun x => (Int.negOnePow (n x) : ℤ))

/-- The scalar of the rule for one lower and one upper circle is their intersection number, in
whatever order they meet. -/
theorem isCodeValue_oddSystem_iff {c : ℕ} {L U : List (Fin c)} (hLU : L.Perm U) (n t : Fin c → ℤ)
    (el mu : ℤ) {θ θ' : ℝ} (hθ : el - 1 / 2 = θ) (hθ' : mu - 1 / 2 = -θ') (z : ℚ) :
    Integrals.IsDiagramValue.IsCodeValue oddSystem ℚ (fun _ : Fin 1 => (θ, L)) (fun _ => (θ', U))
        n t z ↔ z = ((L.map fun x => (Int.negOnePow (n x + 1) : ℤ)).sum : ℤ) := by
  obtain ⟨S, hS⟩ : ∃ S : Aut line, S.hom = antipodeHom :=
    ⟨Iso.mk antipodeHom antipodeHom antipodeHom_comp_self antipodeHom_comp_self, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Aut line,
      T.hom = coadjointEnd counitHom (antipodeHom ≫ counitHom) ≫ (S ^ (-2 : ℤ)).hom :=
    ⟨Iso.refl line, (tilt_eq hS).symm⟩
  have hz : oddSystem.contraction oneHom counitHom
      (fun x => (T ^ t x).hom ≫ (S ^ (n x + 1)).hom) [(el, L)] [(mu, U)] (by simpa using hLU) =
        z • 𝟙 (oddLine ⊗ 𝟙_ (Super ℚ)) ↔
      z = ((L.map fun x => (Int.negOnePow (n x + 1) : ℤ)).sum : ℤ) := by
    rw [contraction_oddSystem hS hT el mu hLU (fun x => n x + 1) t, ← Int.cast_smul_eq_zsmul ℚ]
    have h (a : ℚ) : VecG.mat (a • 𝟙 (oddLine ⊗ 𝟙_ (Super ℚ))) (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) = a :=
      (congrArg (a * ·) (intMono_id (oddLine ⊗ 𝟙_ (Super ℚ)) _ _)).trans (by simp)
    exact ⟨fun h0 => (h z).symm.trans ((congrArg (fun f => VecG.mat f _ _) h0.symm).trans (h _)),
      fun h0 => by rw [h0]⟩
  have key (lo up : List (ℤ × List (Fin c))) (hl : lo = [(el, L)]) (hu : up = [(mu, U)])
      (hp : (lo.flatMap Prod.snd).Perm (up.flatMap Prod.snd))
      (h : tensorPow oddLine lo.length = tensorPow oddLine up.length) :
      oddSystem.contraction oneHom counitHom
        (fun x => (T ^ t x).hom ≫ (S ^ (n x + 1)).hom) lo up hp = z • eqToHom h ↔
      z = ((L.map fun x => (Int.negOnePow (n x + 1) : ℤ)).sum : ℤ) := by
    subst hl hu
    exact hz
  refine (TypedIntegrals.isCodeValue_iff isPhase_oneHom isDualPhase_counitHom hS hT).trans ?_
  constructor
  · rintro ⟨el', mu', h1, h2, hp, h⟩
    have e1 : el' 0 = el := by
      have h := (h1 0).trans hθ.symm
      exact_mod_cast sub_left_injective h
    have e2 : mu' 0 = mu := by
      have h := (h2 0).trans hθ'.symm
      exact_mod_cast sub_left_injective h
    exact (key _ _ (by simp [e1]) (by simp [e2]) _ _).1 h
  · intro h
    exact ⟨fun _ => el, fun _ => mu, fun _ => hθ, fun _ => hθ', by simpa using hLU,
      (key _ _ (by simp) (by simp) _ _).2 h⟩

end Kuperberg.ExteriorLine
