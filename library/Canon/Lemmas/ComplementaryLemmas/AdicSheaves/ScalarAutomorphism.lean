import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Constant
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Isogeny

/-!
# Units of the `ℓ`-adic integers as automorphisms of the constant `ℓ`-adic sheaf

On a non-empty scheme the units of the `ℓ`-adic integers act faithfully on the constant `ℓ`-adic
sheaf `ℤ_ℓ`, also up to isogeny. So a natural number `q > 1` prime to `ℓ` gives an automorphism of
infinite order. On a point over a finite field with `q` elements it is the action of Frobenius on a
Tate twist.

## Main definitions

* `ComplementaryLemmas.AdicSheaves.constantPadicSheaf`: the constant `ℓ`-adic sheaf `ℤ_ℓ`.
* `ComplementaryLemmas.AdicSheaves.unitAut`: the action of units.

## Main results

* `ComplementaryLemmas.AdicSheaves.injective_mapAut_unitAut`: the action is faithful up to isogeny.
* `ComplementaryLemmas.AdicSheaves.exists_aut_infinite_order`: the automorphism of infinite order.
-/

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

noncomputable section

namespace ComplementaryLemmas.AdicSheaves

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The constant `ℓ`-adic sheaf `ℤ_ℓ`. -/
def constantPadicSheaf : Scheme.RConstructibleSheaf X ℤ_[ℓ] :=
  (constantAdicSheaf X (maximalIdeal ℤ_[ℓ])).obj (FGModuleCat.of ℤ_[ℓ] ℤ_[ℓ])

/-- The action of the units of the `ℓ`-adic integers on the constant `ℓ`-adic sheaf. -/
def unitAut : ℤ_[ℓ]ˣ →* Aut (constantPadicSheaf X ℓ) :=
  ((constantAdicSheaf X (maximalIdeal ℤ_[ℓ])).mapAut (FGModuleCat.of ℤ_[ℓ] ℤ_[ℓ])).comp
    { toFun u := (LinearEquiv.smulOfUnit u).toFGModuleCatIso
      map_one' := by
        ext
        exact one_smul ℤ_[ℓ]ˣ (1 : ℤ_[ℓ])
      map_mul' u v := by
        ext
        exact mul_smul u v (1 : ℤ_[ℓ]) }

/-- The units of the `ℓ`-adic integers act faithfully on the constant `ℓ`-adic sheaf, also up to
isogeny. -/
theorem injective_mapAut_unitAut [Nonempty X] : Function.Injective fun u : ℤ_[ℓ]ˣ =>
    (MorphismProperty.isogenies (Scheme.RConstructibleSheaf X ℤ_[ℓ]) ℓ).Q.mapAut _
      (unitAut X ℓ u) := by
  intro u v h
  obtain ⟨k, hk⟩ := (isogenies_map_eq_iff _ _).1 (congrArg Iso.hom h)
  let F := constantAdicSheaf X (maximalIdeal ℤ_[ℓ])
  let M := FGModuleCat.of ℤ_[ℓ] ℤ_[ℓ]
  let s (u : ℤ_[ℓ]ˣ) : M ⟶ M := (LinearEquiv.smulOfUnit u).toFGModuleCatIso.hom
  have h1 : F.map (ℓ ^ k • s u) = F.map (ℓ ^ k • s v) := by
    rw [F.map_nsmul, F.map_nsmul]
    exact hk
  have : IsHausdorff (maximalIdeal ℤ_[ℓ]) M := inferInstanceAs (IsHausdorff _ ℤ_[ℓ])
  have h2 := injective_constantAdicSheaf_map X (maximalIdeal ℤ_[ℓ]) h1
  have h3 : ℓ ^ k • ((u : ℤ_[ℓ]) * 1) = ℓ ^ k • ((v : ℤ_[ℓ]) * 1) :=
    congrArg (fun φ : M ⟶ M => φ.hom.hom (1 : ℤ_[ℓ])) h2
  have hp : ℓ ^ k ≠ 0 := pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero
  rw [mul_one, mul_one] at h3
  exact Units.ext (smul_right_injective ℤ_[ℓ] hp h3)

/-- On a non-empty scheme a natural number `q > 1` prime to `ℓ` gives an automorphism of infinite
order of the constant `ℓ`-adic sheaf, also up to isogeny. -/
theorem exists_aut_infinite_order [Nonempty X] {q : ℕ} (hq : 1 < q) (hℓ : ¬ ℓ ∣ q) :
    ∃ a : Aut (constantPadicSheaf X ℓ), a.hom = q • 𝟙 _ ∧ ¬ IsOfFinOrder
      ((MorphismProperty.isogenies (Scheme.RConstructibleSheaf X ℤ_[ℓ]) ℓ).Q.mapAut _ a) := by
  have hu : IsUnit (q : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.2 hℓ
  obtain ⟨u, hu⟩ := hu
  let F := constantAdicSheaf X (maximalIdeal ℤ_[ℓ])
  let M := FGModuleCat.of ℤ_[ℓ] ℤ_[ℓ]
  have hM : ((LinearEquiv.smulOfUnit u).toFGModuleCatIso.hom : M ⟶ M) = q • 𝟙 M := by
    ext
    change (u : ℤ_[ℓ]) * 1 = q • (1 : ℤ_[ℓ])
    rw [hu, nsmul_eq_mul]
  refine ⟨unitAut X ℓ u, ?_, fun h => ?_⟩
  · refine (congrArg F.map hM).trans ?_
    rw [F.map_nsmul, F.map_id]
    rfl
  · obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← map_pow, ← map_pow] at h
    have h' : u ^ k = 1 := injective_mapAut_unitAut X ℓ (h.trans (by simp))
    have h'' : ((q ^ k : ℕ) : ℤ_[ℓ]) = (1 : ℕ) := by
      rw [Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val, h', Units.val_one, Nat.cast_one]
    exact (Nat.one_lt_pow hk.ne' hq).ne' (Nat.cast_injective h'')

end ComplementaryLemmas.AdicSheaves
