import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Transport
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellLinear

/-!
# Values on the generators along a cell extension with null tests

Values on the generators of degree one that kill the linear differential stand for classes of
degree two.  When the tests of degree two of a cell extension are null, values on the base extend
to the extension, and when those of degree one are null, values on the extension that are trivial
on the base are trivial.

## Main definitions

* `DerivedGeometry.valueDerivation GA f φ`: the derivation with the values `φ` on the generators.

## Main results

* `DerivedGeometry.CellExtension.exists_values_extending`: values extend.
* `DerivedGeometry.CellExtension.exists_trivial_values`: trivial values are detected on the base.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (f : A ⟶ B) (φ : GA.Index → B.zeroHomology)

/-- The derivation over the classes of degree zero with the given values on the generators: the
values of the linear part. -/
noncomputable def valueDerivation : A.obj.carrier →ₗ[k] B.zeroHomology where
  toFun x := evalValues GA f φ (GA.linearPart x)
  map_add' x y := by rw [map_add, LinearMap.map_add]
  map_smul' c x := by
    rw [map_smul, ← algebraMap_smul A.zeroHomology c (GA.linearPart x), LinearMap.map_smulₛₗ,
      RingHom.id_apply]
    show mapZeroHomology f (algebraMap k _ c) • _ = _
    rw [AlgHom.commutes, algebraMap_smul]

theorem valueDerivation_mul (a b : A.obj.carrier) :
    valueDerivation GA f φ (a * b) =
      mapZeroHomology f (GA.classZero a) * valueDerivation GA f φ b +
        mapZeroHomology f (GA.classZero b) * valueDerivation GA f φ a := by
  show evalValues GA f φ (GA.linearPart (a * b)) = _
  rw [GA.linearPart_mul, LinearMap.map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  rfl

theorem valueDerivation_gen (i : GA.Index) : valueDerivation GA f φ (GA.gen i) = φ i := by
  show evalValues GA f φ (GA.linearPart (GA.gen i)) = _
  rw [GA.linearPart_gen, evalValues_single, map_one, one_mul]

/-- A derivation over the classes of degree zero is the one of its values on the generators. -/
theorem eq_valueDerivation (h : A.obj.carrier →ₗ[k] B.zeroHomology)
    (hmul : ∀ a b, h (a * b) =
      mapZeroHomology f (GA.classZero a) * h b + mapZeroHomology f (GA.classZero b) * h a)
    (x : A.obj.carrier) : h x = valueDerivation GA f (fun i => h (GA.gen i)) x := by
  induction x using GA.induction_on with
  | hone =>
    have h₁ := hmul 1 1
    rw [one_mul, map_one GA.classZero, map_one (mapZeroHomology f), one_mul] at h₁
    rw [left_eq_add.1 h₁]
    show 0 = evalValues GA f _ (GA.linearPart 1)
    rw [GA.linearPart_one, LinearMap.map_zero]
  | hzero => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul c a ha => rw [map_smul, map_smul, ha]
  | hgen i a ha => rw [hmul, valueDerivation_mul, ha, valueDerivation_gen]

/-- After the differential it is again a derivation. -/
theorem valueDerivation_d_mul (a b : A.obj.carrier) :
    valueDerivation GA f φ (A.obj.d (a * b)) =
      mapZeroHomology f (GA.classZero a) * valueDerivation GA f φ (A.obj.d b) +
        mapZeroHomology f (GA.classZero b) * valueDerivation GA f φ (A.obj.d a) := by
  show evalValues GA f φ (GA.linearPart (A.obj.d (a * b))) =
    _ * evalValues GA f φ (GA.linearPart (A.obj.d b)) +
      _ * evalValues GA f φ (GA.linearPart (A.obj.d a))
  simp only [GA.linearPart_d, GA.linearPart_mul, map_add, map_smul, LinearMap.map_smulₛₗ]
  rfl

variable {GA f φ}

theorem valueDerivation_of_mem (hφ : ∀ i, GA.degree i ≠ 1 → φ i = 0) {m : ℤ} (hm : m ≠ 1)
    {x : A.obj.carrier} (hx : x ∈ A.obj.deg m) : valueDerivation GA f φ x = 0 :=
  evalValues_eq_zero_of_degree GA hφ fun _ hi => GA.linearPart_apply_eq_zero hx (by omega)

namespace CellExtension

variable {R C : CommDGAlgCat.{u} k} {E : CellExtension R} (G : FreeGenerators R) (g : E.total ⟶ C)

/-- Values on the extension, on a chain of the base, are their restriction. -/
theorem valueDerivation_incl (φ : (E.generators G).Index → C.zeroHomology) (r : R.obj.carrier) :
    valueDerivation (E.generators G) g φ (E.incl.hom.toAlgHom r) =
      valueDerivation G (E.incl ≫ g) (fun i => φ (E.baseIndex G i)) r := by
  show evalValues (E.generators G) g φ ((E.generators G).linearPart (E.incl.hom.toAlgHom r)) =
    evalValues G (E.incl ≫ g) _ (G.linearPart r)
  rw [linearPart_map (E.generators G) G, evalValues_linearComplexMap]
  refine evalValues_congr G _ fun i _ => ?_
  rw [← E.gen_baseIndex G, FreeGenerators.linearPart_gen, evalValues_single, map_one, one_mul]

/-- **Values extend.** If the tests of degree two are null, values on the generators of degree one
of the base that kill the linear differential extend to the extension. -/
theorem exists_values_extending (hnull : NullTests E.incl (E.generators G).classZero 2)
    (e : G.Index → C.zeroHomology) (he₁ : ∀ i, G.degree i ≠ 1 → e i = 0)
    (he₂ : ∀ i, G.degree i = 2 →
      evalValues G (E.incl ≫ g) e (G.linearPart (R.obj.d (G.gen i))) = 0) :
    ∃ e' : (E.generators G).Index → C.zeroHomology,
      (∀ j, (E.generators G).degree j ≠ 1 → e' j = 0) ∧ (∀ i, e' (E.baseIndex G i) = e i) ∧
        ∀ j, (E.generators G).degree j = 2 → evalValues (E.generators G) g e'
          ((E.generators G).linearPart (E.total.obj.d ((E.generators G).gen j))) = 0 := by
  let : Module E.total.zeroHomology C.zeroHomology :=
    Module.compHom _ (mapZeroHomology g).toRingHom
  have : IsScalarTower k E.total.zeroHomology C.zeroHomology :=
    IsScalarTower.of_algebraMap_smul fun c n => by
      show mapZeroHomology g (algebraMap k _ c) * n = _
      rw [AlgHom.commutes, ← Algebra.smul_def]
  let e₀ : (E.generators G).Index → C.zeroHomology := Function.extend (E.baseIndex G) e 0
  have hbase : ∀ i, e₀ (E.baseIndex G i) = e i := (baseIndex_injective E G).extend_apply e 0
  have he₀ : ∀ j, (E.generators G).degree j ≠ 1 → e₀ j = 0 := fun j hj => by
    rcases E.generators_cases G j with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact (hbase i).trans (he₁ i hj)
    · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => E.baseIndex_ne_cellIndex G i l hi
  let D := valueDerivation (E.generators G) g e₀ ∘ₗ E.total.obj.d
  have hD₂ : ∀ m : ℤ, m ≠ 2 → ∀ x ∈ E.total.obj.deg m, D x = 0 := fun m hm x hx => by
    rw [LinearMap.comp_apply]
    exact valueDerivation_of_mem he₀ (by omega) (E.total.obj.d_mem hx)
  have hDR : ∀ r, D (E.incl.hom.toAlgHom r) = 0 := fun r => by
    rw [LinearMap.comp_apply, ← E.incl.hom.map_d, valueDerivation_incl,
      show (fun i => e₀ (E.baseIndex G i)) = e from funext hbase]
    show evalValues G (E.incl ≫ g) e (G.linearPart (R.obj.d r)) = 0
    rw [G.linearPart_d, evalValues_linearD_eq_zero_of_gen G he₁ he₂]
  have hDmul : ∀ a b, D (a * b) =
      (E.generators G).classZero a • D b + (E.generators G).classZero b • D a := fun a b => by
    simp only [D, LinearMap.comp_apply]
    exact valueDerivation_d_mul (E.generators G) g e₀ a b
  have hD : IsDerivationInto E.incl (E.generators G).classZero D 2 := ⟨hD₂, hDR, hDmul⟩
  obtain ⟨h, hh, hDh⟩ := hnull C.zeroHomology D hD fun x => by
    show valueDerivation (E.generators G) g e₀ (E.total.obj.d (E.total.obj.d x)) = 0
    rw [E.total.obj.d_d, map_zero]
  refine ⟨e₀ + -fun j => h ((E.generators G).gen j), fun j hj => ?_, fun i => ?_, fun j _ => ?_⟩
  · rw [Pi.add_apply, Pi.neg_apply, he₀ j hj,
      hh.eq_zero_of_ne ((E.generators G).degree j) (show ((E.generators G).degree j : ℤ) ≠ 2 - 1 by omega) _ ((E.generators G).gen_mem j),
      neg_zero, add_zero]
  · rw [Pi.add_apply, Pi.neg_apply, hbase, E.gen_baseIndex G, hh.map_image, neg_zero, add_zero]
  · rw [evalValues_add, evalValues_neg]
    show valueDerivation (E.generators G) g e₀ _ + -valueDerivation (E.generators G) g (fun j => h ((E.generators G).gen j)) _ = 0
    rw [← eq_valueDerivation (E.generators G) g h hh.leibniz, ← hDh]
    exact add_neg_cancel _

/-- **Trivial values are detected on the base.** If the tests of degree one are null, values on
the generators of degree one of the extension that kill the linear differential and come from
degree zero on the base come from degree zero. -/
theorem exists_trivial_values (hnull : NullTests E.incl (E.generators G).classZero 1)
    (e : (E.generators G).Index → C.zeroHomology)
    (he₁ : ∀ j, (E.generators G).degree j ≠ 1 → e j = 0)
    (he₂ : ∀ z, evalValues (E.generators G) g e ((E.generators G).linearD z) = 0)
    (ψ : G.Index → C.zeroHomology)
    (hψ : ∀ i, G.degree i = 1 → e (E.baseIndex G i) =
      evalValues G (E.incl ≫ g) ψ (G.linearPart (R.obj.d (G.gen i)))) :
    ∃ ψ' : (E.generators G).Index → C.zeroHomology, ∀ j, (E.generators G).degree j = 1 →
      e j = evalValues (E.generators G) g ψ'
        ((E.generators G).linearPart (E.total.obj.d ((E.generators G).gen j))) := by
  let : Module E.total.zeroHomology C.zeroHomology :=
    Module.compHom _ (mapZeroHomology g).toRingHom
  have : IsScalarTower k E.total.zeroHomology C.zeroHomology :=
    IsScalarTower.of_algebraMap_smul fun c n => by
      show mapZeroHomology g (algebraMap k _ c) * n = _
      rw [AlgHom.commutes, ← Algebra.smul_def]
  let ψ₀ : (E.generators G).Index → C.zeroHomology :=
    Function.extend (E.baseIndex G) (fun i => if G.degree i = 0 then ψ i else 0) 0
  have hbase : ∀ i, ψ₀ (E.baseIndex G i) = if G.degree i = 0 then ψ i else 0 :=
    (baseIndex_injective E G).extend_apply (fun i => if G.degree i = 0 then ψ i else 0) _
  have hψ₀ : ∀ j, (E.generators G).degree j ≠ 0 → ψ₀ j = 0 := fun j hj => by
    rcases E.generators_cases G j with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact (hbase i).trans (if_neg hj)
    · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => E.baseIndex_ne_cellIndex G i l hi
  let D := valueDerivation (E.generators G) g e - valueDerivation (E.generators G) g ψ₀ ∘ₗ E.total.obj.d
  have hψ₀d : ∀ m : ℤ, m ≠ 1 → ∀ x ∈ E.total.obj.deg m,
      valueDerivation (E.generators G) g ψ₀ (E.total.obj.d x) = 0 := fun m hm x hx =>
    (evalValues_congr (E.generators G) g (φ' := (0 : (E.generators G).Index → C.zeroHomology)) fun j hj => hψ₀ j fun h0 => hj
      ((E.generators G).linearPart_apply_eq_zero (E.total.obj.d_mem hx) (by omega))).trans (evalValues_zero (E.generators G) g _)
  -- on the base the two derivations agree
  have hDR : ∀ r, D (E.incl.hom.toAlgHom r) = 0 := fun r => by
    show valueDerivation (E.generators G) g e _ - valueDerivation (E.generators G) g ψ₀ (E.total.obj.d _) = 0
    rw [← E.incl.hom.map_d, valueDerivation_incl, valueDerivation_incl, sub_eq_zero]
    refine (eq_valueDerivation G (E.incl ≫ g)
      (valueDerivation G (E.incl ≫ g) (fun i => ψ₀ (E.baseIndex G i)) ∘ₗ R.obj.d)
      (valueDerivation_d_mul G (E.incl ≫ g) _) r).trans ?_ |>.symm
    refine evalValues_congr G _ fun i _ => ?_
    show valueDerivation G (E.incl ≫ g) _ (R.obj.d (G.gen i)) = e (E.baseIndex G i)
    by_cases hi : G.degree i = 1
    · rw [hψ i hi]
      refine evalValues_congr G _ fun l hl => ?_
      rw [hbase, if_pos]
      by_contra h
      exact hl (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega))
    · rw [he₁ _ (by rwa [degree_baseIndex]),
        ← valueDerivation_incl, E.incl.hom.map_d]
      exact hψ₀d _ (by omega) _ (E.incl.hom.map_mem (G.gen_mem i))
  have hD : IsDerivationInto E.incl (E.generators G).classZero D 1 :=
    ⟨fun m hm x hx => by
      show valueDerivation (E.generators G) g e x - valueDerivation (E.generators G) g ψ₀ (E.total.obj.d x) = 0
      rw [valueDerivation_of_mem he₁ hm hx, hψ₀d m hm x hx, sub_zero],
    hDR, fun a b => by
      show valueDerivation (E.generators G) g e (a * b) - valueDerivation (E.generators G) g ψ₀ (E.total.obj.d (a * b)) =
        mapZeroHomology g ((E.generators G).classZero a) * (_ - _) + mapZeroHomology g ((E.generators G).classZero b) * (_ - _)
      rw [valueDerivation_mul, valueDerivation_d_mul]
      simp only [LinearMap.comp_apply]
      ring⟩
  obtain ⟨h, hh, hDh⟩ := hnull C.zeroHomology D hD fun x => by
    show valueDerivation (E.generators G) g e (E.total.obj.d x) -
      valueDerivation (E.generators G) g ψ₀ (E.total.obj.d (E.total.obj.d x)) = 0
    rw [E.total.obj.d_d, map_zero, sub_zero]
    show evalValues (E.generators G) g e ((E.generators G).linearPart _) = 0
    rw [(E.generators G).linearPart_d, he₂]
  refine ⟨ψ₀ + fun j => h ((E.generators G).gen j), fun j _ => ?_⟩
  have hj : valueDerivation (E.generators G) g e ((E.generators G).gen j) -
      valueDerivation (E.generators G) g ψ₀ (E.total.obj.d ((E.generators G).gen j)) =
        valueDerivation (E.generators G) g (fun j => h ((E.generators G).gen j)) (E.total.obj.d ((E.generators G).gen j)) :=
    (hDh ((E.generators G).gen j)).trans (eq_valueDerivation (E.generators G) g h hh.leibniz _)
  rw [evalValues_add]
  rw [valueDerivation_gen, sub_eq_iff_eq_add'] at hj
  exact hj

end CellExtension

end DerivedGeometry
