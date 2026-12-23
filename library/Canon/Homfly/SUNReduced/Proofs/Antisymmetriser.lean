/-
The antisymmetriser on `N` strands in the completed skein category modulo negligible morphisms.
-/
import Canon.Lemmas.QuantumGroup.GTL.QuantumInteger
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnUnit
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The column with `N` cells before it is identified with the unit

* `Homfly.antisymmetriser_negligibleQuotient`: in the idempotent completion of the framed skein
  category the antisymmetriser on `N` strands cuts out an object of dimension `1`, which modulo
  negligible morphisms is invertible and transparent, with trivial twist.
-/

open CategoryTheory MonoidalCategory SkeinStructure

noncomputable section

namespace Homfly

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

/-- In the completion by idempotents of the skein category with `v = s⁻ᴺ` the circle is `[N]` and
the antisymmetriser on `N` strands cuts out an object of dimension `1` whose class modulo
negligible morphisms is invertible and transparent, with trivial twist. -/
theorem antisymmetriser_negligibleQuotient {N : ℕ} {x s : ℂˣ} (hN : 2 ≤ N)
    (hxs : x ^ N = s⁻¹) (hNl : N < orderOf (s ^ 2)) :
    let v : ℂˣ := (s ^ N)⁻¹
    let z : ℂ := (s : ℂ) - (↑s⁻¹ : ℂ)
    let d : ℂ := QuantumGroup.qInt s N
    let S := SkeinCategory ℂ x v z d
    let θS : 𝟭 (TensorCat.idempotentCompletion S) ≅ 𝟭 (TensorCat.idempotentCompletion S) :=
      TensorCat.karoubiTwist (SkeinCategory.twist x v z d)
    let o : S := SkeinCategory.obj x v z d [false]
    let g := antisymmetriser x s o N
    (↑v⁻¹ - (v : ℂ)) / z = d ∧ x ^ N = s⁻¹ ∧
      ∃ (hθ : TensorCat.IsTwist θS) (hg : g ≫ g = g),
        let X : TensorCat.idempotentCompletion S :=
          (⟨BraidRep.tensorPow o N, g, hg⟩ : Idempotents.Karoubi S)
        letI := TensorCat.twistPivotal θS hθ
        let I := TensorIdeal.negligible ℂ (TensorCat.idempotentCompletion S)
        let A := I.quotientMonoidalFunctor.1.obj X
        TensorCat.ribbonScalarDim ℂ θS X = 1 ∧
          TensorCat.IsInvertible A ∧
          (TensorIdeal.Quotient.natIsoId I θS).hom.app A = 𝟙 A ∧
          BraidedCategory.IsTransparent A := by
  intro v z d S θS o g
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hz : z ≠ 0 := fun h => by
    have h1 : s ^ 2 = 1 := Units.ext (by
      have hs : (s : ℂ) = (↑s⁻¹ : ℂ) := sub_eq_zero.1 h
      rw [Units.val_pow_eq_pow_val, pow_two, Units.val_one]
      nth_rw 2 [hs]
      exact Units.mul_inv s)
    rw [h1, orderOf_one] at hNl
    omega
  refine ⟨?_, hxs, (isRibbon_completedTwist ℂ N x s).1,
    SkeinStructure.NegligibleSkein.antisymmetriser_comp_self hNl, ?_⟩
  · rw [div_eq_iff hz]
    exact (by simp [v] : (↑v⁻¹ : ℂ) - v = _).trans (QuantumGroup.GTL.qInt_mul_sub s N).symm
  intro X
  let _ := TensorCat.twistPivotal θS (isRibbon_completedTwist ℂ N x s).1
  intro I A
  have hI : I = negligibleSkeinIdeal ℂ N x s :=
    TensorIdeal.negligible_eq_of_forall_mem_iff _ fun P Q f => forall_congr' fun u => by
      rw [(isRibbon_completedTwist ℂ N x s).ribbonTrace_eq_leftTrace_twistPivotal]
  have h := NegligibleSkein.antisymmetriserImage_object hN hc hNl
  simp only [antisymmetriserImage, idempotentImage] at h
  rw [dif_pos (NegligibleSkein.antisymmetriser_comp_self hNl)] at h
  obtain ⟨hinv, hdim, htw, htr⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc'⟩ := NegligibleSkein.exists_smul_id_unit (TensorCat.ribbonDim θS X).f
    have hd : TensorCat.ribbonDim θS X = c • 𝟙 _ := Idempotents.Karoubi.hom_ext _ _ hc'
    have hu : 𝟙 (𝟙_ (purifiedSkein ℂ N x s)) ≠ 0 := fun h0 => by
      refine one_ne_zero (α := ℂ) (hdim.symm.trans ?_)
      rw [TensorCat.ribbonScalarDim, ← Category.comp_id (TensorCat.ribbonDim _ _), h0,
        Limits.comp_zero, TensorCat.endScalar_zero]
    have hq := TensorCat.ribbonDim_map (negligibleSkeinIdeal ℂ N x s).quotientFunctor
      (θ := θS) (θ' := TensorIdeal.Quotient.natIsoId _ θS) (fun _ => rfl) X
    rw [hd, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Functor.Monoidal.ε_η] at hq
    have h1 : TensorCat.ribbonScalarDim ℂ (purifiedTwist ℂ N x s)
        ((negligibleSkeinIdeal ℂ N x s).quotientFunctor.obj X) = c :=
      (congrArg (TensorCat.endScalar ℂ (C := purifiedSkein ℂ N x s)) hq).trans
        (TensorCat.endScalar_smul_id (C := purifiedSkein ℂ N x s) ℂ hu c)
    have hc1 : c = 1 := h1.symm.trans hdim
    rw [TensorCat.ribbonScalarDim, hd, hc1]
    exact TensorCat.endScalar_smul_id ℂ (fun h0 => hu
      (((negligibleSkeinIdeal ℂ N x s).quotientFunctor.map_id _).symm.trans
        ((congrArg (negligibleSkeinIdeal ℂ N x s).quotientFunctor.map h0).trans
          (Functor.map_zero _ _ _)))) 1
  · clear_value I
    subst hI
    exact ⟨hinv, htw, htr⟩

end Homfly

end
