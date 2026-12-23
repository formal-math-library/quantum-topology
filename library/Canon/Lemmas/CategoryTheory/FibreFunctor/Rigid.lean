import Canon.Lemmas.CategoryTheory.FibreFunctor.ExteriorObjects
import Canon.Lemmas.CategoryTheory.Monoidal.Zigzag
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rigidity from a fibre functor

An abelian symmetric monoidal category with a faithful, right exact, braided additive functor to
finite-dimensional vector spaces over a field of characteristic zero is rigid as soon as every
object with one-dimensional image has an inverse for the tensor product (the criterion of Deligne
and Milne for a Tannakian category). The dual of an object with `n`-dimensional image is its
`(n-1)`st exterior power tensored with the inverse of the `n`th.

* `nonempty_exactPairing_of_nondegenerate`: a pairing with a copairing is exact if one zigzag is
  the identity and the pairing is non-degenerate after applying the functor.
* `exists_exactPairing`, `nonempty_rightRigidCategory`: the criterion.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided] [F.Faithful]

/-- A pairing and a copairing form an exact pairing if the zigzag on `X` is the identity after
applying the faithful functor `F` and the pairing is non-degenerate there. -/
theorem nonempty_exactPairing_of_nondegenerate {X Y : C} (ev : Y ⊗ X ⟶ 𝟙_ C)
    (coev : 𝟙_ C ⟶ X ⊗ Y) (hX : ∀ v, (F.map (zigzagTwo ev coev)).hom v = v)
    (hY : ∀ y, (∀ v, (F.map ev).hom (tensorImage F Y X y v) = 0) → y = 0) :
    Nonempty (ExactPairing X Y) := by
  have h₂ : zigzagTwo ev coev = 𝟙 X := by
    refine F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    rw [hX, F.map_id]
    rfl
  have h₁ : zigzagOne ev coev = 𝟙 Y := by
    refine F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
    rw [F.map_id]
    refine sub_eq_zero.1 (hY _ fun v => ?_)
    have h := whiskerLeft_zigzagTwo_comp ev coev
    rw [h₂, whiskerLeft_id, Category.id_comp] at h
    rw [map_sub, LinearMap.sub_apply, map_sub, ← map_whiskerRight_tensorImage,
      ← LinearMap.comp_apply (F.map ev).hom, ← ModuleCat.hom_comp, ← F.map_comp, ← h]
    exact sub_self _
  exact ⟨{
    coevaluation' := coev
    evaluation' := ev
    coevaluation_evaluation' := by
      rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
      simpa [zigzagOne] using h₁
    evaluation_coevaluation' := by
      rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
      simpa [zigzagTwo] using h₂ }⟩

/-- The dual built from the top two exterior powers: if `Q` becomes the top power and has the
inverse `L`, then `P ⊗ L` is dual to `X`. -/
theorem nonempty_exactPairing_of_exteriorStage [Abelian C] [F.Additive] {X : C} {I : Type*}
    [Fintype I] {e : Module.Basis I k (F.obj X)} {j : ℕ} {P Q L : C} {m : P ⊗ X ⟶ Q}
    {d : Q ⟶ P ⊗ X} {a : F.obj P →ₗ[k] ExteriorAlgebra k (F.obj X)}
    {b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)} (h : IsExteriorStage F e j P Q m d a b)
    (hI : Fintype.card I = j + 1) (inv : Q ⊗ L ≅ 𝟙_ C) (ω : F.obj Q) (l : F.obj L)
    (hω : ∀ q, ∃ c : k, c • ω = q) (hl : ∀ l', ∃ c : k, c • l = l')
    (hinv : (F.map inv.hom).hom (tensorImage F Q L ω l) = unitVector F) :
    Nonempty (ExactPairing X (P ⊗ L)) := by
  have : Module.Finite k (F.obj X) := Module.Finite.of_basis e
  have htop : ∀ (q : F.obj Q) (v : F.obj X), b q * ExteriorAlgebra.ι k v = 0 := by
    intro q v
    have hq : b q ∈ ⋀[k]^(j + 1) (F.obj X) := h.range_right ▸ LinearMap.mem_range_self b q
    have hmem : b q * ExteriorAlgebra.ι k v ∈ ⋀[k]^(j + 1 + 1) (F.obj X) := by
      rw [ExteriorAlgebra.exteriorPower, pow_succ]
      exact Submodule.mul_mem_mul hq (LinearMap.mem_range_self _ v)
    have hzero : Module.finrank k (⋀[k]^(j + 1 + 1) (F.obj X)) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis e, hI]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    exact (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 hzero) _ hmem
  have hmul : mulNext F b = 0 := linearMap_ext_tensorImage F fun q v =>
    (mulNext_tensorImage b q v).trans (htop q v)
  have hb : Function.Injective (b.rTensor (F.obj X)) :=
    Module.Flat.rTensor_preserves_injective_linearMap b h.injective_right
  have hswap : d ▷ X ≫ swapLast P X ≫ m ▷ X = 𝟙 (Q ⊗ X) := by
    refine (sub_eq_zero.1 (F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun z => ?_)))).symm
    refine tensorSplit_injective F Q X (hb ?_)
    rw [h.map_sub_swap, hmul, LinearMap.zero_apply, map_zero, Functor.map_zero]
    simp
  let φ : F.obj Q →ₗ[k] k :=
    (η F).hom ∘ₗ (F.map inv.hom).hom ∘ₗ (tensorImage F Q L).flip l
  let ev : (P ⊗ L) ⊗ X ⟶ 𝟙_ C :=
    (α_ P L X).hom ≫ P ◁ (β_ L X).hom ≫ (α_ P X L).inv ≫ m ▷ L ≫ inv.hom
  let coev : 𝟙_ C ⟶ X ⊗ (P ⊗ L) :=
    inv.inv ≫ d ▷ L ≫ (β_ P X).hom ▷ L ≫ (α_ X P L).hom
  have hev : ∀ p v, (F.map ev).hom (tensorImage F _ X (tensorImage F P L p l) v) =
      φ ((F.map m).hom (tensorImage F P X p v)) • unitVector F := by
    intro p v
    simp only [ev, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      map_associator_tensorImage, map_whiskerLeft_tensorImage, map_braiding_tensorImage,
      map_associator_inv_tensorImage, map_whiskerRight_tensorImage]
    exact eq_smul_unitVector F _
  refine nonempty_exactPairing_of_nondegenerate F ev coev (fun v => ?_) fun y hy => ?_
  · have hunit : (F.map inv.inv).hom (unitVector F) = tensorImage F Q L ω l := by
      rw [← hinv, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Iso.hom_inv_id,
        F.map_id]
      rfl
    let ψ : F.obj (Q ⊗ X) →ₗ[k] F.obj X :=
      (TensorProduct.lid k (F.obj X)).toLinearMap ∘ₗ φ.rTensor (F.obj X) ∘ₗ tensorSplit F Q X
    have hψ : ∀ q u, ψ (tensorImage F Q X q u) = φ q • u := by
      intro q u
      simp only [ψ, LinearMap.comp_apply, tensorSplit_tensorImage, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    have key : (F.map ((β_ P X).hom ▷ L ▷ X ≫ (α_ X P L).hom ▷ X ≫ (α_ X (P ⊗ L) X).hom ≫
        X ◁ ev ≫ (ρ_ X).hom)).hom ∘ₗ (tensorImage F _ X).flip v ∘ₗ
          (tensorImage F (P ⊗ X) L).flip l =
        ψ ∘ₗ (F.map (swapLast P X ≫ m ▷ X)).hom ∘ₗ (tensorImage F (P ⊗ X) X).flip v := by
      refine linearMap_ext_tensorImage F fun p u => ?_
      simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearMap.flip_apply, map_whiskerRight_tensorImage, map_braiding_tensorImage,
        map_associator_tensorImage, map_whiskerLeft_tensorImage, hev, map_swapLast_tensorImage,
        hψ, map_smul, map_rightUnitor_tensorImage]
    have h₁ := LinearMap.congr_fun key ((F.map d).hom ω)
    have h₂ : (F.map (swapLast P X ≫ m ▷ X)).hom
        (tensorImage F (P ⊗ X) X ((F.map d).hom ω) v) = tensorImage F Q X ω v := by
      rw [← map_whiskerRight_tensorImage, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← F.map_comp, hswap, F.map_id]
      rfl
    simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h₁
    rw [h₂, hψ] at h₁
    have hφ : φ ω = 1 := by
      simp only [φ, LinearMap.comp_apply, LinearMap.flip_apply, hinv]
      exact η_unitVector F
    rw [hφ, one_smul] at h₁
    simp only [zigzagTwo, coev, comp_whiskerRight, Category.assoc, Functor.map_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, map_leftUnitor_inv, map_whiskerRight_tensorImage,
      hunit] at h₁ ⊢
    exact h₁
  · have hy' : ∃ p, y = tensorImage F P L p l := by
      suffices h' : ∀ z, z ∈ LinearMap.range ((tensorImage F P L).flip l) from
        (h' y).imp fun p hp => hp.symm
      intro z
      have h' : (LinearMap.range ((tensorImage F P L).flip l)).mkQ = 0 := by
        refine linearMap_ext_tensorImage F fun p l' => ?_
        obtain ⟨c, rfl⟩ := hl l'
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c • p, by
          rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, map_smul]⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h' z)
    obtain ⟨p, rfl⟩ := hy'
    have hp : a p = 0 := by
      have hp' : ∀ v, a p * ExteriorAlgebra.ι k v = 0 := by
        intro v
        obtain ⟨c, hc⟩ := hω ((F.map m).hom (tensorImage F P X p v))
        have h₀ := congrArg (η F).hom (hy v)
        rw [hev, ← hc, map_smul, map_smul, η_unitVector] at h₀
        have hφ : φ ω = 1 := by
          simp only [φ, LinearMap.comp_apply, LinearMap.flip_apply, hinv]
          exact η_unitVector F
        rw [hφ] at h₀
        simp only [smul_eq_mul, mul_one, map_zero] at h₀
        rw [← h.map_mul, ← hc, h₀, zero_smul, map_zero]
      have h' := ExteriorAlgebra.card_sub_smul_eq_zero e
        (h.range_left ▸ LinearMap.mem_range_self a p) hp'
      rwa [hI, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_smul] at h'
    rw [show p = 0 from h.injective_left (hp.trans (map_zero a).symm), map_zero,
      LinearMap.zero_apply]

variable [CharZero k] [Abelian C] [F.Additive] [PreservesFiniteColimits F]
  [∀ X, Module.Finite k (F.obj X)]

/-- Every object has a dual, if the objects with one-dimensional image are invertible. -/
theorem exists_exactPairing
    (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))
    (X : C) : ∃ Y : C, Nonempty (ExactPairing X Y) := by
  rcases Nat.eq_zero_or_eq_succ_pred (Module.finrank k (F.obj X)) with hn | hn
  · have : Subsingleton (F.obj X) := Module.finrank_zero_iff.1 hn
    exact ⟨X, nonempty_exactPairing_of_nondegenerate F 0 0 (fun v => Subsingleton.elim _ _)
      fun y _ => Subsingleton.elim _ _⟩
  · set j := (Module.finrank k (F.obj X)).pred
    obtain ⟨P, Q, m, d, a, b, h⟩ :=
      exists_exteriorStage F (Module.finBasis k (F.obj X)) j
    have hQ : Module.finrank k (F.obj Q) = 1 := by
      rw [(LinearEquiv.ofInjective b h.injective_right).finrank_eq, h.range_right,
        exteriorPower.finrank_eq, hn, Nat.choose_self]
    obtain ⟨L, ⟨inv⟩⟩ := hline Q hQ
    have heL : Module.finrank k (F.obj L) = 1 := by
      have h₁ := ((Functor.Monoidal.μIso F Q L) ≪≫ F.mapIso inv ≪≫
        (Functor.Monoidal.εIso F).symm).toLinearEquiv.finrank_eq
      change Module.finrank k (F.obj Q ⊗[k] F.obj L) = Module.finrank k k at h₁
      rwa [Module.finrank_tensorProduct, hQ, one_mul, Module.finrank_self] at h₁
    obtain ⟨ω, -, hω⟩ := finrank_eq_one_iff'.1 hQ
    obtain ⟨l, -, hl⟩ := finrank_eq_one_iff'.1 heL
    set c : k := (η F).hom ((F.map inv.hom).hom (tensorImage F Q L ω l))
    have hc : c ≠ 0 := by
      intro hc
      have h₀ : (F.map inv.hom).hom = 0 := by
        refine linearMap_ext_tensorImage F fun q l' => ?_
        obtain ⟨s, rfl⟩ := hω q
        obtain ⟨t, rfl⟩ := hl l'
        simp only [map_smul, LinearMap.smul_apply]
        rw [eq_smul_unitVector F ((F.map inv.hom).hom _)]
        change t • s • c • unitVector F = _
        simp [hc]
      have h₁ : unitVector F = 0 := by
        rw [show unitVector F = (F.map inv.hom).hom ((F.map inv.inv).hom (unitVector F)) by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Iso.inv_hom_id, F.map_id]
          rfl, h₀, LinearMap.zero_apply]
      exact one_ne_zero ((η_unitVector F).symm.trans ((congrArg (η F).hom h₁).trans (map_zero _)))
    refine ⟨P ⊗ L, nonempty_exactPairing_of_exteriorStage F h
      (by rw [Fintype.card_fin, hn]) inv ω (c⁻¹ • l) hω (fun l' => ?_) ?_⟩
    · obtain ⟨t, rfl⟩ := hl l'
      exact ⟨t * c, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    · rw [map_smul, map_smul, eq_smul_unitVector F ((F.map inv.hom).hom _)]
      change c⁻¹ • c • unitVector F = _
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The criterion of Deligne and Milne: with a fibre functor and invertible lines, the category
is rigid. -/
theorem nonempty_rightRigidCategory
    (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    Nonempty (RightRigidCategory C) := by
  choose Y hY using fun X => exists_exactPairing F hline X
  exact ⟨{ rightDual := fun X => { rightDual := Y X, exact := (hY X).some } }⟩

end CategoryTheory.FibreFunctor
