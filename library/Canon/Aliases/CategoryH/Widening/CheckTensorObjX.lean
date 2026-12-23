import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval

namespace Aliases.CategoryH

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- For cochain complexes `K₁`, `K₂` over `ℤ`, the degree `i` part of Mathlib's tensor product is
the coproduct of the objects `K₁^j ⊗ K₂^{i-j}`, `j : ℤ`, with the inclusions `ιTensorObj` as its
coprojections: `(K₁ ⊗ K₂)^i = ⊕_j K₁^j ⊗ K₂^{i-j}`.
Catalogue: qt-def-tensor-product-of-chain-complexes. -/
theorem tensorObj_X_iso {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (K₁ K₂ : HomologicalComplex C (ComplexShape.up ℤ))
    [K₁.HasTensor K₂] (i : ℤ) :
    Nonempty (IsColimit (Cofan.mk ((K₁.tensorObj K₂).X i)
      fun j : ℤ => K₁.ιTensorObj K₂ j (i - j) i (add_sub_cancel j i))) := by
  have hπ : ∀ {i₁ i₂ : ℤ}, ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⟨i₁, i₂⟩ = i → i₂ = i - i₁ := by
    intro i₁ i₂ h
    simp [ComplexShape.π] at h
    omega
  refine ⟨Cofan.IsColimit.mk _
    (fun t => HomologicalComplex.mapBifunctorDesc (fun i₁ i₂ h =>
      eqToHom (by rw [hπ h]; rfl) ≫ t.inj i₁)) (fun t j => ?_) (fun t m hm => ?_)⟩
  · exact (HomologicalComplex.ι_mapBifunctorDesc _ _ _ _).trans (by simp)
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ h
    obtain rfl := hπ h
    rw [HomologicalComplex.ι_mapBifunctorDesc, eqToHom_refl, Category.id_comp]
    exact hm i₁

/-- On the summand `K₁^j ⊗ K₂^k` of `(K₁ ⊗ K₂)^{j+k}`, the differential of Mathlib's tensor
product of cochain complexes is `d(m ⊗ n) = dm ⊗ n + (-1)^j m ⊗ dn`.
Catalogue: qt-def-tensor-product-of-chain-complexes. -/
theorem tensorObj_d_ι {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M N : HomologicalComplex C (ComplexShape.up ℤ))
    [M.HasTensor N] (j k i : ℤ) (h : j + k = i) (h₁ : (j + 1) + k = i + 1)
    (h₂ : j + (k + 1) = i + 1) :
    M.ιTensorObj N j k i h ≫ (M.tensorObj N).d i (i + 1) =
      (M.d j (j + 1) ▷ N.X k) ≫ M.ιTensorObj N (j + 1) k (i + 1) h₁ +
      j.negOnePow • (M.X j ◁ N.d k (k + 1)) ≫ M.ιTensorObj N j (k + 1) (i + 1) h₂ := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq M N _ _ (i₁' := j + 1) rfl k (i + 1) h₁,
    HomologicalComplex.mapBifunctor.d₂_eq M N _ _ j (i₂' := k + 1) rfl (i + 1) h₂]
  congr 1
  exact one_smul _ _

/-- If `K₁` vanishes in degrees below `a₁` and `K₂` in degrees below `a₂`, in a preadditive
monoidal category with finite coproducts, then the tensor product `K₁ ⊗ K₂` exists: in each degree
`i` only the finitely many summands `K₁^p ⊗ K₂^q` with `a₁ ≤ p`, `a₂ ≤ q`, `p + q = i` are
nonzero. Bounded complexes are a special case.
Catalogue: qt-def-tensor-product-of-chain-complexes. -/
theorem hasTensor_of_bounded_below {C : Type*} [Category C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteCoproducts C]
    (K₁ K₂ : HomologicalComplex C (ComplexShape.up ℤ)) (a₁ a₂ : ℤ)
    (h₁ : ∀ p < a₁, IsZero (K₁.X p)) (h₂ : ∀ q < a₂, IsZero (K₂.X q)) :
    K₁.HasTensor K₂ := by
  have key : ∀ {β : Type} (f : β → C) (S : Set β), S.Finite → (∀ b ∉ S, IsZero (f b)) →
      HasCoproduct f := by
    intro β f S hS hz
    classical
    have : Finite S := hS.to_subtype
    exact HasColimit.mk ⟨_, Cofan.IsColimit.mk
      (Cofan.mk (∐ fun s : S => f s) fun b =>
        if h : b ∈ S then Sigma.ι (fun s : S => f s) ⟨b, h⟩ else 0)
      (fun t => Sigma.desc (f := fun s : S => f s) fun s => t.inj s.1)
      (fun t b => by
        by_cases h : b ∈ S
        · simp [h]
        · exact (hz b h).eq_of_src _ _)
      (fun t m hm => by
        refine Sigma.hom_ext (f := fun s : S => f s) _ _ fun s => ?_
        rw [Sigma.ι_desc, ← hm s.1]
        simp [s.2])⟩
  have zl : ∀ (X Y : C), IsZero X → IsZero (X ⊗ Y) := by
    intro X Y hX
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
      MonoidalPreadditive.zero_whiskerRight]
  have zr : ∀ (X Y : C), IsZero Y → IsZero (X ⊗ Y) := by
    intro X Y hY
    rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  intro i
  refine key _ {x | a₁ ≤ x.1.1 ∧ a₂ ≤ x.1.2} ?_ ?_
  · refine Set.Finite.of_finite_image (f := fun x => x.1.1) ?_ ?_
    · refine (Set.finite_Icc a₁ (i - a₂)).subset ?_
      rintro _ ⟨⟨⟨p, q⟩, hpq⟩, ⟨hp, hq⟩, rfl⟩
      simp [ComplexShape.π] at hpq
      rw [Set.mem_Icc]
      dsimp only at hp hq ⊢
      exact ⟨hp, by omega⟩
    · rintro ⟨⟨p, q⟩, hpq⟩ _ ⟨⟨p', q'⟩, hpq'⟩ _ h
      simp [ComplexShape.π] at hpq hpq' h
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
  · rintro ⟨⟨p, q⟩, hpq⟩ hS
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hS
    rcases hS with hp | hq
    · exact zl _ _ (h₁ p hp)
    · exact zr _ _ (h₂ q hq)

/-- On the `ℤ`-module `ZMod 4`, any two consecutive maps, each either `0` or multiplication
by `2`, compose to zero, since `2 · 2 = 4 = 0` in `ZMod 4`. -/
theorem zmod4_d_comp_d (i j k : ℤ) :
    (if i + 1 = j then (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) else 0) ≫
      (if j + 1 = k then (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) else 0) = 0 := by
  split_ifs
  · ext x
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul]
    change ((2 : ℤ) * 2) • x = 0
    rw [zsmul_eq_mul, show (((2 : ℤ) * 2 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
  all_goals simp

/-- A concrete value of the differential. `K` is the cochain complex of `ℤ`-modules with
`ZMod 4` in every degree and differential multiplication by `2` (nonzero; its square is
`4 = 0`). In `K ⊗ K`, the element `a ⊗ b` of the summand `K^1 ⊗ K^0` has differential
`2a ⊗ b - a ⊗ 2b`, the first term in the summand `K^2 ⊗ K^0`, the second in `K^1 ⊗ K^1`; the
minus sign is `(-1)^1`.
Catalogue: qt-def-tensor-product-of-chain-complexes. -/
theorem tensorObj_d_zmod4 (a b : ZMod 4) :
    let K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      { X := fun _ => ModuleCat.of ℤ (ZMod 4)
        d := fun i j => if i + 1 = j then (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) else 0
        shape := fun _ _ h => if_neg h
        d_comp_d' := fun i j k _ _ => zmod4_d_comp_d i j k }
    (K.ιTensorObj K 1 0 1 rfl ≫ (K.tensorObj K).d 1 2) (a ⊗ₜ b) =
      K.ιTensorObj K 2 0 2 rfl (((2 : ℤ) • a) ⊗ₜ b) -
        K.ιTensorObj K 1 1 2 rfl (a ⊗ₜ ((2 : ℤ) • b)) := by
  intro K
  have e := tensorObj_d_ι K K 1 0 1 rfl rfl rfl
  change (K.ιTensorObj K 1 0 1 rfl ≫ (K.tensorObj K).d 1 (1 + 1)) (a ⊗ₜ b) = _
  rw [e]
  simp [K, Int.negOnePow_one, Units.smul_def, sub_eq_add_neg,
    ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft]
  congr 2
  · erw [LinearMap.rTensor_tmul]
    simp only [two_mul]
    rfl
  · erw [LinearMap.lTensor_tmul]
    simp only [two_mul]
    rfl

end Aliases.CategoryH
