/-
Simplicity of the unit of the Drinfeld centre passes along equivalences that keep tensor products.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Central idempotents of the unit

An endomorphism of the unit is central when whiskering it on either side of an object gives, up
to unitors, the same endomorphism. An idempotent is central exactly when the crossed terms
`U ⊗ X ⊗ V` and `V ⊗ X ⊗ U` of the two summands of the unit it cuts are zero, and this is seen by
any equivalence that keeps the unit and tensor products up to isomorphism, natural or not. So
simplicity of the unit of the centre passes along such an equivalence.

* `HigherFusion.simple_unit_drinfeldCenter_of_functor`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- An endomorphism of the unit acting on an object from the left. -/
abbrev leftScalar (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (λ_ X).inv ≫ e ▷ X ≫ (λ_ X).hom

/-- An endomorphism of the unit acting on an object from the right. -/
abbrev rightScalar (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom

/-- Left and right scalars in a crossed term. -/
@[reassoc]
theorem leftScalar_comp_rightScalar (e e' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    leftScalar e X ≫ rightScalar e' X =
      (ρ_ X).inv ≫ (λ_ _).inv ≫ (e ⊗ₘ (X ◁ e')) ≫ (λ_ _).hom ≫ (ρ_ X).hom := by
  simp only [tensorHom_def, leftScalar, rightScalar, Category.assoc]
  rw [← cancel_epi (ρ_ X).hom]
  simp only [Iso.hom_inv_id_assoc]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C]

theorem leftScalar_add (e e' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    leftScalar (e + e') X = leftScalar e X + leftScalar e' X := by
  simp [leftScalar]

theorem rightScalar_add (e e' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    rightScalar (e + e') X = rightScalar e X + rightScalar e' X := by
  simp [rightScalar]

omit [MonoidalPreadditive C] in
/-- The crossed term of two split idempotents is zero when the product of their scalars is. -/
theorem isZero_crossed_iff {U V : C} (i : U ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ U) (hU : i ≫ p = 𝟙 U)
    (j : V ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ V) (hV : j ≫ q = 𝟙 V) (X : C) :
    IsZero (U ⊗ (X ⊗ V)) ↔ leftScalar (p ≫ i) X ≫ rightScalar (q ≫ j) X = 0 := by
  have e : (p ≫ i) ⊗ₘ (X ◁ (q ≫ j)) = (p ⊗ₘ (X ◁ q)) ≫ (i ⊗ₘ (X ◁ j)) := by
    simp
  have e' : (i ⊗ₘ (X ◁ j)) ≫ (p ⊗ₘ (X ◁ q)) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, ← whiskerLeft_comp, hU, hV]
    simp
  rw [leftScalar_comp_rightScalar, e]
  constructor
  · intro h
    simp [h.eq_of_tgt (p ⊗ₘ (X ◁ q)) 0]
  · intro h
    rw [IsZero.iff_id_eq_zero, ← e']
    have h' : (p ⊗ₘ (X ◁ q)) ≫ (i ⊗ₘ (X ◁ j)) = 0 := by
      simpa using congrArg (fun t => (λ_ _).hom ≫ (ρ_ X).hom ≫ t ≫ (ρ_ X).inv ≫ (λ_ _).inv) h
    calc (i ⊗ₘ (X ◁ j)) ≫ (p ⊗ₘ (X ◁ q))
        = (i ⊗ₘ (X ◁ j)) ≫ ((p ⊗ₘ (X ◁ q)) ≫ (i ⊗ₘ (X ◁ j))) ≫ (p ⊗ₘ (X ◁ q)) := by
          simp only [Category.assoc]
          rw [reassoc_of% e', e']
      _ = 0 := by simp [h']

omit [Preadditive C] [MonoidalPreadditive C] in
/-- An endomorphism of the unit of the centre is central. -/
theorem leftScalar_eq_rightScalar (ε : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C)) (X : C) :
    leftScalar ((DrinfeldCenter.forget C).map ε) X =
      rightScalar ((DrinfeldCenter.forget C).map ε) X := by
  have h := DrinfeldCenter.halfBraiding_comm ε X
  rw [DrinfeldCenter.halfBraiding_unit] at h
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  simpa [leftScalar, rightScalar] using congrArg (fun t => (λ_ X).inv ≫ t ≫ (ρ_ X).hom) h

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A central endomorphism of the unit is one of the centre. -/
theorem exists_forget_map_eq (e : 𝟙_ C ⟶ 𝟙_ C) (h : ∀ X, leftScalar e X = rightScalar e X) :
    ∃ ε : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C),
      (DrinfeldCenter.forget C).map ε = e := by
  refine ⟨DrinfeldCenter.homMk e fun X => ?_, rfl⟩
  rw [DrinfeldCenter.halfBraiding_unit]
  simp only [Iso.trans_hom, Iso.symm_hom]
  simpa [leftScalar, rightScalar] using
    congrArg (fun t => (λ_ X).hom ≫ t ≫ (ρ_ X).inv) (h X)

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [IsIdempotentComplete D]

/-- **Simplicity of the unit of the centre passes along an equivalence that keeps the unit and
tensor products up to isomorphism.** -/
theorem simple_unit_drinfeldCenter_of_functor (F : C ⥤ D) [F.Full] [F.Faithful] [F.EssSurj]
    [F.Additive] (h₁ : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (hm : ∀ X Y, Nonempty (F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y))
    [HasKernels (DrinfeldCenter C)] [Simple (𝟙_ (DrinfeldCenter C))]
    (hs : ∀ {Y : DrinfeldCenter D} (f : Y ⟶ 𝟙_ (DrinfeldCenter D)), Mono f → IsSplitMono f) :
    Simple (𝟙_ (DrinfeldCenter D)) := by
  have key : ∀ ε : 𝟙_ (DrinfeldCenter D) ⟶ 𝟙_ (DrinfeldCenter D), ε ≫ ε = ε → ε = 0 ∨ ε = 𝟙 _ := by
    intro ε hε
    let e : 𝟙_ D ⟶ 𝟙_ D := (DrinfeldCenter.forget D).map ε
    have he : e ≫ e = e :=
      ((DrinfeldCenter.forget D).map_comp ε ε).symm.trans (congrArg _ hε)
    obtain ⟨U, i, p, hU, hp⟩ := IsIdempotentComplete.idempotents_split _ e he
    obtain ⟨V, j, q, hV, hq⟩ := IsIdempotentComplete.idempotents_split _ (𝟙 _ - e)
      (by simp [Preadditive.comp_sub, Preadditive.sub_comp, he])
    have hc : ∀ X, leftScalar e X = rightScalar e X := leftScalar_eq_rightScalar ε
    have z₁ : ∀ X, IsZero (U ⊗ (X ⊗ V)) := fun X => (isZero_crossed_iff i p hU j q hV X).2 (by
      rw [hp, hq, hc X]
      simp only [rightScalar, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← whiskerLeft_comp_assoc, Preadditive.comp_sub, Category.comp_id, he, sub_self]
      simp)
    have z₂ : ∀ X, IsZero (V ⊗ (X ⊗ U)) := fun X => (isZero_crossed_iff j q hV i p hU X).2 (by
      rw [hp, hq, ← hc X]
      simp only [leftScalar, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, Preadditive.sub_comp, Category.id_comp, he, sub_self]
      simp)
    let u := F.objPreimage U
    let w := F.objObjPreimageIso U
    let v := F.objPreimage V
    let w' := F.objObjPreimageIso V
    let i₀ : u ⟶ 𝟙_ C := F.preimage (w.hom ≫ i ≫ h₁.inv)
    let p₀ : 𝟙_ C ⟶ u := F.preimage (h₁.hom ≫ p ≫ w.inv)
    let j₀ : v ⟶ 𝟙_ C := F.preimage (w'.hom ≫ j ≫ h₁.inv)
    let q₀ : 𝟙_ C ⟶ v := F.preimage (h₁.hom ≫ q ≫ w'.inv)
    have hu : i₀ ≫ p₀ = 𝟙 u := F.map_injective (by simp [i₀, p₀, reassoc_of% hU])
    have hv : j₀ ≫ q₀ = 𝟙 v := F.map_injective (by simp [j₀, q₀, reassoc_of% hV])
    have hsum : p₀ ≫ i₀ + q₀ ≫ j₀ = 𝟙 _ := F.map_injective (by
      simp [i₀, p₀, j₀, q₀, reassoc_of% hp, reassoc_of% hq])
    have cross : ∀ {a b : C} {A B : D}, (F.obj a ≅ A) → (F.obj b ≅ B) →
        (∀ X, IsZero (A ⊗ (X ⊗ B))) → ∀ X, IsZero (a ⊗ (X ⊗ b)) := by
      intro a b A B α β h X
      obtain ⟨t⟩ := hm a (X ⊗ b)
      obtain ⟨t'⟩ := hm X b
      exact IsZero.of_full_of_faithful_of_isZero F _ ((h (F.obj X)).of_iso
        (t ≪≫ (α ⊗ᵢ (t' ≪≫ whiskerLeftIso _ β))))
    have hc₀ : ∀ X, leftScalar (p₀ ≫ i₀) X = rightScalar (p₀ ≫ i₀) X := fun X => by
      have c₁ := (isZero_crossed_iff i₀ p₀ hu j₀ q₀ hv X).1 (cross w w' z₁ X)
      have c₂ := (isZero_crossed_iff j₀ q₀ hv i₀ p₀ hu X).1 (cross w' w z₂ X)
      have r : rightScalar (p₀ ≫ i₀) X + rightScalar (q₀ ≫ j₀) X = 𝟙 X := by
        rw [← rightScalar_add, hsum]; simp [rightScalar]
      have l : leftScalar (p₀ ≫ i₀) X + leftScalar (q₀ ≫ j₀) X = 𝟙 X := by
        rw [← leftScalar_add, hsum]; simp [leftScalar]
      calc leftScalar (p₀ ≫ i₀) X
          = leftScalar (p₀ ≫ i₀) X ≫ (rightScalar (p₀ ≫ i₀) X + rightScalar (q₀ ≫ j₀) X) := by
            rw [r, Category.comp_id]
        _ = leftScalar (p₀ ≫ i₀) X ≫ rightScalar (p₀ ≫ i₀) X +
              leftScalar (q₀ ≫ j₀) X ≫ rightScalar (p₀ ≫ i₀) X := by
            rw [Preadditive.comp_add, c₁, c₂]
        _ = rightScalar (p₀ ≫ i₀) X := by
            rw [← Preadditive.add_comp, l, Category.id_comp]
    obtain ⟨β, hβ⟩ := exists_forget_map_eq _ hc₀
    have hββ : β ≫ β = β := DrinfeldCenter.hom_ext (by
      have h' : (p₀ ≫ i₀) ≫ p₀ ≫ i₀ = p₀ ≫ i₀ := by simp [reassoc_of% hu]
      rw [Functor.map_comp, hβ]
      exact h')
    have hFβ : F.map ((DrinfeldCenter.forget C).map β) = h₁.hom ≫ e ≫ h₁.inv := by
      rw [hβ]; simp [i₀, p₀, reassoc_of% hp]
    rcases eq_or_ne β 0 with h | h
    · refine Or.inl (DrinfeldCenter.hom_ext ?_)
      rw [h, DrinfeldCenter.forget_map_zero, F.map_zero] at hFβ
      change e = (0 : 𝟙_ D ⟶ 𝟙_ D)
      exact (cancel_epi h₁.hom).1 ((cancel_mono h₁.inv).1
        (((Category.assoc _ _ _).trans hFβ.symm).trans (by simp; rfl)))
    · have := isIso_of_hom_simple h
      have hβ1 : β = 𝟙 _ := (cancel_epi β).1 (hββ.trans (Category.comp_id β).symm)
      refine Or.inr (DrinfeldCenter.hom_ext ?_)
      rw [hβ1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hFβ
      exact (cancel_epi h₁.hom).1 ((cancel_mono h₁.inv).1
        (((Category.assoc _ _ _).trans hFβ.symm).trans (by simp))) 
  refine ⟨fun {Y} f hf => ⟨fun hi h0 => ?_, fun h0 => ?_⟩⟩
  · have h1 : 𝟙 (𝟙_ (DrinfeldCenter D)) = 0 :=
      (IsIso.inv_hom_id f).symm.trans ((congrArg (_ ≫ ·) h0).trans comp_zero)
    have h2 := congrArg (DrinfeldCenter.forget D).map h1
    rw [DrinfeldCenter.forget_map_zero, CategoryTheory.Functor.map_id] at h2
    refine Simple.not_isZero (𝟙_ (DrinfeldCenter C)) ((IsZero.iff_id_eq_zero _).2
      (DrinfeldCenter.hom_ext ?_))
    rw [CategoryTheory.Functor.map_id, DrinfeldCenter.forget_map_zero]
    refine (IsZero.iff_id_eq_zero _).1
      (IsZero.of_full_of_faithful_of_isZero F _ ((IsZero.iff_id_eq_zero _).2 ?_))
    exact h₁.hom_inv_id.symm.trans ((congrArg (· ≫ h₁.inv) ((Category.comp_id _).symm.trans
      ((congrArg (h₁.hom ≫ ·) h2).trans comp_zero))).trans zero_comp)
  · have := hs f hf
    rcases key (retraction f ≫ f) (by simp) with h | h
    · exact absurd (by rw [← Category.id_comp f, ← IsSplitMono.id f, Category.assoc, h, comp_zero])
        h0
    · exact ⟨retraction f, IsSplitMono.id f, h⟩

end HigherFusion

end
