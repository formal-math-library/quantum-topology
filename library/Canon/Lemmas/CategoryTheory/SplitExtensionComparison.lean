import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Natural transformations invertible on a detecting family

A natural transformation between fully faithful functors is invertible as soon as it is so on a
family whose images under the source functor detect invertibility.  So a map of pointwise split
extensions of one functor by fully faithful ones, compatible with the projections, is invertible
as soon as, for each member, the maps to objects at which it is so tell the invertible maps between
its two values, as the fibres at all points tell an invertible function.  This
compares comonads of rank two: their degree one parts
are shifts, and a natural endomorphism of a shift is known from its values on generators, with no
hypothesis of linearity or cocontinuity.

## Main results

* `CategoryTheory.NatTrans.isIso_of_detecting`
* `CategoryTheory.NatTrans.isIso_of_split_detecting`
-/

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {F G : A ⥤ B}

/-- A natural transformation of fully faithful functors is invertible if it is so at a family
whose images detect invertibility. -/
theorem isIso_of_detecting [F.Full] [G.Full] [G.Faithful] (θ : F ⟶ G) {J : Type w} (s : J → A)
    (hdet : ∀ ⦃X Y : B⦄ (f : X ⟶ Y),
      (∀ j, Function.Bijective fun a : F.obj (s j) ⟶ X => a ≫ f) → IsIso f)
    (hs : ∀ j, IsIso (θ.app (s j))) : IsIso θ := by
  have (x : A) : IsIso (θ.app x) := by
    refine hdet _ fun j => ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨a, rfl⟩ := F.map_surjective a
      obtain ⟨b, rfl⟩ := F.map_surjective b
      have := hs j
      simp only [θ.naturality, cancel_epi] at h
      rw [G.map_injective h]
    · have := hs j
      obtain ⟨c, hc⟩ := G.map_surjective (inv (θ.app (s j)) ≫ b)
      exact ⟨F.map c, by simp [θ.naturality, hc]⟩
  exact NatIso.isIso_of_isIso_app θ

open Limits

variable [Preadditive B] {N N' T T' Q : A ⥤ B} {ι : N ⟶ T} {ε : T ⟶ Q} {ι' : N' ⟶ T'}
  {ε' : T' ⟶ Q}

/-- **Maps of split extensions.**  Let `T` and `T'` be pointwise split extensions of `Q` by
fully faithful functors `N` and `N'`, and let `s` be a family whose images under `N` detect
invertibility.  A map `T ⟶ T'` over `Q` is invertible if a map between the two images of a member
is invertible as soon as it stays nonzero along every nonzero map to an object at which it is so. -/
theorem isIso_of_split_detecting [N.Full] [N'.Full] [N'.Faithful]
    (w : ∀ x, ι.app x ≫ ε.app x = 0) (w' : ∀ x, ι'.app x ≫ ε'.app x = 0)
    (hT : ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting)
    (hT' : ∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting)
    (m : T ⟶ T') (hm : m ≫ ε' = ε) {J : Type w} (s : J → A)
    (hdet : ∀ ⦃X Y : B⦄ (f : X ⟶ Y),
      (∀ j, Function.Bijective fun a : N.obj (s j) ⟶ X => a ≫ f) → IsIso f)
    (hs : ∀ (j : J) (a : N.obj (s j) ⟶ N'.obj (s j)),
      (∀ (y : A) (φ : s j ⟶ y), IsIso (m.app y) → N.map φ ≠ 0 → a ≫ N'.map φ ≠ 0) → IsIso a) :
    IsIso m := by
  let S x := (hT x).some
  let S' x := (hT' x).some
  have hmε (x : A) : m.app x ≫ ε'.app x = ε.app x := congr_app hm x
  have hι (x : A) : ι.app x ≫ (S x).r = 𝟙 _ := (S x).f_r
  have hι' (x : A) : ι'.app x ≫ (S' x).r = 𝟙 _ := (S' x).f_r
  -- the part of degree one
  have hθ (x : A) : (ι.app x ≫ m.app x ≫ (S' x).r) ≫ ι'.app x = ι.app x ≫ m.app x := by
    have h : (S' x).r ≫ ι'.app x = 𝟙 _ - ε'.app x ≫ (S' x).s := (S' x).r_f
    simp [h, Preadditive.comp_sub, reassoc_of% hmε x, reassoc_of% w x]
  let θ : N ⟶ N' :=
    { app := fun x => ι.app x ≫ m.app x ≫ (S' x).r
      naturality := fun x y f => by
        have : Mono (ι'.app y) := (S' y).mono_f
        rw [← cancel_mono (ι'.app y), Category.assoc, hθ, Category.assoc _ (N'.map f),
          ι'.naturality, ← Category.assoc (ι.app x ≫ _), hθ x, ι.naturality_assoc,
          m.naturality, Category.assoc] }
  have hθy (y : A) (_ : IsIso (m.app y)) : IsIso (θ.app y) := by
    refine ⟨ι'.app y ≫ inv (m.app y) ≫ (S y).r, ?_, ?_⟩
    · simp [θ, reassoc_of% hθ y, hι]
    · have h₀ : ι'.app y ≫ inv (m.app y) ≫ ε.app y = 0 := by
        rw [← hmε, IsIso.inv_hom_id_assoc, w']
      have h : (S y).r ≫ ι.app y = 𝟙 _ - ε.app y ≫ (S y).s := (S y).r_f
      simp [θ, reassoc_of% h, Preadditive.comp_sub, Preadditive.sub_comp,
        reassoc_of% h₀, hι']
  have hθ' (j : J) : IsIso (θ.app (s j)) := hs j _ fun y φ hy hφ h => hφ <| by
    have := hθy y hy
    rw [← cancel_mono (θ.app y), θ.naturality, h, zero_comp]
  have hθi := isIso_of_detecting θ s hdet hθ'
  have (x : A) : IsIso (m.app x) := by
    have : IsIso (θ.app x) := hθi.out.elim fun i hi =>
      ⟨i.app x, congr_app hi.1 x, congr_app hi.2 x⟩
    have hr : (S x).r ≫ ι.app x = 𝟙 _ - ε.app x ≫ (S x).s := (S x).r_f
    have hr' : (S' x).r ≫ ι'.app x = 𝟙 _ - ε'.app x ≫ (S' x).s := (S' x).r_f
    have hs₀ : (S x).s ≫ ε.app x = 𝟙 _ := (S x).s_g
    have hmι : ι.app x ≫ m.app x = θ.app x ≫ ι'.app x := (hθ x).symm
    have : Mono (m.app x) := Preadditive.mono_of_cancel_zero _ fun a ha => by
      have h₁ : a ≫ ε.app x = 0 := by rw [← hmε, reassoc_of% ha, zero_comp]
      have h₂ : a = (a ≫ (S x).r) ≫ ι.app x := by
        simp [hr, Preadditive.comp_sub, reassoc_of% h₁]
      have : Mono (ι'.app x) := (S' x).mono_f
      have h₃ : a ≫ (S x).r = 0 := by
        rw [← cancel_mono (θ.app x), ← cancel_mono (ι'.app x), Category.assoc, ← hmι,
          ← Category.assoc, ← h₂, ha]
        simp
      rw [h₂, h₃, zero_comp]
    have : IsSplitEpi (m.app x) := .mk' ⟨(S' x).r ≫ inv (θ.app x) ≫ ι.app x +
      ε'.app x ≫ (S x).s ≫ (𝟙 _ - m.app x ≫ (S' x).r ≫ inv (θ.app x) ≫ ι.app x), by
        simp [Preadditive.sub_comp, Preadditive.comp_sub, hmι, hr',
          reassoc_of% hmε x, reassoc_of% hs₀]⟩
    exact isIso_of_mono_of_isSplitEpi _
  exact NatIso.isIso_of_isIso_app m

end CategoryTheory.NatTrans
