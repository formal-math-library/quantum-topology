/-
The relations of the dots next to a layer from the exchange of directions.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateLayers
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Relations of the dots next to a layer from the exchange of directions

Let a morphism from the identity to the shift depend additively on a direction, a tuple with an
entry for each strand.  Suppose that at models each layer exchanges the morphisms of the pairs of
directions that agree on the strands running through it and are constant on each pair of joined
strands.  If the dot at the place `a` is `(-1) ^ a` times the morphism of the unit direction at
`a`, then strands carry their dots and joined strands have one dot: on a joined pair the sum of the
two unit directions is exchanged with zero.

## Main definitions

* `CautisKamnitzer.StateLayers.Relates`
* `CautisKamnitzer.StateLayers.Exchanges`

## Main results

* `CautisKamnitzer.StateLayers.hasRelations_of_exchanges`
* `CautisKamnitzer.StateLayers.exchange_turn`: at a turn back it is enough to exchange each
  direction with itself when those supported on the joined pair vanish above it.
-/

open CategoryTheory Diagram

namespace CautisKamnitzer.StateLayers

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] {R : Type*} [AddCommMonoidWithOne R]

/-- The directions below and above a layer that agree on the strands through it and are constant
on each pair of strands that it joins. -/
def Relates : LayerStep → (ℕ → R) → (ℕ → R) → Prop
  | .inl (false, i), c, c' =>
    c' i = c' (i + 1) ∧ (∀ a, a < i → c' a = c a) ∧ ∀ a, i ≤ a → c' (a + 2) = c a
  | .inl (true, i), c, c' =>
    c i = c (i + 1) ∧ (∀ a, a < i → c a = c' a) ∧ ∀ a, i ≤ a → c (a + 2) = c' a
  | .inr ((b, _), i), c, c' =>
    (b = true → c i = c (i + 1) ∧ c' i = c' (i + 1)) ∧
      ∀ a, (b = true → a ≠ i ∧ a ≠ i + 1) → c' a = c a

/-- Unit directions at the two ends of a strand through a layer are related. -/
theorem relates_single (s : LayerStep) {a a' : ℕ}
    (h : a < place s ∧ a' = a ∨
      (∃ x, a = place s + layerEnds s true + x ∧ a' = place s + layerEnds s false + x) ∨
      (∃ h i, s = .inr ((false, h), i)) ∧ a' = a) :
    Relates s (Pi.single a (1 : R)) (Pi.single a' 1) := by
  obtain ⟨_ | _, i⟩ | ⟨⟨b, h'⟩, i⟩ := s <;>
    simp only [place, layerEnds, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, reduceCtorEq, exists_false, false_and, or_false] at h
  all_goals simp only [Relates, Pi.single_apply]
  · refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rcases h with ⟨h, rfl⟩ | ⟨y, rfl, rfl⟩ <;> congr 1 <;> simp <;> omega
  · refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rcases h with ⟨h, rfl⟩ | ⟨y, rfl, rfl⟩ <;> congr 1 <;> simp <;> omega
  · cases b
    · refine ⟨fun h => absurd h Bool.false_ne_true, fun x _ => ?_⟩
      rcases h with ⟨-, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    · rcases h with ⟨h, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨⟨t, j, hj⟩, -⟩
      · exact ⟨fun _ => by simp [Nat.ne_of_gt h, show i + 1 ≠ a' by omega], fun x _ => rfl⟩
      · exact ⟨fun _ => by simp [show i ≠ i + 2 + y by omega, show i + 1 ≠ i + 2 + y by omega],
          fun x _ => rfl⟩
      · simp at hj

/-- A turn back that exchanges each direction constant on its pair with itself exchanges all
related ones, if the directions supported on the pair vanish above it. -/
theorem exchange_turn {A : Type*} [AddCommMonoid A] (φ : (ℕ → R) → A) (ψ : (ℕ → R) →+ A)
    {i : ℕ} {h₀ : Bool} {c c' : ℕ → R} (hdiag : ∀ c : ℕ → R, c i = c (i + 1) → φ c = ψ c)
    (hzero : ∀ c : ℕ → R, c i = c (i + 1) → (∀ a, a ≠ i → a ≠ i + 1 → c a = 0) → ψ c = 0)
    (h : Relates (.inr ((true, h₀), i)) c c') : φ c = ψ c' := by
  obtain ⟨hb, hoff⟩ := h
  obtain ⟨hc, hc'⟩ := hb rfl
  obtain ⟨P, hPd⟩ : ∃ P : R → ℕ → R, ∀ x, P x = Pi.single i x + Pi.single (i + 1) x :=
    ⟨_, fun _ => rfl⟩
  have hP : ∀ x, ψ (P x) = 0 := fun x =>
    hzero _ (by simp [hPd]) fun a h₁ h₂ => by simp [hPd, h₁, h₂]
  have hsum : c' + P (c i) = c + P (c' i) := funext fun a => by
    rcases eq_or_ne a i with rfl | h₁
    · simp [hPd, add_comm]
    rcases eq_or_ne a (i + 1) with rfl | h₂
    · simp [hPd, ← hc, ← hc', add_comm]
    · simp [hPd, h₁, h₂, hoff a fun _ => ⟨h₁, h₂⟩]
  have e := congrArg ψ hsum
  rw [map_add, map_add, hP, hP, add_zero, add_zero] at e
  exact (hdiag c hc).trans e.symm

variable (F : LayerFunctors.{w, v, v'} K C) (Base : C 0 → Prop)
  (Θ : ∀ n, (ℕ → R) →+ (𝟭 (C n) ⟶ F.shift n))

/-- Each layer exchanges at models the morphisms of related directions. -/
def Exchanges : Prop :=
  ∀ (s : LayerStep) (B : List LayerStep) (k : ℕ) (Y : C k) (c c' : ℕ → R),
    IsLayerPath (s :: B) k → F.IsModel Base k Y → Relates s c c' →
      (F.step s k).map ((Θ k c).app Y) ≫ (F.stepShift s k).hom.app Y =
        (Θ _ c').app ((F.step s k).obj Y)

variable {F Base Θ} (hadd : ∀ s n, (F.step s n).Additive)
  (hdot : ∀ n a, a < n → F.dot n a = ((-1 : ℤ) ^ a) • Θ n (Pi.single a 1))
  (hex : Exchanges F Base Θ)

include hadd hdot hex in
/-- The dots at the two ends of a strand agree. -/
theorem dotEnd_eq_of_relates {s : LayerStep} {B : List LayerStep} {k a a' : ℕ} {Y : C k}
    (hpath : IsLayerPath (s :: B) k) (hY : F.IsModel Base k Y) (ha : a < k)
    (ha' : a' < afterLayer s k) (hsign : ((-1 : ℤ) ^ a') = (-1) ^ a)
    (hrel : Relates s (Pi.single a (1 : R)) (Pi.single a' 1)) :
    F.dotEnd (s :: B) Y (B.length + 1, a) = F.dotEnd (s :: B) Y (B.length, a') := by
  refine congrArg ModuleCat.Hom.hom (F.dotAt_eq_of_carries s B ?_)
  have := hadd s k
  rw [hdot k a ha, hdot _ a' ha', hsign]
  simp only [NatTrans.app_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp]
  rw [← hex s B k Y _ _ hpath hY hrel]

include hdot in
/-- Two neighbouring dots differ by the morphism of the sum of the two unit directions. -/
theorem dot_sub_dot_succ {n i : ℕ} (h : i + 1 < n) :
    F.dot n i - F.dot n (i + 1) = ((-1 : ℤ) ^ i) • Θ n (Pi.single i 1 + Pi.single (i + 1) 1) := by
  rw [hdot n i (by omega), hdot n (i + 1) h, map_add, pow_succ, smul_add, mul_neg_one, neg_smul,
    sub_neg_eq_add]

include hadd hdot hex in
/-- **The relations of the dots next to a layer at models.** -/
theorem hasRelations_of_exchanges : HasRelations F Base where
  left {s n a B X} hX hpath ha := by
    refine dotEnd_eq_of_relates hadd hdot hex hpath hX ?_ ?_ rfl
      (relates_single s (Or.inl ⟨ha, rfl⟩))
    all_goals
      obtain ⟨_ | _, i⟩ | ⟨b, i⟩ := s
      · have : i ≤ n := hpath.1.1
        simp [FlatWord.afterStep] at ha ⊢
        omega
      · have : i + 2 ≤ n := hpath.1.1
        simp [FlatWord.afterStep] at ha ⊢
        omega
      · have : i + 2 ≤ n := hpath.1
        simp at ha ⊢
        omega
  right {s n a B X} hX hpath ha := by
    refine dotEnd_eq_of_relates hadd hdot hex hpath hX ha ?_ ?_
      (relates_single s (Or.inr (Or.inl ⟨a, rfl, rfl⟩)))
    all_goals obtain ⟨_ | _, i⟩ | ⟨b, i⟩ := s
    all_goals simp [layerEnds, FlatWord.afterStep, pow_add] at ha ⊢
    all_goals omega
  upper {s n B X} hX hpath hs := by
    generalize hi : place s = i at hs ⊢
    have hk : i + 2 ≤ n := by rcases hs with rfl | ⟨h, rfl⟩ <;> [exact hpath.1.1; exact hpath.1]
    have hrel : Relates s (Pi.single i 1 + Pi.single (i + 1) 1 : ℕ → R) 0 := by
      rcases hs with rfl | ⟨h, rfl⟩ <;>
        simp only [Relates, Pi.add_apply, Pi.zero_apply, Pi.single_apply, forall_true_left]
      · exact ⟨by simp, fun x hx => by simp [show x ≠ i by omega, show x ≠ i + 1 by omega],
          fun x hx => by simp [show x + 2 ≠ i by omega, show x + 1 ≠ i by omega]⟩
      · exact ⟨⟨by simp, by simp⟩, fun x hx => by simp [hx.1, hx.2]⟩
    have h := hex s B n X _ _ hpath hX hrel
    rw [map_zero, NatTrans.app_zero] at h
    have hzero : (F.step s n).map ((Θ n (Pi.single i 1 + Pi.single (i + 1) 1)).app X) = 0 := by
      rwa [← cancel_mono ((F.stepShift s n).hom.app X), Limits.zero_comp]
    have := hadd s n
    have hmap : (F.step s n).map ((F.dot n i).app X) =
        (F.step s n).map ((F.dot n (i + 1)).app X) := by
      rw [← sub_eq_zero, ← Functor.map_sub, ← NatTrans.app_sub, dot_sub_dot_succ hdot (by omega),
        NatTrans.app_zsmul, Functor.map_zsmul, hzero, smul_zero]
    refine congrArg ModuleCat.Hom.hom ?_
    refine (F.dotAt_bottom (s :: B) n i X).trans (Eq.trans ?_
      (F.dotAt_bottom (s :: B) n (i + 1) X).symm)
    show (F.along B _).map ((F.step s n).map _) ≫ _ = (F.along B _).map ((F.step s n).map _) ≫ _
    rw [hmap]
  lower {s n B X} hX hpath hs := by
    generalize hi : place s = i at hs ⊢
    have hk : i + 1 < afterLayer s n := by
      rcases hs with rfl | ⟨h, rfl⟩
      · have h : i ≤ n := hpath.1.1
        simp [FlatWord.afterStep]
        omega
      · exact hpath.1
    have hrel : Relates s (0 : ℕ → R) (Pi.single i (1 : R) + Pi.single (i + 1) 1) := by
      rcases hs with rfl | ⟨h, rfl⟩ <;>
        simp only [Relates, Pi.add_apply, Pi.zero_apply, Pi.single_apply, forall_true_left]
      · exact ⟨by simp, fun x hx => by simp [show x ≠ i by omega, show x ≠ i + 1 by omega],
          fun x hx => by simp [show x + 2 ≠ i by omega, show x + 1 ≠ i by omega]⟩
      · exact ⟨⟨by simp, by simp⟩, fun x hx => by simp [hx.1, hx.2]⟩
    have h := hex s B n X _ _ hpath hX hrel
    have := hadd s n
    rw [map_zero, NatTrans.app_zero, Functor.map_zero, Limits.zero_comp] at h
    refine congrArg ModuleCat.Hom.hom ?_
    rw [F.dotAt_above s B n i le_rfl, F.dotAt_above s B n (i + 1) le_rfl, F.dotAt_bottom,
      F.dotAt_bottom, show (F.dot _ i).app ((F.step s n).obj X) =
        (F.dot _ (i + 1)).app ((F.step s n).obj X) from ?_]
    rw [← sub_eq_zero, ← NatTrans.app_sub, dot_sub_dot_succ hdot hk, NatTrans.app_zsmul, ← h,
      smul_zero]
  still {i n a h B X} hX hpath ha := by
    have : i + 2 ≤ n := hpath.1
    exact dotEnd_eq_of_relates hadd hdot hex hpath hX (by omega)
      (show i + a < n by omega) rfl (relates_single _ (Or.inr (Or.inr ⟨⟨_, i, rfl⟩, rfl⟩)))

end CautisKamnitzer.StateLayers
