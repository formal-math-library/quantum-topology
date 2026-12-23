import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolutionColimit

/-!
# Maps out of a resolved object with exact cochains

When the complexes of maps out of the terms of a resolution of `x` are exact in positive degrees,
a map out of `x` is the same as a map out of the first term killed by the differential: the
totalisation is the kernel of the first differential.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.injective_augmentation_comp`
* `DerivedGeometry.SupportConditions.TotalisationTower.exists_augmentation_comp_eq`
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.injective_map_zero_of_exact`,
  `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.exists_map_zero_eq_of_exact`: the same
  for free resolutions, with the cochains of the transport.
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x : S} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}
  [HasColimitsOfShape (Discrete ℕ) S] [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]
  (R : ResolutionTower G P x d e)
  (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f)
  (hd : ∀ n, d (n + 1) ≫ d n = 0) {F : S}
  (hex : ∀ s (j : ℤ), ∀ f : P (s + 1) ⟶ F⟦j⟧, d (s + 1) ≫ f = 0 → ∃ g, d s ≫ g = f)

include R hG hd hex

/-- **With exact cochains the augmentation detects maps out of the resolved object.** -/
theorem injective_augmentation_comp (i : ℤ) :
    Function.Injective fun g : x ⟶ F⟦i⟧ => e ≫ g := by
  intro g g' h
  refine (ofResolutionLimit R F hG).injective_π
    (isExactAbove_ofResolution (N := 0) R hd fun s j _ => hex s j) i ?_
  rw [π_zero, π_zero]
  exact congrArg (fun f => (ofResolution R F).a 0 i (-termCochain R 0 i i (by simp) f)) h

/-- **With exact cochains the cocycles on the first term come from the resolved object.** -/
theorem exists_augmentation_comp_eq (i : ℤ) (f : P 0 ⟶ F⟦i⟧) (hf : d 0 ≫ f = 0) :
    ∃ g : x ⟶ F⟦i⟧, e ≫ g = f := by
  let X := ofResolution R F
  let c := -termCochain R 0 i i (by simp) f
  have hc : X.δ 0 i (X.a 0 i c) = 0 := by
    rw [← d_apply, map_neg, d_termCochain, hf, map_zero, neg_neg]
  obtain ⟨g, hg⟩ : X.a 0 i c ∈ ((ofResolutionLimit R F hG).π 0 i).range := by
    rw [(ofResolutionLimit R F hG).range_π_eq
      (isExactAbove_ofResolution (N := 0) R hd fun s j _ => hex s j) i]
    exact (X.exact_r_δ 0 i _).1 hc
  exact ⟨g, (bijective_termCochain R 0 i i (by simp)).1
    (neg_injective ((X.bijective_a_zero i).1 ((π_zero R hG i g).symm.trans hg)))⟩

end DerivedGeometry.SupportConditions.TotalisationTower

namespace CategoryTheory.Pretriangulated.SimplexTransport

open DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S] [IsTriangulated S]
  {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)]
  [∀ n, HasZeroObject (E n)] [∀ n, HasShift (E n) ℤ]
  [∀ n (k : ℤ), (shiftFunctor (E n) k).Additive] [∀ n, Pretriangulated (E n)]
  {G : ∀ n, S ⥤ E n} [∀ n, (G n).CommShift ℤ] [∀ n, (G n).IsTriangulated]
  [HasColimitsOfShape (Discrete ℕ) S] [∀ n, PreservesColimitsOfShape (Discrete ℕ) (G n)]
  {x : S} {A : SimplexTransport G x} {L : ℕ → S}
  {η : ∀ n, (G n).obj x ⟶ (G n).obj (L n)} (h : A.IsFree L η)
  (hG : ∀ {a b : S} (f : a ⟶ b), (∀ n, IsIso ((G n).map f)) → IsIso f) {F : S}
  (hex : ∀ n (j : ℤ) (a : (G (n + 1)).obj x ⟶ (G (n + 1)).obj (F⟦j⟧)),
    A.coboundary (F⟦j⟧) (n + 1) a = 0 → ∃ b, A.coboundary (F⟦j⟧) n b = a)

include h hex in
/-- The complexes of maps out of free objects are exact where the cochains are. -/
theorem IsFree.exists_d_comp_eq_of_exact (n : ℕ) (j : ℤ) (f : L (n + 1) ⟶ F⟦j⟧)
    (hf : h.d (n + 1) ≫ f = 0) : ∃ g, h.d n ≫ g = f := by
  obtain ⟨b, hb⟩ := hex n j (η (n + 1) ≫ (G (n + 1)).map f) (by
    rw [← h.comp_map_d_comp, hf, Functor.map_zero, comp_zero])
  obtain ⟨g, rfl⟩ := (h.bijective n _).2 b
  exact ⟨g, (h.bijective (n + 1) _).1 ((h.comp_map_d_comp n g).trans hb)⟩

include h hG hex in
/-- **With exact cochains a map out of `x` is detected at the first simplex.** -/
theorem IsFree.injective_map_zero_of_exact (i : ℤ) :
    Function.Injective fun g : x ⟶ F⟦i⟧ => (G 0).map g := by
  obtain ⟨R⟩ := h.isLevelwiseResolution.nonempty_resolutionTower
  intro g g' hg
  refine injective_augmentation_comp R hG h.d_comp_d (h.exists_d_comp_eq_of_exact hex) i
    ((h.bijective 0 _).1 ?_)
  change η 0 ≫ (G 0).map (h.e ≫ g) = η 0 ≫ (G 0).map (h.e ≫ g')
  rw [h.comp_map_e_comp, h.comp_map_e_comp]
  exact hg

include h hG hex in
/-- **With exact cochains a cocycle at the first simplex is a map out of `x`.** -/
theorem IsFree.exists_map_zero_eq_of_exact (i : ℤ) (a : (G 0).obj x ⟶ (G 0).obj (F⟦i⟧))
    (ha : A.coboundary (F⟦i⟧) 0 a = 0) : ∃ g : x ⟶ F⟦i⟧, (G 0).map g = a := by
  obtain ⟨R⟩ := h.isLevelwiseResolution.nonempty_resolutionTower
  obtain ⟨f, rfl⟩ := (h.bijective 0 _).2 a
  obtain ⟨g, hg⟩ := exists_augmentation_comp_eq R hG h.d_comp_d
    (h.exists_d_comp_eq_of_exact hex) i f ((h.bijective 1 _).1 (by
      change η 1 ≫ (G 1).map (h.d 0 ≫ f) = η 1 ≫ (G 1).map 0
      rw [h.comp_map_d_comp, ha, Functor.map_zero, comp_zero]))
  exact ⟨g, (h.comp_map_e_comp g).symm.trans (congrArg (fun f => η 0 ≫ (G 0).map f) hg)⟩

end CategoryTheory.Pretriangulated.SimplexTransport
