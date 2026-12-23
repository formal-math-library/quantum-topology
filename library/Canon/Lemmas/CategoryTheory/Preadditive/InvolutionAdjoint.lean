import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The left adjoint along a double cover

Let an idempotent complete additive category in which `2` is invertible have an involution `t` of
the identity.  Every object is the sum of an object that `t` fixes and of one that `t` negates.
Suppose that an additive functor is an equivalence on the objects of either kind, as for pullback of
sheaves along a double cover.  Then it has a left adjoint, whose value at an object is the sum of
the two objects over it, and it detects split epimorphisms, so that each object is a summand of the
value of the left adjoint at its image.

## Main results

* `CategoryTheory.exists_parts_of_involution`: the two parts of an object;
* `CategoryTheory.Functor.isSplitEpi_of_involution`: split epimorphisms;
* `CategoryTheory.Functor.isUniversalArrowTo_of_involution`: the left adjoint.
-/

namespace CategoryTheory

open Category Idempotents Limits

variable {A C : Type*} [Category* A] [Category* C] [Preadditive A] [IsIdempotentComplete A]
  {t : ∀ X : A, X ⟶ X} (hnat : ∀ {X Y : A} (f : X ⟶ Y), f ≫ t Y = t X ≫ f)
  (htt : ∀ X, t X ≫ t X = 𝟙 X) (h2 : ∀ X : A, IsIso (𝟙 X + 𝟙 X))

include hnat htt h2

/-- **The parts of an object under an involution**: it is the sum of an object that the involution
fixes and of one that it negates. -/
theorem exists_parts_of_involution (X : A) :
    ∃ (P M : A) (i : P ⟶ X) (r : X ⟶ P) (j : M ⟶ X) (s : X ⟶ M), t P = 𝟙 P ∧ t M = -𝟙 M ∧
      i ≫ r = 𝟙 P ∧ j ≫ s = 𝟙 M ∧ r ≫ i + s ≫ j = 𝟙 X := by
  have := h2 X
  let c : X ⟶ X := CategoryTheory.inv (𝟙 X + 𝟙 X)
  have hc (f : X ⟶ X) : f ≫ c = c ≫ f := by
    rw [IsIso.eq_inv_comp, ← assoc, IsIso.comp_inv_eq]
    simp
  have hcc : c + c = 𝟙 X := by
    rw [← IsIso.hom_inv_id (𝟙 X + 𝟙 X), Preadditive.add_comp, id_comp]
  have part (u : X ⟶ X) (hu : u ≫ u = 𝟙 X) :
      ∃ (Y : A) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = c + c ≫ u ∧ i ≫ u = i := by
    have he : (c + c ≫ u) ≫ (c + c ≫ u) = c + c ≫ u := by
      have h : (c + c ≫ u) ≫ u = c + c ≫ u := by
        rw [Preadditive.add_comp, assoc, hu, comp_id, add_comm]
      calc (c + c ≫ u) ≫ (c + c ≫ u) = ((c + c ≫ u) ≫ c) + ((c + c ≫ u) ≫ u) ≫ c := by
            rw [Preadditive.comp_add, ← hc u, assoc]
        _ = (c + c ≫ u) ≫ (c + c) := by rw [h, Preadditive.comp_add]
        _ = _ := by rw [hcc, comp_id]
    obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X _ he
    refine ⟨Y, i, r, hir, hri, ?_⟩
    calc i ≫ u = i ≫ (r ≫ i) ≫ u := by rw [assoc, reassoc_of% hir]
      _ = i ≫ r ≫ i := by
        rw [hri, Preadditive.add_comp, assoc, hu, comp_id, add_comm]
      _ = i := by rw [reassoc_of% hir]
  obtain ⟨P, i, r, hir, hri, hi⟩ := part (t X) (htt X)
  obtain ⟨M, j, s, hjs, hsj, hj⟩ := part (-t X) (by simp [htt])
  refine ⟨P, M, i, r, j, s, ?_, ?_, hir, hjs, ?_⟩
  · rw [← comp_id (t P), ← hir, ← assoc, ← hnat, hi]
  · have hj' : j ≫ t X = -j := neg_eq_iff_eq_neg.1 ((Preadditive.comp_neg _ _).symm.trans hj)
    rw [← comp_id (t M), ← hjs, ← assoc, ← hnat, hj', Preadditive.neg_comp]
  · rw [hri, hsj, Preadditive.comp_neg, ← hcc]
    abel

omit [IsIdempotentComplete A] htt in
/-- Morphisms between the two kinds of objects are zero. -/
theorem eq_zero_of_involution {P M : A} {ε : ℤˣ} (hP : t P = (ε : ℤ) • 𝟙 P)
    (hM : t M = (-ε : ℤ) • 𝟙 M) (f : P ⟶ M) : f = 0 := by
  have := h2 P
  have h := hnat f
  rw [hP, hM] at h
  rw [← cancel_epi (𝟙 P + 𝟙 P), comp_zero, Preadditive.add_comp, id_comp]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simpa [neg_eq_iff_add_eq_zero] using h
  · simpa [eq_neg_iff_add_eq_zero] using h

namespace Functor

variable {S : A ⥤ C}
  (hp : ∀ P Q : A, t P = 𝟙 P → t Q = 𝟙 Q → Function.Bijective (S.map : (P ⟶ Q) → _))
  (hm : ∀ P Q : A, t P = -𝟙 P → t Q = -𝟙 Q → Function.Bijective (S.map : (P ⟶ Q) → _))

include hp hm

/-- **A functor along a double cover detects split epimorphisms.** -/
theorem isSplitEpi_of_involution {D G : A} (ε : D ⟶ G) [IsSplitEpi (S.map ε)] : IsSplitEpi ε := by
  obtain ⟨P, M, i, r, j, s, hP, hM, hir, hjs, hX⟩ := exists_parts_of_involution hnat htt h2 G
  obtain ⟨P', M', i', r', j', s', hP', hM', hir', hjs', hX'⟩ :=
    exists_parts_of_involution hnat htt h2 D
  obtain ⟨u, hu⟩ := (hp P P' hP hP').2 (S.map i ≫ section_ (S.map ε) ≫ S.map r')
  obtain ⟨v, hv⟩ := (hm M M' hM hM').2 (S.map j ≫ section_ (S.map ε) ≫ S.map s')
  have h₁ : j' ≫ ε ≫ r = 0 :=
    eq_zero_of_involution hnat h2 (ε := -1) (by simpa using hM') (by simpa using hP) _
  have h₂ : i' ≫ ε ≫ s = 0 :=
    eq_zero_of_involution hnat h2 (ε := 1) (by simpa using hP') (by simpa using hM) _
  have hr : r' ≫ i' ≫ ε ≫ r = ε ≫ r := by
    simpa [Preadditive.add_comp, h₁] using congrArg (· ≫ ε ≫ r) hX'
  have hs : s' ≫ j' ≫ ε ≫ s = ε ≫ s := by
    simpa [Preadditive.add_comp, h₂] using congrArg (· ≫ ε ≫ s) hX'
  have hui : u ≫ i' ≫ ε ≫ r = 𝟙 P := (hp P P hP hP).1 <| by
    rw [S.map_comp, hu, assoc, assoc, ← S.map_comp, hr, S.map_comp, IsSplitEpi.id_assoc,
      ← S.map_comp, hir]
  have hvj : v ≫ j' ≫ ε ≫ s = 𝟙 M := (hm M M hM hM).1 <| by
    rw [S.map_comp, hv, assoc, assoc, ← S.map_comp, hs, S.map_comp, IsSplitEpi.id_assoc,
      ← S.map_comp, hjs]
  have hu' : u ≫ i' ≫ ε = i := by
    rw [← comp_id ε, ← hX, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
      reassoc_of% h₂, zero_comp, comp_zero, add_zero, reassoc_of% hui]
  have hv' : v ≫ j' ≫ ε = j := by
    rw [← comp_id ε, ← hX, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
      reassoc_of% h₁, zero_comp, comp_zero, zero_add, reassoc_of% hvj]
  exact ⟨⟨⟨r ≫ u ≫ i' + s ≫ v ≫ j', by simp [Preadditive.add_comp, hu', hv', hX]⟩⟩⟩

/-- **The left adjoint along a double cover** takes an object to the sum of the two objects over
it. -/
theorem isUniversalArrowTo_of_involution [Preadditive C] [S.Additive] {V : C} {P M : A}
    [HasBinaryBiproduct P M] (hP : t P = 𝟙 P) (hM : t M = -𝟙 M) (a : V ≅ S.obj P)
    (b : V ≅ S.obj M) :
    S.IsUniversalArrowTo (N := P ⊞ M) (a.hom ≫ S.map biprod.inl + b.hom ≫ S.map biprod.inr) := by
  intro W
  obtain ⟨P', M', i, r, j, s, hP', hM', hir, hjs, hX⟩ := exists_parts_of_involution hnat htt h2 W
  refine ⟨fun f f' h => ?_, fun g => ?_⟩
  · obtain ⟨g, rfl⟩ : ∃ g, f = f' + g := ⟨f - f', by abel⟩
    have hg : (a.hom ≫ S.map biprod.inl + b.hom ≫ S.map biprod.inr) ≫ S.map g = 0 := by
      simpa using h
    have h₁ : biprod.inr ≫ g ≫ r = 0 :=
      eq_zero_of_involution hnat h2 (ε := -1) (by simpa using hM) (by simpa using hP') _
    have h₂ : biprod.inl ≫ g ≫ s = 0 :=
      eq_zero_of_involution hnat h2 (ε := 1) (by simpa using hP) (by simpa using hM') _
    have e₁ : biprod.inl ≫ g ≫ r = 0 := (hp P P' hP hP').1 <| by
      rw [S.map_zero, ← cancel_epi a.hom, comp_zero]
      simpa [Preadditive.add_comp, ← S.map_comp, h₁, -map_comp] using congrArg (· ≫ S.map r) hg
    have e₂ : biprod.inr ≫ g ≫ s = 0 := (hm M M' hM hM').1 <| by
      rw [S.map_zero, ← cancel_epi b.hom, comp_zero]
      simpa [Preadditive.add_comp, ← S.map_comp, h₂, -map_comp] using congrArg (· ≫ S.map s) hg
    have hg₀ : g = 0 := by
      rw [← comp_id g, ← hX]
      refine biprod.hom_ext' _ _ ?_ ?_
      · rw [Preadditive.comp_add, Preadditive.comp_add, reassoc_of% e₁, reassoc_of% h₂, zero_comp,
          zero_comp, add_zero, comp_zero]
      · rw [Preadditive.comp_add, Preadditive.comp_add, reassoc_of% e₂, reassoc_of% h₁, zero_comp,
          zero_comp, add_zero, comp_zero]
    rw [hg₀, add_zero]
  · obtain ⟨u, hu⟩ := (hp P P' hP hP').2 (a.inv ≫ g ≫ S.map r)
    obtain ⟨v, hv⟩ := (hm M M' hM hM').2 (b.inv ≫ g ≫ S.map s)
    refine ⟨biprod.desc (u ≫ i) (v ≫ j), ?_⟩
    simp only [Preadditive.add_comp, assoc, ← S.map_comp, biprod.inl_desc, biprod.inr_desc]
    rw [S.map_comp, S.map_comp, hu, hv]
    simp only [assoc, Iso.hom_inv_id_assoc, ← S.map_comp]
    rw [← Preadditive.comp_add, ← S.map_add, hX, S.map_id, comp_id]

end Functor

end CategoryTheory
