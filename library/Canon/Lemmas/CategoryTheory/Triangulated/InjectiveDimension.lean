import Canon.Lemmas.CategoryTheory.Triangulated.CompactValues

/-!
# Objects of finite injective dimension

In a triangulated category with a t-structure, let every object of a class `N` in degrees at least
zero embed into an object of a class `J`.  Then the objects of `N` of finite injective dimension are
summands of objects built from translates of objects of `J`, and only the injective dimension bounds
these translates from above.

## Main results

* `CategoryTheory.Triangulated.IsCharacterDual.eq_zero_of_ge`: character duals have finite injective
  dimension.
* `CategoryTheory.Triangulated.prop_of_injectiveDimension`: objects of finite injective dimension.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {s : TStructure C}

/-- The character dual of an object in degrees at most `b` has injective dimension at most `b`. -/
theorem IsCharacterDual.eq_zero_of_ge {E T : C} {ε : (E ⟶ T) →+ AddCircle (1 : ℚ)}
    (hT : IsCharacterDual ε) {b : ℤ} (hE : s.le b E) {Z : C} (hZ : s.ge 0 Z) {i : ℤ} (hi : b < i)
    (u : Z ⟶ T⟦i⟧) : u = 0 := by
  obtain ⟨ε', hT', -⟩ := hT.exists_shift i
  refine hT'.eq_zero u fun f => ?_
  rw [s.zero_of_isLE_of_isGE f (b - i) 0 (by lia) ⟨s.le_shift b i (b - i) (by ring) _ hE⟩ ⟨hZ⟩,
    zero_comp, map_zero]

variable [IsTriangulated C] {J N : ObjectProperty C}

/-- **Objects of finite injective dimension.**  Let every object of `N` in degrees at least zero map
to an object of `J` such that the cone is of the same kind.  Let `T` be an object of `N` which is
bounded below and has no maps from such objects in degrees greater than `b`.  Then `T` is a summand
of an object built from the objects of `J` in degrees at most `b`. -/
theorem prop_of_injectiveDimension
    (hJ : ∀ X, N X → s.ge 0 X → ∃ (I Y : C) (f : X ⟶ I) (g : I ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
      J I ∧ N Y ∧ s.ge 0 Y ∧ Triangle.mk f g h ∈ distTriang C)
    (hN : ∀ X (n : ℤ), N X → N (X⟦n⟧)) {T : C} (hT : N T) {n : ℤ} (hn : s.ge n T) {b : ℤ}
    (hb : ∀ Z, N Z → s.ge 0 Z → ∀ i > b, ∀ u : Z ⟶ T⟦i⟧, u = 0) (Φ : ObjectProperty C)
    [Φ.IsClosedUnderIsomorphisms] [Φ.IsTriangulatedClosed₂] [Φ.IsStableUnderRetracts]
    [Φ.ContainsZero] (hΦ : ∀ I, J I → ∀ i ≤ b, Φ (I⟦-i⟧)) : Φ T := by
  wlog hnb : n ≤ b + 1 generalizing n
  · exact this (s.ge_antitone (not_le.1 hnb).le _ hn) le_rfl
  have key (k : ℕ) (hk : n + k ≤ b + 1) : ∃ (V X : C) (v : V ⟶ T) (x : T ⟶ X) (y : X ⟶ V⟦(1 : ℤ)⟧),
      N V ∧ s.ge (n + k) V ∧ Φ X ∧ Triangle.mk v x y ∈ distTriang C := by
    induction k with
    | zero => exact ⟨T, 0, 𝟙 T, 0, 0, hT, by simpa using hn, Φ.prop_zero,
        contractible_distinguished T⟩
    | succ k ih =>
      obtain ⟨V, X, v, x, y, hV, hVk, hX, hD⟩ := ih (by lia)
      obtain ⟨I, Y, f, g, h, hI, hY, hY', hD'⟩ := hJ (V⟦n + k⟧) (hN _ _ hV)
        (s.ge_shift (n + k) (n + k) 0 (by ring) _ hVk)
      let D := (Triangle.shiftFunctor C (-(n + k))).obj (Triangle.mk f g h).invRotate
      let e : (V⟦n + k⟧)⟦-(n + k)⟧ ≅ V := shiftShiftNeg V (n + k)
      have hD₁ : Triangle.mk (D.mor₁ ≫ e.hom) (e.inv ≫ D.mor₂) D.mor₃ ∈ distTriang C :=
        isomorphic_distinguished D (Triangle.shift_distinguished _ (inv_rot_of_distTriang _ hD') _)
          _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
            ((assoc _ _ _).trans ((congrArg _ e.hom_inv_id).trans
              ((comp_id _).trans (id_comp _).symm))) (comp_id _)
            ((congrArg _ (Functor.map_id _ _)).trans ((comp_id _).trans (id_comp _).symm)))
      obtain ⟨X', x', y', hD₂⟩ := distinguished_cocone_triangle ((D.mor₁ ≫ e.hom) ≫ v)
      exact ⟨_, X', _, x', y', hN _ _ (hN _ _ hY), s.ge_shift 1 (-(n + k)) _ (by push_cast; ring) _
        (s.ge_shift 0 (-1) 1 (by ring) _ hY'),
        Φ.ext_of_isTriangulatedClosed₂ _ (someOctahedron rfl hD₁ hD hD₂).mem
          (hΦ I hI _ (by push_cast at hk; lia)) hX, hD₂⟩
  obtain ⟨V, X, v, x, y, hV, hVb, hX, hD⟩ := key (b + 1 - n).toNat (by lia)
  have h1 : v = 0 := (shiftFunctor C (b + 1)).map_injective ((hb _ (hN _ _ hV)
    (s.ge_shift _ (b + 1) 0 (by lia) _ hVb) _ (by lia) _).trans (Functor.map_zero _ _ _).symm)
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hD (𝟙 T) (show v ≫ 𝟙 T = 0 by rw [h1, zero_comp])
  exact Φ.prop_of_retract ⟨x, r, hr.symm⟩ hX

end CategoryTheory.Triangulated
