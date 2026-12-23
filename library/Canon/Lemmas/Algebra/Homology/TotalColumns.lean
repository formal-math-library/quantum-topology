import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TotalQuasiIso

/-!
# Quasi-isomorphisms of columns of bicomplexes bounded below in the second degree

A morphism of bicomplexes vanishing below some second degree that is a quasi-isomorphism on every
column (fixed first index) induces a quasi-isomorphism of total complexes, in an abelian category
with enough injectives. There is no bound in the first degree. As for rows, one maps into an
injective and solves upwards from the lowest second degree.

## Main results

* `HomologicalComplex₂.quasiIso_total_map_of_columns_bounded_below`
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (φ : K ⟶ L)

/-- For a quasi-isomorphism, a cocycle of the dual cone in one degree is a coboundary. -/
theorem exists_dual_cone_preimage_at {K L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ] (I : C)
    [Injective I] (r : ℤ) (f : L.X r ⟶ I) (g : K.X (r + 1) ⟶ I) (hf : L.d (r - 1) r ≫ f = 0)
    (hg : φ.f r ≫ f = K.d r (r + 1) ≫ g) :
    ∃ (u : L.X (r + 1) ⟶ I) (v : K.X (r + 1 + 1) ⟶ I), f = L.d r (r + 1) ≫ u ∧
      g = φ.f (r + 1) ≫ u - K.d (r + 1) (r + 1 + 1) ≫ v := by
  obtain ⟨u, v, hu, hv⟩ := ClassicalLanglands.DerivedTensor.exists_dual_cone_preimage φ I
    (fun m => if h : m = r then (L.XIsoOfEq h).hom ≫ f else 0)
    (fun m => if h : m = r + 1 then (K.XIsoOfEq h).hom ≫ g else 0)
    (fun m => by
      by_cases h : m + 1 = r
      · subst h
        simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
        rwa [add_sub_cancel_right] at hf
      · simp [dif_neg h])
    fun m => by
      by_cases h : m = r
      · subst h
        simpa [dif_pos] using hg
      · simp [dif_neg h, show m + 1 ≠ r + 1 by omega]
  have hu' := hu r
  have hv' := hv (r + 1)
  simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] at hu' hv'
  exact ⟨u (r + 1), v (r + 1 + 1), hu', hv'⟩

/-- Column by column from the lowest second degree upwards, a cocycle of the dual of the cone of a
morphism of bicomplexes is a coboundary. -/
theorem exists_dual_total_preimage_of_columns (a₀ : ℤ)
    (hK : ∀ p q, q < a₀ → IsZero ((K.X p).X q)) (hL : ∀ p q, q < a₀ → IsZero ((L.X p).X q))
    (hφ : ∀ p, QuasiIso (φ.f p)) (I : C) [Injective I]
    (a : ∀ p q, (L.X p).X q ⟶ I) (b : ∀ p q, (K.X p).X q ⟶ I)
    (ha : ∀ p q, (L.d p (p + 1)).f q ≫ a (p + 1) q +
      p.negOnePow • ((L.X p).d q (q + 1) ≫ a p (q + 1)) = 0)
    (hb : ∀ p q, (φ.f p).f q ≫ a p q = (K.d p (p + 1)).f q ≫ b (p + 1) q +
      p.negOnePow • ((K.X p).d q (q + 1) ≫ b p (q + 1))) :
    ∃ (a' : ∀ p q, (L.X p).X q ⟶ I) (b' : ∀ p q, (K.X p).X q ⟶ I),
      (∀ p q, a p q = (L.d p (p + 1)).f q ≫ a' (p + 1) q +
        p.negOnePow • ((L.X p).d q (q + 1) ≫ a' p (q + 1))) ∧
      ∀ p q, b p q = (φ.f p).f q ≫ a' p q - (K.d p (p + 1)).f q ≫ b' (p + 1) q -
        p.negOnePow • ((K.X p).d q (q + 1) ≫ b' p (q + 1)) := by
  let P := (∀ p q, (L.X p).X q ⟶ I) × (∀ p q, (K.X p).X q ⟶ I)
  let Good : ℤ → P → Prop := fun r S => (∀ p q, q < r →
      a p q = (L.d p (p + 1)).f q ≫ S.1 (p + 1) q +
        p.negOnePow • ((L.X p).d q (q + 1) ≫ S.1 p (q + 1))) ∧
    ∀ p q, q ≤ r → b p q = (φ.f p).f q ≫ S.1 p q - (K.d p (p + 1)).f q ≫ S.2 (p + 1) q -
      p.negOnePow • ((K.X p).d q (q + 1) ≫ S.2 p (q + 1))
  have hext : ∀ (r : ℤ) (S : P), Good r S → ∃ S' : P, Good (r + 1) S' ∧
      ∀ p q, (q ≤ r → S'.1 p q = S.1 p q) ∧ (q ≤ r + 1 → S'.2 p q = S.2 p q) := by
    intro r S hS
    let f : ∀ p, (L.X p).X r ⟶ I := fun p => a p r - (L.d p (p + 1)).f r ≫ S.1 (p + 1) r -
      p.negOnePow • ((L.X p).d r (r + 1) ≫ S.1 p (r + 1))
    let g : ∀ p, (K.X p).X (r + 1) ⟶ I := fun p => b p (r + 1) -
      ((φ.f p).f (r + 1) ≫ S.1 p (r + 1) - (K.d p (p + 1)).f (r + 1) ≫ S.2 (p + 1) (r + 1) -
        p.negOnePow • ((K.X p).d (r + 1) (r + 1 + 1) ≫ S.2 p (r + 1 + 1)))
    have key : ∀ p, ∃ (u : (L.X p).X (r + 1) ⟶ I) (v : (K.X p).X (r + 1 + 1) ⟶ I),
        f p = (L.X p).d r (r + 1) ≫ u ∧ p.negOnePow • g p =
          (φ.f p).f (r + 1) ≫ u - (K.X p).d (r + 1) (r + 1 + 1) ≫ v := fun p => by
      have := hφ p
      refine exists_dual_cone_preimage_at (φ.f p) I r _ _ ?_ ?_
      · obtain ⟨j, hj⟩ : ∃ j, j + 1 = r := ⟨r - 1, by omega⟩
        rw [show r - 1 = j by omega]
        subst hj
        have h := ha p j
        rw [hS.1 (p + 1) j (by omega)] at h
        have hd : (L.d p (p + 1)).f j ≫ (L.d (p + 1) (p + 1 + 1)).f j = 0 :=
          congr($(L.d_comp_d p (p + 1) (p + 1 + 1)).f j)
        have hc := (L.d p (p + 1)).comm j (j + 1)
        simp only [Preadditive.comp_add, Preadditive.comp_neg, Linear.comp_units_smul,
          reassoc_of% hd, zero_comp, zero_add, reassoc_of% hc, Int.negOnePow_succ, Units.neg_smul] at h
        simp only [f, Preadditive.comp_sub, Linear.comp_units_smul,
          HomologicalComplex.d_comp_d_assoc, zero_comp, smul_zero, sub_zero]
        rw [neg_add_eq_zero, eq_comm] at h
        exact sub_eq_zero.2 ((smul_left_cancel _) h)
      · have h := hb p r
        rw [hS.2 (p + 1) r le_rfl] at h
        have hd : (K.d p (p + 1)).f r ≫ (K.d (p + 1) (p + 1 + 1)).f r = 0 :=
          congr($(K.d_comp_d p (p + 1) (p + 1 + 1)).f r)
        have hc := (K.d p (p + 1)).comm r (r + 1)
        have hφ₁ : (K.d p (p + 1)).f r ≫ (φ.f (p + 1)).f r =
            (φ.f p).f r ≫ (L.d p (p + 1)).f r :=
          congr($((φ.comm p (p + 1))).f r).symm
        simp only [Preadditive.comp_sub, Preadditive.comp_neg, Linear.comp_units_smul,
          reassoc_of% hd, zero_comp, sub_zero, reassoc_of% hc, reassoc_of% hφ₁, Int.negOnePow_succ, Units.neg_smul] at h
        simp only [f, g, Preadditive.comp_sub, Linear.comp_units_smul, smul_sub, h,
          HomologicalComplex.Hom.comm_assoc, HomologicalComplex.d_comp_d_assoc, zero_comp,
          sub_zero, smul_smul, Int.units_mul_self, one_smul]
        abel
    choose u v hu hv using key
    refine ⟨(fun p q => if h : q = r + 1 then S.1 p q + p.negOnePow •
        (((L.X p).XIsoOfEq h).hom ≫ u p) else S.1 p q,
      fun p q => if h : q = r + 1 + 1 then S.2 p q + ((K.X p).XIsoOfEq h).hom ≫ v p else S.2 p q),
      ⟨fun p q hq => ?_, fun p q hq => ?_⟩,
      fun p q => ⟨fun hq => dif_neg (by omega), fun hq => dif_neg (by omega)⟩⟩
    · rcases (Int.lt_add_one_iff.1 hq).eq_or_lt with rfl | hlt
      · simp only [↓reduceDIte, dif_neg (show q ≠ q + 1 by omega),
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, Preadditive.comp_add,
          Linear.comp_units_smul, smul_add, smul_smul, Int.units_mul_self, one_smul, ← hu, f]
        abel
      · simp only [dif_neg (show q ≠ r + 1 by omega), dif_neg (show q + 1 ≠ r + 1 by omega)]
        exact hS.1 p q hlt
    · rcases hq.eq_or_lt with rfl | hlt
      · have hg : g p = p.negOnePow • ((φ.f p).f (r + 1) ≫ u p) -
            p.negOnePow • ((K.X p).d (r + 1) (r + 1 + 1) ≫ v p) := by
          rw [← smul_sub, ← hv, smul_smul, Int.units_mul_self, one_smul]
        simp only [↓reduceDIte, dif_neg (show r + 1 ≠ r + 1 + 1 by omega),
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, Preadditive.comp_add,
          Linear.comp_units_smul, smul_add]
        rw [sub_eq_iff_eq_add.1 (show g p = _ from hg)]
        abel
      · simp only [dif_neg (show q ≠ r + 1 by omega), dif_neg (show q ≠ r + 1 + 1 by omega),
          dif_neg (show q + 1 ≠ r + 1 + 1 by omega)]
        exact hS.2 p q (by omega)
  choose ext hgood hagree using hext
  let S : ∀ j : ℕ, {S : P // Good (a₀ - 1 + j) S} := fun j => Nat.rec
    ⟨0, fun p q hq => (hL p q (by simp at hq; omega)).eq_of_src _ _,
      fun p q hq => (hK p q (by simp at hq; omega)).eq_of_src _ _⟩
    (fun j S => ⟨ext _ S.1 S.2, by
      rw [show a₀ - 1 + ((j + 1 : ℕ) : ℤ) = a₀ - 1 + j + 1 by omega]
      exact hgood _ _ _⟩) j
  have hstable : ∀ i j : ℕ, i ≤ j → ∀ p q,
      (q ≤ a₀ - 1 + i → (S j).1.1 p q = (S i).1.1 p q) ∧
        (q ≤ a₀ - 1 + i + 1 → (S j).1.2 p q = (S i).1.2 p q) := by
    intro i j hij p q
    induction j, hij using Nat.le_induction with
    | base => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ j hij ih =>
      exact ⟨fun hq => ((hagree _ _ (S j).2 p q).1 (by omega)).trans (ih.1 hq),
        fun hq => ((hagree _ _ (S j).2 p q).2 (by omega)).trans (ih.2 hq)⟩
  let i : ℤ → ℕ := fun q => (q - a₀ + 2).toNat
  refine ⟨fun p q => (S (i q)).1.1 p q, fun p q => (S (i q)).1.2 p q, fun p q => ?_, fun p q => ?_⟩
  · have h := (S (i (q + 1))).2.1 p q (by simp only [i]; omega)
    rwa [(hstable (i q) (i (q + 1)) (by simp only [i]; omega) (p + 1) q).1
      (by simp only [i]; omega)] at h
  · have h := (S (i (q + 1))).2.2 p q (by simp only [i]; omega)
    rwa [(hstable (i q) (i (q + 1)) (by simp only [i]; omega) (p + 1) q).2
        (by simp only [i]; omega),
      (hstable (i q) (i (q + 1)) (by simp only [i]; omega) p q).1 (by simp only [i]; omega)] at h

/-- A morphism of bicomplexes vanishing below a second degree that is a quasi-isomorphism on every
column induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_total_map_of_columns_bounded_below [EnoughInjectives C]
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)] (a₀ : ℤ)
    (hK : ∀ p q, q < a₀ → IsZero ((K.X p).X q)) (hL : ∀ p q, q < a₀ → IsZero ((L.X p).X q))
    (hφ : ∀ p, QuasiIso (φ.f p)) : QuasiIso (total.map φ (ComplexShape.up ℤ)) :=
  ClassicalLanglands.DerivedTensor.quasiIso_total_map_of_dual φ fun I _ =>
    exists_dual_total_preimage_of_columns φ a₀ hK hL hφ I

end HomologicalComplex₂
