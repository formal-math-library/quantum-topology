/-
The tensor product of complexes of tangles is associative.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackEntries
import Canon.Lemmas.BarNatan.JonesWenzl.StackAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.SummandCorrespondence

/-!
# Associativity of the product of complexes of tangles

Both bracketings of a product of three complexes bounded above have as summands the triples of
summands of the factors, with the same signs, and `BarNatan.stackAssoc` identifies the entries.

## Main results

* `BarNatan.nonempty_stackComplex_assoc`: `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c d : ℕ}

/-- A summand of a product is determined by its upper and its lower summand. -/
theorem complexSummand_stack_ext {hc : StepsByOne sh}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} {hX : boundedAbove X}
    {hY : boundedAbove Y} {u v : ComplexSummand (stackComplex hc X Y hX hY)}
    (h₀ : upperSummand u.2.1 = upperSummand v.2.1)
    (h₁ : lowerSummand u.2.1 = lowerSummand v.2.1) : u = v := by
  obtain ⟨⟨r, hr⟩, z⟩ := u
  obtain ⟨⟨s, hs⟩, w⟩ := v
  have hzw : z.1 = w.1 := summands_ext h₀ h₁
  obtain rfl : r = s := z.2.symm.trans ((congrArg
    (fun p : ∀ i, ComplexSummand (stackFamily X Y i) => ∑ i, ((p i).1 : ℤ)) hzw).trans w.2)
  obtain rfl : z = w := Subtype.ext hzw
  rfl

/-- The inverse associativity is natural. -/
theorem stackAssoc_inv_naturality {X X' : ShiftedDotted R (c + d)} {Y Y' : ShiftedDotted R (b + c)}
    {Z Z' : ShiftedDotted R (a + b)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    stackMap (stackMap f g) h ≫ (stackAssoc X' Y' Z').inv =
      (stackAssoc X Y Z).inv ≫ stackMap f (stackMap g h) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, stackAssoc_naturality]

/-- A square composed with a square below it. -/
theorem comp_trans_hom_eq {C : Type*} [Category C] {A A' B B' D D' : C} {e : A ≅ B} {e' : A' ≅ B'}
    {f : B ≅ D} {f' : B' ≅ D'} {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'}
    (h₁ : u ≫ e'.hom = e.hom ≫ v) (h₂ : v ≫ f'.hom = f.hom ≫ w) :
    u ≫ (e' ≪≫ f').hom = (e ≪≫ f).hom ≫ w := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The signs of a triple product under associativity. -/
theorem stackAssoc_inv_naturality_signs {X X' : ShiftedDotted R (c + d)}
    {Y Y' : ShiftedDotted R (b + c)} {Z Z' : ShiftedDotted R (a + b)} (f₁ f₀ : X ⟶ X')
    (g₁ g₀ : Y ⟶ Y') (h₁ h₀ : Z ⟶ Z') (n m : ℤ) :
    (stackMap (stackMap f₁ g₀ + n • stackMap f₀ g₁) h₀ +
        (n * m) • stackMap (stackMap f₀ g₀) h₁) ≫ (stackAssoc X' Y' Z').inv =
      (stackAssoc X Y Z).inv ≫ (stackMap f₁ (stackMap g₀ h₀) +
        n • stackMap f₀ (stackMap g₁ h₀ + m • stackMap g₀ h₁)) := by
  simp only [stackMap_add_left, stackMap_zsmul_left, stackMap_add_right, stackMap_zsmul_right,
    Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.comp_add, Preadditive.comp_zsmul,
    stackAssoc_inv_naturality, smul_add, smul_smul, add_assoc]

variable (X : HomologicalComplex (Mat_ (ShiftedDotted R (c + d))) sh)
  (Y : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
  (Z : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh)

/-- The choices of a summand of each of three complexes with a given total degree. -/
abbrev TripleSummand (r : ℤ) : Type :=
  {t : ComplexSummand X × ComplexSummand Y × ComplexSummand Z //
    (t.1.1 : ℤ) + t.2.1.1 + t.2.2.1 = r}

variable {X Y Z}

/-- The stack of a triple of summands. -/
abbrev tripleObj {r : ℤ} (t : TripleSummand X Y Z r) : ShiftedDotted R (a + d) :=
  stackObj ((X.X t.1.1.1).X t.1.1.2)
    (stackObj ((Y.X t.1.2.1.1).X t.1.2.1.2) ((Z.X t.1.2.2.1).X t.1.2.2.2))

/-- The entry between two stacks of three summands. -/
def tripleEntry (r s : ℤ) (t : TripleSummand X Y Z r) (t' : TripleSummand X Y Z s) :
    tripleObj t ⟶ tripleObj t' :=
  stackMap (summandD X t.1.1 t'.1.1)
      (stackMap (summandId Y t.1.2.1 t'.1.2.1) (summandId Z t.1.2.2 t'.1.2.2)) +
    ((t.1.1.1 : ℤ).negOnePow : ℤ) • stackMap (summandId X t.1.1 t'.1.1)
      (stackEntry t.1.2.1 t'.1.2.1 t.1.2.2 t'.1.2.2)

variable {hc : StepsByOne sh}

/-- **Associativity**: both bracketings of a product of three complexes of tangles are
isomorphic. -/
theorem nonempty_stackComplex_assoc (hX : boundedAbove X) (hY : boundedAbove Y)
    (hZ : boundedAbove Z) :
    Nonempty (stackComplex hc (stackComplex hc X Y hX hY) Z (boundedAbove_stackComplex hc hX hY)
        hZ ≅
      stackComplex hc X (stackComplex hc Y Z hY hZ) hX (boundedAbove_stackComplex hc hY hZ)) := by
  classical
  refine (fun e : Nonempty _ => e.map Iso.symm) ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := TripleSummand X Y Z) (O := fun r t => tripleObj t)
    (fun r z => ⟨(upperSummand z.1, upperSummand (lowerSummand z.1).2.1,
      lowerSummand (lowerSummand z.1).2.1), by
        have h₁ := upperSummand_add_lowerSummand z
        have h₂ := upperSummand_add_lowerSummand (lowerSummand z.1).2
        change ((upperSummand z.1).1 : ℤ) + (upperSummand (lowerSummand z.1).2.1).1 +
          (lowerSummand (lowerSummand z.1).2.1).1 = r
        omega⟩)
    (fun r z => ⟨(upperSummand (upperSummand z.1).2.1, lowerSummand (upperSummand z.1).2.1,
      lowerSummand z.1), by
        have h₁ := upperSummand_add_lowerSummand z
        have h₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
        change ((upperSummand (upperSummand z.1).2.1).1 : ℤ) +
          (lowerSummand (upperSummand z.1).2.1).1 + (lowerSummand z.1).1 = r
        omega⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r z => stackSummandIso z.1 ≪≫
      stackIso (Iso.refl _) (stackSummandIso (lowerSummand z.1).2.1))
    (fun r z => stackSummandIso z.1 ≪≫
      stackIso (stackSummandIso (upperSummand z.1).2.1) (Iso.refl _) ≪≫ (stackAssoc _ _ _).symm)
    (fun r t ht => ?_) (fun r t ht => ?_) tripleEntry (fun r s hrs z w => ?_)
    (fun r s hrs z w => ?_)⟩
  · obtain ⟨h₀, h₁₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁₂
    exact Subtype.ext (summands_ext h₀ (complexSummand_stack_ext h₁ h₂))
  · obtain ⟨h₀, h₁₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁₂
    exact Subtype.ext (summands_ext (complexSummand_stack_ext h₀ h₁) h₂)
  · obtain ⟨⟨x, y, w⟩, rfl⟩ := t
    let v : AboveIndex (stackFamily Y Z) ((y.1 : ℤ) + w.1) := ⟨pairSummand y w, Fin.sum_univ_two _⟩
    by_cases h : IsZero ((stackComplex hc Y Z hY hZ).X ((y.1 : ℤ) + w.1))
    · exact (stackTop a ((X.X x.1).X x.2)).map_isZero
        ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)
    exact absurd rfl (ht ⟨pairSummand x ⟨⟨_, h⟩, v⟩,
      (Fin.sum_univ_two _).trans (add_assoc _ _ _).symm⟩)
  · obtain ⟨⟨x, y, w⟩, rfl⟩ := t
    let v : AboveIndex (stackFamily X Y) ((x.1 : ℤ) + y.1) := ⟨pairSummand x y, Fin.sum_univ_two _⟩
    by_cases h : IsZero ((stackComplex hc X Y hX hY).X ((x.1 : ℤ) + y.1))
    · exact ((stackBot d ((Z.X w.1).X w.2)).map_isZero
        ((Mat_.isZero_summand h v).of_iso (stackSummandIso v.1).symm)).of_iso
          (stackAssoc _ _ _)
    exact absurd rfl (ht ⟨pairSummand ⟨⟨_, h⟩, v⟩ w, Fin.sum_univ_two _⟩)
  · refine comp_trans_hom_eq (stackComplex_d_apply z w) ?_
    rw [stackEntry, tripleEntry]
    simp only [stackIso, Iso.refl_hom, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul, stackMap_comp,
      Category.comp_id, Category.id_comp]
    exact congrArg₂ (· + ·) (congrArg (stackMap _) (summandId_stackComplex _ _))
      (congrArg (_ • ·) (congrArg (stackMap _)
        (stackComplex_d_apply (lowerSummand z.1).2 (lowerSummand w.1).2)))
  · refine comp_trans_hom_eq (stackComplex_d_apply z w) (comp_trans_hom_eq
      (v := stackMap (stackEntry (upperSummand (upperSummand z.1).2.1)
          (upperSummand (upperSummand w.1).2.1) (lowerSummand (upperSummand z.1).2.1)
          (lowerSummand (upperSummand w.1).2.1)) (summandId Z (lowerSummand z.1) (lowerSummand w.1))
        + (((upperSummand z.1).1 : ℤ).negOnePow : ℤ) • stackMap
          (stackMap (summandId X (upperSummand (upperSummand z.1).2.1)
              (upperSummand (upperSummand w.1).2.1))
            (summandId Y (lowerSummand (upperSummand z.1).2.1)
              (lowerSummand (upperSummand w.1).2.1)))
          (summandD Z (lowerSummand z.1) (lowerSummand w.1))) ?_ ?_)
    · rw [stackEntry]
      simp only [stackIso, Iso.refl_hom, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul, stackMap_comp,
        Category.comp_id, Category.id_comp]
      exact congrArg₂ (· + ·)
        (congrArg (stackMap · _)
          (stackComplex_d_apply (upperSummand z.1).2 (upperSummand w.1).2))
        (congrArg (_ • ·) (congrArg (stackMap · _) (summandId_stackComplex _ _)))
    · have hs : (((upperSummand z.1).1 : ℤ).negOnePow : ℤ) =
          ((upperSummand (upperSummand z.1).2.1).1 : ℤ).negOnePow *
            ((lowerSummand (upperSummand z.1).2.1).1 : ℤ).negOnePow := by
        rw [← Units.val_mul, ← Int.negOnePow_add,
          upperSummand_add_lowerSummand (upperSummand z.1).2]
      rw [hs]
      exact stackAssoc_inv_naturality_signs _ _ _ _ _ _ _ _

end BarNatan

end
