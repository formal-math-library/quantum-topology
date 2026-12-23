/-
Modules on the affine line with the coordinate of weight one.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.LineModel

/-!
# Equivariant sheaves on the affine line

Let the torus act on the affine line so that the coordinate has weight one.  A module on this line
is a family of complex vector spaces, one for each weight, with compatible maps from lower weights
to higher ones, the multiplications by the powers of the coordinate.

## Main definitions

* `Checks.LineModules.lineEquivalence`: modules on the line are functors from the ordered set of
  the integers to vector spaces.
-/

open CategoryTheory LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace Checks.LineModules

/-- The coefficient of a homogeneous function on the line. -/
def coefficient {A B : weightOneLine.Site} (f : A ⟶ B) : ℂ :=
  (f.1 : Polynomial ℂ).coeff (B.wt - A.wt).toNat

/-- A homogeneous function of weight `d ≥ 0` is a multiple of the power `d` of the coordinate. -/
theorem coe_eq_monomial {A B : weightOneLine.Site} (f : A ⟶ B) (h : A.wt ≤ B.wt) :
    (f.1 : Polynomial ℂ) = Polynomial.monomial (B.wt - A.wt).toNat (coefficient f) :=
  (mem_piece_weightOneLine.1 f.2.1).trans (if_pos (sub_nonneg.2 h))

/-- There are no functions of negative weight. -/
theorem eq_zero_of_not_le {A B : weightOneLine.Site} (f : A ⟶ B) (h : ¬A.wt ≤ B.wt) : f = 0 :=
  Subtype.ext ((mem_piece_weightOneLine.1 f.2.1).trans (if_neg fun h' => h (sub_nonneg.1 h')))

/-- The coefficient of a composite. -/
theorem coefficient_comp {A B D : weightOneLine.Site} (f : A ⟶ B) (g : B ⟶ D) (h : A.wt ≤ B.wt)
    (h' : B.wt ≤ D.wt) : coefficient (f ≫ g) = coefficient f * coefficient g := by
  have hfg : ((f ≫ g).1 : Polynomial ℂ) = f.1 * g.1 := Site.compVal_eq f.2.2 g.1 le_rfl
  rw [coefficient, hfg, coe_eq_monomial f h, coe_eq_monomial g h', Polynomial.monomial_mul_monomial,
    show (B.wt - A.wt).toNat + (D.wt - B.wt).toNat = (D.wt - A.wt).toNat by omega,
    Polynomial.coeff_monomial_same]

/-- The power of the coordinate that leads from one weight to a higher one. -/
def power {a b : ℤ} (h : a ≤ b) : lineAt a ⟶ lineAt b :=
  ⟨(Polynomial.monomial (b - a).toNat 1 : Polynomial ℂ),
    mem_piece_weightOneLine.2 (by rw [if_pos (sub_nonneg.2 h), Polynomial.coeff_monomial_same]),
    fun h' => absurd le_rfl h'⟩

/-- The power of the coordinate that leads from one weight to a higher one has coefficient one. -/
theorem coefficient_power {a b : ℤ} (h : a ≤ b) : coefficient (power h) = 1 :=
  Polynomial.coeff_monomial_same _ _

/-- Every homogeneous function is a multiple of a power of the coordinate. -/
theorem eq_smul_power {a b : ℤ} (f : lineAt a ⟶ lineAt b) (h : a ≤ b) :
    f = coefficient f • power h :=
  Subtype.ext ((coe_eq_monomial f h).trans
    (by
      show _ = coefficient f • (Polynomial.monomial (b - a).toNat 1 : Polynomial ℂ)
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]))

/-- The powers of the coordinate, as a functor from the ordered set of the weights. -/
def powers : ℤ ⥤ weightOneLine.Site where
  obj := lineAt
  map f := power f.le
  map_id a := Subtype.ext (by
    show (Polynomial.monomial (a - a).toNat 1 : Polynomial ℂ) = 1
    simp)
  map_comp {a b c} f g := by
    rw [eq_smul_power (power f.le ≫ power g.le) (f.le.trans g.le), coefficient_comp _ _ f.le g.le,
      coefficient_power, coefficient_power, one_mul, one_smul]

/-- The coefficient is linear. -/
theorem coefficient_smul_add {A B : weightOneLine.Site} (r : ℂ) (f g : A ⟶ B) :
    coefficient (r • f + g) = r * coefficient f + coefficient g := by
  show ((r • f.1 + g.1 : Polynomial ℂ)).coeff _ = _
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  rfl

/-- The identity, which is the constant function one, has coefficient one. -/
theorem coefficient_id (A : weightOneLine.Site) : coefficient (𝟙 A) = 1 := by
  show (1 : Polynomial ℂ).coeff (A.wt - A.wt).toNat = 1
  simp

/-- Modules take zero to zero. -/
theorem map_zero_line (M : weightOneLine.Modules) {A B : weightOneLine.Site} :
    M.obj.map (0 : A ⟶ B) = 0 := by
  have h := M.property (1 : ℂ) (0 : A ⟶ B) 0
  rwa [smul_zero, add_zero, one_smul, left_eq_add] at h

/-- The module on the line with given vector spaces and given multiplications by the powers of the
coordinate. -/
def ofFunctor : (ℤ ⥤ ModuleCat.{0} ℂ) ⥤ weightOneLine.Modules where
  obj F :=
    { obj :=
        { obj := fun A => F.obj A.wt
          map := fun {A B} f =>
            if h : A.wt ≤ B.wt then coefficient f • F.map (homOfLE h) else 0
          map_id := fun A => by
            rw [dif_pos le_rfl, coefficient_id, one_smul]
            exact F.map_id A.wt
          map_comp := fun {A B D} f g => by
            by_cases h : A.wt ≤ B.wt
            · by_cases h' : B.wt ≤ D.wt
              · rw [dif_pos h, dif_pos h', dif_pos (h.trans h'), coefficient_comp f g h h',
                  Linear.smul_comp, Linear.comp_smul, smul_smul, ← F.map_comp]
                rfl
              · rw [eq_zero_of_not_le g h', Limits.comp_zero, dif_neg h', Limits.comp_zero]
                split_ifs
                · rw [show coefficient (0 : A ⟶ D) = 0 from Polynomial.coeff_zero _, zero_smul]
                · rfl
            · rw [eq_zero_of_not_le f h, Limits.zero_comp, dif_neg h, Limits.zero_comp]
              split_ifs
              · rw [show coefficient (0 : A ⟶ D) = 0 from Polynomial.coeff_zero _, zero_smul]
              · rfl }
      property := fun A B r f g => by
        by_cases h : A.wt ≤ B.wt
        · simp only [dif_pos h, coefficient_smul_add, add_smul, mul_smul]
        · simp only [dif_neg h, smul_zero, add_zero] }
  map φ := ObjectProperty.homMk
    { app := fun A => φ.app A.wt
      naturality := fun A B f => by
        by_cases h : A.wt ≤ B.wt
        · simp only [dif_pos h, Linear.smul_comp, Linear.comp_smul, φ.naturality]
        · simp only [dif_neg h, Limits.zero_comp, Limits.comp_zero] }

/-- **Modules on the affine line** whose coordinate has weight one are functors from the ordered set
of the weights to vector spaces: the coordinate raises weights. -/
def lineEquivalence : weightOneLine.Modules ≌ (ℤ ⥤ ModuleCat.{0} ℂ) where
  functor := ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj powers
  inverse := ofFunctor
  unitIso := NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun A => Iso.refl (M.obj.obj A)) fun {A B} f => by
      obtain ⟨u, a⟩ := A
      obtain ⟨v, b⟩ := B
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      by_cases h : a ≤ b
      · refine Eq.trans ?_ (dif_pos h).symm
        have h' := M.property (coefficient f) (power h) 0
        rw [add_zero, map_zero_line, add_zero] at h'
        exact (congrArg M.obj.map (eq_smul_power f h)).trans h'
      · refine Eq.trans ?_ (dif_neg h).symm
        rw [eq_zero_of_not_le f h, map_zero_line]
        rfl))
  counitIso := NatIso.ofComponents fun F =>
    NatIso.ofComponents (fun w => Iso.refl (F.obj w)) fun {a b} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (dif_pos f.le).trans
        ((congrArg (· • F.map f) (coefficient_power f.le)).trans (one_smul ℂ _))

end Checks.LineModules
