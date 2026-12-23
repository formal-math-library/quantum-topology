import Canon.Lemmas.Algebra.Homology.AlternatingCech.Cochains
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Total alternating Čech complexes commute with shifts

## Main results

* `CategoryTheory.AlternatingCech.shiftIso`: the natural comparison with the shift.
-/

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] (G : Finset ι ⥤ CochainComplex A ℤ) (k : ℤ)
  {U : Finset (Finset ι)}

/-- The identification of a shifted value with the value, as a cochain of degree `k`. -/
def unshiftFamily (s : Finset ι) :
    Cochain ((G ⋙ shiftFunctor (CochainComplex A ℤ) k).obj s) (G.obj s) k :=
  Cochain.mk fun _ _ hpq ↦ ((G.obj s).XIsoOfEq hpq).hom

/-- The identification of a value with the shifted value, as a cochain of degree `-k`. -/
def shiftFamily (s : Finset ι) :
    Cochain (G.obj s) ((G ⋙ shiftFunctor (CochainComplex A ℤ) k).obj s) (-k) :=
  Cochain.mk fun p q hpq ↦ ((G.obj s).XIsoOfEq (show p = q + k by omega)).hom

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma isNaturalFamily_unshiftFamily : IsNaturalFamily (unshiftFamily G k) := by
  intro s t h p q hpq
  obtain rfl : p + k = q := hpq
  change (G.map (homOfLE h)).f (p + k) ≫ ((G.obj t).XIsoOfEq rfl).hom =
    ((G.obj s).XIsoOfEq rfl).hom ≫ (G.map (homOfLE h)).f (p + k)
  rw [HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma δ_unshiftFamily (s : Finset ι) : δ k (k + 1) (unshiftFamily G k s) = 0 := by
  ext p q hpq
  obtain rfl : p + k + 1 = q := by omega
  rw [δ_v k (k + 1) rfl _ p (p + k + 1) hpq (p + k) (p + 1) (by omega) rfl]
  rw [Cochain.zero_v]
  change ((G.obj s).XIsoOfEq (rfl : p + k = p + k)).hom ≫ (G.obj s).d (p + k) (p + k + 1) +
    (k + 1).negOnePow • (k.negOnePow • (G.obj s).d (p + k) (p + 1 + k)) ≫
      ((G.obj s).XIsoOfEq (show p + 1 + k = p + k + 1 by omega)).hom = 0
  rw [HomologicalComplex.XIsoOfEq_hom_comp_d, Linear.units_smul_comp,
    HomologicalComplex.d_comp_XIsoOfEq_hom, smul_smul, Int.negOnePow_succ, neg_mul,
    Int.units_mul_self, Units.neg_smul, one_smul, add_neg_cancel]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma shiftFamily_comp (s : Finset ι) :
    (shiftFamily G k s).comp (unshiftFamily G k s) (neg_add_cancel k) = Cochain.ofHom (𝟙 _) := by
  ext p
  rw [Cochain.comp_v _ _ (neg_add_cancel k) p (p - k) p (by omega) (by omega), Cochain.ofHom_v]
  change ((G.obj s).XIsoOfEq (show p = p - k + k by omega)).hom ≫
    ((G.obj s).XIsoOfEq (show p - k + k = p by omega)).hom = 𝟙 ((G.obj s).X p)
  simp

variable (hU : IsUpperFamily U)

/-- **Total complexes commute with shifts.** -/
def shiftIso : (totalFunctor hU).obj (G ⋙ shiftFunctor (CochainComplex A ℤ) k) ≅
    ((totalFunctor hU).obj G)⟦k⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := (totalCochain hU (unshiftFamily G k)).v n (n + k) rfl
        inv := (totalCochain hU (shiftFamily G k)).v (n + k) n (by omega)
        hom_inv_id := by
          have h : (totalCochain hU (unshiftFamily G k)).comp (totalCochain hU (shiftFamily G k))
              (add_neg_cancel k) = Cochain.ofHom (𝟙 _) := by
            rw [totalCochain_comp, ← (totalFunctor hU).map_id, ← totalCochain_ofHom]
            congr 1
          have h' := congrArg (fun z : Cochain _ _ 0 ↦ z.v n n (add_zero n)) h
          simp only [Cochain.comp_v _ _ (add_neg_cancel k) n (n + k) n rfl (by omega),
            Cochain.ofHom_v, HomologicalComplex.id_f] at h'
          exact h'
        inv_hom_id := by
          have h : (totalCochain hU (shiftFamily G k)).comp (totalCochain hU (unshiftFamily G k))
              (neg_add_cancel k) = Cochain.ofHom (𝟙 _) := by
            rw [totalCochain_comp, ← (totalFunctor hU).map_id, ← totalCochain_ofHom]
            congr 1
            funext s
            exact shiftFamily_comp G k s
          have h' := congrArg (fun z : Cochain _ _ 0 ↦ z.v (n + k) (n + k) (add_zero _)) h
          simp only [Cochain.comp_v _ _ (neg_add_cancel k) (n + k) n (n + k) (by omega) rfl,
            Cochain.ofHom_v, HomologicalComplex.id_f] at h'
          exact h' })
    fun n m hnm ↦ by
      obtain rfl : n + 1 = m := hnm
      have h : δ k (k + 1) (totalCochain hU (unshiftFamily G k)) = 0 := by
        rw [δ_totalCochain hU rfl _ (isNaturalFamily_unshiftFamily G k), ← totalCochain_zero hU]
        congr 1
        funext s
        exact δ_unshiftFamily G k s
      have h' := congrArg (fun z : Cochain _ _ (k + 1) ↦ z.v n (n + 1 + k) (by omega)) h
      simp only [Cochain.zero_v] at h'
      rw [δ_v k (k + 1) rfl _ n (n + 1 + k) (by omega) (n + k) (n + 1) (by omega) rfl,
        Int.negOnePow_succ] at h'
      simp only [Units.smul_def, Units.val_neg, neg_smul, add_neg_eq_zero] at h'
      change (totalCochain hU (unshiftFamily G k)).v n (n + k) rfl ≫
          (k.negOnePow • ((totalFunctor hU).obj G).d (n + k) (n + 1 + k)) =
        ((totalFunctor hU).obj (G ⋙ shiftFunctor (CochainComplex A ℤ) k)).d n (n + 1) ≫
          (totalCochain hU (unshiftFamily G k)).v (n + 1) (n + 1 + k) rfl
      rw [Linear.comp_units_smul, Units.smul_def, h',
        smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

end CategoryTheory.AlternatingCech
