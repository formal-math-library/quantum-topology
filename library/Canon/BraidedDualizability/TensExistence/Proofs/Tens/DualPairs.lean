/-
Units and counits on labels, and their exchange of a functor with its reversal.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CompositeRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ReverseProduct

/-!
# Units and counits on labels

A bimodule category `K` from vector spaces to a product `P` of `C.mulOpposite` and `C` gives a
unit `𝟙 ⟶ C.mulOpposite ⊗ C` on labels, and, read over the opposites, a counit.

* `BraidedDualizability.TensBridge.LabelData.unitHom`, `counitHom`: the two morphisms.
* `BraidedDualizability.TensBridge.LabelData.unitHom_exchange`, `counitHom_exchange`: they
  exchange the label of a bimodule category with that of the reversed one.
* `BraidedDualizability.TensBridge.LabelData.leftUnitComparison`, `rightUnitComparison`: the
  identifications with products with vector spaces, natural in bimodule categories.
* `BraidedDualizability.TensBridge.LabelData.unitHom_leftSection`, `unitHom_rightSection`,
  `counitHom_leftSection`, `counitHom_rightSection`: restrictions along the two factors.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H)

namespace LabelData

variable {C D E E₁ E₂ : TensCat k}
  {ω : BimodCatB (BrTensCat.vect k).toTensCat.mulOpposite (BrTensCat.vect k).toTensCat}

/-- The unit given by a bimodule category from vector spaces to a product. -/
def unitHom (P : TensCat.Product C.mulOpposite C E)
    (K : BimodCatB (BrTensCat.vect k).toTensCat E) : 𝟙_ H ⟶ L.obj C.mulOpposite ⊗ L.obj C :=
  L.unitIso.hom ≫ L.hom K ≫ (L.prodIso P).inv

/-- The counit given by a bimodule category from vector spaces to a product, read over the
opposites and followed by a bimodule category `ω` back to vector spaces. -/
def counitHom (P : TensCat.Product C.mulOpposite C E)
    (K : BimodCatB (BrTensCat.vect k).toTensCat E)
    (ω : BimodCatB (BrTensCat.vect k).toTensCat.mulOpposite (BrTensCat.vect k).toTensCat) :
    L.obj C ⊗ L.obj C.mulOpposite ⟶ 𝟙_ H :=
  (L.prodIso (reverseProduct P)).hom ≫ L.hom (reverse K) ≫ L.hom ω ≫ L.unitIso.inv

/-- Labels turn equalities of composites into equalities of reversed composites. -/
theorem hom_reverse_comp {A B B' X : TensCat k} {M : BimodCatB A B} {N : BimodCatB B X}
    {M' : BimodCatB A B'} {N' : BimodCatB B' X} (h : L.hom M ≫ L.hom N = L.hom M' ≫ L.hom N') :
    L.hom (reverse N) ≫ L.hom (reverse M) = L.hom (reverse N') ≫ L.hom (reverse M') := by
  obtain ⟨Q, ⟨c⟩⟩ := exists_bimodComposite M N
  obtain ⟨Q', ⟨c'⟩⟩ := exists_bimodComposite M' N'
  obtain ⟨r⟩ := nonempty_composite_reverse c
  obtain ⟨r'⟩ := nonempty_composite_reverse c'
  rw [← L.hom_composite c, ← L.hom_composite c'] at h
  rw [← L.hom_composite r, ← L.hom_composite r']
  exact L.hom_reverse_congr h

variable {PC : TensCat.Product C.mulOpposite C E} {KC : BimodCatB (BrTensCat.vect k).toTensCat E}
  {PD : TensCat.Product D.mulOpposite D E₁} {KD : BimodCatB (BrTensCat.vect k).toTensCat E₁}
  {P₂ : TensCat.Product D.mulOpposite C E₂} {I : BimodCatB D.mulOpposite D.mulOpposite}
  {J : BimodCatB C C} {M : BimodCatB D C} {G : BimodCatB E₁ E₂} {G' : BimodCatB E E₂}

/-- The unit exchanges a bimodule category with its reversal. -/
theorem unitHom_exchange (hI : L.hom I = 𝟙 _) (hJ : L.hom J = 𝟙 _)
    (eG : BimodCatB.ExternalProduct I M PD P₂ G)
    (eG' : BimodCatB.ExternalProduct (reverse M) J PC P₂ G')
    (h : L.hom KD ≫ L.hom G = L.hom KC ≫ L.hom G') :
    L.unitHom PD KD ≫ L.obj D.mulOpposite ◁ L.hom M =
      L.unitHom PC KC ≫ L.hom (reverse M) ▷ L.obj C := by
  have h₁ := L.prodIso_natural eG
  have h₂ := L.prodIso_natural eG'
  rw [hI, id_tensorHom] at h₁
  rw [hJ, tensorHom_id] at h₂
  rw [← cancel_mono (L.prodIso P₂).hom]
  simp only [unitHom, Category.assoc, h₁, h₂, Iso.inv_hom_id_assoc]
  rw [h]

/-- The counit exchanges a bimodule category with its reversal. -/
theorem counitHom_exchange (hI : L.hom I = 𝟙 _) (hJ : L.hom J = 𝟙 _)
    (eG : BimodCatB.ExternalProduct I M PD P₂ G)
    (eG' : BimodCatB.ExternalProduct (reverse M) J PC P₂ G')
    (h : L.hom KD ≫ L.hom G = L.hom KC ≫ L.hom G') :
    L.hom M ▷ L.obj C.mulOpposite ≫ L.counitHom PC KC ω =
      L.obj D ◁ L.hom (reverse M) ≫ L.counitHom PD KD ω := by
  obtain ⟨r⟩ := nonempty_externalProduct_reverse eG
  obtain ⟨r'⟩ := nonempty_externalProduct_reverse eG'
  have hI' : L.hom (reverse I) = 𝟙 (L.obj D) :=
    (L.hom_reverse_congr (hI.trans (L.hom_regular D.mulOpposite).symm)).trans (L.hom_regular D)
  have hJ' : L.hom (reverse J) = 𝟙 (L.obj C.mulOpposite) :=
    (L.hom_reverse_congr (hJ.trans (L.hom_regular C).symm)).trans (L.hom_regular C.mulOpposite)
  have h₁ : L.obj D ◁ L.hom (reverse M) ≫ (L.prodIso (reverseProduct PD)).hom =
      (L.prodIso (reverseProduct P₂)).hom ≫ L.hom (reverse G) := by
    rw [← id_tensorHom, ← hI']
    exact L.prodIso_natural r
  have h₂ : L.hom M ▷ L.obj C.mulOpposite ≫ (L.prodIso (reverseProduct PC)).hom =
      (L.prodIso (reverseProduct P₂)).hom ≫ L.hom (reverse G') := by
    rw [← tensorHom_id, ← hJ']
    exact L.prodIso_natural r'
  have h' := L.hom_reverse_comp h
  simp only [counitHom]
  calc
    _ = (L.prodIso (reverseProduct P₂)).hom ≫ (L.hom (reverse G') ≫ L.hom (reverse KC)) ≫
        L.hom ω ≫ L.unitIso.inv := by
      rw [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))
    _ = (L.prodIso (reverseProduct P₂)).hom ≫ (L.hom (reverse G) ≫ L.hom (reverse KD)) ≫
        L.hom ω ≫ L.unitIso.inv := by rw [h']
    _ = _ := by
      rw [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))

/-- The identification of a tensor category with its product with vector spaces on the left. -/
def leftUnitComparison {A : TensCat k}
    (U : TensCat.Product (BrTensCat.vect k).toTensCat A A) : L.obj A ≅ L.obj A :=
  (λ_ (L.obj A)).symm ≪≫ whiskerRightIso L.unitIso (L.obj A) ≪≫ L.prodIso U

/-- The identification of a tensor category with its product with vector spaces on the right. -/
def rightUnitComparison {A : TensCat k}
    (U : TensCat.Product A (BrTensCat.vect k).toTensCat A) : L.obj A ≅ L.obj A :=
  (ρ_ (L.obj A)).symm ≪≫ whiskerLeftIso (L.obj A) L.unitIso ≪≫ L.prodIso U

/-- The comparison on the left is natural in bimodule categories. -/
theorem leftUnitComparison_natural {A B : TensCat k}
    {UA : TensCat.Product (BrTensCat.vect k).toTensCat A A}
    {UB : TensCat.Product (BrTensCat.vect k).toTensCat B B}
    {I : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    {M Q : BimodCatB A B} (hI : L.hom I = 𝟙 _)
    (e : BimodCatB.ExternalProduct I M UA UB Q) (hQ : L.hom Q = L.hom M) :
    (L.leftUnitComparison UA).hom ≫ L.hom M = L.hom M ≫ (L.leftUnitComparison UB).hom := by
  have h := L.prodIso_natural e
  rw [hI, id_tensorHom, hQ] at h
  simp only [leftUnitComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← h, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The comparison on the right is natural in bimodule categories. -/
theorem rightUnitComparison_natural {A B : TensCat k}
    {UA : TensCat.Product A (BrTensCat.vect k).toTensCat A}
    {UB : TensCat.Product B (BrTensCat.vect k).toTensCat B}
    {I : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    {M Q : BimodCatB A B} (hI : L.hom I = 𝟙 _)
    (e : BimodCatB.ExternalProduct M I UA UB Q) (hQ : L.hom Q = L.hom M) :
    (L.rightUnitComparison UA).hom ≫ L.hom M = L.hom M ≫ (L.rightUnitComparison UB).hom := by
  have h := L.prodIso_natural e
  rw [hI, tensorHom_id, hQ] at h
  simp only [rightUnitComparison, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← h, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

variable {R : BimodCatB E C} {R' : BimodCatB E C.mulOpposite}

/-- The unit restricted along the second factor. -/
theorem unitHom_leftSection {U : TensCat.Product (BrTensCat.vect k).toTensCat C C}
    {q : BimodCatB C.mulOpposite (BrTensCat.vect k).toTensCat}
    {X : BimodCatB (BrTensCat.vect k).toTensCat C} {J : BimodCatB C C} (hJ : L.hom J = 𝟙 _)
    (e : BimodCatB.ExternalProduct q J PC U R) (h : L.hom KC ≫ L.hom R = L.hom X) :
    L.unitHom PC KC ≫ (L.hom q ≫ L.unitIso.inv) ▷ L.obj C ≫ (λ_ (L.obj C)).hom =
      L.unitIso.hom ≫ L.hom X ≫ (L.leftUnitComparison U).inv := by
  have h₁ := L.prodIso_natural e
  rw [hJ, tensorHom_id, ← Iso.eq_comp_inv] at h₁
  rw [← h, comp_whiskerRight, h₁]
  simp [unitHom, leftUnitComparison]

/-- The unit restricted along the first factor. -/
theorem unitHom_rightSection
    {U : TensCat.Product C.mulOpposite (BrTensCat.vect k).toTensCat C.mulOpposite}
    {q : BimodCatB C (BrTensCat.vect k).toTensCat}
    {X : BimodCatB (BrTensCat.vect k).toTensCat C.mulOpposite}
    {I : BimodCatB C.mulOpposite C.mulOpposite} (hI : L.hom I = 𝟙 _)
    (e : BimodCatB.ExternalProduct I q PC U R') (h : L.hom KC ≫ L.hom R' = L.hom X) :
    L.unitHom PC KC ≫ L.obj C.mulOpposite ◁ (L.hom q ≫ L.unitIso.inv) ≫
        (ρ_ (L.obj C.mulOpposite)).hom =
      L.unitIso.hom ≫ L.hom X ≫ (L.rightUnitComparison U).inv := by
  have h₁ := L.prodIso_natural e
  rw [hI, id_tensorHom, ← Iso.eq_comp_inv] at h₁
  rw [← h, MonoidalCategory.whiskerLeft_comp, h₁]
  simp [unitHom, rightUnitComparison]

/-- The counit restricted along the second factor. -/
theorem counitHom_leftSection
    {U : TensCat.Product (BrTensCat.vect k).toTensCat C.mulOpposite C.mulOpposite}
    {p : BimodCatB (BrTensCat.vect k).toTensCat C} {J : BimodCatB C.mulOpposite C.mulOpposite}
    {S : BimodCatB C.mulOpposite E.mulOpposite}
    {q : BimodCatB C.mulOpposite (BrTensCat.vect k).toTensCat} (hJ : L.hom J = 𝟙 _)
    (e : BimodCatB.ExternalProduct p J U (reverseProduct PC) S)
    (h : L.hom S ≫ L.hom (reverse KC) ≫ L.hom ω = L.hom q) :
    (λ_ (L.obj C.mulOpposite)).inv ≫ (L.unitIso.hom ≫ L.hom p) ▷ L.obj C.mulOpposite ≫
        L.counitHom PC KC ω =
      (L.leftUnitComparison U).hom ≫ L.hom q ≫ L.unitIso.inv := by
  have h₁ : L.hom p ▷ L.obj C.mulOpposite ≫ (L.prodIso (reverseProduct PC)).hom =
      (L.prodIso U).hom ≫ L.hom S := by
    rw [← tensorHom_id, ← hJ]
    exact L.prodIso_natural e
  rw [← h, comp_whiskerRight_assoc]
  simp only [counitHom, leftUnitComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

/-- The counit restricted along the first factor. -/
theorem counitHom_rightSection {U : TensCat.Product C (BrTensCat.vect k).toTensCat C}
    {p : BimodCatB (BrTensCat.vect k).toTensCat C.mulOpposite} {I : BimodCatB C C}
    {S : BimodCatB C E.mulOpposite} {q : BimodCatB C (BrTensCat.vect k).toTensCat}
    (hI : L.hom I = 𝟙 _) (e : BimodCatB.ExternalProduct I p U (reverseProduct PC) S)
    (h : L.hom S ≫ L.hom (reverse KC) ≫ L.hom ω = L.hom q) :
    (ρ_ (L.obj C)).inv ≫ L.obj C ◁ (L.unitIso.hom ≫ L.hom p) ≫ L.counitHom PC KC ω =
      (L.rightUnitComparison U).hom ≫ L.hom q ≫ L.unitIso.inv := by
  have h₁ : L.obj C ◁ L.hom p ≫ (L.prodIso (reverseProduct PC)).hom =
      (L.prodIso U).hom ≫ L.hom S := by
    rw [← id_tensorHom, ← hI]
    exact L.prodIso_natural e
  rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [counitHom, rightUnitComparison, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

end LabelData

end BraidedDualizability.TensBridge
