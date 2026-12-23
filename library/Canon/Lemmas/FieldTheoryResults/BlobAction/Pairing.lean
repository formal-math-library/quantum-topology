/-
Chain maps out of a tensor product of chain complexes, read on homogeneous elements.
-/
import Canon.ChainFactorization.AInfinityDGModule
import Canon.Lemmas.ChainFactorization.ComplexMultiplication
import Canon.Lemmas.FieldTheoryResults.BlobAction.PairingBasic

/-!
# Pairings of graded modules

A chain map `X ⊗ Y ⟶ Z` gives a bilinear map on the graded modules of the complexes.

## Main definitions

* `FieldTheoryResults.BlobAction.totalPairing`: the bilinear map on graded modules.

## Main results

* `FieldTheoryResults.BlobAction.totalD_totalPairing`: the Leibniz rule.
* `FieldTheoryResults.BlobAction.module_assoc_iff`: associativity of an action, on elements.
-/

open CategoryTheory Limits MonoidalCategory DirectSum
open scoped TensorProduct

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction

open ChainFactorization

variable {R : Type u} [CommRing R] {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The bilinear map of a pairing on graded modules. -/
def totalPairing (f : X ⊗ Y ⟶ Z) : totalModule X →ₗ[R] totalModule Y →ₗ[R] totalModule Z :=
  DirectSum.toModule R ℕ _ fun p => LinearMap.flip (DirectSum.toModule R ℕ _ fun q =>
    LinearMap.flip ((pairing f (rfl : p + q = p + q)).compr₂
      (DirectSum.lof R ℕ (fun n => Z.X n) (p + q))))

/-- The bilinear map on homogeneous elements. -/
theorem totalPairing_lof (f : X ⊗ Y ⟶ Z) {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : Y.X q) :
    totalPairing f (lof R ℕ (fun p => X.X p) p x) (lof R ℕ (fun q => Y.X q) q y) =
      lof R ℕ (fun n => Z.X n) n (pairing f h x y) := by
  subst h
  simp [totalPairing, DirectSum.toModule_lof]

/-- The product of a differential graded algebra is the bilinear map of its multiplication. -/
theorem totalMul_eq_totalPairing (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) :
    totalMul A = totalPairing (MonObj.mul (X := A.X)) := rfl

/-- The sign of the degree on a graded module. -/
def parity (X : ChainComplex (ModuleCat.{u} R) ℕ) : totalModule X →ₗ[R] totalModule X :=
  DirectSum.toModule R ℕ _ fun p => (-1 : R) ^ p • DirectSum.lof R ℕ (fun p => X.X p) p

/-- The sign of the degree on a homogeneous element. -/
theorem parity_lof {p : ℕ} (x : X.X p) :
    parity X (lof R ℕ (fun p => X.X p) p x) = (-1 : R) ^ p • lof R ℕ (fun p => X.X p) p x := by
  simp [parity, DirectSum.toModule_lof]

/-- The differential on a homogeneous element. -/
theorem totalD_lof {p : ℕ} (x : X.X p) :
    totalD X (lof R ℕ (fun p => X.X p) p x) =
      lof R ℕ (fun p => X.X p) (p - 1) ((X.d p (p - 1)).hom x) := by
  simp [totalD, DirectSum.toModule_lof]

/-- The Leibniz rule on graded modules. -/
theorem totalD_totalPairing (f : X ⊗ Y ⟶ Z) (a : totalModule X) (b : totalModule Y) :
    totalD Z (totalPairing f a b) =
      totalPairing f (totalD X a) b + totalPairing f (parity X a) (totalD Y b) := by
  suffices key : (totalPairing f).compr₂ (totalD Z) =
      (totalPairing f) ∘ₗ totalD X + ((totalPairing f) ∘ₗ parity X).compl₂ (totalD Y) from
    congr($key a b)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
    DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.add_apply,
    LinearMap.compl₂_apply, totalD_lof, parity_lof, map_smul, LinearMap.smul_apply]
  obtain ⟨n, hn⟩ : ∃ n, p + q = n := ⟨_, rfl⟩
  rw [totalPairing_lof f hn, totalD_lof]
  rcases n with _ | m
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simp
  · rw [Nat.add_sub_cancel, pairing_leibniz f hn rfl, map_add, map_smul]
    congr 1
    · split_ifs with hp
      · rw [totalPairing_lof f hp]
      · obtain rfl : p = 0 := by omega
        simp
    · congr 1
      split_ifs with hq
      · rw [totalPairing_lof f hq]
      · obtain rfl : q = 0 := by omega
        simp

/-- An action is associative exactly when it is on homogeneous elements. -/
theorem module_assoc_iff {A M : ChainComplex (ModuleCat.{u} R) ℕ} (μ : A ⊗ A ⟶ A)
    (act : A ⊗ M ⟶ M) :
    (μ ▷ M) ≫ act = (α_ A A M).hom ≫ (A ◁ act) ≫ act ↔
      ∀ {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n) x y (z : M.X r),
        pairing act h (pairing μ (rfl : p + q = p + q) x y) z =
          pairing act h' x (pairing act (rfl : q + r = q + r) y z) := by
  have hl : ∀ {p q r n : ℕ} (h : p + q + r = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
          (curriedTensor (ModuleCat R)) A A M (.down ℕ) (.down ℕ) p q r n h ≫ (μ ▷ M).f n =
        ((HomologicalComplex.ιTensorObj A A p q (p + q) rfl ≫ μ.f (p + q)) ▷ M.X r) ≫
          HomologicalComplex.ιTensorObj A M (p + q) r n h := fun {p q r n} h => by
    rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h,
      Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc]
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap μ (𝟙 M) (curriedTensor _) (.down ℕ)
      (p + q) r n h).trans ?_
    simp
  have hr : ∀ {p q r n : ℕ} (h : (ComplexShape.down ℕ).r (.down ℕ) (.down ℕ)
      (.down ℕ) (.down ℕ) (p, q, r) = n) (h' : p + (q + r) = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
          (curriedTensor (ModuleCat R)) A A M (.down ℕ) (.down ℕ) p q r n h ≫
            (α_ A A M).hom.f n ≫ (A ◁ act).f n =
        (α_ (A.X p) (A.X q) (M.X r)).hom ≫
          (A.X p ◁ (HomologicalComplex.ιTensorObj A M q r (q + r) rfl ≫ act.f (q + r))) ≫
            HomologicalComplex.ιTensorObj A M p (q + r) n h' := fun {p q r n} h h' => by
    rw [associator_hom_f, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
    congr 1
    rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ (ComplexShape.down ℕ) _ _ p q r (q + r) n
      rfl h', MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 A) act (curriedTensor _) (.down ℕ)
      p (q + r) n h').trans ?_
    simp
  constructor
  · intro e p q r n h h' x y z
    have e' := congrArg (fun φ => HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
      (curriedTensor (ModuleCat R)) A A M (.down ℕ) (.down ℕ) p q r n h ≫
        HomologicalComplex.Hom.f φ n) e
    simp only [HomologicalComplex.comp_f] at e'
    rw [← Category.assoc, hl h, ← Category.assoc ((α_ A A M).hom.f n),
      ← Category.assoc _ ((α_ A A M).hom.f n ≫ (A ◁ act).f n), hr h h'] at e'
    exact congr(ModuleCat.Hom.hom $e' ((x ⊗ₜ y) ⊗ₜ z))
  · intro H
    ext n : 1
    apply HomologicalComplex.mapBifunctor₁₂.hom_ext
    intro p q r h
    have hqr : p + (q + r) = n := (add_assoc p q r).symm.trans h
    simp only [HomologicalComplex.comp_f]
    conv_rhs => rw [← Category.assoc ((α_ A A M).hom.f n), ← Category.assoc]
    rw [← Category.assoc, hl h, hr h hqr]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply TensorProduct.ext
    ext x y z
    exact H h hqr x y z

end FieldTheoryResults.BlobAction

end
