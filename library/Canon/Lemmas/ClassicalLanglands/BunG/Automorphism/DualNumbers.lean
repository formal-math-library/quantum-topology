/-
Functions on the product of a scheme with the spectrum of the dual numbers.
-/
import Canon.ClassicalLanglands.Deformation
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackSections
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Functions on a product with the spectrum of the dual numbers

If `Z` is the product of a quasi-compact quasi-separated scheme `W` with `Spec k[ε]` over a field
`k`, every function on `Z` is `a + ε b` for unique functions `a`, `b` on `W`.

## Main definitions

* `ClassicalLanglands.epsilonFunction`: the function `ε` of a map to `Spec k[ε]`.

## Main results

* `ClassicalLanglands.bijective_dualNumberExpansion`: the expansion.
* `ClassicalLanglands.epsilonFunction_comp_squareZeroPoint`: `ε` vanishes on the closed point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k] {W W' Z : Over (Spec (CommRingCat.of k))}

/-- The function `ε` of a map to the spectrum of the dual numbers. -/
def epsilonFunction (τ : Z ⟶ squareZeroBase k k) : globalFunctions Z :=
  overMap τ.left (Over.w τ) le_top (toSpecSections (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1))

/-- The function `ε` has square zero. -/
theorem epsilonFunction_mul_self (τ : Z ⟶ squareZeroBase k k) :
    epsilonFunction τ * epsilonFunction τ = 0 := by
  rw [epsilonFunction, ← map_mul, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero]

/-- The function `ε` of a composite is the pullback of `ε`. -/
theorem globalMap_epsilonFunction (f : W ⟶ Z) (τ : Z ⟶ squareZeroBase k k) :
    globalMap f (epsilonFunction τ) = epsilonFunction (f ≫ τ) :=
  overMap_comp τ.left (Over.w τ) f.left (Over.w f) le_top le_top _

/-- The function `ε` vanishes on the closed point. -/
theorem epsilonFunction_comp_squareZeroPoint (f : W ⟶ pointBase k) :
    epsilonFunction (f ≫ squareZeroPoint k k) = 0 := by
  have h := congrArg (fun φ ↦ φ.hom (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))
  have h0 : epsilonFunction (squareZeroPoint k k) = 0 := by
    refine Eq.trans ?_ (h.symm.trans
      ((congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (TrivSqZeroExt.fst_inr k (1 : k))).trans
        (map_zero _)))
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [← globalMap_epsilonFunction, h0, map_zero]

/-- The map `(a, b) ↦ a + ε b`. -/
def dualNumberExpansion (π : Z ⟶ W) (τ : Z ⟶ squareZeroBase k k)
    (p : globalFunctions W × globalFunctions W) : globalFunctions Z :=
  globalMap π p.1 + epsilonFunction τ * globalMap π p.2

/-- Functions on the product with the dual numbers are the tensor product with them. -/
theorem bijective_lift_globalMap [CompactSpace W.left] [QuasiSeparatedSpace W.left] :
    Function.Bijective (Algebra.TensorProduct.lift (globalMap (fst W (squareZeroBase k k)))
      ((globalMap (snd W (squareZeroBase k k))).comp (toSpecSections (TrivSqZeroExt k k)))
      fun _ _ ↦ Commute.all _ _) := by
  let S := squareZeroBase k k
  let A := globalFunctions W
  let B := globalFunctions (W ⊗ S)
  have hflat : Flat S.hom := by
    rw [show S.hom = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) from rfl,
      Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec _))
  have H : IsPullback (fst W S).left (snd W S).left W.hom S.hom :=
    IsPullback.of_hasPullback W.hom S.hom
  have hp := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := ⊤) le_top le_top
    (UY := ⊤) (inf_top_eq _).symm).1 (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H _ _ _
      (isAffineOpen_top _) (isAffineOpen_top _) CompactSpace.isCompact_univ
      (isQuasiSeparated_univ_iff.mpr ‹_›))
  refine Algebra.TensorProduct.bijective_lift_of_isPushout (C := B) _ _ ?_
  refine hp.of_iso (Scheme.ΓSpecIso (.of k)) (Iso.refl _)
    (Scheme.ΓSpecIso (.of (TrivSqZeroExt k k))) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  · have hn : CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) ≫
        (Scheme.ΓSpecIso (.of (TrivSqZeroExt k k))).inv =
          (Scheme.ΓSpecIso (.of k)).inv ≫ S.hom.appLE ⊤ ⊤ le_top := by
      rw [show S.hom.appLE ⊤ ⊤ le_top = S.hom.appTop by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl]
      exact Scheme.ΓSpecIso_inv_naturality _
    rw [← Iso.eq_comp_inv, Category.assoc, hn, Iso.hom_inv_id_assoc]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm

/-- Every function on the product with `Spec k[ε]` is `a + ε b` for unique `a`, `b`. -/
theorem bijective_dualNumberExpansion [CompactSpace W.left] [QuasiSeparatedSpace W.left]
    (π : Z ⟶ W) (τ : Z ⟶ squareZeroBase k k) [IsIso (lift π τ)] :
    Function.Bijective (dualNumberExpansion π τ) := by
  let q := Algebra.TensorProduct.lift (globalMap (fst W (squareZeroBase k k)))
    ((globalMap (snd W (squareZeroBase k k))).comp (toSpecSections (TrivSqZeroExt k k)))
    fun _ _ ↦ Commute.all _ _
  let m : globalFunctions W × globalFunctions W → globalFunctions W ⊗[k] TrivSqZeroExt k k :=
    fun p ↦ p.1 ⊗ₜ 1 + p.2 ⊗ₜ TrivSqZeroExt.inr 1
  have hm : Function.Bijective m := by
    let c : globalFunctions W ⊗[k] TrivSqZeroExt k k → globalFunctions W × globalFunctions W :=
      fun z ↦ (TensorProduct.rid k (globalFunctions W) ((TrivSqZeroExt.fstHom k k k).toLinearMap.lTensor _ z),
        TensorProduct.rid k (globalFunctions W) ((TrivSqZeroExt.sndHom k k).lTensor _ z))
    refine Function.bijective_iff_has_inverse.2 ⟨c, fun p ↦ ?_, fun z ↦ ?_⟩
    · simp [m, c]
    · have hc : ∀ x y, c (x + y) = c x + c y := fun x y ↦ by simp [c]
      have hadd : ∀ x y, m (x + y) = m x + m y := fun x y ↦ by
        simp only [m, Prod.fst_add, Prod.snd_add, add_tmul]; abel
      induction z with
      | zero => simp [m, c]
      | add x y hx hy => rw [hc, hadd, hx, hy]
      | tmul a d =>
        simp only [m, c, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply, TensorProduct.smul_tmul,
          ← tmul_add]
        congr 1
        exact TrivSqZeroExt.ext (by simp) (by simp)
  have e : dualNumberExpansion π τ = globalMap (lift π τ) ∘ q ∘ m := by
    funext p
    have h₁ : globalMap (lift π τ) (globalMap (fst W _) p.1) = globalMap π p.1 := by
      rw [← globalMap_comp, lift_fst]
    have h₂ : globalMap (lift π τ) (globalMap (fst W _) p.2) = globalMap π p.2 := by
      rw [← globalMap_comp, lift_fst]
    have h₃ : globalMap (lift π τ) (epsilonFunction (snd W _)) = epsilonFunction τ := by
      rw [globalMap_epsilonFunction, lift_snd]
    simp only [Function.comp_apply, m, q, map_add, Algebra.TensorProduct.lift_tmul, map_one,
      mul_one, AlgHom.comp_apply, map_mul]
    rw [h₁, h₂, show globalMap (snd W (squareZeroBase k k))
      (toSpecSections _ (TrivSqZeroExt.inr 1)) = epsilonFunction (snd W _) from rfl, h₃]
    rw [dualNumberExpansion, mul_comm]
  rw [e]
  exact (bijective_globalMap _).comp (bijective_lift_globalMap.comp hm)

/-- Multiplying `a` by `ε` is injective. -/
theorem eq_of_epsilonFunction_mul_eq [CompactSpace W.left] [QuasiSeparatedSpace W.left]
    (π : Z ⟶ W) (τ : Z ⟶ squareZeroBase k k) [IsIso (lift π τ)] {a b : globalFunctions W}
    (h : epsilonFunction τ * globalMap π a = epsilonFunction τ * globalMap π b) : a = b := by
  have h' := (bijective_dualNumberExpansion π τ).1 (a₁ := (0, a)) (a₂ := (0, b))
    (by simp [dualNumberExpansion, h])
  exact congrArg Prod.snd h'

end ClassicalLanglands
