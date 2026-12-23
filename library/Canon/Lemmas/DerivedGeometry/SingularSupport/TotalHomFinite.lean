import Canon.Lemmas.DerivedGeometry.SingularSupport.ActionLinear
import Canon.Lemmas.DerivedGeometry.SingularSupport.GradedSequence
import Canon.Lemmas.DerivedGeometry.SingularSupport.SymmetricGenerators
import Mathlib.Algebra.DirectSum.Module

/-!
# Finiteness of the total module of maps, one class at a time

A total module of maps with finitely many nonzero degrees, each finite over `H₀`, is finite over
the ring of functions on the singularities.  If composition with `p : K → F` has as kernel the
multiples of one class of degree two, maps out of `F` of large degree vanish, and the total module
out of `K` is finite, so is that out of `F`.

* `DerivedGeometry.DG.TotalHom.finite_of_bounded`: finitely many finite degrees;
* `DerivedGeometry.DG.TotalHom.finite_of_precomp`: the step.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG.TotalHom

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F G K : SemifreeModule R.obj}
  [Fact (IsSemifree R)]

/-- Composition with a class of any degree, on the total modules, is linear over the ring of
functions on the singularities. -/
theorem exists_precompLinear {e : ℤ} (p : homHomology K.toDGModule F.toDGModule e) :
    ∃ T : TotalHom F G →ₗ[SingularityRing R] TotalHom K G,
      ∀ (n : ℤ) (y : homHomology F.toDGModule G.toDGModule n),
        T (DirectSum.of _ n y) = DirectSum.of _ (e + n) (homComp rfl y p) := by
  let T : TotalHom F G →+ TotalHom K G := DirectSum.toAddMonoid fun n =>
    (DirectSum.of (fun m => homHomology K.toDGModule G.toDGModule m) (e + n)).comp
      ((homComp (show e + n = e + n from rfl)).flip p)
  have hT : ∀ (n : ℤ) (y : homHomology F.toDGModule G.toDGModule n),
      T (DirectSum.of _ n y) = DirectSum.of _ (e + n) (homComp rfl y p) :=
    fun n y => DirectSum.toAddMonoid_of _ n y
  refine ⟨{ toFun := T, map_add' := map_add T, map_smul' := fun s x => ?_ }, hT⟩
  refine map_smul_of_generators T (fun a n y => ?_) (fun ξ n y => ?_) s x
  · obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    rw [← DirectSum.of_smul, hT, hT, ← DirectSum.of_smul]
    refine congrArg _ ?_
    rw [smul_homHomology, smul_homHomology]
    exact (homComp_assoc rfl (add_zero n) (add_zero (e + n)) rfl _ y p).symm
  · rw [ι_smul_of, hT, hT, ι_smul_of]
    have key : ∀ (j : ℤ) (hj : e + (n - 2) = j) (h₂ : -2 + (e + n) = j),
        DirectSum.of (fun m => homHomology K.toDGModule G.toDGModule m) (e + (n - 2))
          (homComp rfl (homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) p) =
        DirectSum.of _ j (homComp h₂ (homComp rfl y p) (contractAtiyah K ξ)) := by
      intro j hj h₂
      subst hj
      refine congrArg _ ?_
      refine ((homComp_assoc (show e + -2 = e - 2 by ring) (show -2 + n = n - 2 by omega)
        (show e - 2 + n = e + (n - 2) by ring) rfl y (contractAtiyah F ξ) p).symm.trans
          ((congrArg (homComp _ y) (contractAtiyah_natural (show e + -2 = e - 2 by ring)
            (show -2 + e = e - 2 by ring) ξ p)).trans ?_))
      exact homComp_assoc (show -2 + e = e - 2 by ring) rfl
        (show e - 2 + n = e + (n - 2) by ring) h₂ y p (contractAtiyah K ξ)
    exact key (e + n - 2) (by ring) (by ring)

instance isScalarTower_totalHom :
    IsScalarTower (CommDGAlgCat.zeroHomology R) (SingularityRing R) (TotalHom F G) :=
  IsScalarTower.of_algebraMap_smul fun a x => by
    change singularityAction F G (algebraMap _ _ a) x = a • x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- A total module with finitely many nonzero degrees, each finite over `H₀`, is finite. -/
theorem finite_of_bounded {N : ℤ}
    (hb : ∀ n, N < |n| → ∀ x : homHomology F.toDGModule G.toDGModule n, x = 0)
    (hfin : ∀ n, Module.Finite (CommDGAlgCat.zeroHomology R)
      (homHomology F.toDGModule G.toDGModule n)) :
    Module.Finite (SingularityRing R) (TotalHom F G) := by
  classical
  refine Module.Finite.of_graded_of_bounded (R := CommDGAlgCat.zeroHomology R)
    (DirectSum.lofRange (CommDGAlgCat.zeroHomology R)
      fun n => homHomology F.toDGModule G.toDGModule n) (Finset.Icc (-N) N) (fun i hi => ?_)
    fun i => ?_
  · rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [hb i (by rw [Finset.mem_Icc] at hi; rcases le_or_gt 0 i with h | h
                 · rw [abs_of_nonneg h]; omega
                 · rw [abs_of_neg h]; omega) x, map_zero]
    exact zero_mem _
  · rw [DirectSum.lofRange, LinearMap.range_eq_map]
    exact ((hfin i).fg_top).map _

/-- **The step.** -/
theorem finite_of_precomp [IsNoetherianRing (SingularityRing R)]
    (p : homHomology K.toDGModule F.toDGModule 1) (ξ : DegreeTwoClass R)
    (hker : ∀ {n m : ℤ} (hm : 1 + m = n) (y : homHomology F.toDGModule G.toDGModule m),
      homComp hm y p = 0 →
        ∃ a : homHomology F.toDGModule G.toDGModule (m + 2),
          homComp (show -2 + (m + 2) = m by ring) a (contractAtiyah F ξ) = y)
    {b : ℤ} (hb : ∀ n, b < n → ∀ x : homHomology F.toDGModule G.toDGModule n, x = 0)
    [Module.Finite (SingularityRing R) (TotalHom K G)] :
    Module.Finite (SingularityRing R) (TotalHom F G) := by
  classical
  obtain ⟨T, hT⟩ := exists_precompLinear (G := G) p
  let ℳ₀ := DirectSum.lofRange (CommDGAlgCat.zeroHomology R)
    fun n => homHomology F.toDGModule G.toDGModule n
  let ℳ : ℤ → Submodule (CommDGAlgCat.zeroHomology R) (TotalHom F G) := fun i => ℳ₀ (-i)
  have h₀ := DirectSum.Decomposition.isInternal ℳ₀
  let _ : DirectSum.Decomposition ℳ :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (h₀.submodule_iSupIndep.comp neg_injective)
      (((Equiv.neg ℤ).iSup_comp (g := ℳ₀)).trans h₀.submodule_iSup_eq_top)).chooseDecomposition
  refine Module.Finite.of_graded_of_ker_le_smul (R := CommDGAlgCat.zeroHomology R) ℳ
    (σ := SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) '' Set.univ)
    (SymmetricAlgebra.adjoin_image_eq_top (Submodule.span_univ)) (d := 2) two_pos ?_
    (Set.mem_image_of_mem _ (Set.mem_univ ξ)) (b := -b) (fun i hi => ?_) T fun x hx => ?_
  · rintro _ ⟨η, -, rfl⟩ i _ ⟨y, rfl⟩
    refine ⟨homComp (show -2 + -i = -(i + 2) by ring) y (contractAtiyah F η), ?_⟩
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, ι_smul_of]
    have e : ∀ (j : ℤ) (h₂ : -2 + -i = j) (hj : -i - 2 = j),
        DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) j
          (homComp h₂ y (contractAtiyah F η)) =
        DirectSum.of _ (-i - 2) (homComp (show -2 + -i = -i - 2 by ring) y (contractAtiyah F η)) := by
      intro j h₂ hj
      subst hj
      rfl
    exact e _ _ (by ring)
  · rw [eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    rw [hb _ (show b < -i by omega) y, map_zero]
    exact zero_mem _
  · have hcoord : ∀ (z : TotalHom F G) (m : ℤ), T z (1 + m) = homComp rfl (z m) p := by
      intro z m
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
          AddMonoidHom.zero_apply]
      | add a c ha hc => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hc, map_add,
          AddMonoidHom.add_apply]
      | of n y =>
        rw [hT]
        rcases eq_or_ne n m with rfl | h
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (fun e => h (by omega)),
            DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero, AddMonoidHom.zero_apply]
    choose a ha using fun m => hker (n := 1 + m) rfl (x m)
      (by rw [← hcoord, hx, DirectSum.zero_apply])
    refine ⟨∑ m ∈ DFinsupp.support x, DirectSum.of _ (m + 2) (a m), ?_⟩
    rw [Finset.smul_sum]
    conv_lhs => rw [← DirectSum.sum_support_of x]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ι_smul_of]
    have e : ∀ (j : ℤ) (h₂ : -2 + (m + 2) = j) (hj : m = j),
        DirectSum.of (fun i => homHomology F.toDGModule G.toDGModule i) j
          (homComp h₂ (a m) (contractAtiyah F ξ)) = DirectSum.of _ m (x m) := by
      intro j h₂ hj
      subst hj
      rw [ha m]
    exact (e _ _ (by ring)).symm

end DerivedGeometry.DG.TotalHom
