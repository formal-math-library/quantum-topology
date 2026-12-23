import Canon.Lemmas.DerivedGeometry.EtaleLift.CellDifferentials
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.ClassZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.RingTheory.Smooth.Basic

/-!
# The linear complex in degree zero of a formally smooth extension

The cokernel in degree zero of the linear complex of a cell extension over the classes in `H₀`
receives the universal derivation of `H₀(B)` over `H₀(R)`, and a lift of that derivation to a
module lifts the cokernel.  So it is projective when `H₀(B)` is formally smooth over `H₀(R)`.

## Main results

* `DerivedGeometry.CellExtension.projective_cokernel`: projectivity.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {E : CellExtension R}
  (GA : FreeGenerators E.total)

theorem classZero_val (z : E.total.zeroCycles) :
    GA.classZero z.1 = E.total.toZeroHomology z :=
  congrArg E.total.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1))

/-- **The cokernel in degree zero is projective for a formally smooth map on `H₀`.** -/
theorem projective_cokernel (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0)
    (h : (mapZeroHomology E.incl).toRingHom.FormallySmooth) :
    Module.Projective E.total.zeroHomology ((E.Index →₀ E.total.zeroHomology) ⧸
      (LinearMap.range (E.differentialD GA.classZero fun _ => GA.classZero_of_ne) ⊔
        LinearMap.ker (E.degreeProj E.total.zeroHomology 0))) := by
  algebraize [(mapZeroHomology E.incl).toRingHom]
  set δ := E.differential GA.classZero fun _ => GA.classZero_of_ne
  set I := LinearMap.range (E.differentialD GA.classZero fun _ => GA.classZero_of_ne) ⊔
    LinearMap.ker (E.degreeProj E.total.zeroHomology 0)
  have hsurj : Function.Surjective E.total.toZeroHomology := Ideal.Quotient.mk_surjective
  let D₀ : E.total.zeroHomology → (E.Index →₀ E.total.zeroHomology) ⧸ I :=
    fun t => I.mkQ (δ (Function.surjInv hsurj t).1)
  have hD₀ : ∀ z, D₀ (E.total.toZeroHomology z) = I.mkQ (δ z.1) := fun z => by
    obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq.1 (Function.surjInv_eq hsurj (E.total.toZeroHomology z))
    refine (Submodule.Quotient.eq I).2 (Submodule.mem_sup_left ?_)
    rw [← map_sub]
    change δ ((Function.surjInv hsurj (E.total.toZeroHomology z) - z).1) ∈ _
    rw [← hy, differential_d E GA.classZero _ GA.classZero_d]
    exact LinearMap.mem_range_self _ _
  have hadd : ∀ a b, D₀ (a + b) = D₀ a + D₀ b := fun a b => by
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [← map_add, hD₀, hD₀, hD₀, ← map_add, ← map_add]
    rfl
  have hmul : ∀ a b, D₀ (a * b) = a • D₀ b + b • D₀ a := fun a b => by
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [← map_mul, hD₀, hD₀, hD₀,
      show δ ((a * b : E.total.zeroCycles).1) = _ from differential_mul E _ _ a.1 b.1,
      classZero_val, classZero_val, map_add, map_smul, map_smul]
  have hbase : ∀ r : R.zeroHomology, D₀ (algebraMap R.zeroHomology E.total.zeroHomology r) = 0 :=
      fun r => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := R.zeroBoundaries) r
    show D₀ (E.total.toZeroHomology (zeroCyclesMap E.incl c)) = 0
    rw [hD₀, show δ (zeroCyclesMap E.incl c).1 = 0 from differential_incl E _ _ c.1, map_zero]
  let D : Derivation R.zeroHomology E.total.zeroHomology
      ((E.Index →₀ E.total.zeroHomology) ⧸ I) :=
    Derivation.mk'
      { toFun := D₀
        map_add' := hadd
        map_smul' := fun r a => by
          rw [Algebra.smul_def, hmul, hbase, smul_zero, add_zero, algebraMap_smul,
            RingHom.id_apply] }
      hmul
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f D.liftKaehlerDifferential hf
  let D' := l.compDer (KaehlerDifferential.D R.zeroHomology E.total.zeroHomology)
  have hD' : ∀ t, f (D' t) = D₀ t := fun t =>
    (LinearMap.congr_fun hl _).trans (Derivation.liftKaehlerDifferential_comp_D D t)
  let L : (E.Index →₀ E.total.zeroHomology) →ₗ[E.total.zeroHomology]
      ((E.Index →₀ E.total.zeroHomology) ⧸ I) →₀ E.total.zeroHomology :=
    Finsupp.linearCombination E.total.zeroHomology fun i => D' (GA.classZero (E.gen i))
  have hLδ : ∀ x, D' (GA.classZero x) = L (δ x) := fun x => by
    let h : E.total.obj.carrier →ₗ[k]
        ((E.Index →₀ E.total.zeroHomology) ⧸ I) →₀ E.total.zeroHomology :=
      { toFun := fun x => D' (GA.classZero x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun c x => by
          show D' (GA.classZero (c • x)) = c • D' (GA.classZero x)
          rw [map_smul, ← algebraMap_smul E.total.zeroHomology c, smul_eq_mul, D'.leibniz,
            show algebraMap k E.total.zeroHomology c =
              algebraMap R.zeroHomology _ (algebraMap k R.zeroHomology c) from
                ((mapZeroHomology E.incl).commutes c).symm,
            D'.map_algebraMap, smul_zero, add_zero,
            show algebraMap R.zeroHomology E.total.zeroHomology (algebraMap k R.zeroHomology c) =
              algebraMap k E.total.zeroHomology c from (mapZeroHomology E.incl).commutes c,
            algebraMap_smul] }
    refine E.eq_linearCombination_differential GA.classZero _ (h := h) (fun a => ?_)
      (fun a b => ?_) x
    · show D' (GA.classZero (E.incl.hom.toAlgHom a)) = 0
      induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
      | @homogeneous m a =>
        rcases eq_or_ne m 0 with rfl | hm
        · let z : R.zeroCycles := ⟨a.1, a.2, hR _ (by omega) _ (R.obj.d_mem a.2)⟩
          rw [show GA.classZero (E.incl.hom.toAlgHom a.1) =
              algebraMap R.zeroHomology E.total.zeroHomology (R.toZeroHomology z) from
            classZero_val GA (zeroCyclesMap E.incl z), D'.map_algebraMap]
        · rw [GA.classZero_of_ne hm (E.incl.hom.map_mem a.2), map_zero]
    · show D' (GA.classZero (a * b)) = _
      rw [map_mul, D'.leibniz]
      rfl
  have hLI : I ≤ LinearMap.ker L := by
    refine sup_le ?_ fun y hy => ?_
    · rintro _ ⟨y, rfl⟩
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | single i a =>
        rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul]
        refine Submodule.smul_mem _ _ ?_
        rw [LinearMap.mem_ker, differentialD_single, ← hLδ, GA.classZero_d, map_zero]
    · have hLP : ∀ y, L (E.degreeProj E.total.zeroHomology 0 y) = L y := fun y => by
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single i a =>
          rw [degreeProj_single]
          split_ifs with h
          · rfl
          · rw [map_zero, Finsupp.linearCombination_single,
              GA.classZero_of_ne h (E.gen_mem i), map_zero, smul_zero]
      rw [LinearMap.mem_ker, ← hLP, LinearMap.mem_ker.1 hy, map_zero]
  refine ⟨I.liftQ L hLI, Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)⟩
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a =>
    rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul, map_smul]
    refine congrArg (a • ·) ?_
    show f (L (Finsupp.single i 1)) = I.mkQ (Finsupp.single i 1)
    rw [Finsupp.linearCombination_single, one_smul, hD']
    by_cases hi : (E.degree i : ℤ) = 0
    · let z : E.total.zeroCycles := ⟨E.gen i, hi ▸ E.gen_mem i, GA.eq_zero_of_neg (by omega)
        (E.total.obj.d_mem (E.gen_mem i))⟩
      rw [show GA.classZero (E.gen i) = E.total.toZeroHomology z from classZero_val GA z, hD₀,
        show δ z.1 = Finsupp.single i 1 from differential_gen E _ _ i]
    · rw [GA.classZero_of_ne hi (E.gen_mem i),
        show D₀ 0 = 0 from (AddMonoidHom.mk' D₀ hadd).map_zero]
      refine ((Submodule.Quotient.mk_eq_zero I).2 (Submodule.mem_sup_right ?_)).symm
      rw [LinearMap.mem_ker, degreeProj_single, if_neg hi]

end DerivedGeometry.CellExtension
