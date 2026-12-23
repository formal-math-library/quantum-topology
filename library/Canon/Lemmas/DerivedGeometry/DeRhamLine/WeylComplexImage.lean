import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylComplexes
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Complexes of Weyl modules free over the polynomials are connections

Over a field `k[x]` is a principal ideal domain, so a complex of free `k[x]`-modules has bases in
which the differential kills one part and sends the other into the first.  A complex of modules
over the Weyl algebra that is degreewise free over `k[x]` is thus the complex of a semifree
module with connection.

## Main results

* `DerivedGeometry.DeRhamLine.exists_toWeylComplex_iso`.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k]

/-- The polynomials in one variable over a field form a principal ideal domain. -/
local instance isPrincipalIdealRing_polynomials :
    IsPrincipalIdealRing (MvPolynomial (Fin 1) k) :=
  IsPrincipalIdealRing.of_surjective
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective

/-- An additive map of modules over the Weyl algebra that commutes with the polynomials and with
`∂` is linear. -/
theorem map_smul_of_commutes {M N : ModuleCat.{u} (WeylAlgebra k (Fin 1))} (g : M →+ N)
    (hp : ∀ (p : MvPolynomial (Fin 1) k) x,
      g (WeylAlgebra.ofPolynomial p • x) = WeylAlgebra.ofPolynomial p • g x)
    (hD : ∀ x, g ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • x) =
      (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • g x)
    (w : WeylAlgebra k (Fin 1)) : ∀ x, g (w • x) = w • g x := by
  induction w using Monodromic.Weyl.induction_left with
  | one => intro x; rw [one_smul, one_smul]
  | add a b ha hb => intro x; rw [add_smul, add_smul, map_add, ha, hb]
  | smul c a ha =>
    intro x
    rw [Algebra.smul_def, ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)),
      mul_smul, hp, ha, mul_smul]
  | X i a ha =>
    intro x
    rw [← WeylAlgebra.ofPolynomial_X, mul_smul, hp, ha, mul_smul]
  | D i a ha =>
    intro x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [mul_smul, hD, ha, mul_smul]

variable (C : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)

/-- One degree of a complex of Weyl modules, read over the polynomials. -/
def DegreeModule (n : ℤ) : Type u := C.X n

instance (n : ℤ) : AddCommGroup (DegreeModule C n) :=
  inferInstanceAs (AddCommGroup (C.X n))

instance (n : ℤ) : Module (MvPolynomial (Fin 1) k) (DegreeModule C n) :=
  Module.compHom (C.X n) (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom

/-- A differential, over the polynomials. -/
def boundaryMap (i j : ℤ) : DegreeModule C i →ₗ[MvPolynomial (Fin 1) k] DegreeModule C j where
  toFun x := (C.d i j).hom (show C.X i from x)
  map_add' _ _ := (C.d i j).hom.map_add _ _
  map_smul' p _ := (C.d i j).hom.map_smul (WeylAlgebra.ofPolynomial p) _

theorem boundaryMap_boundaryMap (i j l : ℤ) (x : DegreeModule C i) :
    boundaryMap C j l (boundaryMap C i j x) = 0 :=
  (ConcreteCategory.comp_apply (C.d i j) (C.d j l) _).symm.trans
    (congrArg (fun f : C.X i ⟶ C.X l => f.hom (show C.X i from x)) (C.d_comp_d i j l))

/-- The action of `∂` in one degree. -/
def degreeDel (n : ℤ) : DegreeModule C n →+ DegreeModule C n where
  toFun x := (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • (show C.X n from x)
  map_zero' := smul_zero (A := C.X n) _
  map_add' x y := smul_add (A := C.X n) _ x y

theorem degreeDel_smul (n : ℤ) (p : MvPolynomial (Fin 1) k) (x : DegreeModule C n) :
    degreeDel C n (p • x) = MvPolynomial.pderiv 0 p • x + p • degreeDel C n x :=
  AffineDModule.del_smul (C.X n) 0 p x

theorem boundaryMap_degreeDel (i j : ℤ) (x : DegreeModule C i) :
    boundaryMap C i j (degreeDel C i x) = degreeDel C j (boundaryMap C i j x) :=
  (C.d i j).hom.map_smul (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) _

variable (hfree : ∀ n, Module.Free (MvPolynomial (Fin 1) k) (DegreeModule C n))

include hfree in
/-- A basis of each degree in which cycles involve only the first part, which consists of cycles. -/
theorem exists_adapted_basis (n : ℤ) :
    ∃ (Jz Jb : Type u) (b : Module.Basis (Jz ⊕ Jb) (MvPolynomial (Fin 1) k) (DegreeModule C n)),
      (∀ i, boundaryMap C n (n - 1) (b (Sum.inl i)) = 0) ∧
        ∀ x, boundaryMap C n (n - 1) x = 0 → ∀ j, b.repr x (Sum.inr j) = 0 := by
  let g := boundaryMap C n (n - 1)
  have := hfree n
  have := hfree (n - 1)
  have := Submodule.free_of_free_of_isPrincipalIdealRing (LinearMap.ker g)
  have := Submodule.free_of_free_of_isPrincipalIdealRing (LinearMap.range g)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
    g.surjective_rangeRestrict
  have hs' : ∀ r, g.rangeRestrict (s r) = r := fun r => LinearMap.congr_fun hs r
  let e : (LinearMap.ker g × LinearMap.range g) ≃ₗ[MvPolynomial (Fin 1) k] DegreeModule C n :=
    LinearEquiv.ofBijective ((LinearMap.ker g).subtype.coprod s) <| by
      refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun x => ?_⟩
      · rintro ⟨z, r⟩ h
        change (z : DegreeModule C n) + s r = 0 at h
        have hr : r = 0 := by
          have h' := congrArg g.rangeRestrict h
          rw [map_add, map_zero, hs',
            show g.rangeRestrict (z : DegreeModule C n) = 0 from Subtype.ext z.2, zero_add] at h'
          exact h'
        subst hr
        rw [map_zero, add_zero] at h
        exact Prod.ext (Subtype.ext h) rfl
      · refine ⟨(⟨x - s (g.rangeRestrict x), ?_⟩, g.rangeRestrict x), ?_⟩
        · exact congrArg Subtype.val (show g.rangeRestrict (x - s (g.rangeRestrict x)) = 0 by
            rw [map_sub, hs', sub_self])
        · exact sub_add_cancel x _
  refine ⟨_, _, ((Module.Free.chooseBasis _ (LinearMap.ker g)).prod
    (Module.Free.chooseBasis _ (LinearMap.range g))).map e, fun i => ?_, fun x hx j => ?_⟩
  · rw [Module.Basis.map_apply]
    change g (e _) = 0
    have : ∀ z : LinearMap.ker g, g (e (z, 0)) = 0 := fun z => by
      change g ((z : DegreeModule C n) + s 0) = 0
      rw [map_zero, add_zero]
      exact z.2
    rw [show ((Module.Free.chooseBasis _ (LinearMap.ker g)).prod
      (Module.Free.chooseBasis _ (LinearMap.range g))) (Sum.inl i) =
        (Module.Free.chooseBasis _ (LinearMap.ker g) i, 0) from
          Prod.ext (Module.Basis.prod_apply_inl_fst _ _ i) (Module.Basis.prod_apply_inl_snd _ _ i)]
    exact this _
  · have he : e.symm x = (⟨x, hx⟩, 0) := e.symm_apply_eq.2 (by
      change x = (x : DegreeModule C n) + s 0
      rw [map_zero, add_zero])
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, he]
    simp

/-- The inclusion of one degree in the sum of all of them. -/
abbrev degreeIncl (n : ℤ) :
    DegreeModule C n →ₗ[MvPolynomial (Fin 1) k] ⨁ m, DegreeModule C m :=
  DirectSum.lof (MvPolynomial (Fin 1) k) ℤ (DegreeModule C) n

theorem degreeIncl_same (n : ℤ) (x : DegreeModule C n) : degreeIncl C n x n = x :=
  DirectSum.lof_apply (MvPolynomial (Fin 1) k) n x

theorem degreeIncl_ne {n m : ℤ} (h : m ≠ n) (x : DegreeModule C n) : degreeIncl C n x m = 0 :=
  DirectSum.of_eq_of_ne n m x h

/-- The differential of the sum of all degrees. -/
def totalBoundary : (⨁ m, DegreeModule C m) →ₗ[MvPolynomial (Fin 1) k] ⨁ m, DegreeModule C m :=
  DirectSum.toModule (MvPolynomial (Fin 1) k) ℤ _ fun n =>
    (degreeIncl C (n - 1)).comp (boundaryMap C n (n - 1))

theorem totalBoundary_incl (n : ℤ) (x : DegreeModule C n) :
    totalBoundary C (degreeIncl C n x) = degreeIncl C (n - 1) (boundaryMap C n (n - 1) x) :=
  DirectSum.toModule_lof (MvPolynomial (Fin 1) k) n x

theorem totalBoundary_totalBoundary (t : ⨁ m, DegreeModule C m) :
    totalBoundary C (totalBoundary C t) = 0 := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | of n x =>
    rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 1) k), totalBoundary_incl, totalBoundary_incl,
      boundaryMap_boundaryMap, map_zero]

/-- The action of `∂` on the sum of all degrees. -/
def totalDel : (⨁ m, DegreeModule C m) →+ ⨁ m, DegreeModule C m :=
  DirectSum.toAddMonoid fun n => (degreeIncl C n).toAddMonoidHom.comp (degreeDel C n)

theorem totalDel_incl (n : ℤ) (x : DegreeModule C n) :
    totalDel C (degreeIncl C n x) = degreeIncl C n (degreeDel C n x) :=
  DirectSum.toAddMonoid_of (fun n => (degreeIncl C n).toAddMonoidHom.comp (degreeDel C n)) n x

theorem totalDel_smul (p : MvPolynomial (Fin 1) k) (t : ⨁ m, DegreeModule C m) :
    totalDel C (p • t) = MvPolynomial.pderiv 0 p • t + p • totalDel C t := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | add s t hs ht => simp only [smul_add, map_add, hs, ht]; abel
  | of n x =>
    rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 1) k), ← map_smul, totalDel_incl, degreeDel_smul,
      map_add, map_smul, map_smul, totalDel_incl]

theorem totalDel_totalBoundary (t : ⨁ m, DegreeModule C m) :
    totalDel C (totalBoundary C t) = totalBoundary C (totalDel C t) := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | of n x =>
    rw [← DirectSum.lof_eq_of (MvPolynomial (Fin 1) k), totalBoundary_incl, totalDel_incl,
      totalDel_incl, totalBoundary_incl, boundaryMap_degreeDel]

/-- The polynomials are their own twist, as they sit in degree zero. -/
theorem twist_polynomial (c : MvPolynomial (Fin 1) k) :
    Twist.twist (polynomialDGAlgebra k 1).1.obj c = c := by
  refine (Twist.twist_apply (A := (polynomialDGAlgebra k 1).1.obj)
    (CommDGAlgCat.mem_degreeZeroDeg_zero c)).trans ?_
  simp

include hfree in
/-- The sum of all degrees is a semifree module over the polynomials. -/
theorem exists_semifree_model :
    ∃ (S : SemifreeModule (polynomialDGAlgebra k 1).1.obj)
      (Φ : (⨁ m, DegreeModule C m) ≃ₗ[MvPolynomial (Fin 1) k]
        (S.basis →₀ MvPolynomial (Fin 1) k)),
      (∀ t, S.toDGModule.d (Φ t) = Φ (totalBoundary C t)) ∧
      (∀ (n : ℤ) x, Φ (degreeIncl C n x) ∈ S.degSubgroup n) ∧
      ∀ (n : ℤ) (z : S.basis →₀ MvPolynomial (Fin 1) k), z ∈ S.degSubgroup n →
        ∃ x, z = Φ (degreeIncl C n x) := by
  classical
  choose Jz Jb b hz hrep using exists_adapted_basis C hfree
  let bT : Module.Basis (Σ n : ℤ, Jz n ⊕ Jb n) (MvPolynomial (Fin 1) k)
    (⨁ m, DegreeModule C m) := DFinsupp.basis b
  have hΦ : ∀ (t : ⨁ m, DegreeModule C m) (m : ℤ) j,
      bT.repr t ⟨m, j⟩ = (b m).repr (t m) j := fun t m j => rfl
  have hΦ0 : ∀ (n : ℤ) (x : DegreeModule C n) (i : Σ n : ℤ, Jz n ⊕ Jb n), i.1 ≠ n →
      bT.repr (degreeIncl C n x) i = 0 := by
    rintro n x ⟨m, j⟩ hm
    rw [hΦ, degreeIncl_ne C hm, map_zero]
    rfl
  have hbT : ∀ (n : ℤ) j, bT ⟨n, j⟩ = degreeIncl C n (b n j) := by
    intro n j
    refine bT.repr.injective (Finsupp.ext ?_)
    rintro ⟨m, j'⟩
    rw [Module.Basis.repr_self, hΦ]
    rcases eq_or_ne m n with rfl | h
    · rw [degreeIncl_same, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro e
        exact h (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    · rw [degreeIncl_ne C h, map_zero,
        Finsupp.single_eq_of_ne (fun e => h (congrArg Sigma.fst e))]
      rfl
  let δ : (Σ n : ℤ, Jz n ⊕ Jb n) → ((Σ n : ℤ, Jz n ⊕ Jb n) →₀ MvPolynomial (Fin 1) k) :=
    fun i => bT.repr (totalBoundary C (bT i))
  have hδ : ∀ (n : ℤ) j, δ ⟨n, j⟩ =
      bT.repr (degreeIncl C (n - 1) (boundaryMap C n (n - 1) (b n j))) := fun n j => by
    simp only [δ, hbT, totalBoundary_incl]
  have hext : ∀ x, SemifreeModule.extendD (polynomialDGAlgebra k 1).1.obj δ x =
      bT.repr (totalBoundary C (bT.repr.symm x)) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [SemifreeModule.extendD_single, twist_polynomial, Module.Basis.repr_symm_single, map_smul,
        map_smul]
      change Finsupp.single i (0 : MvPolynomial (Fin 1) k) + c • δ i = c • δ i
      rw [Finsupp.single_zero, zero_add]
  let S : SemifreeModule (polynomialDGAlgebra k 1).1.obj :=
    { basis := Σ n : ℤ, Jz n ⊕ Jb n
      degree := fun i => i.1
      rank := fun i => Sum.elim (fun _ => 0) (fun _ => 1) i.2
      differential := δ
      differential_mem := fun i j => by
        obtain ⟨n, i⟩ := i
        by_cases h : j.1 = n - 1
        · rw [h, sub_self]
          exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · rw [hδ, hΦ0 _ _ j h]
          exact zero_mem _
      rank_lt := by
        rintro ⟨n, i⟩ ⟨m, j⟩ h
        rcases i with i | i
        · refine absurd ?_ h
          rw [hδ, hz, map_zero, map_zero]
          rfl
        · have hm : m = n - 1 := by
            by_contra hm
            exact h (by rw [hδ, hΦ0 _ _ _ hm])
          subst hm
          rcases j with j | j
          · exact Nat.one_pos
          · refine absurd ?_ h
            rw [hδ, hΦ, degreeIncl_same]
            exact hrep _ _ (boundaryMap_boundaryMap C _ _ _ _) j
      differential_sq := fun i => by
        rw [hext, LinearEquiv.symm_apply_apply, totalBoundary_totalBoundary, map_zero] }
  refine ⟨S, bT.repr, fun t => ?_, fun n x i => ?_, fun n z hz' => ?_⟩
  · exact (hext _).trans (by rw [LinearEquiv.symm_apply_apply])
  · change bT.repr (degreeIncl C n x) i ∈
      CommDGAlgCat.degreeZeroDeg k (MvPolynomial (Fin 1) k) (n - i.1)
    by_cases h : i.1 = n
    · rw [h, sub_self]
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [hΦ0 n x i h]
      exact zero_mem _
  · obtain ⟨t, rfl⟩ := bT.repr.surjective z
    refine ⟨t n, congrArg bT.repr (DFinsupp.ext fun m => ?_)⟩
    rcases eq_or_ne m n with rfl | h
    · exact (degreeIncl_same C m (t m)).symm
    · rw [degreeIncl_ne C h]
      refine (b m).repr.injective (Finsupp.ext fun j => ?_)
      rw [map_zero, ← hΦ]
      exact CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (sub_ne_zero.2 (Ne.symm h)) (hz' ⟨m, j⟩)

include hfree in
/-- A complex of Weyl modules, degreewise free over the polynomials, is the complex of a semifree
module with connection. -/
theorem exists_toWeylComplex_iso :
    ∃ M : ConnectionModule (lineDerivation k), Nonempty ((toWeylComplex k).obj M ≅ C) := by
  obtain ⟨S, Φ, hext, hmem, hlevel⟩ := exists_semifree_model C hfree
  let M : ConnectionModule (lineDerivation k) :=
    { toSemifree := S
      del := Φ.toAddEquiv.toAddMonoidHom.comp
        ((totalDel C).comp Φ.symm.toAddEquiv.toAddMonoidHom)
      del_mem := fun {n z} hzn => by
        obtain ⟨x, rfl⟩ := hlevel n z hzn
        change Φ (totalDel C (Φ.symm (Φ _))) ∈ S.degSubgroup n
        rw [Φ.symm_apply_apply, totalDel_incl]
        exact hmem n _
      del_smul := fun r z => by
        obtain ⟨t, rfl⟩ := Φ.surjective z
        change Φ (totalDel C (Φ.symm ((show MvPolynomial (Fin 1) k from r) • Φ t))) =
          MvPolynomial.pderiv 0 (show MvPolynomial (Fin 1) k from r) • Φ t +
            (show MvPolynomial (Fin 1) k from r) • Φ (totalDel C (Φ.symm (Φ t)))
        rw [← map_smul, Φ.symm_apply_apply, Φ.symm_apply_apply, totalDel_smul, map_add, map_smul,
          map_smul]
      del_d := fun z => by
        obtain ⟨t, rfl⟩ := Φ.surjective z
        change Φ (totalDel C (Φ.symm (S.toDGModule.d (Φ t)))) =
          S.toDGModule.d (Φ (totalDel C (Φ.symm (Φ t))))
        rw [hext, Φ.symm_apply_apply, Φ.symm_apply_apply, hext, totalDel_totalBoundary] }
  let toPiece : ∀ n, DegreeModule C n →+ M.piece n := fun n =>
    { toFun := fun x => ⟨Φ (degreeIncl C n x), hmem n x⟩
      map_zero' := Subtype.ext ((congrArg Φ (map_zero (degreeIncl C n))).trans (map_zero Φ))
      map_add' := fun x y =>
        Subtype.ext ((congrArg Φ (map_add (degreeIncl C n) x y)).trans (map_add Φ _ _)) }
  let comp : ∀ n, C.X n →+ M.weylPiece n := fun n =>
    { toFun := fun x => (M.pieceConnection n).sectionOf (toPiece n x)
      map_zero' := (toPiece n).map_zero
      map_add' := fun x y => (toPiece n).map_add x y }
  have hlin : ∀ n (w : WeylAlgebra k (Fin 1)) x, comp n (w • x) = w • comp n x := fun n =>
    map_smul_of_commutes (comp n)
      (fun p x => by
        refine Eq.trans ?_ ((M.pieceConnection n).ofPolynomial_smul_section p _).symm
        refine congrArg (M.pieceConnection n).sectionOf (Subtype.ext ?_)
        exact (congrArg Φ (map_smul (degreeIncl C n) p (show DegreeModule C n from x))).trans
          (map_smul Φ p _))
      (fun x => by
        refine Eq.trans ?_ ((M.pieceConnection n).D_smul_section 0 _).symm
        refine congrArg (M.pieceConnection n).sectionOf (Subtype.ext ?_)
        change Φ (degreeIncl C n (degreeDel C n x)) =
          Φ (totalDel C (Φ.symm (Φ (degreeIncl C n x))))
        rw [Φ.symm_apply_apply]
        exact congrArg Φ (totalDel_incl C n (show DegreeModule C n from x)).symm)
  let lin : ∀ n, C.X n →ₗ[WeylAlgebra k (Fin 1)] M.weylPiece n := fun n =>
    { toFun := comp n, map_add' := map_add _, map_smul' := hlin n }
  have hbij : ∀ n, Function.Bijective (lin n) := fun n => by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' := Φ.injective (congrArg Subtype.val (show toPiece n x = toPiece n y from h))
      exact DFinsupp.single_injective (β := DegreeModule C) h'
    · obtain ⟨x, hx⟩ := hlevel n (show M.piece n from z).1 (show M.piece n from z).2
      exact ⟨x, congrArg (M.pieceConnection n).sectionOf (Subtype.ext hx.symm)⟩
  refine ⟨M, ⟨(HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective (lin n) (hbij n)).toModuleIso) ?_).symm⟩⟩
  intro i j hij
  obtain rfl : j + 1 = i := hij
  change _ ≫ ChainComplex.of.d M.weylPiece M.weylBoundary (j + 1) j = _
  rw [ChainComplex.of_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  refine (hext (degreeIncl C (j + 1) x)).trans (congrArg Φ ?_)
  refine (totalBoundary_incl C (j + 1) x).trans ?_
  exact congrArg (fun l => degreeIncl C l (boundaryMap C (j + 1) l x)) (add_sub_cancel_right j 1)

end DerivedGeometry.DeRhamLine
