import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.BaseChange.FilteredQuasiIso
import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps

/-!
# Quasi-isomorphisms along the cobase change of a cell extension

Let `E` be a cell extension of a connective algebra `B` and `φ : B ⟶ C` a map to a connective
algebra.  A semifree `B`-module extended to `E` is the sum of copies of itself, one for each
monomial in the cells, with a differential that is triangular for the degree of the monomial.  So
a quasi-isomorphism `M → N` over `φ` induces a quasi-isomorphism `E ⊗_B M → D ⊗_C N`, where `D` is
the cobase change of `E` along `φ`.

## Main results

* `DerivedGeometry.CellExtension.isMonomialFamily_cellCopy`: the copies.
* `DerivedGeometry.CellExtension.quasiIsomorphisms_push`: base change of quasi-isomorphisms.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

open FreeExtension in
/-- The iterated sign of the degree is an involution. -/
theorem degreeSign_pow_pow {k : Type u} [CommRing k] {B : CommDGAlgCat.{u} k} (p : ℕ)
    (b : B.obj.carrier) :
    (CommDGAlgCat.degreeSign B ^ p) ((CommDGAlgCat.degreeSign B ^ p) b) = b := by
  induction p generalizing b with
  | zero => rfl
  | succ p ih =>
    nth_rw 1 [pow_succ]
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      CommDGAlgCat.degreeSign_degreeSign, ih]

/-- The iterated sign of the degree on a homogeneous element. -/
theorem degreeSign_pow_apply' {k : Type u} [CommRing k] {B : CommDGAlgCat.{u} k} (p : ℕ) {i : ℤ}
    {b : B.obj.carrier} (hb : b ∈ B.obj.deg i) :
    (CommDGAlgCat.degreeSign B ^ p) b = (((p : ℤ) * i).negOnePow : ℤ) • b :=
  FreeExtension.degreeSign_pow_apply p hb

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)

/-- A monomial in the cells, as an element of the extension. -/
noncomputable abbrev monomialElement (e : E.Index →₀ ℕ) : E.total.obj.carrier :=
  FreeExtension.monomial B E.degree e 1

/-- A monomial times an element of the base. -/
theorem monomialElement_mul_incl (e : E.Index →₀ ℕ) (b : B.obj.carrier) :
    E.monomialElement e * E.incl.hom.toAlgHom b = FreeExtension.monomial B E.degree e
      ((CommDGAlgCat.degreeSign B ^ FreeExtension.weight E.degree e) b) := by
  refine (FreeExtension.monomial_mul_monomial e 0 1 b).trans ?_
  rw [FreeExtension.crossing_eq_zero (by simp), add_zero, one_mul]
  simp

theorem monomialElement_mem (e : E.Index →₀ ℕ) :
    E.monomialElement e ∈ E.total.obj.deg (FreeExtension.weight E.degree e : ℤ) :=
  FreeExtension.monomial_mem_deg (SetLike.one_mem_graded B.obj.deg) (zero_add _)

variable (M : SemifreeModule B.obj)

/-- The copy of a module at a monomial. -/
noncomputable def cellCopy (e : FreeExtension.Exponent E.degree) :
    M.toDGModule.carrier →+ (M.baseChange E.incl.hom).toDGModule.carrier :=
  AddMonoidHom.mk' (fun m => (E.monomialElement e.1) • M.toBaseChange E.incl.hom m) fun m m' =>
    (congrArg (E.monomialElement e.1 • ·) (map_add (M.toBaseChange E.incl.hom) m m')).trans
      (smul_add _ _ _)

/-- The coefficient of a sum of copies at a monomial and a generator. -/
theorem coeff_liftAddHom_cellCopy (v : FreeExtension.Exponent E.degree →₀ M.toDGModule.carrier)
    (e : FreeExtension.Exponent E.degree) (i : M.basis) :
    FreeExtension.coeff e (((show M.basis →₀ E.total.obj.carrier from
        Finsupp.liftAddHom (E.cellCopy M) v) i) : FreeExtension B E.degree) =
      (CommDGAlgCat.degreeSign B ^ FreeExtension.weight E.degree e.1)
        ((show M.basis →₀ B.obj.carrier from v e) i) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (FreeExtension.coeff e)).trans (map_zero _).symm
  | add x y hx hy =>
    rw [map_add]
    exact ((map_add (FreeExtension.coeff e) _ _).trans (congrArg₂ (· + ·) hx hy)).trans
      (map_add _ _ _).symm
  | single f m =>
    rw [Finsupp.liftAddHom_apply_single]
    refine (congrArg (FreeExtension.coeff e) (E.monomialElement_mul_incl f.1 _)).trans ?_
    rcases eq_or_ne f e with rfl | hne
    · rw [FreeExtension.coeff_monomial_self, Finsupp.single_eq_same]
    · rw [FreeExtension.coeff_monomial_of_ne (Subtype.coe_injective.ne hne),
        Finsupp.single_eq_of_ne hne.symm]
      exact (map_zero _).symm

/-- **A semifree module extended to a cell extension is the sum of its copies at the monomials.** -/
theorem isMonomialFamily_cellCopy (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) :
    DGModule.IsMonomialFamily (fun e : FreeExtension.Exponent E.degree =>
      FreeExtension.weight E.degree e.1) (E.cellCopy M) where
  mem e {m x} hx := by
    have := (M.baseChange E.incl.hom).toDGModule.smul_mem (E.monomialElement_mem e.1)
      (M.toBaseChange_mem E.incl.hom hx)
    rwa [add_comm] at this
  injective v v' h := Finsupp.ext fun e => Finsupp.ext fun i => by
    have h' := congrArg (fun z => FreeExtension.coeff e
      (((show M.basis →₀ E.total.obj.carrier from z) i) : FreeExtension B E.degree)) h
    rw [E.coeff_liftAddHom_cellCopy, E.coeff_liftAddHom_cellCopy] at h'
    exact (degreeSign_pow_pow _ _).symm.trans ((congrArg _ h').trans (degreeSign_pow_pow _ _))
  exists_eq {n} x hx := by
    classical
    let x' : M.basis →₀ FreeExtension B E.degree := x
    let σ : ∀ e : FreeExtension.Exponent E.degree, B.obj.carrier →ₗ[k] B.obj.carrier :=
      fun e => CommDGAlgCat.degreeSign B ^ FreeExtension.weight E.degree e.1
    let mk : M.basis → B.obj.carrier → M.toDGModule.carrier := fun i c =>
      (Finsupp.single i c : M.basis →₀ B.obj.carrier)
    let term : M.basis → FreeExtension.Exponent E.degree →
        FreeExtension.Exponent E.degree →₀ M.toDGModule.carrier := fun i e =>
      Finsupp.single e (mk i (σ e (FreeExtension.coeff e (x' i))))
    refine ⟨∑ i ∈ x'.support, ∑ e ∈ (show FreeExtension.Exponent E.degree →₀ B.obj.carrier from
      x' i).support, term i e, fun e => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      refine sum_mem fun i _ => ?_
      rw [Finsupp.finsetSum_apply]
      refine sum_mem fun f _ => ?_
      simp only [term]
      rcases eq_or_ne f e with rfl | hne
      · rw [Finsupp.single_eq_same]
        refine M.single_mem (m := n - M.degree i - FreeExtension.weight E.degree f.1) ?_ (by ring)
        change ((CommDGAlgCat.degreeSign B ^ _) _) ∈ B.obj.deg _
        have hxf : FreeExtension.coeff f (x' i) ∈ B.obj.deg
            (n - M.degree i - FreeExtension.weight E.degree f.1) :=
          (FreeExtension.mem_deg.1 (hx i)) f
        rw [degreeSign_pow_apply' _ hxf]
        exact zsmul_mem hxf _
      · rw [Finsupp.single_eq_of_ne hne.symm]
        exact zero_mem _
    · rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finsupp.sum_single x')
      rw [map_sum]
      refine Eq.trans ?_ (congrArg (Finsupp.single i)
        (Finsupp.sum_single (show FreeExtension.Exponent E.degree →₀ B.obj.carrier from x' i)))
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
        (map_sum (Finsupp.singleAddHom i) _ _).symm
      simp only [term]
      rw [Finsupp.liftAddHom_apply_single]
      refine (congrArg (E.monomialElement e.1 • ·) (Finsupp.mapRange_single
        (hf := map_zero E.incl.hom.toAlgHom))).trans ?_
      refine (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single i) ?_)
      refine (E.monomialElement_mul_incl e.1 _).trans ?_
      rw [degreeSign_pow_pow, FreeExtension.monomial_coe]
      rfl
  d_sub_mem e {m x} hx := by
    let P := (M.baseChange E.incl.hom).toDGModule
    let t := M.toBaseChange E.incl.hom
    let S : AddSubgroup P.carrier := (DGModule.layer M.toDGModule
      (fun f : FreeExtension.Exponent E.degree => FreeExtension.weight E.degree f.1)
      (FreeExtension.weight E.degree e.1) (m + FreeExtension.weight E.degree e.1 - 1)).map
        (Finsupp.liftAddHom (E.cellCopy M))
    have key : E.total.obj.d (E.monomialElement e.1) • (show P.carrier from t x) ∈ S := by
      refine FreeExtension.deg_induction (B := B) (n := E.degree)
        (C := fun p => (show E.total.obj.carrier from p) • (show P.carrier from t x) ∈ S)
        (E.total.obj.d_mem (E.monomialElement_mem e.1)) ?_ (fun p q hp hq => ?_) fun f a ha => ?_
      · exact (zero_smul E.total.obj.carrier (show P.carrier from t x)).symm ▸ zero_mem S
      · exact (add_smul (show E.total.obj.carrier from p) q (show P.carrier from t x)).symm ▸
          add_mem hp hq
      by_cases hf : FreeExtension.IsAllowed E.degree f
      swap
      · rw [FreeExtension.monomial_of_not_isAllowed hf]
        exact (zero_smul E.total.obj.carrier (show P.carrier from t x)).symm ▸ zero_mem S
      by_cases hlt : FreeExtension.weight E.degree f < FreeExtension.weight E.degree e.1
      swap
      · rw [hB _ (by omega) a ha, map_zero]
        exact (zero_smul E.total.obj.carrier (show P.carrier from t x)).symm ▸ zero_mem S
      let b := (CommDGAlgCat.degreeSign B ^ FreeExtension.weight E.degree f) a
      have hb : b ∈ B.obj.deg ((FreeExtension.weight E.degree e.1 : ℤ) - 1 -
          FreeExtension.weight E.degree f) := by
        change ((CommDGAlgCat.degreeSign B ^ _) a) ∈ _
        rw [degreeSign_pow_apply' _ ha]
        exact zsmul_mem ha _
      refine ⟨Finsupp.single ⟨f, hf⟩ (b • x), fun g => ?_, ?_⟩
      · rcases eq_or_ne g ⟨f, hf⟩ with rfl | hne
        · rw [Finsupp.single_eq_same]
          refine ⟨?_, fun hge => absurd hge (not_le.2 hlt)⟩
          have := M.toDGModule.smul_mem hb hx
          rwa [show m + (FreeExtension.weight E.degree e.1 : ℤ) - 1 - FreeExtension.weight E.degree f =
            FreeExtension.weight E.degree e.1 - 1 - FreeExtension.weight E.degree f + m by ring]
        · rw [Finsupp.single_eq_of_ne hne]
          exact ⟨zero_mem _, fun _ => rfl⟩
      · rw [Finsupp.liftAddHom_apply_single]
        refine (congrArg (E.monomialElement f • ·) (M.toBaseChange_smul E.incl.hom b x)).trans ?_
        refine (smul_smul _ _ _).trans (congrArg (· • (show P.carrier from t x)) ?_)
        exact (E.monomialElement_mul_incl f b).trans
          (congrArg _ (degreeSign_pow_pow _ a))
    obtain ⟨r, hr, hrt⟩ := key
    refine ⟨r, hr, hrt.trans (eq_sub_of_add_eq ?_)⟩
    refine ((congrArg (fun z : P.carrier => _ + z) ?_).trans
      (P.d_smul (t x) (E.monomialElement_mem e.1)).symm)
    exact congrArg (fun z : P.carrier => DGModule.weightSign _ • E.monomialElement e.1 • z)
      (M.toBaseChange_d E.incl.hom x)

variable {E M}

/-- **A quasi-isomorphism over `φ` stays one after extending both sides by the cells.** A map
`G : E ⊗_B M → D ⊗_C N` over the map of cell extensions that extends the quasi-isomorphism
`g : M → N` is a quasi-isomorphism. -/
theorem quasiIsomorphisms_push {C : CommDGAlgCat.{u} k} (φ : B ⟶ C)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hC : ∀ m : ℤ, m < 0 → ∀ a ∈ C.obj.deg m, a = 0) {N : SemifreeModule C.obj}
    {g : M.toDGModule ⟶ N.toDGModule.restrictScalars φ.hom}
    (hg : DGModule.quasiIsomorphisms B.obj g)
    (G : (M.baseChange E.incl.hom).toDGModule ⟶
      (N.baseChange (E.push φ).incl.hom).toDGModule.restrictScalars (E.pushHom φ).hom)
    (hG : ∀ m, G.toLinearMap (M.toBaseChange E.incl.hom m) =
      N.toBaseChange (E.push φ).incl.hom (g.toLinearMap m)) :
    DGModule.quasiIsomorphisms E.total.obj G := fun n => by
  refine (E.isMonomialFamily_cellCopy M hB).quasiIso ((E.push φ).isMonomialFamily_cellCopy N hC)
    (g := g.toLinearMap.toAddMonoidHom) (G := G.toLinearMap.toAddMonoidHom) (fun h => g.map_mem h)
    g.map_d hg (fun e m => ?_) G.map_d n
  refine (G.toLinearMap.map_smul (E.monomialElement e.1) _).trans ?_
  refine congrArg₂ (fun (s : (E.push φ).total.obj.carrier)
    (z : (N.baseChange (E.push φ).incl.hom).toDGModule.carrier) => s • z) ?_ (hG m)
  exact ((E.pushHom_apply φ _).trans (E.pushCoeff_monomial φ e.1 1)).trans
    (congrArg _ (map_one φ.hom.toAlgHom))

end DerivedGeometry.CellExtension
