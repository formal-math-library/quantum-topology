import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange

/-!
# Base change of semifree resolutions of K-projective complexes

Let a semifree module over an algebra `A` in degree zero map by a quasi-isomorphism to a
K-projective complex `K` of `A`-modules, let `g : A → B` be a map of algebras and `σ : K → L` a
`g`-semilinear map of complexes under which `L` is the extension of scalars of `K`.  Then the base
change of the semifree module maps by a quasi-isomorphism to `L`.

## Main definitions and results

* `ModuleCat.extendLift σ`: the map out of the extension of scalars given by a semilinear map;
* `CochainComplex.extendLiftMap`: the same for complexes;
* `DerivedGeometry.DGModule.quasiIsomorphisms_baseChangeLift_of_isKProjective`.
-/

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings

noncomputable section

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {M : ModuleCat.{u} R}
  {N : ModuleCat.{u} S}

/-- The map out of the extension of scalars given by a semilinear map. -/
def extendLift (σ : M →ₛₗ[f] N) : (extendScalars.{u, u, u} f).obj M ⟶ N :=
  ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f
    (ofHom (Y := (restrictScalars f).obj N)
      { toFun := σ, map_add' := σ.map_add, map_smul' := σ.map_smulₛₗ })

/-- The value on a pure tensor. -/
theorem extendLift_tmul (σ : M →ₛₗ[f] N) (s : S) (m : M) :
    extendLift σ (s ⊗ₜ[R,f] m) = s • σ m :=
  rfl

/-- The map given by a semilinear map has its values on `1 ⊗ m`. -/
theorem extendLift_one_tmul (σ : M →ₛₗ[f] N) (m : M) :
    extendLift σ ((1 : S) ⊗ₜ[R,f] m) = σ m :=
  one_smul S (σ m)

end ModuleCat

namespace CochainComplex

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
  {K : CochainComplex (ModuleCat.{u} R) ℤ} {L : CochainComplex (ModuleCat.{u} S) ℤ}

/-- The map of complexes out of the extension of scalars given by a semilinear map of
complexes. -/
def extendLiftMap (σ : ∀ n, K.X n →ₛₗ[f] L.X n)
    (hσ : ∀ n n' (x : K.X n), σ n' ((K.d n n').hom x) = (L.d n n').hom (σ n x)) :
    ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex _).obj K ⟶ L where
  f n := ModuleCat.extendLift (σ n)
  comm' i j _ := by
    refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
    show (L.d i j).hom (ModuleCat.extendLift (σ i) ((1 : S) ⊗ₜ[R,f] m)) =
      ModuleCat.extendLift (σ j) ((1 : S) ⊗ₜ[R,f] (K.d i j).hom m)
    exact ((congrArg (L.d i j).hom (ModuleCat.extendLift_one_tmul (σ i) m)).trans
      (hσ i j m).symm).trans (ModuleCat.extendLift_one_tmul (σ j) ((K.d i j).hom m)).symm

end CochainComplex

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] (g : A →ₐ[k] B)

attribute [local instance] degreeZeroModule

section Inclusion

variable {K : CochainComplex (ModuleCat.{u} A) ℤ} {L : CochainComplex (ModuleCat.{u} B) ℤ}

theorem sumMap_inclAt (σ : ∀ n, K.X n →ₛₗ[g.toRingHom] L.X n) (n m : ℤ) (h : -n = m) (y : K.X m) :
    sumMap g σ (inclAt K n m h y) = inclAt L n m h (σ m y) := by
  subst h
  exact sumMap_of g σ n y

end Inclusion

variable (P : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj)

/-- The pieces of a semifree module in those of its base change. -/
def pieceBaseChange (m : ℤ) :
    (degreeCochain P.toDGModule).X m →ₛₗ[g.toRingHom]
      (degreeCochain (P.baseChange (degreeZeroHom g)).toDGModule).X m where
  toFun x := cochainMk _ m (P.toBaseChange (degreeZeroHom g) (cochainVal _ x))
    (P.toBaseChange_mem _ (cochainVal_mem _ x))
  map_add' _ _ := Subtype.ext (map_add (P.toBaseChange (degreeZeroHom g)) _ _)
  map_smul' a x := Subtype.ext (P.toBaseChange_smul (degreeZeroHom g) a (cochainVal _ x))

theorem pieceBaseChange_d (n n' : ℤ) (x : (degreeCochain P.toDGModule).X n) :
    pieceBaseChange g P n' (((degreeCochain P.toDGModule).d n n').hom x) =
      ((degreeCochain (P.baseChange (degreeZeroHom g)).toDGModule).d n n').hom
        (pieceBaseChange g P n x) := by
  by_cases h : n + 1 = n'
  · refine cochainVal_injective _ _ ?_
    rw [cochainVal_d _ n n' h]
    show P.toBaseChange (degreeZeroHom g) (cochainVal _ (((degreeCochain P.toDGModule).d n n').hom x))
      = _
    rw [cochainVal_d _ n n' h]
    exact P.toBaseChange_d (degreeZeroHom g) _
  · rw [(degreeCochain P.toDGModule).shape n n' h,
      (degreeCochain (P.baseChange (degreeZeroHom g)).toDGModule).shape n n' h]
    exact map_zero _

/-- The base change of a semifree module has the extensions of scalars as its pieces. -/
theorem bijective_extendLift_pieceBaseChange (m : ℤ) :
    Function.Bijective (ModuleCat.extendLift (pieceBaseChange g P m)) := by
  classical
  let E := (ModuleCat.extendScalars g.toRingHom).obj ((degreeCochain P.toDGModule).X m)
  let genAt : P.basis → (degreeCochain P.toDGModule).X m := fun i =>
    if h : P.degree i = -m then cochainMk _ m (P.gen i).val (h ▸ P.gen_mem i) else 0
  let v : P.basis → E := fun i => (1 : B) ⊗ₜ[A,g.toRingHom] genAt i
  let r : (P.basis →₀ B) →ₗ[B] E := Finsupp.linearCombination B v
  have hsupp : ∀ {C : Type u} [CommRing C] [Algebra k C] (Q : SemifreeModule
      (CommDGAlgCat.ofAlgebra k C).obj) (y : Q.basis →₀ C),
      y ∈ Q.degSubgroup (-m) → ∀ i, y i ≠ 0 → Q.degree i = -m := by
    intro C _ _ Q y hy i hi
    by_contra hne
    exact hi (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (fun h => hne (by omega)) (hy i))
  refine ⟨fun z w e => ?_, fun x => ?_⟩
  · let val : (degreeCochain (P.baseChange (degreeZeroHom g)).toDGModule).X m →+ (P.basis →₀ B) :=
      ((degreePiece (P.baseChange (degreeZeroHom g)).toDGModule (-m)).subtype).toAddMonoidHom
    let back : E →+ E := r.toAddMonoidHom.comp
      (val.comp (ModuleCat.extendLift (pieceBaseChange g P m)).hom.toAddMonoidHom)
    have hleft : ∀ z : E, back z = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero back
      | add z w hz hw => exact (map_add back z w).trans (congrArg₂ (· + ·) hz hw)
      | tmul b x =>
        let y : P.basis →₀ A := cochainVal _ x
        have hy : y.sum (fun i c => c • genAt i) = x := by
          refine cochainVal_injective _ _ ?_
          rw [Finsupp.sum]
          refine (map_sum ((degreePiece P.toDGModule (-m)).subtype) (fun i => y i • genAt i)
            y.support).trans ?_
          refine (Finset.sum_congr rfl fun i hi => ?_).trans y.sum_single
          show y i • cochainVal _ (genAt i) = _
          rw [show genAt i = _ from dif_pos (hsupp P y (cochainVal_mem _ x) i
            (Finsupp.mem_support_iff.1 hi))]
          exact (Finsupp.smul_single (y i) i (1 : A)).trans (congrArg _ (mul_one (y i)))
        have hx : r (P.toBaseChange (degreeZeroHom g) y) = (1 : B) ⊗ₜ[A,g.toRingHom] x := by
          let tm : (degreeCochain P.toDGModule).X m →+ E :=
            AddMonoidHom.mk' (fun y => ((1 : B) ⊗ₜ[A,g.toRingHom] y : E))
              (fun c d => TensorProduct.tmul_add _ _ _)
          have hsum : tm x = ∑ i ∈ y.support, tm (y i • genAt i) :=
            (congrArg tm hy.symm).trans (map_sum tm (fun i => y i • genAt i) y.support)
          refine Eq.trans ?_ hsum.symm
          refine ((Finsupp.linearCombination_apply B (y.mapRange g (map_zero g))).trans
            (Finsupp.sum_mapRange_index fun i => zero_smul B (v i))).trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine (ModuleCat.ExtendScalars.smul_tmul g.toRingHom (g (y i)) 1 (genAt i)).trans ?_
          refine Eq.trans ?_ ((TensorProduct.mk A ((ModuleCat.restrictScalars g.toRingHom).obj
            (ModuleCat.of B B)) ((degreeCochain P.toDGModule).X m) (1 : B)).map_smul
              (y i) (genAt i)).symm
          exact rfl
        refine (congrArg (fun t => r (val t))
          (ModuleCat.extendLift_tmul (pieceBaseChange g P m) b x)).trans ?_
        exact (map_smul r (show B from b) (P.toBaseChange (degreeZeroHom g) y)).trans
          ((congrArg ((show B from b) • ·) hx).trans
            ((ModuleCat.ExtendScalars.smul_tmul g.toRingHom (show B from b) 1 x).trans
            (congrArg (· ⊗ₜ[A,g.toRingHom] x) (mul_one (show B from b)))))
    exact (hleft z).symm.trans ((congrArg (fun t => r (val t)) e).trans (hleft w))
  · let y : P.basis →₀ B := cochainVal _ x
    refine ⟨r y, cochainVal_injective _ _ ?_⟩
    have hy : y ∈ (P.baseChange (degreeZeroHom g)).degSubgroup (-m) := cochainVal_mem _ x
    show cochainVal _ (ModuleCat.extendLift (pieceBaseChange g P m)
      (Finsupp.linearCombination B v y)) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine (map_sum ((degreePiece (P.baseChange (degreeZeroHom g)).toDGModule (-m)).subtype) _
      y.support).trans ?_
    refine (Finset.sum_congr rfl fun i hi => ?_).trans y.sum_single
    rw [map_smul, ModuleCat.extendLift_one_tmul]
    show y i • P.toBaseChange (degreeZeroHom g) (cochainVal _ (genAt i)) = _
    rw [show genAt i = _ from dif_pos (hsupp (P.baseChange (degreeZeroHom g)) y hy i
      (Finsupp.mem_support_iff.1 hi))]
    exact (congrArg (y i • ·) (P.toBaseChange_gen (degreeZeroHom g) i)).trans
      ((Finsupp.smul_single (y i) i (1 : B)).trans (congrArg _ (mul_one (y i))))

variable {P} {K : CochainComplex (ModuleCat.{u} A) ℤ} {L : CochainComplex (ModuleCat.{u} B) ℤ}

/-- Over a K-projective complex the base change of a semifree resolution is a resolution. -/
theorem quasiIsomorphisms_baseChangeLift_of_isKProjective [K.IsKProjective]
    {ρ : P.toDGModule ⟶ ofComplex k K}
    (hρ : quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj ρ)
    (σ : ∀ n, K.X n →ₛₗ[g.toRingHom] L.X n)
    (hσ : ∀ n n' (x : K.X n), σ n' ((K.d n n').hom x) = (L.d n n').hom (σ n x))
    (hbij : ∀ n, Function.Bijective (ModuleCat.extendLift (σ n)))
    {f : P.toDGModule ⟶ (ofComplex k L).restrictScalars (degreeZeroHom g)}
    (hf : ∀ x, f.toLinearMap x = sumMap g σ (ρ.toLinearMap x)) :
    quasiIsomorphisms (CommDGAlgCat.ofAlgebra k B).obj
      (baseChangeLift (degreeZeroHom g) f) := by
  rw [← quasiIso_degreeCochainMap_iff]
  let φ : degreeCochain P.toDGModule ⟶ K :=
    degreeCochainMap ρ ≫ (cochainOfComplexIso K).inv
  have : QuasiIso (degreeCochainMap ρ) := (quasiIso_degreeCochainMap_iff ρ).2 hρ
  have : QuasiIso φ := inferInstanceAs (QuasiIso (degreeCochainMap ρ ≫ _))
  have := P.isKProjective_degreeCochain
  have : QuasiIso (((ModuleCat.extendScalars g.toRingHom).mapHomologicalComplex _).map φ) :=
    CochainComplex.IsKFlat.quasiIso_extendScalars g.toRingHom
      (CochainComplex.isKFlat_of_isKProjective _) (CochainComplex.isKFlat_of_isKProjective _) φ
  let eP := CochainComplex.extendLiftMap (pieceBaseChange g P) (pieceBaseChange_d g P)
  let eL := CochainComplex.extendLiftMap σ hσ
  have : ∀ n, IsIso (eP.f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_extendLift_pieceBaseChange g P n)
  have : ∀ n, IsIso (eL.f n) := fun n => (ConcreteCategory.isIso_iff_bijective _).2 (hbij n)
  have : IsIso eP := HomologicalComplex.Hom.isIso_of_components eP
  have : IsIso eL := HomologicalComplex.Hom.isIso_of_components eL
  have sq : eP ≫ degreeCochainMap (baseChangeLift (degreeZeroHom g) f) =
      ((ModuleCat.extendScalars g.toRingHom).mapHomologicalComplex _).map φ ≫ eL ≫
        (cochainOfComplexIso L).hom := by
    ext n : 1
    refine ModuleCat.ExtendScalars.hom_ext fun x => cochainVal_injective _ _ ?_
    show (baseChangeLift (degreeZeroHom g) f).toLinearMap
        (cochainVal _ (ModuleCat.extendLift (pieceBaseChange g P n) ((1 : B) ⊗ₜ[A,g.toRingHom] x))) =
      inclAt L (-n) n (neg_neg n)
        (ModuleCat.extendLift (σ n) ((1 : B) ⊗ₜ[A,g.toRingHom] (φ.f n) x))
    rw [ModuleCat.extendLift_one_tmul, ModuleCat.extendLift_one_tmul, ← sumMap_inclAt]
    refine (congrArg (fun e => e.toLinearMap (cochainVal _ x))
      (toBaseChangeHom_baseChangeLift (degreeZeroHom g) f)).trans ((hf _).trans ?_)
    refine congrArg (sumMap g σ) ?_
    refine ((cochainVal_degreeCochainMap ρ x).symm.trans ?_)
    exact congrArg (cochainVal _) (congrArg (fun e => (e.f n) x)
      ((Category.assoc _ _ _).trans (((congrArg (degreeCochainMap ρ ≫ ·)
        (cochainOfComplexIso K).inv_hom_id)).trans (Category.comp_id _)))).symm
  have : QuasiIso (eP ≫ degreeCochainMap (baseChangeLift (degreeZeroHom g) f)) := by
    rw [sq]
    infer_instance
  exact quasiIso_of_comp_left eP _

end DerivedGeometry.DGModule
