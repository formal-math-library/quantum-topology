import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedDegreeZero
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Whiskering

/-!
# Dg modules over homology in degree zero are complexes

A dg module over `H₀(R)`, in degree zero, is a chain complex of `H₀(R)`-modules, and the sum of
the terms of a complex is such a dg module.  The two passages respect quasi-isomorphisms and are
inverse up to natural isomorphism.

## Main definitions

* `DerivedGeometry.degComplexFunctor R`, `DerivedGeometry.sumComplexFunctor R`;
* `DerivedGeometry.degSumCounit R`, `DerivedGeometry.sumDegUnit R`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

section Deg

variable {M N : DGModule (zeroHomologyAlgebra R)}

/-- A dg module over `H₀(R)` is a module over it. -/
noncomputable instance zeroHomologyModule (M : DGModule (zeroHomologyAlgebra R)) :
    Module (CommDGAlgCat.zeroHomology R) M.carrier :=
  M.module

/-- The pieces of a dg module over `H₀(R)` are submodules. -/
def degSubmodule (M : DGModule (zeroHomologyAlgebra R)) (n : ℤ) :
    Submodule (CommDGAlgCat.zeroHomology R) M.carrier where
  toAddSubmonoid := (M.deg n).toAddSubmonoid
  smul_mem' b x hx := by
    have h : (0 : ℤ) + n = n := zero_add n
    exact h ▸ M.smul_mem (mem_zeroHomologyDeg_zero R b) hx

/-- The differential of a dg module over `H₀(R)` is linear. -/
theorem d_smul_zeroHomology (M : DGModule (zeroHomologyAlgebra R)) (b : CommDGAlgCat.zeroHomology R)
    (x : M.carrier) : M.d (b • x) = b • M.d x := by
  refine (M.d_smul x (mem_zeroHomologyDeg_zero R b)).trans ?_
  show (0 : CommDGAlgCat.zeroHomology R) • x + _ = _
  rw [zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The differential between two degrees. -/
noncomputable def degD (M : DGModule (zeroHomologyAlgebra R)) (n : ℤ) :
    ModuleCat.of (CommDGAlgCat.zeroHomology R) (degSubmodule M (n + 1)) ⟶
      ModuleCat.of (CommDGAlgCat.zeroHomology R) (degSubmodule M n) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨M.d x.1, by
        have h : M.d x.1 ∈ M.deg (n + 1 - 1) := M.d_mem x.2
        rwa [add_sub_cancel_right] at h⟩
      map_add' := fun x y => Subtype.ext (map_add M.d x.1 y.1)
      map_smul' := fun b x => Subtype.ext (d_smul_zeroHomology M b x.1) }

theorem degD_comp (M : DGModule (zeroHomologyAlgebra R)) (n : ℤ) :
    degD M (n + 1) ≫ degD M n = 0 := by
  ext x
  exact M.d_d x.1

/-- The complex of the pieces of a dg module over `H₀(R)`. -/
noncomputable def degComplex (M : DGModule (zeroHomologyAlgebra R)) :
    ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ :=
  ChainComplex.of (fun n => ModuleCat.of (CommDGAlgCat.zeroHomology R) (degSubmodule M n))
    (degD M) (degD_comp M)

/-- An element of a term of the complex of pieces, in the module. -/
def degVal (n : ℤ) (x : (degComplex M).X n) : M.carrier :=
  (show degSubmodule M n from x).1

/-- A homogeneous element as an element of the complex of pieces. -/
def degMk (n : ℤ) (x : M.carrier) (hx : x ∈ M.deg n) : (degComplex M).X n :=
  (⟨x, hx⟩ : degSubmodule M n)

theorem degVal_mem (n : ℤ) (x : (degComplex M).X n) : degVal n x ∈ M.deg n :=
  (show degSubmodule M n from x).2

theorem degVal_degMk (n : ℤ) (x : M.carrier) (hx : x ∈ M.deg n) :
    degVal n (degMk n x hx) = x :=
  rfl

theorem degVal_injective (n : ℤ) : Function.Injective (degVal (M := M) n) :=
  Subtype.val_injective

theorem degVal_d (n : ℤ) (x : (degComplex M).X (n + 1)) :
    degVal n ((degComplex M).d (n + 1) n x) = M.d (degVal (n + 1) x) := by
  have h : (degComplex M).d (n + 1) n = degD M n :=
    ChainComplex.of_d
      (fun n => ModuleCat.of (CommDGAlgCat.zeroHomology R) (degSubmodule M n)) (degD M) n
  exact congrArg (fun φ : (degComplex M).X (n + 1) ⟶ (degComplex M).X n => degVal n (φ x)) h

/-- The map of the complexes of pieces induced by a map. -/
noncomputable def degChainMap (f : M ⟶ N) : degComplex M ⟶ degComplex N where
  f n := ModuleCat.ofHom
    { toFun := fun x => degMk n (f.toLinearMap (degVal n x)) (f.map_mem (degVal_mem n x))
      map_add' := fun x y => Subtype.ext (map_add f.toLinearMap (degVal n x) (degVal n y))
      map_smul' := fun b x => Subtype.ext (map_smul f.toLinearMap b (degVal n x)) }
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    ext x
    refine degVal_injective j ?_
    show degVal j ((degComplex N).d (j + 1) j (degMk _ _ _)) =
      degVal j (degMk j (f.toLinearMap (degVal j ((degComplex M).d (j + 1) j x))) _)
    rw [degVal_d, degVal_degMk, degVal_degMk, degVal_d, f.map_d]

theorem degVal_degChainMap (f : M ⟶ N) (n : ℤ) (x : (degComplex M).X n) :
    degVal n ((degChainMap f).f n x) = f.toLinearMap (degVal n x) :=
  rfl

variable (R) in
/-- A dg module over `H₀(R)` as a chain complex, functorially. -/
noncomputable def degComplexFunctor :
    DGModule (zeroHomologyAlgebra R) ⥤
      ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ where
  obj := degComplex
  map f := degChainMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A quasi-isomorphism of dg modules gives one of complexes. -/
theorem quasiIso_degChainMap {f : M ⟶ N}
    (hf : DGModule.quasiIsomorphisms (zeroHomologyAlgebra R) f) :
    QuasiIso (degChainMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1) (by simp) (by simp)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right]
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, hx, w, hw, e⟩ := (hf (m + 1)).1 (degVal _ z) ⟨degVal_mem _ z,
      (degVal_d m z).symm.trans (congrArg (degVal m) hz)⟩
    refine ⟨degMk _ x hx.1, degMk _ (-w) (neg_mem hw),
      degVal_injective m ((degVal_d m _).trans hx.2), degVal_injective _ ?_⟩
    show degVal (m + 1) z = f.toLinearMap x + degVal (m + 1) ((degComplex N).d (m + 1 + 1) (m + 1) _)
    rw [degVal_d, degVal_degMk, map_neg, e]
    abel
  · obtain ⟨y, hy, e⟩ := (hf (m + 1)).2 (degVal _ x) ⟨degVal_mem _ x,
      (degVal_d m x).symm.trans (congrArg (degVal m) hx)⟩
      ⟨degVal _ w, degVal_mem _ w, ((congrArg (degVal _) hw).trans (degVal_d (m + 1) w)).symm⟩
    exact ⟨degMk _ y hy, degVal_injective _ ((degVal_d (m + 1) _).trans e).symm⟩

end Deg

section Sum

variable (C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ)

/-- A term in the sum of the terms. -/
noncomputable abbrev inSum (n : ℤ) : C.X n →ₗ[CommDGAlgCat.zeroHomology R] ⨁ n, C.X n :=
  DirectSum.lof (CommDGAlgCat.zeroHomology R) ℤ (fun n => C.X n) n

/-- The differential of the sum of the terms of a complex. -/
noncomputable def sumD :
    (⨁ n, C.X n) →ₗ[CommDGAlgCat.zeroHomology R] ⨁ n, C.X n :=
  DirectSum.toModule _ _ _ fun n => (inSum C (n - 1)).comp (C.d n (n - 1)).hom

theorem sumD_inSum (n : ℤ) (x : C.X n) :
    sumD C (inSum C n x) = inSum C (n - 1) (C.d n (n - 1) x) :=
  DirectSum.toModule_lof (R := CommDGAlgCat.zeroHomology R) (M := fun n => C.X n) n x

theorem sumD_inSum_succ (n : ℤ) (x : C.X (n + 1)) :
    sumD C (inSum C (n + 1) x) = inSum C n (C.d (n + 1) n x) := by
  rw [sumD_inSum]
  generalize he : n + 1 - 1 = m
  obtain rfl : m = n := by omega
  rfl

theorem inSum_injective (n : ℤ) : Function.Injective (inSum C n) :=
  DirectSum.of_injective (β := fun n => C.X n) n

theorem sum_induction {P : (⨁ n, C.X n) → Prop} (x : ⨁ n, C.X n) (h₀ : P 0)
    (h₁ : ∀ n y, P (inSum C n y)) (h₂ : ∀ y z, P y → P z → P (y + z)) : P x :=
  DirectSum.induction_on x h₀ h₁ h₂

theorem isInternal_sumDeg :
    DirectSum.IsInternal fun n => (inSum C n).toAddMonoidHom.range := by
  classical
  let r : (⨁ n, C.X n) →+ ⨁ n, (inSum C n).toAddMonoidHom.range :=
    DirectSum.map fun n => (inSum C n).toAddMonoidHom.rangeRestrict
  have hr : Function.Surjective r :=
    (DirectSum.map_surjective _).2 fun n => (inSum C n).toAddMonoidHom.rangeRestrict_surjective
  have hid : ∀ x, DirectSum.coeAddMonoidHom (fun n => (inSum C n).toAddMonoidHom.range) (r x) =
      x := fun x => by
    induction x using sum_induction with
    | h₀ => simp only [map_zero]
    | h₂ y z hy hz => simp only [map_add, hy, hz]
    | h₁ n y =>
      have e : r (inSum C n y) = DirectSum.of (fun n => (inSum C n).toAddMonoidHom.range) n
          ((inSum C n).toAddMonoidHom.rangeRestrict y) :=
        DirectSum.map_of (f := fun n => (inSum C n).toAddMonoidHom.rangeRestrict) n y
      rw [e, DirectSum.coeAddMonoidHom_of]
      rfl
  refine ⟨fun x y hxy => ?_, fun x => ⟨r x, hid x⟩⟩
  obtain ⟨a, rfl⟩ := hr x
  obtain ⟨b, rfl⟩ := hr y
  exact congrArg r ((hid a).symm.trans (hxy.trans (hid b)))

/-- The sum of the terms of a complex, as a dg module over `H₀(R)`. -/
noncomputable def sumComplex : DGModule (zeroHomologyAlgebra R) where
  carrier := ⨁ n, C.X n
  addCommGroup := inferInstance
  module := (inferInstance : Module (CommDGAlgCat.zeroHomology R) (⨁ n, C.X n))
  deg n := (inSum C n).toAddMonoidHom.range
  isInternal := isInternal_sumDeg C
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨y, rfl⟩ := hx
      rw [zero_add]
      exact ⟨(show CommDGAlgCat.zeroHomology R from a) • y,
        (inSum C n).map_smul (show CommDGAlgCat.zeroHomology R from a) y⟩
    · obtain rfl : a = 0 := eq_zero_of_mem_zeroHomologyDeg R hm ha
      exact (zero_smul (CommDGAlgCat.zeroHomology R) x).symm ▸ zero_mem _
  d := (sumD C).toAddMonoidHom
  d_mem := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨C.d n (n - 1) x, (sumD_inSum C n x).symm⟩
  d_d x := by
    show sumD C (sumD C x) = 0
    induction x using sum_induction with
    | h₀ => simp only [map_zero]
    | h₂ y z hy hz => simp only [map_add, hy, hz, add_zero]
    | h₁ n y =>
      rw [sumD_inSum, sumD_inSum, ← ConcreteCategory.comp_apply, C.d_comp_d]
      exact map_zero _
  d_smul {m a} x ha := by
    show sumD C ((show CommDGAlgCat.zeroHomology R from a) • x) =
      (0 : CommDGAlgCat.zeroHomology R) • x +
        (m.negOnePow : ℤ) • ((show CommDGAlgCat.zeroHomology R from a) • sumD C x)
    by_cases hm : m = 0
    · subst hm
      simp
    · obtain rfl : a = 0 := eq_zero_of_mem_zeroHomologyDeg R hm ha
      simp

/-- The sum of the components of a chain map, as a linear map. -/
noncomputable abbrev sumLinearMap
    {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ} (φ : C ⟶ D) :
    (⨁ n, C.X n) →ₗ[CommDGAlgCat.zeroHomology R] ⨁ n, D.X n :=
  DirectSum.lmap fun n => (φ.f n).hom

theorem sumLinearMap_inSum {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ}
    (φ : C ⟶ D) (n : ℤ) (x : C.X n) :
    sumLinearMap φ (inSum C n x) = inSum D n (φ.f n x) :=
  DirectSum.lmap_lof (fun n => (φ.f n).hom) n x

/-- The sum of the components of a chain map. -/
noncomputable def sumMap {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ}
    (φ : C ⟶ D) : sumComplex C ⟶ sumComplex D where
  toLinearMap :=
    { toFun := fun x => sumLinearMap φ x
      map_add' := (sumLinearMap φ).map_add
      map_smul' := fun b x => (sumLinearMap φ).map_smul b x }
  map_mem := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨φ.f n x, (sumLinearMap_inSum φ n x).symm⟩
  map_d x := by
    show sumLinearMap φ (sumD C x) = sumD D (sumLinearMap φ x)
    induction x using sum_induction with
    | h₀ => simp only [map_zero]
    | h₂ y z hy hz => simp only [map_add, hy, hz]
    | h₁ n y =>
      rw [sumD_inSum, sumLinearMap_inSum, sumLinearMap_inSum, sumD_inSum,
        ← ConcreteCategory.comp_apply, ← φ.comm, ConcreteCategory.comp_apply]

variable (R) in
/-- The sum of the terms, functorially. -/
noncomputable def sumComplexFunctor :
    ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ ⥤
      DGModule (zeroHomologyAlgebra R) where
  obj := sumComplex
  map := sumMap
  map_id C := DGModule.hom_ext fun x => by
    show sumLinearMap (𝟙 C) x = x
    exact DFunLike.congr_fun DirectSum.lmap_id x
  map_comp φ ψ := DGModule.hom_ext fun x => by
    show sumLinearMap (φ ≫ ψ) x = sumLinearMap ψ (sumLinearMap φ x)
    exact DFunLike.congr_fun (DirectSum.lmap_comp (fun n => (φ.f n).hom) fun n => (ψ.f n).hom) x

/-- A quasi-isomorphism of complexes gives one of dg modules. -/
theorem quasiIsomorphisms_sumMap
    {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ} (φ : C ⟶ D)
    [QuasiIso φ] : DGModule.quasiIsomorphisms (zeroHomologyAlgebra R) (sumMap φ) := by
  intro n
  obtain ⟨hs, hi⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff φ (n + 1) n (n - 1) (by simp)
    (by simp)).1 (inferInstance : QuasiIsoAt φ n)
  have hcyc : ∀ (E : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ) (x : E.X n),
      sumD E (inSum E n x) = 0 → E.d n (n - 1) x = 0 := fun E x h =>
    inSum_injective E (n - 1) ((sumD_inSum E n x).symm.trans (h.trans (map_zero _).symm))
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨y', rfl⟩ := hy.1
    obtain ⟨x, w, hx, e⟩ := hs y' (hcyc D y' hy.2)
    refine ⟨inSum C n x, ⟨⟨x, rfl⟩, ?_⟩, inSum D (n + 1) (-w), ⟨-w, rfl⟩, ?_⟩
    · show sumD C (inSum C n x) = 0
      rw [sumD_inSum, hx]
      exact map_zero _
    · show sumD D (inSum D (n + 1) (-w)) = sumLinearMap φ (inSum C n x) - inSum D n y'
      rw [sumLinearMap_inSum, sumD_inSum_succ, map_neg, e, map_add, map_neg]
      abel
  · obtain ⟨x', rfl⟩ := hx.1
    obtain ⟨w, ⟨w', rfl⟩, e⟩ := hb
    have e' : φ.f n x' = D.d (n + 1) n w' := inSum_injective D n
      ((sumLinearMap_inSum φ n x').symm.trans (e.symm.trans (sumD_inSum_succ D n w')))
    obtain ⟨y, hy⟩ := hi x' w' (hcyc C x' hx.2) e'
    exact ⟨inSum C (n + 1) y, ⟨y, rfl⟩,
      (sumD_inSum_succ C n y).trans (congrArg (inSum C n) hy.symm)⟩

/-- The term of a degree, read off from the sum. -/
noncomputable def degSumCounitApp (n : ℤ) : (degComplex (sumComplex C)).X n ⟶ C.X n :=
  ModuleCat.ofHom
    { toFun := fun x => DirectSum.component (CommDGAlgCat.zeroHomology R) ℤ (fun n => C.X n) n
        (degVal n x)
      map_add' := fun x y => map_add
        (DirectSum.component (CommDGAlgCat.zeroHomology R) ℤ (fun n => C.X n) n)
        (degVal n x) (degVal n y)
      map_smul' := fun b x => map_smul
        (DirectSum.component (CommDGAlgCat.zeroHomology R) ℤ (fun n => C.X n) n) b (degVal n x) }

theorem exists_eq_inSum {n : ℤ} (z : (degComplex (sumComplex C)).X n) :
    ∃ x, degVal n z = inSum C n x := by
  obtain ⟨x, hx⟩ := degVal_mem n z
  exact ⟨x, hx.symm⟩

theorem degSumCounitApp_eq {n : ℤ} {z : (degComplex (sumComplex C)).X n} {x : C.X n}
    (h : degVal n z = inSum C n x) : degSumCounitApp C n z = x :=
  (congrArg (DirectSum.component (CommDGAlgCat.zeroHomology R) ℤ (fun n => C.X n) n) h).trans
    (DirectSum.component.lof_self (M := fun n => C.X n) (CommDGAlgCat.zeroHomology R) n x)

theorem degSumCounitApp_comm (j : ℤ) (z : (degComplex (sumComplex C)).X (j + 1)) :
    C.d (j + 1) j (degSumCounitApp C (j + 1) z) =
      degSumCounitApp C j ((degComplex (sumComplex C)).d (j + 1) j z) := by
  obtain ⟨x, hx⟩ := exists_eq_inSum C z
  rw [degSumCounitApp_eq C hx]
  refine (degSumCounitApp_eq C ?_).symm
  rw [degVal_d, hx]
  exact sumD_inSum_succ C j x

theorem degSumCounitApp_naturality
    {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ} (φ : C ⟶ D) (n : ℤ)
    (z : (degComplex (sumComplex C)).X n) :
    degSumCounitApp D n ((degChainMap (sumMap φ)).f n z) = φ.f n (degSumCounitApp C n z) := by
  obtain ⟨x, hx⟩ := exists_eq_inSum C z
  rw [degSumCounitApp_eq C hx]
  refine degSumCounitApp_eq D ?_
  rw [degVal_degChainMap, hx]
  exact sumLinearMap_inSum φ n x

variable (R) in
/-- The pieces of the sum of a complex are its terms. -/
noncomputable def degSumCounit :
    sumComplexFunctor R ⋙ degComplexFunctor R ⟶ 𝟭 _ where
  app C :=
    { f := fun n => degSumCounitApp C n
      comm' := fun i j hij => by
        obtain rfl : j + 1 = i := hij
        exact ModuleCat.hom_ext (LinearMap.ext (degSumCounitApp_comm C j)) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext (degSumCounitApp_naturality φ n))

/-- The comparison with the pieces of the sum is a quasi-isomorphism. -/
theorem quasiIso_degSumCounit_app : QuasiIso ((degSumCounit R).app C) := by
  have : ∀ n, IsIso (((degSumCounit R).app C).f n) := fun n => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z z' h => ?_, fun x =>
      ⟨degMk n (inSum C n x) ⟨x, rfl⟩, degSumCounitApp_eq C rfl⟩⟩
    obtain ⟨x, hx⟩ := exists_eq_inSum C z
    obtain ⟨x', hx'⟩ := exists_eq_inSum C z'
    refine degVal_injective n (hx.trans (Eq.trans ?_ hx'.symm))
    exact congrArg (inSum C n) ((degSumCounitApp_eq C hx).symm.trans
      (h.trans (degSumCounitApp_eq C hx')))
  have := HomologicalComplex.Hom.isIso_of_components ((degSumCounit R).app C)
  infer_instance

end Sum

section Unit

variable (M N : DGModule (zeroHomologyAlgebra R))

/-- An element as the sum of its pieces. -/
noncomputable def toSumPieces : M.carrier →+ ⨁ n, (degComplex M).X n where
  toFun x :=
    let _ := M.isInternal.chooseDecomposition
    decomposeAddEquiv M.deg x
  map_zero' :=
    let _ := M.isInternal.chooseDecomposition
    map_zero (decomposeAddEquiv M.deg)
  map_add' x y :=
    let _ := M.isInternal.chooseDecomposition
    map_add (decomposeAddEquiv M.deg) x y

theorem toSumPieces_of_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    toSumPieces M x = inSum (degComplex M) n (degMk n x hx) := by
  let _ := M.isInternal.chooseDecomposition
  exact decompose_of_mem M.deg hx

theorem toSumPieces_bijective : Function.Bijective (toSumPieces M) := by
  let _ := M.isInternal.chooseDecomposition
  exact (decomposeAddEquiv M.deg).bijective

theorem toSumPieces_smul (b : CommDGAlgCat.zeroHomology R) (x : M.carrier) :
    toSumPieces M (b • x) = b • toSumPieces M x := by
  induction x using DGModule.induction_on with
  | h₀ => rw [smul_zero, map_zero, smul_zero]
  | hmem n y hy =>
    rw [toSumPieces_of_mem M hy, toSumPieces_of_mem M ((degSubmodule M n).smul_mem b hy)]
    exact (inSum (degComplex M) n).map_smul b (degMk n y hy)
  | hadd y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]

theorem toSumPieces_d (x : M.carrier) :
    toSumPieces M (M.d x) = sumD (degComplex M) (toSumPieces M x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp only [map_zero]
  | hadd y z hy hz => simp only [map_add, hy, hz]
  | hmem n y hy =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdy : M.d y ∈ M.deg m := by simpa using M.d_mem hy
    rw [toSumPieces_of_mem M hy, toSumPieces_of_mem M hdy, sumD_inSum_succ]
    exact congrArg _ (degVal_injective m (degVal_d m (degMk (m + 1) y hy)).symm)

variable (R) in
/-- A dg module over `H₀(R)` is the sum of the complex of its pieces. -/
noncomputable def sumDegUnit : 𝟭 _ ⟶ degComplexFunctor R ⋙ sumComplexFunctor R where
  app M :=
    ({ toLinearMap :=
        { toFun := fun x => toSumPieces M x
          map_add' := (toSumPieces M).map_add
          map_smul' := fun b x => toSumPieces_smul M b x }
       map_mem := fun {n x} hx => ⟨degMk n x hx, (toSumPieces_of_mem M hx).symm⟩
       map_d := fun x => toSumPieces_d M x } : DGModule.Hom M (sumComplex (degComplex M)))
  naturality M N f := DGModule.hom_ext fun x => by
    show toSumPieces N (f.toLinearMap x) = sumLinearMap (degChainMap f) (toSumPieces M x)
    induction x using DGModule.induction_on with
    | h₀ => simp only [map_zero]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hmem n y hy =>
      rw [toSumPieces_of_mem M hy, toSumPieces_of_mem N (f.map_mem hy), sumLinearMap_inSum]
      rfl

/-- The comparison with the sum of the pieces is a quasi-isomorphism. -/
theorem quasiIsomorphisms_sumDegUnit_app :
    DGModule.quasiIsomorphisms (zeroHomologyAlgebra R) ((sumDegUnit R).app M) :=
  DGModule.quasiIsomorphisms_of_bijective (toSumPieces_bijective M)
    (by
      rintro n _ ⟨x, rfl⟩
      exact ⟨degVal n x, degVal_mem n x, toSumPieces_of_mem M (degVal_mem n x)⟩)

end Unit

end DerivedGeometry
