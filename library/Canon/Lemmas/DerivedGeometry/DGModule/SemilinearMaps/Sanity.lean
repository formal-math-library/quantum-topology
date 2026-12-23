import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Checks of dg modules over varying algebras

A map of algebras and an additive map of modules form a map exactly when the second is semilinear,
of degree zero and commutes with the differentials, and a map is invertible exactly when both are
bijective.  The modules are fibred over the algebras by restriction of scalars, and the semifree
ones have pushforwards, their base changes.  The maps out of a semifree module are the choices of
values on the generators that respect degrees and differentials, and every module has a resolution
by a semifree one.  The algebra need not commute, as for the columns over the matrices.  Over the
complex conjugation of `ℂ` the conjugation is a map and the identity is none.  The group `ℤ / 2`
over `ℤ` is a module that is not semifree, and it is the homology of a semifree one.
-/

namespace DerivedGeometry.SemilinearMapsSanity

universe u v

open CategoryTheory DirectSum

section General

variable {k : Type v} [CommRing k] {X Y : DGModuleOver.{u} k}

/-- The maps over a map `φ` of algebras are the additive maps of modules that are semilinear over
`φ`, of degree zero and compatible with the differentials. -/
theorem exists_hom_iff (φ : X.alg ⟶ Y.alg) (f : X.module.carrier → Y.module.carrier) :
    (∃ g : X ⟶ Y, g.algHom = φ ∧ g.apply = f) ↔
      (∀ x y, f (x + y) = f x + f y) ∧ (∀ a x, f (a • x) = φ.toAlgHom a • f x) ∧
        (∀ n, ∀ x ∈ X.module.deg n, f x ∈ Y.module.deg n) ∧
          ∀ x, f (X.module.d x) = Y.module.d (f x) := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨g.apply_add, g.apply_smul, fun _ _ => g.apply_mem, g.apply_d⟩
  · rintro ⟨hadd, hsmul, hmem, hd⟩
    exact ⟨DGModuleOver.homMk φ (AddMonoidHom.mk' f hadd) hsmul (hmem _ _) hd, rfl, rfl⟩

/-- The inverse of a bijective map of graded groups that preserves degrees preserves them. -/
theorem mem_of_bijective {M : Type*} [AddCommGroup M] {N : Type*} [AddCommGroup N]
    {p : ℤ → AddSubgroup M} {q : ℤ → AddSubgroup N} (hp : DirectSum.IsInternal p)
    (hq : DirectSum.IsInternal q) (f : M →+ N) (hf : Function.Injective f)
    (h : ∀ n, ∀ x ∈ p n, f x ∈ q n) {n : ℤ} {x : M} (hx : f x ∈ q n) : x ∈ p n := by
  let _ := hp.chooseDecomposition
  let _ := hq.chooseDecomposition
  have key : ∀ (x : M) (m : ℤ), f (decompose p x m) = decompose q (f x) m := fun x m => by
    induction x using DirectSum.Decomposition.inductionOn p with
    | zero => simp
    | @homogeneous i y =>
      rcases eq_or_ne i m with rfl | hi
      · rw [decompose_of_mem_same _ y.2, decompose_of_mem_same _ (h _ _ y.2)]
      · rw [decompose_of_mem_ne _ y.2 hi, decompose_of_mem_ne _ (h _ _ y.2) hi, map_zero]
    | add y z hy hz => simp only [decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add,
        hy, hz]
  rw [← hf ((key x n).trans (decompose_of_mem_same _ hx))]
  exact (decompose p x n).2

/-- A map is an isomorphism exactly when it is bijective on the algebras and on the modules. -/
theorem isIso_iff (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.algHom.toAlgHom ∧ Function.Bijective f.apply := by
  constructor
  · intro
    refine ⟨Function.bijective_iff_has_inverse.2
        ⟨(inv f).algHom.toAlgHom, fun a => ?_, fun b => ?_⟩,
      Function.bijective_iff_has_inverse.2 ⟨(inv f).apply, fun x => ?_, fun y => ?_⟩⟩
    · exact congrArg (fun g : X ⟶ X => g.algHom.toAlgHom a) (IsIso.hom_inv_id f)
    · exact congrArg (fun g : Y ⟶ Y => g.algHom.toAlgHom b) (IsIso.inv_hom_id f)
    · exact congrArg (fun g : X ⟶ X => g.apply x) (IsIso.hom_inv_id f)
    · exact congrArg (fun g : Y ⟶ Y => g.apply y) (IsIso.inv_hom_id f)
  · rintro ⟨h, h'⟩
    let e := AlgEquiv.ofBijective f.algHom.toAlgHom h
    have he : ∀ b, f.algHom.toAlgHom (e.symm b) = b := e.apply_symm_apply
    let s := AddEquiv.ofBijective (AddMonoidHom.mk' f.apply f.apply_add) h'
    have hs : ∀ y, f.apply (s.symm y) = y := s.apply_symm_apply
    let φ : Y.alg ⟶ X.alg :=
      { toAlgHom := e.symm.toAlgHom
        map_mem := fun {n b} hb => mem_of_bijective (p := fun n => (X.alg.deg n).toAddSubgroup)
          (q := fun n => (Y.alg.deg n).toAddSubgroup)
          (Decomposition.isInternal X.alg.deg) (Decomposition.isInternal Y.alg.deg)
          f.algHom.toAlgHom.toLinearMap.toAddMonoidHom h.1 (fun _ _ => f.algHom.map_mem)
          ((he b).symm ▸ hb)
        map_d := fun b => h.1 <| (he _).trans <| by
          rw [f.algHom.map_d]
          exact congrArg _ (he b).symm }
    refine ⟨DGModuleOver.homMk φ s.symm.toAddMonoidHom (fun b y => h'.1 ?_) (fun {n y} hy => ?_)
      (fun y => h'.1 ?_), ?_, ?_⟩
    · exact (hs _).trans ((f.apply_smul _ _).trans (by
        rw [show f.algHom.toAlgHom (φ.toAlgHom b) = b from he b]
        exact congrArg _ (hs y))).symm
    · exact mem_of_bijective X.module.isInternal Y.module.isInternal
        (AddMonoidHom.mk' f.apply f.apply_add) h'.1 (fun _ _ => f.apply_mem)
        (show f.apply (s.symm y) ∈ Y.module.deg n from (hs y).symm ▸ hy)
    · exact (hs _).trans ((f.apply_d _).trans (congrArg _ (hs y))).symm
    · exact DGModuleOver.hom_ext (DGAlgCat.Hom.ext (AlgHom.ext e.symm_apply_apply))
        s.symm_apply_apply
    · exact DGModuleOver.hom_ext (DGAlgCat.Hom.ext (AlgHom.ext he)) hs

variable (k) in
/-- The algebra of a pair. -/
def toAlg : DGModuleOver.{u} k ⥤ DGAlgCat.{u} k where
  obj X := X.alg
  map f := f.algHom

/-- The dg modules over varying algebras are fibred over the algebras: the restriction of scalars
of a module along a map of algebras is its pullback. -/
theorem isFibered_toAlg : (toAlg.{u} k).IsFibered :=
  .of_exists_isStronglyCartesian fun Y A φ => by
    let f : (⟨A, Y.module.restrictScalars φ⟩ : DGModuleOver.{u} k) ⟶ Y := ⟨φ, 𝟙 _⟩
    refine ⟨_, f, { toIsHomLift := .map f, universal_property' := fun {X} ψ g hg => ?_ }⟩
    have h : ψ ≫ φ = g.algHom := IsHomLift.eq_of_isHomLift (toAlg k) (ψ ≫ φ) g
    let χ : X ⟶ ⟨A, Y.module.restrictScalars φ⟩ :=
      DGModuleOver.homMk ψ (AddMonoidHom.mk' g.apply g.apply_add)
        (fun a x => (g.apply_smul a x).trans (h ▸ rfl)) g.apply_mem g.apply_d
    refine ⟨χ, ⟨.map (p := toAlg k) χ, DGModuleOver.hom_ext h fun _ => rfl⟩, ?_⟩
    rintro χ' ⟨hχ, e⟩
    have h' : ψ = χ'.algHom := @IsHomLift.eq_of_isHomLift _ _ _ _ (toAlg k) _ _ ψ χ' hχ
    exact DGModuleOver.hom_ext h'.symm fun x => congrArg (fun t : X ⟶ Y => t.apply x) e

/-- The maps out of a semifree module over a map of algebras are the choices of values on the
generators that respect the degrees and the differentials. -/
theorem existsUnique_hom_semifree_iff (X : SemifreeOver.{u} k) (φ : X.alg ⟶ Y.alg)
    (y : X.module.basis → Y.module.carrier) :
    (∃! f : X.toDGModuleOver ⟶ Y, f.algHom = φ ∧ ∀ i, f.apply (X.module.gen i).val = y i) ↔
      ∀ i, y i ∈ Y.module.deg (X.module.degree i) ∧
        Y.module.d (y i) = (X.module.differential i).sum fun j a => φ.toAlgHom a • y j := by
  constructor
  · rintro ⟨f, ⟨rfl, h⟩, -⟩ i
    refine ⟨h i ▸ f.apply_mem (X.module.gen_mem i), ?_⟩
    rw [← h, ← f.apply_d, X.module.d_gen]
    refine (X.module.apply_eq_extend f.map _).trans (Finsupp.sum_congr fun j _ => ?_)
    exact congrArg _ (h j)
  · intro h
    let g : X.module.toDGModule ⟶ Y.module.restrictScalars φ :=
      X.module.lift y (fun i => (h i).1) fun i => (h i).2
    have hg : ∀ i, g.toLinearMap (X.module.gen i).val = y i := X.module.lift_gen _ _ _
    exact ⟨⟨φ, g⟩, ⟨rfl, hg⟩, fun f hf =>
      DGModuleOver.hom_ext_gen hf.1 fun i => (hf.2 i).trans (hg i).symm⟩

variable (k) in
/-- The algebra of a semifree module. -/
def semifreeToAlg : SemifreeOver.{u} k ⥤ DGAlgCat.{u} k where
  obj X := X.alg
  map f := DGModuleOver.Hom.algHom f

/-- A semifree module has a pushforward along every map of algebras, its base change. -/
theorem exists_isStronglyCocartesian (X : SemifreeOver.{u} k) {B : DGAlgCat.{u} k}
    (φ : X.alg ⟶ B) : ∃ (Y : SemifreeOver.{u} k) (f : X ⟶ Y),
      (semifreeToAlg k).IsStronglyCocartesian φ f := by
  let Y : SemifreeOver.{u} k := ⟨B, X.module.baseChange φ⟩
  let f : X ⟶ Y := ⟨φ, SemifreeModule.semilinearMap φ (M := X.module) (M' := Y.module) id
    (fun _ => rfl) fun i => (Finsupp.mapDomain_id (v := Y.module.differential i)).symm⟩
  have hf : ∀ i, DGModuleOver.Hom.apply f (X.module.gen i).val = (Y.module.gen i).val := fun i =>
    (SemifreeModule.pushChain_single φ id i 1).trans (congrArg _ (map_one φ.toAlgHom))
  refine ⟨Y, f, { toIsHomLift := .map (p := semifreeToAlg k) f
                  universal_property' := fun {Z} (ψ : B ⟶ Z.alg) g hg => ?_ }⟩
  have h : φ ≫ ψ = DGModuleOver.Hom.algHom g :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (semifreeToAlg k) _ _ (φ ≫ ψ) g hg
  have hy := (existsUnique_hom_semifree_iff X (DGModuleOver.Hom.algHom g) _).1
    ⟨g, ⟨rfl, fun _ => rfl⟩, fun f hf => DGModuleOver.hom_ext_gen hf.1 hf.2⟩
  obtain ⟨χ, ⟨hχ, e⟩, hu⟩ := (existsUnique_hom_semifree_iff (Y := Z.toDGModuleOver) Y ψ
    fun i => DGModuleOver.Hom.apply g (X.module.gen i).val).2 fun i => ⟨(hy i).1, by
      rw [(hy i).2, ← h]
      exact (Finsupp.sum_mapRange_index (f := φ.toAlgHom) (hf := map_zero _)
        (h := fun j b => ψ.toAlgHom b • DGModuleOver.Hom.apply g (X.module.gen j).val)
        fun _ => by rw [map_zero, zero_smul]).symm⟩
  have hf' : ∀ (χ : Y ⟶ Z) i, DGModuleOver.Hom.apply (f ≫ χ) (X.module.gen i).val =
      DGModuleOver.Hom.apply χ (Y.module.gen i).val := fun χ i =>
    congrArg (DGModuleOver.Hom.apply χ) (hf i)
  refine ⟨χ, ⟨hχ ▸ .map (p := semifreeToAlg k) (a := Y) (b := Z) χ, ?_⟩, fun χ' ⟨hχ', e'⟩ =>
    hu χ' ⟨?_, fun i => (hf' χ' i).symm.trans ?_⟩⟩
  · exact DGModuleOver.hom_ext_gen ((congrArg (φ ≫ ·) hχ).trans h) fun i => (hf' χ i).trans (e i)
  · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (semifreeToAlg k) Y Z ψ χ' hχ').symm
  · rw [e']

/-- Every module has a resolution by a semifree one over an isomorphic algebra: a map from it that
is surjective in each degree and has an acyclic kernel. -/
theorem exists_semifree_resolution (Y : DGModuleOver.{u} k) :
    ∃ (X : SemifreeOver.{u} k) (f : X.toDGModuleOver ⟶ Y), IsIso f.algHom ∧
      (∀ n, ∀ y ∈ Y.module.deg n, ∃ x ∈ X.module.toDGModule.deg n, f.apply x = y) ∧
        ∀ n, ∀ x ∈ X.module.toDGModule.deg n, f.apply x = 0 → X.module.toDGModule.d x = 0 →
          ∃ w ∈ X.module.toDGModule.deg (n + 1), f.apply w = 0 ∧ X.module.toDGModule.d w = x := by
  obtain ⟨M, f, h, h'⟩ := DGModule.exists_semifree_resolution Y.module
  exact ⟨⟨Y.alg, M⟩, DGModuleOver.homMk (𝟙 Y.alg) f.toLinearMap.toAddMonoidHom
    f.toLinearMap.map_smul f.map_mem f.map_d, inferInstanceAs (IsIso (𝟙 Y.alg)), h, h'⟩

end General

section Examples

/-- A map of commutative algebras, as a map of dg algebras in degree zero. -/
def degreeZeroHom {k A B : Type} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : (CommDGAlgCat.ofAlgebra k A).obj ⟶ (CommDGAlgCat.ofAlgebra k B).obj where
  toAlgHom := φ
  map_mem {n a} ha := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha, map_zero]
      exact zero_mem _
  map_d _ := map_zero φ

/-- The integral columns of length two are a module over the matrices of that size. -/
theorem exists_columns : ∃ X : DGModuleOver.{0} ℤ,
    X.alg = CommDGAlgCat.degreeZeroDGAlgCat ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Nonempty (X.module.carrier ≃+ (Fin 2 → ℤ)) := by
  let _ : Module (Matrix (Fin 2) (Fin 2) ℤ) (Fin 2 → ℤ) := Module.compHom (Fin 2 → ℤ)
    (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℤ ≃ₐ[ℤ] _).toAlgHom.toRingHom
  refine ⟨⟨_, { carrier := Fin 2 → ℤ
                deg := fun n => (CommDGAlgCat.degreeZeroDeg ℤ (Fin 2 → ℤ) n).toAddSubgroup
                isInternal := CommDGAlgCat.isInternal_degreeZeroDeg ℤ (Fin 2 → ℤ)
                smul_mem := fun {m n a x} ha hx => ?_
                d := 0
                d_mem := fun _ => zero_mem _
                d_d := fun _ => rfl
                d_smul := fun x _ => ?_ }⟩, rfl, ⟨AddEquiv.refl _⟩⟩
  · by_cases hm : m = 0
    · by_cases hn : n = 0
      · rw [hm, hn, add_zero]
        exact CommDGAlgCat.mem_degreeZeroDeg_zero (k := ℤ) _
      · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, smul_zero]
        exact zero_mem _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha, zero_smul]
      exact zero_mem _
  · simp

/-- The complex numbers over the real ones, with a module over them: themselves. -/
noncomputable abbrev complexLine : DGModuleOver.{0} ℝ :=
  ⟨(CommDGAlgCat.ofAlgebra ℝ ℂ).obj, .self _⟩

/-- The complex conjugation is a map over itself, and the identity of `ℂ` is not one. -/
theorem conj_semilinear :
    (∃ f : complexLine ⟶ complexLine, f.algHom = degreeZeroHom Complex.conjAe.toAlgHom ∧
      ∀ z : ℂ, f.apply z = (starRingEnd ℂ) z) ∧
    ¬ ∃ f : complexLine ⟶ complexLine, f.algHom = degreeZeroHom Complex.conjAe.toAlgHom ∧
      ∀ z : ℂ, f.apply z = z := by
  constructor
  · obtain ⟨f, hf, h⟩ := (exists_hom_iff (X := complexLine) (Y := complexLine)
      (degreeZeroHom Complex.conjAe.toAlgHom) (starRingEnd ℂ : ℂ → ℂ)).2
      ⟨map_add (starRingEnd ℂ), fun a z => map_mul (starRingEnd ℂ) (a : ℂ) (z : ℂ),
        fun _ _ => (degreeZeroHom Complex.conjAe.toAlgHom).map_mem, fun _ => map_zero _⟩
    exact ⟨f, hf, congrFun h⟩
  · rintro ⟨f, hf, h⟩
    have h' := f.apply_smul (Complex.I : ℂ) (1 : ℂ)
    rw [hf] at h'
    have e : (Complex.I * 1 : ℂ) = (starRingEnd ℂ) Complex.I * 1 :=
      (h _).symm.trans (h'.trans (congrArg _ (h 1)))
    have := congrArg Complex.im e
    norm_num at this

/-- The group `ℤ / 2` in degree zero over `ℤ` is a module to which no semifree module is
isomorphic. -/
theorem exists_not_semifree : ∃ Y : DGModuleOver.{0} ℤ, Y.alg = (CommDGAlgCat.ofAlgebra ℤ ℤ).obj ∧
    Nonempty (Y.module.carrier ≃+ ZMod 2) ∧
      ∀ X : SemifreeOver.{0} ℤ, IsEmpty (X.toDGModuleOver ≅ Y) := by
  refine ⟨⟨_, (DGModule.self (CommDGAlgCat.ofAlgebra ℤ (ZMod 2)).obj).restrictScalars
    (degreeZeroHom (Algebra.ofId ℤ (ZMod 2)))⟩, rfl, ⟨AddEquiv.refl _⟩, fun X => ⟨fun e => ?_⟩⟩
  obtain ⟨h, h'⟩ := (isIso_iff e.hom).1 inferInstance
  obtain ⟨x, hx⟩ := h'.2 (1 : ZMod 2)
  have h0 : e.hom.apply (x + x) = 0 := by
    rw [e.hom.apply_add, hx]
    exact (by decide : (1 + 1 : ZMod 2) = 0)
  have h1 : x + x = 0 := h'.1 (h0.trans (map_zero e.hom.map.toLinearMap).symm)
  have h2 : x = 0 := Finsupp.ext fun i => h.1 <| by
    have h3 := congrArg (fun y : X.module.basis →₀ X.alg.carrier => e.hom.algHom.toAlgHom (y i)) h1
    have h4 : e.hom.algHom.toAlgHom ((show X.module.basis →₀ X.alg.carrier from x) i) +
        e.hom.algHom.toAlgHom ((show X.module.basis →₀ X.alg.carrier from x) i) = (0 : ℤ) := by
      rw [← map_add]
      exact h3.trans (map_zero _)
    exact (show ∀ a : ℤ, a + a = 0 → a = 0 by omega) _ h4 |>.trans (map_zero _).symm
  rw [h2] at hx
  exact absurd ((map_zero e.hom.map.toLinearMap).symm.trans hx) (by decide : (0 : ZMod 2) ≠ 1)

/-- Two generators over `ℤ`, in degrees zero and one, with twice the first as the differential of
the second. -/
noncomputable abbrev doubling : SemifreeModule (CommDGAlgCat.ofAlgebra ℤ ℤ).obj where
  basis := Bool
  degree i := cond i 1 0
  rank i := cond i 1 0
  differential i := cond i (Finsupp.single false (2 : ℤ)) 0
  differential_mem i j := by
    cases i
    · exact zero_mem _
    · cases j
      · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
      · rw [show (cond true (Finsupp.single false (2 : ℤ)) 0) true = 0 from
          Finsupp.single_eq_of_ne (by decide)]
        exact zero_mem _
  rank_lt i j h := by
    cases i
    · exact absurd rfl h
    · cases j
      · exact zero_lt_one
      · exact absurd (Finsupp.single_eq_of_ne (by decide)) h
  differential_sq i := by
    cases i
    · exact map_zero _
    · exact (SemifreeModule.extendD_single _ _ _).trans (by simp)

/-- The differential of a combination of the two generators. -/
theorem doubling_d (x : Bool →₀ ℤ) :
    SemifreeModule.extendD _ doubling.differential x = Finsupp.single false (2 * x true) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.add_apply, mul_add, Finsupp.single_add]
  | single i c =>
    rw [SemifreeModule.extendD_single, Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero c)]
    cases i <;> simp [mul_comm]

/-- The group `ℤ / 2` has a resolution by a semifree module over `ℤ`. -/
theorem exists_resolution : ∃ X : SemifreeOver.{0} ℤ, X.alg = (CommDGAlgCat.ofAlgebra ℤ ℤ).obj ∧
    Nonempty (X.module.toDGModule.homology 0 ≃+ ZMod 2) ∧
      ∀ n ≠ 0, X.module.toDGModule.HomologyVanishes n := by
  have hdeg : ∀ (n : ℤ) (x : Bool →₀ ℤ), x ∈ doubling.toDGModule.deg n ↔
      (n ≠ 0 → x false = 0) ∧ (n ≠ 1 → x true = 0) := fun n x => by
    have h : ∀ m z : ℤ, z ∈ CommDGAlgCat.degreeZeroDeg ℤ ℤ m ↔ (m ≠ 0 → z = 0) := fun m z =>
      ⟨fun h hm => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm h, fun h => by
        by_cases hm : m = 0
        · exact hm ▸ CommDGAlgCat.mem_degreeZeroDeg_zero z
        · exact h hm ▸ zero_mem _⟩
    refine Bool.forall_bool.trans (and_congr ((h _ _).trans ?_) ((h _ _).trans ?_))
    · simp
    · simp [sub_eq_zero]
  refine ⟨⟨_, doubling⟩, rfl, ?_, ?_⟩
  · let f : doubling.toDGModule.cycles 0 →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp
      ((Finsupp.applyAddHom (M := ℤ) false).comp (doubling.toDGModule.cycles 0).subtype)
    have hf : Function.Surjective f := fun y => by
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective y
      have hd : Finsupp.single false (2 * (Finsupp.single false c) true) = (0 : Bool →₀ ℤ) := by
        simp
      refine ⟨⟨Finsupp.single false c, (hdeg _ _).2 (by simp), (doubling_d _).trans hd⟩, ?_⟩
      exact congrArg Int.cast (Finsupp.single_eq_same (b := c))
    have h : (doubling.toDGModule.boundaries 0).addSubgroupOf (doubling.toDGModule.cycles 0) =
        f.ker := by
      ext ⟨(x : Bool →₀ ℤ), hx, hd⟩
      refine Iff.trans ?_ (ZMod.intCast_zmod_eq_zero_iff_dvd (x false) 2).symm
      constructor
      · rintro ⟨y : Bool →₀ ℤ, -, e⟩
        have := congrArg (fun z : Bool →₀ ℤ => z false) ((doubling_d y).symm.trans e)
        exact ⟨y true, by simpa using this.symm⟩
      · rintro ⟨c, hc⟩
        have e : Finsupp.single false (2 * (Finsupp.single true c) true) = x := by
          ext i
          cases i
          · simpa using hc.symm
          · simpa using (((hdeg 0 x).1 hx).2 (by decide)).symm
        exact ⟨Finsupp.single true c, (hdeg _ _).2 (by simp), (doubling_d _).trans e⟩
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩
  · rintro n hn (x : Bool →₀ ℤ) ⟨hx, hd⟩
    have hx := (hdeg n x).1 hx
    have hd := (doubling_d x).symm.trans hd
    have : x = 0 := by
      ext i
      cases i
      · exact hx.1 hn
      · have := Finsupp.single_eq_zero.1 hd
        exact (by omega : x true = 0)
    exact this ▸ zero_mem _

end Examples

end DerivedGeometry.SemilinearMapsSanity
