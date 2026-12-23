import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathIntegral
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationModules
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TrivialCells
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology

/-!
# Homology of a cover of a dg algebra by two localisations

Let `a` and `b` be cycles of degree zero of `A` whose classes add up to one.  In each degree the
homology of `A` is the fibre product of those of the localisations at `a` and at `b` over that of
the localisation at both, and the difference map to the latter is surjective; the localisation at
`a` may be enlarged by contractible pairs of cells.

## Main results

* `DerivedGeometry.Localisation.map`: localisations are functorial.
* `DerivedGeometry.TrivialCells.bijective_homologyModuleMap_incl`: pairs of cells do not change
  homology.
* `CommDGAlgCat.IsHomologyLocalization`: localised homology, in terms of cycles.
* `DerivedGeometry.Localisation.isHomologyLocalization_incl`: the localised algebra has it.
* `CommDGAlgCat.exists_cycle_sub_of_cover`, `CommDGAlgCat.exists_cycle_of_cover`,
  `CommDGAlgCat.mem_boundaries_of_cover`: homology of the cover.
-/

universe u

open CategoryTheory CommDGAlgCat

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- Boundaries of degree zero have class zero. -/
theorem zeroCycleClass_eq_zero {c : zeroCycles A} (hc : c ∈ zeroBoundaries A) :
    zeroCycleClass A c = 0 :=
  Subtype.ext ((homologyClass_eq_zero_iff (homogeneousOfZero c)).2 hc)

/-- The maps on `H₀` compose. -/
theorem homologyZeroMap_comp_apply (f : A ⟶ B) (g : B ⟶ C) (r : A.homologyZero) :
    homologyZeroMap g (homologyZeroMap f r) = homologyZeroMap (f ≫ g) r := by
  obtain ⟨c, rfl⟩ := zeroCycleClass_surjective r
  rfl

/-- The maps on homology compose. -/
theorem homologyModuleMap_comp_apply (f : A ⟶ B) (g : B ⟶ C) {q : ℤ} (x : A.homologyModule q) :
    homologyModuleMap g q (homologyModuleMap f q x) = homologyModuleMap (f ≫ g) q x := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
  rfl

/-- Classes agree exactly when the cycles differ by a boundary. -/
theorem toHomologyModule_eq_iff {q : ℤ} {z z' : homogeneousCycles A q} :
    toHomologyModule A q z = toHomologyModule A q z' ↔
      z.1 - z'.1 ∈ homogeneousBoundaries A q := by
  rw [← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
  rfl

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace TrivialCells

variable (R : CommDGAlgCat.{u} k) {ι : Type u} (n : ι → ℕ)

/-- The path that scales the generators by the coordinate. -/
def path : extension R n ⟶ PathForms.obj (extension R n) :=
  desc (incl R n ≫ PathForms.const (extension R n))
    (fun i ↦ (PathForms.const (extension R n)).hom.toAlgHom ((top R n).gen i) *
      PathForms.coord (extension R n))
    (fun i ↦ by
      have := SetLike.mul_mem_graded ((PathForms.const (extension R n)).hom.map_mem
        ((top R n).gen_mem i)) (PathForms.coord_mem (S := extension R n))
      simpa using this)

/-- The path goes from the composite through `R` to the identity. -/
theorem path_eval :
    path R n ≫ PathForms.eval (extension R n) 0 = retraction R n ≫ incl R n ∧
      path R n ≫ PathForms.eval (extension R n) 1 = 𝟙 _ := by
  have key : ∀ v, incl R n ≫ path R n ≫ PathForms.eval (extension R n) v = incl R n := fun v ↦ by
    rw [path, ← Category.assoc (incl R n), incl_desc, Category.assoc,
      show PathForms.const (extension R n) ≫ PathForms.eval (extension R n) v = 𝟙 _ from
        ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext (PathForms.eval_const v))),
      Category.comp_id]
  have gen : ∀ v i, (path R n ≫ PathForms.eval (extension R n) v).hom.toAlgHom ((top R n).gen i) =
      (top R n).gen i * if v = 1 then 1 else 0 := fun v i ↦ by
    refine (congrArg (PathForms.eval (extension R n) v).hom.toAlgHom
      (desc_gen _ _ _ i)).trans ?_
    rw [map_mul, PathForms.eval_const, PathForms.eval_coord]
  constructor
  · refine hom_ext ((key 0).trans ?_) fun i ↦ ?_
    · rw [← Category.assoc, incl_desc, Category.id_comp]
    · rw [gen, if_neg (by decide), mul_zero]
      exact ((congrArg (incl R n).hom.toAlgHom (desc_gen (𝟙 R) _ _ i)).trans (map_zero _)).symm
  · refine hom_ext ((key 1).trans (Category.comp_id _).symm) fun i ↦ ?_
    rw [gen, if_pos rfl, mul_one]
    rfl

/-- Up to boundaries a cycle of the extension comes from `R`. -/
theorem sub_retraction_mem_boundaries {q : ℤ} {x : (extension R n).obj.carrier}
    (hx : x ∈ homogeneousCycles (extension R n) q) :
    x - (incl R n).hom.toAlgHom ((retraction R n).hom.toAlgHom x) ∈
      homogeneousBoundaries (extension R n) q := by
  refine ⟨PathForms.integral _ ((path R n).hom.toAlgHom x),
    PathForms.integral_mem ((path R n).hom.map_mem hx.1), ?_⟩
  have h := PathForms.integral_d (S := extension R n) ((path R n).hom.toAlgHom x)
  rw [← (path R n).hom.map_d, (mem_homogeneousCycles.1 hx).2, map_zero, map_zero] at h
  have h₀ : (PathForms.eval (extension R n) 0).hom.toAlgHom ((path R n).hom.toAlgHom x) =
      (incl R n).hom.toAlgHom ((retraction R n).hom.toAlgHom x) :=
    DFunLike.congr_fun (congrArg (fun F : extension R n ⟶ extension R n ↦ F.hom.toAlgHom)
      (path_eval R n).1) x
  have h₁ : (PathForms.eval (extension R n) 1).hom.toAlgHom ((path R n).hom.toAlgHom x) = x :=
    DFunLike.congr_fun (congrArg (fun F : extension R n ⟶ extension R n ↦ F.hom.toAlgHom)
      (path_eval R n).2) x
  rw [h₀, h₁] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- Contractible pairs of cells do not change homology. -/
theorem bijective_homologyModuleMap_incl (q : ℤ) :
    Function.Bijective (homologyModuleMap (incl R n) q) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
    obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
    rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule,
      toHomologyModule_eq_iff] at h
    have h' := map_mem_boundaries (retraction R n) h
    rw [map_sub] at h'
    have e : ∀ z, (retraction R n).hom.toAlgHom ((incl R n).hom.toAlgHom z) = z := fun z ↦
      DFunLike.congr_fun (congrArg (fun F : R ⟶ R ↦ F.hom.toAlgHom) (incl_desc (𝟙 R) _ _)) z
    rw [e, e] at h'
    exact toHomologyModule_eq_iff.2 h'
  · obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
    refine ⟨toHomologyModule R q ⟨_, map_mem_cycles (retraction R n) y.2⟩, ?_⟩
    rw [homologyModuleMap_toHomologyModule, eq_comm, toHomologyModule_eq_iff]
    exact sub_retraction_mem_boundaries R n y.2

end TrivialCells

namespace Localisation

variable {A B : CommDGAlgCat.{u} k}

/-- The value of the inverting generator bounds the relation. -/
theorem map_inverter_relation (f : A ⟶ B) (a : A.zeroCycles) :
    (algebra (zeroCyclesMap f a)).obj.d
        ((inverterCells (zeroCyclesMap f a)).gen PUnit.unit) =
      (incl (zeroCyclesMap f a)).hom.toAlgHom (f.hom.toAlgHom a.1) *
        (inverse (zeroCyclesMap f a)).1 - 1 := by
  refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
  show (inverterCells _).incl.hom.toAlgHom
      ((inverseCells B).incl.hom.toAlgHom (f.hom.toAlgHom a.1) * (inverseCycle B).1 - 1) = _
  rw [map_sub, map_mul, map_one]
  rfl

/-- The extension of a map to the variables inverse to a cycle and its image. -/
def mapVariable (f : A ⟶ B) (a : A.zeroCycles) :
    (inverseCells A).total ⟶ algebra (zeroCyclesMap f a) :=
  CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 0) (fun _ => 0)
    (fun _ => zero_mem _) (fun _ => map_zero A.obj.d) (f ≫ incl (zeroCyclesMap f a))
    (y := fun _ => (inverse (zeroCyclesMap f a)).1) (fun _ => (inverse _).2.1)
    fun _ => (inverse (zeroCyclesMap f a)).2.2.trans
      (map_zero (f ≫ incl (zeroCyclesMap f a)).hom.toAlgHom).symm

/-- The extension of a map to the variable extends it. -/
theorem incl_mapVariable (f : A ⟶ B) (a : A.zeroCycles) :
    (inverseCells A).incl ≫ mapVariable f a = f ≫ incl (zeroCyclesMap f a) :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
    (CellExtension.extend_coeff (E := inverseCells A) (f ≫ incl (zeroCyclesMap f a))
      (y := fun _ => (inverse (zeroCyclesMap f a)).1) fun _ => (inverse _).2.1)))

/-- The values of the extension of a map on the relation. -/
theorem mapVariable_relation (f : A ⟶ B) (a : A.zeroCycles) :
    (mapVariable f a).hom.toAlgHom (relation a).1 =
      (incl (zeroCyclesMap f a)).hom.toAlgHom (f.hom.toAlgHom a.1) *
        (inverse (zeroCyclesMap f a)).1 - 1 := by
  show (mapVariable f a).hom.toAlgHom
    ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
  rw [map_sub, map_mul, map_one,
    show (mapVariable f a).hom.toAlgHom (inverseCycle A).1 = (inverse (zeroCyclesMap f a)).1 from
      CellExtension.extend_gen (E := inverseCells A) (f ≫ incl (zeroCyclesMap f a))
        (y := fun _ => (inverse (zeroCyclesMap f a)).1) (fun _ => (inverse _).2.1) PUnit.unit,
    show (mapVariable f a).hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom a.1) =
        (incl (zeroCyclesMap f a)).hom.toAlgHom (f.hom.toAlgHom a.1) from
      DFunLike.congr_fun (congrArg (fun F : A ⟶ algebra (zeroCyclesMap f a) => F.hom.toAlgHom)
        (incl_mapVariable f a)) a.1]

/-- A map of algebras extends to the localisations at a cycle and at its image. -/
def map (f : A ⟶ B) (a : A.zeroCycles) : algebra a ⟶ algebra (zeroCyclesMap f a) :=
  CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 1) (fun _ => (relation a).1)
    (fun _ => by simpa using (relation a).2.1) (fun _ => (relation a).2.2) (mapVariable f a)
    (y := fun _ => (inverterCells (zeroCyclesMap f a)).gen PUnit.unit)
    (fun _ => (inverterCells (zeroCyclesMap f a)).gen_mem PUnit.unit)
    fun _ => (map_inverter_relation f a).trans (mapVariable_relation f a).symm

/-- The extension to the localisations extends the map. -/
theorem incl_map (f : A ⟶ B) (a : A.zeroCycles) :
    incl a ≫ map f a = f ≫ incl (zeroCyclesMap f a) := by
  have h : (inverterCells a).incl ≫ map f a = mapVariable f a :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
      (CellExtension.extend_coeff (E := inverterCells a) (mapVariable f a)
        (y := fun _ => (inverterCells (zeroCyclesMap f a)).gen PUnit.unit)
        fun _ => (inverterCells (zeroCyclesMap f a)).gen_mem PUnit.unit)))
  exact (Category.assoc _ _ _).trans ((congrArg ((inverseCells A).incl ≫ ·) h).trans
    (incl_mapVariable f a))

/-- The cycle inverted becomes invertible in `H₀`. -/
theorem isUnit_zeroCycleClass (a : A.zeroCycles) :
    IsUnit (zeroCycleClass (algebra a) (zeroCyclesMap (incl a) a)) := by
  refine .of_mul_eq_one (zeroCycleClass (algebra a) (inverse a)) ?_
  rw [← map_mul, ← sub_eq_zero, ← map_one (zeroCycleClass (algebra a)), ← map_sub]
  refine zeroCycleClass_eq_zero ⟨(inverterCells a).gen PUnit.unit,
    (inverterCells a).gen_mem PUnit.unit, ?_⟩
  refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
  show (inverterCells a).incl.hom.toAlgHom
      ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
  rw [map_sub, map_mul, map_one]
  rfl

end Localisation

end DerivedGeometry

/-- Powers of scalars that act alike act alike. -/
theorem pow_smul_eq_pow_smul {R S M : Type*} [Monoid R] [Monoid S] [MulAction R M]
    [MulAction S M] {r : R} {s : S} (h : ∀ x : M, r • x = s • x) (m : ℕ) (x : M) :
    r ^ m • x = s ^ m • x := by
  induction m generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ m hm => rw [pow_succ, pow_succ, mul_smul, mul_smul, h, hm]

/-- A linear map that inverts a scalar in terms of rings acting alike is a localisation at it. -/
theorem isLocalizedModule_of_smul_eq {R S T M N : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S M] [Module R N] [Module T N] {r : R}
    {s : S} {t : T} (hM : ∀ x : M, r • x = s • x) (hN : ∀ y : N, r • y = t • y) (ht : IsUnit t)
    (L : M →ₗ[R] N) (hsurj : ∀ y, ∃ (m : ℕ) (x : M), t ^ m • y = L x)
    (hker : ∀ x, L x = 0 → ∃ m : ℕ, s ^ m • x = 0) : IsLocalizedModule (.powers r) L := by
  refine ⟨?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · rintro ⟨_, m, rfl⟩
    refine (Module.End.isUnit_iff _).2 ?_
    show Function.Bijective fun y : N => r ^ m • y
    rw [show (fun y : N => r ^ m • y) = fun y => t ^ m • y from
      funext fun y => pow_smul_eq_pow_smul hN m y]
    exact (ht.pow m).smul_bijective
  · obtain ⟨m, x, hx⟩ := hsurj y
    exact ⟨⟨x, r ^ m, m, rfl⟩, (pow_smul_eq_pow_smul hN m y).trans hx⟩
  · obtain ⟨m, hm⟩ := hker (x₁ - x₂) (by rw [map_sub, sub_eq_zero]; exact h)
    refine ⟨⟨r ^ m, m, rfl⟩, ?_⟩
    show r ^ m • x₁ = r ^ m • x₂
    rw [← sub_eq_zero, ← smul_sub, pow_smul_eq_pow_smul hM, hm]

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A E X Y Z : CommDGAlgCat.{u} k}

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommGroup (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommMonoid (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup.toAddCommMonoid

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : Module A.homologyZero (A.homologyModule n) :=
  (A.homologyModule n).module

/-- In degree `q` the homology of the target of a map is that of the source localised at a cycle
of degree zero, in terms of cycles. -/
def IsHomologyLocalization (f : A ⟶ E) (c : zeroCycles A) (q : ℤ) : Prop :=
  IsUnit (zeroCycleClass E (zeroCyclesMap f c)) ∧
    (∀ y ∈ homogeneousCycles E q, ∃ (m : ℕ) (z : A.obj.carrier), z ∈ homogeneousCycles A q ∧
      y * f.hom.toAlgHom (c.1 ^ m) - f.hom.toAlgHom z ∈ homogeneousBoundaries E q) ∧
    ∀ z ∈ homogeneousCycles A q, f.hom.toAlgHom z ∈ homogeneousBoundaries E q →
      ∃ N : ℕ, z * (c ^ N).1 ∈ homogeneousBoundaries A q

variable {q : ℤ}

set_option maxHeartbeats 800000 in
/-- **Localised homology is a localised module**, over any ring that acts through the class. -/
theorem IsHomologyLocalization.isLocalizedModule {f : A ⟶ E} {c : zeroCycles A}
    (hf : IsHomologyLocalization f c q) {R : Type u} [CommRing R]
    [Module R (A.homologyModule q)] [Module R (E.homologyModule q)] (r : R)
    (hA : ∀ x : A.homologyModule q, r • x = zeroCycleClass A c • x)
    (hE : ∀ y : E.homologyModule q, r • y = zeroCycleClass E (zeroCyclesMap f c) • y)
    (L : A.homologyModule q →ₗ[R] E.homologyModule q)
    (hL : ∀ x, L x = homologyModuleMap f q x) :
    IsLocalizedModule (.powers r) L := by
  refine isLocalizedModule_of_smul_eq hA hE hf.1 L (fun y => ?_) fun x h => ?_
  · obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
    obtain ⟨m, z, hz, h⟩ := hf.2.1 y.1 y.2
    refine ⟨m, toHomologyModule A q ⟨z, hz⟩, ?_⟩
    rw [← map_pow, ← map_pow, hL, ← toHomologyModule_mul, homologyModuleMap_toHomologyModule,
      toHomologyModule_eq_iff]
    exact h
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective q x
    rw [hL, homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at h
    obtain ⟨N, hN⟩ := hf.2.2 _ z.2 h
    refine ⟨N, ?_⟩
    rw [← map_pow, ← toHomologyModule_mul, toHomologyModule_eq_zero_iff]
    exact hN

variable {W : CommDGAlgCat.{u} k} {fa : A ⟶ W} {fb : A ⟶ Y} {j : W ⟶ X} {u : X ⟶ Z} {v : Y ⟶ Z}
  {a b : zeroCycles A}

set_option maxHeartbeats 800000 in
/-- The homology of a cover by two localisations: the linear algebra behind the three statements
that follow. -/
theorem cover_homology (hfa : IsHomologyLocalization fa a q) (hfb : IsHomologyLocalization fb b q)
    (hj : Function.Bijective (homologyModuleMap j q))
    (hju : IsHomologyLocalization (j ≫ u) (zeroCyclesMap fa b) q)
    (hcomm : (fa ≫ j) ≫ u = fb ≫ v) (hab : a + b - 1 ∈ zeroBoundaries A) :
    (∀ e, ∃ x y, homologyModuleMap u q x - homologyModuleMap v q y = e) ∧
      ∀ x y, homologyModuleMap u q x = homologyModuleMap v q y →
        ∃! z, homologyModuleMap (fa ≫ j) q z = x ∧ homologyModuleMap fb q z = y := by
  let mW := Module.compHom (W.homologyModule q) (homologyZeroMap fa)
  let mX := Module.compHom (X.homologyModule q) (homologyZeroMap (fa ≫ j))
  let mY := Module.compHom (Y.homologyModule q) (homologyZeroMap fb)
  let mZ := Module.compHom (Z.homologyModule q) (homologyZeroMap ((fa ≫ j) ≫ u))
  let la : A.homologyModule q →ₗ[A.homologyZero] W.homologyModule q :=
    { toFun := homologyModuleMap fa q, map_add' := map_add _,
      map_smul' := fun c x => (homologyModuleMap fa q).map_smulₛₗ c x }
  let lb : A.homologyModule q →ₗ[A.homologyZero] Y.homologyModule q :=
    { toFun := homologyModuleMap fb q, map_add' := map_add _,
      map_smul' := fun c x => (homologyModuleMap fb q).map_smulₛₗ c x }
  let jl : W.homologyModule q →ₗ[A.homologyZero] X.homologyModule q :=
    { toFun := homologyModuleMap j q, map_add' := map_add _,
      map_smul' := fun c x => ((homologyModuleMap j q).map_smulₛₗ _ x).trans
        (congrArg (· • homologyModuleMap j q x) (homologyZeroMap_comp_apply fa j c)) }
  let ul : X.homologyModule q →ₗ[A.homologyZero] Z.homologyModule q :=
    { toFun := homologyModuleMap u q, map_add' := map_add _,
      map_smul' := fun c x => ((homologyModuleMap u q).map_smulₛₗ _ x).trans
        (congrArg (· • homologyModuleMap u q x) (homologyZeroMap_comp_apply (fa ≫ j) u c)) }
  let vl : Y.homologyModule q →ₗ[A.homologyZero] Z.homologyModule q :=
    { toFun := homologyModuleMap v q, map_add' := map_add _,
      map_smul' := fun c x => ((homologyModuleMap v q).map_smulₛₗ _ x).trans
        (congrArg (· • homologyModuleMap v q x) ((homologyZeroMap_comp_apply fb v c).trans
          (congrArg (fun f : A ⟶ Z => homologyZeroMap f c) hcomm.symm))) }
  have : IsLocalizedModule (.powers (zeroCycleClass A a)) la :=
    hfa.isLocalizedModule _ (fun _ => rfl) (fun _ => rfl) la fun _ => rfl
  have : IsLocalizedModule (.powers (zeroCycleClass A b)) lb :=
    hfb.isLocalizedModule _ (fun _ => rfl) (fun _ => rfl) lb fun _ => rfl
  have : IsLocalizedModule (.powers (zeroCycleClass A a)) (jl ∘ₗ la) :=
    IsLocalizedModule.of_linearEquiv _ la (LinearEquiv.ofBijective jl hj)
  have hloc : IsLocalizedModule (.powers (zeroCycleClass A b)) (ul ∘ₗ jl) :=
    hju.isLocalizedModule (R := A.homologyZero) _ (fun _ => rfl) (fun _ => rfl) (ul ∘ₗ jl)
      fun x => homologyModuleMap_comp_apply j u x
  have : IsLocalizedModule (.powers (zeroCycleClass A a * zeroCycleClass A b))
      (ul ∘ₗ (jl ∘ₗ la)) := IsLocalizedModule.comp_powers la (ul ∘ₗ jl)
  have hcop : IsCoprime (zeroCycleClass A a) (zeroCycleClass A b) := ⟨1, 1, by
    rw [one_mul, one_mul, ← map_add, ← sub_eq_zero, ← map_one (zeroCycleClass A), ← map_sub]
    exact zeroCycleClass_eq_zero hab⟩
  have hcomm' : ul ∘ₗ (jl ∘ₗ la) = vl ∘ₗ lb := LinearMap.ext fun x =>
    ((congrArg (homologyModuleMap u q) (homologyModuleMap_comp_apply fa j x)).trans
      (homologyModuleMap_comp_apply (fa ≫ j) u x)).trans
      ((congrArg (fun f : A ⟶ Z => homologyModuleMap f q x) hcomm).trans
        (homologyModuleMap_comp_apply fb v x).symm)
  refine ⟨IsLocalizedModule.exists_sub_eq_of_isCoprime (jl ∘ₗ la) lb hcop ul vl hcomm',
    fun x y h => ?_⟩
  simp only [← homologyModuleMap_comp_apply fa j]
  exact IsLocalizedModule.existsUnique_of_isCoprime (jl ∘ₗ la) lb hcop ul vl hcomm' h

variable (hfa : IsHomologyLocalization fa a q) (hfb : IsHomologyLocalization fb b q)
  (hj : Function.Bijective (homologyModuleMap j q))
  (hju : IsHomologyLocalization (j ≫ u) (zeroCyclesMap fa b) q)
  (hcomm : (fa ≫ j) ≫ u = fb ≫ v) (hab : a + b - 1 ∈ zeroBoundaries A)

include hfa hfb hj hju hcomm hab

/-- A cycle of the localisation at both is homologous to a difference of cycles of those at
either. -/
theorem exists_cycle_sub_of_cover {e : Z.obj.carrier} (he : e ∈ homogeneousCycles Z q) :
    ∃ x ∈ homogeneousCycles X q, ∃ y ∈ homogeneousCycles Y q,
      u.hom.toAlgHom x - v.hom.toAlgHom y - e ∈ homogeneousBoundaries Z q := by
  obtain ⟨x, y, h⟩ := (cover_homology hfa hfb hj hju hcomm hab).1 (toHomologyModule Z q ⟨e, he⟩)
  obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x
  obtain ⟨y, rfl⟩ := toHomologyModule_surjective q y
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule, ← map_sub,
    toHomologyModule_eq_iff] at h
  exact ⟨x.1, x.2, y.1, y.2, h⟩

/-- Cycles of the two localisations that agree in homology of the one at both come from the
algebra. -/
theorem exists_cycle_of_cover {x : X.obj.carrier} {y : Y.obj.carrier}
    (hx : x ∈ homogeneousCycles X q) (hy : y ∈ homogeneousCycles Y q)
    (h : u.hom.toAlgHom x - v.hom.toAlgHom y ∈ homogeneousBoundaries Z q) :
    ∃ z ∈ homogeneousCycles A q,
      (fa ≫ j).hom.toAlgHom z - x ∈ homogeneousBoundaries X q ∧
        fb.hom.toAlgHom z - y ∈ homogeneousBoundaries Y q := by
  obtain ⟨z, ⟨hzx, hzy⟩, -⟩ := (cover_homology hfa hfb hj hju hcomm hab).2
    (toHomologyModule X q ⟨x, hx⟩) (toHomologyModule Y q ⟨y, hy⟩) (by
      rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule,
        toHomologyModule_eq_iff]
      exact h)
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q z
  rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff] at hzx hzy
  exact ⟨z.1, z.2, hzx, hzy⟩

/-- A cycle that bounds in both localisations bounds. -/
theorem mem_boundaries_of_cover {z : A.obj.carrier} (hz : z ∈ homogeneousCycles A q)
    (hx : (fa ≫ j).hom.toAlgHom z ∈ homogeneousBoundaries X q)
    (hy : fb.hom.toAlgHom z ∈ homogeneousBoundaries Y q) :
    z ∈ homogeneousBoundaries A q := by
  obtain ⟨w, -, huniq⟩ := (cover_homology hfa hfb hj hju hcomm hab).2 0 0
    (by rw [map_zero, map_zero])
  refine (toHomologyModule_eq_zero_iff (⟨z, hz⟩ : homogeneousCycles A q)).1 ?_
  exact (huniq _ ⟨(homologyModuleMap_toHomologyModule _ q _).trans
      ((toHomologyModule_eq_zero_iff _).2 hx),
    (homologyModuleMap_toHomologyModule _ q _).trans
      ((toHomologyModule_eq_zero_iff _).2 hy)⟩).trans (huniq 0 ⟨map_zero _, map_zero _⟩).symm

end CommDGAlgCat

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- The homology of the localised algebra is localised. -/
theorem isHomologyLocalization_incl (a : A.zeroCycles) (q : ℤ) :
    IsHomologyLocalization (incl a) a q :=
  ⟨isUnit_zeroCycleClass a, fun _ hy => exists_cycle_eq a hy,
    fun _ hz h => exists_pow_mul_mem_boundaries a hz h⟩

end DerivedGeometry.Localisation

end
