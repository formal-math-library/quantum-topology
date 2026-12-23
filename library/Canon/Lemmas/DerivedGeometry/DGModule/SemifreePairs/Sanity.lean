import Canon.DerivedGeometry.DG.PolynomialForms.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGExamples.TwoTermModule
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearResolution

/-!
# Checks of semifree modules over varying semifree algebras

The pairs are the tuples with one module.  Over `ℤ` the complex of multiplication by two is the
module of a pair, though `ℤ / 2` is not.  The forms on the interval are the algebra of no pair.
Every module over a connective algebra is resolved by a pair.  A map of pairs is the same as a map
out of the base change along its map of algebras.
-/

namespace DerivedGeometry.SemifreePairSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open DGExamples (twoTerm twoTerm_d_zero)

/-- Over the integers the complex of multiplication by two is the module of a pair: it has a cycle
of degree zero that is no boundary, though its double is one. -/
theorem exists_order_two : ∃ X : SemifreePair ℤ, X.alg.1 = groundAlgebra ℤ ∧
    ∃ x ∈ X.module.toDGModule.deg 0, (¬ ∃ y, X.module.toDGModule.d y = x) ∧
      ∃ y, X.module.toDGModule.d y = x + x := by
  have h2 : (2 : (groundDGAlgCat ℤ).carrier) ∈ (groundDGAlgCat ℤ).deg 0 := by simp [groundDeg]
  let M := twoTerm (groundDGAlgCat ℤ) h2 rfl
  refine ⟨⟨⟨groundAlgebra ℤ, isSemifree_groundAlgebra ℤ⟩, M⟩, rfl, (M.gen ⟨0⟩).val,
    M.gen_mem ⟨0⟩, ?_, (M.gen ⟨1⟩).val, (M.d_gen ⟨1⟩).trans ?_⟩
  · rintro ⟨y, hy⟩
    have h := (twoTerm_d_zero _ h2 rfl y).symm.trans
      ((congrArg (fun x : ULift (Fin 2) →₀ ℤ => x ⟨0⟩) hy).trans Finsupp.single_eq_same)
    exact (show ∀ a : ℤ, 0 + a * 2 ≠ 1 by omega) _ h
  · exact (congrArg (Finsupp.single (⟨0⟩ : ULift (Fin 2))) (one_add_one_eq_two (R := ℤ)).symm).trans
      (Finsupp.single_add ..)

/-- Over the integers the module of a pair has no elements of order two, so it is not `ℤ / 2`. -/
theorem eq_zero_of_add_self (X : SemifreePair ℤ) (h : X.alg.1 = groundAlgebra ℤ)
    {x : X.module.toDGModule.carrier} (hx : x + x = 0) : x = 0 := by
  obtain ⟨⟨A, hA⟩, M⟩ := X
  change A = _ at h
  subst h
  exact Finsupp.ext fun i => (show ∀ a : ℤ, a + a = 0 → a = 0 by omega) _
    (congrArg (fun y : M.basis →₀ ℤ => y i) hx)

/-- The forms on the interval are the algebra of no pair, as `dt` has degree `-1`. -/
theorem not_exists_interval (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ ∃ X : SemifreePair k, X.alg.1 = (polynomialForms k).obj (op ⦋1⦌) := fun ⟨X, h⟩ => by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (h ▸ X.alg.2)
  exact PolynomialFormsSanity.dt_ne_zero k (0 : Fin 1)
    (G.eq_zero_of_neg (by omega) (PolynomialFormsSanity.dt_mem_deg k (0 : Fin 1)))

variable {k : Type u} [CommRing k]

/-- The pairs are the tuples with one module. -/
theorem existsUnique_tuple (T : SemifreeTuple k) (h : T.index = FinPtd.of 1) :
    ∃! X : SemifreePair k, X.tuple = T := by
  obtain ⟨R, _, M⟩ := T
  change _ = _ at h
  subst h
  refine ⟨⟨R, M 0⟩, congrArg (SemifreeTuple.mk R _) (funext fun a => ?_), fun X hX => ?_⟩
  · exact congrArg M (Subsingleton.elim (α := Fin 1) 0 a)
  · obtain ⟨S, N⟩ := X
    cases hX
    rfl

/-- Every semifree algebra has modules with any set of generators, of any degrees. -/
theorem exists_generators (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {ι : Type u}
    (degree : ι → ℤ) : ∃ X : SemifreePair k, X.alg = R ∧
      ∃ e : X.module.basis ≃ ι, ∀ i, X.module.degree i = degree (e i) :=
  ⟨⟨R, SemifreeModule.free R.1.obj degree⟩, rfl, Equiv.refl ι, fun _ => rfl⟩

/-- Over a `ℚ`-algebra every module over a connective algebra is resolved by a pair: it is the
target of a map that is surjective with acyclic kernel, on the algebras and on the modules. -/
theorem exists_resolution [Algebra ℚ k] (A : CommDGAlgCat.{u} k)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) (N : DGModule A.obj) :
    ∃ (X : SemifreePair k) (f : X.toSemifreeOver.toDGModuleOver ⟶ ⟨A.obj, N⟩),
      Function.Surjective f.algHom.toAlgHom ∧
      (∀ a, f.algHom.toAlgHom a = 0 → X.toSemifreeOver.alg.d a = 0 →
        ∃ c, f.algHom.toAlgHom c = 0 ∧ X.toSemifreeOver.alg.d c = a) ∧
      DGModule.IsAcyclicSurjection f.map := by
  let φ := (resolutionProj A).hom
  let Y : DGModuleOver.{u} k := ⟨(semifreeResolution A).obj, N.restrictScalars φ⟩
  exact ⟨⟨⟨semifreeResolution A, isSemifree_semifreeResolution A⟩,
      ((DGModuleOver.resolution k).obj Y).module⟩,
    DGModuleOver.resolutionMap Y ≫ (⟨φ, 𝟙 _⟩ : DGModuleOver.Hom Y ⟨A.obj, N⟩),
    surjective_resolutionProj A hA, resolutionProj_exists_primitive A,
    DGModuleOver.isAcyclicSurjection_resolutionMap Y⟩

/-- A map of pairs is the same as a map over the identity out of the base change. -/
theorem existsUnique_baseChange {X Z : SemifreePair k} (f : X ⟶ Z) :
    ∃! g : (⟨Z.alg, X.module.baseChange (SemifreePair.algMap f).hom⟩ : SemifreePair k) ⟶ Z,
      SemifreePair.algMap g = 𝟙 Z.alg.1 ∧ ∀ x, DGModuleOver.Hom.apply g
        (X.module.toBaseChange (SemifreePair.algMap f).hom x) = DGModuleOver.Hom.apply f x := by
  let φ := (SemifreePair.algMap f).hom
  let M := X.module.baseChange φ
  let v (i : M.basis) : Z.module.toDGModule.carrier := DGModuleOver.Hom.apply f (X.module.gen i).val
  have key (x : X.module.basis →₀ X.alg.1.obj.carrier) : DGModuleOver.Hom.apply f x =
      M.extend Z.module.toDGModule v (X.module.toBaseChange φ x) :=
    (congrArg (DGModuleOver.Hom.apply f) (X.module.apply_eq_extend (𝟙 _) x)).trans
      (X.module.map_extend φ (Q := Z.module.toDGModule) (AddMonoidHom.mk' _
        (DGModuleOver.Hom.apply_add f)) (DGModuleOver.Hom.apply_smul f) _ x)
  let g : M.toDGModule ⟶ Z.module.toDGModule.restrictScalars (𝟙 _) :=
    M.lift v (fun i => DGModuleOver.Hom.apply_mem f (X.module.gen_mem i)) fun i =>
      (DGModuleOver.Hom.apply_d f _).symm.trans
        ((congrArg (DGModuleOver.Hom.apply f) (X.module.d_gen i)).trans (key _))
  refine ⟨⟨𝟙 _, g⟩, ⟨rfl, fun x => (key x).symm⟩, fun g' hg' => ?_⟩
  refine DGModuleOver.hom_ext_gen (M := M) (congrArg InducedCategory.Hom.hom hg'.1) fun i => ?_
  have hi := SemifreeModule.toBaseChange_gen (M := X.module) φ i
  exact (congrArg (DGModuleOver.Hom.apply g') hi.symm).trans
    ((hg'.2 _).trans ((key _).trans (congrArg g.toLinearMap hi)))

/-- A map of pairs is known from the map of tuples that it gives. -/
theorem toTuples_faithful : (SemifreePair.toTuples k).Faithful where
  map_injective {X Y f g} h := by
    have h' : SemifreePair.tupleHom f = SemifreePair.tupleHom g :=
      congrArg InducedCategory.Hom.hom h
    exact DGModuleOver.hom_ext_gen (M := X.module) (congrArg (fun u => u.algHom.hom) h') fun i =>
      congrArg (fun u => (u.maps (0 : Fin 1)).toFun fun _ => X.module.gen i) h'

end DerivedGeometry.SemifreePairSanity
