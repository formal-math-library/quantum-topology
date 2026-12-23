/-
The homology of complexes over the disoriented cobordism category.
-/
import Canon.ClarkMorrisonWalker.Category
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The tautological functors and the homology of disoriented complexes

The morphisms from a fixed smoothing to the others form modules, on which cobordisms act by
gluing: these are Bar-Natan's tautological functors, on the disoriented category.  The one at the
empty smoothing is extended to formal sums and applied to complexes, which gives complexes of
modules and their homology in each height.  If the summands carry grading shifts, for which the
differential has degree zero, this homology is graded by the quantum degree.

## Main definitions

* `ClarkMorrisonWalker.DisCob.tautologicalFunctor`: the tautological functor of an object.
* `ClarkMorrisonWalker.khFunctor`: the homology of a complex after the one at the empty smoothing.
* `ClarkMorrisonWalker.homologyPart`: the part of one quantum degree.
-/

open CategoryTheory

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

variable (R ω) in
/-- The **tautological functor** `F_O` of an object `O` of the disoriented cobordism category: an
object `O'` goes to the `R`-module of morphisms from `O` to `O'`, and a morphism from `O'` to `O''`
to following by it, so that cobordisms are glued on top.

See more: bar-natan-tangles-cobordisms p.39 ; clark-morrison-walker-functoriality p.17
Convention: Bar-Natan's construction in the disoriented category that Clark, Morrison and Walker put in place of his `Cob³/l(B)`, its smoothings closed, that is `B` empty; modules over the ground ring. -/
noncomputable def DisCob.tautologicalFunctor (O : DisCob R ω) : DisCob R ω ⥤ ModuleCat.{1} R :=
  (linearCoyoneda R (DisCob R ω)).obj (Opposite.op O)

instance (O : DisCob R ω) : (DisCob.tautologicalFunctor R ω O).Additive where
  map_add {_ _ f g} := by
    ext x
    exact Preadditive.comp_add _ _ _ x f g

variable (R ω) in
/-- The tautological functor at the empty smoothing, which is the one for links. -/
noncomputable abbrev DisCob.emptyTautological : DisCob R ω ⥤ ModuleCat.{1} R :=
  DisCob.tautologicalFunctor R ω (DisCob.of DisorientedSmoothing.empty)

/-- The linear map that a matrix of morphisms gives on families of cobordisms from the empty
smoothing: the entries are glued on top and summed. -/
noncomputable def matrixAct {M N : Mat_ (DisCob R ω)} (x : M ⟶ N) :
    (∀ p : M.ι, (DisCob.emptyTautological R ω).obj (M.X p)) →ₗ[R]
      ∀ q : N.ι, (DisCob.emptyTautological R ω).obj (N.X q) :=
  LinearMap.pi fun q =>
    ∑ p : M.ι, ((DisCob.emptyTautological R ω).map (x p q)).hom ∘ₗ LinearMap.proj p

/-- The value of the matrix map at a family, in one summand. -/
theorem matrixAct_apply {M N : Mat_ (DisCob R ω)} (x : M ⟶ N)
    (v : ∀ p : M.ι, (DisCob.emptyTautological R ω).obj (M.X p)) (q : N.ι) :
    matrixAct x v q = ∑ p : M.ι, (DisCob.emptyTautological R ω).map (x p q) (v p) := by
  simp [matrixAct]

variable (R ω) in
/-- The tautological functor on formal sums: a formal sum goes to the direct sum of the values at
its summands, a matrix to the matrix of the values at its entries. -/
noncomputable def DisCob.sumFunctor : Mat_ (DisCob R ω) ⥤ ModuleCat.{1} R where
  obj M := ModuleCat.of R (∀ p : M.ι, (DisCob.emptyTautological R ω).obj (M.X p))
  map x := ModuleCat.ofHom (matrixAct x)
  map_id M := by
    classical
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (matrixAct_apply (𝟙 M) v q).trans ?_
    rw [Finset.sum_eq_single q]
    · simp [Mat_.id_apply_self]
    · intro p _ hp
      rw [Mat_.id_apply_of_ne _ _ _ hp, Functor.map_zero]
      rfl
    · simp
  map_comp {M N P} x y := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (matrixAct_apply (x ≫ y) v q).trans ?_
    show _ = matrixAct y (matrixAct x v) q
    simp only [matrixAct_apply, Mat_.comp_apply, Functor.map_sum, Functor.map_comp, map_sum]
    rw [Finset.sum_comm]
    simp

instance : (DisCob.sumFunctor R ω).Additive where
  map_add {M N x y} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun q => ?_)
    refine (matrixAct_apply (x + y) v q).trans ?_
    show _ = matrixAct x v q + matrixAct y v q
    refine Eq.trans ?_ (congrArg₂ (· + ·) (matrixAct_apply x v q) (matrixAct_apply y v q)).symm
    refine (Finset.sum_congr rfl fun p _ => ?_).trans Finset.sum_add_distrib
    rw [Mat_.add_apply, Functor.map_add]
    rfl

variable (R ω) in
/-- The complex of modules that the tautological functor makes of a complex of formal sums of
smoothings, a formal sum going to the direct sum. -/
noncomputable def khChains :
    CochainComplex (Mat_ (DisCob R ω)) ℤ ⥤ CochainComplex (ModuleCat.{1} R) ℤ :=
  (DisCob.sumFunctor R ω).mapHomologicalComplex (ComplexShape.up ℤ)

variable (R ω) in
/-- **The homology `Hʳ(F C)`** in the height `r` of a complex `C` of formal sums of disoriented
smoothings, `F` being the tautological functor at the empty smoothing: `F` is extended to formal
sums by taking them to direct sums, applied to `C`, and the `r`-th homology of the complex of
modules is taken; a chain map goes to the map that it induces.  For the complex of a diagram this
is the module of disoriented Khovanov homology in that height, with the degrees forgotten.

See more: bar-natan-tangles-cobordisms p.27 ; clark-morrison-walker-functoriality p.17
Convention: the source's functor `F` to an abelian category is taken to be the tautological functor at the empty smoothing on the disoriented category; the degrees are forgotten, since chain maps of cobordisms need not have degree zero; any complex is allowed, that of a diagram being the source's case. -/
noncomputable def khFunctor (r : ℤ) :
    CochainComplex (Mat_ (DisCob R ω)) ℤ ⥤ ModuleCat.{1} R :=
  khChains R ω ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{1} R) (ComplexShape.up ℤ) r

/-- Homotopic chain maps induce the same map on homology. -/
theorem khFunctor_map_eq_of_homotopy {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    {φ ψ : C ⟶ C'} (h : Homotopy φ ψ) (r : ℤ) :
    (khFunctor R ω r).map φ = (khFunctor R ω r).map ψ :=
  ((DisCob.sumFunctor R ω).mapHomotopy h).homologyMap_eq r

/-- The chains of quantum degree `j` in a formal sum of smoothings shifted by `s`: at each summand
combinations of cobordisms whose degree plus the shift of the summand is `j`. -/
noncomputable def homogeneousChains (M : Mat_ (DisCob R ω)) (s : M.ι → ℤ) (j : ℤ) :
    Submodule R ((DisCob.sumFunctor R ω).obj M) :=
  Submodule.pi Set.univ fun p : M.ι =>
    DisCob.ofDegree R ω (j - s p) DisorientedSmoothing.empty (DisCob.smoothing (M.X p))

/-- **The part of quantum degree `j` of the homology `Hʳ(F C)`** of a complex `C` whose summands
carry the grading shifts `s`: the classes of the cycles whose component at a summand `p` is a
combination of cobordisms from the empty smoothing of degree `j - s r p`.  When the differential
has degree zero for these shifts, as for the complex of a diagram with the shifts of its states,
the homology is the direct sum of these parts.

See more: bar-natan-tangles-cobordisms p.27 ; bar-natan-tangles-cobordisms p.26 ; clark-morrison-walker-functoriality p.14
Convention: the source's differential has degree zero; for other shifts, outside its setting, the default is the same classes of homogeneous cycles, which need not decompose the homology.  A cobordism without end points has degree its Euler characteristic less twice its dots, plus the shift of its summand. -/
noncomputable def homologyPart (C : CochainComplex (Mat_ (DisCob R ω)) ℤ)
    (s : ∀ r, (C.X r).ι → ℤ) (r j : ℤ) : Submodule R ((khFunctor R ω r).obj C) :=
  ((homogeneousChains (C.X r) (s r) j).comap (((khChains R ω).obj C).iCycles r).hom).map
    (((khChains R ω).obj C).homologyπ r).hom

end ClarkMorrisonWalker
