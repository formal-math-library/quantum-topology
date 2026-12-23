import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk.Graph
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Global

/-!
# Points of the line as points of its Ran space

Let `X` be the affine line over `k`.  A map `S → X` with coordinate `b` gives a point of the Ran
space of `X` with one element, which only depends on the restriction of `b` to the reduction of `S`.
The formal completion along its graph contains the graph of `b`.

## Main results

* `ComplementaryLemmas.HorizontalSection.map_ranLinePoint`
* `ComplementaryLemmas.HorizontalSection.ranLinePoint_add`
* `ComplementaryLemmas.HorizontalSection.graphIdeal_ranLinePoint`
-/

universe u

open CategoryTheory Opposite TensorProduct Polynomial AlgebraicGeometry AlgebraicGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.HorizontalSection

open AffineScheme (forgetToScheme fromReduction equivCommRingCat)

section Reduction

/-- The functions that vanish on the reduction of an affine scheme are nilpotent. -/
theorem appTop_eq_zero_iff_isNilpotent {T : Scheme.{u}} {R : CommRingCat.{u}} (i : Spec R ⟶ T)
    [IsIso i] (x : Γ(T, ⊤)) :
    (Spec.map (CommRingCat.toReduction.app R) ≫ i).appTop x = 0 ↔ IsNilpotent x := by
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.reduction.obj R)).hom :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
  have hinj' : Function.Injective (Scheme.ΓSpecIso R).hom :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
  have hi : Function.Injective i.appTop :=
    (Scheme.Γ.mapIso (asIso i).op).commRingCatIsoToRingEquiv.injective
  rw [← IsNilpotent.map_iff hi, ← IsNilpotent.map_iff hinj', ← map_eq_zero_iff _ hinj]
  refine Iff.trans (Eq.congr_left ?_) (Ideal.Quotient.eq_zero_iff_mem.trans mem_nilradical)
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.toReduction.app R)) (i.appTop x)

/-- The functions that vanish on the reduction of an affine scheme are nilpotent. -/
theorem appTop_fromReduction_eq_zero_iff (S : AffineScheme.{u}) (x : Γ(forgetToScheme.obj S, ⊤)) :
    (forgetToScheme.map (fromReduction.app S)).appTop x = 0 ↔ IsNilpotent x :=
  have : IsIso (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) := inferInstance
  @appTop_eq_zero_iff_isNilpotent _ (equivCommRingCat.functor.obj S).unop
    (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) this x

end Reduction

section Point

/-- A map to an affine scheme is determined by the map of functions. -/
theorem eq_of_specPointHom_eq {R : Type u} [CommRing R] {T : Scheme.{u}}
    {a b : T ⟶ Spec (CommRingCat.of R)} (h : specPointHom a = specPointHom b) : a = b := by
  rw [← toSpecΓ_specPointHom a, h, toSpecΓ_specPointHom]

/-- Every map of functions comes from a map to the affine scheme. -/
theorem exists_specPointHom_eq {R : Type u} [CommRing R] {T : Scheme.{u}} (f : R →+* Γ(T, ⊤)) :
    ∃ a : T ⟶ Spec (CommRingCat.of R), specPointHom a = f := by
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f), ?_⟩
  rw [specPointHom, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  rfl

variable {k : Type u} [CommRing k] {S S' : AffineOver (Spec (CommRingCat.of k))}

/-- The point of the line over `S` with a given coordinate. -/
def linePoint (b : functionsOn S) : forgetToScheme.obj S.left ⟶ Spec (CommRingCat.of k[X]) :=
  (exists_specPointHom_eq (aeval b : k[X] →ₐ[k] functionsOn S).toRingHom).choose

/-- The pullback of functions along a point of the line is the evaluation. -/
theorem specPointHom_linePoint (b : functionsOn S) :
    specPointHom (linePoint b) = (aeval b : k[X] →ₐ[k] functionsOn S).toRingHom :=
  (exists_specPointHom_eq _).choose_spec

/-- A point of the line is a map over `Spec k`. -/
theorem linePoint_comp (b : functionsOn S) : linePoint b ≫ structureMap k k[X] = S.hom := by
  refine eq_of_specPointHom_eq ?_
  rw [specPointHom_structureMap, specPointHom_linePoint]
  exact RingHom.ext (aeval b : k[X] →ₐ[k] functionsOn S).commutes

/-- Points of the line pull back with their coordinates. -/
theorem map_linePoint (g : S' ⟶ S) (b : functionsOn S) :
    forgetToScheme.map g.left ≫ linePoint b = linePoint (functionsMap g b) := by
  refine eq_of_specPointHom_eq ?_
  rw [specPointHom_comp, specPointHom_linePoint, specPointHom_linePoint]
  exact RingHom.ext fun p => (aeval_algHom_apply (functionsMap g) b p).symm

/-- The point of the line over the reduction of `S` that a point over `S` gives. -/
def redLinePoint (b : functionsOn S) : (redPointsOver (structureMap k k[X])).obj (op S) :=
  ⟨linePoint (functionsMap (fromReduced S) b), linePoint_comp _⟩

/-- The restriction of functions to the graph of a point over the reduction. -/
theorem graphHom_redLinePoint (b : functionsOn S) :
    graphHom (redLinePoint b) = (functionsMap (fromReduced S)).comp (evalPoint k b) := by
  refine Algebra.TensorProduct.ext' fun p s => ?_
  have h : redPointHom (redLinePoint b) p = functionsMap (fromReduced S) (aeval b p) :=
    (RingHom.congr_fun (specPointHom_linePoint _) p).trans
      (aeval_algHom_apply (functionsMap (fromReduced S)) b p)
  refine (Algebra.TensorProduct.productMap_apply_tmul ..).trans ?_
  rw [h, ← map_mul]
  exact congrArg _ (Algebra.TensorProduct.productMap_apply_tmul _ (AlgHom.id k _) p s).symm

/-- The point of the Ran space of the line with one element, of a given coordinate. -/
def ranLinePoint (b : functionsOn S) : (ran (structureMap k k[X])).obj (op S) :=
  ⟨{redLinePoint b}, Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- These points of the Ran space pull back with their coordinates. -/
theorem map_ranLinePoint (g : S' ⟶ S) (b : functionsOn S) :
    (ran (structureMap k k[X])).map g.op (ranLinePoint b) = ranLinePoint (functionsMap g b) := by
  refine Subtype.ext ((Set.image_singleton).trans (congrArg _ (Subtype.ext ?_)))
  refine (map_linePoint (reducedMap g) _).trans (congrArg linePoint ?_)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← functionsMap_comp, ← functionsMap_comp]
  congr 2
  exact CostructuredArrow.hom_ext _ _ (fromReduction.naturality g.left)

/-- Infinitesimally near points of the line give the same point of the Ran space. -/
theorem ranLinePoint_add {b ε : functionsOn S} (h : IsNilpotent ε) :
    ranLinePoint (b + ε) = ranLinePoint b := by
  have e : functionsMap (fromReduced S) (b + ε) = functionsMap (fromReduced S) b := by
    rw [map_add, add_eq_left]
    exact (appTop_fromReduction_eq_zero_iff S.left ε).2 h
  exact Subtype.ext (Set.singleton_eq_singleton_iff.2 (Subtype.ext (congrArg linePoint e)))

/-- The graph of a point of the line over the reduction of `S` is the reduction of the graph. -/
theorem graphIdeal_ranLinePoint (b : functionsOn S) :
    graphIdeal (ranLinePoint b) = (Ideal.span {graphFun k b}).radical := by
  refine (iInf_singleton (f := fun a => RingHom.ker (graphHom a))).trans (Ideal.ext fun f => ?_)
  rw [RingHom.mem_ker, graphHom_redLinePoint, Ideal.mem_radical_iff, ← ker_evalPoint]
  refine (appTop_fromReduction_eq_zero_iff S.left _).trans (exists_congr fun n => ?_)
  rw [RingHom.mem_ker, map_pow]
  rfl

end Point

end ComplementaryLemmas.HorizontalSection
