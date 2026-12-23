import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareSemifree
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.RingTheory.SmoothSource

/-!
# Smooth algebras over the reduced components lift to smooth maps of dg algebras

A standard smooth algebra over the reduced quotient of `H₀` of a semifree dg algebra lifts to a
standard smooth algebra over `H₀`, by lifting the equations, and so to a flat map of semifree dg
algebras.  The reduced quotient of `H₀` of the target receives the given algebra.

## Main results

* `DerivedGeometry.reductionHom R`: the quotient map of `H₀`, with its kernel and naturality;
* `DerivedGeometry.homEquiv_map_dgReducedPiZero`: the reduced quotient on edges;
* `DerivedGeometry.exists_smooth_reduced_lift`: the lifts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat
open DerivedGeometry.ClosedSupport (dgReducedPiZero)
open DerivedGeometry.animatedAlgebras (vertexPiZeroEquiv homEquiv_algebraEdge_toAnimated)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

omit [CommRing k] in
/-- A composite with a nerve of a functor acts on edges through the functor. -/
theorem homEquiv_map_comp_nerveMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {X Y : SSet.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ nerve C) (G : C ⥤ D)
    {x y : X _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (f ≫ g ≫ nerveMap G)) = G.map (nerve.homEquiv ((e.map f).map g)) :=
  InfinityCat.homEquiv_map_nerveMap G ((e.map f).map g)

/-- An edge of algebras acts on reduced quotients of components through that on components. -/
theorem homEquiv_map_dgReducedPiZero {x y : (DGAlgebra k) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (dgReducedPiZero k)) = (CommAlgCat.nilradicalReduction k).map
      (nerve.homEquiv ((e.map (toAnimated k)).map (animatedAlgebras.piZero k))) :=
  homEquiv_map_comp_nerveMap (toAnimated k) (animatedAlgebras.piZero k) _ e

variable [Algebra ℚ k]

/-- The components of the animated algebra of a semifree algebra. -/
abbrev componentsAlgebra (R : (semifreeAlgebras k).Obj) : CommAlgCat.{u} k :=
  nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ (algebraVertex R)))

omit [Algebra ℚ k] in
/-- The reduced quotient of the components is that of the animated algebra. -/
theorem nilradicalReduction_obj_componentsAlgebra (R : (semifreeAlgebras k).Obj) :
    (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) =
      nerveEquiv ((dgReducedPiZero k).app _ (algebraVertex R)) :=
  rfl

/-- The quotient map from `H₀` to the reduced quotient of the components. -/
def reductionHom (R : (semifreeAlgebras k).Obj) :
    R.1.homologyZero →+* (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) :=
  (Ideal.Quotient.mk (nilradical (componentsAlgebra R))).comp (vertexPiZeroEquiv R).toRingHom

/-- The quotient map is surjective. -/
theorem reductionHom_surjective (R : (semifreeAlgebras k).Obj) :
    Function.Surjective (reductionHom R) :=
  fun x => let ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x
    ⟨(vertexPiZeroEquiv R).symm y,
      (congrArg (Ideal.Quotient.mk _) ((vertexPiZeroEquiv R).apply_symm_apply y)).trans hy⟩

/-- The quotient map has nil kernel. -/
theorem ker_reductionHom_le (R : (semifreeAlgebras k).Obj) :
    RingHom.ker (reductionHom R) ≤ nilradical R.1.homologyZero := fun c hc => by
  have h : IsNilpotent ((vertexPiZeroEquiv R).toRingHom c) :=
    mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (RingHom.mem_ker.1 hc))
  exact mem_nilradical.2 ((IsNilpotent.map_iff (f := (vertexPiZeroEquiv R).toRingHom)
    (vertexPiZeroEquiv R).injective).1 h)

/-- Every prime of `H₀` comes from one of the reduced quotient. -/
theorem surjective_comap_reductionHom (R : (semifreeAlgebras k).Obj) :
    Function.Surjective (PrimeSpectrum.comap (reductionHom R)) := fun p => by
  rw [← Set.mem_range, range_comap_of_surjective _ _ (reductionHom_surjective R)]
  exact (ker_reductionHom_le R).trans (nilradical_le_prime p.asIdeal)

/-- The quotient maps are natural in maps of semifree algebras. -/
theorem reductionHom_natural {R T : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ T.1)
    (c : R.1.homologyZero) :
    ((CommAlgCat.nilradicalReduction k).map (nerve.homEquiv
      (((algebraEdge φ).map (toAnimated k)).map (animatedAlgebras.piZero k)))).hom
        (reductionHom R c) = reductionHom T (homologyZeroMap φ c) :=
  congrArg (Ideal.Quotient.mk _) (homEquiv_algebraEdge_toAnimated φ c)

/-- **Standard smooth algebras over the reduced components lift.** -/
theorem exists_smooth_reduced_lift (R : (semifreeAlgebras k).Obj) {B₀ : CommAlgCat.{u} k}
    (φ₀ : (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) ⟶ B₀)
    (hφ₀ : φ₀.hom.toRingHom.IsStandardSmooth) :
    ∃ (T : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ T.1)
      (w : B₀ ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T)),
      IsFlatMap φ ∧ (homologyZeroMap φ).Smooth ∧
        φ₀ ≫ w = nerve.homEquiv ((algebraEdge φ).map (dgReducedPiZero k)) ∧
        ∀ q₀ : PrimeSpectrum B₀, ∃ q : PrimeSpectrum T.1.homologyZero,
          PrimeSpectrum.comap (homologyZeroMap φ) q =
            PrimeSpectrum.comap (reductionHom R) (PrimeSpectrum.comap φ₀.hom.toRingHom q₀) := by
  have hπ := reductionHom_surjective R
  obtain ⟨B, _, α, g, hs, hg, hgker, hgc⟩ :=
    hφ₀.exists_lift_of_le_nilradical (reductionHom R) hπ (ker_reductionHom_le R)
  obtain ⟨d, n, f, E, F, e, he, hflat, P, -, -⟩ :=
    exists_standard_smooth_model (A := R.1) α hs
  let T : (semifreeAlgebras k).Obj := ⟨E, P.isSemifree (isSemifree_adjoinVariables R.2 d)⟩
  let φ : R.1 ⟶ T.1 := toAdjoinVariables R.1 (Fin d) ≫ F
  let C := (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R)
  have he' : homologyZeroMap φ = e.toRingHom.comp α :=
    RingHom.ext fun c => (he c).symm
  let D := (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T)
  let ρ : B →+* D := (reductionHom T).comp e.toRingHom
  have : IsReduced D :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical (componentsAlgebra T))).1
      (Ideal.radical_isRadical _)
  have hle : RingHom.ker g ≤ RingHom.ker ρ := fun b hb =>
    ((mem_nilradical.1 (hgker hb)).map ρ).eq_zero
  let w₀ : B₀ →+* D := g.liftOfSurjective hg ⟨ρ, hle⟩
  let γ : C ⟶ D := (CommAlgCat.nilradicalReduction k).map (nerve.homEquiv
      (((algebraEdge φ).map (toAnimated k)).map (animatedAlgebras.piZero k)))
  have hw : ∀ x : C, w₀ (φ₀.hom x) = γ.hom x := fun x => by
    obtain ⟨c, rfl⟩ := hπ x
    refine Eq.trans ?_ (reductionHom_natural φ c).symm
    rw [he']
    exact (congrArg w₀ (RingHom.congr_fun hgc c).symm).trans
      (RingHom.liftOfRightInverse_comp_apply g _ _ ⟨ρ, hle⟩ _)
  refine ⟨T, φ, CommAlgCat.ofHom (AlgHom.mk w₀ fun a => ?_), hflat, ?_,
    (CommAlgCat.hom_ext (AlgHom.ext hw)).trans (homEquiv_map_dgReducedPiZero _).symm,
    fun q₀ => ⟨PrimeSpectrum.comap (g.comp e.symm.toRingHom) q₀, ?_⟩⟩
  · refine (congrArg w₀ (φ₀.hom.commutes a).symm).trans ((hw _).trans ?_)
    exact γ.hom.commutes a
  · have hsm : α.Smooth := hs.smooth
    have hsm' : (e.toRingHom.comp α).Smooth :=
      RingHom.Smooth.respectsIso.1 α e hsm
    exact he'.symm ▸ hsm'
  · rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    refine congrFun (congrArg PrimeSpectrum.comap (RingHom.ext fun c => ?_)) q₀
    rw [he']
    exact (congrArg g (e.symm_apply_apply _)).trans (RingHom.congr_fun hgc c)

end DerivedGeometry

end
