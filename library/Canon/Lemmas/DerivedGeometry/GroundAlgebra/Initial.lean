import Canon.DerivedGeometry.DG.Algebra
import Canon.Lemmas.InfinityCat.CoherentNerveInitial

/-!
# The ground ring is the initial animated algebra

A semifree algebra `R` whose carrier is the ground ring has exactly one simplex of maps in each
dimension to every semifree algebra: a map out of `R ⊗ Ω(Δⁿ)` that fixes the forms is
determined by its restriction to the scalars.  So the vertex of `R` is strongly initial in
`DGAlgebra k`.

## Main results

* `DerivedGeometry.groundMap`: the map out of an algebra of scalars.
* `DerivedGeometry.uniqueMapsOfScalars`: the mapping objects out of it are points.
* `DerivedGeometry.isStronglyInitial_of_scalars`: its vertex is strongly initial.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R S : CommDGAlgCat.{u} k)
  (hR : Function.Bijective (algebraMap k R.obj.carrier))

/-- An algebra of scalars is concentrated in degree zero. -/
theorem eq_zero_of_mem_deg {n : ℤ} {x : R.obj.carrier} (hx : x ∈ R.obj.deg n)
    (hn : n ≠ 0) (hR : Function.Bijective (algebraMap k R.obj.carrier)) : x = 0 := by
  obtain ⟨c, rfl⟩ := hR.2 x
  have h0 : algebraMap k R.obj.carrier c ∈ R.obj.deg 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded R.obj.deg)
  rw [← DirectSum.decompose_of_mem_same R.obj.deg hx,
    DirectSum.decompose_of_mem_ne R.obj.deg h0 hn.symm]

/-- The differential of a commutative dg algebra kills the scalars. -/
theorem d_algebraMap (A : CommDGAlgCat.{u} k) (c : k) :
    A.obj.d (algebraMap k A.obj.carrier c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]

/-- The map out of an algebra of scalars. -/
noncomputable def groundMap : R ⟶ S :=
  ObjectProperty.homMk
    { toAlgHom := (Algebra.ofId k S.obj.carrier).comp
        (AlgEquiv.ofBijective (Algebra.ofId k R.obj.carrier) hR).symm.toAlgHom
      map_mem := fun {n x} hx => by
        obtain ⟨c, rfl⟩ := hR.2 x
        by_cases hn : n = 0
        · subst hn
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (SetLike.one_mem_graded S.obj.deg)
        · rw [eq_zero_of_mem_deg R hx hn hR, map_zero]
          exact zero_mem _
      map_d := fun x => by
        obtain ⟨c, rfl⟩ := hR.2 x
        rw [d_algebraMap, map_zero, AlgHom.commutes, d_algebraMap] }

variable {R S}

/-- Maps out of an algebra of scalars agree. -/
theorem eq_of_scalars (hR : Function.Bijective (algebraMap k R.obj.carrier)) (f g : R ⟶ S) :
    f = g := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  obtain ⟨c, rfl⟩ := hR.2 x
  rw [AlgHom.commutes, AlgHom.commutes]

/-- The simplices of maps out of an algebra of scalars form a point. -/
@[instance_reducible]
noncomputable def uniqueMapsOfScalars {hR' : IsSemifree R} (T : (semifreeAlgebras k).Obj)
    (hR : Function.Bijective (algebraMap k R.obj.carrier)) (d : SimplexCategoryᵒᵖ) :
    Unique ((sHom (show (semifreeAlgebras k).Obj from ⟨R, hR'⟩) T).obj d) where
  default := ⟨{ app := fun n _ =>
                  tensorMap (groundMap R T.1 hR) (𝟙 ((polynomialForms k).obj n))
                naturality := fun {n n'} f _ => by
                  change tensorMap (𝟙 R) ((polynomialForms k).map f) ≫
                      tensorMap (groundMap R T.1 hR) (𝟙 _) =
                    tensorMap (groundMap R T.1 hR) (𝟙 _) ≫
                      tensorMap (𝟙 T.1) ((polynomialForms k).map f)
                  rw [← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.id_comp,
                    Category.comp_id, Category.comp_id] },
    fun n θ => (tensorRight_tensorMap (groundMap R T.1 hR) (𝟙 _)).trans (Category.id_comp _)⟩
  uniq φ := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => tensor_hom_ext ?_ ?_))
    · exact eq_of_scalars hR _ _
    · exact (φ.2 n θ).trans ((tensorRight_tensorMap (groundMap R T.1 hR) (𝟙 _)).trans
        (Category.id_comp _)).symm

/-- The vertex of an algebra of scalars is strongly initial among animated algebras. -/
theorem isStronglyInitial_of_scalars {x : (DGAlgebra k) _⦋0⦌}
    (hR : Function.Bijective (algebraMap k R.obj.carrier))
    (hx : (EnrichedFunctor.obj x ⟨ULift.up 0⟩).1 = R) :
    InfinityCat.IsStronglyInitial x := by
  subst hx
  exact CoherentNerve.isStronglyInitial_of_initial _
    (fun T d => uniqueMapsOfScalars T hR d) x rfl

end DerivedGeometry
