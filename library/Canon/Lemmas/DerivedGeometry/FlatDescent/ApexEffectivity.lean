import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexAugmentation

/-!
# The homology at the initial object of a limit diagram of modules

Let a coherent diagram of modules on the simplices with an initial object adjoined have exact
homology of vertices on the simplices and cones at the initial object that are a quasi-isomorphism
on vertices.  Then the homology at the initial object maps isomorphically to the kernel of the
first coboundary on that at `⦋0⦌`.

## Main results

* `DerivedGeometry.ModuleDiagram.injective_homologyMap_augmentationArrow`;
* `DerivedGeometry.ModuleDiagram.homologyCoboundary_eq_zero_iff_mem_range`.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {D : ModuleDiagram k (WithInitial SmallSimplex.{u})}
  (hex : (D.complex.comap WithInitial.incl).HasExactVertexHomology)
  (hΦ : IsQuasiIsoAtVertices D.complex.apexConeMap)
include hex hΦ

/-- The map on homology to `⦋0⦌` is injective. -/
theorem injective_homologyMap_augmentationArrow (e : ℤ) :
    Function.Injective (D.homologyMap (augmentationArrow ⦋0⦌) e) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  let z := D.vertexCycle WithInitial.star e c
  obtain ⟨y, hy⟩ := (D.exists_d_eq_vertexCycle_iff _ e _).2 ha
  obtain ⟨c', hc'⟩ := AbComplex.exists_primitive_of_vertexValue_zero
    (fun p => D.isFillable_valueComplex (WithInitial.of p)) hex e
    ((D.complex.apexConeMap.f e).app _ z)
    (fun e'' => (hom_app_d_app D.complex.apexConeMap e e'' z).symm.trans
      ((congrArg _ (D.differential_vertexCycle _ e c e'')).trans (map_zero _))) y
    (hy.trans ((D.edgeAct_vertexCycle (augmentationArrow ⦋0⦌) e c).symm.trans
      (AbComplex.vertexValue_apexConeApp (D.complex.obj e) (smallSimplex 0) z).symm))
  obtain ⟨w, hw⟩ := hΦ.injective (e + 1) e rfl z c'
    (fun e'' => D.differential_vertexCycle _ e c e'') hc'.symm
  exact (D.exists_d_eq_vertexCycle_iff _ e c).1 ⟨w, hw⟩

/-- Its image is the kernel of the first coboundary. -/
theorem homologyCoboundary_eq_zero_iff_mem_range (e : ℤ)
    (x : D.homologyGroup (WithInitial.of (smallSimplex.{u} 0)) e) :
    D.homologyCoboundary WithInitial.incl e 0 x = 0 ↔
      x ∈ Set.range (D.homologyMap (augmentationArrow ⦋0⦌) e) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    let F : SmallSimplex.{u} ⥤ WithInitial SmallSimplex.{u} := WithInitial.incl
    have h₁ := (D.mk_cycleCoboundary F e 0 z).trans hx
    obtain ⟨y, hy⟩ := (D.exists_d_eq_vertexCycle_iff (F.obj (smallSimplex.{u} 1)) e
      (D.cycleCoboundary F e 0 z)).2 h₁
    obtain ⟨c, hc, u, hu⟩ := AbComplex.exists_cycle_of_vertexCoboundary
      (fun p => D.isFillable_valueComplex (WithInitial.of p)) hex e _
      (D.differential_vertexCycle _ e z) y
      (hy.trans (D.comap_vertexCoboundary_vertexCycle F e 0 z).symm)
    obtain ⟨z₀, hz₀, v, hv⟩ := hΦ.surjective (e + 1) e rfl c hc
    obtain ⟨b, rfl⟩ := D.exists_vertexCycle_eq _ e z₀ hz₀
    let φ := (((D.complex.d (e + 1) e).app (WithInitial.of (smallSimplex.{u} 0))).app (op ⦋0⦌)).hom
    let val : ((D.complex.comap WithInitial.incl).obj e).cones
          (⊤ : (nerve SmallSimplex.{u}).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) →+
        ((D.elements e).obj (WithInitial.of (smallSimplex.{u} 0))).obj (op ⦋0⦌) :=
      ((D.complex.comap WithInitial.incl).obj e).vertexValue (smallSimplex 0)
    have hφ : φ (((D.complex.comap WithInitial.incl).obj (e + 1)).vertexValue (smallSimplex 0) v) =
        val c - (D.elements e).edgeAct (augmentationArrow ⦋0⦌) (D.vertexCycle _ e b) := by
      refine Eq.trans ?_ ((val.map_sub c _).trans (congrArg (val c - ·)
        (AbComplex.vertexValue_apexConeApp (D.complex.obj e) (smallSimplex 0) _)))
      exact congrArg val hv
    have hu' : φ u = val c - D.vertexCycle (WithInitial.of (smallSimplex.{u} 0)) e z := hu
    refine ⟨QuotientAddGroup.mk b, (sub_eq_zero.1 ((QuotientAddGroup.mk_sub _ z _).symm.trans
      ((D.exists_d_eq_vertexCycle_iff _ e _).1
        ⟨((D.complex.comap WithInitial.incl).obj (e + 1)).vertexValue (smallSimplex 0) v - u,
          ?_⟩))).symm⟩
    refine (φ.map_sub _ _).trans ((congrArg₂ (· - ·) hφ hu').trans ?_)
    refine Eq.trans ?_ ((D.vertexCycle _ e).map_sub _ _).symm
    refine (sub_sub_sub_cancel_left _ _ _).trans ?_
    exact congrArg (fun t : ((D.elements e).obj (WithInitial.of (smallSimplex.{u} 0))).obj (op ⦋0⦌) =>
      D.vertexCycle (WithInitial.of (smallSimplex.{u} 0)) e z - t) (D.edgeAct_vertexCycle (augmentationArrow ⦋0⦌) e b)
  · rintro ⟨a, rfl⟩
    exact D.homologyCoboundary_homologyMap_augmentationArrow e a

end DerivedGeometry.ModuleDiagram
