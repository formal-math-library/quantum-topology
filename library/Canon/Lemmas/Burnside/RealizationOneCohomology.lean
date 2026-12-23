/-
The cohomology of the realisation of a spatial refinement on the cube of dimension one.
-/
import Canon.Lemmas.BoxMap.InducedCohomology
import Canon.Lemmas.Burnside.CorrespondencePullback
import Canon.Lemmas.Burnside.RealizationOneCone
import Canon.Lemmas.RelativeCohomology.MappingCone
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The cohomology of the realisation on the cube of dimension one

The cube `2^1` has the vertices `1` and `0` and one morphism `1 ⟶ 0`.  Let `F` be a functor on
`2^1` with values in the Burnside category, and `A` the correspondence of the morphism, from
the set `F(1)` to the set `F(0)`.  A correspondence pulls functions back: a function `φ` on
`F(0)` with values in a module goes to the function `x ↦ ∑_{a, s(a) = x} φ(t(a))` on `F(1)`.

The space of the realisation of a `k`-dimensional spatial refinement of `F` is the reduced
mapping cone of a disjoint box map from the wedge of spheres over `F(1)` to the wedge of
spheres over `F(0)`, and a disjoint box map acts on the cohomology of the wedges in degree
`k` by the pull-back of its correspondence.  So the reduced cohomology of the realisation,
with coefficients in a finite module `M` over a commutative ring, is the cohomology of the
complex `(F(0) → M) → (F(1) → M)`: the kernel of the pull-back in degree `0`, its cokernel in
degree `1`, and zero in the other degrees.

## Main results

* `BoxMap.exists_linearEquiv_relativeCohomology_wedge`: the cohomology of the wedges of
  spheres in degree `k` is the module of functions on the set of spheres, in such a way that
  disjoint box maps act by the pull-back of their correspondences.
* `Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one_of_ne`,
  `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_zero_equiv`,
  `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_one_equiv`: the
  reduced cohomology of the realisation.
-/

universe u v w

open CategoryTheory Topology AlgebraicTopology

/-- Linear maps that correspond under two linear equivalences have isomorphic kernels and
isomorphic cokernels. -/
theorem LinearMap.nonempty_ker_equiv_and_quotient_range_equiv {S : Type*} [Ring S]
    {A B A' B' : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup A'] [Module S A'] [AddCommGroup B'] [Module S B'] (f : A →ₗ[S] B)
    (f' : A' →ₗ[S] B') (e₁ : A ≃ₗ[S] A') (e₂ : B ≃ₗ[S] B') (h : ∀ a, e₂ (f a) = f' (e₁ a)) :
    Nonempty (LinearMap.ker f ≃ₗ[S] LinearMap.ker f') ∧
      Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[S] (B' ⧸ LinearMap.range f')) := by
  refine ⟨⟨LinearEquiv.ofSubmodules e₁ _ _ ?_⟩, ⟨Submodule.Quotient.equiv _ _ e₂ ?_⟩⟩
  · ext a'
    constructor
    · rintro ⟨a, ha, rfl⟩
      change f' (e₁ a) = 0
      rw [← h, LinearMap.mem_ker.1 ha, map_zero]
    · intro ha'
      refine ⟨e₁.symm a', ?_, e₁.apply_symm_apply a'⟩
      change f (e₁.symm a') = 0
      apply e₂.injective
      rw [h, e₁.apply_symm_apply, map_zero]
      exact ha'
  · ext b'
    constructor
    · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
      exact ⟨e₁ a, (h a).symm⟩
    · rintro ⟨a', rfl⟩
      refine ⟨f (e₁.symm a'), ⟨_, rfl⟩, ?_⟩
      change e₂ (f (e₁.symm a')) = f' a'
      rw [h, e₁.apply_symm_apply]

namespace BoxMap

variable (S : Type w) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M]
  [Module.Finite S M]

/-- **The cohomology of wedges of spheres and disjoint box maps.**  For every `k` there are
isomorphisms, one for every finite set `X`, of the cohomology in degree `k` of the wedge of
`k`-dimensional spheres over `X`, relative to its base point, with the module of functions on
`X` with values in the coefficient module, such that the disjoint box map of a collection of
little boxes for a correspondence acts by the pull-back along the correspondence: the
function of the pulled back class at `x` is the sum over the labels `a` with source `x` of
the values of the function of the class at the targets of `a`.  The function of a class is
zero at `x` exactly when the class restricts to zero on the sphere of `x`. -/
theorem exists_linearEquiv_relativeCohomology_wedge_sphere (k : ℕ) :
    ∃ E : ∀ (X : Type u) [Finite X],
        relativeCohomology S (Wedge X k) M {(Wedge.base : Wedge X k)} k ≃ₗ[S] (X → M),
      (∀ (X : Type u) [Finite X]
        (c : relativeCohomology S (Wedge X k) M {(Wedge.base : Wedge X k)} k) (x : X),
        E X c x = 0 ↔
          relativeCohomology.map S M k (Wedge.incl k x) (Wedge.mapsTo_incl k x) c = 0) ∧
      ∀ {A X Y : Type u} [Finite A] [Finite X] [Finite Y] (s : A → X) (t : A → Y)
        (e : Config k s) (c : relativeCohomology S (Wedge Y k) M {(Wedge.base : Wedge Y k)} k)
        (x : X),
        E X (relativeCohomology.map S M k (induced s t e)
          (mapsTo_induced s t e) c) x = ∑ᶠ a ∈ {a | s a = x}, E Y c (t a) := by
  obtain ⟨τ⟩ := Wedge.nonempty_relativeCohomology_linearEquiv_of_unique S M PUnit.{u + 1} k
  -- the restrictions to the spheres
  let ρ : ∀ (X : Type u), relativeCohomology S (Wedge X k) M {(Wedge.base : Wedge X k)} k →ₗ[S]
      (X → relativeCohomology S (Wedge PUnit.{u + 1} k) M
        {(Wedge.base : Wedge PUnit.{u + 1} k)} k) := fun X =>
    LinearMap.pi fun x => relativeCohomology.map S M k (Wedge.incl k x) (Wedge.mapsTo_incl k x)
  have hρ : ∀ (X : Type u) [Finite X], Function.Bijective (ρ X) := fun X _ =>
    Wedge.bijective_relativeCohomology_map_incl S M k k
  refine ⟨fun X _ => (LinearEquiv.ofBijective (ρ X) (hρ X)).trans
    (LinearEquiv.piCongrRight fun _ => τ), fun _ _ _ _ => LinearEquiv.map_eq_zero_iff τ, ?_⟩
  intro A X Y _ _ _ s t e c x
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hE : ∀ (Z : Type u) [Finite Z]
      (c : relativeCohomology S (Wedge Z k) M {(Wedge.base : Wedge Z k)} k) (z : Z),
      ((LinearEquiv.ofBijective (ρ Z) (hρ Z)).trans (LinearEquiv.piCongrRight fun _ => τ)) c z =
        τ (relativeCohomology.map S M k (Wedge.incl k z) (Wedge.mapsTo_incl k z) c) :=
    fun _ _ _ _ => rfl
  rw [hE, relativeCohomology_map_incl_map_induced S M s t e k x c, map_sum]
  have hset : {a | s a = x} = ((Finset.univ.filter fun a => s a = x : Finset A) : Set A) := by
    ext a
    simp
  rw [hset, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun a _ => (hE Y c (t a)).symm

/-- The isomorphisms of `BoxMap.exists_linearEquiv_relativeCohomology_wedge_sphere`, without
their values on the spheres. -/
theorem exists_linearEquiv_relativeCohomology_wedge (k : ℕ) :
    ∃ E : ∀ (X : Type u) [Finite X],
        relativeCohomology S (Wedge X k) M {(Wedge.base : Wedge X k)} k ≃ₗ[S] (X → M),
      ∀ {A X Y : Type u} [Finite A] [Finite X] [Finite Y] (s : A → X) (t : A → Y)
        (e : Config k s) (c : relativeCohomology S (Wedge Y k) M {(Wedge.base : Wedge Y k)} k)
        (x : X),
        E X (relativeCohomology.map S M k (induced s t e)
          (mapsTo_induced s t e) c) x = ∑ᶠ a ∈ {a | s a = x}, E Y c (t a) :=
  (exists_linearEquiv_relativeCohomology_wedge_sphere S M k).imp fun _ h => h.2

end BoxMap

namespace Burnside

namespace SpatialRefinement

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u}} {k : ℕ}
  (R : SpatialRefinement F k) (S : Type w) [CommRing S] (M : Type v) [AddCommGroup M]
  [Module S M] [Module.Finite S M]

/-- For the cube of dimension one, the cohomology of the space of the realisation of a
`k`-dimensional spatial refinement, relative to its base point, vanishes outside the degrees
`k` and `k + 1`; in degree `k` it is the kernel, and in degree `k + 1` the cokernel, of the
pull-back of functions along the correspondence of the morphism `1 ⟶ 0`. -/
theorem relativeCohomology_realization_one :
    (∀ m, m ≠ k → m ≠ k + 1 → Subsingleton (relativeCohomology S R.realization.space.right M
      {R.realization.space.pt} m)) ∧
    Nonempty (relativeCohomology S R.realization.space.right M {R.realization.space.pt} k ≃ₗ[S]
      LinearMap.ker ((F.map CubePlus.edgeOne.toLoc).pullback S M)) ∧
    Nonempty (relativeCohomology S R.realization.space.right M {R.realization.space.pt}
        (k + 1) ≃ₗ[S]
      (((F.obj ⟨⟨fun _ => true⟩⟩).carrier → M) ⧸
        LinearMap.range ((F.map CubePlus.edgeOne.toLoc).pullback S M))) := by
  have hfin₁ := (F.obj ⟨⟨fun _ => true⟩⟩).finite
  have hfin₀ := (F.obj ⟨⟨fun _ => false⟩⟩).finite
  -- the map of the diagram along the edge is a disjoint box map
  let s := (F.map CubePlus.edgeOne.toLoc).source
  let t := (F.map CubePlus.edgeOne.toLoc).target
  let cfg : BoxMap.Config k s := R.boxes CubePlus.edgeOne.toPath fun j => j.elim0
  have hgfun : CubePlus.edgeMap R.diagram = BoxMap.induced s t cfg :=
    funext fun a => R.map_eq CubePlus.edgeOne.toPath (fun j => j.elim0) a
  let g : C(BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier k,
      BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k) :=
    BoxMap.induced s t cfg
  have hg : g BoxMap.Wedge.base = BoxMap.Wedge.base := BoxMap.induced_base s t cfg
  have hgm : Set.MapsTo g {BoxMap.Wedge.base} {BoxMap.Wedge.base} := BoxMap.mapsTo_induced s t cfg
  -- the homotopy colimit is the mapping cone
  have hcone := CubePlus.exists_homeomorph_hocolim_extend_one_mappingCone R.diagram
  rw [hgfun] at hcone
  obtain ⟨e, he⟩ := hcone
  have hequiv : ∀ m, Nonempty (relativeCohomology S
      (MappingCone g BoxMap.Wedge.base BoxMap.Wedge.base) M
      {MappingCone.base g BoxMap.Wedge.base BoxMap.Wedge.base} m ≃ₗ[S]
      relativeCohomology S R.realization.space.right M {R.realization.space.pt} m) := fun m =>
    relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := S) (A := M)
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he) m
  -- the cohomology of the mapping cone
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ :=
    BoxMap.Wedge.isWellPointed_pointed (F.obj ⟨⟨fun _ => true⟩⟩).carrier k
  obtain ⟨hvan, ⟨e₀⟩, ⟨e₁⟩⟩ := relativeCohomology.mappingCone_of_concentrated S M g hg hcl hVo hV
    h h0 hpt hVV h1 hgm k
    (fun m hm => BoxMap.Wedge.subsingleton_relativeCohomology_of_ne S M _ hm)
    (fun m hm => BoxMap.Wedge.subsingleton_relativeCohomology_of_ne S M _ hm)
  -- the pull-back by the box map is the pull-back along the correspondence
  obtain ⟨E, hE⟩ := BoxMap.exists_linearEquiv_relativeCohomology_wedge.{u} S M k
  have hcomm : ∀ c, E _ (relativeCohomology.map S M k g hgm c) =
      (F.map CubePlus.edgeOne.toLoc).pullback S M (E _ c) := fun c =>
    funext fun x => hE s t cfg c x
  obtain ⟨⟨eker⟩, ⟨ecoker⟩⟩ := LinearMap.nonempty_ker_equiv_and_quotient_range_equiv
    (relativeCohomology.map S M k g hgm) ((F.map CubePlus.edgeOne.toLoc).pullback S M)
    (E _) (E _) hcomm
  refine ⟨fun m hmk hmk1 => ?_, ?_, ?_⟩
  · obtain ⟨em⟩ := hequiv m
    have := hvan m hmk hmk1
    exact em.symm.toEquiv.subsingleton
  · obtain ⟨em⟩ := hequiv k
    exact ⟨em.symm.trans (e₀.trans eker)⟩
  · obtain ⟨em⟩ := hequiv (k + 1)
    exact ⟨em.symm.trans (e₁.trans ecoker)⟩

/-- **The reduced cohomology of the realisation on the cube of dimension one vanishes outside
the degrees `0` and `1`.** -/
theorem subsingleton_reducedCohomology_realization_one_of_ne {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton (R.realization.reducedCohomology S M i) := by
  rcases lt_or_ge i (-(k : ℤ)) with hi | hi
  · exact FormalSuspension.subsingleton_reducedCohomology S M R.realization hi
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i + k)
    have hji : (j : ℤ) + R.realization.degree = i := by
      change (j : ℤ) + -(k : ℤ) = i
      omega
    have := (relativeCohomology_realization_one R S M).1 j (by omega) (by omega)
    exact (FormalSuspension.reducedCohomologyEquiv S M R.realization hji).toEquiv.subsingleton

/-- **The reduced cohomology of the realisation on the cube of dimension one in degree `0`**
is the kernel of the pull-back of functions along the correspondence of the morphism
`1 ⟶ 0`, from the functions on `F(0)` to the functions on `F(1)`. -/
theorem nonempty_reducedCohomology_realization_one_zero_equiv :
    Nonempty (R.realization.reducedCohomology S M 0 ≃ₗ[S]
      LinearMap.ker ((F.map CubePlus.edgeOne.toLoc).pullback S M)) := by
  obtain ⟨e⟩ := (relativeCohomology_realization_one R S M).2.1
  have hk : (k : ℤ) + R.realization.degree = 0 := add_neg_cancel (k : ℤ)
  exact ⟨(FormalSuspension.reducedCohomologyEquiv S M R.realization hk).trans e⟩

/-- **The reduced cohomology of the realisation on the cube of dimension one in degree `1`**
is the cokernel of the pull-back of functions along the correspondence of the morphism
`1 ⟶ 0`, from the functions on `F(0)` to the functions on `F(1)`. -/
theorem nonempty_reducedCohomology_realization_one_one_equiv :
    Nonempty (R.realization.reducedCohomology S M 1 ≃ₗ[S]
      (((F.obj ⟨⟨fun _ => true⟩⟩).carrier → M) ⧸
        LinearMap.range ((F.map CubePlus.edgeOne.toLoc).pullback S M))) := by
  obtain ⟨e⟩ := (relativeCohomology_realization_one R S M).2.2
  have hk : ((k + 1 : ℕ) : ℤ) + R.realization.degree = 1 := by
    change ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1
    push_cast
    omega
  exact ⟨(FormalSuspension.reducedCohomologyEquiv S M R.realization hk).trans e⟩

end SpatialRefinement

end Burnside
