import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.Affine
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusCharts
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.ModuleSheaf
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.PullbackHomology
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects

/-!
# The sheaf of a module on an open part of `Spec k`

A module over the ground ring gives a quasi-coherent sheaf on every locus of animated algebras.  If
the locus is a union of basic opens, its value at an affine open is the base change of the module.

## Main results

* `DerivedGeometry.Prestack.exists_sheaf_point_of_module`: sheaves on the point.
* `DerivedGeometry.Prestack.exists_sheaf_algebraLocus_of_module`: sheaves on a locus.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

/-- Bijections of rings and modules are base changes. -/
theorem RingHom.IsBaseChangeMap.of_bijective {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S} {u : M →+ N}
    (hφ : Function.Bijective φ) (hu : Function.Bijective u)
    (h : ∀ (r : R) x, u (r • x) = φ r • u x) : φ.IsBaseChangeMap u where
  map_smul := h
  existsUnique P _ _ v hv := by
    let e := AddEquiv.ofBijective u hu
    have he : ∀ x, e.symm (u x) = x := e.symm_apply_apply
    refine ⟨{ toFun := fun y => v (e.symm y), map_add' := fun y y' => by rw [map_add, map_add]
              map_smul' := fun s y => ?_ }, fun x => congrArg v (he x), fun w hw => ?_⟩
    · obtain ⟨r, rfl⟩ := hφ.2 s
      obtain ⟨x, rfl⟩ := hu.2 y
      rw [← h, he, he, hv, RingHom.id_apply]
    · refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := hu.2 y
      exact (hw x).trans (congrArg v (he x)).symm

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (V : Type u) [AddCommGroup V] [Module k V]

/-- **Modules are sheaves on the point.** -/
theorem exists_sheaf_point_of_module :
    ∃ G : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      (∀ n ≠ 0, Subsingleton (sheafHomologyAt G n (groundPoint k)).module) ∧
      ∃ u : V →+ (sheafHomologyAt G 0 (groundPoint k)).module,
        (algebraMap k (sheafHomologyAt G 0 (groundPoint k)).ring).IsBaseChangeMap u := by
  let e := RingEquiv.ofBijective _ (bijective_algebraMap_zeroHomology_groundAlgebra (k := k))
  let := Module.compHom V e.symm.toRingHom
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_semifree_of_zeroHomologyModule (R := groundAlgebra k)
    (IsSemifree.deg_eq_bot (isSemifree_groundAlgebra k)) V
  obtain ⟨G, hG⟩ := exists_sheaf_of_module (Y := point k) (y := groundPoint k)
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)) (R := groundSemifree k) rfl M
  have hbij : ∀ {A B : RingModule k} (j : A ≅ B), Function.Bijective j.inv.map := fun j =>
    Function.bijective_iff_has_inverse.2
      ⟨j.hom.map, fun c => congrArg (fun f => f.map c) j.inv_hom_id,
        fun c => congrArg (fun f => f.map c) j.hom_inv_id⟩
  have hring : ∀ {A B : RingModule k} (j : A ≅ B), Function.Bijective j.inv.ring.hom := fun j =>
    Function.bijective_iff_has_inverse.2
      ⟨j.hom.ring.hom, fun c => congrArg (fun f => f.ring.hom c) j.inv_hom_id,
        fun c => congrArg (fun f => f.ring.hom c) j.hom_inv_id⟩
  refine ⟨G, fun n hn => ?_, ?_⟩
  · obtain ⟨j⟩ := hG n
    have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hM n hn)
    exact (hbij j).2.subsingleton
  · obtain ⟨j⟩ := hG 0
    refine ⟨j.inv.map.comp i.symm.toAddEquiv.toAddMonoidHom, .of_bijective ?_
      ((hbij j).comp i.symm.bijective) fun r x => ?_⟩
    · have h := (hring j).comp (bijective_algebraMap_zeroHomology_groundAlgebra (k := k))
      exact (congrArg Function.Bijective (funext fun r => j.inv.ring.hom.commutes r)).mp h
    · have h : r • x = algebraMap k (groundAlgebra k).zeroHomology r • x :=
        congrArg (· • x) (e.symm_apply_apply r).symm
      show j.inv.map (i.symm (r • x)) = _ • j.inv.map (i.symm x)
      rw [h, map_smul, j.inv.map_smul]
      exact congrArg (· • j.inv.map (i.symm x)) (j.inv.ring.hom.commutes r)

variable {P : CommAlgCat.{u} k → Prop} {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}
  {ι : Type*} {f : ι → k} (hf : ∀ R : CommAlgCat.{u} k, P R ↔ ∃ i, IsUnit (algebraMap k R (f i)))

include hf in
/-- The homology of a sheaf on the point changes by base change along affine opens of a union of
basic opens. -/
theorem isBaseChange_restrictHomology_algebraLocus (G : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)
    (n : ℤ) (y : AffineChart (algebraLocus P hP))
    (e : SSet.Edge (groundPoint k) ((dgPointsMap (toPoint (algebraLocus P hP))).app _ y.1)) :
    RingModule.IsBaseChange (restrictHomology G n e) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have h₀ := (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
    (isStronglyInitial_groundSemifree k)
  obtain ⟨i, hi⟩ := (hf _).1 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.1.1.1.2)
  obtain ⟨z, hzo, -, hz⟩ := exists_chart_algebraLocus (hP := hP) (c := f i)
    fun R h => (hf R).2 ⟨i, h⟩
  obtain ⟨c⟩ := hz y.1 hi
  obtain ⟨e₀⟩ := h₀.nonempty_edge ((dgPointsMap (toPoint (algebraLocus P hP))).app _ z.1)
  obtain ⟨Q, hQ, hzQ, hinit⟩ := hzo
  obtain ⟨hzQ', hzi⟩ := isStronglyInitial_dgPoints_of_open hT hQ hzQ hinit
  obtain ⟨Q₁, hQ₁, -, hz₁, hinit₁⟩ := z.exists_open hT
  obtain ⟨Q₂, hQ₂, -, hy₂, hinit₂⟩ := y.exists_open hT
  have hun : IsZariskiOpen (animatedAlgebras.piZero k) (point k).proj Set.univ :=
    fun _ => ⟨⊤, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩
  have h₁ : RingModule.IsBaseChange (restrictHomology G n e₀) :=
    isBaseChangeMap_sheafHomology_map hun hQ (isStronglyInitial_univ h₀) hzi e₀ G n
  have h₂ : RingModule.IsBaseChange
      (restrictHomology ((underlyingPullback (toPoint _)).app _ G) n c) :=
    isBaseChangeMap_sheafHomology_map hQ₁ hQ₂ hinit₁ hinit₂ c _ n
  have h₃ := (comp_eqToHom_iff _ _ _).1
    (restrictHomology_pullback (toPoint (algebraLocus P hP)) G n c).symm
  rw [← restrictHomology_comp h₀ e₀ e (c.map (dgPointsMap (toPoint (algebraLocus P hP))))]
  refine h₁.comp ?_
  rw [h₃]
  exact ((RingModule.isBaseChange_eqToHom _).comp h₂).comp (RingModule.isBaseChange_eqToHom _)

include hf in
/-- **The sheaf of a module on a union of basic opens.**  The homology of its value at an affine
open is the base change of the module, in degree zero, compatibly with the restriction maps. -/
theorem exists_sheaf_algebraLocus_of_module :
    ∃ F : (QCoh (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌,
      (∀ (y : AffineChart (algebraLocus P hP)) (n : ℤ), n ≠ 0 →
        Subsingleton (sheafHomologyAt F n y.1).module) ∧
      ∃ u : ∀ y, V →+ (sheafHomologyAt F 0 y).module,
        (∀ (y y') (e : SSet.Edge y y') (x : V), (restrictHomology F 0 e).map (u y x) = u y' x) ∧
        ∀ y : AffineChart (algebraLocus P hP),
          (algebraMap k (sheafHomologyAt F 0 y.1).ring).IsBaseChangeMap (u y.1) := by
  obtain ⟨G, hG, u₀, hu₀⟩ := exists_sheaf_point_of_module (k := k) V
  have h₀ := (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
    (isStronglyInitial_groundSemifree k)
  let j := toPoint (algebraLocus P hP)
  let e : ∀ y, SSet.Edge (groundPoint k) ((dgPointsMap j).app _ y) := fun y =>
    (h₀.nonempty_edge _).some
  let r : ∀ (n : ℤ) (y), sheafHomologyAt G n (groundPoint k) ⟶
      sheafHomologyAt ((underlyingPullback j).app _ G) n y := fun n y =>
    restrictHomology G n (e y) ≫ eqToHom (sheafHomologyAt_pullback j G n y).symm
  have hr : ∀ (n : ℤ) (y : AffineChart (algebraLocus P hP)), RingModule.IsBaseChange (r n y.1) :=
    fun n y => (isBaseChange_restrictHomology_algebraLocus hf G n y (e y.1)).comp
      (RingModule.isBaseChange_eqToHom _)
  refine ⟨(underlyingPullback j).app _ G, fun y n hn => ?_, fun y => (r 0 y).map.comp u₀,
    fun y y' c x => ?_, fun y => ?_⟩
  · have := hG n hn
    have h := (hr n y).hom_ext (w₁ := LinearMap.id) (w₂ := 0) fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
    exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun h x
  · have h : r 0 y ≫ restrictHomology ((underlyingPullback j).app _ G) 0 c = r 0 y' := by
      rw [Category.assoc, restrictHomology_pullback, ← Category.assoc, restrictHomology_comp h₀]
    exact congrArg (fun g => g.map (u₀ x)) h
  · have h := hu₀.comp (hr 0 y)
    rwa [show (r 0 y.1).ring.hom.toRingHom.comp (algebraMap k _) = algebraMap k _ from
      (r 0 y.1).ring.hom.comp_algebraMap] at h

end DerivedGeometry.Prestack

end
