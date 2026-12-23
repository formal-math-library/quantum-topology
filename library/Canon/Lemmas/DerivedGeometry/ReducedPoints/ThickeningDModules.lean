/-
De Rham prestacks and D-modules of thickenings.
-/
import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.AffinePullback
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamMap
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# De Rham prestacks of thickenings

A map of animated algebras that is surjective on components, with a nilpotent kernel there, gives an
equivalence of the de Rham prestacks of the affine prestacks, so an equivalence of D-modules: these
see neither nilpotent functions nor the derived structure.

## Main results

* `DerivedGeometry.Prestack.isPointwiseEquivalence_deRhamMap_specToComponents`: derived structure.
* `DerivedGeometry.Prestack.isPointwiseEquivalence_deRhamMap_of_ker_le_nilradical`: thickenings.
* `DerivedGeometry.Prestack.isEquivalence_dmodPullback_of_ker_le_nilradical`: D-modules on them.
* `DerivedGeometry.Prestack.exists_dualNumber_pullback`: the dual numbers, where quasi-coherent
  sheaves differ.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}

/-- **The de Rham prestack of `Spec A` sees only the components of `A`.** -/
theorem isPointwiseEquivalence_deRhamMap_specToComponents (A : (animatedAlgebras k) _⦋0⦌) :
    IsPointwiseEquivalence (deRhamMap (specToComponents A)) :=
  isPointwiseEquivalence_deRhamMap _ fun R _ =>
    isWeakEquivalence_fibre_of_rlp _ (rlp_classicalPointsMap_specToComponents A) R

/-- A map of animated algebras through which every map on components to a reduced algebra factors
uniquely gives an equivalence of de Rham prestacks. -/
theorem isPointwiseEquivalence_deRhamMap_of_bijective {e : SSet.Edge A B} {f : Spec B ⟶ Spec A}
    (hf : IsMapOfAlgebraEdge e f) (h : ∀ R : CommAlgCat.{u} k, IsReduced R →
      Function.Bijective fun g : nerveEquiv ((animatedAlgebras.piZero k).app _ B) ⟶ R =>
        nerve.homEquiv (e.map (animatedAlgebras.piZero k)) ≫ g) :
    IsPointwiseEquivalence (deRhamMap f) := by
  have hc : ∀ {X Y Z : Prestack k} (a : X ⟶ Y) (b : Y ⟶ Z),
      deRhamMap (a ≫ b) = deRhamMap a ≫ deRhamMap b := fun _ _ =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  refine (isPointwiseEquivalence_deRhamMap_specToComponents A).of_comp_right ?_
  rw [← hc, comp_specToComponents hf, hc]
  exact (isPointwiseEquivalence_deRhamMap_specToComponents B).comp
    (isPointwiseEquivalence_deRhamMap_functorPrestackMap _ h)

/-- Maps to reduced algebras factor uniquely through surjections with nilpotent kernel. -/
theorem bijective_comp_of_surjective_of_ker_le_nilradical {R S D : CommAlgCat.{u} k} (φ : R ⟶ S)
    (hφ : Function.Surjective φ.hom) (hk : RingHom.ker φ.hom ≤ nilradical R) [IsReduced D] :
    Function.Bijective fun g : S ⟶ D => φ ≫ g := by
  refine ⟨fun g g' h => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_), fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := hφ x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  · have h : RingHom.ker φ.hom.toRingHom ≤ RingHom.ker g.hom.toRingHom := fun x hx =>
      ((mem_nilradical.1 (hk hx)).map g.hom).eq_zero
    exact ⟨CommAlgCat.ofHom (AlgHom.liftOfSurjective φ.hom hφ g.hom h),
      CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp φ.hom hφ g.hom h)⟩

/-- **Nilpotent thickenings have equivalent de Rham prestacks**, derived or not: if a map of
animated algebras is surjective on `π₀` with nilpotent kernel, the map of de Rham prestacks of
affine prestacks is an equivalence. -/
theorem isPointwiseEquivalence_deRhamMap_of_ker_le_nilradical {e : SSet.Edge A B}
    {f : Spec B ⟶ Spec A} (hf : IsMapOfAlgebraEdge e f)
    (hs : Function.Surjective (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom)
    (hk : RingHom.ker (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom ≤ nilradical _) :
    IsPointwiseEquivalence (deRhamMap f) :=
  isPointwiseEquivalence_deRhamMap_of_bijective hf fun _ _ =>
    bijective_comp_of_surjective_of_ker_le_nilradical _ hs hk

/-- On components, the edge of a map of ordinary algebras is that map. -/
theorem homEquiv_discreteEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    nerve.homEquiv ((discreteEdge φ).map (animatedAlgebras.piZero k)) =
      (piZeroOfAlgebraIso R).hom ≫ φ ≫ (piZeroOfAlgebraIso S).inv := by
  have hx : ∀ R : CommAlgCat.{u} k, nerveEquiv ((animatedAlgebras.ofAlgebraFunctor k ≫
      animatedAlgebras.piZero k).app (op ⦋0⦌) (nerveEquiv.symm R)) =
        (discretePiZero k).obj (nerveEquiv (nerveEquiv.symm R)) := fun R => by
    rw [ofAlgebraFunctor_piZero_eq]
    rfl
  have key : ∀ {a a' b b' R S : CommAlgCat.{u} k} (p : a = a') (q : b = b') (α : a' ≅ R)
      (β : b' ≅ S) (φ : R ⟶ S), eqToHom p ≫ ((α.hom ≫ φ) ≫ β.inv) ≫ eqToHom q.symm =
        (eqToIso p ≪≫ α).hom ≫ φ ≫ (eqToIso q ≪≫ β).inv := by
    rintro a _ b _ R S rfl rfl α β φ
    simp
  have h : (discretePiZero k).map φ =
      ((discretePiZeroIso k).hom.app R ≫ φ) ≫ (discretePiZeroIso k).inv.app S :=
    (Iso.eq_comp_inv ((discretePiZeroIso k).app S)).2 ((discretePiZeroIso k).hom.naturality φ)
  refine (homEquiv_map_eq_nerveMap (ofAlgebraFunctor_piZero_eq k) (nerve.edgeMk φ) (hx R)
    (hx S)).trans ?_
  refine (congrArg (fun m => eqToHom (hx R) ≫ m ≫ eqToHom (hx S).symm)
    (((congrArg (discretePiZero k).map (nerve.homEquiv_edgeMk φ))).trans h)).trans ?_
  exact key (hx R) (hx S) ((discretePiZeroIso k).app R) ((discretePiZeroIso k).app S) φ

/-- A map of ordinary algebras through which every map to a reduced algebra factors uniquely gives
an equivalence of de Rham prestacks. -/
theorem isPointwiseEquivalence_deRhamMap_of_discreteEdge {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    {f : Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm S)) ⟶
      Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))}
    (hf : IsMapOfAlgebraEdge (discreteEdge φ) f)
    (h : ∀ D : CommAlgCat.{u} k, IsReduced D → Function.Bijective fun g : S ⟶ D => φ ≫ g) :
    IsPointwiseEquivalence (deRhamMap f) := by
  refine isPointwiseEquivalence_deRhamMap_of_bijective hf fun D hD => ?_
  have e : (fun g => nerve.homEquiv ((discreteEdge φ).map (animatedAlgebras.piZero k)) ≫ g) =
      ((piZeroOfAlgebraIso R).symm.homFromEquiv (Z := D)) ∘ (fun g : S ⟶ D => φ ≫ g) ∘
        (piZeroOfAlgebraIso S).homFromEquiv := by
    funext g
    rw [homEquiv_discreteEdge]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  rw [e]
  exact (Equiv.bijective _).comp ((h D hD).comp (Equiv.bijective _))

variable [Algebra ℚ k]

/-- A map of prestacks that gives an equivalence of de Rham prestacks gives one of D-modules, with
their tensor products. -/
theorem isEquivalence_dmodPullback {X Y : Prestack k} {f : X ⟶ Y}
    (h : IsPointwiseEquivalence (deRhamMap f)) :
    InfinityCat.IsEquivalence (dmodPullback f) ∧
      InfinityCat.IsEquivalenceOver (dmodProj Y) (dmodProj X) (dmodPullback f) ∧
        InfinityCat.IsEquivalence (underlyingPullback (deRhamMap f)) :=
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h' := isEquivalence_pullback_of_fibrewise (deRhamMap f) h
  ⟨h'.1, h'.2, isEquivalence_underlying_pullback_of_fibrewise (deRhamMap f) h⟩

/-- **D-modules see neither nilpotent functions nor the derived structure.** -/
theorem isEquivalence_dmodPullback_of_ker_le_nilradical {e : SSet.Edge A B}
    {f : Spec B ⟶ Spec A} (hf : IsMapOfAlgebraEdge e f)
    (hs : Function.Surjective (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom)
    (hk : RingHom.ker (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom ≤ nilradical _) :
    InfinityCat.IsEquivalence (dmodPullback f) ∧
      InfinityCat.IsEquivalenceOver (dmodProj (Spec A)) (dmodProj (Spec B)) (dmodPullback f) ∧
        InfinityCat.IsEquivalence (underlyingPullback (deRhamMap f)) :=
  isEquivalence_dmodPullback (isPointwiseEquivalence_deRhamMap_of_ker_le_nilradical hf hs hk)

section Ordinary

variable {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
  {f : Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm S)) ⟶
    Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))}
  (hf : IsMapOfAlgebraEdge (discreteEdge φ) f)

include hf

/-- D-modules on the spectrum of an ordinary algebra are those on a closed subscheme given by
nilpotent functions. -/
theorem isEquivalence_dmodPullback_of_discreteEdge (hs : Function.Surjective φ.hom)
    (hk : RingHom.ker φ.hom ≤ nilradical R) :
    InfinityCat.IsEquivalence (dmodPullback f) ∧
      InfinityCat.IsEquivalenceOver (dmodProj _) (dmodProj _) (dmodPullback f) ∧
        InfinityCat.IsEquivalence (underlyingPullback (deRhamMap f)) :=
  isEquivalence_dmodPullback (isPointwiseEquivalence_deRhamMap_of_discreteEdge hf fun _ _ =>
    bijective_comp_of_surjective_of_ker_le_nilradical _ hs hk)

/-- Quasi-coherent sheaves on spectra of ordinary algebras agree by pullback only along
isomorphisms. -/
theorem isIso_of_isEquivalence_underlyingPullback
    (h : InfinityCat.IsEquivalence (underlyingPullback f)) : IsIso φ := by
  have h' : IsIso ((piZeroOfAlgebraIso R).hom ≫ φ ≫ (piZeroOfAlgebraIso S).inv) :=
    homEquiv_discreteEdge φ ▸ isIso_piZero_of_isEquivalence_underlyingPullback hf h
  have h₁ := IsIso.of_isIso_comp_left (piZeroOfAlgebraIso R).hom (φ ≫ (piZeroOfAlgebraIso S).inv)
  exact IsIso.of_isIso_comp_right φ (piZeroOfAlgebraIso S).inv

end Ordinary

/-- **The doubled point**: the inclusion of the point in the spectrum of the dual numbers gives an
equivalence of D-modules but not of quasi-coherent sheaves. -/
theorem exists_dualNumber_pullback [Nontrivial k] :
    ∃ f, IsMapOfAlgebraEdge (discreteEdge (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k))) f ∧
      InfinityCat.IsEquivalence (dmodPullback f) ∧
        InfinityCat.IsEquivalence (underlyingPullback (deRhamMap f)) ∧
          ¬InfinityCat.IsEquivalence (underlyingPullback f) := by
  obtain ⟨f, hf⟩ := exists_isMapOfAlgebraEdge
    (discreteEdge (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)))
  have h := isEquivalence_dmodPullback_of_discreteEdge hf TrivSqZeroExt.fst_surjective fun x hx =>
    ⟨2, by
      rw [pow_two]
      have hx' : x.fst = 0 := hx
      exact TrivSqZeroExt.ext (by simp [hx']) (by simp [hx'])⟩
  refine ⟨f, hf, h.1, h.2.2, fun h' => ?_⟩
  have h₁ := isIso_of_isEquivalence_underlyingPullback hf h'
  have h₂ := ((ConcreteCategory.isIso_iff_bijective _).1 h₁).1
  have h₃ : (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) = 0 := h₂ rfl
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h₃ : (1 : k) = 0)

end DerivedGeometry.Prestack

end
