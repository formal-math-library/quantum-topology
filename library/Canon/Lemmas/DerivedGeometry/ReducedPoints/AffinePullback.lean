/-
Pullback of quasi-coherent sheaves between affine prestacks.
-/
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarEndomorphisms
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SpecComponents
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Pullback of quasi-coherent sheaves sees the components

The endomorphisms of a semifree algebra, as a module over itself, are its homology in degree zero.
So base change of modules is an equivalence only along maps that are bijective there, and pullback
of quasi-coherent sheaves between affine prestacks only along maps of animated algebras that are
bijective on `π₀`.

## Main results

* `DerivedGeometry.bijective_zeroHomologyMap_of_isEquivalence`: base change of modules.
* `DerivedGeometry.Prestack.isIso_piZero_of_isEquivalence_underlyingPullback`: pullback.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CommDGAlgCat

noncomputable section

/-- A map of labels is bijective when both sides label endomorphisms and a fully faithful functor
relates them. -/
theorem CategoryTheory.Functor.bijective_of_endomorphisms {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) [G.Full] [G.Faithful] {X : C} {Y : D} (e : Y ≅ G.obj X) {M N : Type*}
    {s : M → (X ⟶ X)} {t : N → ∀ Z : D, Z ⟶ Z} (hs : Function.Bijective s)
    (ht : Function.Bijective fun n => t n Y) (he : ∀ n, t n Y ≫ e.hom = e.hom ≫ t n (G.obj X))
    {f : M → N} (hf : ∀ m, G.map (s m) = t (f m) (G.obj X)) : Function.Bijective f := by
  have hX : Function.Bijective fun n => t n (G.obj X) := by
    have h : (fun n => t n (G.obj X)) = e.conj ∘ fun n => t n Y := funext fun n => by
      simp [Iso.conj_apply, he]
    rw [h]
    exact e.conj.bijective.comp ht
  refine (Function.Bijective.of_comp_iff' hX _).1 ?_
  rw [show (fun n => t n (G.obj X)) ∘ f = G.map ∘ s from funext fun m => (hf m).symm]
  exact (Functor.FullyFaithful.map_bijective (.ofFullyFaithful G) X X).comp hs

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Base change of modules is an equivalence only if it is bijective on `H₀`.** -/
theorem bijective_zeroHomologyMap_of_isEquivalence {φ : R.1 ⟶ S.1}
    (h : InfinityCat.IsEquivalence (moduleCategoryBaseChange φ)) :
    Function.Bijective (zeroHomologyMap φ) := by
  have : (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map h
  exact (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.bijective_of_endomorphisms
    (unitShiftZeroIso ≪≫ moduleBaseChangeUnitShiftIso φ 0 ≪≫
      (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.mapIso unitShiftZeroIso.symm)
    (t := scalarEnd) bijective_scalarEnd_unitObject bijective_scalarEnd_unitObject
    (fun t => (scalarEnd_naturality t _).symm) fun t => map_baseChange_scalarEnd φ t _

/-- A map of semifree algebras that is bijective on `H₀` is so on `π₀` of the animated algebras. -/
theorem isIso_piZero_algebraEdge {φ : R.1 ⟶ S.1} (h : Function.Bijective (zeroHomologyMap φ)) :
    IsIso (nerve.homEquiv (((algebraEdge φ).map (toAnimated k)).map
      (animatedAlgebras.piZero k))) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let eR : R.1.zeroHomology ≃ _ := (zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).toEquiv
  let eS : S.1.zeroHomology ≃ _ := (zeroHomologyEquiv (algebraVertex S) (0 : Fin 1)).toEquiv
  refine (Function.Bijective.of_comp_iff _ eR.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun c => ?_)).mpr (eS.bijective.comp h)
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective c
  exact animatedAlgebras.homEquiv_piZeroClass_algebraEdge φ a

namespace Prestack

variable {A B : (animatedAlgebras k) _⦋0⦌}

omit [CommRing k] [Algebra ℚ k] in
/-- Isomorphisms of elements keep invertible maps. -/
theorem isIso_elementHom_of_hom {C : Type (u + 1)} [Category.{u} C] {R : C}
    {a b : (coyoneda.obj (op R)).Elements} {g : a ⟶ b} (ha : IsIso (elementHom a)) (hg : IsIso g) :
    IsIso (elementHom b) := by
  have : IsIso g.val := inferInstanceAs (IsIso ((CategoryOfElements.π _).map g))
  have h : elementHom a ≫ g.val = elementHom b := g.property
  rw [← h]
  infer_instance

omit [Algebra ℚ k] in
/-- At a strongly initial point the map on components is invertible. -/
theorem isIso_elementHom_of_isStronglyInitial {p : (Spec A).points _⦋0⦌}
    (hp : IsStronglyInitial p) :
    IsIso (elementHom (nerveEquiv ((pointComponents A).app _ p))) := by
  have := animatedAlgebras.quasicategory k
  have hA : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  obtain ⟨g⟩ := hA.nonempty_edge p
  have hg := (isInvertibleEdge_iff_isIso_homEquiv (g.map (pointComponents A))).1
    ((hA.isInvertibleEdge hp g).map (pointComponents A))
  have h : IsIso (elementHom (nerveEquiv ((pointComponents A).app _ (Spec.identityPoint A)))) := by
    rw [pointComponents_identityPoint]
    exact inferInstanceAs (IsIso (𝟙 (nerveEquiv ((animatedAlgebras.piZero k).app _ A))))
  exact isIso_elementHom_of_hom h hg

/-- Pullback along a map of prestacks with strongly initial dg points is base change of modules, up
to equivalences. -/
theorem exists_isEquivalence_baseChange {X Y : Prestack k} {f : X ⟶ Y}
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (hy : IsStronglyInitial y)
    (h : InfinityCat.IsEquivalence (underlyingPullback f)) :
    ∃ (η : SSet.Edge y ((dgPointsMap f).app _ x)) (R S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : R.1 ⟶ S.1), (dgPoints.algebra Y).app _ η.edge = (algebraEdge φ).edge ∧
        InfinityCat.IsEquivalence (moduleCategoryBaseChange φ) := by
  obtain ⟨η⟩ := hy.nonempty_edge ((dgPointsMap f).app _ x)
  obtain ⟨R, S, φ, hφ⟩ := exists_eq_algebraEdge ((dgPoints.algebra Y).app _ η.edge)
  have hyR : (dgPoints.algebra Y).app _ y = algebraVertex R :=
    (η.map (dgPoints.algebra Y)).src_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 1) hφ).trans (algebraEdge φ).src_eq)
  have hyS : (dgPoints.algebra Y).app _ ((dgPointsMap f).app _ x) = algebraVertex S :=
    (η.map (dgPoints.algebra Y)).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) hφ).trans (algebraEdge φ).tgt_eq)
  have hxS : (dgPoints.algebra X).app _ x = algebraVertex S :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra f) (op ⦋0⦌)) x).symm.trans
      hyS
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have h₂ := underlyingPullback_comp_pointValue f hxS rfl hyS
  exact ⟨η, R, S, φ, hφ, (isEquivalence_pointValue hq hyR hy).of_comp_left
    ((h₂ ▸ h.comp (isEquivalence_pointValue hq hxS hx)).of_areNaturallyEquivalent
      (areNaturallyEquivalent_pointValue φ hyR hyS η hφ))⟩

omit [Algebra ℚ k] in
/-- The map on components is invertible when it is between the algebras of initial points. -/
theorem isIso_piZero_of_edge {e : SSet.Edge A B} {f : Spec B ⟶ Spec A}
    (hf : IsMapOfAlgebraEdge e f) {p : (Spec A).points _⦋0⦌} {q : (Spec B).points _⦋0⦌}
    (hp : IsStronglyInitial p) (hq : IsStronglyInitial q)
    (g : SSet.Edge p ((Hom.points f).app _ q))
    (h : IsIso (nerve.homEquiv ((g.map (Spec A).proj).map (animatedAlgebras.piZero k)))) :
    IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) := by
  have hp' := isIso_elementHom_of_isStronglyInitial hp
  have hq' := isIso_elementHom_of_isStronglyInitial hq
  have h₆ := isIso_elementHom_of_edge (g.map (pointComponents A))
    (isIso_homEquiv_of_edge_eq (e := (g.map (Spec A).proj).map (animatedAlgebras.piZero k))
      (π_pointComponents A g.edge).symm h)
  have h₇ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (points_comp_pointComponents hf) (op ⦋0⦌)) q
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₇
  rw [h₇] at h₆
  have h₈ : IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k)) ≫
    elementHom (nerveEquiv ((pointComponents B).app _ q))) := h₆
  exact IsIso.of_isIso_comp_right _ (elementHom (nerveEquiv ((pointComponents B).app _ q)))

/-- **Pullback of quasi-coherent sheaves between affine prestacks is an equivalence only along maps
of animated algebras that are isomorphisms on components.** -/
theorem isIso_piZero_of_isEquivalence_underlyingPullback {e : SSet.Edge A B} {f : Spec B ⟶ Spec A}
    (hf : IsMapOfAlgebraEdge e f) (h : InfinityCat.IsEquivalence (underlyingPullback f)) :
    IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) := by
  have := animatedAlgebras.quasicategory k
  have hE (Y : Prestack k) := SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y
  obtain ⟨y, hy⟩ := (exists_isStronglyInitial_iff_of_isEquivalence (hE (Spec A))).2
    ⟨_, HomInitial.isStronglyInitial_identity A⟩
  obtain ⟨x, hx⟩ := (exists_isStronglyInitial_iff_of_isEquivalence (hE (Spec B))).2
    ⟨_, HomInitial.isStronglyInitial_identity B⟩
  obtain ⟨η, R, S, φ, hφ, h₄⟩ := exists_isEquivalence_baseChange hx hy h
  refine isIso_piZero_of_edge hf ((hE (Spec A)).isStronglyInitial_app hy)
    ((hE (Spec B)).isStronglyInitial_app hx) (η.map ((dgPoints (Spec A)).ι ≫ fst _ _))
    (isIso_homEquiv_of_edge_eq (congrArg ((animatedAlgebras.piZero k).app _) ?_)
      (isIso_piZero_algebraEdge (bijective_zeroHomologyMap_of_isEquivalence h₄)))
  exact (congrArg ((toAnimated k).app _) hφ).symm.trans η.edge.2.symm

end Prestack

end DerivedGeometry

end
