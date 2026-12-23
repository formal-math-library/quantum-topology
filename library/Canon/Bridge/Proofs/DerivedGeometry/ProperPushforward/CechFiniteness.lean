import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechScheme
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechSystem
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ChartPoints
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.SystemFinite
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# The Čech cohomology of a coherent sheaf along a proper map is finite

Homology in degree zero of a coherent sheaf at the initial points of the intersections of an
affine cover is a system of finite modules over the rings of an affine cover of a scheme proper
over `H₀` at the base, with base changes between them, so its ordered complex has finite
cohomology (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.finite_homology_complex_system`: the finiteness.
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped AlgebraicGeometry

noncomputable section

namespace CategoryTheory.FinsetComplex

variable {κ : Type w} {C : Type u} [Category.{v} C] (F : {s : Finset κ // s.Nonempty} ⥤ C)
  {E : C} (ε : (Functor.const _).obj E ⟶ F)

/-- The maps of the extended system between nonempty subsets are those of the functor. -/
theorem augmentedSystem_map_hom {s t : {s : Finset κ // s.Nonempty}} (h : s.1 ⊆ t.1) :
    (augmentedSystem F ε).map (homOfLE h) ≫ (augmentedObjIso F E t).hom =
      (augmentedObjIso F E s).hom ≫ F.map (homOfLE (show s ≤ t from h)) := by
  refine (congrArg (· ≫ _) (augmentedMap_of_nonempty F ε s t h)).trans ?_
  simp

/-- The maps of the extended system out of the empty subset are the augmentation. -/
theorem augmentedSystem_map_empty_hom (t : {s : Finset κ // s.Nonempty}) :
    (augmentedSystem F ε).map (homOfLE (Finset.empty_subset t.1)) ≫
        (augmentedObjIso F E t).hom =
      (augmentedObjIsoEmpty F E ∅ Finset.not_nonempty_empty).hom ≫ ε.app t := by
  refine (congrArg (· ≫ _)
    (augmentedMap_of_empty F ε Finset.not_nonempty_empty t (Finset.empty_subset t.1))).trans ?_
  simp

end CategoryTheory.FinsetComplex

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The ring of homology of a sheaf in degree zero at a dg point, as `H₀` of its algebra. -/
private def pointRingEquiv (v : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) :
    ((sheafHomologyIn 0 X).obj (HomotopyCategory.mk v, M)).ring ≃+*
      (algebraOf ((dgPoints.algebra X).app _ v)).1.zeroHomology :=
  (sheafRingEquiv 0 (algebraVertex_algebraOf _).symm M).trans (CommDGAlgCat.zeroClassEquiv _).symm

omit [CharZero k] in
/-- A map of algebras acts on `H₀` in both forms alike. -/
private theorem zeroClassEquiv_symm_homologyZeroMap {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B)
    (r : A.homologyZero) :
    (CommDGAlgCat.zeroClassEquiv B).symm (CommDGAlgCat.homologyZeroMap φ r) =
      CommDGAlgCat.zeroHomologyMap φ ((CommDGAlgCat.zeroClassEquiv A).symm r) := by
  obtain ⟨r, rfl⟩ := (CommDGAlgCat.zeroClassEquiv A).surjective r
  rw [← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]

namespace CoverPoints

variable {f : X ⟶ Y} {κ : Type w} {P : κ → Set (X.points _⦋0⦌)} (D : CoverPoints f P)
  (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)
  (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)

/-- The component at a nonempty set is homology at its point. -/
private def ringSystemIso (s : {s : Finset κ // s.Nonempty}) :
    ((D.ringSystem G ε 0).obj M).obj s.1 ≅
      (sheafHomologyIn 0 X).obj (HomotopyCategory.mk (D.point s).1, M) :=
  (FinsetComplex.augmentedObjIso (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X))
    (G ⋙ (Functor.curry.obj (sheafHomologyIn 0 Y)).obj (HomotopyCategory.mk D.base.1)) s).app M

private theorem ringSystemIso_map {s t : {s : Finset κ // s.Nonempty}} (h : s.1 ⊆ t.1) :
    ((D.ringSystem G ε 0).obj M).map (homOfLE h) ≫ (D.ringSystemIso G ε M t).hom =
      (D.ringSystemIso G ε M s).hom ≫
        (sheafHomologyIn 0 X).map (Prod.mkHom (D.arrow (s := s) (t := t) h) (𝟙 M)) :=
  congrArg (fun η => NatTrans.app η M) (FinsetComplex.augmentedSystem_map_hom
    (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X)) (D.augmentation G ε 0) h)

private theorem ringSystemIso_map_empty (s : {s : Finset κ // s.Nonempty}) :
    ((D.ringSystem G ε 0).obj M).map (homOfLE (Finset.empty_subset s.1)) ≫
        (D.ringSystemIso G ε M s).hom =
      eqToHom (D.ringSystem_obj_empty G ε M 0) ≫
        (counitHomologyIn f G ε 0 (D.structureArrow s)).app M := by
  refine (congrArg (fun η => NatTrans.app η M) (FinsetComplex.augmentedSystem_map_empty_hom
    (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X)) (D.augmentation G ε 0) s)).trans ?_
  simp only [FinsetComplex.augmentedObjIsoEmpty, NatTrans.comp_app]
  rfl

include hR in
/-- `H₀` at the base acts at a point through the map of algebras under the arrow from the base. -/
private theorem pointRingEquiv_structureMap (s : {s : Finset κ // s.Nonempty})
    (c : SSet.Edge D.base.1 ((dgPointsMap f).app _ (D.point s).1))
    (hc : HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
      c.toTruncated = D.structureArrow s)
    (φ : R.1 ⟶ (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)).1)
    (hφ : (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge) (a : R.1.zeroHomology) :
    pointRingEquiv (D.point s).1 M
        ((D.ringSystemIso G ε M s).hom.ring.hom ((D.structureMap G ε hR M s.1).hom a)) =
      CommDGAlgCat.zeroHomologyMap φ a := by
  have h₁ : (D.ringSystemIso G ε M s).hom.ring.hom ((D.structureMap G ε hR M s.1).hom a) =
      ((counitHomologyIn f G ε 0 (D.structureArrow s)).app M).ring.hom
        ((eqToHom (sheafHomologyIn_ring 0 hR (G.obj M)).symm).hom a) := by
    have h := congrArg (fun m => eqToHom (D.ring_empty G ε hR M).symm ≫ m)
      (congrArg RingModule.ringFunctor.map (D.ringSystemIso_map_empty G ε M s))
    simp only [RingModule.ringFunctor_map] at h
    exact congrArg (fun m => m.hom a) h
  rw [h₁, ← hc]
  have hS' : (dgPoints.algebra Y).app _ ((dgPointsMap f).app _ (D.point s).1) =
      algebraVertex (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)) :=
    (congrArg (fun g => g.app (op ⦋0⦌) (D.point s).1) (dgPointsMap_algebra f)).trans
      (algebraVertex_algebraOf _).symm
  refine (congrArg (CommDGAlgCat.zeroClassEquiv
      (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)).1).symm.toEquiv
    (sheafRingEquiv_counitHomologyIn 0 f G ε c φ hR (algebraVertex_algebraOf _).symm hS' hφ M
      _)).trans ?_
  have h₂ : sheafRingEquiv 0 hR (G.obj M)
      ((eqToHom (sheafHomologyIn_ring 0 hR (G.obj M)).symm).hom a) =
        CommDGAlgCat.zeroClassEquiv R.1 a :=
    congrArg (CommDGAlgCat.zeroClassEquiv R.1) (congrArg (fun m => m.hom a)
      ((eqToHom_trans (sheafHomologyIn_ring 0 hR (G.obj M)).symm
        (sheafHomologyIn_ring 0 hR (G.obj M))).trans (eqToHom_refl _ rfl)))
  refine (zeroClassEquiv_symm_homologyZeroMap φ _).trans (congrArg _ ?_)
  exact (congrArg (CommDGAlgCat.zeroClassEquiv R.1).symm.toEquiv h₂).trans
    ((CommDGAlgCat.zeroClassEquiv R.1).symm_apply_apply a)

end CoverPoints

/-- **Finiteness of the Čech cohomology of a coherent sheaf along a proper map.** -/
theorem finite_homology_complex_system (f : X ⟶ Y)
    (hY : IsSchemeAlmostFiniteType Y) (hf : IsProperMap f.hom)
    {κ : Type} [Fintype κ] [LinearOrder κ] {P : κ → Set (X.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i)
    (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)
    (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
    (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
    {F : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ coherentObjects X) (q : ℕ) :
    Module.Finite R.1.zeroHomology
      ((FinsetComplex.complex ((D.system G ε hR).obj (HomotopyCategory.mk F))).homology q) := by
  classical
  have hT := isEquivalence_toAnimated k
  obtain ⟨T, hDR, hDP, z, hz, d, hd⟩ := D
  obtain rfl : T = {v | v.1.1 ∈ Q} := hD
  let D : CoverPoints f P := ⟨_, hDR, hDP, z, hz, d, hd⟩
  have hPo : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) := fun i => (hP i).1
  let M := HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})) F
  -- the ring at the base
  have : IsNoetherianRing R.1.zeroHomology := by
    have h := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hY.isAlmostFiniteType z.1
      (isAffineOpenPoint_of_isStronglyInitial_dgPoint hT hQ hz)
    rw [hR] at h
    exact h
  obtain ⟨W, g, U, χ, hg, hU, haff, hres, hbase⟩ := exists_cechScheme f hf hP hcov D hQ rfl hR
  -- the modules on the intersections
  let N (s : {s : Finset κ // s.Nonempty}) : RingModule k :=
    (sheafHomologyIn 0 X).obj (HomotopyCategory.mk (D.point s).1, M)
  let ρ (s : {s : Finset κ // s.Nonempty}) : (N s).ring ≃+* Γ(W, s.1.inf U) :=
    (pointRingEquiv (D.point s).1 M).trans (χ s)
  let P' (s : {s : Finset κ // s.Nonempty}) : ModuleCat.{u} Γ(W, s.1.inf U) :=
    (ModuleCat.restrictScalars (ρ s).symm.toRingHom).obj (N s).module
  have hρ (s : {s : Finset κ // s.Nonempty}) (r : (N s).ring) (x : (N s).module) :
      (r • x : (N s).module) = (ρ s r • (show P' s from x) : P' s) :=
    (congrArg (· • x) ((ρ s).symm_apply_apply r).symm : _)
  refine AlgebraicGeometry.Scheme.Modules.finite_homology_complex_of_isBaseChangeMap g hU haff
    ((D.system G ε hR).obj M) P' (fun s => ?_)
    (fun s =>
      { toFun := (D.ringSystemIso G ε M s).hom.map
        invFun := (D.ringSystemIso G ε M s).inv.map
        left_inv := fun x => congrArg (fun m => m.map x) (D.ringSystemIso G ε M s).hom_inv_id
        right_inv := fun x => congrArg (fun m => m.map x) (D.ringSystemIso G ε M s).inv_hom_id
        map_add' := map_add (D.ringSystemIso G ε M s).hom.map })
    (fun s a x => ?_) (fun s t h => ?_) q
  · have := finite_sheafHomology_of_mem_coherentObjects
      (isAffineOpenPoint_of_isStronglyInitial_coverSet hT f hPo hQ (hd s)) hF 0
    let σ : (N s).ring →+* Γ(W, s.1.inf U) := (ρ s).toRingHom
    have : RingHomSurjective σ := ⟨(ρ s).surjective⟩
    let ι : (N s).module →ₛₗ[σ] P' s :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := hρ s }
    exact Module.Finite.of_surjective ι Function.surjective_id
  · refine ((D.ringSystemIso G ε M s).hom.map_smul _ _).trans ?_
    refine (hρ s _ _).trans (congrArg (· • _) ?_)
    let c := ((D.isInitial_base.nonempty_edge ⟨(dgPointsMap f).app _ (D.point s).1,
      (vertex_mem_fullSubcomplex_iff _).2 ((vertex_mem_fullSubcomplex_iff _).1 (D.point s).2).2⟩
        ).some.map (InfinityCat.fullSubcomplex _ _).ι)
    have hS' : (dgPoints.algebra Y).app _ ((dgPointsMap f).app _ (D.point s).1) =
        algebraVertex (algebraOf ((dgPoints.algebra X).app _ (D.point s).1)) :=
      (congrArg (fun g => g.app (op ⦋0⦌) (D.point s).1) (dgPointsMap_algebra f)).trans
        (algebraVertex_algebraOf _).symm
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra Y)).ofEq hR hS')
    rw [hbase s c φ hφ.symm a]
    exact congrArg (χ s) (D.pointRingEquiv_structureMap G ε hR M s c rfl φ hφ.symm a)
  · refine ⟨((sheafHomologyIn 0 X).map (Prod.mkHom (D.arrow (s := s) (t := t) h) (𝟙 M))).map,
      ?_, fun x => congrArg (fun m => m.map x) (D.ringSystemIso_map G ε M h)⟩
    let e := ((D.isInitial_point s).nonempty_edge ⟨(D.point t).1,
      (vertex_mem_fullSubcomplex_iff _).2 (D.mem_coverSet (s := s) (t := t) h)⟩).some.map
        (InfinityCat.fullSubcomplex _ _).ι
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra X)).ofEq
      (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
    have hbc := isBaseChangeMap_sheafHomology_map
      (P := coverOpen f P Q s.1) (Q := coverOpen f P Q t.1)
      (isZariskiOpen_coverOpen f hPo hQ s.1) (isZariskiOpen_coverOpen f hPo hQ t.1)
      (v := D.point s) (hd s) (w := D.point t) (hd t) e F 0
    refine hbc.of_addEquiv (ρ s) (ρ t) (fun r => ?_) (AddEquiv.refl _) (AddEquiv.refl _)
      (hρ s) (hρ t) fun _ => rfl
    show W.presheaf.map _ (χ s (pointRingEquiv (D.point s).1 M r)) = _
    rw [hres s t h e φ hφ.symm]
    refine congrArg (χ t) ?_
    refine ((congrArg (CommDGAlgCat.zeroClassEquiv
        (algebraOf ((dgPoints.algebra X).app _ (D.point t).1)).1).symm.toEquiv
      (sheafRingEquiv_map 0 (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm
        e φ hφ.symm (𝟙 M) r)).trans (zeroClassEquiv_symm_homologyZeroMap φ _)).symm

end DerivedGeometry.Prestack

end
