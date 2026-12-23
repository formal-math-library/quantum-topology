import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFibre
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartIndexedModules
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointRings
import Canon.Lemmas.InfinityCat.SectionsPrism

/-!
# A system that is the homology of a sheaf along a diagram

When the section of a sheaf along a diagram of dg points has the homology in degree zero of a
system, the modules of the system are those of the homology of the sheaf at the points of the
diagram, linearly over the rings of the points and naturally along the diagram.

## Main results

* `DerivedGeometry.Prestack.exists_systemEquiv`: the identifications.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open InfinityCat.MappingFamily (family toBase toFamily)
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry

/-- Following a map by an equality does not change its map of algebras. -/
theorem RingModule.comp_eqToHom_ring_heq {k : Type u} [CommRing k] {U V W : RingModule k}
    (f : U ⟶ V) (h : V = W) (z : U.ring) : (f ≫ eqToHom h).ring.hom z ≍ f.ring.hom z := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {I : Type (u + 1)} [SmallCategory I] {j : nerve I ⟶ (dgPoints Y : SSet.{u + 1})}
  {r : I ⥤ CommAlgCat.{u} k} (D : DiagramRings (j ≫ dgPoints.algebra Y) r)

omit [SmallCategory I] in
/-- An identification of a ring with the homology of the algebra of a dg point that is read by
components is read by the ring of the point. -/
theorem hom_heq_pointRingEquiv_symm {V : (DGAlgebra k) _⦋0⦌}
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hV : V = (dgPoints.algebra Y).app _ w)
    {R : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k (algebraOf V).1.zeroHomology)
    (he : ∀ (c : R) (c' : (NerveEdge.obj ((animatedAlgebras.piZero k).app (op ⦋0⦌)
        ((toAnimated k).app (op ⦋0⦌) V)) : CommAlgCat.{u} k)),
      c ≍ c' → e.hom.hom c = componentsEquiv V c') (x : R)
    (y : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w)) (hxy : x ≍ y) :
    e.hom.hom x ≍ (dgPoints.pointRingEquiv w).symm y := by
  subst hV
  have hz := componentsEquiv_symm_heq w ((dgPoints.pointRingEquiv w).symm y)
  rw [(dgPoints.pointRingEquiv w).apply_symm_apply y] at hz
  refine heq_of_eq ((he x ((componentsEquiv ((dgPoints.algebra Y).app _ w)).symm
    ((dgPoints.pointRingEquiv w).symm y)) (hxy.trans hz.symm)).trans ?_)
  exact (componentsEquiv ((dgPoints.algebra Y).app _ w)).apply_symm_apply
    ((dgPoints.pointRingEquiv w).symm y)

omit [SmallCategory I] in
/-- The identification of rings of a sheaf at a dg point is that of the ring of the point. -/
theorem pointRingHom_sheafPointRingIso_heq (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (y : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w)) :
    TuplePoints.pointRingHom (π := animatedAlgebras.piZero k) (q := Y.proj) (dgPoints.point Y)
        (sheafPointHomology F) (sheafPointRingIso F) w y ≍
      (dgPoints.pointRingEquiv w).symm y := by
  unfold TuplePoints.pointRingHom
  rw [sheafPointRingIso_hom_app]
  exact sheafPointRing_hom_heq F w y

/-- **The modules of a system are the homology of the sheaf along the diagram.** -/
theorem exists_systemEquiv (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hD : ∀ (a : I) (c : r.obj a)
      (c' : (NerveEdge.obj ((animatedAlgebras.piZero k).app (op ⦋0⦌) ((toAnimated k).app (op ⦋0⦌)
        ((j ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm a)))) : CommAlgCat.{u} k)),
      c ≍ c' → (D.iso a).hom.hom c = componentsEquiv _ c')
    (s : nerve I ⟶ (family (singleModulesProj k) (j ≫ dgPoints.algebra Y) : SSet.{u + 1}))
    (hs : s ≫ toFamily (singleModulesProj k) (j ≫ dgPoints.algebra Y) = j ≫ sheafSingle F)
    (M : BaseChangeSystem r)
    (i : ∀ a, M.sectionFunctor.obj a ≅ D.homologyObj (s.app _ (indexVertex a)))
    (hbase : ∀ a, ∃ h : a = DiagramRings.index (j ≫ dgPoints.algebra Y) (s.app _ (indexVertex a)),
      (i a).hom.base = eqToHom h)
    (hθ : ∀ {a b : I} (θ : a ⟶ b), M.sectionFunctor.map θ ≫ (i b).hom =
      (i a).hom ≫ D.homologyHom ((nerve.edgeMk θ).map s)) :
    ∃ σ : ∀ a, M.obj a ≃+
        ((sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)))).module,
      (∀ a (x : r.obj a) (y : pointRing (animatedAlgebras.piZero k) Y.proj
          ((dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)))), x ≍ y → ∀ m,
        σ a (x • m) =
          TuplePoints.pointRingHom (π := animatedAlgebras.piZero k) (q := Y.proj) (dgPoints.point Y)
            (sheafPointHomology F) (sheafPointRingIso F)
            (j.app (op ⦋0⦌) (nerveEquiv.symm a)) y • σ a m) ∧
      ∀ {a b : I} (θ : a ⟶ b) (m : M.obj a), σ b (M.map θ m) =
        ((sheafPointHomology F).map (homMk ((nerve.edgeMk θ).map j).toTruncated)).map (σ a m) := by
  let T := toFamily (singleModulesProj k) (j ≫ dgPoints.algebra Y)
  have hpair : ∀ a, SemifreePair.ofVertex (T.app _ (s.app _ (indexVertex a))) =
      sheafPair F (j.app (op ⦋0⦌) (nerveEquiv.symm a)) := fun a =>
    congrArg SemifreePair.ofVertex
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (indexVertex a))
  let c : ∀ a, (SemifreePair.ofVertex (T.app _ (s.app _ (indexVertex a)))).ringHomology ⟶
      (sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a))) := fun a =>
    eqToHom (congrArg SemifreePair.ringHomology (hpair a))
  -- the map of an arrow of pairs commutes with the identifications
  have hc : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.ringHomologyMap
      (SemifreePair.edgeMap (((nerve.edgeMk θ).map s).map T)) ≫ c b =
        c a ≫ (sheafPointHomology F).map (homMk ((nerve.edgeMk θ).map j).toTruncated) := by
    intro a b θ
    have h := SemifreePair.arrowMk_ringHomologyMap (n := 0) (SemifreePair.arrowMk_edgeMap
      (((nerve.edgeMk θ).map s).map T) (sheafEdge F ((nerve.edgeMk θ).map j))
      ((SemifreePair.edge_edgeMap _).trans (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌))
          (nerve.edgeMk θ).edge)).symm))
    rw [sheafPointHomology_map_homMk]
    have key : ∀ {U V U' V' : RingModule k} {f : U ⟶ V} {g : U' ⟶ V'} (hU : U = U') (hV : V = V'),
        Arrow.mk f = Arrow.mk g → f ≫ eqToHom hV = eqToHom hU ≫ g := by
      rintro U V _ _ f g rfl rfl e
      rw [Arrow.mk_injective _ _ e, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact key _ _ h
  let f : ∀ a, M.obj a ≃+
      ((sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)))).module := fun a =>
    (IndexedModule.addEquivOfIso (i a)).trans
      { toFun := (c a).map
        invFun := (eqToHom (congrArg SemifreePair.ringHomology (hpair a)).symm :
          (sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a))) ⟶ _).map
        left_inv := fun m => congrArg (fun q :
            (SemifreePair.ofVertex (T.app _ (s.app _ (indexVertex a)))).ringHomology ⟶
              (SemifreePair.ofVertex (T.app _ (s.app _ (indexVertex a)))).ringHomology => q.map m)
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))
        right_inv := fun m => congrArg (fun q :
            (sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a))) ⟶
              (sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a))) => q.map m)
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))
        map_add' := map_add _ }
  refine ⟨f, fun a x y hxy m => ?_, fun {a b} θ m => ?_⟩
  · refine (((i a).hom.map ≫ c a).map_smul x m).trans ?_
    refine congrArg (fun z : ((sheafPointHomology F).obj
      (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)))).ring => z • f a m) (eq_of_heq ?_)
    have hV : (j ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm a) =
        (dgPoints.algebra Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) :=
      NatTrans.comp_app_apply j (dgPoints.algebra Y) (op ⦋0⦌) (nerveEquiv.symm a)
    have hy := hom_heq_pointRingEquiv_symm (w := j.app (op ⦋0⦌) (nerveEquiv.symm a)) hV (D.iso a)
      (hD a) x y hxy
    have hρ := pointRingHom_sheafPointRingIso_heq F (j.app (op ⦋0⦌) (nerveEquiv.symm a)) y
    refine HEq.trans ?_ (hy.trans hρ.symm)
    refine (RingModule.comp_eqToHom_ring_heq (i a).hom.map
      (congrArg SemifreePair.ringHomology (hpair a)) x).trans ?_
    obtain ⟨h, hb⟩ := hbase a
    rw [IndexedModule.map_ring_eq, hb]
    have key : ∀ {b : I} (h : a = b) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (hR : R = algebraOf ((j ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm b))),
        (𝟙 (r.obj a) ≫ r.map (eqToHom h) ≫ (D.isoAt hR).hom).hom x ≍ (D.iso a).hom.hom x := by
      rintro _ rfl R rfl
      simp [DiagramRings.isoAt]
      rfl
    exact key h (DiagramRings.alg_ofVertex_toFamily _)
  · exact congrArg (fun q : (M.sectionFunctor.obj a).value ⟶
        (sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm b))) => q.map m)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c b)
        (congrArg IndexedModule.Hom.map (hθ θ))).trans ((Category.assoc _ _ _).trans
          ((congrArg ((i a).hom.map ≫ ·) (hc θ)).trans (Category.assoc _ _ _).symm))))

end Prestack

end DerivedGeometry
