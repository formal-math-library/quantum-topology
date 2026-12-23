import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackOfHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartDescentPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamily
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartRestriction
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartRootPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSheafSystem
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleDiagram
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts

/-!
# The heart of sheaves on a stack is the category of descent data along an atlas

For a smooth atlas of a prestack, given flat descent of modules, the sheaves whose pullback to
the atlas is connective and coconnective are equivalent to the descent data of modules over the
degree zero rings of the atlas, by homology in degree zero at the members.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1.5.

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalence_heart`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MappingFamily (family toBase toFamily)

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An automorphism of a labelled tuple is the identity. -/
theorem LabelledTuple.hom_eq_id {ι : Type (u + 1)} {a : LabelledTuple.{u} ι} (e : a ≅ a) :
    e.hom = 𝟙 a := by
  let o : Fin (a.len + 1) ≃o Fin (a.len + 1) :=
    { toFun := e.hom.toOrderHom
      invFun := e.inv.toOrderHom
      left_inv := fun p => DFunLike.congr_fun (congrArg (fun g => g.toOrderHom) e.hom_inv_id) p
      right_inv := fun p => DFunLike.congr_fun (congrArg (fun g => g.toOrderHom) e.inv_hom_id) p
      map_rel_iff' := fun {p q} => ⟨fun h => by
        have h' := e.inv.toOrderHom.monotone h
        have l : ∀ r, e.inv.toOrderHom (e.hom.toOrderHom r) = r := fun r =>
          DFunLike.congr_fun (congrArg (fun g => g.toOrderHom) e.hom_inv_id) r
        change e.inv.toOrderHom (e.hom.toOrderHom p) ≤ e.inv.toOrderHom (e.hom.toOrderHom q) at h'
        rwa [l, l] at h', fun h => e.hom.toOrderHom.monotone h⟩ }
  exact LabelledTuple.hom_ext fun p => DFunLike.congr_fun (Subsingleton.elim o (OrderIso.refl _)) p

namespace SemifreePair

/-- Isomorphic single modules have vanishing homology in the same degrees. -/
theorem homologyVanishes_iff_of_vertexIso {x y : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    (h : (singleModules k : SSet.{u + 1}).VertexIso x y) (n : ℤ) :
    (ofVertex x).module.toDGModule.HomologyVanishes n ↔
      (ofVertex y).module.toDGModule.HomologyVanishes n := by
  obtain ⟨m⟩ := h
  let i : (ofVertex x).ringHomologyIn n ≅ (ofVertex y).ringHomologyIn n :=
    (singleHomologyIn k n).mapIso m
  let e : (ofVertex x).module.toDGModule.homology n ≃
      (ofVertex y).module.toDGModule.homology n :=
    ⟨i.hom.map, i.inv.map,
      fun c => congrArg (fun f : (ofVertex x).ringHomologyIn n ⟶ _ => f.map c) i.hom_inv_id,
      fun c => congrArg (fun f : (ofVertex y).ringHomologyIn n ⟶ _ => f.map c) i.inv_hom_id⟩
  rw [DGModule.homologyVanishes_iff_subsingleton, DGModule.homologyVanishes_iff_subsingleton]
  exact e.subsingleton_congr

end SemifreePair

/-- Being discrete passes to isomorphic values of sections. -/
theorem isDiscreteModule_of_vertexIso {I : Type (u + 1)} [SmallCategory I]
    {g : nerve I ⟶ DGAlgebra k}
    {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌}
    (h : (family (singleModulesProj k) g : SSet.{u + 1}).VertexIso x y)
    (hx : IsDiscreteModule x) : IsDiscreteModule y := fun n hn =>
  (SemifreePair.homologyVanishes_iff_of_vertexIso
    (nonempty_hoIso_map (toFamily (singleModulesProj k) g) h) n).1 (hx n hn)

namespace Prestack

variable {Y : Prestack k} {ι : Type (u + 1)} [Small.{u} ι] {v : ι → Y.points _⦋0⦌}

omit [Small.{u} ι] in
/-- The descent datum of a system that is the homology of a sheaf along the diagram of initial
tuples is the homology in degree zero of its pullback. -/
theorem isDegreeZeroPullback_descentDatum (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hv : IsSmoothAtlas Y v) {P : TuplePoints (animatedAlgebras.piZero k) Y.proj v}
    (hini : ∀ a, IsStronglyInitial (TuplePoints.tupleVertex a (P.leg a)))
    (j : nerve (LabelledTuple.{u} ι) ⟶ (dgPoints Y : SSet.{u + 1}))
    (hpt : ∀ a, (dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) = P.base a)
    (hedge : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
      ∃ e : SSet.Edge (TuplePoints.tupleVertex a (P.leg a))
          (TuplePoints.tupleVertex a (tupleComap θ (P.leg b))),
        (TuplePoints.partImage v a).app _ e.edge =
          (dgPoints.point Y).app _ (j.app (op ⦋1⦌) (nerve.edgeMk θ).edge))
    (hmap : ∀ (a : LabelledTuple.{u} ι) {z : Y.points _⦋0⦌}
      (X : ∀ p, PointOver v (a.label p) z)
      (e : SSet.Edge (TuplePoints.tupleVertex a (P.leg a)) (TuplePoints.tupleVertex a X)),
      P.ringMap a X ≍
        pointMap (animatedAlgebras.piZero k) Y.proj (e.map (TuplePoints.partImage v a)))
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ atlasConnective Y v)
    (M : BaseChangeSystem P.rings)
    (σ : ∀ a, M.obj a ≃+
      ((sheafPointHomology F).obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)))).module)
    (hσ : ∀ a (x : P.rings.obj a) (y : pointRing (animatedAlgebras.piZero k) Y.proj
        ((dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)))), x ≍ y → ∀ m,
      σ a (x • m) =
        TuplePoints.pointRingHom (π := animatedAlgebras.piZero k) (q := Y.proj) (dgPoints.point Y)
          (sheafPointHomology F) (sheafPointRingIso F)
          (j.app (op ⦋0⦌) (nerveEquiv.symm a)) y • σ a m)
    (hσθ : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) (m : M.obj a), σ b (M.map θ m) =
      ((sheafPointHomology F).map
        (Truncated.HomotopyCategory.homMk ((nerve.edgeMk θ).map j).toTruncated)).map (σ a m)) :
    IsDegreeZeroPullback Y v F (P.toDescent.obj M) := by
  have := quasicategory_dgPoints Y
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  have hbc : ∀ {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge w w'),
      (RingModule.Hom.semilinear ((sheafPointHomology F).map
        (Truncated.HomotopyCategory.homMk E.toTruncated))).IsSemilinearBaseChange := fun E => by
    rw [sheafPointHomology_map_homMk]
    exact isSemilinearBaseChange_sheafEdge F E
      (connective_valueTuple_of_mem_atlasConnective hT hv hF _)
  obtain ⟨φ, hφ, hφn⟩ := P.exists_pullbackEquiv (dgPoints.point Y) (sheafPointHomology F)
    (sheafPointRingIso F) M hini j hpt (fun a _ X e => hmap a X e) hedge hbc σ hσ hσθ
  exact isDegreeZeroPullback_of_pointEquiv φ hφ hφn

omit [Algebra ℚ k] in
/-- An isomorphism of modules indexed by tuples is the identity on the tuples. -/
private theorem base_hom_eq_eqToHom {ι : Type (u + 1)}
    {r : LabelledTuple.{u} ι ⥤ CommAlgCat.{u} k} {x y : IndexedModule r} (i : x ≅ y)
    (h : x.base = y.base) : i.hom.base = eqToHom h :=
  ((comp_eqToHom_iff h.symm i.hom.base (𝟙 x.base)).1 (LabelledTuple.hom_eq_id
    ((IndexedModule.proj r).mapIso i ≪≫ eqToIso h.symm))).trans (Category.id_comp _)

/-- **The heart is the category of descent data.**  Given flat descent of modules and that dg
algebras model animated algebras, the sheaves with connective and coconnective pullback to a
smooth atlas are equivalent to descent data of modules along it, each going to the homology in
degree zero of its pullback. -/
theorem exists_isEquivalence_heart (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (hv : IsSmoothAtlas Y v) :
    ∃ e : (InfinityCat.fullSubcomplex (QCoh Y : SSet.{u + 1})
          (atlasConnective Y v ∩ atlasCoconnective Y v) : SSet.{u + 1}) ⟶
        nerve (ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v),
      InfinityCat.IsEquivalence e ∧
      ∀ F, IsDegreeZeroPullback Y v F.1 (nerveEquiv (e.app (op ⦋0⦌) F)) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨j, P, D, hR, hpt, hsm, hini, hedge, hrings, hmap, hd⟩ := exists_heartDiagram hT hflat hv
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_isEquivalence_familySections Y j hd
  obtain ⟨K, hK, hKv⟩ := hR.exists_isEquivalence_baseChangeSystem D
  have := P.isEquivalence_toDescent
  let p := toBase (singleModulesProj k) (j ≫ dgPoints.algebra Y)
  let g₁ := fst (nerve (LabelledTuple.{u} ι)) (Δ[0] : SSet.{u + 1}) ≫
    nerveMap (𝟭 (LabelledTuple.{u} ι))
  let S : Set ((coCartesianSections p g₁ : SSet.{u + 1}) _⦋0⦌) :=
    {s | ∀ a : LabelledTuple.{u} ι, a.len = 0 →
      IsDiscreteModule ((coCartesianSectionsEval p g₁ (indexVertex a)).app _ s)}
  -- the section of a sheaf, on pairs
  have hs : ∀ F, InfinityCat.sectionMap (Φ.app (op ⦋0⦌) F) ≫
      toFamily (singleModulesProj k) (j ≫ dgPoints.algebra Y) = j ≫ sheafSingle F := fun F => by
    rw [← cancel_mono (singleModules k).ι, Category.assoc, hΦv, Category.assoc, sheafSingle,
      SSet.Subcomplex.lift_ι]
  have key : ∀ {A B C D : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ D} {g' : D ⟶ C},
      f ≫ g = f' ≫ g' → ∀ x : A _⦋0⦌, g.app _ (f.app _ x) = g'.app _ (f'.app _ x) :=
    fun e x => ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x
  have htup : ∀ a F, valueTuple Y F (j.app _ (indexVertex a)) =
      (SemifreePair.ofVertex ((toFamily (singleModulesProj k) _).app _
        ((coCartesianSectionsEval p g₁ (indexVertex a)).app _ (Φ.app _ F)))).tuple := fun a F => by
    rw [← sectionMap_app_zero, key (hs F), tuple_sheafPair]
  have hroot : ∀ i, Nonempty (hoObj (j.app _ (indexVertex (LabelledTuple.vertex.{u} i))).1.1 ≅
      hoObj (v i)) := fun i => by
    obtain ⟨m⟩ := P.nonempty_iso_vertex i (hini _)
    exact ⟨eqToIso (congrArg hoObj (hpt (LabelledTuple.vertex.{u} i))) ≪≫ m⟩
  have hPS : ∀ F, F ∈ atlasConnective Y v ∩ atlasCoconnective Y v ↔ Φ.app _ F ∈ S := fun F => by
    refine ⟨fun hF a _ n hn => ?_, fun hF => ?_⟩
    · have hw : IsSmoothPoint Y ((dgPoints.point Y).app _ (j.app _ (indexVertex a))) :=
        Eq.mpr (congrArg (IsSmoothPoint Y) (hpt a)) (hsm a)
      have h₁ := Eq.mp (congrArg (F ∈ ·) (atlasConnective_eq hT hv)) hF.1
      have h₂ := Eq.mp (congrArg (F ∈ ·) (atlasCoconnective_eq hT hv)) hF.2
      have hn' : ∀ b, ((valueTuple Y F (j.app _ (indexVertex a))).obj
          b).toDGModule.HomologyVanishes n :=
        fun b => (lt_or_gt_of_ne hn).elim (h₁ _ hw b n) (h₂ _ hw b n)
      rw [htup a F] at hn'
      exact hn' 0
    · have h : ∀ i, ∀ b, ∀ n : ℤ, n ≠ 0 → ((valueTuple Y F
          (j.app _ (indexVertex (LabelledTuple.vertex.{u} i)))).obj
            b).toDGModule.HomologyVanishes n := fun i => by
        rw [htup]
        exact fun _ n hn => hF _ rfl n hn
      exact ⟨fun i => ⟨_, hroot i, fun b n hn => h i b n hn.ne⟩,
        fun i => ⟨_, hroot i, fun b n hn => h i b n hn.ne'⟩⟩
  obtain ⟨Φ', hΦ', hΦ'e⟩ := exists_isEquivalence_restrict_of_iff hΦ hPS fun s s' h hs a ha =>
    isDiscreteModule_of_vertexIso
      (nonempty_hoIso_map (coCartesianSectionsEval p g₁ (indexVertex a)) h) (hs a ha)
  refine ⟨Φ' ≫ K ≫ nerveMap P.toDescent, hΦ'e.comp (hK.comp
    (CoherentNerve.isEquivalence_nerveMap P.toDescent.asEquivalence)), fun F => ?_⟩
  obtain ⟨iso, hiso⟩ := hKv (Φ'.app _ F)
  let M := nerveEquiv (K.app (op ⦋0⦌) (Φ'.app _ F))
  have hF : (Φ'.app _ F).1 = Φ.app _ F.1 := key hΦ' F
  let s := InfinityCat.sectionMap (Φ'.app _ F).1
  have hs' : s ≫ toFamily (singleModulesProj k) (j ≫ dgPoints.algebra Y) = j ≫ sheafSingle F.1 :=
    (congrArg (fun x => InfinityCat.sectionMap x ≫
      toFamily (singleModulesProj k) (j ≫ dgPoints.algebra Y)) hF).trans (hs F.1)
  have hbase : ∀ a, ∃ h : a = DiagramRings.index (j ≫ dgPoints.algebra Y)
      (s.app _ (indexVertex a)), (iso a).hom.base = eqToHom h := fun a => by
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionMap_comp (M := nerveMap (𝟭 _)) rfl (Φ'.app _ F).1) (op ⦋0⦌)) (indexVertex a)
    exact ⟨(congrArg nerveEquiv hb).symm, base_hom_eq_eqToHom (iso a) _⟩
  obtain ⟨σ, hσ, hσθ⟩ := exists_systemEquiv D F.1 hrings s hs' M iso hbase hiso
  exact isDegreeZeroPullback_descentDatum hT hv
    (fun a => (hini a).elim fun x hx => hx.2 ▸ hx.1) j hpt hedge hmap
    ((vertex_mem_fullSubcomplex_iff _).1 F.2).1 M σ hσ hσθ

end Prestack

end DerivedGeometry
