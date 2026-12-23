import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.PairForms
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueBaseChange

/-!
# Canonical sheaves by the homology of their values

The homology of a quasi-coherent sheaf at the dg points is a functor.  A sheaf on a smooth scheme
of dimension `d` is the canonical sheaf in degree `n` when at affine opens this functor vanishes in
the other degrees and in degree `n` is naturally the module of `d`-forms.

## Main results

* `DerivedGeometry.Prestack.hasCanonicalHomology_iff`: this criterion.
* `DerivedGeometry.Prestack.IsCanonicalSheafInDegree.of_iso`: isomorphic sheaves are canonical
  together.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {d : ℕ} {n : ℤ}

namespace SemifreePair

/-- An identification of the homology at level zero with top forms gives one of the homology. -/
def pairForms {X : SemifreePair k} {i : Fin 1}
    (θ : ((X.tuple.level (op ⦋0⦌)).obj i).homology n
      ≃ₗ[(X.tuple.level (op ⦋0⦌)).alg.zeroHomology]
        canonicalModule k (X.tuple.level (op ⦋0⦌)).alg.zeroHomology d) :
    X.module.toDGModule.homology n ≃ₗ[X.alg.1.zeroHomology]
      canonicalModule k X.alg.1.zeroHomology d :=
  LinearEquiv.ofBijective
    { toFun := fun c => canonicalModuleMap (levelRingEquiv X).symm.toAlgHom d
        (θ (levelHomologyMap X i n c))
      map_add' := fun c c' => by rw [map_add, map_add, map_add]
      map_smul' := fun r c => by
        rw [LinearMap.map_smulₛₗ, map_smul, LinearMap.map_smulₛₗ]
        exact congrArg (· • canonicalModuleMap (levelRingEquiv X).symm.toAlgHom d
          (θ (levelHomologyMap X i n c))) ((levelRingEquiv X).symm_apply_apply r) }
    ((bijective_canonicalModuleMap (levelRingEquiv X).symm).comp
      (θ.bijective.comp (bijective_levelHomologyMap X i n)))

/-- Identifications natural at level zero are natural. -/
theorem pairForms_natural {X Y : SemifreePair k} (f : X ⟶ Y)
    (G : X.tuple.level (op ⦋0⦌) ⟶ Y.tuple.level (op ⦋0⦌))
    (hG : G = tupleExtension (tupleHom f) (op ⦋0⦌)) (i : Fin 1)
    {θ : ((X.tuple.level (op ⦋0⦌)).obj i).homology n
      ≃ₗ[(X.tuple.level (op ⦋0⦌)).alg.zeroHomology]
        canonicalModule k (X.tuple.level (op ⦋0⦌)).alg.zeroHomology d}
    {θ' : ((Y.tuple.level (op ⦋0⦌)).obj i).homology n
      ≃ₗ[(Y.tuple.level (op ⦋0⦌)).alg.zeroHomology]
        canonicalModule k (Y.tuple.level (op ⦋0⦌)).alg.zeroHomology d}
    (h : G.indexHom i = some i → ∀ (x : ((X.tuple.level (op ⦋0⦌)).obj i).cycles n)
      (x' : ((Y.tuple.level (op ⦋0⦌)).obj i).cycles n),
      (G.maps i).single i n x.1 x.2.1 = x'.1 → θ' (QuotientAddGroup.mk x') =
        canonicalModuleMap (CommDGAlgCat.zeroHomologyMap G.algHom) d (θ (QuotientAddGroup.mk x)))
    (c : X.module.toDGModule.homology n) :
    pairForms θ' (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n c) =
      canonicalModuleMap (CommDGAlgCat.zeroHomologyMap (algMap f)) d (pairForms θ c) := by
  subst hG
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  have h₁ := h (by rw [tupleExtension_indexHom]; rfl)
    (DGModule.cyclesMapAlong ((constIncl X.alg.1).app (op ⦋0⦌))
      (DGModule.toBaseChangeHom ((constIncl X.alg.1).app (op ⦋0⦌)).hom X.module) n u)
    (DGModule.cyclesMapAlong ((constIncl Y.alg.1).app (op ⦋0⦌))
      (DGModule.toBaseChangeHom ((constIncl Y.alg.1).app (op ⦋0⦌)).hom Y.module) n
      (DGModule.cyclesMapAlong (algMap f) (DGModuleOver.Hom.map f) n u))
    (single_tupleExtension_zero f u.2.1 i)
  show canonicalModuleMap (levelRingEquiv Y).symm.toAlgHom d (θ' _) =
    canonicalModuleMap _ d (canonicalModuleMap (levelRingEquiv X).symm.toAlgHom d (θ _))
  refine (congrArg _ h₁).trans ?_
  rw [← canonicalModuleMap_comp, ← canonicalModuleMap_comp]
  refine congrArg (fun g => canonicalModuleMap g d _) (AlgHom.ext fun z => ?_)
  obtain ⟨z, rfl⟩ := (levelRingEquiv X).surjective z
  refine (congrArg (levelRingEquiv Y).symm
    (zeroHomologyMap_tupleExtension_levelRingEquiv f z)).trans ?_
  exact ((levelRingEquiv Y).symm_apply_apply _).trans
    (congrArg _ ((levelRingEquiv X).symm_apply_apply z).symm)

/-- Identifications at level zero of the homology of a family of pairs with top forms give
identifications for the pairs, natural where those are. -/
theorem exists_pairForms {ι : Type*} (v : ι → (moduleFamily k) _⦋0⦌) (V : ι → SemifreePair k)
    (hv : ∀ i, (toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (V i)) = v i) (P : ι → Prop)
    (θ : ∀ i, P i → (levelZeroTuple (v i)).FormIsos d n) :
    (∃ θ' : ∀ i, P i → (V i).module.toDGModule.homology n ≃ₗ[(V i).alg.1.zeroHomology]
        canonicalModule k (V i).alg.1.zeroHomology d,
      ∀ i j hi hj (E : SSet.Edge (v i) (v j)) (f : V i ⟶ V j), edge f = E.edge →
        ModuleTuple.Hom.IsCompatible (levelZeroMap E) (θ i hi) (θ j hj) →
        ∀ c, θ' j hj (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n c) =
          canonicalModuleMap (CommDGAlgCat.zeroHomologyMap (algMap f)) d (θ' i hi c)) ∧
      ∀ (i : ι) (m : ℤ), (∀ a, ((levelZeroTuple (v i)).obj a).HomologyVanishes m) →
        Subsingleton ((V i).module.toDGModule.homology m) := by
  obtain rfl : v = fun i => (toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (V i)) :=
    funext fun i => (hv i).symm
  refine ⟨⟨fun i hi => pairForms (i := (0 : Fin 1)) (θ i hi (0 : Fin 1)),
    fun i j hi hj E f hf h c => pairForms_natural f (levelZeroMap E)
      (levelZeroMap_eq_tupleExtension E hf) (0 : Fin 1) (h (0 : Fin 1) (0 : Fin 1)) c⟩,
    fun i m h => ?_⟩
  have : Subsingleton ((((V i).tuple.level (op ⦋0⦌)).obj (0 : Fin 1)).homology m) :=
    (DGModule.homologyVanishes_iff_subsingleton m).1 (h (0 : Fin 1))
  exact (bijective_levelHomologyMap (V i) (0 : Fin 1) m).1.subsingleton

end SemifreePair

/-- An identification of a module with top forms, carried along an isomorphism. -/
def RingModule.formsOfIso {M N : RingModule k} (j : M ≅ N)
    (θ : M.module ≃ₗ[M.ring] canonicalModule k M.ring d) :
    N.module ≃ₗ[N.ring] canonicalModule k N.ring d :=
  LinearEquiv.ofBijective
    { toFun := fun c => canonicalModuleMap j.hom.ring.hom d (θ (j.inv.map c))
      map_add' := fun c c' => by rw [map_add, map_add, map_add]
      map_smul' := fun r c => by
        rw [j.inv.map_smul, map_smul, LinearMap.map_smulₛₗ]
        exact congrArg (· • canonicalModuleMap j.hom.ring.hom d (θ (j.inv.map c)))
          (congrArg (fun f : N ⟶ N => f.ring.hom r) j.inv_hom_id) }
    (by
      have h₁ : Function.Bijective j.inv.map := Function.bijective_iff_has_inverse.2
        ⟨j.hom.map, fun c => congrArg (fun f : N ⟶ N => f.map c) j.inv_hom_id,
          fun c => congrArg (fun f : M ⟶ M => f.map c) j.hom_inv_id⟩
      have h₂ : Function.Bijective (canonicalModuleMap (d := d) j.hom.ring.hom) :=
        bijective_canonicalModuleMap (AlgEquiv.ofAlgHom j.hom.ring.hom j.inv.ring.hom
          (AlgHom.ext fun r => congrArg (fun f : N ⟶ N => f.ring.hom r) j.inv_hom_id)
          (AlgHom.ext fun r => congrArg (fun f : M ⟶ M => f.ring.hom r) j.hom_inv_id))
      exact h₂.comp (θ.bijective.comp h₁))

/-- Carrying identifications along isomorphisms keeps them natural. -/
theorem RingModule.formsOfIso_natural {M N M' N' : RingModule k} (j : M ≅ N) (j' : M' ≅ N')
    {f : M ⟶ M'} {g : N ⟶ N'} (h : j.hom ≫ g = f ≫ j'.hom)
    {θ : M.module ≃ₗ[M.ring] canonicalModule k M.ring d}
    {θ' : M'.module ≃ₗ[M'.ring] canonicalModule k M'.ring d}
    (hθ : ∀ c, θ' (f.map c) = canonicalModuleMap f.ring.hom d (θ c)) (c : N.module) :
    formsOfIso j' θ' (g.map c) = canonicalModuleMap g.ring.hom d (formsOfIso j θ c) := by
  have h' : g ≫ j'.inv = j.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  show canonicalModuleMap j'.hom.ring.hom d (θ' (j'.inv.map (g.map c))) =
    canonicalModuleMap g.ring.hom d (canonicalModuleMap j.hom.ring.hom d (θ (j.inv.map c)))
  rw [show j'.inv.map (g.map c) = f.map (j.inv.map c) from
      congrArg (fun f : N ⟶ M' => f.map c) h', hθ]
  have hcomp : ∀ {A B C : RingModule k} (f : A ⟶ B) (g : B ⟶ C) (ω : canonicalModule k A.ring d),
      canonicalModuleMap (f ≫ g).ring.hom d ω =
        canonicalModuleMap g.ring.hom d (canonicalModuleMap f.ring.hom d ω) := fun f g ω =>
    canonicalModuleMap_comp f.ring.hom g.ring.hom ω
  rw [← hcomp, ← hcomp, h]

namespace Prestack

open SSet.Truncated (HomotopyCategory)

variable [Algebra ℚ k] {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The homology of degree `n` of a sheaf at a dg point, with its ring. -/
abbrev sheafHomologyAt (n : ℤ) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : RingModule k :=
  (sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)

/-- The map on the homology of a sheaf of a map of dg points. -/
abbrev restrictHomology (n : ℤ) {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y') :
    sheafHomologyAt F n y ⟶ sheafHomologyAt F n y' :=
  (sheafHomologyIn n Y).map (Prod.mkHom
    (HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
      e.toTruncated)
    (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F)))

/-- The pair of the value of a sheaf at a dg point. -/
abbrev pairAt (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : SemifreePair k :=
  SemifreePair.ofVertex ((qcohSingle Y).app _ (y, F))

theorem toFamily_pairAt (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (SemifreePair.toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (pairAt F y)) =
      (sheafSection F).app _ y := by
  refine (congrArg Subtype.val (SemifreePair.toSingle_ofVertex _)).trans ?_
  show (qcohFamily Y).app _ (y, F) = (sectionMap Y F).app _ y
  rw [sectionMap_eq_qcohFamily]
  exact congrArg (fun G => (qcohFamily Y).app (op ⦋0⦌) (y, G)) (const_app_zero F y).symm

/-- Along a map of dg points the value of a sheaf changes by a map of pairs. -/
theorem exists_pairMap {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y') :
    ∃ f : pairAt F y ⟶ pairAt F y', SemifreePair.edge f = (e.map (sheafSection F)).edge ∧
      ∀ n, restrictHomology F n e = SemifreePair.ringHomologyMapIn n f := by
  let t : SSet.Edge ((qcohSingle Y).app _ (y, F)) ((qcohSingle Y).app _ (y', F)) :=
    SSet.Edge.mk ((qcohSingle Y).app _ (e.edge, (SSet.Edge.id F).edge))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext e.src_eq (SSet.Edge.id F).src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext e.tgt_eq (SSet.Edge.id F).tgt_eq)))
  have hid : (HomotopyCategory.homMk (SSet.Edge.id F).toTruncated :
      HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F ⟶
        HomotopyCategory.mk F) = 𝟙 _ :=
    HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F
  refine ⟨SemifreePair.edgeMap t, (SemifreePair.edge_edgeMap t).trans ?_, fun n => ?_⟩
  · exact (congrArg (fun g => g.app (op ⦋1⦌) (e.edge, (SSet.Edge.id F).edge))
      (qcohSingle_ι Y)).trans (qcohFamily_edge F e)
  · rw [restrictHomology, ← hid]
    exact sheafHomology_map_homMk (n := n) Y e (SSet.Edge.id F) t rfl

variable {F} {P : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)}

/-- **Canonical homology by the homology functor**, on any set of dg points. -/
theorem hasCanonicalHomology_iff :
    HasCanonicalHomology (sheafSection F) P d n ↔
      (∀ y ∈ P, ∀ m ≠ n, Subsingleton (sheafHomologyAt F m y).module) ∧
      ∃ θ : ∀ y ∈ P, (sheafHomologyAt F n y).module ≃ₗ[(sheafHomologyAt F n y).ring]
          canonicalModule k (sheafHomologyAt F n y).ring d,
        ∀ y y' hy hy' (e : SSet.Edge y y') c, θ y' hy' ((restrictHomology F n e).map c) =
          canonicalModuleMap (restrictHomology F n e).ring.hom d (θ y hy c) := by
  constructor
  · rintro ⟨θ, hvan, hnat⟩
    obtain ⟨⟨θ', hθ'⟩, hvan'⟩ := SemifreePair.exists_pairForms
      (fun y => (sheafSection F).app (op ⦋0⦌) y) (pairAt F) (toFamily_pairAt F) (· ∈ P) θ
    refine ⟨fun y hy m hm => hvan' y m fun a => hvan y hy a m hm, θ', fun y y' hy hy' e c => ?_⟩
    obtain ⟨f, hf, hf'⟩ := exists_pairMap F e
    rw [hf' n]
    exact hθ' y y' hy hy' (e.map (sheafSection F)) f hf (hnat y y' hy hy' e) c
  · rintro ⟨hvan, θ, hnat⟩
    obtain ⟨L', hL', hbij, hvan', -⟩ := SemifreePair.exists_levelForms
      (fun y => (sheafSection F).app (op ⦋0⦌) y) (pairAt F) (toFamily_pairAt F) (· ∈ P)
      fun y hy => (θ y hy).symm.toLinearMap
    refine ⟨fun y hy a => (LinearEquiv.ofBijective (L' y hy a)
      (hbij y hy a (θ y hy).symm.bijective)).symm, fun y hy a m hm => hvan' y m (hvan y hy m hm) a,
      fun y y' hy hy' e a b hab x x' hxx' => ?_⟩
    obtain ⟨f, hf, hf'⟩ := exists_pairMap F e
    rw [LinearEquiv.symm_apply_eq]
    refine (hL' y y' hy hy' (e.map (sheafSection F)) f hf (fun ω => ?_) a b hab x x' hxx' _
      (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (L' y hy a) _) _)).symm
    obtain ⟨c, rfl⟩ := (θ y hy).surjective ω
    have h := hnat y y' hy hy' e c
    rw [hf' n] at h
    exact ((congrArg (θ y' hy').symm h.symm).trans ((θ y' hy').symm_apply_apply _)).trans
      (congrArg _ ((θ y hy).symm_apply_apply c).symm)

variable {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- Isomorphic sheaves have canonical homology together. -/
theorem hasCanonicalHomology_of_iso (hF : HasCanonicalHomology (sheafSection F) P d n)
    (j : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F ≅
      HomotopyCategory.mk G) : HasCanonicalHomology (sheafSection G) P d n := by
  obtain ⟨hvan, θ, hnat⟩ := hasCanonicalHomology_iff.1 hF
  let J : ∀ (m : ℤ) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      sheafHomologyAt F m y ≅ sheafHomologyAt G m y := fun m y =>
    (sheafHomologyIn m Y).mapIso (Iso.prod (Iso.refl _) j)
  refine hasCanonicalHomology_iff.2 ⟨fun y hy m hm => ?_,
    fun y hy => RingModule.formsOfIso (J n y) (θ y hy), fun y y' hy hy' e c => ?_⟩
  · have := hvan y hy m hm
    exact Function.Injective.subsingleton (f := (J m y).inv.map)
      (Function.LeftInverse.injective (g := (J m y).hom.map) fun c =>
        congrArg (fun f : sheafHomologyAt G m y ⟶ _ => f.map c) (J m y).inv_hom_id)
  · have hsq : (J n y).hom ≫ restrictHomology G n e = restrictHomology F n e ≫ (J n y').hom := by
      refine ((sheafHomologyIn n Y).map_comp _ _).symm.trans
        (Eq.trans (congrArg _ ?_) ((sheafHomologyIn n Y).map_comp _ _))
      exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact RingModule.formsOfIso_natural (J n y) (J n y') hsq (hnat y y' hy hy' e) c

/-- A sheaf isomorphic to a canonical sheaf is one. -/
theorem IsCanonicalSheafInDegree.of_iso (hF : IsCanonicalSheafInDegree Y d n F)
    (j : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F ≅
      HomotopyCategory.mk G) : IsCanonicalSheafInDegree Y d n G :=
  ⟨hF.1, hasCanonicalHomology_of_iso hF.2 j⟩

end Prestack

end DerivedGeometry

end
