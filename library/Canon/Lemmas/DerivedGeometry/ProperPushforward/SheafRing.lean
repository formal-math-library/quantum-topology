import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueHomology
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The ring of the homology of a sheaf at a point

At a dg point over a semifree algebra `R` the homology of any sheaf, in any degree, is a module
over `H₀(R)`, and maps of points over a map of algebras and maps of sheaves act on these rings by
the map of the algebras.  The comparison of the homology of the structure sheaf with that of `R` is
linear over this identification.

## Main definitions and results

* `DerivedGeometry.Prestack.sheafRingEquiv`: the identification, with `sheafRingEquiv_map`;
* `DerivedGeometry.Prestack.sheafRingEquiv_counitHomologyIn`: transfers to a point above;
* `DerivedGeometry.Prestack.structureHomology_smul`: the linearity;
* `CategoryTheory.Functor.map_comp_pairTransfer`: the transfer after a map of sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A'] {B : Type u₃}
  [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] {D : Type u₅} [Category.{v₅} D]
  {S : A × B ⥤ D} {S' : A' × B' ⥤ D} {f : A' ⥤ A} {P : B ⥤ B'}
  (h : f.prod (𝟭 B) ⋙ S = (𝟭 A').prod P ⋙ S') {G : B' ⥤ B} (ε : G ⋙ P ⟶ 𝟭 B')

/-- A map to a value of `G` followed by the transfer is the transfer of its transpose. -/
theorem map_comp_pairTransfer {z : A} {x : A'} (c : z ⟶ f.obj x) {N : B} {M : B'}
    (u : N ⟶ G.obj M) :
    S.map (Prod.mkHom (𝟙 z) u) ≫ (pairTransfer h ε c).app M =
      S.map (Prod.mkHom c (𝟙 N)) ≫ eqToHom (Functor.congr_obj h (x, N)) ≫
        S'.map (Prod.mkHom (𝟙 x) (P.map u ≫ ε.app M)) := by
  have hP := Functor.congr_hom h (Prod.mkHom (𝟙 x) u)
  simp only [Functor.comp_map, Functor.prod_map, Functor.map_id, Functor.id_map] at hP
  have h₁ : (Prod.mkHom (𝟙 z) u : (z, N) ⟶ (z, G.obj M)) ≫ Prod.mkHom c (𝟙 (G.obj M)) =
      Prod.mkHom c (𝟙 N) ≫ Prod.mkHom (𝟙 _) u := by
    ext <;> simp
  have h₂ : (Prod.mkHom (𝟙 x) (P.map u) : (x, P.obj N) ⟶ _) ≫ Prod.mkHom (𝟙 x) (ε.app M) =
      Prod.mkHom (𝟙 x) (P.map u ≫ ε.app M) := by
    ext <;> simp
  simp only [pairTransfer]
  refine (Functor.map_comp_assoc S _ _ _).symm.trans
    ((congrArg (fun t => S.map t ≫ _) h₁).trans ((Functor.map_comp_assoc S _ _ _).trans ?_))
  erw [hP]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← Functor.map_comp, h₂]
  rfl

/-- Maps composing to the transpose of an identification, followed by the transfer. -/
theorem map_comp_map_comp_pairTransfer {z : A} {x : A'} (c : z ⟶ f.obj x) {N N' : B} {M : B'}
    (p : N ⟶ N') (q : N' ⟶ G.obj M) (e : P.obj N = M)
    (hpq : P.map (p ≫ q) ≫ ε.app M = eqToHom e) :
    S.map (Prod.mkHom (𝟙 z) p) ≫ S.map (Prod.mkHom (𝟙 z) q) ≫ (pairTransfer h ε c).app M =
      S.map (Prod.mkHom c (𝟙 N)) ≫ eqToHom ((Functor.congr_obj h (x, N)).trans
        (congrArg (fun O => S'.obj (x, O)) e)) := by
  have h₁ : (Prod.mkHom (𝟙 z) p : (z, N) ⟶ (z, N')) ≫ Prod.mkHom (𝟙 z) q =
      Prod.mkHom (𝟙 z) (p ≫ q) := by
    ext <;> simp
  exact (Functor.map_comp_assoc S _ _ _).symm.trans
    ((congrArg (fun t => S.map t ≫ _) h₁).trans (map_pairTransfer_of_adjunct h ε c (p ≫ q) e hpq))

/-- A map of values followed by the transfer is natural in the arrow. -/
theorem map_comp_pairTransfer_comm {z z' : A} {x x' : A'} {c : z ⟶ f.obj x} {c' : z' ⟶ f.obj x'}
    {b : z ⟶ z'} {a : x ⟶ x'} (hc : b ≫ c' = c ≫ f.map a) {N : B} {M : B'}
    (q : N ⟶ G.obj M) :
    S.map (Prod.mkHom b (𝟙 N)) ≫ S.map (Prod.mkHom (𝟙 z') q) ≫ (pairTransfer h ε c').app M =
      (S.map (Prod.mkHom (𝟙 z) q) ≫ (pairTransfer h ε c).app M) ≫
        S'.map (Prod.mkHom a (𝟙 M)) := by
  have h₁ : (Prod.mkHom b (𝟙 N) : (z, N) ⟶ (z', N)) ≫ Prod.mkHom (𝟙 z') q =
      Prod.mkHom (𝟙 z) q ≫ Prod.mkHom b (𝟙 (G.obj M)) := by
    ext <;> simp
  exact (Functor.map_comp_assoc S _ _ _).symm.trans
    ((congrArg (fun t => S.map t ≫ _) h₁).trans ((Functor.map_comp_assoc S _ _ _).trans
      ((congrArg (_ ≫ ·) (pairTransfer_comm h ε hc M)).trans (Category.assoc _ _ _).symm)))

end CategoryTheory.Functor

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace RingModule

/-- The ring map of an identification is an identification. -/
theorem ring_eqToHom {M N : RingModule k} (h : M = N) :
    (eqToHom h : M ⟶ N).ring = eqToHom (congrArg RingModule.ring h) := by
  subst h
  rfl

/-- Composites of maps bijective on modules are so. -/
theorem bijective_map_comp {M N O : RingModule k} {g : M ⟶ N} {g' : N ⟶ O}
    (hg : Function.Bijective g.map) (hg' : Function.Bijective g'.map) :
    Function.Bijective (g ≫ g').map :=
  hg'.comp hg

end RingModule

namespace SemifreePair

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreePair k}

/-- The ring of the homology of a pair over `R`, as `H₀(R)`. -/
def zeroRingEquiv (h : CommAlgCat.of k P.alg.1.zeroHomology = CommAlgCat.of k R.1.zeroHomology) :
    P.alg.1.zeroHomology ≃+* R.1.homologyZero :=
  (CommAlgCat.algEquivOfIso (eqToIso h)).toRingEquiv.trans (CommDGAlgCat.zeroClassEquiv R.1)

/-- A map of pairs over a map of algebras acts on the rings by that map. -/
theorem zeroRingEquiv_zeroHomologyMap (hP : P.alg = R) (hQ : Q.alg = S) (g : P ⟶ Q)
    (φ : R.1 ⟶ S.1) (h : (algebraEdge (algMap g)).edge = (algebraEdge φ).edge)
    (hP' : CommAlgCat.of k P.alg.1.zeroHomology = CommAlgCat.of k R.1.zeroHomology)
    (hQ' : CommAlgCat.of k Q.alg.1.zeroHomology = CommAlgCat.of k S.1.zeroHomology)
    (a : P.alg.1.zeroHomology) :
    zeroRingEquiv hQ' (CommDGAlgCat.zeroHomologyMap (algMap g) a) =
      CommDGAlgCat.homologyZeroMap φ (zeroRingEquiv hP' a) := by
  obtain ⟨A, M⟩ := P
  obtain ⟨B, N⟩ := Q
  change A = R at hP
  subst hP
  change B = S at hQ
  subst hQ
  have h' : algMap g = φ := by
    rw [← simplexMap_algebraEdge (algMap g), ← simplexMap_algebraEdge φ]
    congr 1
  subst h'
  exact CommDGAlgCat.zeroClassEquiv_zeroHomologyMap (algMap g) a

set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison of the homology of the algebra and itself is linear. -/
theorem unitClassEquiv_smul (n : ℤ) (h : P = unitPair R)
    (h' : CommAlgCat.of k P.alg.1.zeroHomology = CommAlgCat.of k R.1.zeroHomology)
    (a : P.alg.1.zeroHomology) (m : (P.ringHomologyIn n).module) :
    unitClassEquiv n h (a • m) = zeroRingEquiv h' a • unitClassEquiv n h m := by
  subst h
  exact (congrArg (CommDGAlgCat.selfClass R.1 n)
    ((DGModule.homologyMapDegree (SemifreeModule.unitCoefficient R.1) n).map_smul a m)).trans
      (CommDGAlgCat.selfClass_smul n a _)

/-- Identified pairs have the same comparison with the algebra. -/
theorem unitClassEquiv_eqToHom (n : ℤ) {X Y : RingModule k}
    (hX : X = P.ringHomologyIn n) (hY : Y = Q.ringHomologyIn n) (hPQ : P = Q)
    (hP : P = unitPair R) (hQ : Q = unitPair R) (h : X = Y) (m : X.module) :
    unitClassEquiv n hQ ((eqToHom hY).map ((eqToHom h).map m)) =
      unitClassEquiv n hP ((eqToHom hX).map m) := by
  subst hPQ hX hY
  rfl

end SemifreePair

namespace Prestack

variable [Algebra ℚ k] {Y W Z : Prestack k} {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The pair of the value of a sheaf at a point has the algebra of the point. -/
theorem alg_ofVertex_qcohSingle (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (SemifreePair.ofVertex ((qcohSingle Y).app _ (y, F))).alg = R :=
  SemifreePair.alg_ofVertex (((congrArg (fun g => g.app (op ⦋0⦌) (y, F))
    (qcohSingle_algebra Y))).trans hR)

/-- The ring of the homology of a sheaf at a point, in any degree, is `H₀` of the algebra. -/
theorem sheafHomologyIn_ring (n : ℤ) (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (F : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory) :
    ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, F)).ring =
      CommAlgCat.of k R.1.zeroHomology := by
  obtain ⟨F, rfl⟩ := HomotopyCategory.mk_surjective F
  exact congrArg (fun A : {R : CommDGAlgCat.{u} k // IsSemifree R} =>
    CommAlgCat.of k A.1.zeroHomology) (alg_ofVertex_qcohSingle hR F)

/-- **The ring of the homology of a sheaf at a point over `R`**, as `H₀(R)`. -/
def sheafRingEquiv (n : ℤ) (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (F : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory) :
    ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, F)).ring ≃+* R.1.homologyZero :=
  (CommAlgCat.algEquivOfIso (eqToIso (sheafHomologyIn_ring n hR F))).toRingEquiv.trans
    (CommDGAlgCat.zeroClassEquiv R.1)

/-- The identifications agree under equalities of the homology modules. -/
theorem sheafRingEquiv_eqToHom (n : ℤ) {W : Prestack k} {w : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hR' : (dgPoints.algebra W).app _ w = algebraVertex R)
    {F : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    {F' : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (h : (sheafHomologyIn n Y).obj (HomotopyCategory.mk y, F) =
      (sheafHomologyIn n W).obj (HomotopyCategory.mk w, F')) (a) :
    sheafRingEquiv n hR' F' ((eqToHom h).ring.hom a) = sheafRingEquiv n hR F a := by
  refine congrArg (CommDGAlgCat.zeroClassEquiv R.1) ?_
  change ((eqToHom h).ring ≫ eqToHom (sheafHomologyIn_ring n hR' F')).hom a = _
  rw [RingModule.ring_eqToHom, eqToHom_trans]
  rfl

/-- **Maps of points and of sheaves act on the rings by the map of algebras.** -/
theorem sheafRingEquiv_map (n : ℤ) (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hS : (dgPoints.algebra Y).app _ y' = algebraVertex S) (c : SSet.Edge y y') (φ : R.1 ⟶ S.1)
    (hc : (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge)
    {F F' : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory} (u' : F ⟶ F') (a) :
    sheafRingEquiv n hS F' (((sheafHomologyIn n Y).map
        (Prod.mkHom (HomotopyCategory.homMk c.toTruncated) u')).ring.hom a) =
      CommDGAlgCat.homologyZeroMap φ (sheafRingEquiv n hR F a) := by
  obtain ⟨F, rfl⟩ := HomotopyCategory.mk_surjective F
  obtain ⟨F', rfl⟩ := HomotopyCategory.mk_surjective F'
  have := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq u'
  let t : SSet.Edge ((qcohSingle Y).app _ (y, F)) ((qcohSingle Y).app _ (y', F')) :=
    SSet.Edge.mk ((qcohSingle Y).app _ (c.edge, e.edge))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext c.src_eq e.src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext c.tgt_eq e.tgt_eq)))
  erw [sheafHomology_map_homMk (n := n) Y c e t rfl]
  refine SemifreePair.zeroRingEquiv_zeroHomologyMap (alg_ofVertex_qcohSingle hR F)
    (alg_ofVertex_qcohSingle hS F') (SemifreePair.edgeMap t) φ ?_ _ _ a
  refine (moduleFamilyToAlgebra_edge _).symm.trans ?_
  rw [SemifreePair.edge_edgeMap, ← hc]
  exact congrArg (fun g => g.app (op ⦋1⦌) (c.edge, e.edge)) (qcohSingle_algebra Y)

/-- A map of sheaves acts as the identity on the rings. -/
theorem sheafRingEquiv_map_id (n : ℤ) (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    {F F' : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory} (u' : F ⟶ F') (a) :
    sheafRingEquiv n hR F' (((sheafHomologyIn n Y).map
        (Prod.mkHom (𝟙 (HomotopyCategory.mk y)) u')).ring.hom a) = sheafRingEquiv n hR F a := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
    ((SSet.Edge.id y).map (dgPoints.algebra Y) |>.ofEq hR hR)
  have h₁ := fun {G G'} (v : G ⟶ G') b => sheafRingEquiv_map n hR hR (SSet.Edge.id y) φ hφ.symm v b
  have i : HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
      (SSet.Edge.id y).toTruncated = 𝟙 _ := HomotopyCategory.homMk_id _
  rw [i] at h₁
  refine (h₁ u' a).trans ((h₁ (𝟙 F) a).symm.trans ?_)
  exact congrArg (fun g => sheafRingEquiv n hR F (g.ring.hom a))
    ((sheafHomologyIn n Y).map_id (HomotopyCategory.mk y, F))

/-- **The transfer along a map of points acts on the rings by the map of algebras.** -/
theorem sheafRingEquiv_counitHomologyIn (n : ℤ) (π : W ⟶ Z)
    (G : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory)
    (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⟶ 𝟭 _)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge z ((dgPointsMap π).app _ x)) (φ : R.1 ⟶ S.1)
    (hR : (dgPoints.algebra Z).app _ z = algebraVertex R)
    (hS : (dgPoints.algebra W).app _ x = algebraVertex S)
    (hS' : (dgPoints.algebra Z).app _ ((dgPointsMap π).app _ x) = algebraVertex S)
    (hc : (dgPoints.algebra Z).app _ c.edge = (algebraEdge φ).edge)
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) (r) :
    sheafRingEquiv n hS M (((counitHomologyIn π G ε n
        (HomotopyCategory.homMk c.toTruncated)).app M).ring.hom r) =
      CommDGAlgCat.homologyZeroMap φ (sheafRingEquiv n hR (G.obj M) r) := by
  change sheafRingEquiv n hS M
    (((sheafHomologyIn n W).map (Prod.mkHom (𝟙 (HomotopyCategory.mk x)) (ε.app M))).ring.hom
      ((eqToHom (Functor.congr_obj (prod_sheafHomology_pullback π n)
          (HomotopyCategory.mk x, G.obj M))).ring.hom
        (((sheafHomologyIn n Z).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
          (𝟙 (G.obj M)))).ring.hom r))) = _
  refine (sheafRingEquiv_map_id n hS _ _).trans ?_
  refine (sheafRingEquiv_eqToHom n hS' hS _ _).trans ?_
  exact sheafRingEquiv_map n hR hS' c φ hc _ r

/-- Squares of maps of points give squares of the maps of `H₀` of the algebras. -/
theorem homologyZeroMap_comm_of_homMk {y₁ y₂ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R₁ R₂ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hS : (dgPoints.algebra Y).app _ y' = algebraVertex S)
    (h₁ : (dgPoints.algebra Y).app _ y₁ = algebraVertex R₁)
    (h₂ : (dgPoints.algebra Y).app _ y₂ = algebraVertex R₂)
    (c : SSet.Edge y y') (c' : SSet.Edge y₁ y₂) (b : SSet.Edge y y₁) (a : SSet.Edge y' y₂)
    {φ : R.1 ⟶ S.1} {φ' : R₁.1 ⟶ R₂.1} {ρ : R.1 ⟶ R₁.1} {ψ : S.1 ⟶ R₂.1}
    (hc : (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge)
    (hc' : (dgPoints.algebra Y).app _ c'.edge = (algebraEdge φ').edge)
    (hb : (dgPoints.algebra Y).app _ b.edge = (algebraEdge ρ).edge)
    (ha : (dgPoints.algebra Y).app _ a.edge = (algebraEdge ψ).edge)
    (h : HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
        b.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated =
      HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
    (r : R.1.homologyZero) :
    CommDGAlgCat.homologyZeroMap ψ (CommDGAlgCat.homologyZeroMap φ r) =
      CommDGAlgCat.homologyZeroMap φ' (CommDGAlgCat.homologyZeroMap ρ r) := by
  let O := HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1}))
    (structureSheaf Y)
  obtain ⟨r, rfl⟩ := (sheafRingEquiv 0 hR O).surjective r
  rw [← sheafRingEquiv_map 0 hR hS c φ hc (𝟙 O) r, ← sheafRingEquiv_map 0 hS h₂ a ψ ha (𝟙 O),
    ← sheafRingEquiv_map 0 hR h₁ b ρ hb (𝟙 O) r, ← sheafRingEquiv_map 0 h₁ h₂ c' φ' hc' (𝟙 O)]
  refine congrArg (sheafRingEquiv 0 h₂ O) ?_
  have key : ∀ {p q t : ((SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory}
      (u₁ : p ⟶ q) (u₂ : q ⟶ t) (x : ((sheafHomologyIn 0 Y).obj (p, O)).ring),
      ((sheafHomologyIn 0 Y).map (Prod.mkHom u₂ (𝟙 O))).ring.hom
          (((sheafHomologyIn 0 Y).map (Prod.mkHom u₁ (𝟙 O))).ring.hom x) =
        ((sheafHomologyIn 0 Y).map (Prod.mkHom (u₁ ≫ u₂) (𝟙 O))).ring.hom x := fun u₁ u₂ x => by
    refine (congrArg (fun g => g.ring.hom x)
      ((sheafHomologyIn 0 Y).map_comp (Prod.mkHom u₁ (𝟙 O)) (Prod.mkHom u₂ (𝟙 O))).symm).trans ?_
    exact congrArg (fun g => ((sheafHomologyIn 0 Y).map g).ring.hom x)
      (Prod.ext rfl (Category.comp_id _))
  exact (key _ _ r).trans ((congrArg (fun g => ((sheafHomologyIn 0 Y).map
    (Prod.mkHom g (𝟙 O))).ring.hom r) h.symm).trans (key _ _ r).symm)

set_option synthInstance.maxHeartbeats 100000 in
/-- **The homology of the structure sheaf against that of the algebra is linear.** -/
theorem structureHomology_smul (n : ℤ) (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (a : ((sheafHomologyIn n Y).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk (structureSheaf Y))).ring) (m) :
    structureHomology n hR (a • m) = sheafRingEquiv n hR _ a • structureHomology n hR m :=
  SemifreePair.unitClassEquiv_smul n (ofVertex_structureSheaf hR) _ a m

/-- Where the homology modules of structure sheaves agree, so do the comparisons. -/
theorem structureHomology_eqToHom (n : ℤ) {W : Prestack k}
    {w : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hR' : (dgPoints.algebra W).app _ w = algebraVertex R)
    (h : (sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk (structureSheaf Y)) =
      (sheafHomologyIn n W).obj (HomotopyCategory.mk w, HomotopyCategory.mk (structureSheaf W)))
    (m) : structureHomology n hR' ((eqToHom h).map m) = structureHomology n hR m :=
  SemifreePair.unitClassEquiv_eqToHom n rfl rfl
    ((ofVertex_structureSheaf hR).trans (ofVertex_structureSheaf hR').symm) _ _ h m

end Prestack

end DerivedGeometry

end
