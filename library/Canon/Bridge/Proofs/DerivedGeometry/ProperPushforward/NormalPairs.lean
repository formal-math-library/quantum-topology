import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalClass
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PairPoints
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointwiseCounit
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# The differentials as homology of the diagonal

Let `g : X ⟶ T` be a map of prestacks whose path replacement is affine, `G` a right adjoint of
pullback along `g` on homotopy categories of sheaves and `Q` the value of `G` at the structure
sheaf.  Suppose that each of a family of points `y i` of `X` with discrete algebra `R i` is initial
over a point `z i` of `T` whose algebra is `R i ⊗ R i` on `H₀`, the arrow being the
multiplication, naturally in edges of the `y i`.  Then the homology in degree one of `Q` at
`g (y i)` is the module of differentials of `R i`, naturally along every edge (Verdier's
computation of the normal bundle of a diagonal).

## Main results

* `DerivedGeometry.Prestack.nonempty_iso_pushforward_structureSheaf`: right adjoints along `g` and
  along its path replacement agree at structure sheaves;
* `DerivedGeometry.Prestack.exists_normalPairs`: the identification;
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

namespace RingModule

omit [CharZero k] in
/-- An isomorphism is bijective on modules. -/
theorem bijective_map {M N : RingModule k} (f : M ⟶ N) [IsIso f] : Function.Bijective f.map :=
  ⟨Function.LeftInverse.injective (g := (inv f).map)
      fun x => congrArg (fun h : M ⟶ M => h.map x) (IsIso.hom_inv_id f),
    Function.RightInverse.surjective (g := (inv f).map)
      fun x => congrArg (fun h : N ⟶ N => h.map x) (IsIso.inv_hom_id f)⟩

omit [CharZero k] in
/-- An isomorphism is bijective on rings. -/
theorem bijective_ring {M N : RingModule k} (f : M ⟶ N) [IsIso f] :
    Function.Bijective f.ring.hom :=
  ConcreteCategory.bijective_of_isIso (ringFunctor.map f)

end RingModule

namespace Prestack

variable {X T : Prestack k} (g : X ⟶ T)

/-- Right adjoints along `g` and along its path replacement agree at structure sheaves. -/
theorem nonempty_iso_pushforward_structureSheaf
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    {G₀ : ((SSet.truncation 2).obj (QCoh (pathReplacement g) : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
    (a₀ : mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (pathReplacement.proj g))) ⊣ G₀) :
    Nonempty (G₀.obj (HomotopyCategory.mk (structureSheaf (pathReplacement g))) ≅
      G.obj (HomotopyCategory.mk (structureSheaf X))) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let E := mapHomotopyCategory
    ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g)))
  have : E.IsEquivalence :=
    isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_incl g)
  have e : mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (pathReplacement.proj g))) ⋙ E =
        mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm.trans
      (congrArg (fun φ => (SSet.hoFunctor.map φ).toFunctor)
        ((underlyingPullback_comp _ _).symm.trans
          (congrArg underlyingPullback (pathReplacement.incl_proj g))))
  let b := (a₀.comp E.asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso e)
  let o : HomotopyCategory.mk (structureSheaf (pathReplacement g)) ≅
      E.asEquivalence.inverse.obj (HomotopyCategory.mk (structureSheaf X)) :=
    E.asEquivalence.unitIso.app _ ≪≫ E.asEquivalence.inverse.mapIso
      (eqToIso (mapHomotopyCategory_structureSheaf (pathReplacement.incl g)))
  exact ⟨G₀.mapIso o ≪≫ (b.rightAdjointUniq a).app _⟩

omit [CharZero k] in
/-- A discrete algebra has no homology outside degree zero. -/
theorem subsingleton_homologyModule_of_discrete {R : CommDGAlgCat.{u} k}
    (h : ∀ q : ℤ, q ≠ 0 →
      CommDGAlgCat.homogeneousCycles R q ≤ CommDGAlgCat.homogeneousBoundaries R q)
    {n : ℤ} (hn : n ≠ 0) : Subsingleton (R.homologyModule n) :=
  subsingleton_of_forall_eq 0 fun c => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ c
    exact (CommDGAlgCat.toHomologyModule_eq_zero_iff _).2 (h n hn hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The differentials are the first homology over a diagonal**, naturally along every edge. -/
theorem exists_normalPairs (hπ : IsAffineMorphism (dgPointsMap (pathReplacement.proj g)))
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    (Q : (QCoh T : SSet.{u + 1}) _⦋0⦌)
    (iQ : G.obj (HomotopyCategory.mk (structureSheaf X)) ≅ HomotopyCategory.mk Q)
    {ι : Type v} (y : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (hy : ∀ i, ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (dgPoints.algebra X).app _ (y i) = algebraVertex R ∧ ∀ q : ℤ, q ≠ 0 →
        CommDGAlgCat.homogeneousCycles R.1 q ≤ CommDGAlgCat.homogeneousBoundaries R.1 q)
    (z : ι → (dgPoints T : SSet.{u + 1}) _⦋0⦌)
    (c : ∀ i, SSet.Edge (z i) ((dgPointsMap g).app _ (y i)))
    (hw : ∀ i, ∃ w : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
        (altSlice.forget (SSet.const (z i) : Δ[0] ⟶ _))) _⦋0⦌,
      IsStronglyInitial w ∧ (Limits.pullback.fst (dgPointsMap (pathReplacement.proj g))
        (altSlice.forget _)).app _ w = (dgPointsMap (pathReplacement.incl g)).app _ (y i) ∧
        (sliceArrow (pathReplacement.proj g) w).edge = (c i).edge)
    (l r : ∀ i, ((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap g).app _ (y i)), .mk Q)).ring →ₐ[k]
      ((sheafHomologyIn 0 T).obj (.mk (z i), .mk Q)).ring)
    (hl : ∀ i x, ((sheafHomologyIn 0 T).map (pointClass (c i) Q)).ring.hom (l i x) = x)
    (hr : ∀ i x, ((sheafHomologyIn 0 T).map (pointClass (c i) Q)).ring.hom (r i x) = x)
    (hlr : ∀ i, Function.Bijective (Algebra.TensorProduct.productMap (l i) (r i)))
    (hsq : ∀ (i j : ι) (e : SSet.Edge (y i) (y j)), ∃ (ee : SSet.Edge (z i) (z j))
        (d : SSet.Edge (z i) ((dgPointsMap g).app _ (y j))),
      Nonempty (SSet.Edge.CompStruct (c i) (e.map (dgPointsMap g)) d) ∧
      Nonempty (SSet.Edge.CompStruct ee (c j) d) ∧
      (∀ x, ((sheafHomologyIn 0 T).map (pointClass ee Q)).ring.hom (l i x) =
        l j (((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap g)) Q)).ring.hom x)) ∧
      ∀ x, ((sheafHomologyIn 0 T).map (pointClass ee Q)).ring.hom (r i x) =
        r j (((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap g)) Q)).ring.hom x)) :
    ∃ ν : ∀ i,
      Ω[((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap g).app _ (y i)), .mk Q)).ring⁄k]
        ≃ₗ[((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap g).app _ (y i)), .mk Q)).ring]
          ((sheafHomologyIn 1 T).obj (.mk ((dgPointsMap g).app _ (y i)), .mk Q)).module,
      ∀ (i j : ι) (e : SSet.Edge (y i) (y j)) x,
        ((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap g)) Q)).map
            (ν i (KaehlerDifferential.D k _ x)) =
          ν j (KaehlerDifferential.D k _
            (((sheafHomologyIn 1 T).map (pointClass (e.map (dgPointsMap g)) Q)).ring.hom x)) := by
  let π := pathReplacement.proj g
  let W := pathReplacement g
  have hL : leftFibrations (dgPointsMap π) := pathReplacement.leftFibrations_dgPoints g
  have := quasicategory_dgAlgebra k
  have hZ : Quasicategory (QCoh T : SSet.{u + 1}) := quasicategory_qcoh T
  have hW : Quasicategory (QCoh W : SSet.{u + 1}) := quasicategory_qcoh W
  obtain ⟨G₀, adj, -⟩ := exists_affinePushforward π hL hπ hZ hW
  let a₀ := adj.homotopyCategoryAdjunction
  obtain ⟨φ⟩ := nonempty_iso_pushforward_structureSheaf g a a₀
  let φQ : (HoCat.functor G₀).obj (HomotopyCategory.mk (structureSheaf W)) ⟶
      HomotopyCategory.mk Q := (φ ≪≫ iQ).hom
  have : IsIso φQ := inferInstanceAs (IsIso (φ ≪≫ iQ).hom)
  let η := a₀.homEquiv (HomotopyCategory.mk (structureSheaf T))
    (HomotopyCategory.mk (structureSheaf W)) (eqToHom (mapHomotopyCategory_structureSheaf π))
  have hη : (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π))).map η ≫
      (counitTransformation π adj).app (HomotopyCategory.mk (structureSheaf W)) =
        eqToHom (mapHomotopyCategory_structureSheaf π) :=
    ((a₀.homEquiv_counit _ _ η).symm.trans (Equiv.symm_apply_apply _ _) :)
  let Φ := fun (n : ℤ) (p : (dgPoints T : SSet.{u + 1}) _⦋0⦌) =>
    (sheafHomologyIn n T).map (Prod.mkHom
      (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints T : SSet.{u + 1})) p)) φQ)
  have hΦi : ∀ n p, IsIso (Φ n p) := fun n p => by
    have : IsIso ((Prod.mkHom (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj
        (dgPoints T : SSet.{u + 1})) p)) φQ) : (_, _) ⟶ (_, _)) := by
      rw [isIso_prod_iff]; exact ⟨inferInstanceAs (IsIso (𝟙 _)), inferInstance⟩
    exact Functor.map_isIso _ _
  have hΦ : ∀ (n : ℤ) {p p' : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge p p'),
      (sheafHomologyIn n T).map (Prod.mkHom (HomotopyCategory.homMk
        (V := (SSet.truncation 2).obj (dgPoints T : SSet.{u + 1})) e.toTruncated)
          (𝟙 ((HoCat.functor G₀).obj (HomotopyCategory.mk (structureSheaf W))))) ≫ Φ n p' =
        Φ n p ≫ (sheafHomologyIn n T).map (pointClass e Q) := fun n p p' e => by
    refine ((sheafHomologyIn n T).map_comp _ _).symm.trans
      ((congrArg (sheafHomologyIn n T).map ?_).trans ((sheafHomologyIn n T).map_comp _ _))
    ext <;> simp
  choose R hR hd using hy
  choose w hw₁ hw₂ hw₃ using hw
  have hc : dgPointsMap (pathReplacement.incl g) ≫ dgPointsMap π = dgPointsMap g := by
    rw [← dgPointsMap_comp, pathReplacement.incl_proj]
  -- the arrow of the initial point
  have hb : ∀ i (n : ℤ), ∃ cc : SSet.Edge (z i) ((dgPointsMap π).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ (w i))),
      cc.edge = (c i).edge ∧ Function.Bijective ((counitHomologyIn π (HoCat.functor G₀)
        (counitTransformation π adj) n (HomotopyCategory.homMk cc.toTruncated)).app
          (HomotopyCategory.mk (structureSheaf W))).map :=
    fun i n => ⟨sliceArrow π (w i), hw₃ i, bijective_counitHomologyIn π hL hπ adj (hw₁ i) n _⟩
  have hbr : ∀ i, (dgPointsMap π).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ (w i)) =
        (dgPointsMap g).app _ (y i) := fun i =>
    (congrArg ((dgPointsMap π).app _) (hw₂ i)).trans (congrArg (fun f => f.app _ (y i)) hc)
  have hQ : ∀ i (n : ℤ), (n < 0 ∨ n = 1) →
      Subsingleton ((sheafHomologyIn n T).obj (.mk (z i), .mk Q)).module := fun i n hn => by
    obtain ⟨cc, -, hcc⟩ := hb i n
    have := hΦi n (z i)
    have hR' : (dgPoints.algebra W).app _
        ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ (w i)) =
          algebraVertex (R i) := by
      rw [hw₂ i, ← NatTrans.comp_app_apply, dgPointsMap_algebra]
      exact hR i
    have := subsingleton_pushforward_of_bijective π (counitTransformation π adj) hcc hR'
      (subsingleton_homologyModule_of_discrete (hd i) (by omega))
    exact (RingModule.bijective_map (Φ n (z i))).2.subsingleton
  have hcc' : ∀ i {p : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (cc : SSet.Edge (z i) p),
      p = (dgPointsMap g).app _ (y i) → cc.edge = (c i).edge →
      Function.Surjective ((sheafHomologyIn 0 T).map (pointClass cc Q)).ring.hom ∧
        ∀ b, ((sheafHomologyIn 0 T).map (pointClass cc Q)).ring.hom b = 0 ↔
          ((sheafHomologyIn 0 T).map (pointClass (c i) Q)).ring.hom b = 0 := by
    intro i p cc hp he
    subst hp
    obtain rfl : cc = c i := SSet.Edge.ext he
    exact ⟨fun x => ⟨l i x, hl i x⟩, fun b => Iff.rfl⟩
  let m := fun i => (Φ 0 (z i)).map (pushforwardOne η (z i))
  have hgen : ∀ i (v : ((sheafHomologyIn 0 T).obj (.mk (z i), .mk Q)).module),
      ∃ b : ((sheafHomologyIn 0 T).obj (.mk (z i), .mk Q)).ring, b • m i = v := fun i v => by
    obtain ⟨cc, he, hcc⟩ := hb i 0
    have := hΦi 0 (z i)
    obtain ⟨v, rfl⟩ := (RingModule.bijective_map (Φ 0 (z i))).2 v
    have hs : Function.Surjective ((sheafHomologyIn 0 T).map
        (Prod.mkHom (HomotopyCategory.homMk cc.toTruncated)
          (𝟙 ((HoCat.functor G₀).obj (HomotopyCategory.mk (structureSheaf W)))))).ring.hom := by
      intro b
      have := hΦi 0 (z i)
      have := hΦi 0 ((dgPointsMap π).app _
        ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ (w i)))
      obtain ⟨s, hs⟩ := (hcc' i cc (hbr i) he).1 ((Φ 0 _).ring.hom b)
      obtain ⟨s, rfl⟩ := (RingModule.bijective_ring (Φ 0 (z i))).2 s
      exact ⟨s, (RingModule.bijective_ring (Φ 0 _)).1
        ((congrArg (fun f => f.ring.hom s) (hΦ 0 cc)).trans hs)⟩
    obtain ⟨b, hb⟩ := exists_smul_pushforwardOne π _ hη hcc hs v
    exact ⟨(Φ 0 (z i)).ring.hom b, ((Φ 0 (z i)).map_smul b _).symm.trans (congrArg _ hb)⟩
  have hann : ∀ i (b : ((sheafHomologyIn 0 T).obj (.mk (z i), .mk Q)).ring),
      b • m i = 0 ↔ ((sheafHomologyIn 0 T).map (pointClass (c i) Q)).ring.hom b = 0 := fun i b => by
    obtain ⟨cc, he, hcc⟩ := hb i 0
    have := hΦi 0 (z i)
    have := hΦi 0 ((dgPointsMap π).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ (w i)))
    obtain ⟨b, rfl⟩ := (RingModule.bijective_ring (Φ 0 (z i))).2 b
    refine (Eq.congr_left ((Φ 0 (z i)).map_smul b _).symm).trans
      ((map_eq_zero_iff _ (RingModule.bijective_map (Φ 0 (z i))).1).trans
        ((smul_pushforwardOne_eq_zero_iff π _ hη hcc b).trans ?_))
    refine (map_eq_zero_iff _ (RingModule.bijective_ring (Φ 0 _)).1).symm.trans ?_
    exact (Eq.congr_left (congrArg (fun f => f.ring.hom b) (hΦ 0 cc))).trans
      ((hcc' i cc (hbr i) he).2 _)
  obtain ⟨ν, hν⟩ := exists_normalClass Q (fun i => (dgPointsMap g).app _ (y i)) z c
    (fun i => ⟨R i, (congrArg (fun f => f.app _ (y i)) (dgPointsMap_algebra g)).trans (hR i),
      fun b hb hb' => by
        obtain ⟨b', hb₁, hb₂⟩ := hd i 1 one_ne_zero ⟨hb, hb'⟩
        exact ⟨b', hb₁, hb₂⟩⟩)
    hQ m hgen hann l r hl hr hlr
  refine ⟨ν, fun i j e x => ?_⟩
  obtain ⟨ee, d, hd₁, hd₂, hle, hre⟩ := hsq i j e
  refine hν i j _ ee d hd₁ hd₂ hle hre ?_ x
  exact (congrArg (fun f => f.map (pushforwardOne η (z i))) (hΦ 0 ee)).symm.trans
    (congrArg (Φ 0 (z j)).map (pushforwardOne_map η ee))

end Prestack

end DerivedGeometry

end
