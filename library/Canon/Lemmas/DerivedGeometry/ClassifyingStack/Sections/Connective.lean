import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FlatTranslation
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.CechConerveEdge

/-!
# Connective sheaves on a stackification

A sheaf whose modules at the lifts of a set of points have no homology in negative degrees has
this property at the lifts of every point that is locally in the set, flat coverings detecting
the homology of modules.  So a sheaf on a stackification is connective exactly when it is so at
the points of the original prestack, and on the classifying stack exactly when it is so at one
dg point over the trivial torsor.

## Main results

* `DerivedGeometry.Prestack.mem_connectiveSheaves_of_isUniversalMapTo`: stackifications.
* `DerivedGeometry.mem_connectiveSheaves_iff_of_isClassifyingStack`: the classifying stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

/-- A fully faithful functor reflects products, along isomorphisms with the factors. -/
private def isLimitFanOfMap {C : Type*} [Category C] {D : Type*} [Category D] (G : C ⥤ D)
    [G.Full] [G.Faithful] {n : ℕ} {X : C} {S : Fin n → C} (c : ∀ j, X ⟶ S j) {P : D}
    {Q : ULift.{u + 1} (Fin n) → D} {l : ∀ i, P ⟶ Q i} (L₀ : IsLimit (Fan.mk P l))
    (a : G.obj X ≅ P) (b : ∀ i, G.obj (S i.down) ≅ Q i)
    (hG : ∀ i, G.map (c i.down) ≫ (b i).hom = a.hom ≫ l i) : IsLimit (Fan.mk X c) :=
  Fan.IsLimit.mk _
    (fun s =>
      G.preimage (L₀.lift (Fan.mk _ fun i => G.map (s.proj i.down) ≫ (b i).hom) ≫ a.inv))
    (fun s j => G.map_injective ((cancel_mono (b ⟨j⟩).hom).1 (by
      change G.map (_ ≫ c j) ≫ _ = _
      rw [G.map_comp, G.map_preimage, Category.assoc, hG ⟨j⟩, Category.assoc, a.inv_hom_id_assoc]
      exact L₀.fac (Fan.mk _ fun i => G.map (s.proj i.down) ≫ (b i).hom) ⟨⟨j⟩⟩)))
    fun s m hm => G.map_injective ((cancel_mono a.hom).1 (L₀.hom_ext fun ⟨i⟩ => by
      rw [G.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, L₀.fac]
      change G.map m ≫ a.hom ≫ l i = G.map (s.proj i.down) ≫ (b i).hom
      rw [← hG i, ← G.map_comp_assoc]
      exact congrArg (fun x => G.map x ≫ (b i).hom) (hm i.down)))

/-- A square over the image of a triangle, moved along equalities of the objects. -/
private theorem comp_eq_of_map_eq {C : Type*} [Category C] {D : Type*} [Category D] (P : C ⥤ D)
    {x y w v : C} {r s : D} {g : r ⟶ s} (α : w ≅ x) (β : v ≅ y) (m : x ⟶ y) (p : P.obj w = r)
    (q : s = P.obj v) (h : eqToHom p ≫ g ≫ eqToHom q = P.map (α.hom ≫ m ≫ β.inv)) :
    g ≫ eqToHom q ≫ P.map β.hom = (eqToHom p.symm ≫ P.map α.hom) ≫ P.map m := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h, ← P.map_comp, ← P.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A square with two invertible sides, solved for the map over it. -/
private theorem eq_comp_of_squares {C : Type*} [Category C] {A B A' B' R S : C} {x : R ⟶ S}
    {f : A ⟶ B} {u : A' ⟶ B'} (a : R ≅ A') (b : S ≅ B') (ip : A ≅ A') (iq : B ≅ B')
    (hu : ip.hom ≫ u = f ≫ iq.hom) (h : x ≫ b.hom = a.hom ≫ u) :
    x = (a ≪≫ ip.symm).hom ≫ f ≫ (iq ≪≫ b.symm).hom := by
  rw [← cancel_mono b.hom, h, (Iso.eq_inv_comp ip).2 hu]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The module of a sheaf at a dg point has no homology in negative degrees. -/
def IsConnectiveValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n

/-- The points at whose lifts to dg points the module of a sheaf has no homology in negative
degrees. -/
def connectiveLocus (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Set (Y.points _⦋0⦌) :=
  {y | ∀ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
    Nonempty (hoObj (((dgPoints Y).ι ≫ fst _ _).app (op ⦋0⦌) w) ≅ hoObj y) → IsConnectiveValue F w}

/-- The module of a sheaf at a dg point and its base changes along the edges starting there. -/
theorem exists_forall_baseChange (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
      (dgPoints.algebra Y).app _ w = algebraVertex R ∧
      (IsConnectiveValue F w ↔ ∀ n : ℤ, n < 0 → M.toDGModule.HomologyVanishes n) ∧
      ∀ {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge w w'),
        ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
          (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
          (IsConnectiveValue F w' ↔
            ∀ n : ℤ, n < 0 → (M.baseChange φ.hom).toDGModule.HomologyVanishes n) := by
  obtain ⟨R, S₀, φ₀, M, hφ₀, hval, -⟩ := exists_valueTuple_baseChange (SSet.Edge.id w) F
  refine ⟨R, M, ?_, ?_, fun {w'} e => ?_⟩
  · have h := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 1 (SSet.Edge.id w).edge
    rw [(SSet.Edge.id w).src_eq, hφ₀, (algebraEdge φ₀).src_eq] at h
    exact h
  · rw [IsConnectiveValue, hval]
    exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
  · obtain ⟨R', S, φ, M', hφ, hval', hiff⟩ := exists_valueTuple_baseChange e F
    have hh := hval'.symm.trans hval
    obtain rfl : R' = R := congrArg SemifreeTuple.alg hh
    obtain rfl : M' = M :=
      congrFun (eq_of_heq (SemifreeTuple.mk.inj hh).2.2) (0 : Fin 1)
    refine ⟨S, φ, hφ, ?_⟩
    exact hiff (fun {A} N => ∀ n : ℤ, n < 0 → N.HomologyVanishes n)
      fun {A} {U V} g h hgh hV n hn z hz => by
        obtain ⟨b, hb, e⟩ := AddSubgroup.mem_map.1 (hV n hn
          (show g.toLinearMap z ∈ V.cycles n from
            ⟨g.map_mem hz.1, (g.map_d z).symm.trans
              ((congrArg g.toLinearMap (show U.d z = 0 from hz.2)).trans (map_zero _))⟩))
        have h₁ : h.toLinearMap (g.toLinearMap z) ∈ U.boundaries n :=
          AddSubgroup.mem_map.2 ⟨h.toLinearMap b, h.map_mem hb,
            (h.map_d b).symm.trans (congrArg h.toLinearMap e)⟩
        have h₂ := sub_mem h₁ (hgh n z hz)
        rwa [sub_sub_cancel] at h₂

/-- Connective values pass along maps of dg points. -/
theorem IsConnectiveValue.of_edge {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hw : IsConnectiveValue F w) (e : SSet.Edge w w') :
    IsConnectiveValue F w' := by
  obtain ⟨R, M, -, hM, he⟩ := exists_forall_baseChange F w
  obtain ⟨S, φ, -, hiff⟩ := he e
  exact hiff.2 fun n hn => SemifreeModule.homologyVanishes_baseChange_of_neg
    (fun m hm => R.2.deg_eq_bot m hm) (fun m hm => S.2.deg_eq_bot m hm) (hM.1 hw) φ.hom hn

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

omit [Algebra ℚ k] in
/-- Every point has a lift to a dg point, up to isomorphism. -/
theorem exists_lift_dgPoint (y : Y.points _⦋0⦌) :
    ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj (((dgPoints Y).ι ≫ fst _ _).app (op ⦋0⦌) w) ≅ hoObj y) := by
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let G := (SSet.hoFunctor.map ((dgPoints Y).ι ≫ fst _ _)).toFunctor
  exact ⟨(G.objPreimage (hoObj y)).as.as, ⟨G.objObjPreimageIso (hoObj y)⟩⟩

omit [Algebra ℚ k] in
/-- Morphisms between the images of dg points lift to edges. -/
theorem exists_dgPointsEdge_of_hom {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (m : hoObj (((dgPoints Y).ι ≫ fst _ _).app (op ⦋0⦌) w) ⟶
      hoObj (((dgPoints Y).ι ≫ fst _ _).app (op ⦋0⦌) w')) :
    ∃ e : SSet.Edge w w', homMk (e.map ((dgPoints Y).ι ≫ fst _ _)).toTruncated = m := by
  have := (isEquivalence_dgPoints_fst hT Y).1
  have := isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let G := (SSet.hoFunctor.map ((dgPoints Y).ι ≫ fst _ _)).toFunctor
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (G.preimage (X := hoObj w) (Y := hoObj w') m)
  exact ⟨e, (hoFunctor_map_homMk _ e).symm.trans ((congrArg G.map he).trans (G.map_preimage _))⟩

/-- The connective locus contains the targets of edges starting in it. -/
theorem mem_connectiveLocus_of_edge {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {x y : Y.points _⦋0⦌}
    (e : SSet.Edge x y) (hx : x ∈ connectiveLocus F) : y ∈ connectiveLocus F := by
  rintro w' ⟨β⟩
  obtain ⟨w, ⟨α⟩⟩ := exists_lift_dgPoint hT x
  obtain ⟨e', -⟩ := exists_dgPointsEdge_of_hom hT (α.hom ≫ homMk e.toTruncated ≫ β.inv)
  exact (hx w ⟨α⟩).of_edge e'

/-- Being connective at the lifts of points descends along maps that are flat coverings on dg
algebras. -/
theorem mem_connectiveLocus_of_covering {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {y : Y.points _⦋0⦌}
    {ι : Type (u + 1)} {y' : ι → Y.points _⦋0⦌} (m : ∀ i, hoObj y ⟶ hoObj (y' i))
    (hy' : ∀ i, y' i ∈ connectiveLocus F)
    (H : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (S : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ i, R.1 ⟶ (S i).1)
      (a : hoObj ((toAnimated k).app _ (algebraVertex R)) ≅ hoObj (Y.proj.app _ y))
      (b : ∀ i, hoObj ((toAnimated k).app _ (algebraVertex (S i))) ≅
        hoObj (Y.proj.app _ (y' i))),
      (∀ i, homMk ((algebraEdge (φ i)).map (toAnimated k)).toTruncated ≫ (b i).hom =
        a.hom ≫ (SSet.hoFunctor.map Y.proj).toFunctor.map (m i)) →
      (∀ i, CommDGAlgCat.IsFlatMap (φ i)) ∧ ∀ p : PrimeSpectrum R.1.zeroHomology,
        ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) :
    y ∈ connectiveLocus F := by
  rintro w ⟨α⟩
  choose w' hw' using fun i => exists_lift_dgPoint hT (y' i)
  choose e he using fun i => exists_dgPointsEdge_of_hom hT (α.hom ≫ m i ≫ (hw' i).some.inv)
  obtain ⟨R, M, hR, hM, hM'⟩ := exists_forall_baseChange F w
  choose S φ hφ hiff using fun i => hM' (e i)
  let pt := (dgPoints Y).ι ≫ fst _ _
  let P := (SSet.hoFunctor.map Y.proj).toFunctor
  have hp : hoObj (Y.proj.app _ (pt.app (op ⦋0⦌) w)) =
      hoObj ((toAnimated k).app _ (algebraVertex R)) :=
    congrArg hoObj ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (isPullback_dgPoints Y).w (op ⦋0⦌)) w).trans
        (congrArg ((toAnimated k).app _) hR))
  have hedge : ∀ i, (((e i).map pt).map Y.proj).edge =
      ((algebraEdge (φ i)).map (toAnimated k)).edge := fun i =>
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (isPullback_dgPoints Y).w (op ⦋1⦌)) (e i).edge).trans
        (congrArg ((toAnimated k).app _) (hφ i))
  choose p q hq using fun i => exists_homMk_eq_of_edge_eq ((e i).map pt |>.map Y.proj)
    ((algebraEdge (φ i)).map (toAnimated k)) (hedge i)
  let a := eqToIso hp.symm ≪≫ P.mapIso α
  let b := fun i => eqToIso (q i) ≪≫ P.mapIso (hw' i).some
  have hsq : ∀ i, homMk ((algebraEdge (φ i)).map (toAnimated k)).toTruncated ≫ (b i).hom =
      a.hom ≫ P.map (m i) := fun i => by
    have h₁ : homMk (((e i).map pt).map Y.proj).toTruncated =
        P.map (α.hom ≫ m i ≫ (hw' i).some.inv) :=
      (hoFunctor_map_homMk Y.proj ((e i).map pt)).symm.trans (congrArg P.map (he i))
    exact comp_eq_of_map_eq P α (hw' i).some (m i) (p i) (q i) ((hq i).symm.trans h₁)
  obtain ⟨hflat, hcover⟩ := H R S φ a b hsq
  exact hM.2 fun n hn => SemifreeModule.homologyVanishes_of_baseChange φ hflat hcover M fun i =>
    (hiff i).1 (hy' i (w' i) (hw' i)) n hn

/-- The legs of a product diagram cover. -/
theorem covering_of_isProductDiagram {n : ℕ} {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k}
    (hF : IsProductDiagram F) {X : (semifreeAlgebras k).Obj}
    {S : ULift.{u + 1} (Fin n) → (semifreeAlgebras k).Obj} (φ : ∀ i, X.1 ⟶ (S i).1)
    (a : hoObj ((toAnimated k).app _ (algebraVertex X)) ≅
      hoObj (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n)))))
    (b : ∀ i, hoObj ((toAnimated k).app _ (algebraVertex (S i))) ≅ hoObj (F.app _
      (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n)))))
    (h : ∀ i, homMk ((algebraEdge (φ i)).map (toAnimated k)).toTruncated ≫ (b i).hom =
      a.hom ≫ homMk (productLeg F i).toTruncated) :
    (∀ i, CommDGAlgCat.IsFlatMap (φ i)) ∧ ∀ p : PrimeSpectrum X.1.zeroHomology,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom) := by
  have := animatedAlgebras.quasicategory k
  have := isEquivalence_hoFunctor_map hT
  let G := (SSet.hoFunctor.map (toAnimated k)).toFunctor
  obtain ⟨L₀⟩ := nonempty_isLimit_fan_productLeg hF
  let L : IsLimit (Fan.mk _ fun j : Fin n =>
      classOfHom (X := X) (Y := S ⟨j⟩) (homOfMap (φ ⟨j⟩))) :=
    isLimitFanOfMap G _ L₀ a b h
  exact ⟨fun i => isFlatMap_of_isLimit_fan (fun j => φ ⟨j⟩) L i.down, fun p =>
    (exists_mem_range_comap_of_isLimit_fan (fun j => φ ⟨j⟩) L p).elim fun j hj => ⟨⟨j⟩, hj⟩⟩

omit hT in
/-- A map of dg algebras presenting an étale faithfully flat map covers. -/
theorem covering_of_homMk_eq {A B A' B' : (animatedAlgebras k) _⦋0⦌} {f : SSet.Edge A B}
    (hf : animatedAlgebras.IsEtale f.edge) (hf' : animatedAlgebras.IsFaithfullyFlat f.edge)
    {u : SSet.Edge A' B'} {p : SSet.Edge A A'} {q : SSet.Edge B B'}
    (hp : IsInvertibleEdge p) (hq : IsInvertibleEdge q)
    (hu : homMk p.toTruncated ≫ homMk u.toTruncated = homMk f.toTruncated ≫ homMk q.toTruncated)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (a : hoObj ((toAnimated k).app _ (algebraVertex R)) ≅ hoObj A')
    (b : hoObj ((toAnimated k).app _ (algebraVertex S)) ≅ hoObj B')
    (h : homMk ((algebraEdge φ).map (toAnimated k)).toTruncated ≫ b.hom =
      a.hom ≫ homMk u.toTruncated) :
    CommDGAlgCat.IsFlatMap φ ∧ ∀ p : PrimeSpectrum R.1.zeroHomology,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ).toRingHom) := by
  have := animatedAlgebras.quasicategory k
  let ip := @asIso _ _ _ _ (homMk p.toTruncated) ((isInvertibleEdge_iff_isIso_class p).1 hp)
  let iq := @asIso _ _ _ _ (homMk q.toTruncated) ((isInvertibleEdge_iff_isIso_class q).1 hq)
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq (a ≪≫ ip.symm).hom
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (iq ≪≫ b.symm).hom
  have hi' : IsInvertibleEdge i :=
    (isInvertibleEdge_iff_isIso_class i).2 (hi ▸ Iso.isIso_hom _)
  have hj' : IsInvertibleEdge j :=
    (isInvertibleEdge_iff_isIso_class j).2 (hj ▸ Iso.isIso_hom _)
  have key : homMk ((algebraEdge φ).map (toAnimated k)).toTruncated =
      homMk i.toTruncated ≫ homMk f.toTruncated ≫ homMk j.toTruncated := by
    rw [hi, hj]
    exact eq_comp_of_squares a b ip iq hu h
  have h₁ : animatedAlgebras.IsEtale ((algebraEdge φ).map (toAnimated k)).edge :=
    animatedAlgebras.IsEtale.of_homMk_eq hi' hj' key hf
  have h₂ : animatedAlgebras.IsFaithfullyFlat ((algebraEdge φ).map (toAnimated k)).edge :=
    animatedAlgebras.IsFaithfullyFlat.of_homMk_eq hi' hj' key hf'
  rw [SSet.Edge.map_edge] at h₁ h₂
  exact ⟨isFlatMap_of_isFlat_toAnimated φ h₁.isFlat, mem_range_comap_of_isFaithfullyFlat φ h₂⟩

/-- The connective locus is local along the descent cones. -/
theorem forall_mem_connectiveLocus_of_descentCone (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (c : DescentCone k) (f : c.cone ⟶ Y.obj)
    (hf : ∀ t, f.left.app (op ⦋0⦌) (c.inclusion.left.app _ t) ∈ connectiveLocus F)
    (t : c.cone.left _⦋0⦌) : f.left.app (op ⦋0⦌) t ∈ connectiveLocus F := by
  rcases c with ⟨n, F₀, hF₀⟩ | ⟨A, B, ⟨f₀, het, hff⟩, X, hX⟩
  · let g : nerve (ProductShape.{u} n)ᵒᵖ ⟶ Y.points := f.left
    have hg : g ≫ Y.proj = F₀ := Over.w f
    have hincl : ∀ i : ULift.{u + 1} (Fin n), g.app (op ⦋0⦌) (nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n))) ∈ connectiveLocus F := by
      intro i
      have h := hf (nerveEquiv.symm (op (Discrete.mk i)))
      have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
          (op ⦋0⦌)
          (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
            (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => g.app (op ⦋0⦌) z ∈ connectiveLocus F) e).mp h
    obtain ⟨⟨o⟩, rfl⟩ := nerveEquiv.symm.surjective (t : (nerve (ProductShape.{u} n)ᵒᵖ) _⦋0⦌)
    rcases o with ⟨i⟩ | _
    · exact hincl i.as
    · exact mem_connectiveLocus_of_covering hT (fun i => homMk (productLeg g i).toTruncated) hincl
        fun R S φ a b h => covering_of_isProductDiagram hT (F := g ≫ Y.proj) (hg ▸ hF₀) φ a b h
  · let g : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ Y.points := f.left
    have hg : g ≫ Y.proj = X := Over.w f
    have hof : ∀ d : SimplexCategory, g.app (op ⦋0⦌) (nerveEquiv.symm
        (AsSmall.up.obj (WithInitial.of d : AugmentedSimplexCategory))) ∈ connectiveLocus F := by
      intro d
      have h := hf (nerveEquiv.symm (AsSmall.up.obj d))
      have e : cosimplicialInclusion.{u}.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj d)) =
          nerveEquiv.symm (AsSmall.up.obj (WithInitial.of d : AugmentedSimplexCategory)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => g.app (op ⦋0⦌) z ∈ connectiveLocus F) e).mp h
    obtain ⟨⟨o⟩, rfl⟩ := nerveEquiv.symm.surjective
      (t : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory)) _⦋0⦌)
    rcases o with d | _
    · exact hof d
    · have := animatedAlgebras.quasicategory k
      have hX' : IsAugmentedCechConerve f₀ (g ≫ Y.proj) := hg.symm ▸ hX
      obtain ⟨p, q, hp, hq, hu⟩ := hX'.exists_homMk_augmentation
      refine mem_connectiveLocus_of_covering hT (ι := PUnit.{u + 2})
        (fun _ => homMk (augmentationEdge.map g).toTruncated) (fun _ => hof ⦋0⦌)
        fun R S φ a b h => ?_
      have hc := covering_of_homMk_eq het hff hp hq hu (φ ⟨⟩) a (b ⟨⟩) (h ⟨⟩)
      exact ⟨fun _ => hc.1, fun x => ⟨⟨⟩, hc.2 x⟩⟩

/-- **A sheaf on a stackification is connective when it is so at the lifts of the values of the
universal map.** -/
theorem mem_connectiveSheaves_of_isUniversalMapTo {T : Over (animatedAlgebras k)} {η : T ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ t, η.left.app (op ⦋0⦌) t ∈ connectiveLocus F) : F ∈ connectiveSheaves Y := fun w =>
  forall_point_of_isUniversalMapTo hη (connectiveLocus F)
    (fun _ _ e => mem_connectiveLocus_of_edge hT e)
    (forall_mem_connectiveLocus_of_descentCone hT F) h _ w ⟨Iso.refl _⟩

end DerivedGeometry.Prestack

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **A sheaf on the classifying stack is connective exactly when it is so at a dg point over the
trivial torsor.** -/
theorem mem_connectiveSheaves_iff_of_isClassifyingStack
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)
    (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (hw : Nonempty (hoObj (((dgPoints Z).ι ≫ fst _ _).app (op ⦋0⦌) w) ≅
      hoObj (η.left.app (op ⦋0⦌) (trivialTorsor k H)))) :
    F ∈ connectiveSheaves Z ↔
      ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Z F w).obj a).toDGModule.HomologyVanishes n := by
  refine ⟨fun h => h w, fun h => mem_connectiveSheaves_of_isUniversalMapTo hT hη fun t => ?_⟩
  obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective t
  have h₀ : η.left.app (op ⦋0⦌) (trivialTorsor k H) ∈ connectiveLocus F := fun w' ⟨β⟩ => by
    obtain ⟨α⟩ := hw
    obtain ⟨e, -⟩ := exists_dgPointsEdge_of_hom hT (α ≪≫ β.symm).hom
    exact IsConnectiveValue.of_edge h e
  let m : (⟨CommAlgCat.of k k, PUnit.unit⟩ :
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶ o :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩
  exact mem_connectiveLocus_of_edge hT
    (((nerve.edgeMk m).ofEq rfl rfl).map η.left) h₀

end DerivedGeometry

end
