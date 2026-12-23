import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafHomology
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# The counit of a pushforward, on homology at points

A map `π : W ⟶ Z` of prestacks, a functor `G` on sheaves with a transformation `π^* G ⟶ 𝟙` and an
arrow of dg points from `z` to the image of `x` give a natural map from homology of `G M` at `z` to
homology of `M` at `x`: transport along the arrow, then the transformation.  It is natural in the
points.  An edge of single modules that is Cartesian is bijective on homology.

## Main definitions and results

* `DerivedGeometry.Prestack.counitHomologyIn`: the map, natural in the sheaf.
* `DerivedGeometry.Prestack.counitHomologyIn_comm`: it is natural in the points.
* `DerivedGeometry.Prestack.bijective_counitHomologyIn_of_triangle`: it is bijective when the
  transport followed by the transformation is Cartesian.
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

/-- When two functors of pairs agree along `f` and `P`, an arrow `c : z ⟶ f x` and a
transformation `G ⋙ P ⟶ 𝟭` give a transformation from the first at `z` after `G` to the second
at `x`. -/
def pairTransfer {z : A} {x : A'} (c : z ⟶ f.obj x) :
    G ⋙ CategoryTheory.Prod.sectR z B ⋙ S ⟶ CategoryTheory.Prod.sectR x B' ⋙ S' where
  app M := S.map (Prod.mkHom c (𝟙 (G.obj M))) ≫ eqToHom (Functor.congr_obj h (x, G.obj M)) ≫
    S'.map (Prod.mkHom (𝟙 x) (ε.app M))
  naturality M N φ := by
    have hP := Functor.congr_hom h (Prod.mkHom (𝟙 x) (G.map φ))
    simp only [Functor.comp_map, Functor.prod_map, Functor.map_id, Functor.id_map] at hP
    simp only [Functor.comp_map, CategoryTheory.Prod.sectR_map]
    have h₁ : (Prod.mkHom (𝟙 z) (G.map φ) : (z, G.obj M) ⟶ (z, G.obj N)) ≫
        Prod.mkHom c (𝟙 (G.obj N)) = Prod.mkHom c (𝟙 (G.obj M)) ≫ Prod.mkHom (𝟙 _) (G.map φ) := by
      ext <;> simp
    have h₂ : (Prod.mkHom (𝟙 x) (P.map (G.map φ)) : (x, P.obj (G.obj M)) ⟶ _) ≫
        Prod.mkHom (𝟙 x) (ε.app N) = Prod.mkHom (𝟙 x) (ε.app M) ≫ Prod.mkHom (𝟙 x) φ := by
      ext
      · simp
      · exact ε.naturality φ
    refine (Functor.map_comp_assoc S _ _ _).symm.trans
      ((congrArg (fun t => S.map t ≫ _) h₁).trans ((Functor.map_comp_assoc S _ _ _).trans ?_))
    erw [hP]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    erw [← Functor.map_comp, h₂, Functor.map_comp]
    rfl

/-- The transfer is natural in the arrow. -/
theorem pairTransfer_comm {z z' : A} {x x' : A'} {c : z ⟶ f.obj x} {c' : z' ⟶ f.obj x'}
    {b : z ⟶ z'} {a : x ⟶ x'} (hc : b ≫ c' = c ≫ f.map a) (M : B') :
    S.map (Prod.mkHom b (𝟙 (G.obj M))) ≫ (pairTransfer h ε c').app M =
      (pairTransfer h ε c).app M ≫ S'.map (Prod.mkHom a (𝟙 M)) := by
  have hP := Functor.congr_hom h (Prod.mkHom a (𝟙 (G.obj M)))
  simp only [Functor.comp_map, Functor.prod_map, Functor.map_id, Functor.id_map] at hP
  have h₁ : (Prod.mkHom b (𝟙 (G.obj M)) : (z, G.obj M) ⟶ (z', G.obj M)) ≫
      Prod.mkHom c' (𝟙 (G.obj M)) = Prod.mkHom c (𝟙 (G.obj M)) ≫ Prod.mkHom (f.map a) (𝟙 _) := by
    ext
    · exact hc
    · simp
  have h₂ : (Prod.mkHom a (𝟙 (P.obj (G.obj M))) : (x, P.obj (G.obj M)) ⟶ _) ≫
      Prod.mkHom (𝟙 x') (ε.app M) = Prod.mkHom (𝟙 x) (ε.app M) ≫ Prod.mkHom a (𝟙 M) := by
    ext <;> simp
  simp only [pairTransfer]
  refine (Functor.map_comp_assoc S _ _ _).symm.trans
    ((congrArg (fun t => S.map t ≫ _) h₁).trans ((Functor.map_comp_assoc S _ _ _).trans ?_))
  erw [hP]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← Functor.map_comp, h₂, Functor.map_comp]
  rfl

/-- The transfer of the adjunct of an equality `P o = M` is the transport along the arrow. -/
theorem map_pairTransfer_of_adjunct {z : A} {x : A'} (c : z ⟶ f.obj x) {o : B} {M : B'}
    (η : o ⟶ G.obj M) (e : P.obj o = M) (hη : P.map η ≫ ε.app M = eqToHom e) :
    S.map (Prod.mkHom (𝟙 z) η) ≫ (pairTransfer h ε c).app M =
      S.map (Prod.mkHom c (𝟙 o)) ≫
        eqToHom ((Functor.congr_obj h (x, o)).trans (congrArg (fun o' => S'.obj (x, o')) e)) := by
  subst e
  have hP := Functor.congr_hom h (Prod.mkHom (𝟙 x) η)
  simp only [Functor.comp_map, Functor.prod_map, Functor.map_id, Functor.id_map] at hP
  have h₁ : (Prod.mkHom (𝟙 z) η : (z, o) ⟶ (z, G.obj (P.obj o))) ≫
      Prod.mkHom c (𝟙 (G.obj (P.obj o))) = Prod.mkHom c (𝟙 o) ≫ Prod.mkHom (𝟙 _) η := by
    ext <;> simp
  have h₂ : (Prod.mkHom (𝟙 x) (P.map η) : (x, P.obj o) ⟶ _) ≫
      Prod.mkHom (𝟙 x) (ε.app (P.obj o)) = 𝟙 (x, P.obj o) := by
    ext
    · simp
    · exact hη
  refine (Functor.map_comp_assoc S _ _ _).symm.trans
    ((congrArg (fun t => S.map t ≫ _) h₁).trans ((Functor.map_comp_assoc S _ _ _).trans ?_))
  erw [hP]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← Functor.map_comp, h₂, Functor.map_id, Category.comp_id]
  rfl

end CategoryTheory.Functor

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A Cartesian edge of single modules is bijective on homology.** -/
theorem SemifreePair.bijective_ringHomologyMapIn_of_isCartesianEdge (n : ℤ)
    {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b)
    (he : SSet.IsCartesianEdge (moduleOneProj k) e.edge) :
    Function.Bijective (ringHomologyMapIn n (edgeMap e)).map := by
  have h : SSet.IsCartesianEdge (moduleOneProj k) (edgeOne (edgeMap e)) :=
    (show edgeOne (edgeMap e) = e.edge from Subtype.ext (edge_edgeMap e)).symm ▸ he
  exact (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
    ((isCartesianEdge_edgeOne_iff (edgeMap e)).1 h) n

namespace Prestack

variable {W Z : Prestack k} (π : W ⟶ Z)

/-- The values of the section of a sheaf are those of the sheaf. -/
theorem whiskerLeft_sectionsAlong (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {w : (dgPoints W : SSet.{u + 1}) ⟶ DGAlgebra k} (hw : dgPoints.algebra W = w) :
    (dgPoints W : SSet.{u + 1}) ◁ sectionsAlong hM W hw ≫
        MarkedPair.sectionFamily (moduleOneProj k) (fst _ (Δ[0] : SSet.{u + 1}) ≫ w)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = qcohSingle W := by
  subst hw
  rw [sectionsAlong, MarkedPair.restriction_id, Category.comp_id,
    ← cancel_mono (singleModules k).ι, qcohSingle_ι, Category.assoc]
  exact whiskerLeft_sectionsIso_inv hM W

/-- Along the map of points the homology of a sheaf is that of its pullback. -/
theorem prod_sheafHomology_pullback (n : ℤ) :
    (mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap π))).prod (𝟭 _) ⋙
        sheafHomologyIn n Z =
      (Functor.prod (𝟭 _)
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)))) ⋙
          sheafHomologyIn n W := by
  have hid : ∀ A : SSet.{u + 1}, mapHomotopyCategory ((SSet.truncation 2).map (𝟙 A)) = 𝟭 _ :=
    fun A => congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_id A)
  have h := sheafHomology_pullback (n := n) π
  simp only [hid] at h
  exact h.symm

variable (G : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⟶ 𝟭 _)

/-- **The transformation at a point**: from homology of `G M` at `z` along an arrow to the image of
`x`, then to homology of `M` at `x`. -/
def counitHomologyIn (n : ℤ) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (c : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap π).app _ x)) :
    G ⋙ Prod.sectR (HomotopyCategory.mk z) _ ⋙ sheafHomologyIn n Z ⟶
      Prod.sectR (HomotopyCategory.mk x) _ ⋙ sheafHomologyIn n W :=
  Functor.pairTransfer (prod_sheafHomology_pullback π n) ε c

/-- **The transformation is natural in the points.** -/
theorem counitHomologyIn_comm (n : ℤ) {z z' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {x x' : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (c : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap π).app _ x))
    (c' : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z' ⟶
      HomotopyCategory.mk ((dgPointsMap π).app _ x'))
    (b : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk z')
    (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x ⟶
      HomotopyCategory.mk x')
    (h : b ≫ c' = c ≫ (mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap π))).map a)
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) :
    (sheafHomologyIn n Z).map (Prod.mkHom b (𝟙 (G.obj M))) ≫
        (counitHomologyIn π G ε n c').app M =
      (counitHomologyIn π G ε n c).app M ≫
        (sheafHomologyIn n W).map (Prod.mkHom a (𝟙 M)) :=
  Functor.pairTransfer_comm (prod_sheafHomology_pullback π n) ε h M

omit [Algebra ℚ k] in
/-- Maps on homology compose with the identifications of their sources. -/
theorem eqToHom_comp_ringHomologyMapIn (n : ℤ) {a a' b : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    (h : a = a') (e : SSet.Edge a' b) :
    eqToHom (congrArg (fun v => (SemifreePair.ofVertex v).ringHomologyIn n) h) ≫
        SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap e) =
      SemifreePair.ringHomologyMapIn n
        (SemifreePair.edgeMap (e.ofEq h.symm rfl)) := by
  subst h
  exact Category.id_comp _

/-- **The transformation is bijective when it is Cartesian**: when the transport and the value of
an edge of sheaves are two sides of a triangle with Cartesian long side. -/
theorem bijective_counitHomologyIn_of_triangle (n : ℤ) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge z ((dgPointsMap π).app _ x))
    {g : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {M : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hg : G.obj (HomotopyCategory.mk M) = HomotopyCategory.mk g)
    (e : SSet.Edge ((underlyingPullback π).app _ g) M)
    (he : eqToHom (congrArg (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback π))).obj hg).symm ≫
          ε.app (HomotopyCategory.mk M) = HomotopyCategory.homMk e.toTruncated)
    (t : (singleModules k : SSet.{u + 1}) _⦋2⦌)
    (h₂ : (singleModules k : SSet.{u + 1}).δ 2 t =
      (qcohSingle Z).app _ (c.edge, (SSet.Edge.id g).edge))
    (h₀ : (singleModules k : SSet.{u + 1}).δ 0 t =
      (qcohSingle W).app _ ((SSet.Edge.id x).edge, e.edge))
    (h₁ : SSet.IsCartesianEdge (moduleOneProj k) ((singleModules k : SSet.{u + 1}).δ 1 t)) :
    Function.Bijective ((counitHomologyIn π G ε n (HomotopyCategory.homMk c.toTruncated)).app
      (HomotopyCategory.mk M)).map := by
  let t₁ : SSet.Edge ((qcohSingle Z).app _ (z, g))
      ((qcohSingle Z).app _ ((dgPointsMap π).app _ x, g)) :=
    SSet.Edge.mk ((qcohSingle Z).app _ (c.edge, (SSet.Edge.id g).edge))
      ((SSet.δ_naturality_apply (qcohSingle Z) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext c.src_eq (SSet.Edge.id g).src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Z) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext c.tgt_eq (SSet.Edge.id g).tgt_eq)))
  let t₂ : SSet.Edge ((qcohSingle W).app _ (x, (underlyingPullback π).app _ g))
      ((qcohSingle W).app _ (x, M)) :=
    SSet.Edge.mk ((qcohSingle W).app _ ((SSet.Edge.id x).edge, e.edge))
      ((SSet.δ_naturality_apply (qcohSingle W) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext (SSet.Edge.id x).src_eq e.src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle W) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext (SSet.Edge.id x).tgt_eq e.tgt_eq)))
  have hmid : (qcohSingle Z).app _ ((dgPointsMap π).app _ x, g) =
      (qcohSingle W).app _ (x, (underlyingPullback π).app _ g) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) (x, g)) (whiskerLeft_qcohSingle π)).symm
  let t₂' := t₂.ofEq hmid.symm rfl
  let t₃ : SSet.Edge ((qcohSingle Z).app _ (z, g)) ((qcohSingle W).app _ (x, M)) :=
    SSet.Edge.mk ((singleModules k : SSet.{u + 1}).δ 1 t)
      ((SSet.δ_comp_δ_self_apply (i := 1) t).trans ((congrArg _ h₂).trans t₁.src_eq))
      ((SSet.δ_comp_δ_self_apply (i := 0) t).symm.trans ((congrArg _ h₀).trans t₂.tgt_eq))
  have hcomp : SSet.Edge.CompStruct t₁ t₂' t₃ := ⟨t, h₂, h₀, rfl⟩
  have hbij := SemifreePair.bijective_ringHomologyMapIn_of_isCartesianEdge n t₃ h₁
  rw [← ringHomologyMap_edgeMap_comp hcomp, ← eqToHom_comp_ringHomologyMapIn n hmid t₂] at hbij
  have key : ∀ (O : HomotopyCategory ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})))
      (hO : O = HomotopyCategory.mk g)
      (η : (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π))).obj O ⟶
        HomotopyCategory.mk M),
      eqToHom (congrArg (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback π))).obj hO).symm ≫ η =
          HomotopyCategory.homMk e.toTruncated →
      Function.Bijective ((sheafHomologyIn n Z).map
        (Prod.mkHom (HomotopyCategory.homMk c.toTruncated) (𝟙 O)) ≫
          eqToHom (Functor.congr_obj (prod_sheafHomology_pullback π n) (HomotopyCategory.mk x, O)) ≫
            (sheafHomologyIn n W).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
              (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x)) η)).map := by
    rintro O rfl η hη
    rw [eqToHom_refl, Category.id_comp] at hη
    subst hη
    have e₁ := sheafHomology_map_homMk (n := n) Z c (SSet.Edge.id g) t₁ rfl
    have e₂ := sheafHomology_map_homMk (n := n) W (SSet.Edge.id x) e t₂ rfl
    have i₁ : HomotopyCategory.homMk (SSet.Edge.id g).toTruncated = 𝟙 _ :=
      HomotopyCategory.homMk_id _
    have i₂ : HomotopyCategory.homMk (SSet.Edge.id x).toTruncated = 𝟙 _ :=
      HomotopyCategory.homMk_id _
    rw [i₁] at e₁
    rw [i₂] at e₂
    erw [e₁, e₂]
    exact hbij
  exact key _ hg _ he

end Prestack

end DerivedGeometry

end
