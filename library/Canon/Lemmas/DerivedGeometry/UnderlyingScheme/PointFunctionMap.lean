import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct

/-!
# Point functions of underlying schemes and maps

The functions that send the points of two prestacks to points of their underlying schemes commute
with a map of prestacks and the map of underlying schemes.

## Main results

* `DerivedGeometry.Prestack.classicalPointFunction_map`: points over discrete algebras;
* `DerivedGeometry.Prestack.exists_pointFunctions_of_isUnderlyingMap`: all points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y)

/-- A map of prestacks keeps the rings of points. -/
theorem pointRing_map (x : X.points _⦋0⦌) :
    pointRing (animatedAlgebras.piZero k) Y.proj (f.hom.left.app _ x) =
      pointRing (animatedAlgebras.piZero k) X.proj x := by
  unfold pointRing
  rw [← NatTrans.comp_app_apply, Over.w_assoc f.hom]

/-- A map of prestacks keeps the maps of rings of edges. -/
theorem pointMap_map_edge {x y : X.points _⦋0⦌} (c : SSet.Edge x y) :
    pointMap (animatedAlgebras.piZero k) Y.proj (c.map f.hom.left) ≫ eqToHom (pointRing_map f y) =
      eqToHom (pointRing_map f x) ≫ pointMap (animatedAlgebras.piZero k) X.proj c := by
  have h := ClosedSupport.homEquiv_map_congr
    (show f.hom.left ≫ Y.proj ≫ animatedAlgebras.piZero k =
      X.proj ≫ animatedAlgebras.piZero k from Over.w_assoc f.hom _) c
  have key : ∀ {A B C D : CommAlgCat.{u} k} (m : A ⟶ B) (p : C = A) (q : B = D) (r : D = B)
      (m' : C ⟶ D), m' = eqToHom p ≫ m ≫ eqToHom q → m' ≫ eqToHom r = eqToHom p ≫ m := by
    rintro A B C D m p q r _ rfl
    simp
  exact key _ _ _ _ _ h

variable {X₀ Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {e' : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀} {f₀ : X₀ ⟶ Y₀}
  (hX : IsUnderlyingScheme X.obj X₀ e) (hY : IsUnderlyingScheme Y.obj Y₀ e')
  (hf : IsUnderlyingMap f.hom e e' f₀)

/-- The image of a point over a discrete algebra lies over one. -/
theorem classicalPointVertex_map (v : (classicalPoints X.obj).left _⦋0⦌) :
    Y.classicalPointVertex ((classicalPointsMap f.hom).app _ v) =
      f.hom.left.app _ (X.classicalPointVertex v) :=
  congrArg (fun m : (classicalPoints X.obj).left ⟶ Y.points => m.app _ v)
    (classicalPointsMap_inclusion_left f)

include hf in
/-- **The point functions at points over discrete algebras commute with maps.** -/
theorem classicalPointFunction_map (v : (classicalPoints X.obj).left _⦋0⦌)
    (h : pointRing (animatedAlgebras.piZero k) Y.proj
        (Y.classicalPointVertex ((classicalPointsMap f.hom).app _ v)) =
      pointRing (animatedAlgebras.piZero k) X.proj (X.classicalPointVertex v)) :
    classicalPointFunction hY ((classicalPointsMap f.hom).app _ v) =
      (algSpec _).map (eqToHom h.symm).op ≫ classicalPointFunction hX v ≫ f₀ := by
  have hz : pointElement e' ((classicalPointsMap f.hom).app _ v) =
      (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f₀)).obj
        (pointElement e v) :=
    congrArg (fun m : (classicalPoints X.obj).left ⟶ schemePointsNerve Y₀ =>
      nerveEquiv (m.app _ v)) hf
  have key' : ∀ {D : Type (u + 1)} [Category.{u} D] (S : (CommAlgCat.{u} k)ᵒᵖ ⥤ D) {U V : D}
      {A B C C' : CommAlgCat.{u} k} (g : A ⟶ B) (q : B = C) (q' : B = C') (r : C' = C)
      (x : S.obj (op A) ⟶ U) (m : U ⟶ V),
      S.map (g ≫ eqToHom q').op ≫ x ≫ m =
        S.map (eqToHom r.symm).op ≫ (S.map (g ≫ eqToHom q).op ≫ x) ≫ m := by
    rintro D _ S U V A B _ _ g rfl rfl r x m
    simp
  have key : ∀ (z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements),
      z = (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f₀)).obj
        (pointElement e v) →
      ∀ {C C' : CommAlgCat.{u} k} (q : (discretePiZero k).obj (pointElement e v).1 = C)
        (q' : (discretePiZero k).obj z.1 = C') (r : C' = C),
        (algSpec _).map ((discretePiZeroIso k).inv.app z.1 ≫ eqToHom q').op ≫ z.2 =
          (algSpec _).map (eqToHom r.symm).op ≫
            ((algSpec _).map ((discretePiZeroIso k).inv.app (pointElement e v).1 ≫
              eqToHom q).op ≫ (pointElement e v).2) ≫ f₀ := by
    rintro _ rfl C C' q q' r
    exact key' (algSpec (CommRingCat.of k)) ((discretePiZeroIso k).inv.app _) q q' r (pointElement e v).2 f₀
  simp only [classicalPointFunction, classicalPointRingMap]
  exact key _ hz (discretePiZero_obj_pointElement hX v) (discretePiZero_obj_pointElement hY _) h

include hX hY hf in
/-- **Point functions of underlying schemes that commute with a map.** -/
theorem exists_pointFunctions_of_isUnderlyingMap :
    ∃ (s : ∀ x, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) X.proj x)) ⟶ X₀)
      (t : ∀ y, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Y.proj y)) ⟶ Y₀),
      (∀ x y (c : SSet.Edge x y),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) X.proj c).op ≫ s x = s y) ∧
      (∀ x y (c : SSet.Edge x y),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) Y.proj c).op ≫ t x = t y) ∧
      (∀ x v (g : pointRing (animatedAlgebras.piZero k) X.proj x ⟶
          pointRing (animatedAlgebras.piZero k) X.proj (X.classicalPointVertex v)),
        (algSpec _).map g.op ≫ s x = s (X.classicalPointVertex v) →
          ∃ b : SSet.Edge x (X.classicalPointVertex v),
            pointMap (animatedAlgebras.piZero k) X.proj b = g) ∧
      (∀ y v (g : pointRing (animatedAlgebras.piZero k) Y.proj y ⟶
          pointRing (animatedAlgebras.piZero k) Y.proj (Y.classicalPointVertex v)),
        (algSpec _).map g.op ≫ t y = t (Y.classicalPointVertex v) →
          ∃ b : SSet.Edge y (Y.classicalPointVertex v),
            pointMap (animatedAlgebras.piZero k) Y.proj b = g) ∧
      (∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) X.proj (X.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ s (X.classicalPointVertex v) = σ) ∧
      (∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ Y₀),
        ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Y.proj (Y.classicalPointVertex v) ≅ S,
          (algSpec _).map j.hom.op ≫ t (Y.classicalPointVertex v) = σ) ∧
      ∀ x, t (f.hom.left.app _ x) =
        (algSpec _).map (eqToHom (pointRing_map f x).symm).op ≫ s x ≫ f₀ := by
  obtain ⟨s, hsv, hs, hfull, hsurj⟩ := exists_pointFunction_extends hX
  obtain ⟨t, htv, ht, hfull', hsurj'⟩ := exists_pointFunction_extends hY
  refine ⟨s, t, hs, ht, hfull, hfull', hsurj, hsurj', fun x => ?_⟩
  obtain ⟨c, a, ha, -⟩ := exists_toClassicalPoint X
  let π := animatedAlgebras.piZero k
  let S := algSpec (CommRingCat.of k)
  have hc : ∀ (w : Y.points _⦋0⦌), w = Y.classicalPointVertex ((classicalPointsMap f.hom).app _ (c x)) →
      ∀ h : pointRing π Y.proj w = pointRing π X.proj (X.classicalPointVertex (c x)),
        t w = S.map (eqToHom h.symm).op ≫ s (X.classicalPointVertex (c x)) ≫ f₀ := by
    rintro _ rfl h
    rw [htv, hsv]
    exact classicalPointFunction_map f hX hY hf (c x) h
  have hm := pointMap_map_edge f (a x)
  have hiso := ha x
  have hiso' : IsIso (pointMap π Y.proj ((a x).map f.hom.left) ≫
      eqToHom (pointRing_map f (X.classicalPointVertex (c x)))) := by
    rw [hm]
    infer_instance
  refine (cancel_epi (S.map (pointMap π Y.proj ((a x).map f.hom.left) ≫
    eqToHom (pointRing_map f (X.classicalPointVertex (c x)))).op)).1 ?_
  have hcancel : ∀ {A B : CommAlgCat.{u} k} (p : A = B) (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (r : S.obj (op B) ⟶ W), S.map (eqToHom p).op ≫ S.map (eqToHom p.symm).op ≫ r = r := by
    rintro A _ rfl W r
    simp only [eqToHom_refl, op_id]
    erw [S.map_id]
    simp
  conv_rhs => rw [hm, op_comp, Functor.map_comp, Category.assoc, hcancel (pointRing_map f x)]
  rw [op_comp, Functor.map_comp, Category.assoc, ht _ _ ((a x).map f.hom.left),
    hc _ (classicalPointVertex_map f (c x)).symm (pointRing_map f _), hcancel,
    ← hs _ _ (a x), Category.assoc]

end DerivedGeometry.Prestack

end
