/-
Tests for the action of scalars on 3-morphisms.
-/
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation
import Canon.Lemmas.HigherFusion.GappedBoundary.FullSub
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTransport
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.TensorCat.TC.ScalarValue.Sanity

/-!
# Tests for scalars among the 3-morphisms

* The product with the identity of the unit is the identity operation and composes on both sides;
  over a symmetric monoidal 3-fold Segal space the closed 2-morphisms of the unit have commuting
  endomorphisms, each endomorphism of the unit has one and only one product with every 3-morphism, a
  product by a composite is the successive product, and every endomorphism of an identity 2-morphism
  of the unit is such a product by one endomorphism, which is itself: the unit law.
* The label of the scalar `z` multiplies vectors by `z`; the labels of scalars multiply as the
  numbers and are all the endomorphisms of the identity of vector spaces, ends fixed; in every
  presentation so are their 3-morphisms.
* For every embedding of `Fus` each number is one scalar at each identity 2-morphism of the unit,
  each endomorphism there is the scalar of one number, and they compose as the numbers multiply, `1`
  being the identity. The number of an endomorphism that comes from `Fus` is the one in its label,
  and `z` times the identity of the identity of the unit is the number `z`. Every 3-morphism has one
  multiple by each number and successive multiples multiply. So a constant functor preserves
  multiples only at a zero object, some functor that is not zero preserves them, fully faithful at
  the identity of the unit, and between categories with biproducts two such functors that are
  equivalences differ by a linear functor, preserving sums too. For multiplication by numbers the
  functors linear in this sense are the linear functors of Mathlib.
-/

namespace HigherFusion.ScalarsTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat CellSeparation

section Closed

variable {U X : NUpleSimplicialSpace.{0} 3}

/-- Closed 2-morphisms relative to a map of fold Segal spaces form a Segal space. -/
theorem isNFoldSegal_closedTwo (u : U ⟶ X) (hU : IsNFoldSegal U) (hX : IsNFoldSegal X) :
    IsNFoldSegal (closedTwo u) :=
  isNFoldSegal_relHom _ (isNFoldSegal_relHom _ hU hU) (isNFoldSegal_relHom _ hU hX)

/-- With free ends inside a contractible diagram there is one 3-morphism between two closed
2-morphisms of that diagram. -/
theorem subsingleton_closedTwoZero (hU : IsNFoldSegal U)
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (e : U.Obj) (p q : hoCat (closedTwoZero U)) :
    Subsingleton (p ⟶ q) :=
  subsingleton_hom_of_contractible
    (isNFoldSegal_relHom _ (isNFoldSegal_relHom _ hU hU) (isNFoldSegal_relHom _ hU hU))
    (isWeakEquivalence_toUnit_relHom_id (objMap (toRelId U e e) (U.idHom e))
      (kanComplex_obj (isNFoldSegal_relHom _ hU hU))
      (isWeakEquivalence_toUnit_relHom_id e (kanComplex_obj hU) cU)) p q

variable (u : U ⟶ X) {e e' : U.Obj} (g g' : (U.homSpace e e').Obj)

/-- Over a weakly contractible source the 2-morphisms between images are, levelwise, the closed
ones. -/
theorem isWeakEquivalence_toClosedTwo (hU : IsNFoldSegal U) (hX : IsNFoldSegal X)
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (M : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toClosedTwo u g g').app M) := by
  have kU := kanComplex_obj hU
  have kX := kanComplex_obj hX
  unfold toClosedTwo
  rw [NatTrans.comp_app]
  exact (isWeakEquivalence_homSpaceToRelHom_app (homSpaceMap u e e') g g'
    (kanComplex_homSpace_obj kU e e') (kanComplex_homSpace_obj kX _ _)
    (fun L => isWeakEquivalence_toUnit_homSpace_obj kU e e' L.unop (cU _) (cU _)) M).comp
    (isWeakEquivalence_relHomMap_app _ _ _ (kanComplex_homSpace_obj kU e e')
      (kanComplex_homSpace_obj kX _ _) (kanComplex_obj (isNFoldSegal_relHom _ hU hU))
      (kanComplex_obj (isNFoldSegal_relHom _ hU hX))
      (isWeakEquivalence_homSpaceToRelHom_app (𝟙 U) e e' kU kU cU)
      (isWeakEquivalence_homSpaceToRelHom_app u e e' kU kX cU) M)

end Closed

/-- A faithful second map does not hide differences. -/
theorem map_eq_of_map_comp_eq {P Q R : NUpleSimplicialSpace.{0} 1} (m : P ⟶ Q) (n : Q ⟶ R)
    (hn : (hoCat.map n).Faithful) {c d : hoCat P} {t t' : c ⟶ d}
    (H : (hoCat.map (m ≫ n)).map t = (hoCat.map (m ≫ n)).map t') :
    (hoCat.map m).map t = (hoCat.map m).map t' := by
  have E₁ := Functor.congr_hom (hoCat.map_comp m n) t
  have E₂ := Functor.congr_hom (hoCat.map_comp m n) t'
  simp only [Functor.comp_map] at E₁ E₂
  have E := E₁.symm.trans (H.trans E₂)
  exact (hoCat.map n).map_injective ((cancel_mono _).1 ((cancel_epi _).1 E))

section Ends

variable {X Y Z U : NUpleSimplicialSpace.{0} 3} {a b : X.Obj} {f f' : (X.homSpace a b).Obj}

/-- Naming the ends of the images changes nothing: morphisms with equal images stay so. -/
theorem map_twoHomMap_eq (m : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap m a = a') (hb : objMap m b = b')
    {k k' : (Y.homSpace a' b').Obj} (hk : objMap (homSpaceMapOfEq m ha hb) f = k)
    (hk' : objMap (homSpaceMapOfEq m ha hb) f' = k') {p q : hoCat ((X.homSpace a b).homSpace f f')}
    {t t' : p ⟶ q} (H : (hoCat.map (twoHomMap m ha hb hk hk')).map t =
      (hoCat.map (twoHomMap m ha hb hk hk')).map t') :
    (hoCat.map (twoHomMap (f := f) (f' := f') m rfl rfl rfl rfl)).map t =
      (hoCat.map (twoHomMap m rfl rfl rfl rfl)).map t' := by
  subst ha hb hk hk'
  exact H

/-- A morphism between named images is one between the images. -/
theorem exists_of_twoHomMap (m : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap m a = a')
    (hb : objMap m b = b') {k k' : (Y.homSpace a' b').Obj}
    (hk : objMap (homSpaceMapOfEq m ha hb) f = k) (hk' : objMap (homSpaceMapOfEq m ha hb) f' = k')
    {p q : hoCat ((X.homSpace a b).homSpace f f')}
    (ψ : (hoCat.map (twoHomMap m ha hb hk hk')).obj p ⟶
      (hoCat.map (twoHomMap m ha hb hk hk')).obj q) :
    ∃ ψ₀ : (hoCat.map (twoHomMap (f := f) (f' := f') m rfl rfl rfl rfl)).obj p ⟶
        (hoCat.map (twoHomMap m rfl rfl rfl rfl)).obj q,
      ∀ s, (hoCat.map (twoHomMap m rfl rfl rfl rfl)).map s = ψ₀ →
        (hoCat.map (twoHomMap m ha hb hk hk')).map s = ψ := by
  subst ha hb hk hk'
  exact ⟨ψ, fun _ hs => hs⟩

/-- The identity between named images is one between the images. -/
theorem exists_of_twoHomMap_id (m : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap m a = a')
    (hb : objMap m b = b') {k k' : (Y.homSpace a' b').Obj}
    (hk : objMap (homSpaceMapOfEq m ha hb) f = k) (hk' : objMap (homSpaceMapOfEq m ha hb) f' = k')
    (p : hoCat ((X.homSpace a b).homSpace f f')) :
    ∃ τ : (hoCat.map (twoHomMap (f := f) (f' := f') m rfl rfl rfl rfl)).obj p ⟶
        (hoCat.map (twoHomMap m rfl rfl rfl rfl)).obj p,
      ∀ s, (hoCat.map (twoHomMap m rfl rfl rfl rfl)).map s = τ →
        (hoCat.map (twoHomMap m ha hb hk hk')).map s = 𝟙 _ :=
  exists_of_twoHomMap m ha hb hk hk' (𝟙 _)

/-- Lifts along two maps do not depend on the names of the ends of their images. -/
theorem hasLifts_twoHomMap {D : Type} [Category.{0} D] {k : (X.homSpace a a).Obj}
    {S : D ⥤ hoCat ((X.homSpace a a).homSpace k k)} (r : X ⟶ Y) (q : X ⟶ Z) {g : D}
    {a' : Y.Obj} (hr : objMap r a = a') {k' : (Y.homSpace a' a').Obj}
    (hk' : objMap (homSpaceMapOfEq r hr hr) k = k') {a'' : Z.Obj} (hq : objMap q a = a'')
    {k'' : (Z.homSpace a'' a'').Obj} (hk'' : objMap (homSpaceMapOfEq q hq hq) k = k'')
    (H : UnitTransport.HasLifts S
      (hoCat.map (homSpaceMap (homSpaceMap r a a) k k))
      (hoCat.map (homSpaceMap (homSpaceMap q a a) k k)) g) :
    UnitTransport.HasLifts S (hoCat.map (twoHomMap r hr hr hk' hk'))
      (hoCat.map (twoHomMap q hq hq hk'' hk'')) g := by
  subst hr hq hk' hk''
  simp only [twoHomMap, ← homSpaceMapOfEq_rfl] at H ⊢
  exact H

variable {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ U} {u : U ⟶ Z}

/-- Over a weakly contractible source the side factor separates what the side map separates. -/
theorem map_eq_of_sideFactor_eq (h : p ≫ q = r ≫ u) (hU : IsNFoldSegal U) (hZ : IsNFoldSegal Z)
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    {c d : hoCat ((Y.homSpace (objMap p a) (objMap p b)).homSpace (objMap (homSpaceMap p a b) f)
      (objMap (homSpaceMap p a b) f'))} {t t' : c ⟶ d}
    (H : (hoCat.map (sideFactor h)).map t = (hoCat.map (sideFactor h)).map t') :
    (hoCat.map (twoHomMap q rfl rfl rfl rfl)).map t =
      (hoCat.map (twoHomMap q rfl rfl rfl rfl)).map t' := by
  refine map_twoHomMap_eq q (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h)
    (objMap_homSpaceMap_square h f) (objMap_homSpaceMap_square h f') ?_
  exact map_eq_of_map_comp_eq _ (toClosedTwo u (objMap (homSpaceMap r a b) f)
    (objMap (homSpaceMap r a b) f')) (faithful_hoCatMap _ ((hZ.homSpace _ _).homSpace _ _)
      (isNFoldSegal_closedTwo _ hU hZ) (isWeakEquivalence_toClosedTwo _ _ _ hU hZ cU)) H

end Ends

section Product

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- Composing a map of spans with a retraction returns the morphism. -/
theorem retract_map {s : C.obj (1 : ℕ) ⟶ C.obj (2 : ℕ)} {r : C.obj (2 : ℕ) ⟶ C.obj (1 : ℕ)}
    (hr : s ≫ r = 𝟙 _) (η : g ⟶ h) :
    (hoCat.map (twoHomRetract hr)).map ((hoCat.map (twoHomImage s f f')).map η) =
      eqToHom (twoHomRetract_obj hr g) ≫ η ≫ eqToHom (twoHomRetract_obj hr h).symm :=
  Functor.congr_hom ((hoCat.map_comp _ _).symm.trans
    ((congrArg hoCat.map (twoHomImage_comp_twoHomRetract hr)).trans (hoCat.map_id _))) η

/-- Every 3-morphism is the product of itself with the identity of an endomorphism of the unit. -/
theorem isUnitMultiple_id {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g) ≅ a) (η : g ⟶ h) :
    IsUnitMultiple (𝟙 a) η η := by
  refine ⟨(hoCat.map (twoHomImage (C.map inclSecond) f f')).map η, retract_map _ η,
    retract_map _ η, (hoCat.map (zeroFactor (C.map toZeroHom) f f')).map η, i, ?_⟩
  have e := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_sideFactor (map_inclSecond_comp_segalMorphism_zero C))).trans
      (hoCat.map_comp _ _))) η
  simpa using e

/-- The product with `φ` commutes with composition on the right. -/
theorem isUnitMultiple_comp {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ)
    {l : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (k : h ⟶ l) :
    IsUnitMultiple φ (η ≫ k) (θ ≫ k) := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  refine ⟨t ≫ (hoCat.map (twoHomImage (C.map inclSecond) f f')).map k, ?_, ?_,
    ρ ≫ (hoCat.map (zeroFactor (C.map toZeroHom) f f')).map k, i, ?_⟩
  · rw [Functor.map_comp, h₁, retract_map]
    simp
  · rw [Functor.map_comp, h₂, retract_map]
    simp
  · have e := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (twoHomImage_comp_sideFactor (map_inclSecond_comp_segalMorphism_zero C))).trans
        (hoCat.map_comp _ _))) k
    simp only [Functor.comp_map] at e
    rw [Functor.map_comp, h₃, e]
    simp

/-- The product does not change when the endomorphism of the unit is conjugated. -/
theorem isUnitMultiple_conj {a b : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) (j : b ≅ a) :
    IsUnitMultiple (j.hom ≫ φ ≫ j.inv) η θ := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  refine ⟨t, h₁, h₂, ρ, i ≪≫ j.symm, ?_⟩
  simpa using h₃

/-- The values at `⟨2⟩` and at `⟨0⟩` of a symmetric monoidal 3-fold Segal space separate the
3-morphisms over `⟨2⟩` by their second Segal image and their unit factor. -/
theorem eq_of_retract_eq_of_sideFactor_eq (hC : IsSymmetricMonoidal C)
    {p q : hoCat (((C.obj (2 : ℕ)).homSpace (objMap (C.map inclSecond) x)
      (objMap (C.map inclSecond) y)).homSpace (objMap (homSpaceMap (C.map inclSecond) x y) f)
        (objMap (homSpaceMap (C.map inclSecond) x y) f'))} {t t' : p ⟶ q}
    (h₁ : (hoCat.map (twoHomRetract
      (map_inclSecond_comp C inclSecond_comp_segalMorphism_one))).map t =
      (hoCat.map (twoHomRetract
        (map_inclSecond_comp C inclSecond_comp_segalMorphism_one))).map t')
    (h₂ : (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).map t =
      (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).map t') : t = t' := by
  have hS := hC.1
  let r : Fin 2 → (C.obj (2 : ℕ) ⟶ C.obj (1 : ℕ)) := fun β =>
    C.map (SegalGamma.segalMorphism 2 β)
  let r₁ := fun β => homSpaceMapOfEq (r β) (x := objMap (C.map inclSecond) x)
    (y := objMap (C.map inclSecond) y) rfl rfl
  let r₂ := fun β => homSpaceMapOfEq (r₁ β)
    (x := objMap (homSpaceMap (C.map inclSecond) x y) f)
    (y := objMap (homSpaceMap (C.map inclSecond) x y) f') rfl rfl
  refine eq_of_forall_map_eq r₂ (((hS (2 : ℕ)).homSpace _ _).homSpace _ _)
    (fun _ => (((hS (1 : ℕ)).homSpace _ _).homSpace _ _))
    (isWeakEquivalence_pi_lift_homSpaceMapOfEq r₁ (fun _ => rfl) (fun _ => rfl)
      ((hS (2 : ℕ)).homSpace _ _) (fun _ => (hS (1 : ℕ)).homSpace _ _)
      (isWeakEquivalence_pi_lift_homSpaceMapOfEq r (fun _ => rfl) (fun _ => rfl) (hS (2 : ℕ))
        (fun _ => hS (1 : ℕ)) (hC.2 2))) ?_
  rw [Fin.forall_fin_two]
  exact ⟨map_eq_of_sideFactor_eq (map_inclSecond_comp_segalMorphism_zero C) (hS (0 : ℕ))
    (hS (1 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero h₂, map_twoHomMap_eq _ _ _ _ _ h₁⟩

/-- In a symmetric monoidal 3-fold Segal space only `η` is the product of `η` with the identity of
an endomorphism of the unit: the ends of the unit factor are not free. -/
theorem eq_of_isUnitMultiple_id (hC : IsSymmetricMonoidal C)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {η θ : g ⟶ h}
    (H : IsUnitMultiple (𝟙 a) η θ) : θ = η := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  have hρ : ρ = (hoCat.map (zeroFactor (C.map toZeroHom) f f')).map η :=
    (subsingleton_closedTwoZero (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero
      (objMap (C.map toZeroHom) x) _ _).elim _ _
  have e := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_sideFactor (map_inclSecond_comp_segalMorphism_zero C))).trans
      (hoCat.map_comp _ _))) η
  simp only [Functor.comp_map] at e
  have ht : t = (hoCat.map (twoHomImage (C.map inclSecond) f f')).map η :=
    eq_of_retract_eq_of_sideFactor_eq hC (h₁.trans (retract_map _ η).symm) (by
      rw [h₃, e, hρ]
      simp)
  rw [ht, retract_map] at h₂
  exact ((cancel_mono _).1 ((cancel_epi _).1 h₂)).symm

/-- Over a 2-morphism isomorphic to the identity of an identity at the unit, a morphism over `⟨2⟩`
with trivial second Segal image is named by its fold, and every endomorphism is such a fold. -/
theorem existsUnique_lift (hC : IsSymmetricMonoidal C)
    {e : (C.obj (0 : ℕ)).Obj} {z : (C.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((C.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((C.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((C.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((C.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    (θ : hoCat.mk v ⟶ hoCat.mk v) :
    ∃! t : (hoCat.map (twoHomImage (C.map inclSecond) k k)).obj (hoCat.mk v) ⟶
        (hoCat.map (twoHomImage (C.map inclSecond) k k)).obj (hoCat.mk v),
      (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one))).map t =
          eqToHom (twoHomRetract_obj _ _) ≫ 𝟙 _ ≫ eqToHom (twoHomRetract_obj _ _).symm ∧
        (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_foldMorphism))).map t =
          eqToHom (twoHomRetract_obj _ _) ≫ θ ≫ eqToHom (twoHomRetract_obj _ _).symm := by
  have H := UnitTransport.hasLifts_unit_cell hC hz hk i
  have hL := hasLifts_twoHomMap (S := hoCat.map (twoHomImage (C.map inclSecond) k k))
    (g := hoCat.mk v) (C.map (SegalGamma.segalMorphism 2 1)) (C.map foldMorphism)
    (objMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) z)
    (objMap_homSpaceMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) k)
    (objMap_retract (map_inclSecond_comp C inclSecond_comp_foldMorphism) z)
    (objMap_homSpaceMap_retract (map_inclSecond_comp C inclSecond_comp_foldMorphism) k) (by
      simp only [twoHomImage, twoHomMap, ← homSpaceMapOfEq_rfl] at H ⊢
      exact H)
  have he : eqToHom (twoHomRetract_obj (map_inclSecond_comp C
      inclSecond_comp_segalMorphism_one) (hoCat.mk v)) ≫ 𝟙 _ ≫
        eqToHom (twoHomRetract_obj _ (hoCat.mk v)).symm = 𝟙 _ := by
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  obtain ⟨t, ⟨hr, hq⟩, hu⟩ := hL (eqToHom (twoHomRetract_obj
      (map_inclSecond_comp C inclSecond_comp_foldMorphism) (hoCat.mk v)) ≫ θ ≫
    eqToHom (twoHomRetract_obj
      (map_inclSecond_comp C inclSecond_comp_foldMorphism) (hoCat.mk v)).symm)
  exact ⟨t, ⟨hr.trans he.symm, hq⟩, fun t' ht' => hu t' ⟨ht'.1.trans he, ht'.2⟩⟩

/-- A product with an endomorphism of the unit is again the product of the identity: every
endomorphism of a 2-morphism isomorphic to the identity of an identity at the unit comes from the
unit. -/
theorem exists_isUnitMultiple_of_unit_cell (hC : IsSymmetricMonoidal C)
    {e : (C.obj (0 : ℕ)).Obj} {z : (C.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((C.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((C.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((C.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((C.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    (θ : hoCat.mk v ⟶ hoCat.mk v) :
    ∃ (a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))) (φ : a ⟶ a),
      IsUnitMultiple φ (𝟙 (hoCat.mk v)) θ := by
  obtain ⟨t, ⟨hr, hq⟩, -⟩ := existsUnique_lift hC hz hk i θ
  refine ⟨_, eqToHom (sideFactor_obj _ _).symm ≫
      (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).map t ≫
        eqToHom (sideFactor_obj _ _),
    t, hr, hq, 𝟙 _, Iso.refl _, ?_⟩
  simp

end Product

section Vect

/-- The label of a scalar is the scalar transformation of the identity functor of vector spaces
by which values of field theories on closed 3-manifolds are read. -/
theorem scalarLabel_eq_scalar (z : ℂ) :
    scalarLabel z =
      TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect ℂ)) z := by
  rfl

/-- The label of `z` multiplies every vector by `z`. -/
theorem scalarLabel_apply (z : ℂ) (V : FGModuleCat.{0} ℂ) (v : V) :
    ((scalarLabel z).1.app V).hom.hom v = z • v :=
  rfl

/-- The label of `1` is the identity and the labels compose as the scalars multiply. -/
theorem scalarLabel_one_and_mul :
    scalarLabel 1 = 𝟙 _ ∧ ∀ z w : ℂ, scalarLabel z ≫ scalarLabel w = scalarLabel (z * w) := by
  refine ⟨?_, fun z w => ?_⟩
  · rw [scalarLabel_eq_scalar, TCPresentation.IsScalarValue.scalar_one]
  · rw [scalarLabel_eq_scalar, scalarLabel_eq_scalar, scalarLabel_eq_scalar,
      TCPresentation.IsScalarValue.scalar_mul]

/-- Distinct scalars have distinct labels and every transformation of the identity functor of
vector spaces is the label of a scalar. -/
theorem scalarLabel_bijective : Function.Bijective scalarLabel := by
  refine ⟨fun z w h => TCPresentation.IsScalarValue.scalar_injective_vect ?_, fun η => ?_⟩
  · rw [← scalarLabel_eq_scalar, ← scalarLabel_eq_scalar, h]
  · obtain ⟨z, hz, -⟩ := TCPresentation.IsScalarValue.existsUnique_scalar_eq η
    exact ⟨z, by rw [scalarLabel_eq_scalar, hz]⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The scalar `1` of vector spaces is the identity 3-morphism. -/
theorem vectScalar_one : vectScalar P 1 = 𝟙 _ := by
  unfold vectScalar
  rw [scalarLabel_one_and_mul.1]
  exact (hoCat.homMk_eq_of_isEquivalentObj (P.three_id _)).trans (hoCat.homMk_idHom _)

/-- The scalars of vector spaces compose as they multiply. -/
theorem vectScalar_comp (z w : ℂ) :
    vectScalar P z ≫ vectScalar P w = vectScalar P (z * w) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := P.three_comp (scalarLabel z) (scalarLabel w)
  rw [scalarLabel_one_and_mul.2] at h₃
  exact ((congrArg₂ (· ≫ ·) (hoCat.homMk_eq_of_isEquivalentObj h₁).symm
    (hoCat.homMk_eq_of_isEquivalentObj h₂).symm).trans (hoCat.homMk_comp t)).trans
      (hoCat.homMk_eq_of_isEquivalentObj h₃)

/-- Distinct scalars are distinct 3-morphisms: the ends are not free. -/
theorem vectScalar_injective : Function.Injective (vectScalar P) := fun z w h => by
  have hX := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete
    (P.obj (FinTensorCat.vect ℂ)) (P.obj (FinTensorCat.vect ℂ)))
    (P.one (FinBimodCat.regular _)) (P.one (FinBimodCat.regular _))
  exact scalarLabel_bijective.1 (P.three_injective _ _
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _) _ _).2
      (π₀_mk_eq_of_homMk_eq hX h)))

/-- Every 3-endomorphism of the identity of the identity of vector spaces is a scalar. -/
theorem vectScalar_surjective : Function.Surjective (vectScalar P) := fun φ => by
  have hX := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete
    (P.obj (FinTensorCat.vect ℂ)) (P.obj (FinTensorCat.vect ℂ)))
    (P.one (FinBimodCat.regular _)) (P.one (FinBimodCat.regular _))
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 φ
  obtain ⟨η, hη⟩ := P.three_surjective a
  obtain ⟨z, rfl⟩ := scalarLabel_bijective.2 η
  exact ⟨z, hoCat.homMk_eq_of_isEquivalentObj hη⟩

/-- The 3-morphism that `z` labels is the one labelled by multiplication of every vector by
`z`. -/
theorem vectScalar_apply (z : ℂ) :
    (∀ (V : FGModuleCat.{0} ℂ) (v : V), ((scalarLabel z).1.app V).hom.hom v = z • v) ∧
      ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A),
        vectScalar P z = hoCat.homMk (P.three (scalarLabel z)) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

end Vect

section Square

variable {n : ℕ}

/-- Keeping the ends commutes with the maps of a commuting square. -/
theorem homSpaceToRelHom_comp_relHomMap {U X U' X' : NUpleSimplicialSpace.{0} (n + 1)}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e e' : U.Obj) :
    homSpaceToRelHom u e e' ≫ relHomMap a b h =
      homSpaceMapOfEq b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h) ≫
        homSpaceToRelHom u' (objMap a e) (objMap a e') := by
  unfold homSpaceToRelHom relHomMap homSpaceMapOfEq
  erw [hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  apply hoPullbackFunctor.map_congr
  · simp
  · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp

variable {U X U' X' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U')
  (b : X ⟶ X') (h : u ≫ b = a ≫ u') {e e' : U.Obj} (g g' : (U.homSpace e e').Obj)

/-- Closed 2-morphisms are natural in the square. -/
theorem toClosedTwo_comp_closedTwoMap :
    toClosedTwo u g g' ≫ closedTwoMap a b h =
      twoHomMap b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
          (objMap_homSpaceMap_square h g) (objMap_homSpaceMap_square h g') ≫
        toClosedTwo u' (objMap (homSpaceMap a e e') g) (objMap (homSpaceMap a e e') g') := by
  have hsq : homSpaceMap u e e' ≫ homSpaceMapOfEq b (congrArg (fun t => objMap t e) h)
      (congrArg (fun t => objMap t e') h) =
      homSpaceMap a e e' ≫ homSpaceMap u' (objMap a e) (objMap a e') := by
    ext1
    ext1 K
    have key : ∀ {v v' : U ⟶ X'} (_ : v = v') {c d : X'.Obj} (hx : objMap v e = c)
        (hy : objMap v e' = d) (hx' : objMap v' e = c) (hy' : objMap v' e' = d),
        homSpaceMapOfEq v hx hy = homSpaceMapOfEq v' hx' hy' := by
      intro v v' hv c d hx hy hx' hy'
      subst hv
      rfl
    have e₁ := homSpaceMapOfEq_comp u b (x := e) (y := e') rfl rfl
      (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
      (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
    have e₂ := homSpaceMapOfEq_comp a u' (x := e) (y := e') rfl rfl rfl rfl rfl rfl
    exact congrArg (fun t => t.app K)
      (e₁.symm.trans ((key h _ _ rfl rfl).trans e₂))
  unfold toClosedTwo closedTwoMap twoHomMap
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ relHomMap (toRelId U' (objMap a e) (objMap a e'))
      (homSpaceToRelHom u' (objMap a e) (objMap a e'))
      (homSpaceMap_comp_homSpaceToRelHom u' (objMap a e) (objMap a e')))
    (homSpaceToRelHom_comp_relHomMap (homSpaceMap a e e')
      (homSpaceMapOfEq b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h))
      hsq g g')).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (relHomMap_comp _ _ _ _ _ _).symm.trans (Eq.trans ?_ (relHomMap_comp _ _ _ _ _ _))
  apply relHomMap_congr
  · exact (homSpaceToRelHom_comp_relHomMap a a (by simp) e e').trans (by rfl)
  · exact homSpaceToRelHom_comp_relHomMap a b h e e'

/-- The map of closed 2-morphisms of the identity square is the identity. -/
theorem closedTwoMap_id (hid : u ≫ 𝟙 X = 𝟙 U ≫ u) : closedTwoMap (𝟙 U) (𝟙 X) hid = 𝟙 _ := by
  unfold closedTwoMap
  refine (relHomMap_congr _ (relHomMap_id (𝟙 U)) (relHomMap_id u)).trans ?_
  exact relHomMap_id _

/-- So is that of a square of maps equal to identities. -/
theorem closedTwoMap_eq_id {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {a : U ⟶ U} {b : X ⟶ X}
    (ha : a = 𝟙 U) (hb : b = 𝟙 X) (h : u ≫ b = a ≫ u) : closedTwoMap a b h = 𝟙 _ := by
  subst ha hb
  exact closedTwoMap_id h

/-- Through the identity of a functor out of `Γ` closed 2-morphisms and their 3-morphisms are
unchanged. -/
theorem hoCatMap_closedTwoMap_id (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    hoCat.map (closedTwoMap ((𝟙 A : A ⟶ A).app (0 : ℕ)) ((𝟙 A : A ⟶ A).app (1 : ℕ))
      ((𝟙 A : A ⟶ A).naturality (SegalGamma.unitHom (1 : ℕ)))) = 𝟭 _ := by
  rw [closedTwoMap_eq_id (u := A.map (SegalGamma.unitHom (1 : ℕ))) (NatTrans.id_app A _)
    (NatTrans.id_app A _)]
  exact hoCat.map_id _

end Square

section Faces

variable {X Y Z : NUpleSimplicialSpace.{0} 3}

/-- A Dwyer–Kan equivalence is one on the spaces of arrows. -/
theorem isDwyerKanEquivalence_homSpaceMap {n : ℕ} {P Q : NUpleSimplicialSpace.{0} (n + 1)}
    (f : P ⟶ Q) (h : IsDwyerKanEquivalence f) (a b : P.Obj) :
    IsDwyerKanEquivalence (homSpaceMap f a b) :=
  h.2 a b

/-- A map of 1-fold Segal spaces that is a weak equivalence on arrows is fully faithful on
homotopy categories. -/
theorem full_and_faithful_of_arrows {P Q : NUpleSimplicialSpace.{0} 1} (f : P ⟶ Q)
    (hP : IsNFoldSegal P) (hQ : IsNFoldSegal Q)
    (h : ∀ c d, IsWeakEquivalence ((homSpaceMap f c d).app (op (zeroIndex 0)))) :
    (hoCat.map f).Full ∧ (hoCat.map f).Faithful :=
  CobordismLow.DualLink.full_and_faithful_hoCatMap f (isSegalSpace_zeroSlice hP)
    (isSegalSpace_zeroSlice hQ) h

/-- A map that is fully faithful between two objects is fully faithful on the 3-morphisms between
2-morphisms between them. -/
theorem full_and_faithful_twoHomMap_of_isDwyerKan (f : X ⟶ Y) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) {a b : X.Obj} (hf : IsDwyerKanEquivalence (homSpaceMap f a b))
    {a' b' : Y.Obj} (ha : objMap f a = a') (hb : objMap f b = b') {k k' : (X.homSpace a b).Obj}
    {l l' : (Y.homSpace a' b').Obj} (hk : objMap (homSpaceMapOfEq f ha hb) k = l)
    (hk' : objMap (homSpaceMapOfEq f ha hb) k' = l') :
    (hoCat.map (twoHomMap f ha hb hk hk')).Full ∧
      (hoCat.map (twoHomMap f ha hb hk hk')).Faithful := by
  subst ha hb hk hk'
  have hd : ∀ c d, IsWeakEquivalence
      ((homSpaceMap (homSpaceMap (homSpaceMap f a b) k k') c d).app (op (zeroIndex 0))) :=
    fun c d => isDwyerKanEquivalence_homSpaceMap (n := 0) _
      (isDwyerKanEquivalence_homSpaceMap (n := 1) _ hf k k') c d
  have e₁ : twoHomMap f (rfl : objMap f a = _) (rfl : objMap f b = _) (f := k) (f' := k') rfl rfl =
      homSpaceMap (homSpaceMap f a b) k k' := by
    simp only [twoHomMap, ← homSpaceMapOfEq_rfl]
  rw [e₁]
  have hP : IsNFoldSegal (n := 1) ((X.homSpace a b).homSpace k k') :=
    (hX.homSpace a b).homSpace k k'
  have hQ : IsNFoldSegal (n := 1) ((Y.homSpace (objMap f a) (objMap f b)).homSpace
      (objMap (homSpaceMap f a b) k) (objMap (homSpaceMap f a b) k')) :=
    (hY.homSpace _ _).homSpace _ _
  exact full_and_faithful_of_arrows (P := (X.homSpace a b).homSpace k k')
    (homSpaceMap (homSpaceMap f a b) k k') hP hQ hd

/-- A levelwise weak equivalence of 1-fold Segal spaces is fully faithful on homotopy
categories. -/
theorem full_and_faithful_of_levelwise {P Q : NUpleSimplicialSpace.{0} 1} (f : P ⟶ Q)
    (hP : IsNFoldSegal P) (hQ : IsNFoldSegal Q) (h : ∀ M, IsWeakEquivalence (f.app M)) :
    (hoCat.map f).Full ∧ (hoCat.map f).Faithful :=
  full_and_faithful_of_arrows f hP hQ fun c d =>
      isWeakEquivalence_homSpaceMap_app_of_isNFoldSegal (n := 0) hP hQ f h c d (op (zeroIndex 0))

/-- Any two closed 2-morphisms of a contractible diagram are isomorphic. -/
theorem nonempty_closedTwoZero_iso (hU : IsNFoldSegal X)
    (cU : ∀ M, IsWeakEquivalence (toUnit (X.obj M))) (e : X.Obj)
    (c c' : hoCat (closedTwoZero X)) : Nonempty (c ≅ c') := by
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 c
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 c'
  have h₁ := isNFoldSegal_relHom (𝟙 X) hU hU
  have hc := isWeakEquivalence_toUnit_relHom_id (objMap (toRelId X e e) (X.idHom e))
    (kanComplex_obj h₁) (isWeakEquivalence_toUnit_relHom_id e (kanComplex_obj hU) cU)
  have := kanComplex_obj (isNFoldSegal_relHom (𝟙 (relHom (𝟙 X))) h₁ h₁) (op (zeroIndex 1))
  exact HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_of_π₀_mk_eq _ (π₀_mk_eq_of_isWeakEquivalence_toUnit (hc _) a b)))

end Faces

section Change

variable {M A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Over a symmetric monoidal 3-fold Segal space every closed 2-morphism is, up to isomorphism,
a 2-morphism between the images of the identity of an object over `⟨0⟩`. -/
theorem exists_toClosedTwo_iso (hM : IsSymmetricMonoidal M) (e : (M.obj (0 : ℕ)).Obj)
    (m : hoCat (closedTwo (M.map (SegalGamma.unitHom (1 : ℕ))))) :
    ∃ p, Nonempty ((hoCat.map (toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ)))
      ((M.obj (0 : ℕ)).idHom e) ((M.obj (0 : ℕ)).idHom e))).obj p ≅ m) := by
  obtain ⟨d, rfl⟩ := hoCat.mk_bijective.2 m
  have hw := isWeakEquivalence_toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ)))
    ((M.obj (0 : ℕ)).idHom e) ((M.obj (0 : ℕ)).idHom e) (hM.1 (0 : ℕ)) (hM.1 (1 : ℕ))
    hM.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 1))
  obtain ⟨q, hq⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk d)
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
  have := kanComplex_obj (isNFoldSegal_closedTwo (M.map (SegalGamma.unitHom (1 : ℕ)))
    (hM.1 (0 : ℕ)) (hM.1 (1 : ℕ))) (op (zeroIndex 1))
  exact ⟨hoCat.mk q, HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj
    (isEquivalentObj_of_nonempty_edge _
      (nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans hq)))⟩

/-- A map carries the closed identity of the identity of an object over `⟨0⟩` to one that comes
from the unit. -/
theorem exists_unit_obj (β : M ⟶ A) (e : (M.obj (0 : ℕ)).Obj) :
    ∃ c', (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
        (β.naturality (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ))) ((M.obj (0 : ℕ)).idHom e)
        ((M.obj (0 : ℕ)).idHom e))).obj
          ((hoCat.map (twoHomImage (M.map (SegalGamma.unitHom (1 : ℕ))) ((M.obj (0 : ℕ)).idHom e)
            ((M.obj (0 : ℕ)).idHom e))).obj
              (hoCat.mk (((M.obj (0 : ℕ)).homSpace e e).idHom ((M.obj (0 : ℕ)).idHom e))))) =
        (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c' := by
  let g := (M.obj (0 : ℕ)).idHom e
  let gA := objMap (homSpaceMap (β.app (0 : ℕ)) e e) g
  let w := hoCat.mk (((M.obj (0 : ℕ)).homSpace e e).idHom g)
  have hnat := β.naturality (SegalGamma.unitHom (1 : ℕ))
  have e₀ := Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (toClosedTwo_comp_closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) hnat g g)).trans
      (hoCat.map_comp _ _)))
    ((hoCat.map (twoHomImage (M.map (SegalGamma.unitHom (1 : ℕ))) g g)).obj w)
  have e₁ := Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomMap_square hnat (f := g) (f' := g))).trans (hoCat.map_comp _ _))) w
  have e₂ := Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA)).trans
      (hoCat.map_comp _ _))) ((hoCat.map (twoHomMap (β.app (0 : ℕ)) rfl rfl rfl rfl)).obj w)
  exact ⟨_, e₀.trans ((congrArg (hoCat.map
    (toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA)).obj e₁).trans e₂)⟩

/-- A map that is full on the 2-morphisms of `⟨1⟩` at the unit reaches every endomorphism of the
unit of its target, up to conjugation. -/
theorem exists_closedTwoMap_eq (hM : IsSymmetricMonoidal M) (hA : IsSymmetricMonoidal A)
    (α : M ⟶ A)
    (hα : ∀ {x x' : (M.obj (1 : ℕ)).Obj} {y y' : (A.obj (1 : ℕ)).Obj}
      (hx : objMap (α.app (1 : ℕ)) x = y) (hx' : objMap (α.app (1 : ℕ)) x' = y')
      {k k' : ((M.obj (1 : ℕ)).homSpace x x').Obj} {l l' : ((A.obj (1 : ℕ)).homSpace y y').Obj}
      (hk : objMap (homSpaceMapOfEq (α.app (1 : ℕ)) hx hx') k = l)
      (hk' : objMap (homSpaceMapOfEq (α.app (1 : ℕ)) hx hx') k' = l'),
      (hoCat.map (twoHomMap (α.app (1 : ℕ)) hx hx' hk hk')).Full)
    {c : hoCat (closedTwoZero (A.obj (0 : ℕ)))}
    (φ : (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
      (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c) :
    ∃ (m : hoCat (closedTwo (M.map (SegalGamma.unitHom (1 : ℕ))))) (ψ : m ⟶ m)
      (i : (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c ≅
        (hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ)) (α.naturality _))).obj m),
      φ = i.hom ≫ (hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ))
        (α.naturality _))).map ψ ≫ i.inv ∧
      ∀ {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (β : M ⟶ D), ∃ c',
        (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) (β.naturality _))).obj m =
          (hoCat.map (closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ))))).obj c' := by
  obtain ⟨u, -⟩ := (hM.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
  let g := (M.obj (0 : ℕ)).idHom e
  let gA := objMap (homSpaceMap (α.app (0 : ℕ)) e e) g
  have hnat := α.naturality (SegalGamma.unitHom (1 : ℕ))
  let τ := toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ))) g g
  let σ := twoHomMap (α.app (1 : ℕ)) (congrArg (fun t => objMap t e) hnat)
    (congrArg (fun t => objMap t e) hnat) (objMap_homSpaceMap_square hnat g)
    (objMap_homSpaceMap_square hnat g)
  let τA := toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA
  let o := (hoCat.map (twoHomImage (M.map (SegalGamma.unitHom (1 : ℕ))) g g)).obj
    (hoCat.mk (((M.obj (0 : ℕ)).homSpace e e).idHom g))
  have hσ : (hoCat.map σ).Full :=
    hα (congrArg (fun t => objMap t e) hnat) (congrArg (fun t => objMap t e) hnat)
    (objMap_homSpaceMap_square hnat g) (objMap_homSpaceMap_square hnat g)
  have hτA : (hoCat.map τA).Full := (full_and_faithful_of_levelwise τA
    (((hA.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
    (isNFoldSegal_closedTwo _ (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ)))
    (isWeakEquivalence_toClosedTwo _ gA gA (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ))
      hA.isWeakEquivalence_toUnit_obj_zero)).1
  have hF : hoCat.map τ ⋙ hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ)) hnat) =
      hoCat.map σ ⋙ hoCat.map τA :=
    ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map
      (toClosedTwo_comp_closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ)) hnat g g))).trans
        (hoCat.map_comp _ _)
  obtain ⟨c', hc'⟩ := exists_unit_obj α e
  obtain ⟨j⟩ := nonempty_closedTwoZero_iso (hA.1 (0 : ℕ)) hA.isWeakEquivalence_toUnit_obj_zero
    (objMap (α.app (0 : ℕ)) e) c c'
  let i := (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫
    eqToIso ((Functor.congr_obj hF o).symm.trans hc').symm
  obtain ⟨t₁, ht₁⟩ := hτA.map_surjective (i.inv ≫ φ ≫ i.hom)
  obtain ⟨t, ht₂⟩ := hσ.map_surjective t₁
  have ht : (hoCat.map σ ⋙ hoCat.map τA).map t = i.inv ≫ φ ≫ i.hom :=
    (congrArg (hoCat.map τA).map ht₂).trans ht₁
  refine ⟨(hoCat.map τ).obj o, (hoCat.map τ).map t, i ≪≫ eqToIso (Functor.congr_obj hF o).symm,
    ?_, fun β => exists_unit_obj β e⟩
  have e₃ := Functor.congr_hom hF t
  simp only [Functor.comp_map] at e₃ ht
  rw [e₃, ht]
  simp

/-- A map that is faithful on the 2-morphisms of `⟨1⟩` at the unit is faithful on the endomorphisms
of the unit. -/
theorem faithful_closedTwoMap (hM : IsSymmetricMonoidal M) (hA : IsSymmetricMonoidal A)
    (β : M ⟶ A)
    (hβ : ∀ {x x' : (M.obj (1 : ℕ)).Obj} {y y' : (A.obj (1 : ℕ)).Obj}
      (hx : objMap (β.app (1 : ℕ)) x = y) (hx' : objMap (β.app (1 : ℕ)) x' = y')
      {k k' : ((M.obj (1 : ℕ)).homSpace x x').Obj} {l l' : ((A.obj (1 : ℕ)).homSpace y y').Obj}
      (hk : objMap (homSpaceMapOfEq (β.app (1 : ℕ)) hx hx') k = l)
      (hk' : objMap (homSpaceMapOfEq (β.app (1 : ℕ)) hx hx') k' = l'),
      (hoCat.map (twoHomMap (β.app (1 : ℕ)) hx hx' hk hk')).Faithful) :
    (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
      (β.naturality (SegalGamma.unitHom (1 : ℕ))))).Faithful where
  map_injective {p q t t'} H := by
    obtain ⟨u, -⟩ := (hM.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
      (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
    obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
    let g := (M.obj (0 : ℕ)).idHom e
    have hnat := β.naturality (SegalGamma.unitHom (1 : ℕ))
    let τ := toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ))) g g
    let gA := objMap (homSpaceMap (β.app (0 : ℕ)) e e) g
    have := (full_and_faithful_of_levelwise τ (((hM.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
      (isNFoldSegal_closedTwo _ (hM.1 (0 : ℕ)) (hM.1 (1 : ℕ)))
      (isWeakEquivalence_toClosedTwo _ g g (hM.1 (0 : ℕ)) (hM.1 (1 : ℕ))
        hM.isWeakEquivalence_toUnit_obj_zero)).1
    have hτA : (hoCat.map (toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA)).Faithful :=
      (full_and_faithful_of_levelwise
      (toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA)
      (((hA.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
      (isNFoldSegal_closedTwo _ (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ)))
      (isWeakEquivalence_toClosedTwo _ gA gA (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ))
        hA.isWeakEquivalence_toUnit_obj_zero)).2
    have hβσ : (hoCat.map (twoHomMap (β.app (1 : ℕ)) (congrArg (fun t => objMap t e) hnat)
        (congrArg (fun t => objMap t e) hnat) (objMap_homSpaceMap_square hnat g)
        (objMap_homSpaceMap_square hnat g))).Faithful := hβ (congrArg (fun t => objMap t e) hnat)
          (congrArg (fun t => objMap t e) hnat)
      (objMap_homSpaceMap_square hnat g) (objMap_homSpaceMap_square hnat g)
    obtain ⟨p', ⟨i⟩⟩ := exists_toClosedTwo_iso hM e p
    obtain ⟨q', ⟨j⟩⟩ := exists_toClosedTwo_iso hM e q
    obtain ⟨s, hs⟩ := (hoCat.map τ).map_surjective (i.hom ≫ t ≫ j.inv)
    obtain ⟨s', hs'⟩ := (hoCat.map τ).map_surjective (i.hom ≫ t' ≫ j.inv)
    have hF := ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map
      (toClosedTwo_comp_closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) hnat g g))).trans
        (hoCat.map_comp _ _)
    have hss : s = s' := by
      refine hβσ.map_injective (hτA.map_injective
        (by
          have e₁ := Functor.congr_hom hF.symm s
          have e₂ := Functor.congr_hom hF.symm s'
          refine e₁.trans (Eq.trans ?_ e₂.symm)
          simp only [Functor.comp_map]
          rw [hs, hs', Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, H]))
    rw [hss] at hs
    exact (cancel_mono j.inv).1 ((cancel_epi i.hom).1 (hs.symm.trans hs'))

/-- A map that is full on the 2-morphisms of `⟨1⟩` at the unit is full on the endomorphisms of the
unit. -/
theorem full_closedTwoMap (hM : IsSymmetricMonoidal M) (hA : IsSymmetricMonoidal A)
    (β : M ⟶ A)
    (hβ : ∀ {x x' : (M.obj (1 : ℕ)).Obj} {y y' : (A.obj (1 : ℕ)).Obj}
      (hx : objMap (β.app (1 : ℕ)) x = y) (hx' : objMap (β.app (1 : ℕ)) x' = y')
      {k k' : ((M.obj (1 : ℕ)).homSpace x x').Obj} {l l' : ((A.obj (1 : ℕ)).homSpace y y').Obj}
      (hk : objMap (homSpaceMapOfEq (β.app (1 : ℕ)) hx hx') k = l)
      (hk' : objMap (homSpaceMapOfEq (β.app (1 : ℕ)) hx hx') k' = l'),
      (hoCat.map (twoHomMap (β.app (1 : ℕ)) hx hx' hk hk')).Full) :
    (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
      (β.naturality (SegalGamma.unitHom (1 : ℕ))))).Full where
  map_surjective {p q} t := by
    obtain ⟨u, -⟩ := (hM.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
      (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
    obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
    let g := (M.obj (0 : ℕ)).idHom e
    have hnat := β.naturality (SegalGamma.unitHom (1 : ℕ))
    let τ := toClosedTwo (M.map (SegalGamma.unitHom (1 : ℕ))) g g
    let gA := objMap (homSpaceMap (β.app (0 : ℕ)) e e) g
    let F := hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) hnat)
    have : (hoCat.map (toClosedTwo (A.map (SegalGamma.unitHom (1 : ℕ))) gA gA)).Full :=
      (full_and_faithful_of_levelwise _ (((hA.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
        (isNFoldSegal_closedTwo _ (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ)))
        (isWeakEquivalence_toClosedTwo _ gA gA (hA.1 (0 : ℕ)) (hA.1 (1 : ℕ))
          hA.isWeakEquivalence_toUnit_obj_zero)).1
    have hσ := hβ (congrArg (fun t => objMap t e) hnat) (congrArg (fun t => objMap t e) hnat)
      (objMap_homSpaceMap_square hnat g) (objMap_homSpaceMap_square hnat g)
    have hF := ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map
      (toClosedTwo_comp_closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ)) hnat g g))).trans
        (hoCat.map_comp _ _)
    have hFull : (hoCat.map τ ⋙ F).Full := by
      rw [hF]
      exact @Functor.Full.comp _ _ _ _ _ _ _ _ hσ this
    obtain ⟨p', ⟨i⟩⟩ := exists_toClosedTwo_iso hM e p
    obtain ⟨q', ⟨j⟩⟩ := exists_toClosedTwo_iso hM e q
    obtain ⟨s, hs⟩ := hFull.map_surjective (F.map i.hom ≫ t ≫ F.map j.inv)
    refine ⟨i.inv ≫ (hoCat.map τ).map s ≫ j.hom, ?_⟩
    rw [Functor.comp_map] at hs
    show F.map _ = t
    rw [Functor.map_comp, Functor.map_comp, hs]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
    exact Category.comp_id t

end Change

section Through

variable {M A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Only what multiplies like `1` has the identity of the unit as its image: a scalar is named by
its product with `1`, and read faithfully. -/
theorem eq_of_isScalarThrough_id (hA : IsSymmetricMonoidal A) {α : M ⟶ A} {β : M ⟶ D}
    [(hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
      (β.naturality (SegalGamma.unitHom (1 : ℕ))))).Faithful]
    {x y : (A.obj (1 : ℕ)).Obj} {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} {v : ℂ → (g ⟶ g)} {z : ℂ}
    {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))}
    (H : IsScalarThrough α β v z (𝟙 a)) : v z = v 1 := by
  obtain ⟨m, ψ, hψ, i, hi⟩ := H
  have hψ' : ψ = 𝟙 m := by
    apply (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
      (β.naturality (SegalGamma.unitHom (1 : ℕ))))).map_injective
    rw [CategoryTheory.Functor.map_id]
    refine (cancel_mono i.inv).1 ((cancel_epi i.hom).1 ?_)
    rw [← hi]
    simp
  rw [hψ', CategoryTheory.Functor.map_id] at hψ
  exact eq_of_isUnitMultiple_id hA hψ

/-- Conjugates of the image of a scalar are that scalar. -/
theorem isScalarThrough_conj {α : M ⟶ A} {β : M ⟶ D} {x y : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} {v : ℂ → (g ⟶ g)} {z : ℂ}
    {a b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (H : IsScalarThrough α β v z φ) (j : b ≅ a) :
    IsScalarThrough α β v z (j.hom ≫ φ ≫ j.inv) := by
  obtain ⟨m, ψ, hψ, i, hi⟩ := H
  exact ⟨m, ψ, hψ, j ≪≫ i, by simp [hi]⟩

/-- An endofunctor equal to the identity fixes objects. -/
theorem obj_eq_of_eq_id {B : Type*} [Category B] {F : B ⥤ B} (hF : F = 𝟭 B) (X : B) :
    F.obj X = X :=
  Functor.congr_obj hF X

/-- A 3-morphism is its product with the image of an identity under an endofunctor equal to the
identity. -/
theorem isUnitMultiple_map_id
    {F : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ)))) ⥤
      hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (hF : F = 𝟭 _)
    {x y : (A.obj (1 : ℕ)).Obj} {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η : g ⟶ g) :
    IsUnitMultiple (F.map (𝟙 ((hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (zeroFactor (A.map toZeroHom) f f')).obj g)))) η η := by
  subst hF
  rw [Functor.id_map]
  exact isUnitMultiple_id (Iso.refl _) η

/-- Read through identities, only what multiplies like `1` is the identity of the unit. -/
theorem eq_of_isScalarThrough_id_id (hA : IsSymmetricMonoidal A) {x y : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} {v : ℂ → (g ⟶ g)} {z : ℂ}
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}
    (H : IsScalarThrough (𝟙 A) (𝟙 A) v z (𝟙 a)) : v z = v 1 := by
  have e := hoCatMap_closedTwoMap_id A
  have : (hoCat.map (closedTwoMap ((𝟙 A : A ⟶ A).app (0 : ℕ)) ((𝟙 A : A ⟶ A).app (1 : ℕ))
      ((𝟙 A : A ⟶ A).naturality (SegalGamma.unitHom (1 : ℕ))))).Faithful := by
    rw [e]
    infer_instance
  exact eq_of_isScalarThrough_id hA H

/-- Read through identities, the identity of the unit is the scalar `1`. -/
theorem isScalarThrough_id_one {x y : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} (v : ℂ → (g ⟶ g)) :
    IsScalarThrough (𝟙 A) (𝟙 A) v 1
      (𝟙 ((hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj
        ((hoCat.map (zeroFactor (A.map toZeroHom) f f')).obj g))) := by
  have e := hoCatMap_closedTwoMap_id A
  refine ⟨(hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (zeroFactor (A.map toZeroHom) f f')).obj g), 𝟙 _, ?_,
    eqToIso (obj_eq_of_eq_id e _).symm, by simp⟩
  exact isUnitMultiple_map_id e (v 1)

/-- Read through identities, an endomorphism of the unit is the scalar `z` exactly when its product
with the cell named `1` is the cell named `z`. -/
theorem isScalarThrough_id_id_iff {x y : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} {v : ℂ → (g ⟶ g)} {z : ℂ}
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} :
    IsScalarThrough (𝟙 A) (𝟙 A) v z φ ↔ IsUnitMultiple φ (v 1) (v z) := by
  constructor
  · rintro ⟨m, ψ, hψ, i, hi⟩
    rw [hi]
    exact isUnitMultiple_conj hψ i
  · intro H
    have key : ∀ {F : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ)))) ⥤
        hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (_ : F = 𝟭 _),
        IsUnitMultiple (F.map φ) (v 1) (v z) ∧ ∃ i : a ≅ F.obj a, φ = i.hom ≫ F.map φ ≫ i.inv := by
      rintro _ rfl
      exact ⟨H, Iso.refl _, by simp⟩
    obtain ⟨h, i, hi⟩ := key (hoCatMap_closedTwoMap_id A)
    exact ⟨a, φ, h, i, hi⟩

variable {e : (A.obj (0 : ℕ)).Obj} {x : (A.obj (1 : ℕ)).Obj}

/-- Every endomorphism of the identity of the identity of the unit is a multiple of the identity. -/
theorem isMultipleBy_id_of_unit (hA : IsSymmetricMonoidal A)
    (hx : objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e = x)
    (θ : hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)) ⟶
      hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x))) :
    IsMultipleBy (D := A) (fun {_} _ => True) (𝟙 _) θ := by
  obtain ⟨a, φ, H⟩ := exists_isUnitMultiple_of_unit_cell hA (congrArg SSet.π₀.mk hx) rfl
    (Iso.refl _) θ
  exact ⟨a, φ, trivial, H⟩

/-- Every endomorphism of the identity of the identity of the unit is a scalar. -/
theorem isScalarBy_of_unit (hA : IsSymmetricMonoidal A)
    (hx : objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e = x)
    (θ : hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)) ⟶
      hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x))) :
    IsScalarBy (D := A) (fun {_} _ => True) θ :=
  isMultipleBy_id_of_unit hA hx θ

/-- Every endomorphism of the identity of the identity of the unit, named `z` where the identity is
named `1`, makes some endomorphism of the unit the scalar `z`. -/
theorem exists_isScalarThrough_id_of_unit (hA : IsSymmetricMonoidal A)
    (hx : objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e = x)
    {v : ℂ → (hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)) ⟶
      hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)))}
    (hv : v 1 = 𝟙 _) (z : ℂ) :
    ∃ (a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))) (φ : a ⟶ a),
      IsScalarThrough (𝟙 A) (𝟙 A) v z φ := by
  obtain ⟨a, φ, -, H⟩ := isMultipleBy_id_of_unit hA hx (v z)
  exact ⟨a, φ, isScalarThrough_id_id_iff.2 (hv ▸ H)⟩

/-- There is no product with an element of the empty class. -/
theorem not_isMultipleBy_empty {x y : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η θ : g ⟶ h) :
    ¬ IsMultipleBy (D := A) (fun {_} _ => False) η θ := fun ⟨_, _, hφ, _⟩ => hφ

end Through

section Existence

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- The two Segal images of endomorphisms over the second element are arbitrary. -/
theorem exists_segal_images (hC : IsSymmetricMonoidal C)
    {p : hoCat (((C.obj (2 : ℕ)).homSpace (objMap (C.map inclSecond) x)
      (objMap (C.map inclSecond) y)).homSpace (objMap (homSpaceMap (C.map inclSecond) x y) f)
        (objMap (homSpaceMap (C.map inclSecond) x y) f'))}
    (ψ₀ : (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 0)) rfl rfl rfl rfl)).obj p ⟶
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 0)) rfl rfl rfl rfl)).obj p)
    (ψ₁ : (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 1)) rfl rfl rfl rfl)).obj p ⟶
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 1)) rfl rfl rfl rfl)).obj p) :
    ∃ s : p ⟶ p,
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 0)) rfl rfl rfl rfl)).map s = ψ₀ ∧
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 1)) rfl rfl rfl rfl)).map s = ψ₁ :=
  exists_map_eq_pair (fun β : Fin 2 => twoHomMap (C.map (SegalGamma.segalMorphism 2 β))
    (a := objMap (C.map inclSecond) x) (b := objMap (C.map inclSecond) y) rfl rfl
    (f := objMap (homSpaceMap (C.map inclSecond) x y) f)
    (f' := objMap (homSpaceMap (C.map inclSecond) x y) f') rfl rfl)
    (((hC.1 (2 : ℕ)).homSpace _ _).homSpace _ _)
    (fun _ => (((hC.1 (1 : ℕ)).homSpace _ _).homSpace _ _))
    (isWeakEquivalence_pi_lift_homSpaceMapOfEq _ (fun _ => rfl) (fun _ => rfl)
      ((hC.1 (2 : ℕ)).homSpace _ _) (fun _ => (hC.1 (1 : ℕ)).homSpace _ _)
      (isWeakEquivalence_pi_lift_homSpaceMapOfEq
        (fun β : Fin 2 => C.map (SegalGamma.segalMorphism 2 β)) (fun _ => rfl) (fun _ => rfl)
        (hC.1 (2 : ℕ)) (fun _ => hC.1 (1 : ℕ)) (hC.2 2))) ψ₀ ψ₁

/-- Conjugating back along an equality undoes conjugating along it. -/
theorem eqToHom_conj_conj {D : Type*} [Category D] {X X' : D} (h : X = X') (t : X ⟶ X) :
    eqToHom h ≫ (eqToHom h.symm ≫ t ≫ eqToHom h) ≫ eqToHom h.symm = t := by
  subst h
  simp

/-- Every endomorphism of a side factor comes from one of the first Segal image. -/
theorem exists_of_sideFactor (hC : IsSymmetricMonoidal C)
    {p : hoCat (((C.obj (2 : ℕ)).homSpace (objMap (C.map inclSecond) x)
      (objMap (C.map inclSecond) y)).homSpace (objMap (homSpaceMap (C.map inclSecond) x y) f)
        (objMap (homSpaceMap (C.map inclSecond) x y) f'))}
    (ψ : (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).obj p ⟶
      (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).obj p) :
    ∃ ψ₀, ∀ s : p ⟶ p,
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 0)) rfl rfl rfl rfl)).map s = ψ₀ →
        (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).map s = ψ := by
  have hz := map_inclSecond_comp_segalMorphism_zero C
  have hT : (hoCat.map (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ)))
      (objMap (homSpaceMap (C.map toZeroHom) x y) f)
      (objMap (homSpaceMap (C.map toZeroHom) x y) f'))).Full :=
    (full_and_faithful_of_levelwise _ (((hC.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
      (isNFoldSegal_closedTwo _ (hC.1 (0 : ℕ)) (hC.1 (1 : ℕ)))
      (isWeakEquivalence_toClosedTwo _ _ _ (hC.1 (0 : ℕ)) (hC.1 (1 : ℕ))
        hC.isWeakEquivalence_toUnit_obj_zero)).1
  have hST := hoCat.map_comp
    (twoHomMap (C.map (SegalGamma.segalMorphism 2 0)) (congrArg (fun t => objMap t x) hz)
      (congrArg (fun t => objMap t y) hz) (objMap_homSpaceMap_square hz f)
      (objMap_homSpaceMap_square hz f'))
    (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ)))
      (objMap (homSpaceMap (C.map toZeroHom) x y) f)
      (objMap (homSpaceMap (C.map toZeroHom) x y) f'))
  obtain ⟨ψ₁, hψ₁⟩ := hT.map_surjective
    (eqToHom (Functor.congr_obj hST p).symm ≫ ψ ≫ eqToHom (Functor.congr_obj hST p))
  obtain ⟨ψ₀, hψ₀⟩ := exists_of_twoHomMap _ _ _ _ _ ψ₁
  refine ⟨ψ₀, fun s hs => ?_⟩
  have e := Functor.congr_hom hST s
  rw [Functor.comp_map, hψ₀ s hs] at e
  refine (e.trans (congrArg (fun t => eqToHom (Functor.congr_obj hST p) ≫ t ≫
    eqToHom (Functor.congr_obj hST p).symm) hψ₁)).trans ?_
  exact eqToHom_conj_conj (Functor.congr_obj hST p) ψ

/-- The identity of a retract comes from an endomorphism of the second Segal image. -/
theorem exists_of_twoHomRetract
    (p : hoCat (((C.obj (2 : ℕ)).homSpace (objMap (C.map inclSecond) x)
      (objMap (C.map inclSecond) y)).homSpace (objMap (homSpaceMap (C.map inclSecond) x y) f)
        (objMap (homSpaceMap (C.map inclSecond) x y) f'))) :
    ∃ τ, ∀ s : p ⟶ p,
      (hoCat.map (twoHomMap (C.map (SegalGamma.segalMorphism 2 1)) rfl rfl rfl rfl)).map s = τ →
        (hoCat.map
          (twoHomRetract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one))).map s = 𝟙 _ :=
  exists_of_twoHomMap_id (C.map (SegalGamma.segalMorphism 2 1))
    (objMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) x)
    (objMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) y)
    (objMap_homSpaceMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) f)
    (objMap_homSpaceMap_retract (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) f') p

/-- In a symmetric monoidal 3-fold Segal space every endomorphism of the unit has a product with
every 3-morphism. -/
theorem exists_isUnitMultiple (hC : IsSymmetricMonoidal C)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g) ≅ a) (η : g ⟶ h) :
    ∃ θ, IsUnitMultiple φ η θ := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_of_sideFactor hC (eqToHom (sideFactor_obj _ g) ≫
    (i.hom ≫ φ ≫ i.inv) ≫ eqToHom (sideFactor_obj _ g).symm)
  obtain ⟨τ, hτ⟩ := exists_of_twoHomRetract
    ((hoCat.map (twoHomImage (C.map inclSecond) f f')).obj g)
  obtain ⟨s, hs⟩ := exists_segal_images hC ψ₀ τ
  have hs₁ := hψ₀ s hs.1
  have hs₂ := hτ s hs.2
  have H : IsUnitMultiple φ (𝟙 g)
      (eqToHom (twoHomRetract_obj (map_inclSecond_comp C inclSecond_comp_foldMorphism) g).symm ≫
        (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_foldMorphism))).map s ≫
          eqToHom (twoHomRetract_obj (map_inclSecond_comp C inclSecond_comp_foldMorphism) g)) :=
    ⟨s, hs₂.trans (by simp), by simp, 𝟙 _, i, hs₁.trans (by simp)⟩
  exact ⟨_, (congrArg (fun η => IsUnitMultiple φ η _) (Category.id_comp η)).mp
    (isUnitMultiple_comp H η)⟩

end Existence

section Unique

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The endomorphisms of an identity 2-morphism of the unit commute: each is the fold of a
morphism over `⟨2⟩` with trivial second Segal image, and those commute with the included ones. -/
theorem comm_of_unit_cell (hC : IsSymmetricMonoidal C)
    {e : (C.obj (0 : ℕ)).Obj} {z : (C.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((C.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((C.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((C.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((C.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    (θ η : hoCat.mk v ⟶ hoCat.mk v) : θ ≫ η = η ≫ θ := by
  obtain ⟨a, φ, t, h₁, h₂, ρ, j, h₃⟩ := exists_isUnitMultiple_of_unit_cell hC hz hk i θ
  have hη : (hoCat.map (zeroFactor (C.map toZeroHom) k k)).map η = 𝟙 _ :=
    (subsingleton_closedTwoZero (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero e _ _).elim _ _
  have eη := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_sideFactor (map_inclSecond_comp_segalMorphism_zero C))).trans
      (hoCat.map_comp _ _))) η
  simp only [Functor.comp_map] at eη
  rw [hη] at eη
  have key : t ≫ (hoCat.map (twoHomImage (C.map inclSecond) k k)).map η =
      (hoCat.map (twoHomImage (C.map inclSecond) k k)).map η ≫ t :=
    eq_of_retract_eq_of_sideFactor_eq hC
      (by rw [Functor.map_comp, Functor.map_comp, h₁, retract_map]; simp)
      (by rw [Functor.map_comp, Functor.map_comp, eη]; simp)
  have h := congrArg
    (hoCat.map (twoHomRetract (map_inclSecond_comp C inclSecond_comp_foldMorphism))).map key
  rw [Functor.map_comp, Functor.map_comp, h₂, retract_map] at h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi] at h
  rw [← Category.assoc, ← Category.assoc] at h
  exact (cancel_mono _).1 h

/-- The endomorphisms of a closed identity 2-morphism of the unit commute. -/
theorem comm_closedTwo (hC : IsSymmetricMonoidal C)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {c : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj c ≅ a)
    (φ ψ : a ⟶ a) : φ ≫ ψ = ψ ≫ φ := by
  obtain ⟨u, -⟩ := (hC.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
  let g := (C.obj (0 : ℕ)).idHom e
  let p := hoCat.mk (((C.obj (0 : ℕ)).homSpace e e).idHom g)
  let w := (hoCat.map (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ))) g g)).obj p
  have ew := Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ))) g g)).trans
      (hoCat.map_comp _ _))) p
  simp only [Functor.comp_obj] at ew
  obtain ⟨j⟩ := nonempty_closedTwoZero_iso (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero e
    ((hoCat.map (toRelId ((C.obj (0 : ℕ)).homSpace e e) g g ≫ relHomMap
      (toRelId (C.obj (0 : ℕ)) e e) (toRelId (C.obj (0 : ℕ)) e e) (by simp))).obj p) c
  let T := hoCat.map (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ))) g g)
  obtain ⟨hfull, hfaith⟩ : T.Full ∧ T.Faithful :=
    full_and_faithful_of_levelwise _ (((hC.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
      (isNFoldSegal_closedTwo _ (hC.1 (0 : ℕ)) (hC.1 (1 : ℕ)))
      (isWeakEquivalence_toClosedTwo _ _ _ (hC.1 (0 : ℕ)) (hC.1 (1 : ℕ))
        hC.isWeakEquivalence_toUnit_obj_zero)
  let k : T.obj w ≅ a := eqToIso ew ≪≫
    (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫ i
  obtain ⟨φ₀, hφ₀⟩ := T.map_surjective (k.hom ≫ φ ≫ k.inv)
  obtain ⟨ψ₀, hψ₀⟩ := T.map_surjective (k.hom ≫ ψ ≫ k.inv)
  have hid := objMap_homSpaceMap_idHom (C.map (SegalGamma.unitHom (1 : ℕ))) e
  have hw : φ₀ ≫ ψ₀ = ψ₀ ≫ φ₀ :=
    comm_of_unit_cell hC rfl (congrArg SSet.π₀.mk hid.symm)
      (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom
        (homSpaceMap (C.map (SegalGamma.unitHom (1 : ℕ))) e e) g).symm)) φ₀ ψ₀
  have h := congrArg T.map hw
  rw [T.map_comp, T.map_comp, hφ₀, hψ₀] at h
  simpa [cancel_epi, cancel_mono] using h

/-- At an identity 2-morphism of the unit an endomorphism of the unit is named by its product
with the identity. -/
theorem eq_of_isUnitMultiple_unit_cell (hC : IsSymmetricMonoidal C)
    {e : (C.obj (0 : ℕ)).Obj} {z : (C.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((C.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((C.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((C.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((C.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ φ' : a ⟶ a}
    {θ : hoCat.mk v ⟶ hoCat.mk v} (H : IsUnitMultiple φ (𝟙 (hoCat.mk v)) θ)
    (H' : IsUnitMultiple φ' (𝟙 (hoCat.mk v)) θ) : φ = φ' := by
  obtain ⟨t, h₁, h₂, ρ, j, h₃⟩ := H
  obtain ⟨t', h₁', h₂', ρ', j', h₃'⟩ := H'
  obtain ⟨t₀, -, hu⟩ := existsUnique_lift hC hz hk i θ
  rw [(hu t ⟨h₁, h₂⟩).trans (hu t' ⟨h₁', h₂'⟩).symm, h₃'] at h₃
  have hs := subsingleton_closedTwoZero (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero
    (objMap (C.map toZeroHom) z)
  rw [(hs _ _).elim ρ (𝟙 _), (hs _ _).elim ρ' (𝟙 _)] at h₃
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, cancel_epi] at h₃
  rw [cancel_mono] at h₃
  have hj : j.hom ≫ φ' ≫ j.inv = j'.hom ≫ φ' ≫ j'.inv := by
    rw [← cancel_epi j'.inv, ← cancel_mono j.hom]
    simpa using comm_closedTwo hC j (j'.inv ≫ j.hom) φ'
  rw [← hj] at h₃
  exact ((cancel_mono j.inv).1 ((cancel_epi j.hom).1 h₃)).symm

/-- Products compose: the product of `η` with `φ`, followed by that of `η'` with `φ'`, is the
product of `η ≫ η'` with `φ ≫ φ'`. -/
theorem isUnitMultiple_comp_comp (hC : IsSymmetricMonoidal C) {x y : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {g h l : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ φ' : a ⟶ a} {η θ : g ⟶ h}
    {η' θ' : h ⟶ l} (H : IsUnitMultiple φ η θ) (H' : IsUnitMultiple φ' η' θ') :
    IsUnitMultiple (φ ≫ φ') (η ≫ η') (θ ≫ θ') := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  obtain ⟨t', h₁', h₂', ρ', i', h₃'⟩ := H'
  refine ⟨t ≫ t', by rw [Functor.map_comp, h₁, h₁']; simp, by rw [Functor.map_comp, h₂, h₂']; simp,
    ρ ≫ ρ', i, ?_⟩
  have e₀ := objMap (C.map toZeroHom) x
  obtain ⟨w⟩ := nonempty_closedTwoZero_iso (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero e₀
    ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g)
    ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj h)
  rw [(subsingleton_closedTwoZero (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero e₀ _ _).elim
    ρ w.hom] at h₃ ⊢
  let U := hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))
  let i'' := U.mapIso w ≪≫ i'
  have hi : i''.hom ≫ φ' ≫ i''.inv = i.hom ≫ φ' ≫ i.inv := by
    rw [← cancel_epi i.inv, ← cancel_mono i''.hom]
    simpa using comm_closedTwo hC i'' (i.inv ≫ i''.hom) φ'
  have hw : U.map w.hom ≫ (i'.hom ≫ φ' ≫ i'.inv) =
      (i.hom ≫ φ' ≫ i.inv) ≫ U.map w.hom := by
    rw [← hi]
    simp [i'', ← Functor.map_comp]
  rw [Functor.map_comp, h₃, h₃']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
  simp only [U] at hw
  rw [reassoc_of% hw]
  simp

/-- In a symmetric monoidal 3-fold Segal space the product of a 3-morphism with an endomorphism of
the unit is unique. -/
theorem isUnitMultiple_unique (hC : IsSymmetricMonoidal C) {x y : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {η θ θ' : g ⟶ h}
    (H : IsUnitMultiple φ η θ) (H' : IsUnitMultiple φ η θ') : θ = θ' := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  obtain ⟨t', h₁', h₂', ρ', i', h₃'⟩ := H'
  have hρ : ρ = ρ' := (subsingleton_closedTwoZero (hC.1 (0 : ℕ))
    hC.isWeakEquivalence_toUnit_obj_zero (objMap (C.map toZeroHom) x) _ _).elim _ _
  have hi : i.hom ≫ φ ≫ i.inv = i'.hom ≫ φ ≫ i'.inv := by
    rw [← cancel_epi i'.inv, ← cancel_mono i.hom]
    simpa using comm_closedTwo hC i (i'.inv ≫ i.hom) φ
  have ht : t = t' := eq_of_retract_eq_of_sideFactor_eq hC (h₁.trans h₁'.symm)
    (by rw [h₃, h₃', hρ, hi])
  rw [ht, h₂'] at h₂
  exact ((cancel_mono _).1 ((cancel_epi _).1 h₂)).symm

/-- Products are compatible with composition on the left. -/
theorem isUnitMultiple_comp_left (hC : IsSymmetricMonoidal C) {x y : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {g h l : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {η θ : g ⟶ h}
    (ξ : l ⟶ g) (H : IsUnitMultiple φ η θ) : IsUnitMultiple φ (ξ ≫ η) (ξ ≫ θ) := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨w⟩ := nonempty_closedTwoZero_iso (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero
    (objMap (C.map toZeroHom) x) ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj l)
    ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g)
  have h' := isUnitMultiple_comp_comp hC (isUnitMultiple_id
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso w ≪≫ i) ξ) H
  rwa [Category.id_comp] at h'

/-- The product with `φ` and then with `φ'` is the product with `φ ≫ φ'`. -/
theorem isUnitMultiple_trans (hC : IsSymmetricMonoidal C) {x y : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ φ' : a ⟶ a} {η θ κ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) (H' : IsUnitMultiple φ' θ κ) :
    IsUnitMultiple (φ ≫ φ') η κ := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨w⟩ := nonempty_closedTwoZero_iso (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero
    (objMap (C.map toZeroHom) x) ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj h)
    ((hoCat.map (zeroFactor (C.map toZeroHom) f f')).obj g)
  obtain ⟨χ, hχ⟩ := exists_isUnitMultiple hC φ'
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso w ≪≫ i) (𝟙 h)
  have hκ : θ ≫ χ = κ := by
    refine isUnitMultiple_unique hC ?_ H'
    simpa using isUnitMultiple_comp_left hC θ hχ
  simpa [hκ] using isUnitMultiple_comp_comp hC H hχ

end Unique

section UnitLaw

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of `Γ` onto the first element. -/
abbrev inclFirst : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Both inclusions agree on the unit. -/
theorem map_unitHom_comp_inclFirst :
    C.map (SegalGamma.unitHom (1 : ℕ)) ≫ C.map inclFirst =
      C.map (SegalGamma.unitHom (1 : ℕ)) ≫ C.map inclSecond :=
  (C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_zero_ext _ _)).trans
    (C.map_comp _ _))

/-- The names of the ends do not matter for the closed 2-morphism. -/
theorem twoHomMap_id_comp_toClosedTwo {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {q : X ⟶ X}
    (hq : q = 𝟙 X) {e e' e₁ e₁' : U.Obj} (he : e = e₁) (he' : e' = e₁')
    {g g' : (U.homSpace e e').Obj} {g₁ g₁' : (U.homSpace e₁ e₁').Obj} (hg : HEq g g₁)
    (hg' : HEq g' g₁') (h₁ : objMap q (objMap u e) = objMap u e₁)
    (h₂ : objMap q (objMap u e') = objMap u e₁')
    (h₃ : objMap (homSpaceMapOfEq q h₁ h₂) (objMap (homSpaceMap u e e') g) =
      objMap (homSpaceMap u e₁ e₁') g₁)
    (h₄ : objMap (homSpaceMapOfEq q h₁ h₂) (objMap (homSpaceMap u e e') g') =
      objMap (homSpaceMap u e₁ e₁') g₁') :
    twoHomMap q h₁ h₂ h₃ h₄ ≫ toClosedTwo u g₁ g₁' = toClosedTwo u g g' := by
  subst he he'
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  rw [twoHomMap_eq_id hq, Category.id_comp]

/-- A functor composed with another, on an endomorphism with its end renamed. -/
theorem map_eqToHom_conj {A B D : Type*} [Category A] [Category B] [Category D] {T : A ⥤ B}
    {F : B ⥤ D} {K : A ⥤ D} (h : T ⋙ F = K) {v : A} (θ : v ⟶ v) {w : B} (hw : T.obj v = w)
    (hF : F.obj w = K.obj v) :
    F.map (eqToHom hw.symm ≫ T.map θ ≫ eqToHom hw) =
      eqToHom hF ≫ K.map θ ≫ eqToHom hF.symm := by
  subst h hw
  simp

/-- Maps with identity composite carry a cell to itself. -/
theorem heq_objMap_of_comp_eq_id {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {r : X ⟶ U}
    (h : u ≫ r = 𝟙 U) {e e' : U.Obj} (g : (U.homSpace e e').Obj) :
    HEq g (objMap (homSpaceMap r (objMap u e) (objMap u e')) (objMap (homSpaceMap u e e') g)) := by
  have key : ∀ (s : U ⟶ U) (_ : s = 𝟙 U), HEq g (objMap (homSpaceMap s e e') g) := by
    rintro _ rfl
    rw [homSpaceMap_id]
    exact HEq.rfl
  exact (key _ h).trans (heq_of_eq (congrArg (fun t => objMap t g) (homSpaceMap_comp u r e e')))

section Abstract

variable {U X Y : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {s₁ s₂ : X ⟶ Y}
  {e e' : U.Obj} (g g' : (U.homSpace e e').Obj)

/-- Two maps that agree on `U` give two images of its cells with the same ends. -/
noncomputable def otherImage (h : u ≫ s₁ = u ≫ s₂) :
    (X.homSpace (objMap u e) (objMap u e')).homSpace (objMap (homSpaceMap u e e') g)
      (objMap (homSpaceMap u e e') g') ⟶
    (Y.homSpace (objMap s₂ (objMap u e)) (objMap s₂ (objMap u e'))).homSpace
      (objMap (homSpaceMap s₂ _ _) (objMap (homSpaceMap u e e') g))
      (objMap (homSpaceMap s₂ _ _) (objMap (homSpaceMap u e e') g')) :=
  twoHomMap s₁ (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
    (objMap_homSpaceMap_square h g) (objMap_homSpaceMap_square h g')

/-- On images of cells of `U` the other image is the image. -/
theorem twoHomImage_comp_otherImage (h : u ≫ s₁ = u ≫ s₂) :
    twoHomImage u g g' ≫ otherImage g g' h = twoHomImage u g g' ≫ twoHomImage s₂ _ _ :=
  twoHomMap_square h

/-- A common retraction takes the other image back. -/
theorem otherImage_comp_twoHomRetract (h : u ≫ s₁ = u ≫ s₂) {q : Y ⟶ X} (h₁ : s₁ ≫ q = 𝟙 X)
    (h₂ : s₂ ≫ q = 𝟙 X) : otherImage g g' h ≫ twoHomRetract h₂ = 𝟙 _ :=
  (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (twoHomMap_eq_id h₁ _ _ _ _)

/-- The side factor of the other image is the closed 2-morphism. -/
theorem otherImage_comp_sideFactor (h : u ≫ s₁ = u ≫ s₂) {q : Y ⟶ X} {r : X ⟶ U}
    (hr : u ≫ r = 𝟙 U) (h₁ : s₁ ≫ q = 𝟙 X) (h₂ : s₂ ≫ q = r ≫ u) :
    otherImage g g' h ≫ sideFactor h₂ = toClosedTwo u g g' := by
  have ha : objMap (s₁ ≫ q) (objMap u e) = objMap u (objMap r (objMap u e)) :=
    (congrArg (fun t => objMap t (objMap u e)) h₁).trans
      (congrArg (objMap u) (objMap_retract hr e).symm)
  have ha' : objMap (s₁ ≫ q) (objMap u e') = objMap u (objMap r (objMap u e')) :=
    (congrArg (fun t => objMap t (objMap u e')) h₁).trans
      (congrArg (objMap u) (objMap_retract hr e').symm)
  have h₅ := twoHomMap_id_comp_toClosedTwo h₁ (objMap_retract hr e).symm
    (objMap_retract hr e').symm
    (heq_objMap_of_comp_eq_id hr g) (heq_objMap_of_comp_eq_id hr g') ha ha'
  unfold sideFactor otherImage
  generalize toClosedTwo u (objMap (homSpaceMap r (objMap u e) (objMap u e'))
    (objMap (homSpaceMap u e e') g)) (objMap (homSpaceMap r (objMap u e) (objMap u e'))
      (objMap (homSpaceMap u e e') g')) = K at h₅ ⊢
  exact (Category.assoc _ _ K).symm.trans ((congrArg (· ≫ K)
    (twoHomMap_comp _ _ _ _ _ _ _ _ _ _)).trans (h₅ _ _))

/-- A functor through one that sends an endomorphism to an identity does so too. -/
theorem map_eq_id_of_comp {A B D : Type*} [Category A] [Category B] [Category D] {F : A ⥤ D}
    {G : A ⥤ B} {H : B ⥤ D} (h : F = G ⋙ H) {v : A} {θ : v ⟶ v} (hθ : G.map θ = 𝟙 _) :
    F.map θ = 𝟙 _ := by
  subst h
  simp [hθ]

/-- An endomorphism of a 2-morphism from `U` is the identity after a map through a contractible
diagram. -/
theorem map_otherImage_eq_id (h : u ≫ s₁ = u ≫ s₂) {q : Y ⟶ X} {r : X ⟶ U} (hU : IsNFoldSegal U)
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (h₁ : s₁ ≫ q = r ≫ u) (h₂ : s₂ ≫ q = 𝟙 X)
    {v : hoCat ((X.homSpace (objMap u e) (objMap u e')).homSpace (objMap (homSpaceMap u e e') g)
      (objMap (homSpaceMap u e e') g'))} (θ : v ⟶ v) :
    (hoCat.map (otherImage g g' h ≫ twoHomRetract h₂)).map θ = 𝟙 _ := by
  have kU := kanComplex_obj hU
  have hs := subsingleton_hom_of_contractible
    ((hU.homSpace (objMap r (objMap u e)) (objMap r (objMap u e'))).homSpace
      (objMap (homSpaceMap r _ _) (objMap (homSpaceMap u e e') g))
      (objMap (homSpaceMap r _ _) (objMap (homSpaceMap u e e') g')))
    (fun M => isWeakEquivalence_toUnit_homSpace_obj (kanComplex_homSpace_obj kU _ _) _ _ M.unop
      (isWeakEquivalence_toUnit_homSpace_obj kU _ _ _ (cU _) (cU _))
      (isWeakEquivalence_toUnit_homSpace_obj kU _ _ _ (cU _) (cU _)))
  have hret : ∀ c : U.Obj, objMap u (objMap r (objMap u c)) = objMap u c := fun c =>
    (congrArg (fun t => objMap t (objMap u c)) h₁).symm.trans
      ((congrArg (fun t => objMap (t ≫ q) c) h).trans (objMap_retract h₂ _))
  have hn : ∀ k : (U.homSpace e e').Obj,
      objMap (homSpaceMapOfEq u (hret e) (hret e'))
        (objMap (homSpaceMap r _ _) (objMap (homSpaceMap u e e') k)) =
          objMap (homSpaceMap u e e') k := fun k => by
    have key : ∀ (t : X ⟶ X) (_ : s₁ ≫ q = t) (ha : objMap t (objMap u e) = objMap u e)
        (ha' : objMap t (objMap u e') = objMap u e'),
        objMap (homSpaceMapOfEq t ha ha') (objMap (homSpaceMap u e e') k) =
          objMap (homSpaceMap u e e') k := by
      rintro _ rfl ha ha'
      exact (congrArg (fun t => objMap t (objMap (homSpaceMap u e e') k))
        (homSpaceMapOfEq_comp s₁ q (congrArg (fun t => objMap t e) h)
          (congrArg (fun t => objMap t e') h) (objMap_retract h₂ _) (objMap_retract h₂ _)
            ha ha')).trans ((congrArg (objMap (homSpaceMapOfEq q _ _))
              (objMap_homSpaceMap_square h k)).trans (objMap_homSpaceMap_retract h₂ _))
    exact (congrArg (fun t => objMap t (objMap (homSpaceMap u e e') k))
      (homSpaceMapOfEq_comp r u rfl rfl (hret e) (hret e') (hret e) (hret e'))).symm.trans
        (key _ h₁ _ _)
  have e₁ : otherImage g g' h ≫ twoHomRetract h₂ =
      twoHomMap r rfl rfl rfl rfl ≫ twoHomMap u (hret e) (hret e') (hn g) (hn g') :=
    (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans ((twoHomMap_congr h₁ _ _ _ _).trans
      (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).symm)
  exact map_eq_id_of_comp ((congrArg hoCat.map e₁).trans (hoCat.map_comp _ _))
    ((hs _ _).elim _ _)

end Abstract

/-- At a 2-morphism of the unit the product of the identity with an endomorphism of the unit is
that endomorphism. -/
theorem isUnitMultiple_toClosedTwo (hC : IsSymmetricMonoidal C) {e e' : (C.obj (0 : ℕ)).Obj}
    (g g' : ((C.obj (0 : ℕ)).homSpace e e').Obj)
    (p : hoCat (((C.obj (0 : ℕ)).homSpace e e').homSpace g g'))
    (θ : (hoCat.map (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ))) g g')).obj p ⟶
      (hoCat.map (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ))) g g')).obj p) :
    IsUnitMultiple ((hoCat.map (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ))) g g')).map θ)
      (𝟙 _) θ := by
  have h := map_unitHom_comp_inclFirst (C := C)
  have h₁ : C.map inclFirst ≫ C.map (SegalGamma.segalMorphism 2 1) =
      C.map toZeroHom ≫ C.map (SegalGamma.unitHom (1 : ℕ)) :=
    (C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_ext (by decide))).trans
      (C.map_comp _ _))
  have h₂ : C.map inclFirst ≫ C.map foldMorphism = 𝟙 _ :=
    (C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_ext (by decide))).trans
      (C.map_id _))
  have h₃ : C.map inclFirst ≫ C.map (SegalGamma.segalMorphism 2 0) = 𝟙 _ :=
    (C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_ext (by decide))).trans
      (C.map_id _))
  have h₄ : C.map (SegalGamma.unitHom (1 : ℕ)) ≫ C.map toZeroHom = 𝟙 _ :=
    (C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_zero_ext _ _)).trans
      (C.map_id _))
  have hw := Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (twoHomImage_comp_otherImage g g' h)).trans (hoCat.map_comp _ _))) p
  have eS := otherImage_comp_sideFactor g g' h h₄ h₃ (map_inclSecond_comp_segalMorphism_zero C)
  have eF := otherImage_comp_twoHomRetract g g' h h₂
    (map_inclSecond_comp C inclSecond_comp_foldMorphism)
  have eR := map_otherImage_eq_id g g' h (hC.1 (0 : ℕ)) hC.isWeakEquivalence_toUnit_obj_zero h₁
    (map_inclSecond_comp C inclSecond_comp_segalMorphism_one) θ
  have fS := (hoCat.map_comp _ _).symm.trans (congrArg hoCat.map eS)
  have fF := (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map eF).trans (hoCat.map_id _))
  have hS := (congrArg (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero C))).obj
    hw.symm).trans (Functor.congr_obj fS _)
  refine ⟨eqToHom hw.symm ≫ (hoCat.map (otherImage g g' h)).map θ ≫ eqToHom hw, ?_, ?_, 𝟙 _,
    eqToIso ((sideFactor_obj _ _).symm.trans hS), ?_⟩
  · refine (map_eqToHom_conj (hoCat.map_comp _ _).symm θ hw ((congrArg (hoCat.map _).obj
      hw.symm).trans (Functor.congr_obj (hoCat.map_comp _ _).symm _))).trans ?_
    rw [eR]
    simp
  · exact map_eqToHom_conj fF θ hw _
  · refine (map_eqToHom_conj fS θ hw hS).trans ?_
    simp

/-- So the endomorphism of the unit is, up to conjugation, its product with the identity. -/
theorem exists_conj_of_isUnitMultiple_id (hC : IsSymmetricMonoidal C) (e : (C.obj (0 : ℕ)).Obj)
    (θ : (hoCat.map (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ)))
        ((C.obj (0 : ℕ)).idHom e) ((C.obj (0 : ℕ)).idHom e))).obj
          (hoCat.mk (((C.obj (0 : ℕ)).homSpace e e).idHom ((C.obj (0 : ℕ)).idHom e))) ⟶
      (hoCat.map (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ)))
        ((C.obj (0 : ℕ)).idHom e) ((C.obj (0 : ℕ)).idHom e))).obj
          (hoCat.mk (((C.obj (0 : ℕ)).homSpace e e).idHom ((C.obj (0 : ℕ)).idHom e))))
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (h : IsUnitMultiple φ (𝟙 _) θ) :
    ∃ i, (hoCat.map (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ))) ((C.obj (0 : ℕ)).idHom e)
      ((C.obj (0 : ℕ)).idHom e))).map θ = Iso.hom i ≫ φ ≫ i.inv := by
  have hθ := isUnitMultiple_toClosedTwo hC _ _ _ θ
  obtain ⟨-, -, -, -, i, -⟩ := id h
  obtain ⟨-, -, -, -, i', -⟩ := id hθ
  have h' := isUnitMultiple_conj h (i'.symm ≪≫ i)
  have hid := objMap_homSpaceMap_idHom (C.map (SegalGamma.unitHom (1 : ℕ))) e
  exact ⟨i'.symm ≪≫ i, eq_of_isUnitMultiple_unit_cell hC (e := e)
    (z := objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e)
    (k := objMap (homSpaceMap (C.map (SegalGamma.unitHom (1 : ℕ))) e e) ((C.obj (0 : ℕ)).idHom e))
    (v := objMap (twoHomImage (C.map (SegalGamma.unitHom (1 : ℕ))) ((C.obj (0 : ℕ)).idHom e)
      ((C.obj (0 : ℕ)).idHom e)) (((C.obj (0 : ℕ)).homSpace e e).idHom ((C.obj (0 : ℕ)).idHom e)))
    rfl (congrArg SSet.π₀.mk hid.symm)
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom
      (homSpaceMap (C.map (SegalGamma.unitHom (1 : ℕ))) e e) ((C.obj (0 : ℕ)).idHom e)).symm))
    hθ h'⟩

end UnitLaw

section Embedding

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The objects of `Fus` are closed under paths. -/
theorem mem_objects_of_π₀_eq (a b : (A.obj (1 : ℕ)).Obj) (h : SSet.π₀.mk a = SSet.π₀.mk b)
    (ha : a ∈ {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x}) :
    b ∈ {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x} := by
  obtain ⟨Φ, hΦ, hΦa⟩ := ha
  exact ⟨Φ, hΦ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 hΦa).trans h)⟩

/-- The 1-morphisms of `Fus` are closed under paths. -/
theorem mem_fusArrows_of_π₀_eq (a b : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj)
    (h : SSet.π₀.mk a = SSet.π₀.mk b) (ha : a ∈ fusArrows P) : b ∈ fusArrows P := by
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, hMa⟩ := ha
  have hc := isCompleteNFoldSegal_arrows P.complete
  exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hMa).trans h)⟩

/-- A model of `Fus` has all 3-morphisms between the 2-morphisms of finite tensor categories that
it contains. -/
theorem full_and_faithful_twoHomMap_model {M : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hM : IsSymmetricMonoidal M) (τ : M ⟶ fusGamma P)
    (hτ : levelwiseWeakEquivalences 3 (τ.app (1 : ℕ)))
    {x x' : (M.obj (1 : ℕ)).Obj} {y y' : (A.obj (1 : ℕ)).Obj}
    (hx : objMap ((τ ≫ fusGamma.ι P).app (1 : ℕ)) x = y)
    (hx' : objMap ((τ ≫ fusGamma.ι P).app (1 : ℕ)) x' = y')
    {k k' : ((M.obj (1 : ℕ)).homSpace x x').Obj} {l l' : ((A.obj (1 : ℕ)).homSpace y y').Obj}
    (hk : objMap (homSpaceMapOfEq ((τ ≫ fusGamma.ι P).app (1 : ℕ)) hx hx') k = l)
    (hk' : objMap (homSpaceMapOfEq ((τ ≫ fusGamma.ι P).app (1 : ℕ)) hx hx') k' = l') :
    (hoCat.map (twoHomMap ((τ ≫ fusGamma.ι P).app (1 : ℕ)) hx hx' hk hk')).Full ∧
      (hoCat.map (twoHomMap ((τ ≫ fusGamma.ι P).app (1 : ℕ)) hx hx' hk hk')).Faithful := by
  refine full_and_faithful_of_levelwise _ (((hM.1 (1 : ℕ)).homSpace _ _).homSpace _ _)
    (((P.monoidal.1.1 (1 : ℕ)).homSpace _ _).homSpace _ _) fun L => ?_
  have kA := kanComplex_obj (P.monoidal.1.1 (1 : ℕ))
  have kM := kanComplex_obj (hM.1 (1 : ℕ))
  have hι := FullSub.isComponentInclusion_ι A _ (fusArrows P) (mem_objects_of_π₀_eq P)
    (mem_fusArrows_of_π₀_eq P) (1 : ℕ)
  have kF : ∀ K, SSet.KanComplex (((fusGamma P).obj (1 : ℕ)).obj K) := fun K =>
    @CobordismLow.DualLink.IsComponentInclusion.kanComplex _ _ _ (hι K) (kA K)
  have e : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx')
      (objMap (homSpaceMap (τ.app (1 : ℕ)) x x') k) = l :=
    (congrArg (fun t => objMap t k) (homSpaceMapOfEq_comp (τ.app (1 : ℕ))
      ((fusGamma.ι P).app (1 : ℕ)) rfl rfl hx hx' hx hx')).symm.trans hk
  have e' : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx')
      (objMap (homSpaceMap (τ.app (1 : ℕ)) x x') k') = l' :=
    (congrArg (fun t => objMap t k') (homSpaceMapOfEq_comp (τ.app (1 : ℕ))
      ((fusGamma.ι P).app (1 : ℕ)) rfl rfl hx hx' hx hx')).symm.trans hk'
  have hc := twoHomMap_comp (τ.app (1 : ℕ)) ((fusGamma.ι P).app (1 : ℕ)) rfl rfl hx hx'
    (f := k) (f' := k') rfl rfl e e'
  refine (congrArg (fun t => IsWeakEquivalence (NatTrans.app t L)) hc).mp
    ((isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (fun K => kanComplex_homSpace_obj kM x x' K)
      (fun K => kanComplex_homSpace_obj kF _ _ K)
      (fun K => isWeakEquivalence_homSpaceMapOfEq_app (τ.app (1 : ℕ)) rfl rfl kM kF hτ K) L).comp
      ?_)
  exact FullSub.isWeakEquivalence_ι_twoHom A _ _ (mem_objects_of_π₀_eq P)
    (mem_fusArrows_of_π₀_eq P) hx hx' e e' L

/-- Every scalar is realised in the unit of finite tensor categories: some endomorphism of the
identity of the identity of the unit multiplies the identity of vector spaces to it. -/
theorem exists_isUnitMultiple_vectScalar (z : ℂ) :
    ∃ (c : hoCat (closedTwoZero (A.obj (0 : ℕ))))
      (φ : (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c),
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj
    (P.two_id (FinBimodCat.regular (FinTensorCat.vect ℂ)))
  obtain ⟨a, φ, H⟩ := exists_isUnitMultiple_of_unit_cell P.monoidal.1
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 (P.one_regular _)).symm i.symm
    (vectScalar P z)
  obtain ⟨t, h₁, h₂, ρ, j, h₃⟩ := id H
  exact ⟨_, _, (vectScalar_one P).symm ▸ isUnitMultiple_conj H j⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The fully dualizable part is symmetric monoidal. -/
theorem isSymmetricMonoidal_part : IsSymmetricMonoidal E.part :=
  E.isPart.2.1.2.1.1

/-- Conjugating back a conjugate gives the morphism. -/
theorem conj_symm_eq {D : Type*} [Category D] {X Y : D} (i : X ≅ Y) {t : Y ⟶ Y} {φ : X ⟶ X}
    (h : φ = i.hom ≫ t ≫ i.inv) : i.symm.hom ≫ φ ≫ i.symm.inv = t := by
  subst h
  simp

/-- Every complex number is a scalar among the endomorphisms of each identity 2-morphism of the
unit. -/
theorem exists_isUnitScalar (z : ℂ) (c : hoCat (closedTwoZero (E.part.obj (0 : ℕ)))) :
    ∃ φ : (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c,
      E.IsUnitScalar z φ := by
  have hP := isSymmetricMonoidal_part E
  obtain ⟨c₀, φ, H⟩ := exists_isUnitMultiple_vectScalar E.pres z
  obtain ⟨m, ψ, i, hi, hm⟩ := exists_closedTwoMap_eq E.model_complete.1 E.pres.monoidal.1
    (E.toFus ≫ fusGamma.ι E.pres) (fun hx hx' _ _ _ _ hk hk' =>
      (full_and_faithful_twoHomMap_model E.pres E.model_complete.1 E.toFus
        (E.toFus_weakEquivalence _) hx hx' hk hk').1) φ
  obtain ⟨c', hc'⟩ := hm E.incl
  obtain ⟨u, -⟩ := (hP.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
  obtain ⟨j⟩ := nonempty_closedTwoZero_iso (hP.1 (0 : ℕ)) hP.isWeakEquivalence_toUnit_obj_zero e
    c c'
  exact ⟨_, m, ψ, (congrArg (fun t => IsUnitMultiple t (vectScalar E.pres 1)
    (vectScalar E.pres z)) (conj_symm_eq i hi)).mp (isUnitMultiple_conj H i.symm),
    (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫
      eqToIso hc'.symm, rfl⟩

/-- The scalar `1` is the identity of the unit. -/
theorem isUnitScalar_one_id (c : hoCat (closedTwoZero (E.part.obj (0 : ℕ)))) :
    E.IsUnitScalar 1 (𝟙 ((hoCat.map (closedTwoUnit
      (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c)) := by
  have hP := isSymmetricMonoidal_part E
  obtain ⟨c₀, φ, H⟩ := exists_isUnitMultiple_vectScalar E.pres 1
  obtain ⟨t, -, -, ρ, i₀, -⟩ := H
  obtain ⟨m, ψ, i, -, hm⟩ := exists_closedTwoMap_eq E.model_complete.1 E.pres.monoidal.1
    (E.toFus ≫ fusGamma.ι E.pres) (fun hx hx' _ _ _ _ hk hk' =>
      (full_and_faithful_twoHomMap_model E.pres E.model_complete.1 E.toFus
        (E.toFus_weakEquivalence _) hx hx' hk hk').1) (𝟙 ((hoCat.map (closedTwoUnit
          (E.tc.map (SegalGamma.unitHom (1 : ℕ))))).obj c₀))
  obtain ⟨c', hc'⟩ := hm E.incl
  obtain ⟨u, -⟩ := (hP.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective u
  obtain ⟨j⟩ := nonempty_closedTwoZero_iso (hP.1 (0 : ℕ)) hP.isWeakEquivalence_toUnit_obj_zero e
    c c'
  refine ⟨m, 𝟙 m, ?_, (hoCat.map (closedTwoUnit
    (E.part.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫ eqToIso hc'.symm, by simp⟩
  rw [CategoryTheory.Functor.map_id]
  exact isUnitMultiple_id (i₀ ≪≫ i) _

/-- Only `1` is the scalar of the identity of the unit. -/
theorem eq_one_of_isUnitScalar_id (z : ℂ)
    {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))}
    (H : E.IsUnitScalar z (𝟙 a)) : z = 1 := by
  have hP := isSymmetricMonoidal_part E
  have := faithful_closedTwoMap E.model_complete.1 hP E.incl
    (fun hx hx' _ _ _ _ hk hk' => (full_and_faithful_twoHomMap_of_isDwyerKan _
      (E.model_complete.1.1 _) (hP.1 _) (E.fullyFaithful _ _) hx hx' hk hk').2)
  exact vectScalar_injective E.pres (eq_of_isScalarThrough_id E.pres.monoidal.1 H)

/-- A conjugate of the endomorphism of a scalar is that scalar. -/
theorem isUnitScalar_conj (z : ℂ) {a b : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} (H : E.IsUnitScalar z φ) (j : b ≅ a) : E.IsUnitScalar z (j.hom ≫ φ ≫ j.inv) :=
  isScalarThrough_conj H j

variable {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- Every 3-morphism of the part is `1` times itself. -/
theorem isScalarMultiple_one (η : g ⟶ h) : E.IsScalarMultiple 1 η η :=
  ⟨_, 𝟙 _, isUnitScalar_one_id E ((hoCat.map (zeroFactor (E.part.map toZeroHom) f f')).obj g),
    isUnitMultiple_id (Iso.refl _) η⟩

/-- Every 3-morphism of the part has a multiple by every complex number. -/
theorem exists_isScalarMultiple (z : ℂ) (η : g ⟶ h) : ∃ θ, E.IsScalarMultiple z η θ := by
  obtain ⟨φ, hφ⟩ :=
    exists_isUnitScalar E z ((hoCat.map (zeroFactor (E.part.map toZeroHom) f f')).obj g)
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple (isSymmetricMonoidal_part E) φ (Iso.refl _) η
  exact ⟨θ, _, φ, hφ, hθ⟩

/-- Multiples are compatible with composition. -/
theorem isScalarMultiple_comp {z : ℂ} {η θ : g ⟶ h} (H : E.IsScalarMultiple z η θ)
    {l : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')} (k : h ⟶ l) :
    E.IsScalarMultiple z (η ≫ k) (θ ≫ k) := by
  obtain ⟨a, φ, hφ, hθ⟩ := H
  exact ⟨a, φ, hφ, isUnitMultiple_comp hθ k⟩

/-- A functor to a zero object is linear, and a constant functor at an object that is not zero is
not: multiples by `0` exist. -/
theorem preservesScalarMultiples_const_iff {B : Type} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    (X : B) (g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')) :
    E.PreservesScalarMultiples ((Functor.const
        (hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f'))).obj X) ↔
      Limits.IsZero X := by
  refine ⟨fun H => ?_, fun hX z g h η θ _ => hX.eq_of_src _ _⟩
  obtain ⟨θ, hθ⟩ := exists_isScalarMultiple E 0 (𝟙 g)
  refine (Limits.IsZero.iff_id_eq_zero X).2 ?_
  have e := H 0 (𝟙 g) θ hθ
  simpa using e

end Embedding

section Linear

universe v w

/-- The identity functor of a linear category is linear for multiplication by numbers. -/
theorem isLinearFor_id {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] :
    IsLinearFor (fun z {g h : B} (η θ : g ⟶ h) => θ = z • η) (𝟭 B) :=
  fun _ _ _ _ _ h => h

/-- For multiplication by numbers the functors linear in this sense are, among additive functors,
the linear functors of Mathlib. -/
theorem isLinearFor_iff_linear {A : Type w} [Category.{v} A] [Preadditive A] [Linear ℂ A]
    {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] (G : A ⥤ B) [G.Additive] :
    IsLinearFor (fun z {g h : A} (η θ : g ⟶ h) => θ = z • η) G ↔ Functor.Linear ℂ G :=
  ⟨fun H => ⟨fun m z => H z m _ rfl⟩, fun _ z _ _ η _ h => h ▸ G.map_smul z η⟩

/-- A constant functor at an object that is not zero is not linear for multiplication by numbers:
it does not scale. -/
theorem not_isLinearFor_const {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] {X : B}
    (hX : ¬ Limits.IsZero X) :
    ¬ IsLinearFor (fun z {g h : B} (η θ : g ⟶ h) => θ = z • η) ((Functor.const B).obj X) := by
  intro H
  refine hX ((Limits.IsZero.iff_id_eq_zero X).2 ?_)
  simpa using H 0 (𝟙 X) (0 • 𝟙 X) rfl

end Linear

section Comparisons

universe v w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')}
  {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
  {G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B}

/-- A functor preserving multiples followed by a linear one preserves them. -/
theorem preservesScalarMultiples_comp (hG : E.PreservesScalarMultiples G) {B' : Type w}
    [Category.{v} B']
    [Preadditive B'] [Linear ℂ B'] (H : B ⥤ B') [H.Additive] [Functor.Linear ℂ H] :
    E.PreservesScalarMultiples (G ⋙ H) := fun z _ _ η θ hr =>
  (congrArg H.map (hG z η θ hr)).trans (H.map_smul _ _)

/-- With a faithful functor preserving multiples a 3-morphism has one multiple by each number. -/
theorem eq_of_isScalarMultiple [G.Faithful] (hG : E.PreservesScalarMultiples G) {z : ℂ}
    {η θ θ' : g ⟶ h} (hθ : E.IsScalarMultiple z η θ) (hθ' : E.IsScalarMultiple z η θ') :
    θ = θ' :=
  G.map_injective ((hG z η θ hθ).trans (hG z η θ' hθ').symm)

/-- A 3-morphism with nonzero value under a functor preserving multiples is no multiple of itself
by a number other than `1`. -/
theorem not_isScalarMultiple_self (hG : E.PreservesScalarMultiples G) {z : ℂ} (hz : z ≠ 1)
    {η : g ⟶ h} (hη : G.map η ≠ 0) : ¬ E.IsScalarMultiple z η η := by
  intro hr
  have h1 : (z - 1) • G.map η = 0 := by rw [sub_smul, one_smul, ← hG z η η hr, sub_self]
  exact hη ((smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hz))

/-- An equivalence preserving multiples determines the complex linear structure of its category:
any other such equivalence is, read through it, a functor preserving sums and multiples, as soon as
the category has binary biproducts. -/
theorem additive_and_linear_inv_comp [Limits.HasBinaryBiproducts B] [G.IsEquivalence]
    (hG : E.PreservesScalarMultiples G) {B' : Type w} [Category.{v} B'] [Preadditive B']
    [Linear ℂ B']
    {G' : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B'} [G'.IsEquivalence]
    (hG' : E.PreservesScalarMultiples G') :
    (G.inv ⋙ G').Additive ∧ Functor.Linear ℂ (G.inv ⋙ G') := by
  have hsmul : ∀ (z : ℂ) {X Y : B} (m : X ⟶ Y),
      (G.inv ⋙ G').map (z • m) = z • (G.inv ⋙ G').map m := fun z X Y m => by
    obtain ⟨θ, hθ⟩ := exists_isScalarMultiple E z (G.inv.map m)
    have e : θ = G.inv.map (z • m) := G.map_injective ((hG z _ θ hθ).trans (by
      rw [G.fun_inv_map, G.fun_inv_map, Linear.smul_comp, Linear.comp_smul]; rfl))
    rw [Functor.comp_map, Functor.comp_map, ← e]
    exact hG' z _ θ hθ
  have : (G.inv ⋙ G').PreservesZeroMorphisms :=
    ⟨fun X Y => by simpa using hsmul 0 (0 : X ⟶ Y)⟩
  have : Limits.PreservesBinaryBiproducts (G.inv ⋙ G') :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts _
  have := Functor.additive_of_preservesBinaryBiproducts (G.inv ⋙ G')
  exact ⟨this, ⟨fun m z => hsmul z m⟩⟩

/-- Preserving scalar multiples is linearity: for multiplication by numbers it is being linear,
and along a functor from a linear category that takes the multiples of a morphism to its scalar
multiples a functor preserving them becomes linear. -/
theorem linear_of_preservesScalarMultiples :
    (∀ {A : Type w} [Category.{v} A] [Preadditive A] [Linear ℂ A] {B : Type w} [Category.{v} B]
      [Preadditive B] [Linear ℂ B] (G : A ⥤ B) [G.Additive],
      IsLinearFor (fun z {g h : A} (η θ : g ⟶ h) => θ = z • η) G ↔ Functor.Linear ℂ G) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
      {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
      {A : Type w} [Category.{v} A] [Preadditive A] [Linear ℂ A] {B : Type w} [Category.{v} B]
      [Preadditive B] [Linear ℂ B]
      (Φ : A ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f'))
      (G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B),
      (∀ (z : ℂ) {X Y : A} (m : X ⟶ Y), E.IsScalarMultiple z (Φ.map m) (Φ.map (z • m))) →
        E.PreservesScalarMultiples G → Functor.Linear ℂ (Φ ⋙ G) :=
  ⟨fun G => isLinearFor_iff_linear G,
    by
      intro C E x y f f' A _ _ _ B _ _ _ Φ G hΦ hG
      exact ⟨fun m z => hG z _ _ (hΦ z m)⟩⟩

end Comparisons

section Action

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The embedding is full and faithful on the closed 2-morphisms of the unit. -/
theorem full_and_faithful_incl :
    (hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
      (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))).Full ∧
    (hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
      (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))).Faithful :=
  ⟨full_closedTwoMap E.model_complete.1 (isSymmetricMonoidal_part E) E.incl
    fun hx hx' _ _ _ _ hk hk' => (full_and_faithful_twoHomMap_of_isDwyerKan _
      (E.model_complete.1.1 _) ((isSymmetricMonoidal_part E).1 _) (E.fullyFaithful _ _)
        hx hx' hk hk').1,
  faithful_closedTwoMap E.model_complete.1 (isSymmetricMonoidal_part E) E.incl
    fun hx hx' _ _ _ _ hk hk' => (full_and_faithful_twoHomMap_of_isDwyerKan _
      (E.model_complete.1.1 _) ((isSymmetricMonoidal_part E).1 _) (E.fullyFaithful _ _)
        hx hx' hk hk').2⟩

/-- The identity of vector spaces, named by its label, is isomorphic to the identity of an
identity at the unit. -/
theorem exists_unit_cell_vect {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) :
    ∃ e : (A.obj (0 : ℕ)).Obj,
      SSet.π₀.mk (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) =
          SSet.π₀.mk (P.obj (FinTensorCat.vect ℂ)) ∧
        SSet.π₀.mk ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect ℂ))) =
          SSet.π₀.mk (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ))) ∧
        Nonempty (hoCat.mk (((A.obj (1 : ℕ)).homSpace _ _).idHom
            (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ)))) ≅
          hoCat.mk (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ))))) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj
    (P.two_id (FinBimodCat.regular (FinTensorCat.vect ℂ)))
  exact ⟨e, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he,
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 (P.one_regular _)).symm, ⟨i.symm⟩⟩

/-- An endomorphism of the unit is a scalar for one number only. -/
theorem eq_of_isUnitScalar {z w : ℂ}
    {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (H : E.IsUnitScalar z φ) (H' : E.IsUnitScalar w φ) : z = w := by
  obtain ⟨_, _⟩ := full_and_faithful_incl E
  obtain ⟨m, ψ, hψ, i, hi⟩ := H
  obtain ⟨m', ψ', hψ', i', hi'⟩ := H'
  let Fβ := hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
    (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))
  let k : m ≅ m' := Fβ.preimageIso (i.symm ≪≫ i')
  have hk : k.hom ≫ ψ' ≫ k.inv = ψ := Fβ.map_injective (by
    rw [hi] at hi'
    rw [← cancel_epi i.hom, ← cancel_mono i.inv]
    simp [Fβ, k, Functor.preimageIso]
    simpa [Fβ] using hi'.symm)
  let Fα := hoCat.map (closedTwoMap ((E.toFus ≫ fusGamma.ι E.pres).app (0 : ℕ))
    ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((E.toFus ≫ fusGamma.ι E.pres).naturality (SegalGamma.unitHom (1 : ℕ))))
  have h' : IsUnitMultiple (Fα.map ψ) (vectScalar E.pres 1) (vectScalar E.pres w) := by
    rw [← hk, Functor.map_comp, Functor.map_comp]
    exact isUnitMultiple_conj hψ' (Fα.mapIso k)
  exact vectScalar_injective E.pres (isUnitMultiple_unique E.pres.monoidal.1 hψ h')

/-- Two endomorphisms of one 2-morphism of the unit that are the same scalar are equal. -/
theorem isUnitScalar_unique {z : ℂ}
    {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} {φ φ' : a ⟶ a}
    (H : E.IsUnitScalar z φ) (H' : E.IsUnitScalar z φ') : φ = φ' := by
  obtain ⟨_, _⟩ := full_and_faithful_incl E
  obtain ⟨m, ψ, hψ, i, hi⟩ := H
  obtain ⟨m', ψ', hψ', i', hi'⟩ := H'
  let Fβ := hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
    (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))
  let k : m ≅ m' := Fβ.preimageIso (i.symm ≪≫ i')
  let Fα := hoCat.map (closedTwoMap ((E.toFus ≫ fusGamma.ι E.pres).app (0 : ℕ))
    ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ((E.toFus ≫ fusGamma.ι E.pres).naturality (SegalGamma.unitHom (1 : ℕ))))
  have : Fα.Faithful := faithful_closedTwoMap E.model_complete.1 E.pres.monoidal.1
    (E.toFus ≫ fusGamma.ι E.pres) fun hx hx' _ _ _ _ hk hk' =>
      (full_and_faithful_twoHomMap_model E.pres E.model_complete.1 E.toFus
        (E.toFus_weakEquivalence _) hx hx' hk hk').2
  have h' : IsUnitMultiple (Fα.map (k.hom ≫ ψ' ≫ k.inv)) (vectScalar E.pres 1)
      (vectScalar E.pres z) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact isUnitMultiple_conj hψ' (Fα.mapIso k)
  obtain ⟨e, hz, hk, ⟨j⟩⟩ := exists_unit_cell_vect E.pres
  rw [vectScalar_one] at hψ h'
  have hψ'' : ψ = k.hom ≫ ψ' ≫ k.inv := Fα.map_injective
    (eq_of_isUnitMultiple_unit_cell E.pres.monoidal.1 hz hk j hψ h')
  rw [hi, hi', hψ'']
  simp [Fβ, k, Functor.preimageIso]

/-- Scalars of one 2-morphism of the unit compose as the numbers multiply. -/
theorem isUnitScalar_comp {z w : ℂ}
    {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} {φ φ' : a ⟶ a}
    (H : E.IsUnitScalar z φ) (H' : E.IsUnitScalar w φ') : E.IsUnitScalar (z * w) (φ ≫ φ') := by
  obtain ⟨_, _⟩ := full_and_faithful_incl E
  obtain ⟨m, ψ, hψ, i, hi⟩ := H
  obtain ⟨m', ψ', hψ', i', hi'⟩ := H'
  let Fβ := hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
    (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))
  let k : m ≅ m' := Fβ.preimageIso (i.symm ≪≫ i')
  refine ⟨m, ψ ≫ k.hom ≫ ψ' ≫ k.inv, ?_, i, ?_⟩
  · have h := isUnitMultiple_comp_comp E.pres.monoidal.1 hψ
      (isUnitMultiple_conj hψ' ((hoCat.map (closedTwoMap
        ((E.toFus ≫ fusGamma.ι E.pres).app (0 : ℕ)) ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
          ((E.toFus ≫ fusGamma.ι E.pres).naturality (SegalGamma.unitHom (1 : ℕ))))).mapIso k))
    rw [vectScalar_comp, vectScalar_comp, mul_one] at h
    simpa using h
  · rw [hi, hi']
    simp [Fβ, k, Functor.preimageIso]

/-- Every endomorphism of an identity 2-morphism of the unit of the part is a scalar. -/
theorem exists_number_isUnitScalar {c : hoCat (closedTwoZero (E.part.obj (0 : ℕ)))}
    (φ : (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
      (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c) :
    ∃ z, E.IsUnitScalar z φ := by
  have hP := isSymmetricMonoidal_part E
  have hA := E.pres.monoidal.1
  obtain ⟨m, ψ, i, hi, hm⟩ := exists_closedTwoMap_eq E.model_complete.1 hP E.incl
    (fun hx hx' _ _ _ _ hk hk' => (full_and_faithful_twoHomMap_of_isDwyerKan _
      (E.model_complete.1.1 _) (hP.1 _) (E.fullyFaithful _ _) hx hx' hk hk').1) φ
  obtain ⟨c', hc'⟩ := hm (E.toFus ≫ fusGamma.ι E.pres)
  obtain ⟨e, -, -, -⟩ := exists_unit_cell_vect E.pres
  obtain ⟨j⟩ := nonempty_closedTwoZero_iso (hA.1 (0 : ℕ)) hA.isWeakEquivalence_toUnit_obj_zero e
    ((hoCat.map (zeroFactor (E.tc.map toZeroHom) _ _)).obj
      (hoCat.mk (E.pres.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)))))) c'
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple hA
    ((hoCat.map (closedTwoMap ((E.toFus ≫ fusGamma.ι E.pres).app (0 : ℕ))
      ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
        ((E.toFus ≫ fusGamma.ι E.pres).naturality (SegalGamma.unitHom (1 : ℕ))))).map ψ)
    ((hoCat.map (closedTwoUnit (E.tc.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫
      eqToIso hc'.symm) (vectScalar E.pres 1)
  obtain ⟨z, rfl⟩ := vectScalar_surjective E.pres θ
  exact ⟨z, m, ψ, hθ, i, hi⟩

variable {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- A 3-morphism has one multiple by each number. -/
theorem isScalarMultiple_unique {z : ℂ} {η θ θ' : g ⟶ h} (H : E.IsScalarMultiple z η θ)
    (H' : E.IsScalarMultiple z η θ') : θ = θ' := by
  obtain ⟨a, φ, hφ, hθ⟩ := H
  obtain ⟨a', φ', hφ', hθ'⟩ := H'
  obtain ⟨-, -, -, -, i, -⟩ := id hθ
  obtain ⟨-, -, -, -, i', -⟩ := id hθ'
  have e := isUnitScalar_unique E hφ (isUnitScalar_conj E z hφ' (i.symm ≪≫ i'))
  exact isUnitMultiple_unique (isSymmetricMonoidal_part E) hθ
    (e ▸ isUnitMultiple_conj hθ' (i.symm ≪≫ i'))

/-- The scalars of the unit act on every 2-morphism, not only at the unit: the identity of any
2-morphism has exactly one multiple by each number, and it is the product with that scalar. -/
theorem existsUnique_isScalarMultiple_id (z : ℂ)
    (g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')) :
    ∃! θ : g ⟶ g, E.IsScalarMultiple z (𝟙 g) θ :=
  (exists_isScalarMultiple E z (𝟙 g)).imp fun _ h => ⟨h, fun _ h' => isScalarMultiple_unique E h' h⟩

/-- A multiple by `w` of a multiple by `z` is the multiple by `z * w`. -/
theorem isScalarMultiple_trans {z w : ℂ} {η θ κ : g ⟶ h} (H : E.IsScalarMultiple z η θ)
    (H' : E.IsScalarMultiple w θ κ) : E.IsScalarMultiple (z * w) η κ := by
  obtain ⟨a, φ, hφ, hθ⟩ := H
  obtain ⟨a', φ', hφ', hκ⟩ := H'
  obtain ⟨-, -, -, -, i, -⟩ := id hθ
  obtain ⟨-, -, -, -, i', -⟩ := id hκ
  exact ⟨a, _, isUnitScalar_comp E hφ (isUnitScalar_conj E w hφ' (i.symm ≪≫ i')),
    isUnitMultiple_trans (isSymmetricMonoidal_part E) hθ
      (isUnitMultiple_conj hκ (i.symm ≪≫ i'))⟩

/-- At an identity 2-morphism of the unit the identity is its own multiple by `1` alone, and every
endomorphism is the multiple of the identity by one number. -/
theorem existsUnique_isScalarMultiple {e : (E.part.obj (0 : ℕ)).Obj}
    {z : (E.part.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((E.part.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((E.part.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((E.part.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((E.part.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    (θ : hoCat.mk v ⟶ hoCat.mk v) : ∃! c : ℂ, E.IsScalarMultiple c (𝟙 (hoCat.mk v)) θ := by
  have hP := isSymmetricMonoidal_part E
  obtain ⟨a, φ, H⟩ := exists_isUnitMultiple_of_unit_cell hP hz hk i θ
  obtain ⟨-, -, -, -, j, -⟩ := id H
  have H' := isUnitMultiple_conj H j
  obtain ⟨c, hc⟩ := exists_number_isUnitScalar E (j.hom ≫ φ ≫ j.inv)
  refine ⟨c, ⟨_, _, hc, H'⟩, fun c' hc' => ?_⟩
  obtain ⟨a', φ', hφ', H''⟩ := hc'
  obtain ⟨-, -, -, -, j', -⟩ := id H''
  refine eq_of_isUnitScalar E (isUnitScalar_conj E c' hφ' j') ?_
  rwa [eq_of_isUnitMultiple_unit_cell hP hz hk i (isUnitMultiple_conj H'' j') H']

/-- So multiples differ: the identity of an identity 2-morphism of the unit is no multiple of
itself by another number than `1`. -/
theorem not_isScalarMultiple_self_unit (e : (E.part.obj (0 : ℕ)).Obj) {c : ℂ} (hc : c ≠ 1) :
    let k := (E.part.obj (1 : ℕ)).idHom (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)
    let v := hoCat.mk (((E.part.obj (1 : ℕ)).homSpace _ _).idHom k)
    ¬ E.IsScalarMultiple c (𝟙 v) (𝟙 v) := fun H =>
  hc ((existsUnique_isScalarMultiple E rfl rfl (Iso.refl _) _).unique H
    (isScalarMultiple_one E _))

/-- The number of an endomorphism of the unit that comes from a model of `Fus` is read off the
labels: it is `z` when its product with the identity of the identity of vector spaces is `z` times
that identity. -/
theorem isUnitScalar_map_iff (z : ℂ)
    {m : hoCat (closedTwo (E.model.map (SegalGamma.unitHom (1 : ℕ))))} (ψ : m ⟶ m) :
    E.IsUnitScalar z ((hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
        (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))).map ψ) ↔
      IsUnitMultiple ((hoCat.map (closedTwoMap ((E.toFus ≫ fusGamma.ι E.pres).app (0 : ℕ))
        ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
          ((E.toFus ≫ fusGamma.ι E.pres).naturality (SegalGamma.unitHom (1 : ℕ))))).map ψ)
        (𝟙 _) (vectScalar E.pres z) := by
  rw [← vectScalar_one]
  constructor
  · rintro ⟨m', ψ', hψ', i, hi⟩
    obtain ⟨_, _⟩ := full_and_faithful_incl E
    let Fβ := hoCat.map (closedTwoMap (E.incl.app (0 : ℕ)) (E.incl.app (1 : ℕ))
      (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))
    let k : m ≅ m' := Fβ.preimageIso i
    have hk : ψ = k.hom ≫ ψ' ≫ k.inv := Fβ.map_injective (by
      rw [hi]
      simp [Fβ, k, Functor.preimageIso])
    rw [hk, Functor.map_comp, Functor.map_comp]
    exact isUnitMultiple_conj hψ' ((hoCat.map _).mapIso k)
  · intro H
    exact ⟨m, ψ, H, Iso.refl _, by simp⟩

/-- At the identity of the identity of a unit, `z` times the identity is the number `z`. -/
theorem isScalarMultiple_id_iff_isUnitScalar (z : ℂ) (e : (E.part.obj (0 : ℕ)).Obj)
    (θ : (hoCat.map (twoHomImage (E.part.map (SegalGamma.unitHom (1 : ℕ)))
        ((E.part.obj (0 : ℕ)).idHom e) ((E.part.obj (0 : ℕ)).idHom e))).obj
          (hoCat.mk (((E.part.obj (0 : ℕ)).homSpace e e).idHom ((E.part.obj (0 : ℕ)).idHom e))) ⟶
      (hoCat.map (twoHomImage (E.part.map (SegalGamma.unitHom (1 : ℕ)))
        ((E.part.obj (0 : ℕ)).idHom e) ((E.part.obj (0 : ℕ)).idHom e))).obj
          (hoCat.mk (((E.part.obj (0 : ℕ)).homSpace e e).idHom ((E.part.obj (0 : ℕ)).idHom e)))) :
    E.IsScalarMultiple z (𝟙 _) θ ↔
      E.IsUnitScalar z ((hoCat.map (toClosedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ)))
        ((E.part.obj (0 : ℕ)).idHom e) ((E.part.obj (0 : ℕ)).idHom e))).map θ) := by
  refine ⟨fun ⟨a, φ, hφ, h⟩ => ?_, fun h => ⟨_, _, h,
    isUnitMultiple_toClosedTwo (isSymmetricMonoidal_part E) _ _ _ θ⟩⟩
  obtain ⟨i, hi⟩ := exists_conj_of_isUnitMultiple_id (isSymmetricMonoidal_part E) e θ h
  rw [hi]
  exact isUnitScalar_conj E z hφ i

/-- Every 2-morphism of the part has, for each number, one endomorphism that is that scalar. -/
theorem existsUnique_isScalar (z : ℂ)
    (g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')) :
    ∃! φ : g ⟶ g, E.IsScalar z φ :=
  existsUnique_isScalarMultiple_id E z g

/-- The identity of every 2-morphism is the scalar `1`. -/
theorem isScalar_one (g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')) :
    E.IsScalar 1 (𝟙 g) :=
  isScalarMultiple_one E _

/-- Scalars compose as the numbers multiply. -/
theorem isScalar_comp {z w : ℂ}
    {g : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')} {φ ψ : g ⟶ g}
    (H : E.IsScalar z φ) (H' : E.IsScalar w ψ) : E.IsScalar (z * w) (ψ ≫ φ) := by
  have h := isScalarMultiple_comp E H' φ
  rw [Category.id_comp] at h
  exact isScalarMultiple_trans E H h

/-- At an identity 2-morphism of the unit every endomorphism is the scalar of exactly one number. -/
theorem existsUnique_isScalar_unit {e : (E.part.obj (0 : ℕ)).Obj}
    {z : (E.part.obj (1 : ℕ)).Obj}
    (hz : SSet.π₀.mk (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk z)
    {k : ((E.part.obj (1 : ℕ)).homSpace z z).Obj}
    (hk : SSet.π₀.mk ((E.part.obj (1 : ℕ)).idHom z) = SSet.π₀.mk k)
    {v : (((E.part.obj (1 : ℕ)).homSpace z z).homSpace k k).Obj}
    (i : hoCat.mk (((E.part.obj (1 : ℕ)).homSpace z z).idHom k) ≅ hoCat.mk v)
    (θ : hoCat.mk v ⟶ hoCat.mk v) : ∃! c : ℂ, E.IsScalar c θ :=
  existsUnique_isScalarMultiple E hz hk i θ

/-- So the identity of the identity of the unit is the scalar of no other number than `1`. -/
theorem not_isScalar_id_unit (e : (E.part.obj (0 : ℕ)).Obj) {c : ℂ} (hc : c ≠ 1) :
    let k := (E.part.obj (1 : ℕ)).idHom (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)
    let v := hoCat.mk (((E.part.obj (1 : ℕ)).homSpace _ _).idHom k)
    ¬ E.IsScalar c (𝟙 v) :=
  not_isScalarMultiple_self_unit E e hc

/-- Some functor preserving scalar multiples is not zero and is fully faithful at an identity
2-morphism of the unit: its endomorphisms are the linear maps of a nonzero vector space, the
morphisms out of it spanning vector spaces in which multiples are multiples. -/
theorem exists_preservesScalarMultiples_ne_zero (e : (E.part.obj (0 : ℕ)).Obj) :
    let k := (E.part.obj (1 : ℕ)).idHom (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)
    let v := hoCat.mk (((E.part.obj (1 : ℕ)).homSpace _ _).idHom k)
    ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace _ _).homSpace k k) ⥤ ModuleCat.{0} ℂ,
      E.PreservesScalarMultiples G ∧ ¬ Limits.IsZero (G.obj v) ∧
        Function.Bijective fun θ : v ⟶ v => G.map θ := by
  intro k v
  let S (d : hoCat (((E.part.obj (1 : ℕ)).homSpace _ _).homSpace k k)) :
      Submodule ℂ ((v ⟶ d) →₀ ℂ) :=
    Submodule.span ℂ {u | ∃ (z : ℂ) (η θ : v ⟶ d), E.IsScalarMultiple z η θ ∧
      u = Finsupp.single θ 1 - z • Finsupp.single η 1}
  have hS : ∀ {c d} (ξ : c ⟶ d),
      S c ≤ (S d).comap (Finsupp.lmapDomain ℂ ℂ fun η : v ⟶ c => η ≫ ξ) := fun {c d} ξ => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, η, θ, h, rfl⟩
    refine Submodule.subset_span ⟨z, η ≫ ξ, θ ≫ ξ, isScalarMultiple_comp E h ξ, ?_⟩
    simp [Finsupp.mapDomain_sub]
  let G : hoCat (((E.part.obj (1 : ℕ)).homSpace _ _).homSpace k k) ⥤ ModuleCat.{0} ℂ :=
    { obj := fun d => ModuleCat.of ℂ (((v ⟶ d) →₀ ℂ) ⧸ S d)
      map := fun ξ => ModuleCat.ofHom (Submodule.mapQ _ _ _ (hS ξ))
      map_id := fun d => by
        ext η
        simp
      map_comp := fun ξ ζ => by
        ext η
        simp }
  have key := fun θ : v ⟶ v => existsUnique_isScalarMultiple E rfl rfl (Iso.refl _) θ
  choose χ hχ hu using key
  have hle : S v ≤ LinearMap.ker (Finsupp.linearCombination ℂ χ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, η, θ, h, rfl⟩
    have e : χ η * z = χ θ := hu θ _ (isScalarMultiple_trans E (hχ η) h)
    simp [← e, mul_comm]
  have h1 : χ (𝟙 v) = 1 := (hu _ _ (isScalarMultiple_one E _)).symm
  have hv : ∀ θ : v ⟶ v, (Submodule.Quotient.mk (Finsupp.single θ 1) : ((v ⟶ v) →₀ ℂ) ⧸ S v) =
      χ θ • Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1) := fun θ => by
    refine (Submodule.Quotient.eq (S v)).2 (Submodule.subset_span ⟨χ θ, 𝟙 v, θ, hχ θ, ?_⟩)
    simp
  have hG : ∀ θ : v ⟶ v, (G.map θ).hom (Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1)) =
      Submodule.Quotient.mk (Finsupp.single θ 1) := fun θ => by
    show Submodule.mapQ _ _ _ (hS θ) _ = _
    simp
  have hnum : ∀ θ : v ⟶ v,
      (S v).liftQ _ hle (Submodule.Quotient.mk (Finsupp.single θ 1)) = χ θ := fun θ => by
    simp
  refine ⟨G, fun z c d η θ h => ?_, fun h0 => ?_, fun θ θ' e' => ?_, fun m => ?_⟩
  · ext ξ
    obtain ⟨a, φ, hφ, hθ⟩ := h
    refine (Submodule.Quotient.eq (S d)).2 (Submodule.subset_span ⟨z, ξ ≫ η, ξ ≫ θ,
      ⟨a, φ, hφ, isUnitMultiple_comp_left (isSymmetricMonoidal_part E) ξ hθ⟩, ?_⟩)
    simp
  · have := congrArg ((S v).liftQ _ hle)
      (show (Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1) : ((v ⟶ v) →₀ ℂ) ⧸ S v) = 0 from
        @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero h0) _ _)
    simp [h1] at this
  · have e : χ θ = χ θ' := by
      have := congrArg (fun t => (S v).liftQ _ hle
        (t.hom (Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1)))) e'
      simp only [hG, hnum] at this
      exact this
    exact isScalarMultiple_unique E (hχ θ) (e ▸ hχ θ')
  · obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _
      (m.hom (Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1)))
    obtain ⟨θ, hθ⟩ := exists_isScalarMultiple E (Finsupp.linearCombination ℂ χ c) (𝟙 v)
    refine ⟨θ, ModuleCat.hom_ext (LinearMap.ext fun u => ?_)⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [Submodule.Quotient.mk_add, map_add, hp, hq]
    | single η r =>
      have eη : (Submodule.Quotient.mk (Finsupp.single η r) : ((v ⟶ v) →₀ ℂ) ⧸ S v) =
          (r * χ η) • Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1) := by
        rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, hv η, smul_smul]
      have ec : ∀ c : (v ⟶ v) →₀ ℂ, (Submodule.Quotient.mk c : ((v ⟶ v) →₀ ℂ) ⧸ S v) =
          Finsupp.linearCombination ℂ χ c • Submodule.Quotient.mk (Finsupp.single (𝟙 v) 1) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add p q hp hq => rw [Submodule.Quotient.mk_add, map_add, add_smul, hp, hq]
        | single t s =>
          rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, hv t, smul_smul, map_smul]
          simp
      rw [eη, map_smul, map_smul, hG, hv, ← hu θ _ hθ, ← hc, ec c]

/-- Only `η` is the product of `η` with the identities. -/
theorem eq_of_isMultipleBy_id {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidal D) {x y : (D.obj (1 : ℕ)).Obj}
    {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsMultipleBy (D := D) (fun {a} φ => φ = 𝟙 a) η θ) : θ = η := by
  obtain ⟨a, φ, rfl, h'⟩ := H
  exact eq_of_isUnitMultiple_id hD h'

/-- With the identities of the unit as the class, only the identity of a 2-morphism is a scalar. -/
theorem eq_id_of_isScalarBy_id {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidal D) {x y : (D.obj (1 : ℕ)).Obj}
    {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {g : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f')} {θ : g ⟶ g}
    (H : IsScalarBy (D := D) (fun {a} φ => φ = 𝟙 a) θ) : θ = 𝟙 g :=
  eq_of_isMultipleBy_id hD H

end Action

end HigherFusion.ScalarsTests
