/-
A cut cell with a zero side has a zero long side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ClosedThree
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# A cut with a zero side

A triangle whose three corners are the images of those of a triangle of the source of a map `u`
is, with constant paths, a triangle on three legs of the source, and its sides are the edges of
the triangle with constant paths, as arrows with both ends in the source.  If the objects of a
presentation lie on these legs, the value at a cut shows: when an equivalence with the bimodule
functors annihilates one of the short sides it annihilates the long side.

## Main results

* `FusionFieldTheory.Handles.exists_legsComp_vertex`: the triangle on the legs.
* `FusionFieldTheory.Handles.map_homOfEdge_relVertex_eq_zero_of_cut`: the zero.
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

section Triangle

variable {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 1)} (u : U ⟶ X)
  {K : Fin n → SimplexCategory}

/-- The ends of an edge are the images of those of an edge of the source if the three corners of
the triangle are. -/
theorem ends_edge_of_corners (t : ((X.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (e : ((U.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (hcorner : ∀ j : Fin 3,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) t =
        (((curryMap u).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
          (((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) e))
    (i : Fin 3) :
    (X.ends.app (op K)).app (op ⦋0⦌) (((X.curry.δ i).app (op K)).app (op ⦋0⦌) t) =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
        ((U.ends.app (op K)).app (op ⦋0⦌) (((U.curry.δ i).app (op K)).app (op ⦋0⦌) e)) := by
  have key : ∀ c : Fin 2,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app (op K)).app (op ⦋0⦌)
          (((X.curry.δ i).app (op K)).app (op ⦋0⦌) t) =
        (((curryMap u).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
          (((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app (op K)).app (op ⦋0⦌)
            (((U.curry.δ i).app (op K)).app (op ⦋0⦌) e)) := fun c =>
    ((vertex_face t (SimplexCategory.const_comp _ _ _).symm).symm.trans
      (hcorner ((SimplexCategory.δ i).toOrderHom c))).trans
      (congrArg _ (vertex_face e (SimplexCategory.const_comp _ _ _).symm))
  exact Prod.ext (key 0) (key 1)

/-- **The triangle on the legs.** A triangle with the corners of a triangle of the source is,
with constant paths, a triangle on three legs; its sides are its edges with constant paths. -/
theorem exists_legsComp_vertex (t : ((X.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (e : ((U.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (hcorner : ∀ j : Fin 3,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) t =
        (((curryMap u).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
          (((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) e)) :
    let f := (curryMap u).app (op ⦋0⦌)
    ∃ v : ((legsComp f f f).obj (op K)) _⦋0⦌,
      ((legsFirst f f f).app (op K)).app (op ⦋0⦌) v =
          relVertex u K _ _ (ends_edge_of_corners u t e hcorner 2) ∧
      ((legsSecond f f f).app (op K)).app (op ⦋0⦌) v =
          relVertex u K _ _ (ends_edge_of_corners u t e hcorner 0) ∧
      ((legsComposite f f f).app (op K)).app (op ⦋0⦌) v =
          relVertex u K _ _ (ends_edge_of_corners u t e hcorner 1) := by
  intro f
  let w : Fin 3 → ((U.curry _⦋0⦌).obj (op K)) _⦋0⦌ := fun j =>
    ((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) e
  let v : ((legsComp f f f).obj (op K)) _⦋0⦌ :=
    hoPullback.vertex t (w 0, (w 1, w 2))
      (Prod.ext (hcorner 0) (Prod.ext (hcorner 1) (hcorner 2)))
  have hw : ∀ (i : Fin 3) (c : Fin 2) (a : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ c ≫ SimplexCategory.δ i →
      w a = ((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app (op K)).app (op ⦋0⦌)
        (((U.curry.δ i).app (op K)).app (op ⦋0⦌) e) := fun i c a ha => vertex_face e ha
  refine ⟨v, ?_, ?_, ?_⟩
  · exact hoPullbackFunctor.map_app_app_vertex _ _ _ _ _ (op K) _ _ _ rfl
      (Prod.ext (hw 2 0 0 (by decide)) (hw 2 1 1 (by decide))) _
  · exact hoPullbackFunctor.map_app_app_vertex _ _ _ _ _ (op K) _ _ _ rfl
      (Prod.ext (hw 0 0 1 (by decide)) (hw 0 1 2 (by decide))) _
  · exact hoPullbackFunctor.map_app_app_vertex _ _ _ _ _ (op K) _ _ _ rfl
      (Prod.ext (hw 1 0 0 (by decide)) (hw 1 1 2 (by decide))) _

end Triangle

/-- An object of a one-fold space is determined by its point of level zero, and every point of
level zero is one. -/
theorem objZero_bijective {Y : NUpleSimplicialSpace.{0} 1} :
    Function.Bijective (Y.objZero : Y.Obj → (Y.zeroSlice _⦋0⦌) _⦋0⦌) := by
  let t := toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have e : t ≫ g = 𝟙 _ := funext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact @Subsingleton.elim _ (inferInstance : Subsingleton (⦋0⦌ ⟶ ⦋0⦌)) _ _
  have e₁ : Y.map t.op ≫ Y.map g.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ t) (𝟙 _), op_id, Y.map_id]
  have e₂ : Y.map g.op ≫ Y.map t.op = 𝟙 _ := by rw [← Y.map_comp, ← op_comp, e, op_id, Y.map_id]
  exact Function.bijective_iff_has_inverse.2 ⟨fun p => (Y.map g.op).app (op ⦋0⦌) p,
    fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) e₁,
    fun p => congrArg (fun φ => φ.app (op ⦋0⦌) p) e₂⟩

/-- The functor of a map takes the class of an edge to that of its image. -/
theorem exists_map_homOfEdge {Y Y' : NUpleSimplicialSpace.{0} 1} (f : Y ⟶ Y') {x y : Y.Obj}
    (d : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource Y.zeroSlice d = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice d = Y.objZero y) {d' : (Y'.zeroSlice _⦋1⦌) _⦋0⦌}
    (hd : (f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) d = d') :
    ∃ (hs' : edgeSource Y'.zeroSlice d' = Y'.objZero (objMap f x))
      (ht' : edgeTarget Y'.zeroSlice d' = Y'.objZero (objMap f y)),
      (hoCat.map f).map (hoCat.homOfEdge d hs ht) = hoCat.homOfEdge d' hs' ht' := by
  subst hd
  let F : Y.zeroSlice ⟶ Y'.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))
  have hF : ∀ z, (F.app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero z) = Y'.objZero (objMap f z) := fun z =>
    congrArg (fun g => g.app (op ⦋0⦌) z)
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
  refine ⟨(edgeSource_map F d).trans ((congrArg _ hs).trans (hF x)),
    (edgeTarget_map F d).trans ((congrArg _ ht).trans (hF y)), ?_⟩
  refine (hoCat.map_map_homMk f _).trans
    (congrArg (fun z => hoCat.homMk (x := objMap f x) (y := objMap f y) z) ?_)
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- Whether a functor annihilates the class of an edge does not depend on the names of its
ends. -/
theorem map_homOfEdge_eq_zero_congr {Y : NUpleSimplicialSpace.{0} 1} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] (V : hoCat Y ⥤ C) {d : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
    {x y x' y' : Y.Obj} {hs : edgeSource Y.zeroSlice d = Y.objZero x}
    {ht : edgeTarget Y.zeroSlice d = Y.objZero y} (h : V.map (hoCat.homOfEdge d hs ht) = 0)
    (hs' : edgeSource Y.zeroSlice d = Y.objZero x')
    (ht' : edgeTarget Y.zeroSlice d = Y.objZero y') :
    V.map (hoCat.homOfEdge d hs' ht') = 0 := by
  obtain rfl := objZero_bijective.1 (hs.symm.trans hs')
  obtain rfl := objZero_bijective.1 (ht.symm.trans ht')
  exact h

/-- An equivalence after one with values in its source annihilates exactly the images of zero. -/
theorem map_eq_zero_iff_of_square {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] (L : C ⥤ D) (V : D ⥤ C) [L.IsEquivalence] [V.IsEquivalence]
    {p p' : C} {x x' : D} (r : p ⟶ p') (ι : L.obj p ≅ x) (ι' : L.obj p' ≅ x') {g : x ⟶ x'}
    (h : L.map r ≫ ι'.hom = ι.hom ≫ g) : V.map g = 0 ↔ r = 0 := by
  have : (L ⋙ V).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full _
  have h' : (L ⋙ V).map r = (V.mapIso ι).hom ≫ V.map g ≫ (V.mapIso ι').inv := by
    rw [Functor.comp_map, ← Category.assoc, Iso.eq_comp_inv]
    simpa using congrArg V.map h
  refine ⟨fun hz => (L ⋙ V).map_injective ?_, fun hz => ?_⟩
  · rw [h', hz, Functor.map_zero]
    simp
  · rw [hz, Functor.map_zero] at h'
    rw [← cancel_epi (V.mapIso ι).hom, ← cancel_mono (V.mapIso ι').inv]
    simpa using h'.symm

/-- In a category with an action of pairs that annihilates zero, a natural family of isomorphisms
carries the vanishing of a side to that of the composite. -/
theorem map_eq_zero_of_cut {C D T : Type*} [Category C] [Category D] [Category T]
    [Limits.HasZeroMorphisms C] (L : C ⥤ D) (V : D ⥤ C) [L.IsEquivalence] [V.IsEquivalence]
    (F₁ F₂ F₃ : T ⥤ D) (pair : C → C → C)
    (w : ∀ {p p' q q' : C}, (p ⟶ p') → (q ⟶ q') → (pair p q ⟶ pair p' q'))
    (hw : ∀ {p p' q q' : C} (η : p ⟶ p') (θ : q ⟶ q'), η = 0 ∨ θ = 0 → w η θ = 0)
    (e : ∀ (x : T) (p q : C), (L.obj p ≅ F₁.obj x) → (L.obj q ≅ F₂.obj x) →
      (L.obj (pair p q) ≅ F₃.obj x))
    (he : ∀ {x x' : T} (u : x ⟶ x') {p p' q q' : C} (i : L.obj p ≅ F₁.obj x)
      (j : L.obj q ≅ F₂.obj x) (i' : L.obj p' ≅ F₁.obj x') (j' : L.obj q' ≅ F₂.obj x')
      (η : p ⟶ p') (θ : q ⟶ q'), L.map η ≫ i'.hom = i.hom ≫ F₁.map u →
      L.map θ ≫ j'.hom = j.hom ≫ F₂.map u →
        L.map (w η θ) ≫ (e x' p' q' i' j').hom = (e x p q i j).hom ≫ F₃.map u)
    {x x' : T} (u : x ⟶ x') (h : V.map (F₁.map u) = 0 ∨ V.map (F₂.map u) = 0) :
    V.map (F₃.map u) = 0 := by
  let i := L.objObjPreimageIso (F₁.obj x)
  let j := L.objObjPreimageIso (F₂.obj x)
  let i' := L.objObjPreimageIso (F₁.obj x')
  let j' := L.objObjPreimageIso (F₂.obj x')
  obtain ⟨η, hη⟩ := L.map_surjective (i.hom ≫ F₁.map u ≫ i'.inv)
  obtain ⟨θ, hθ⟩ := L.map_surjective (j.hom ≫ F₂.map u ≫ j'.inv)
  have hη' : L.map η ≫ i'.hom = i.hom ≫ F₁.map u := by simp [hη]
  have hθ' : L.map θ ≫ j'.hom = j.hom ≫ F₂.map u := by simp [hθ]
  exact (map_eq_zero_iff_of_square L V _ _ _ (he u i j i' j' η θ hη' hθ')).2
    (hw η θ (h.imp (map_eq_zero_iff_of_square L V η i i' hη').1
      (map_eq_zero_iff_of_square L V θ j j' hθ').1))

/-- An equivalence annihilates the image of the class of an edge exactly when it annihilates the
class of the image. -/
theorem map_map_homOfEdge_eq_zero_iff {W Y : NUpleSimplicialSpace.{0} 1} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] (S : W ⟶ Y) (V : hoCat Y ⥤ C) {a b : W.Obj}
    (v : (W.zeroSlice _⦋1⦌) _⦋0⦌) (ha : edgeSource W.zeroSlice v = W.objZero a)
    (hb : edgeTarget W.zeroSlice v = W.objZero b) {d : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
    (hd : (S.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) v = d) {x y : Y.Obj}
    (hs : edgeSource Y.zeroSlice d = Y.objZero x) (ht : edgeTarget Y.zeroSlice d = Y.objZero y) :
    V.map ((hoCat.map S).map (hoCat.homOfEdge v ha hb)) = 0 ↔
      V.map (hoCat.homOfEdge d hs ht) = 0 := by
  obtain ⟨hs', ht', hmap⟩ := exists_map_homOfEdge S v ha hb hd
  rw [show (hoCat.map S).map (hoCat.homOfEdge v ha hb) = _ from hmap]
  exact ⟨fun hz => map_homOfEdge_eq_zero_congr V hz _ _,
    fun hz => map_homOfEdge_eq_zero_congr V hz _ _⟩

open TensorCat.FinTensorCat (vect)

/-- Whiskerings of a zero transformation give zero. -/
theorem whiskerRight_comp_whiskerLeft_eq_zero {k : Type} [Field k]
    {M N Q : FinBimodCat k (vect k) (vect k)} {p p' : M ⟶ N} {q q' : N ⟶ Q} {η : p ⟶ p'}
    {θ : q ⟶ q'} (h : η = 0 ∨ θ = 0) : η ▷ q ≫ p' ◁ θ = 0 := by
  rcases h with rfl | rfl
  · rw [show (0 : p ⟶ p') ▷ q = 0 from (Bicategory.postcomp M q).map_zero _ _, Limits.zero_comp]
  · rw [show p' ◁ (0 : q ⟶ q') = 0 from (Bicategory.precomp Q p').map_zero _ _, Limits.comp_zero]

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ X)
  {c : (Functor.const _).obj Δ[0] ⟶ U.curry _⦋0⦌}
  (hc : c ≫ (curryMap (n := 1) u).app (op ⦋0⦌) =
    (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint
      (P.one (FinBimodCat.regular (vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  (hΦ : ∀ M, IsWeakEquivalence (Φ.app M)) (kU : ∀ M, SSet.KanComplex (U.obj M))
  (kX : ∀ M, SSet.KanComplex (X.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
  (V : hoCat (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))) ⥤
    (FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k))) [V.IsEquivalence]

include hc hΦ kU kX cU in
/-- **A cut with a zero side.** Let the vector spaces lie on the leg of `u` and let an equivalence
read the arrows with both ends in the source as bimodule functors.  If it annihilates the image
of a map of triangles on the legs at one of the short sides, it annihilates that at the long
one. -/
theorem map_legsComposite_eq_zero
    {a b : hoCat (legsComp (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))
      ((curryMap (n := 1) u).app (op ⦋0⦌)))} (σ : a ⟶ b)
    (h : V.map ((hoCat.map (legsFirst (n := 1) _ _ _)).map σ) = 0 ∨
      V.map ((hoCat.map (legsSecond (n := 1) _ _ _)).map σ) = 0) :
    V.map ((hoCat.map (legsComposite (n := 1) _ _ _)).map σ) = 0 := by
  have kF : ∀ K, SSet.KanComplex ((U.curry _⦋0⦌).obj K) := fun K => kU _
  have cF : ∀ K, IsWeakEquivalence (toUnit ((U.curry _⦋0⦌).obj K)) := fun K => cU _
  obtain ⟨cut, hcut⟩ := exists_cutIso P Φ hc hc hc kX hΦ kF cF kF cF kF cF
  have := isEquivalence_legsLabel P Φ hc hc kX hΦ kF cF kF cF
  exact map_eq_zero_of_cut (legsLabel P Φ hc hc) V _ _ _ 
    (fun p q : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k) => p ≫ q)
    (fun {_ p' q _} η θ => Bicategory.whiskerRight η q ≫ Bicategory.whiskerLeft p' θ)
    (fun {_ _ _ _} η θ => whiskerRight_comp_whiskerLeft_eq_zero)
    cut hcut σ h

include hc hΦ kU kX cU in
/-- **A cut triangle with a zero side.** If the equivalence annihilates one of the short edges of
a triangle with the corners of one of the source, it annihilates the long one. -/
theorem map_homOfEdge_relVertex_eq_zero_of_cut
    (t : ((X.curry _⦋2⦌).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
    (e : ((U.curry _⦋2⦌).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
    (hcorner : ∀ j : Fin 3,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op _)).app (op ⦋0⦌) t =
        (((curryMap (n := 1) u).app (op ⦋0⦌)).app (op _)).app (op ⦋0⦌)
          (((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op _)).app (op ⦋0⦌) e))
    {x y : Fin 3 → (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).Obj}
    (hs : ∀ i, edgeSource (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).zeroSlice
      (relVertex (m := 1) u _ _ _ (ends_edge_of_corners (n := 1) u t e hcorner i)) = (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).objZero (x i))
    (ht : ∀ i, edgeTarget (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).zeroSlice
      (relVertex (m := 1) u _ _ _ (ends_edge_of_corners (n := 1) u t e hcorner i)) = (legsHom (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).objZero (y i))
    (hzero : V.map (hoCat.homOfEdge _ (hs 2) (ht 2)) = 0 ∨
      V.map (hoCat.homOfEdge _ (hs 0) (ht 0)) = 0) :
    V.map (hoCat.homOfEdge _ (hs 1) (ht 1)) = 0 := by
  obtain ⟨v, hv₂, hv₀, hv₁⟩ := exists_legsComp_vertex (n := 1) u t e hcorner
  obtain ⟨a, ha⟩ := objZero_bijective.2 (edgeSource (legsComp (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).zeroSlice v)
  obtain ⟨b, hb⟩ := objZero_bijective.2 (edgeTarget (legsComp (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))).zeroSlice v)
  exact (map_map_homOfEdge_eq_zero_iff (legsComposite (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))) V v ha.symm hb.symm hv₁ _ _).1
    (map_legsComposite_eq_zero P u Φ hc hΦ kU kX cU V _ (hzero.imp
      (map_map_homOfEdge_eq_zero_iff (legsFirst (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))) V v ha.symm hb.symm hv₂ _ _).2
      (map_map_homOfEdge_eq_zero_iff (legsSecond (n := 1) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌)) ((curryMap (n := 1) u).app (op ⦋0⦌))) V v ha.symm hb.symm hv₀ _ _).2))

end FusionFieldTheory.Handles
