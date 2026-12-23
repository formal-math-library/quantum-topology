/-
Arrows with both ends in a contractible source and endomorphisms in the homotopy category.
-/
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Components of arrows with both ends in a contractible space

For a map `v : U ⟶ X` of 1-uple simplicial spaces with `U` levelwise contractible, the arrows
of `X` between the images of two given objects of `U` have the components of the arrows with
both ends in `U`.  The two evaluations of paths in `U` have one action on these components, both
being inverse to that of the constant paths, and they are naturally isomorphic on homotopy
categories.  So the paths to a base object identify the images of all objects with that of the
base, and an arrow has the component of an endomorphism of the base exactly when the
identifications carry one to the other.

## Main results

* `FusionFieldTheory.exists_iso_forall_endsClass_eq_iff`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The paths in the levels of an n-uple simplicial space. -/
noncomputable def pathUple (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n :=
  X ⋙ ihom (Δ[1] : SSet.{u})

/-- The constant paths. -/
noncomputable def pathUpleConst (X : NUpleSimplicialSpace.{u} n) : X ⟶ pathUple X where
  app K := pathSpace.const (X.obj K)
  naturality K K' φ := by
    change _ ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _ ≫ (ihom Δ[1]).map _
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
      whiskerLeft_snd]

/-- The evaluation of paths at an end. -/
noncomputable def pathUpleEv (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) : pathUple X ⟶ X where
  app K := pathSpace.ev (X.obj K) i
  naturality _ _ φ := pathSpace.map_ev (X.map φ) i

/-- Evaluation undoes the constant paths. -/
theorem pathUpleConst_ev (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) :
    pathUpleConst X ≫ pathUpleEv X i = 𝟙 X :=
  NatTrans.ext (funext fun K => pathSpace.const_ev (X.obj K) i)

/-- The map induced on paths. -/
noncomputable def pathUpleMap {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    pathUple X ⟶ pathUple Y :=
  Functor.whiskerRight f _

/-- Evaluation is natural. -/
theorem pathUpleMap_ev {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (i : Fin 2) :
    pathUpleMap f ≫ pathUpleEv Y i = pathUpleEv X i ≫ f :=
  NatTrans.ext (funext fun K => pathSpace.map_ev (f.app K) i)

/-- The constant paths are natural. -/
theorem pathUpleConst_naturality {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    f ≫ pathUpleConst Y = pathUpleConst X ≫ pathUpleMap f := by
  refine NatTrans.ext (funext fun K => ?_)
  change _ ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _ ≫ (ihom Δ[1]).map _
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]

/-- The comparison of arrows between images with arrows with both ends in the source is natural
for commuting squares. -/
theorem homSpaceMapOfEq_comp_homSpaceToRelHom {U X U' X' : NUpleSimplicialSpace.{u} (n + 1)}
    (u : U ⟶ X) (u' : U' ⟶ X') (a : U ⟶ U') (b : X ⟶ X') (w : u ≫ b = a ≫ u') (d₀ d₁ : U.Obj)
    (h₀ : objMap b (objMap u d₀) = objMap u' (objMap a d₀))
    (h₁ : objMap b (objMap u d₁) = objMap u' (objMap a d₁)) :
    homSpaceMapOfEq b h₀ h₁ ≫ homSpaceToRelHom u' (objMap a d₀) (objMap a d₁) =
      homSpaceToRelHom u d₀ d₁ ≫ relHomMap a b w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.id_comp _).trans ?_
    ext : 1 <;> simp [objPoint_comp_curryMap]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Conjugation by an equality of objects is undone by the inverse conjugation. -/
theorem eqToHom_conj {C : Type*} [Category C] {x x' y : C} (e : x = y) (e' : x' = y) (f : y ⟶ y) :
    eqToHom e.symm ≫ (eqToHom e ≫ f ≫ eqToHom e'.symm) ≫ eqToHom e' = f := by
  subst e e'
  simp

/-- A square through two morphisms between conjugates, conjugated back. -/
theorem comp_conj_of_naturality {C : Type*} [Category C] {P P' Q Q' x x' y : C} (e₀ : P = x)
    (e₀' : P' = x') (e₁ : Q = y) (e₁' : Q' = y) {t : P ⟶ Q} {t' : P' ⟶ Q'} {F : P ⟶ P'}
    {f : y ⟶ y} (h : F ≫ t' = t ≫ eqToHom e₁ ≫ f ≫ eqToHom e₁'.symm) :
    (eqToHom e₀.symm ≫ F ≫ eqToHom e₀') ≫ eqToHom e₀'.symm ≫ t' ≫ eqToHom e₁' =
      (eqToHom e₀.symm ≫ t ≫ eqToHom e₁) ≫ f := by
  subst e₀ e₀' e₁ e₁'
  simpa using h

variable {U X : NUpleSimplicialSpace.{u} 1}

/-- The class of an arrow between the images of two objects, among the arrows with both ends in
the source. -/
noncomputable def endsClass (v : U ⟶ X) (d₀ d₁ : U.Obj)
    (a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    SSet.π₀ ((relHom v).obj (op (zeroIndex 0))) :=
  SSet.π₀.mk (objMap (homSpaceToRelHom v d₀ d₁) a)

/-- Classes of arrows are carried by commuting squares to those of the images. -/
theorem endsClass_map {U' X' : NUpleSimplicialSpace.{u} 1} (v : U ⟶ X) (v' : U' ⟶ X')
    (a : U ⟶ U') (b : X ⟶ X') (w : v ≫ b = a ≫ v') (d₀ d₁ : U.Obj) {d₀' d₁' : U'.Obj}
    (hd₀ : objMap a d₀ = d₀') (hd₁ : objMap a d₁ = d₁')
    (h₀ : objMap b (objMap v d₀) = objMap v' d₀') (h₁ : objMap b (objMap v d₁) = objMap v' d₁')
    (g : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    SSet.mapπ₀ ((relHomMap a b w).app (op (zeroIndex 0))) (endsClass v d₀ d₁ g) =
      endsClass v' d₀' d₁' (objMap (homSpaceMapOfEq b h₀ h₁) g) := by
  subst hd₀ hd₁
  exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (congrArg (fun t => objMap t g)
    (homSpaceMapOfEq_comp_homSpaceToRelHom v v' a b w d₀ d₁ h₀ h₁)).symm)

/-- Into a Segal space, equal classes of morphisms are equal classes among the arrows with both
ends in a contractible source, and conversely. -/
theorem endsClass_eq_iff (v : U ⟶ X) (d₀ d₁ : U.Obj) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsSegalSpace X.zeroSlice) (a b : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    endsClass v d₀ d₁ a = endsClass v d₀ d₁ b ↔ hoCat.homMk a = hoCat.homMk b := by
  have hb := (isWeakEquivalence_homSpaceToRelHom_app v d₀ d₁ kU kX cU
    (op (zeroIndex 0))).bijective_mapπ₀
  constructor
  · intro h
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (hb.1 ?_))
    exact ((SSet.mapπ₀_mk _ _).trans h).trans (SSet.mapπ₀_mk _ _).symm
  · intro h
    refine ((SSet.mapπ₀_mk _ _).symm.trans (congrArg _ ?_)).trans (SSet.mapπ₀_mk _ _)
    exact hoCat.π₀_mk_eq_of_homMk_eq hX h

/-- The class of an arrow is carried to that of its image, between named objects. -/
theorem map_homMk_eq_homSpaceMapOfEq {Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (g : (X.homSpace x y).Obj) :
    eqToHom (congrArg hoCat.mk hx.symm) ≫ (hoCat.map f).map (hoCat.homMk g) ≫
        eqToHom (congrArg hoCat.mk hy) =
      hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) g) := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (hoCat.map_map_homMk f g))

/-- The two evaluations of paths act in one way on the components of arrows with both ends in
the source, both inverting the constant paths. -/
theorem mapπ₀_relHomMap_pathUpleEv_eq (v : U ⟶ X) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M))
    (z : SSet.π₀ ((relHom (pathUpleMap v)).obj (op (zeroIndex 0)))) :
    SSet.mapπ₀ ((relHomMap (pathUpleEv U 0) (pathUpleEv X 0) (pathUpleMap_ev v 0)).app
        (op (zeroIndex 0))) z =
      SSet.mapπ₀ ((relHomMap (pathUpleEv U 1) (pathUpleEv X 1) (pathUpleMap_ev v 1)).app
        (op (zeroIndex 0))) z := by
  have hw := pathUpleConst_naturality v
  obtain ⟨y, rfl⟩ := (isWeakEquivalence_relHomMap_app (pathUpleConst U) (pathUpleConst X) hw kU kX
    (fun M => @kanComplex_pathSpace _ (kU M)) (fun M => @kanComplex_pathSpace _ (kX M))
    (fun _ => isWeakEquivalence_pathSpace_const _) (fun _ => isWeakEquivalence_pathSpace_const _)
    (op (zeroIndex 0))).bijective_mapπ₀.2 z
  have key : ∀ i, SSet.mapπ₀ ((relHomMap (pathUpleEv U i) (pathUpleEv X i)
        (pathUpleMap_ev v i)).app (op (zeroIndex 0)))
      (SSet.mapπ₀ ((relHomMap (pathUpleConst U) (pathUpleConst X) hw).app (op (zeroIndex 0))) y) =
        y := fun i => by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    have e : relHomMap (pathUpleConst U) (pathUpleConst X) hw ≫
        relHomMap (pathUpleEv U i) (pathUpleEv X i) (pathUpleMap_ev v i) = 𝟙 (relHom v) :=
      (relHomMap_comp _ _ hw _ _ (pathUpleMap_ev v i)).symm.trans
        ((relHomMap_congr _ (pathUpleConst_ev U i) (pathUpleConst_ev X i)).trans (relHomMap_id v))
    exact congrArg (fun t : relHom v ⟶ relHom v => (t.app (op (zeroIndex 0))).app (op ⦋0⦌) y) e
  exact (key 0).trans (key 1).symm

/-- The two evaluations of paths are isomorphic on the homotopy categories of a Segal space. -/
theorem nonempty_hoCat_map_pathUpleEv_iso (X : NUpleSimplicialSpace.{u} 1)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (hX : IsSegalSpace X.zeroSlice) :
    Nonempty (hoCat.map (pathUpleEv X 0) ≅ hoCat.map (pathUpleEv X 1)) := by
  obtain ⟨hS, hE⟩ := isEquivalence_hoCat_map_of_levelwise (pathUpleConst X) kX
    (fun M => @kanComplex_pathSpace _ (kX M)) fun M => isWeakEquivalence_pathSpace_const _
  have := hE (hS.1 hX)
  have hc : ∀ i, hoCat.map (pathUpleConst X) ⋙ hoCat.map (pathUpleEv X i) = 𝟭 _ := fun i => by
    rw [← hoCat.map_comp, pathUpleConst_ev, hoCat.map_id]
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (hoCat.map (pathUpleConst X)).asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (hoCat.map (pathUpleConst X)).inv
      (eqToIso ((hc 0).trans (hc 1).symm)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hoCat.map (pathUpleConst X)).asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _⟩

/-- An endomorphism at the common end of two paths of objects of the source lifts to the paths,
and its value at the starts has its class and makes a square with the two paths. -/
theorem exists_endsClass_eq_and_comp_eq (v : U ⟶ X) {d₀ d₁ d : U.Obj}
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsSegalSpace X.zeroSlice)
    (θ : hoCat.map (pathUpleEv X 0) ⟶ hoCat.map (pathUpleEv X 1)) (γ₀ γ₁ : (pathUple U).Obj)
    (hd₀ : objMap (pathUpleEv U 0) γ₀ = d₀) (hd₀' : objMap (pathUpleEv U 1) γ₀ = d)
    (hd₁ : objMap (pathUpleEv U 0) γ₁ = d₁) (hd₁' : objMap (pathUpleEv U 1) γ₁ = d)
    (h₀ : objMap (pathUpleEv X 0) (objMap (pathUpleMap v) γ₀) = objMap v d₀)
    (h₀' : objMap (pathUpleEv X 1) (objMap (pathUpleMap v) γ₀) = objMap v d)
    (h₁ : objMap (pathUpleEv X 0) (objMap (pathUpleMap v) γ₁) = objMap v d₁)
    (h₁' : objMap (pathUpleEv X 1) (objMap (pathUpleMap v) γ₁) = objMap v d)
    (b : (X.homSpace (objMap v d) (objMap v d)).Obj) :
    ∃ a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj,
      endsClass v d₀ d₁ a = endsClass v d d b ∧
        hoCat.homMk a ≫ eqToHom (congrArg hoCat.mk h₁.symm) ≫
            θ.app (hoCat.mk (objMap (pathUpleMap v) γ₁)) ≫ eqToHom (congrArg hoCat.mk h₁') =
          (eqToHom (congrArg hoCat.mk h₀.symm) ≫ θ.app (hoCat.mk (objMap (pathUpleMap v) γ₀)) ≫
            eqToHom (congrArg hoCat.mk h₀')) ≫ hoCat.homMk b := by
  obtain ⟨hS, hE⟩ := isEquivalence_hoCat_map_of_levelwise (pathUpleEv X 1)
    (fun M => @kanComplex_pathSpace _ (kX M)) kX fun M => isWeakEquivalence_pathSpace_ev _ _
  have := hE hX
  obtain ⟨g, hg⟩ := (hoCat.map (pathUpleEv X 1)).map_surjective
    (X := hoCat.mk (objMap (pathUpleMap v) γ₀)) (Y := hoCat.mk (objMap (pathUpleMap v) γ₁))
    (eqToHom (congrArg hoCat.mk h₀') ≫ hoCat.homMk b ≫ eqToHom (congrArg hoCat.mk h₁'.symm))
  obtain ⟨g, rfl⟩ := hoCat.exists_homMk_eq (hS.2 hX) g
  refine ⟨objMap (homSpaceMapOfEq (pathUpleEv X 0) h₀ h₁) g, ?_, ?_⟩
  · have hb : endsClass v d d (objMap (homSpaceMapOfEq (pathUpleEv X 1) h₀' h₁') g) =
        endsClass v d d b := by
      refine (endsClass_eq_iff v d d kU kX cU hX _ _).2 ?_
      refine (map_homMk_eq_homSpaceMapOfEq (pathUpleEv X 1) h₀' h₁' g).symm.trans ?_
      refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hg).trans ?_
      exact eqToHom_conj (congrArg hoCat.mk h₀') (congrArg hoCat.mk h₁') (hoCat.homMk b)
    exact ((endsClass_map _ v _ _ (pathUpleMap_ev v 0) γ₀ γ₁ hd₀ hd₁ h₀ h₁ g).symm.trans
      (mapπ₀_relHomMap_pathUpleEv_eq v kU kX _)).trans
      ((endsClass_map _ v _ _ (pathUpleMap_ev v 1) γ₀ γ₁ hd₀' hd₁' h₀' h₁' g).trans hb)
  · refine (congrArg (· ≫ _)
      (map_homMk_eq_homSpaceMapOfEq (pathUpleEv X 0) h₀ h₁ g).symm).trans ?_
    exact comp_conj_of_naturality (congrArg hoCat.mk h₀) (congrArg hoCat.mk h₁)
      (congrArg hoCat.mk h₀') (congrArg hoCat.mk h₁')
      ((θ.naturality (hoCat.homMk g)).trans
        (congrArg (θ.app (hoCat.mk (objMap (pathUpleMap v) γ₀)) ≫ ·) hg))

/-- **Transport into a base object of the source**: the images of the objects of the contractible
source are so identified with that of a base object that an arrow between two of them has the
class of an endomorphism of the base exactly when the identifications carry the one to the
other. -/
theorem exists_iso_forall_endsClass_eq_iff (v : U ⟶ X) (d : U.Obj)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsSegalSpace X.zeroSlice) :
    ∃ j : ∀ d₀ : U.Obj, hoCat.mk (objMap v d₀) ≅ hoCat.mk (objMap v d),
      ∀ (d₀ d₁ : U.Obj) (a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj)
        (b : (X.homSpace (objMap v d) (objMap v d)).Obj),
        endsClass v d₀ d₁ a = endsClass v d d b ↔
          hoCat.homMk a ≫ (j d₁).hom = (j d₀).hom ≫ hoCat.homMk b := by
  have := kU (op (zeroIndex 1))
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) :=
    ⟨fun a b => by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]⟩
  have path : ∀ d₀ : U.Obj, ∃ γ : (pathUple U).Obj,
      objMap (pathUpleEv U 0) γ = d₀ ∧ objMap (pathUpleEv U 1) γ = d := fun d₀ => by
    have hπ : SSet.π₀.mk (X := U.obj (op (zeroIndex 1))) d₀ = SSet.π₀.mk d :=
      (cU (op (zeroIndex 1))).bijective_mapπ₀.1 (Subsingleton.elim _ _)
    obtain ⟨q, hq₀, hq₁⟩ :=
      (pathSpace.exists_hom_iff_nonempty_edge d₀ d).2 (nonempty_edge_of_π₀_mk_eq _ hπ)
    exact ⟨SSet.yonedaEquiv q,
      (SSet.yonedaEquiv_comp q _).symm.trans ((congrArg SSet.yonedaEquiv hq₀).trans
        (SSet.yonedaEquiv_const d₀)),
      (SSet.yonedaEquiv_comp q _).symm.trans ((congrArg SSet.yonedaEquiv hq₁).trans
        (SSet.yonedaEquiv_const d))⟩
  choose γ hγ₀ hγ₁ using path
  have h₀ : ∀ d₀, objMap (pathUpleEv X 0) (objMap (pathUpleMap v) (γ d₀)) = objMap v d₀ :=
    fun d₀ => (congrArg (fun t => objMap t (γ d₀)) (pathUpleMap_ev v 0)).trans
      (congrArg (objMap v) (hγ₀ d₀))
  have h₁ : ∀ d₀, objMap (pathUpleEv X 1) (objMap (pathUpleMap v) (γ d₀)) = objMap v d :=
    fun d₀ => (congrArg (fun t => objMap t (γ d₀)) (pathUpleMap_ev v 1)).trans
      (congrArg (objMap v) (hγ₁ d₀))
  obtain ⟨θ⟩ := nonempty_hoCat_map_pathUpleEv_iso X kX hX
  refine ⟨fun d₀ => eqToIso (congrArg hoCat.mk (h₀ d₀).symm) ≪≫
    θ.app (hoCat.mk (objMap (pathUpleMap v) (γ d₀))) ≪≫ eqToIso (congrArg hoCat.mk (h₁ d₀)),
    fun d₀ d₁ a b => ?_⟩
  obtain ⟨a', ha', hj⟩ := exists_endsClass_eq_and_comp_eq v kU kX cU hX θ.hom (γ d₀) (γ d₁)
    (hγ₀ d₀) (hγ₁ d₀) (hγ₀ d₁) (hγ₁ d₁) (h₀ d₀) (h₁ d₀) (h₀ d₁) (h₁ d₁) b
  rw [← ha', endsClass_eq_iff v d₀ d₁ kU kX cU hX]
  refine ⟨fun h => h ▸ hj, fun h => ?_⟩
  exact (cancel_mono _).1 (h.trans hj.symm)

end FusionFieldTheory
