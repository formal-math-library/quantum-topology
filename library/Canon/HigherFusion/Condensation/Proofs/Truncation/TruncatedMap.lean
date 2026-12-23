import Canon.HigherCat.NCategory
import Canon.Lemmas.HigherCat.ToComponents
import Canon.HigherFusion.Condensation.Proofs.Calculus.Retract

/-!
# Maps that see no cell above the top dimension

A map of n-uple simplicial spaces is truncated when, on every space of top cells between
parallel cells, it identifies homotopically any two families of points with the same path
components. The identity of a complete n-fold Segal space is truncated exactly when it is an
n-category. Truncated maps are closed under composition with any map, under cancelling levelwise
weak equivalences on either side and under homotopy. If an object `u` condenses onto `e`, a map out
of a product whose value at `e` is an equivalence and whose value at `u` is truncated has an
n-category as its source: this is how n-categories pass to their condensates.

## Main definitions

* `HigherFusion.Condensation.IsTruncatedMap f`

## Main results

* `HigherFusion.Condensation.isTruncatedMap_id_iff_isNCategory`
* `HigherFusion.Condensation.isTruncatedMap_id_of_condenses`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- The map `b` is truncated: on every space of top cells between parallel cells of its source,
two maps from a simplicial set with one effect on path components become homotopic after `b`. -/
def IsTruncatedMap : {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} n} → (X ⟶ Y) → Prop
  | 0, X, _, b => ∀ (T : SSet.{u}) (f g : T ⟶ X.obj (op (zeroIndex 0))),
      SSet.mapπ₀ f = SSet.mapπ₀ g →
        HomotopyClass.mk (f ≫ b.app _) = HomotopyClass.mk (g ≫ b.app _)
  | _ + 1, X, _, b => ∀ p q : X.Obj, IsTruncatedMap (homSpaceMap b p q)

variable {n : ℕ}

/-- A truncated map is truncated on spaces of arrows, whatever the names of the images. -/
theorem IsTruncatedMap.homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)} {b : X ⟶ Y}
    (h : IsTruncatedMap b) {p q : X.Obj} {p' q' : Y.Obj} (hp : objMap b p = p')
    (hq : objMap b q = q') : IsTruncatedMap (homSpaceMapOfEq b hp hq) := by
  subst hp hq
  exact h p q

/-- A truncated map followed by any map is truncated. -/
theorem IsTruncatedMap.postcomp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {b : X ⟶ Y},
    IsTruncatedMap b → ∀ c : Y ⟶ Z, IsTruncatedMap (b ≫ c)
  | 0, _, _, _, b, h, c => by
    intro T f g hfg
    simpa only [NatTrans.comp_app, Category.assoc] using
      HomotopyClass.mk_comp_congr_left (h T f g hfg) (c.app _)
  | n + 1, X, Y, Z, b, h, c => by
    intro p q
    rw [homSpaceMap_comp b c p q]
    exact (h p q).postcomp _

/-- Any map followed by a truncated map is truncated. -/
theorem IsTruncatedMap.precomp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {b : Y ⟶ Z},
    IsTruncatedMap b → ∀ a : X ⟶ Y, IsTruncatedMap (a ≫ b)
  | 0, _, _, _, b, h, a => by
    intro T f g hfg
    simpa only [NatTrans.comp_app, Category.assoc] using
      h T (f ≫ a.app _) (g ≫ a.app _) (by
        funext c
        rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, hfg])
  | n + 1, X, Y, Z, b, h, a => by
    intro p q
    rw [homSpaceMap_comp a b p q]
    exact (h _ _).precomp _

/-- A levelwise weak equivalence after a map can be cancelled. -/
theorem IsTruncatedMap.of_postcomp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}
    {b : X ⟶ Y} {w : Y ⟶ Z}, IsTruncatedMap (b ≫ w) → (∀ K, SSet.KanComplex (Y.obj K)) →
    (∀ K, SSet.KanComplex (Z.obj K)) → (∀ K, IsWeakEquivalence (w.app K)) → IsTruncatedMap b
  | 0, _, _, _, b, w, h, kY, kZ, we => by
    intro T f g hfg
    have := kY (op (zeroIndex 0))
    have := kZ (op (zeroIndex 0))
    refine (bijective_postcomp_of_isWeakEquivalence (we _) T).1 ?_
    simpa only [HomotopyClass.postcomp_mk, NatTrans.comp_app, Category.assoc] using h T f g hfg
  | n + 1, X, Y, Z, b, w, h, kY, kZ, we => by
    intro p q
    have h' := h p q
    rw [homSpaceMap_comp b w p q] at h'
    exact h'.of_postcomp (kanComplex_homSpace_obj kY _ _) (kanComplex_homSpace_obj kZ _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kY kZ we)

/-- A map homotopic to a truncated map, by a path of maps, is truncated. -/
theorem IsTruncatedMap.of_path {X Y : NUpleSimplicialSpace.{u} n} (G : X ⟶ Y ⋙ ihom Δ[1])
    {v v' : X ⟶ Y} (h₀ : ∀ K, G.app K ≫ pathSpace.ev (Y.obj K) 0 = v.app K)
    (h₁ : ∀ K, G.app K ≫ pathSpace.ev (Y.obj K) 1 = v'.app K)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (h : IsTruncatedMap v) : IsTruncatedMap v' := by
  let ev : Fin 2 → (Y ⋙ ihom Δ[1] ⟶ Y) := fun i =>
    { app := fun K => pathSpace.ev (Y.obj K) i
      naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) i }
  have e₀ : G ≫ ev 0 = v := NatTrans.ext (funext h₀)
  have e₁ : G ≫ ev 1 = v' := NatTrans.ext (funext h₁)
  have kP : ∀ K, SSet.KanComplex ((Y ⋙ ihom Δ[1]).obj K) := fun K => by
    have := kY K
    exact kanComplex_pathSpace _
  have hG : IsTruncatedMap G := IsTruncatedMap.of_postcomp (w := ev 0) (e₀ ▸ h) kP kY fun K => by
    have := kY K
    exact isWeakEquivalence_pathSpace_ev _ 0
  exact e₁ ▸ hG.postcomp (ev 1)

/-- Whether the value of a map out of a product is truncated depends only on the path component of
the object at which it is evaluated. -/
theorem IsTruncatedMap.actionAt_congr {H Q R : NUpleSimplicialSpace.{u} n} (a : H ⊗ Q ⟶ R)
    (kH : ∀ K, SSet.KanComplex (H.obj K)) (kR : ∀ K, SSet.KanComplex (R.obj K)) {h h' : H.Obj}
    (e : SSet.π₀.mk h = SSet.π₀.mk h') (hb : IsTruncatedMap (actionAt a h)) :
    IsTruncatedMap (actionAt a h') := by
  have := kH (op (zeroIndex n))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge h h').2 (nonempty_edge_of_π₀_mk_eq _ e)
  let γ : NUpleSimplicialSpace.Obj (H ⋙ ihom Δ[1]) := SSet.yonedaEquiv c
  have hγ : ∀ {z : H.Obj} (i : Fin 2),
      c ≫ pathSpace.ev (H.obj (op (zeroIndex n))) i = SSet.const z →
        (pathSpace.ev (H.obj (op (zeroIndex n))) i).app (op ⦋0⦌) γ = z := fun i hz =>
    (SSet.yonedaEquiv_comp c _).symm.trans
      ((congrArg SSet.yonedaEquiv hz).trans (SSet.yonedaEquiv_const _))
  refine IsTruncatedMap.of_path (actionFamily Δ[1] a γ) (fun K => ?_) (fun K => ?_) kR hb
  · rw [actionFamily_app_ev a γ 0 K, hγ 0 h₀]
  · rw [actionFamily_app_ev a γ 1 K, hγ 1 h₁]

/-- The identity of a single homotopically discrete space is truncated, and conversely. -/
theorem isTruncatedMap_id_iff_isHomotopicallyDiscrete (X : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (X.obj (op (zeroIndex 0)))] :
    IsTruncatedMap (𝟙 X) ↔ IsHomotopicallyDiscrete (X.obj (op (zeroIndex 0))) := by
  let A : SSet.{u} := X.obj (op (zeroIndex 0))
  let d : A ⟶ discrete.obj (SSet.π₀ A) := discreteHomEquiv.symm id
  have hd : ∀ x : A _⦋0⦌, d.app _ x = SSet.π₀.mk x := fun x =>
    (discreteHomEquiv_mk d x).symm.trans (congrFun (discreteHomEquiv.apply_symm_apply _) _)
  constructor
  · intro h
    let rep : SSet.π₀ A → A _⦋0⦌ := fun c => (SSet.π₀.mk_surjective c).choose
    let s : discrete.obj (SSet.π₀ A) ⟶ A :=
      { app := fun k => ↾fun c => A.map (SimplexCategory.const k.unop ⦋0⦌ 0).op (rep c)
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun c => ?_
          change A.map _ (rep c) = A.map θ (A.map _ (rep c))
          rw [← Functor.map_comp_apply]
          rfl }
    have hrep : ∀ c, SSet.π₀.mk (rep c) = c := fun c => (SSet.π₀.mk_surjective c).choose_spec
    have hs : ∀ c, s.app (op ⦋0⦌) c = rep c := fun c => by
      change A.map _ (rep c) = rep c
      rw [SimplexCategory.const_eq_id]
      simp
    refine isWeakEquivalence_of_homotopyInverse d s ?_ (congrArg HomotopyClass.mk ?_)
    · have := h A (d ≫ s) (𝟙 A) (by
        funext c
        induction c with | _ x =>
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        change SSet.π₀.mk (s.app _ (d.app _ x)) = SSet.π₀.mk x
        rw [hd, hs, hrep])
      simpa using this
    · refine discreteHomEquiv.injective (funext fun c => ?_)
      induction c with | _ y =>
      rw [discreteHomEquiv_mk, discreteHomEquiv_mk]
      change d.app _ (s.app _ y) = y
      rw [hd, hs, hrep]
  · intro h T f g hfg
    have : SSet.KanComplex (discrete.obj (SSet.π₀ A)) := discrete_kanComplex _
    refine (bijective_postcomp_of_isWeakEquivalence (w := d) h T).1 ?_
    simp only [NatTrans.id_app, Category.comp_id, HomotopyClass.postcomp_mk]
    refine congrArg HomotopyClass.mk (discreteHomEquiv.injective (funext fun c => ?_))
    induction c with | _ x =>
    rw [discreteHomEquiv_mk, discreteHomEquiv_mk]
    change d.app _ (f.app _ x) = d.app _ (g.app _ x)
    rw [hd, hd, ← SSet.mapπ₀_mk f, ← SSet.mapπ₀_mk g, hfg]

/-- A complete n-fold Segal space is an n-category exactly when its identity is truncated. -/
theorem isTruncatedMap_id_iff_isNCategory : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n},
    IsCompleteNFoldSegal X → (IsTruncatedMap (𝟙 X) ↔ IsNCategory X)
  | 0, X, hX => by
    have := hX.2.1 (zeroIndex 0)
    exact (isTruncatedMap_id_iff_isHomotopicallyDiscrete X).trans
      ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩
  | n + 1, X, hX => by
    refine ⟨fun h => ⟨hX, fun x y => ?_⟩, fun h p q => ?_⟩
    · refine (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hX x y)).1 ?_
      have h' := h x y
      rwa [homSpaceMap_id] at h'
    · rw [homSpaceMap_id]
      exact (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hX p q)).2 (h.2 p q)

/-- If the identity of the target of a levelwise weak equivalence is truncated, so is that of its
source. -/
theorem isTruncatedMap_id_of_levelwise {X Y : NUpleSimplicialSpace.{u} n} (w : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hw : ∀ K, IsWeakEquivalence (w.app K)) (h : IsTruncatedMap (𝟙 Y)) :
    IsTruncatedMap (𝟙 X) := by
  refine IsTruncatedMap.of_postcomp (w := w) ?_ kX kY hw
  have := h.precomp w
  simpa using this

/-- If the identity of the source of a levelwise weak equivalence is truncated, so is that of its
target. -/
theorem isTruncatedMap_id_map_of_levelwise : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (w : X ⟶ Y), (∀ K, SSet.KanComplex (X.obj K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
    (∀ K, IsWeakEquivalence (w.app K)) → IsTruncatedMap (𝟙 X) → IsTruncatedMap (𝟙 Y)
  | 0, X, Y, w, kX, kY, hw, h => by
    have := kX (op (zeroIndex 0))
    have := kY (op (zeroIndex 0))
    exact (isTruncatedMap_id_iff_isHomotopicallyDiscrete Y).2
      ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence (hw _)).1
        ((isTruncatedMap_id_iff_isHomotopicallyDiscrete X).1 h))
  | n + 1, X, Y, w, kX, kY, hw, h => by
    intro p q
    rw [homSpaceMap_id]
    obtain ⟨P, -, -, e, -, -, kP, -, he, -, hpath⟩ := exists_pathMap (𝟙 Y) kY kY
    obtain ⟨a, ha⟩ := exists_π₀_mk_objMap_eq w hw p
    obtain ⟨b, hb⟩ := exists_π₀_mk_objMap_eq w hw q
    obtain ⟨γ, hγ, hγ'⟩ := hpath (objMap w a) p ha
    obtain ⟨δ, hδ, hδ'⟩ := hpath (objMap w b) q hb
    have h₀ : IsTruncatedMap (𝟙 (X.homSpace a b)) := by
      have h' := h a b
      rwa [homSpaceMap_id] at h'
    have h₁ := isTruncatedMap_id_map_of_levelwise (homSpaceMap w a b)
      (kanComplex_homSpace_obj kX _ _) (kanComplex_homSpace_obj kY _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kX kY hw) h₀
    have h₂ := isTruncatedMap_id_of_levelwise (homSpaceMapOfEq (e 0) hγ hδ)
      (kanComplex_homSpace_obj kP _ _) (kanComplex_homSpace_obj kY _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (e 0) hγ hδ kP kY (he 0)) h₁
    exact isTruncatedMap_id_map_of_levelwise (homSpaceMapOfEq (e 1) hγ' hδ')
      (kanComplex_homSpace_obj kP _ _) (kanComplex_homSpace_obj kY _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (e 1) hγ' hδ' kP kY (he 1)) h₂

/-- A truncated map stays truncated when paired with a map through levelwise contractible
spaces. -/
theorem IsTruncatedMap.lift_of_contractible {P Q X Y : NUpleSimplicialSpace.{u} n} {b : Q ⟶ Y}
    (hb : IsTruncatedMap b) (s : Q ⟶ P) (c : P ⟶ X) (kP : ∀ K, SSet.KanComplex (P.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (t : P ⟶ (Functor.const _).obj Δ[0])
    (ht : ∀ K, IsWeakEquivalence (t.app K)) :
    IsTruncatedMap (lift (s ≫ c) b) ∧ IsTruncatedMap (lift b (s ≫ c)) := by
  have kPY : ∀ K, SSet.KanComplex ((P ⊗ Y).obj K) := fun K => by
    have := kP K
    have := kY K
    exact kanComplex_tensor _ _
  have h : IsTruncatedMap (lift s b) := IsTruncatedMap.of_postcomp (w := snd P Y)
    (by rwa [lift_snd]) kPY kY (isWeakEquivalence_snd_app_of_toPoint t ht)
  have h₁ := h.postcomp (c ▷ Y)
  have h₂ := h₁.postcomp (lift (snd X Y) (fst X Y))
  rw [lift_whiskerRight] at h₁ h₂
  refine ⟨h₁, ?_⟩
  simpa only [comp_lift, lift_fst, lift_snd] using h₂

/-- A levelwise weak equivalence before a map can be cancelled. -/
theorem IsTruncatedMap.of_precomp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}
    {w : X ⟶ Y} {b : Y ⟶ Z}, IsTruncatedMap (w ≫ b) → (∀ K, SSet.KanComplex (X.obj K)) →
    (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, SSet.KanComplex (Z.obj K)) →
    (∀ K, IsWeakEquivalence (w.app K)) → IsTruncatedMap b
  | 0, X, Y, Z, w, b, h, kX, kY, kZ, we => by
    intro T f g hfg
    have := kX (op (zeroIndex 0))
    have := kY (op (zeroIndex 0))
    obtain ⟨f', hf⟩ := (bijective_postcomp_of_isWeakEquivalence (we _) T).2 (HomotopyClass.mk f)
    obtain ⟨f', rfl⟩ := HomotopyClass.mk_surjective f'
    obtain ⟨g', hg⟩ := (bijective_postcomp_of_isWeakEquivalence (we _) T).2 (HomotopyClass.mk g)
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective g'
    rw [HomotopyClass.postcomp_mk] at hf hg
    have e : SSet.mapπ₀ f' = SSet.mapπ₀ g' := by
      funext c
      refine (we _).bijective_mapπ₀.1 ?_
      rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, mapπ₀_eq_of_homotopyClass_mk_eq hf,
        mapπ₀_eq_of_homotopyClass_mk_eq hg, hfg]
    have h' := h T f' g' e
    simp only [NatTrans.comp_app, ← Category.assoc] at h'
    exact ((HomotopyClass.mk_comp_congr_left hf (b.app _)).symm.trans h').trans
      (HomotopyClass.mk_comp_congr_left hg (b.app _))
  | n + 1, X, Y, Z, w, b, h, kX, kY, kZ, we => by
    intro p q
    obtain ⟨x, hx⟩ := exists_π₀_mk_objMap_eq w we p
    obtain ⟨y, hy⟩ := exists_π₀_mk_objMap_eq w we q
    have h₀ := h x y
    rw [homSpaceMap_comp w b x y] at h₀
    have h₁ := h₀.of_precomp (kanComplex_homSpace_obj kX _ _) (kanComplex_homSpace_obj kY _ _)
      (kanComplex_homSpace_obj kZ _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kX kY we)
    obtain ⟨P, P', F, e, d, hFd, kP, kP', he, hd, hpath⟩ := exists_pathMap b kY kZ
    obtain ⟨γ, hγ, hγ'⟩ := hpath (objMap w x) p hx
    obtain ⟨δ, hδ, hδ'⟩ := hpath (objMap w y) q hy
    have h₂ : IsTruncatedMap (homSpaceMap (F ≫ d 0) γ δ) := by
      rw [hFd 0, homSpaceMap_comp (e 0) b γ δ]
      have h₁' : IsTruncatedMap (homSpaceMap b (objMap (e 0) γ) (objMap (e 0) δ)) := by
        rw [hγ, hδ]; exact h₁
      exact h₁'.precomp _
    rw [homSpaceMap_comp F (d 0) γ δ] at h₂
    have h₃ := (h₂.of_postcomp (kanComplex_homSpace_obj kP' _ _) (kanComplex_homSpace_obj kZ _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (d 0) rfl rfl kP' kZ (hd 0))).postcomp
      (homSpaceMap (d 1) (objMap F γ) (objMap F δ))
    rw [← homSpaceMap_comp F (d 1) γ δ] at h₃
    have h₄ : IsTruncatedMap (homSpaceMap (e 1 ≫ b) γ δ) := by rw [← hFd 1]; exact h₃
    rw [homSpaceMap_comp (e 1) b γ δ] at h₄
    have h₅ := h₄.of_precomp (kanComplex_homSpace_obj kP _ _) (kanComplex_homSpace_obj kY _ _)
      (kanComplex_homSpace_obj kZ _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (e 1) rfl rfl kP kY (he 1))
    subst hγ' hδ'
    exact h₅

section Whisker

variable {H Q R : NUpleSimplicialSpace.{u} (n + 1)} (a : H ⊗ Q ⟶ R) (hQ : IsNFoldSegal Q)
  (hR : IsNFoldSegal R) {x y z : H.Obj} (τ : (H.compSpace x y z).Obj) {p q : Q.Obj}

include hQ hR

/-- If the value at the second edge of a witness is truncated, so is that at its composite. -/
theorem IsTruncatedMap.homAct_compComposite_of_second
    (hn : IsTruncatedMap (actionAt (homAct a (x := y) (y := z) (p := p) (q := q) rfl rfl)
      (objMap (H.compSecond x y z) τ))) :
    IsTruncatedMap (actionAt (homAct a (x := x) (y := z) (p := p) (q := q) rfl rfl)
      (objMap (H.compComposite x y z) τ)) := by
  let D := degenerateLeft Q p q ≫
    actionAt (compAct a (x := x) (y := y) (z := z) (p := p) (q := p) (r := q) rfl rfl rfl) τ
  have e₁ : D ≫ R.compFirst _ _ _ = homSource Q p q ≫
      (nearIdHom Q p ≫ actionAt (homAct a rfl rfl) (objMap (H.compFirst x y z) τ)) := by
    rw [← Category.assoc, ← degenerateLeft_comp_compFirst, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compFirst]
  have e₂ : D ≫ R.compSecond _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compSecond x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compSecond,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compSecond,
      Category.id_comp]
  have e₃ : D ≫ R.compComposite _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compComposite,
      Category.id_comp]
  have hnull : IsTruncatedMap (D ≫ R.compEdges _ _ _) := by
    rw [compEdges, comp_lift, e₁, e₂]
    exact (hn.lift_of_contractible _ _ (kanComplex_nearObj_obj hQ.kanComplex_level p)
      (kanComplex_homSpace_obj hR.kanComplex_level _ _) (nearObjToPoint Q p)
      (isWeakEquivalence_nearObjToPoint_app p)).1
  have h := (hnull.of_postcomp (kanComplex_compSpace_obj hR.kanComplex_level _ _ _)
    (kanComplex_homSpace_tensor hR _ _ _)
    (isWeakEquivalence_compEdges_app hR _ _ _)).postcomp (R.compComposite _ _ _)
  rwa [e₃] at h

/-- If the value at the first edge of a witness is truncated, so is that at its composite. -/
theorem IsTruncatedMap.homAct_compComposite_of_first
    (hn : IsTruncatedMap (actionAt (homAct a (x := x) (y := y) (p := p) (q := q) rfl rfl)
      (objMap (H.compFirst x y z) τ))) :
    IsTruncatedMap (actionAt (homAct a (x := x) (y := z) (p := p) (q := q) rfl rfl)
      (objMap (H.compComposite x y z) τ)) := by
  let D := degenerateRight Q p q ≫
    actionAt (compAct a (x := x) (y := y) (z := z) (p := p) (q := q) (r := q) rfl rfl rfl) τ
  have e₁ : D ≫ R.compFirst _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compFirst x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compFirst,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compFirst,
      Category.id_comp]
  have e₂ : D ≫ R.compSecond _ _ _ = homTarget Q p q ≫
      (nearIdHom Q q ≫ actionAt (homAct a rfl rfl) (objMap (H.compSecond x y z) τ)) := by
    rw [← Category.assoc, ← degenerateRight_comp_compSecond, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compSecond]
  have e₃ : D ≫ R.compComposite _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compComposite,
      Category.id_comp]
  have hnull : IsTruncatedMap (D ≫ R.compEdges _ _ _) := by
    rw [compEdges, comp_lift, e₁, e₂]
    exact (hn.lift_of_contractible _ _ (kanComplex_nearObj_obj hQ.kanComplex_level q)
      (kanComplex_homSpace_obj hR.kanComplex_level _ _) (nearObjToPoint Q q)
      (isWeakEquivalence_nearObjToPoint_app q)).2
  have h := (hnull.of_postcomp (kanComplex_compSpace_obj hR.kanComplex_level _ _ _)
    (kanComplex_homSpace_tensor hR _ _ _)
    (isWeakEquivalence_compEdges_app hR _ _ _)).postcomp (R.compComposite _ _ _)
  rwa [e₃] at h

end Whisker

/-- **Condensates of truncated spaces are truncated.** If `u` condenses onto `e`, the value of
`a : H ⊗ Q ⟶ R` at `e` is a levelwise weak equivalence and the value at `u` is truncated, then
the identity of `Q` is truncated. -/
theorem isTruncatedMap_id_of_condenses : ∀ {n : ℕ} {H Q R : NUpleSimplicialSpace.{u} n}
    (a : H ⊗ Q ⟶ R), IsNFoldSegal H → IsNFoldSegal Q → IsNFoldSegal R →
    (∀ K, SSet.KanComplex (H.obj K)) → (∀ K, SSet.KanComplex (Q.obj K)) →
    (∀ K, SSet.KanComplex (R.obj K)) → ∀ {u e : H.Obj}, Condenses H u e →
    (∀ K, IsWeakEquivalence ((actionAt a e).app K)) → IsTruncatedMap (actionAt a u) →
    IsTruncatedMap (𝟙 Q)
  | 0, H, Q, R, a, _, _, _, kH, kQ, kR, u, e, hue, he, hu => by
    obtain ⟨γ⟩ := hue
    refine IsTruncatedMap.of_postcomp (w := actionAt a e) ?_ kQ kR he
    rw [Category.id_comp]
    exact hu.actionAt_congr a kH kR (SSet.π₀.sound γ)
  | n + 1, H, Q, R, a, hH, hQ, hR, kH, kQ, kR, u, e, hue, he, hu => by
    intro p q
    rw [homSpaceMap_id]
    obtain ⟨t, c⟩ := hue.some
    obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := exists_compSpace_idHom_right hH (objMap (H.compFirst e u e) t)
    have kH' := kanComplex_homSpace_obj kH
    have kR' := kanComplex_homSpace_obj kR
    have h₀ := hu.homSpaceMapOfEq (objMap_actionAt a u p) (objMap_actionAt a u q)
    rw [homSpaceMapOfEq_actionAt a rfl rfl] at h₀
    have h₁ := IsTruncatedMap.homAct_compComposite_of_second a hQ hR τ
      (h₀.actionAt_congr _ (kH' u u) (kR' _ _) hτ₂.symm)
    have h₂ := IsTruncatedMap.homAct_compComposite_of_first a hQ hR t
      (h₁.actionAt_congr _ (kH' e u) (kR' _ _) hτ₃)
    refine isTruncatedMap_id_of_condenses (homAct a rfl rfl) (hH.homSpace e e)
      (hQ.homSpace p q) (hR.homSpace _ _) (kH' e e) (kanComplex_homSpace_obj kQ p q) (kR' _ _)
      ⟨c⟩ (fun K => ?_) h₂
    rw [← homSpaceMapOfEq_actionAt a rfl rfl (objMap_actionAt a e p) (objMap_actionAt a e q)]
    exact isWeakEquivalence_homSpaceMapOfEq_app (actionAt a e) _ _ kQ kR he K

end HigherFusion.Condensation
