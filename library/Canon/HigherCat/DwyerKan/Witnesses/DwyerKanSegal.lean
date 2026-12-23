import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Dwyer–Kan equivalences of n-fold Segal spaces

Between n-fold Segal spaces Dwyer–Kan equivalences compose, are invariant under levelwise weak
homotopy equivalences of their source and target, and satisfy two out of three when the targets
are complete. Invariance is proved by induction on `n`: objects of the same path component are
joined through the diagram of paths, whose two evaluations are levelwise weak homotopy
equivalences, so that the spaces of arrows at the two pairs of objects correspond.

## Main statements

* `HigherCat.IsDwyerKanEquivalence.comp_of_isNFoldSegal`
* `HigherCat.isDwyerKanEquivalence_iff_of_levelwise`
* `HigherCat.IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Dwyer–Kan equivalences into n-fold Segal spaces compose. -/
theorem IsDwyerKanEquivalence.comp_of_isNFoldSegal : ∀ {n : ℕ}
    {X Y Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z}, IsDwyerKanEquivalence f →
      IsDwyerKanEquivalence g → IsNFoldSegal Z → IsDwyerKanEquivalence (f ≫ g)
  | 0, _, _, _, _, _, hf, hg, _ => IsWeakEquivalence.comp hf hg
  | n + 1, X, Y, Z, f, g, hf, hg, hZ => by
    refine ⟨fun z => ?_, fun x x' => ?_⟩
    · obtain ⟨y, hy⟩ := hg.1 z
      obtain ⟨x, hx⟩ := hf.1 y
      exact ⟨x, (IsEquivalentObj.map g hx).trans_of_isNFoldSegal hZ hy⟩
    · rw [homSpaceMap_comp]
      exact IsDwyerKanEquivalence.comp_of_isNFoldSegal (hf.2 x x') (hg.2 _ _) (hZ.homSpace _ _)

/-- The levelwise paths of a map `f : X ⟶ Y` of diagrams of Kan complexes: a map `F : P ⟶ Q` with
two evaluations to `f` that are levelwise weak homotopy equivalences, such that any two objects
of `X` in one path component are the evaluations of one object of `P`. -/
theorem exists_pathMap {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K)) :
    ∃ (P Q : NUpleSimplicialSpace.{u} n) (F : P ⟶ Q) (e : Fin 2 → (P ⟶ X))
      (d : Fin 2 → (Q ⟶ Y)),
      (∀ i, F ≫ d i = e i ≫ f) ∧ (∀ K, SSet.KanComplex (P.obj K)) ∧
        (∀ K, SSet.KanComplex (Q.obj K)) ∧ (∀ i K, IsWeakEquivalence ((e i).app K)) ∧
        (∀ i K, IsWeakEquivalence ((d i).app K)) ∧
        ∀ x x' : X.Obj, SSet.π₀.mk x = SSet.π₀.mk x' →
          ∃ γ : P.Obj, objMap (e 0) γ = x ∧ objMap (e 1) γ = x' := by
  refine ⟨X ⋙ ihom Δ[1], Y ⋙ ihom Δ[1], Functor.whiskerRight f (ihom Δ[1]),
    fun i => { app := fun K => pathSpace.ev (X.obj K) i
               naturality := fun _ _ φ => pathSpace.map_ev (X.map φ) i },
    fun i => { app := fun K => pathSpace.ev (Y.obj K) i
               naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) i },
    fun i => ?_, fun K => ?_, fun K => ?_, fun i K => isWeakEquivalence_pathSpace_ev _ i,
    fun i K => isWeakEquivalence_pathSpace_ev _ i, fun x x' h => ?_⟩
  · ext K : 2
    exact pathSpace.map_ev (f.app K) i
  · have := kX K
    exact kanComplex_pathSpace _
  · have := kY K
    exact kanComplex_pathSpace _
  · have := kX (op (zeroIndex n))
    obtain ⟨c, h₀, h₁⟩ :=
      (pathSpace.exists_hom_iff_nonempty_edge x x').2 (nonempty_edge_of_π₀_mk_eq _ h)
    refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
    · exact (SSet.yonedaEquiv_comp c _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const x))
    · exact (SSet.yonedaEquiv_comp c _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const x'))

/-- A Dwyer–Kan equivalence induces one on spaces of arrows, also with the images of the objects
given names. -/
theorem IsDwyerKanEquivalence.homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y} (h : IsDwyerKanEquivalence f) {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y)
    (hx' : objMap f x' = y') : IsDwyerKanEquivalence (homSpaceMapOfEq f hx hx') := by
  subst hx hx'
  exact h.2 x x'

/-- If Dwyer–Kan equivalences are invariant one level down, the maps induced on spaces of arrows
by the two rows of a square with levelwise weak homotopy equivalences as sides are Dwyer–Kan
equivalences together. -/
theorem isDwyerKanEquivalence_homSpaceMapOfEq_iff_of
    (H : ∀ {A B A' B' : NUpleSimplicialSpace.{u} n} {g : A ⟶ B} {g' : A' ⟶ B'} {a : A ⟶ A'}
      {b : B ⟶ B'}, g ≫ b = a ≫ g' → IsNFoldSegal A → IsNFoldSegal B → IsNFoldSegal A' →
      IsNFoldSegal B' → (∀ K, IsWeakEquivalence (a.app K)) →
      (∀ K, IsWeakEquivalence (b.app K)) → (∀ K, SSet.KanComplex (A.obj K)) →
      (∀ K, SSet.KanComplex (B.obj K)) → (∀ K, SSet.KanComplex (A'.obj K)) →
      (∀ K, SSet.KanComplex (B'.obj K)) →
      (IsDwyerKanEquivalence g ↔ IsDwyerKanEquivalence g'))
    {X Y X' Y' : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f') (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (hX' : IsNFoldSegal X') (hY' : IsNFoldSegal Y') (ha : ∀ K, IsWeakEquivalence (a.app K))
    (hb : ∀ K, IsWeakEquivalence (b.app K)) {x₀ x₁ : X.Obj} {y₀ y₁ : Y.Obj} {x₀' x₁' : X'.Obj}
    {y₀' y₁' : Y'.Obj} (hf₀ : objMap f x₀ = y₀) (hf₁ : objMap f x₁ = y₁)
    (ha₀ : objMap a x₀ = x₀') (ha₁ : objMap a x₁ = x₁') (hb₀ : objMap b y₀ = y₀')
    (hb₁ : objMap b y₁ = y₁') (hg₀ : objMap f' x₀' = y₀') (hg₁ : objMap f' x₁' = y₁') :
    IsDwyerKanEquivalence (homSpaceMapOfEq f hf₀ hf₁) ↔
      IsDwyerKanEquivalence (homSpaceMapOfEq f' hg₀ hg₁) := by
  have h₀ : objMap (f ≫ b) x₀ = y₀' := (congrArg (objMap b) hf₀).trans hb₀
  have h₁ : objMap (f ≫ b) x₁ = y₁' := (congrArg (objMap b) hf₁).trans hb₁
  have h₀' : objMap (a ≫ f') x₀ = y₀' := (congrArg (objMap f') ha₀).trans hg₀
  have h₁' : objMap (a ≫ f') x₁ = y₁' := (congrArg (objMap f') ha₁).trans hg₁
  refine H (a := homSpaceMapOfEq a ha₀ ha₁) (b := homSpaceMapOfEq b hb₀ hb₁) ?_
    (hX.homSpace _ _) (hY.homSpace _ _) (hX'.homSpace _ _) (hY'.homSpace _ _)
    (isWeakEquivalence_homSpaceMapOfEq_app a ha₀ ha₁ hX.kanComplex_level hX'.kanComplex_level ha)
    (isWeakEquivalence_homSpaceMapOfEq_app b hb₀ hb₁ hY.kanComplex_level hY'.kanComplex_level hb)
    (kanComplex_homSpace_obj hX.kanComplex_level _ _)
    (kanComplex_homSpace_obj hY.kanComplex_level _ _)
    (kanComplex_homSpace_obj hX'.kanComplex_level _ _)
    (kanComplex_homSpace_obj hY'.kanComplex_level _ _)
  exact ((homSpaceMapOfEq_comp f b hf₀ hf₁ hb₀ hb₁ h₀ h₁).symm.trans
    (homSpaceMapOfEq_congr w h₀ h₁ h₀' h₁')).trans
      (homSpaceMapOfEq_comp a f' ha₀ ha₁ hg₀ hg₁ h₀' h₁')

/-- If Dwyer–Kan equivalences are invariant one level down, the maps induced on spaces of arrows
at two pairs of objects in the same path components are Dwyer–Kan equivalences together. -/
theorem isDwyerKanEquivalence_homSpaceMap_iff_of_π₀
    (H : ∀ {A B A' B' : NUpleSimplicialSpace.{u} n} {g : A ⟶ B} {g' : A' ⟶ B'} {a : A ⟶ A'}
      {b : B ⟶ B'}, g ≫ b = a ≫ g' → IsNFoldSegal A → IsNFoldSegal B → IsNFoldSegal A' →
      IsNFoldSegal B' → (∀ K, IsWeakEquivalence (a.app K)) →
      (∀ K, IsWeakEquivalence (b.app K)) → (∀ K, SSet.KanComplex (A.obj K)) →
      (∀ K, SSet.KanComplex (B.obj K)) → (∀ K, SSet.KanComplex (A'.obj K)) →
      (∀ K, SSet.KanComplex (B'.obj K)) →
      (IsDwyerKanEquivalence g ↔ IsDwyerKanEquivalence g'))
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) {x₀ x₁ x₀' x₁' : X.Obj} (h₀ : SSet.π₀.mk x₀ = SSet.π₀.mk x₀')
    (h₁ : SSet.π₀.mk x₁ = SSet.π₀.mk x₁') :
    IsDwyerKanEquivalence (homSpaceMap f x₀ x₁) ↔
      IsDwyerKanEquivalence (homSpaceMap f x₀' x₁') := by
  obtain ⟨P, Q, F, e, d, w, kP, kQ, he, hd, hγ⟩ :=
    exists_pathMap f hX.kanComplex_level hY.kanComplex_level
  have hP : IsNFoldSegal P :=
    (isNFoldSegal_iff_of_levelwise (e 0) kP hX.kanComplex_level (he 0)).2 hX
  have hQ : IsNFoldSegal Q :=
    (isNFoldSegal_iff_of_levelwise (d 0) kQ hY.kanComplex_level (hd 0)).2 hY
  obtain ⟨γ₀, p₀, q₀⟩ := hγ x₀ x₀' h₀
  obtain ⟨γ₁, p₁, q₁⟩ := hγ x₁ x₁' h₁
  have hev : ∀ (i : Fin 2) γ, objMap (d i) (objMap F γ) = objMap f (objMap (e i) γ) :=
    fun i γ => congrArg (fun t : P ⟶ Y => objMap t γ) (w i)
  have e₀ := isDwyerKanEquivalence_homSpaceMapOfEq_iff_of H (w 0) hP hQ hX hY (he 0) (hd 0)
    rfl rfl p₀ p₁ ((hev 0 γ₀).trans (congrArg (objMap f) p₀))
    ((hev 0 γ₁).trans (congrArg (objMap f) p₁)) rfl rfl
  have e₁ := isDwyerKanEquivalence_homSpaceMapOfEq_iff_of H (w 1) hP hQ hX hY (he 1) (hd 1)
    rfl rfl q₀ q₁ ((hev 1 γ₀).trans (congrArg (objMap f) q₀))
    ((hev 1 γ₁).trans (congrArg (objMap f) q₁)) rfl rfl
  exact e₀.symm.trans e₁

/-- In a commuting square of n-fold Segal spaces with Kan levels whose sides are levelwise weak
homotopy equivalences, one row is a Dwyer–Kan equivalence exactly when the other is. -/
theorem isDwyerKanEquivalence_iff_of_levelwise : ∀ {n : ℕ}
    {X Y X' Y' : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'}
    {b : Y ⟶ Y'}, f ≫ b = a ≫ f' → IsNFoldSegal X → IsNFoldSegal Y → IsNFoldSegal X' →
    IsNFoldSegal Y' → (∀ K, IsWeakEquivalence (a.app K)) →
    (∀ K, IsWeakEquivalence (b.app K)) → (∀ K, SSet.KanComplex (X.obj K)) →
    (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, SSet.KanComplex (X'.obj K)) →
    (∀ K, SSet.KanComplex (Y'.obj K)) →
    (IsDwyerKanEquivalence f ↔ IsDwyerKanEquivalence f')
  | 0, X, Y, X', Y', f, f', a, b, w, _, _, _, _, ha, hb, _, _, _, _ => by
    have w' : f.app (op (zeroIndex 0)) ≫ b.app (op (zeroIndex 0)) =
        a.app (op (zeroIndex 0)) ≫ f'.app (op (zeroIndex 0)) := NatTrans.congr_app w _
    exact ⟨fun h => IsWeakEquivalence.of_comp_left (ha _) (w' ▸ IsWeakEquivalence.comp h (hb _)),
      fun h => IsWeakEquivalence.of_comp_right (hb _)
        (w'.symm ▸ IsWeakEquivalence.comp (ha _) h)⟩
  | n + 1, X, Y, X', Y', f, f', a, b, w, hX, hY, hX', hY', ha, hb, kX, kY, kX', kY' => by
    have hw : ∀ x, objMap b (objMap f x) = objMap f' (objMap a x) := fun x =>
      congrArg (fun t : X ⟶ Y' => objMap t x) w
    have key : ∀ x x', IsDwyerKanEquivalence (homSpaceMap f x x') ↔
        IsDwyerKanEquivalence (homSpaceMap f' (objMap a x) (objMap a x')) := fun x x' =>
      isDwyerKanEquivalence_homSpaceMapOfEq_iff_of (@isDwyerKanEquivalence_iff_of_levelwise n)
        w hX hY hX' hY' ha hb rfl rfl rfl rfl (hw x) (hw x') rfl rfl
    have hbDK := isDwyerKanEquivalence_of_forall_isWeakEquivalence b kY kY' hb
    constructor
    · intro h
      refine ⟨fun y' => ?_, fun x₀' x₁' => ?_⟩
      · obtain ⟨y, hy⟩ := hbDK.1 y'
        obtain ⟨x, hx⟩ := h.1 y
        refine ⟨objMap a x, ?_⟩
        rw [← hw]
        exact (IsEquivalentObj.map b hx).trans_of_isNFoldSegal hY' hy
      · have ha₀ := (ha (op (zeroIndex (n + 1)))).bijective_mapπ₀
        obtain ⟨c₀, hc₀⟩ := ha₀.2 (SSet.π₀.mk x₀')
        obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective c₀
        obtain ⟨c₁, hc₁⟩ := ha₀.2 (SSet.π₀.mk x₁')
        obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁
        rw [SSet.mapπ₀_mk] at hc₀ hc₁
        exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀
          (@isDwyerKanEquivalence_iff_of_levelwise n) f' hX' hY' hc₀ hc₁).1
            ((key x₀ x₁).1 (h.2 x₀ x₁))
    · intro h
      refine ⟨fun y => ?_, fun x x' => (key x x').2 (h.2 _ _)⟩
      obtain ⟨x', hx'⟩ := h.1 (objMap b y)
      obtain ⟨x, hx⟩ :=
        (isDwyerKanEquivalence_of_forall_isWeakEquivalence a kX kX' ha).1 x'
      refine ⟨x, hbDK.isEquivalentObj_of_map_of_isNFoldSegal hY hY' ?_⟩
      rw [hw]
      exact (IsEquivalentObj.map f' hx).trans_of_isNFoldSegal hY' hx'

/-- Two out of three: if `f` and `f ≫ h` are Dwyer–Kan equivalences from an n-fold Segal space to
complete n-fold Segal spaces, so is the map `h` between these. -/
theorem IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal : ∀ {n : ℕ}
    {X Y Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} {h : Y ⟶ Z}, IsDwyerKanEquivalence f →
      IsDwyerKanEquivalence (f ≫ h) → IsNFoldSegal X → IsCompleteNFoldSegal Y →
      IsCompleteNFoldSegal Z → IsDwyerKanEquivalence h
  | 0, _, _, _, _, _, hf, hfh, _, _, _ => IsWeakEquivalence.of_comp_left hf hfh
  | n + 1, X, Y, Z, f, h, hf, hfh, hX, hY, hZ => by
    refine ⟨fun z => ?_, fun y₀ y₁ => ?_⟩
    · obtain ⟨x, hx⟩ := hfh.1 z
      exact ⟨objMap f x, hx⟩
    · obtain ⟨x₀, hx₀⟩ := hf.1 y₀
      obtain ⟨x₁, hx₁⟩ := hf.1 y₁
      have e := hfh.2 x₀ x₁
      rw [homSpaceMap_comp] at e
      exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (@isDwyerKanEquivalence_iff_of_levelwise n)
        h hY.1 hZ.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx₀)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx₁)).1
          (IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal (hf.2 x₀ x₁) e
            (hX.homSpace _ _) (isCompleteNFoldSegal_homSpace hY _ _)
            (isCompleteNFoldSegal_homSpace hZ _ _))

end HigherCat
