import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Maps of higher categories up to equivalence

A map from `W` to `Y` and an equivalence from `X` to `Y` have a homotopy fibre product `P`, which
is equivalent to `W` and maps to `X`. So, up to equivalence of its source, a map to `Y` is a map to
`X`, and on the iterated loopings the one is a Dwyer–Kan equivalence exactly when the other is.

## Main statements

* `ComplementaryLemmas.exists_hom_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

variable {n k : ℕ}

/-- In a commuting square of (n+k)-fold Segal spaces whose sides are levelwise weak homotopy
equivalences, one row induces a Dwyer–Kan equivalence of the k-fold loopings exactly when the other
does. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise :
    ∀ (k : ℕ) {n : ℕ} {X Y X' Y' : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y} {f' : X' ⟶ Y'}
      {a : X ⟶ X'} {b : Y ⟶ Y'}, f ≫ b = a ≫ f' → IsNFoldSegal X → IsNFoldSegal Y →
      IsNFoldSegal X' → IsNFoldSegal Y' → (∀ K, IsWeakEquivalence (a.app K)) →
      (∀ K, IsWeakEquivalence (b.app K)) → (∀ K, SSet.KanComplex (X.obj K)) →
      (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, SSet.KanComplex (X'.obj K)) →
      (∀ K, SSet.KanComplex (Y'.obj K)) → ∀ {x : X.Obj} {y : Y.Obj} {x' : X'.Obj} {y' : Y'.Obj}
      (hf : objMap f x = y) (hf' : objMap f' x' = y'), objMap a x = x' → objMap b y = y' →
      (IsDwyerKanEquivalence (iteratedLoopingMap k f hf) ↔
        IsDwyerKanEquivalence (iteratedLoopingMap k f' hf')) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ w hX hY hX' hY' ha hb kX kY kX' kY' _ _ _ _ _ _ _ _
    exact isDwyerKanEquivalence_iff_of_levelwise w hX hY hX' hY' ha hb kX kY kX' kY'
  | succ k ih =>
    intro n _ _ _ _ f f' a b w hX hY hX' hY' ha hb kX kY kX' kY' x y x' y' hf hf' hx hy
    have h : objMap (f ≫ b) x = y' := (congrArg (objMap b) hf).trans hy
    have h' : objMap (a ≫ f') x = y' := (congrArg (objMap f') hx).trans hf'
    exact ih
      (a := homSpaceMapOfEq (n := n + k) a hx hx) (b := homSpaceMapOfEq (n := n + k) b hy hy)
      (((homSpaceMapOfEq_comp (n := n + k) f b hf hf hy hy h h).symm.trans
        (homSpaceMapOfEq_congr (n := n + k) w h h h' h')).trans
          (homSpaceMapOfEq_comp (n := n + k) a f' hx hx hf' hf' h' h'))
      (hX.homSpace (n := n + k) _ _) (hY.homSpace (n := n + k) _ _)
      (hX'.homSpace (n := n + k) _ _) (hY'.homSpace (n := n + k) _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (n := n + k) a hx hx kX kX' ha)
      (isWeakEquivalence_homSpaceMapOfEq_app (n := n + k) b hy hy kY kY' hb)
      (kanComplex_homSpace_obj (n := n + k) kX _ _) (kanComplex_homSpace_obj (n := n + k) kY _ _)
      (kanComplex_homSpace_obj (n := n + k) kX' _ _) (kanComplex_homSpace_obj (n := n + k) kY' _ _)
      _ _ (objMap_homSpaceMapOfEq_idHom (n := n + k) a hx)
      (objMap_homSpaceMapOfEq_idHom (n := n + k) b hy)

/-- The homotopy fibre product of a map `f : W ⟶ Y` and a levelwise weak homotopy equivalence
`g : X ⟶ Y` of diagrams of Kan complexes, with the paths in `Y` that belong to its points. -/
theorem exists_hoPullback {W X Y : NUpleSimplicialSpace.{u} n} (f : W ⟶ Y) (g : X ⟶ Y)
    (kW : ∀ K, SSet.KanComplex (W.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hg : ∀ K, IsWeakEquivalence (g.app K)) :
    ∃ (P Q : NUpleSimplicialSpace.{u} n) (p : P ⟶ W) (q : P ⟶ X) (r : P ⟶ Q) (d₀ d₁ : Q ⟶ Y),
      r ≫ d₀ = p ≫ f ∧ r ≫ d₁ = q ≫ g ∧ (∀ K, SSet.KanComplex (P.obj K)) ∧
        (∀ K, SSet.KanComplex (Q.obj K)) ∧ (∀ K, IsWeakEquivalence (p.app K)) ∧
        (∀ K, IsWeakEquivalence (d₀.app K)) ∧ (∀ K, IsWeakEquivalence (d₁.app K)) ∧
        ∀ (w : W.Obj) (x : X.Obj), SSet.π₀.mk (objMap f w) = SSet.π₀.mk (objMap g x) →
          ∃ v : P.Obj, objMap p v = w ∧ objMap q v = x := by
  refine ⟨hoPullbackFunctor f g, Y ⋙ ihom Δ[1], hoPullbackFunctor.fst f g,
    { app := fun K => hoPullback.snd (f.app K) (g.app K)
      naturality := fun _ _ φ => hoPullback.map_snd _ _ _ (f.naturality φ).symm
        (g.naturality φ).symm },
    { app := fun K => hoPullback.path (f.app K) (g.app K)
      naturality := fun _ _ φ => hoPullback.map_path _ _ _ (f.naturality φ).symm
        (g.naturality φ).symm },
    { app := fun K => pathSpace.ev (Y.obj K) 0
      naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) 0 },
    { app := fun K => pathSpace.ev (Y.obj K) 1
      naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) 1 }, ?_, ?_, fun K => ?_, fun K => ?_,
    fun K => ?_, fun K => isWeakEquivalence_pathSpace_ev _ 0,
    fun K => isWeakEquivalence_pathSpace_ev _ 1, fun w x h => ?_⟩
  · ext K : 2
    exact (hoPullback.condition₀ _ _).symm
  · ext K : 2
    exact (hoPullback.condition₁ _ _).symm
  · have := kW K
    have := kX K
    have := kY K
    exact kanComplex_hoPullback _ _
  · have := kY K
    exact kanComplex_pathSpace _
  · have := kW K
    have := kX K
    have := kY K
    exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (hg K)
  · have := kY (op (zeroIndex n))
    obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (objMap f w) (objMap g x)).2
      (nonempty_edge_of_π₀_mk_eq _ h)
    refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const w) (SSet.const x) c ?_ ?_), ?_, ?_⟩
    · rw [h₀, SSet.const_comp]
    · rw [h₁, SSet.const_comp]
    · exact (SSet.yonedaEquiv_comp _ (hoPullback.fst _ _)).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const w))
    · exact (SSet.yonedaEquiv_comp _ (hoPullback.snd _ _)).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans (SSet.yonedaEquiv_const x))

/-- Up to equivalence of its source, a map to `Y` is a map to any `X` equivalent to `Y`. Let `f` be
a map from `W` to `Y` and `g` a levelwise weak homotopy equivalence from `X` to `Y`, between
(n+k)-fold Segal spaces, and let the images in `Y` of the objects `w` and `x` lie in one path
component. Then some `P` with a levelwise weak homotopy equivalence to `W` and a map `q` to `X` has
an object over `w` and `x`; `q` induces a Dwyer–Kan equivalence of the k-fold loopings exactly when
`f` does, and it is a weak homotopy equivalence at every level at which `f` is one. -/
theorem exists_hom_of_isWeakEquivalence {W X Y : NUpleSimplicialSpace.{u} (n + k)}
    (hW : IsNFoldSegal W) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (kW : ∀ K, SSet.KanComplex (W.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (f : W ⟶ Y) {g : X ⟶ Y}
    (hg : ∀ K, IsWeakEquivalence (g.app K)) {w : W.Obj} {x : X.Obj} {y : Y.Obj}
    (hf : objMap f w = y) (h : SSet.π₀.mk y = SSet.π₀.mk (objMap g x)) :
    ∃ (P : NUpleSimplicialSpace.{u} (n + k)) (p : P ⟶ W) (q : P ⟶ X) (v : P.Obj)
      (hq : objMap q v = x), (∀ K, SSet.KanComplex (P.obj K)) ∧
        (∀ K, IsWeakEquivalence (p.app K)) ∧ objMap p v = w ∧
        (IsDwyerKanEquivalence (iteratedLoopingMap k q hq) ↔
          IsDwyerKanEquivalence (iteratedLoopingMap k f hf)) ∧
        ∀ K, IsWeakEquivalence (f.app K) → IsWeakEquivalence (q.app K) := by
  subst hf
  obtain ⟨P, Q, p, q, r, d₀, d₁, e₀, e₁, kP, kQ, hp, hd₀, hd₁, hv⟩ :=
    exists_hoPullback f g kW kX kY hg
  obtain ⟨v, rfl, rfl⟩ := hv w x h
  have hP : IsNFoldSegal P := (isNFoldSegal_iff_of_levelwise p kP kW hp).2 hW
  have hQ : IsNFoldSegal Q := (isNFoldSegal_iff_of_levelwise d₀ kQ kY hd₀).2 hY
  refine ⟨P, p, q, v, rfl, kP, hp, rfl, ?_, fun K hK => ?_⟩
  swap
  · have h₀ : IsWeakEquivalence (r.app K ≫ d₀.app K) := by
      rw [← NatTrans.comp_app, e₀, NatTrans.comp_app]
      exact (hp K).comp hK
    have h₁ := (IsWeakEquivalence.of_comp_right (hd₀ K) h₀).comp (hd₁ K)
    rw [← NatTrans.comp_app, e₁, NatTrans.comp_app] at h₁
    exact IsWeakEquivalence.of_comp_right (hg K) h₁
  have i₀ := isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k e₀ hP hQ hW hY hp hd₀ kP kQ
    kW kY (rfl : objMap r v = _) (rfl : objMap f (objMap p v) = _) rfl
    (congrArg (fun t : P ⟶ Y => objMap t v) e₀)
  have hid : ∀ K, IsWeakEquivalence ((𝟙 P : P ⟶ P).app K) := fun _ => isWeakEquivalence_id _
  have hv' : objMap (q ≫ g) v = objMap g (objMap q v) := rfl
  have i₁ := isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k
    (e₁.trans (Category.id_comp (q ≫ g)).symm) hP hQ hP hY hid hd₁ kP kQ kP kY
    (rfl : objMap r v = _) hv' rfl (congrArg (fun t : P ⟶ Y => objMap t v) e₁)
  have i₂ := isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k
    (Category.id_comp (q ≫ g)).symm hP hX hP hY hid hg kP kX kP kY
    (rfl : objMap q v = _) hv' rfl rfl
  exact i₂.trans (i₁.symm.trans i₀)

end ComplementaryLemmas
