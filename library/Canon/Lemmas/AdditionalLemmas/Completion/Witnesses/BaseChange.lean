import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.HomotopyPullback.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FibreRebase
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.TwoFold.Composite

/-!
# Homotopy base change of Dwyer–Kan equivalences

A Dwyer–Kan equivalence between spaces over a complete base stays one after homotopy base change,
because it meets every path component of objects when the target is complete and induces Dwyer–Kan
equivalences of the spaces of arrows, which are homotopy fibre products again.

## Main results

* `AdditionalLemmas.Completion.isDwyerKanEquivalence_of_isHomotopyPullback`
* `AdditionalLemmas.Completion.isDwyerKanEquivalence_hoPullbackFunctor_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat (hoPullbackFunctor.snd)

namespace AdditionalLemmas.Completion

section Spaces

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'}

/-- A map of homotopy fibre products meets every path component when the maps of the two factors
do and the map of the bases is a weak homotopy equivalence. -/
theorem surjective_mapπ₀_hoPullback_map [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex Z'] (hα : Function.Surjective (SSet.mapπ₀ α))
    (hβ : Function.Surjective (SSet.mapπ₀ β)) (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') : Function.Surjective (SSet.mapπ₀ (hoPullback.map α β γ hf hg)) := by
  intro c
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, ha⟩ := hα (SSet.π₀.mk ((hoPullback.fst f' g').app (op ⦋0⦌) w))
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, hb⟩ := hβ (SSet.π₀.mk ((hoPullback.snd f' g').app (op ⦋0⦌) w))
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  rw [SSet.mapπ₀_mk] at ha hb
  -- move the point over the images of `a` and `b`
  have := fibration_hoPullback_fst_snd f' g'
  obtain ⟨v, hv, hwv⟩ := FusionFieldTheory.exists_π₀_mk_eq_of_fibration
    (lift (hoPullback.fst f' g') (hoPullback.snd f' g')) w
    (x := (α.app (op ⦋0⦌) a, β.app (op ⦋0⦌) b))
    (π₀_mk_prod_eq ha.symm hb.symm)
  have hv₁ : SSet.const v ≫ hoPullback.fst f' g' = (SSet.const a : Δ[0] ⟶ X) ≫ α := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (congrArg Prod.fst hv)
  have hv₂ : SSet.const v ≫ hoPullback.snd f' g' = (SSet.const b : Δ[0] ⟶ Y) ≫ β := by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (congrArg Prod.snd hv)
  -- the point over `a` and `b` of the homotopy fibre product over the new base
  let m : hoPullback (f ≫ γ) (g ≫ γ) ⟶ hoPullback f' g' :=
    hoPullback.map α β (𝟙 Z') ((Category.comp_id _).trans hf) ((Category.comp_id _).trans hg)
  let t : Δ[0] ⟶ hoPullback (f ≫ γ) (g ≫ γ) :=
    hoPullback.mk (SSet.const a) (SSet.const b) (SSet.const v ≫ hoPullback.path f' g')
      (by rw [hf, ← Category.assoc, ← hv₁, Category.assoc, Category.assoc, hoPullback.condition₀])
      (by rw [hg, ← Category.assoc, ← hv₂, Category.assoc, Category.assoc, hoPullback.condition₁])
  have ht : t ≫ m = SSet.const v := hoPullback.hom_ext (by simp [t, m, hv₁]) (by simp [t, m, hv₂])
    (by simp [t, m])
  have h₁ := isWeakEquivalence_hoPullback_map_base hγ (f := f) (g := g)
    (Category.id_comp (f ≫ γ)).symm (Category.id_comp (g ≫ γ)).symm
  obtain ⟨s, hs⟩ := h₁.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv t))
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective s
  refine ⟨SSet.π₀.mk s, ?_⟩
  have e := congrArg (SSet.mapπ₀ m) hs
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ht,
    SSet.yonedaEquiv_const] at e
  rw [SSet.mapπ₀_mk, hwv, ← e, ← NatTrans.comp_app_apply, hoPullback.map_comp]
  exact congrArg (fun η : hoPullback f g ⟶ hoPullback f' g' => SSet.π₀.mk (η.app (op ⦋0⦌) s))
    (hoPullback.map_congr _ _ (Category.id_comp _).symm (Category.id_comp _).symm
      (Category.comp_id _).symm)

/-- A map of homotopy pullback squares of Kan complexes that meets every path component of two
corners and is a weak homotopy equivalence of the bases meets every path component of the fourth
corner. -/
theorem surjective_mapπ₀_of_isHomotopyPullback {W W' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {ω : W ⟶ W'} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']
    (h : IsHomotopyPullback a b f g) (h' : IsHomotopyPullback a' b' f' g')
    (hα : Function.Surjective (SSet.mapπ₀ α)) (hβ : Function.Surjective (SSet.mapπ₀ β))
    (hγ : IsWeakEquivalence γ) (ha : a ≫ α = ω ≫ a') (hb : b ≫ β = ω ≫ b')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : Function.Surjective (SSet.mapπ₀ ω) := by
  intro c
  obtain ⟨d, hd⟩ := surjective_mapπ₀_hoPullback_map hα hβ hγ hf hg
    (SSet.mapπ₀ (hoPullback.lift h'.w) c)
  obtain ⟨e, rfl⟩ := h.isWeakEquivalence_lift.bijective_mapπ₀.2 d
  refine ⟨e, h'.isWeakEquivalence_lift.bijective_mapπ₀.1 (Eq.trans ?_ hd)⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective e
  simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
  refine congrArg (fun η : W ⟶ hoPullback f' g' => SSet.π₀.mk (η.app (op ⦋0⦌) x)) ?_
  rw [hoPullback.comp_lift, hoPullback.lift_map]
  exact hoPullback.lift_congr _ ha.symm hb.symm

/-- The product of two homotopy pullback squares of Kan complexes is one. -/
theorem isHomotopyPullback_tensorHom {W W' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} [SSet.KanComplex W] [SSet.KanComplex W']
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X']
    [SSet.KanComplex Y'] [SSet.KanComplex Z'] (h : IsHomotopyPullback a b f g)
    (h' : IsHomotopyPullback a' b' f' g') :
    IsHomotopyPullback (a ⊗ₘ a') (b ⊗ₘ b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  have := kanComplex_stdSimplex_zero.{u}
  have hT := SSet.stdSimplex.isTerminalObj₀.{u}
  have w : ∀ {K L : SSet.{u}} (k : K ⟶ L), hT.from K ≫ 𝟙 Δ[0] = k ≫ hT.from L :=
    fun _ => hT.hom_ext _ _
  have key := h.hoPullback_map h' (isHomotopyPullback_id_id (𝟙 (Δ[0] : SSet.{u}))) (w a) (w b)
    (w f) (w g) (w a') (w b') (w f') (w g')
  have e : ∀ {K L K' L' : SSet.{u}} (k : K ⟶ L) (k' : K' ⟶ L'),
      hoPullback.map k k' (𝟙 Δ[0]) (w k) (w k') ≫ (hoPullbackIsoTensor hT _ _).hom =
        (hoPullbackIsoTensor hT _ _).hom ≫ (k ⊗ₘ k') := fun k k' =>
    hoPullback_map_comp_hoPullbackIsoTensor_hom hT hT k k' _ _ _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
    (e a a') (e b b') (e f f') (e g g') key.w ?_).1 key
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w, h'.w]

end Spaces

section Arrows

variable {n : ℕ} {D A C B : NUpleSimplicialSpace.{u} (n + 1)} {a : D ⟶ A} {c : D ⟶ C} {f : A ⟶ B}
  {g : C ⟶ B}

/-- A levelwise homotopy pullback square of spaces with Kan levels induces one of the spaces of
arrows between two objects and between their images. -/
theorem isHomotopyPullback_homSpaceMapOfEq_app
    (h : ∀ K, IsHomotopyPullback (a.app K) (c.app K) (f.app K) (g.app K))
    (kD : ∀ K, SSet.KanComplex (D.obj K)) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    {x x' : D.Obj} {y y' : A.Obj} {z z' : C.Obj} {t t' : B.Obj} (hy : objMap a x = y)
    (hy' : objMap a x' = y') (hz : objMap c x = z) (hz' : objMap c x' = z') (ht : objMap f y = t)
    (ht' : objMap f y' = t') (hs : objMap g z = t) (hs' : objMap g z' = t')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((homSpaceMapOfEq a hy hy').app K) ((homSpaceMapOfEq c hz hz').app K)
      ((homSpaceMapOfEq f ht ht').app K) ((homSpaceMapOfEq g hs hs').app K) := by
  have := kanComplex_stdSimplex_zero.{u}
  have k₁ : ∀ V : NUpleSimplicialSpace.{u} (n + 1), (∀ K, SSet.KanComplex (V.obj K)) →
      SSet.KanComplex ((V.curry _⦋1⦌).obj K) := fun V hV => hV _
  have k₀ : ∀ V : NUpleSimplicialSpace.{u} (n + 1), (∀ K, SSet.KanComplex (V.obj K)) →
      SSet.KanComplex ((V.curry _⦋0⦌).obj K) := fun V hV => hV _
  have := k₁ D kD
  have := k₁ A kA
  have := k₁ C kC
  have := k₁ B kB
  have := k₀ D kD
  have := k₀ A kA
  have := k₀ C kC
  have := k₀ B kB
  have h₀ := h (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have := kanComplex_tensor (D.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    (D.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
  have := kanComplex_tensor (A.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    (A.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
  have := kanComplex_tensor (C.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    (C.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
  have := kanComplex_tensor (B.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    (B.obj (op ((consFunctor n).obj (⦋0⦌, K.unop))))
  have e₁ : ∀ {V W : NUpleSimplicialSpace.{u} (n + 1)} (φ : V ⟶ W),
      lift (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
            ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        (curryMap φ).app (op ⦋1⦌) ≫ lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := fun φ => by
    ext : 1 <;> simp
  have e₀ : ∀ {V W : NUpleSimplicialSpace.{u} (n + 1)} (φ : V ⟶ W) {v v' : V.Obj} {w w' : W.Obj},
      objMap φ v = w → objMap φ v' = w' → lift (V.objPoint v) (V.objPoint v') ≫
          ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (W.objPoint w) (W.objPoint w') := by
    rintro V W φ v v' _ _ rfl rfl
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact (h (op ((consFunctor n).obj (⦋1⦌, K.unop)))).hoPullback_map
    (isHomotopyPullback_id_id (𝟙 (Δ[0] : SSet.{u}))) (isHomotopyPullback_tensorHom h₀ h₀)
    (NatTrans.congr_app (e₁ a) K) (NatTrans.congr_app (e₁ c) K) (NatTrans.congr_app (e₁ f) K)
    (NatTrans.congr_app (e₁ g) K) (NatTrans.congr_app (e₀ a hy hy') K)
    (NatTrans.congr_app (e₀ c hz hz') K) (NatTrans.congr_app (e₀ f ht ht') K)
    (NatTrans.congr_app (e₀ g hs hs') K)

end Arrows

/-- A levelwise homotopy fibre product of complete n-fold Segal spaces is one. -/
theorem isCompleteNFoldSegal_hoPullbackFunctor {n : ℕ} {F G H : NUpleSimplicialSpace.{u} n}
    (f : F ⟶ H) (g : G ⟶ H) (hF : IsCompleteNFoldSegal F) (hH : IsCompleteNFoldSegal H)
    (hG : IsCompleteNFoldSegal G) : IsCompleteNFoldSegal (hoPullbackFunctor f g) :=
  ⟨isNFoldSegal_hoPullbackFunctor f g hF.1 hH.1 hG.1, fun k =>
    have := hF.2.1 k
    have := hH.2.1 k
    have := hG.2.1 k
    kanComplex_hoPullback (f.app (op k)) (g.app (op k)), fun i =>
    SatisfiesCSS.hoPullbackFunctor f g (hF.2.2 i) (hH.2.2 i) (hG.2.2 i)⟩

/-- **Base change of Dwyer–Kan equivalences.** Let a levelwise homotopy pullback square map to
another one, whose corners are complete n-fold Segal spaces, with an essentially constant base. If
the maps of two corners are Dwyer–Kan equivalences and the map of the bases is a weak homotopy
equivalence at every level, the map of the fourth corners is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_isHomotopyPullback : ∀ {n : ℕ}
    {D A C B D' A' C' B' : NUpleSimplicialSpace.{u} n} {a : D ⟶ A} {c : D ⟶ C} {f : A ⟶ B}
    {g : C ⟶ B} {a' : D' ⟶ A'} {c' : D' ⟶ C'} {f' : A' ⟶ B'} {g' : C' ⟶ B'} {δ : D ⟶ D'}
    {α : A ⟶ A'} {γ : C ⟶ C'} {β : B ⟶ B'},
    (∀ K, IsHomotopyPullback (a.app K) (c.app K) (f.app K) (g.app K)) →
    (∀ K, IsHomotopyPullback (a'.app K) (c'.app K) (f'.app K) (g'.app K)) →
    a ≫ α = δ ≫ a' → c ≫ γ = δ ≫ c' → f ≫ β = α ≫ f' → g ≫ β = γ ≫ g' →
    (∀ K, SSet.KanComplex (D.obj K)) → (∀ K, SSet.KanComplex (A.obj K)) →
    (∀ K, SSet.KanComplex (C.obj K)) → (∀ K, SSet.KanComplex (B.obj K)) →
    IsCompleteNFoldSegal D' → IsCompleteNFoldSegal A' → IsCompleteNFoldSegal C' →
    IsCompleteNFoldSegal B' → (∀ K, IsWeakEquivalence (β.app K)) →
    IsDwyerKanEquivalence α → IsDwyerKanEquivalence γ → IsDwyerKanEquivalence δ := by
  intro n
  match n with
  | 0 =>
    intro D A C B D' A' C' B' a c f g a' c' f' g' δ α γ β h h' wa wc wf wg _ _ _ _ _ _ _ _
      hβ hα hγ
    exact
      (h _).isWeakEquivalence_of_map (h' _) hα hγ (hβ _) (NatTrans.congr_app wa _)
        (NatTrans.congr_app wc _) (NatTrans.congr_app wf _) (NatTrans.congr_app wg _)
  | n + 1 =>
    intro D A C B D' A' C' B' a c f g a' c' f' g' δ α γ β h h' wa wc wf wg kD kA kC kB
      hD' hA' hC' hB' hβ hα hγ
    have hs : ∀ {V V' : NUpleSimplicialSpace.{u} (n + 1)} {φ : V ⟶ V'}, IsDwyerKanEquivalence φ →
        IsCompleteNFoldSegal V' →
        Function.Surjective (SSet.mapπ₀ (φ.app (op (zeroIndex (n + 1))))) := by
      intro V V' φ hφ hV' q
      obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective q
      obtain ⟨v, hv⟩ := hφ.1 v'
      exact ⟨SSet.π₀.mk v, (isEquivalentObj_iff_of_isCompleteNFoldSegal hV' _ _).1 hv⟩
    refine ⟨fun y => ?_, fun x x' => ?_⟩
    · have := kA (op (zeroIndex (n + 1)))
      have := kC (op (zeroIndex (n + 1)))
      have := kB (op (zeroIndex (n + 1)))
      have := hA'.2.1 (zeroIndex (n + 1))
      have := hC'.2.1 (zeroIndex (n + 1))
      have := hB'.2.1 (zeroIndex (n + 1))
      obtain ⟨q, hq⟩ := surjective_mapπ₀_of_isHomotopyPullback (h _) (h' _) (hs hα hA') (hs hγ hC')
        (hβ _) (NatTrans.congr_app wa _) (NatTrans.congr_app wc _) (NatTrans.congr_app wf _)
        (NatTrans.congr_app wg _) (SSet.π₀.mk y)
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective q
      exact ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hD' _ _).2 hq⟩
    · have eq : ∀ {V V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)} {p : V ⟶ V₁} {q : V₁ ⟶ V₃}
          {p' : V ⟶ V₂} {q' : V₂ ⟶ V₃}, p ≫ q = p' ≫ q' → ∀ v : V.Obj,
          objMap q (objMap p v) = objMap q' (objMap p' v) := fun w v =>
        congrArg (fun η => objMap η v) w
      have e : ∀ {V V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)} {p : V ⟶ V₁} {q : V₁ ⟶ V₃}
          {p' : V ⟶ V₂} {q' : V₂ ⟶ V₃} (w : p ≫ q = p' ≫ q') {v v' : V.Obj} {v₁ v₁' : V₁.Obj}
          {v₂ v₂' : V₂.Obj} {v₃ v₃' : V₃.Obj} (h₁ : objMap p v = v₁) (h₁' : objMap p v' = v₁')
          (h₂ : objMap p' v = v₂) (h₂' : objMap p' v' = v₂') (h₃ : objMap q v₁ = v₃)
          (h₃' : objMap q v₁' = v₃') (h₄ : objMap q' v₂ = v₃) (h₄' : objMap q' v₂' = v₃'),
          homSpaceMapOfEq p h₁ h₁' ≫ homSpaceMapOfEq q h₃ h₃' =
            homSpaceMapOfEq p' h₂ h₂' ≫ homSpaceMapOfEq q' h₄ h₄' := by
        rintro V V₁ V₂ V₃ p q p' q' w v v' _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl h₄ h₄'
        rw [← homSpaceMapOfEq_comp p q rfl rfl rfl rfl rfl rfl,
          ← homSpaceMapOfEq_comp p' q' rfl rfl h₄ h₄' h₄ h₄']
        congr 1
      have w : a ≫ f = c ≫ g := NatTrans.ext (funext fun K => (h K).w)
      have w' : a' ≫ f' = c' ≫ g' := NatTrans.ext (funext fun K => (h' K).w)
      have hg : ∀ v : D.Obj, objMap g (objMap c v) = objMap f (objMap a v) := fun v => (eq w v).symm
      have ha' : ∀ v : D.Obj, objMap a' (objMap δ v) = objMap α (objMap a v) := fun v =>
        (eq wa v).symm
      have hc' : ∀ v : D.Obj, objMap c' (objMap δ v) = objMap γ (objMap c v) := fun v =>
        (eq wc v).symm
      have hf' : ∀ v : D.Obj, objMap f' (objMap α (objMap a v)) =
          objMap β (objMap f (objMap a v)) := fun v => (eq wf _).symm
      have hβg : ∀ v : D.Obj, objMap β (objMap f (objMap a v)) =
          objMap g' (objMap γ (objMap c v)) := fun v =>
        (congrArg (objMap β) (hg v).symm).trans (eq wg _)
      exact isDwyerKanEquivalence_of_isHomotopyPullback
        (isHomotopyPullback_homSpaceMapOfEq_app h kD kA kC kB rfl rfl rfl rfl rfl rfl (hg x)
          (hg x'))
        (isHomotopyPullback_homSpaceMapOfEq_app h' (fun K => hD'.2.1 K.unop)
          (fun K => hA'.2.1 K.unop) (fun K => hC'.2.1 K.unop) (fun K => hB'.2.1 K.unop) (ha' x)
          (ha' x') (hc' x) (hc' x') (hf' x) (hf' x') (hβg x).symm (hβg x').symm)
        (e wa rfl rfl rfl rfl rfl rfl (ha' x) (ha' x'))
        (e wc rfl rfl rfl rfl rfl rfl (hc' x) (hc' x'))
        (e wf rfl rfl rfl rfl rfl rfl (hf' x) (hf' x'))
        (e wg (hg x) (hg x') rfl rfl rfl rfl (hβg x).symm (hβg x').symm)
        (kanComplex_homSpace_obj kD x x') (kanComplex_homSpace_obj kA _ _)
        (kanComplex_homSpace_obj kC _ _) (kanComplex_homSpace_obj kB _ _)
        (isCompleteNFoldSegal_homSpace hD' _ _) (isCompleteNFoldSegal_homSpace hA' _ _)
        (isCompleteNFoldSegal_homSpace hC' _ _) (isCompleteNFoldSegal_homSpace hB' _ _)
        (isWeakEquivalence_homSpaceMapOfEq_app β rfl rfl kB (fun K => hB'.2.1 K.unop) hβ)
        (hα.2 _ _) (hγ.2 _ _)

section Functor

variable {n : ℕ} {A B C A' B' C' : NUpleSimplicialSpace.{u} n}

/-- The second projection of levelwise homotopy fibre products is natural in the cospan. -/
theorem hoPullbackFunctor_map_comp_snd {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'}
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ b :=
  NatTrans.ext (funext fun j => hoPullback.map_snd (a.app j) (b.app j) (c.app j)
    (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j))

/-- The comparison maps of squares with levelwise homotopy fibre products are natural. -/
theorem comp_hoPullbackFunctor_lift {J : Type*} [Category J] {W F G H W' F' G' H' : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {p : W ⟶ F} {q : W ⟶ G} {p' : W' ⟶ F'}
    {q' : W' ⟶ G'} (w : p ≫ f = q ≫ g) (w' : p' ≫ f' = q' ≫ g') {t : W ⟶ W'} {a : F ⟶ F'}
    {b : G ⟶ G'} {c : H ⟶ H'} (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (hp : t ≫ p' = p ≫ a)
    (hq : t ≫ q' = q ≫ b) :
    t ≫ hoPullbackFunctor.lift w' =
      hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map a b c h₁ h₂ := by
  refine NatTrans.ext (funext fun j => ?_)
  refine (hoPullback.comp_lift (NatTrans.congr_app w' j) (t.app j)).trans (Eq.trans ?_
    (hoPullback.lift_map (NatTrans.congr_app w j) (a.app j) (b.app j) (c.app j)
      (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)).symm)
  exact hoPullback.lift_congr _ (NatTrans.congr_app hp j) (NatTrans.congr_app hq j)

/-- The levelwise homotopy fibre product of `f` and `g` as the base change along `g` of the
levelwise path fibration of `f`. -/
noncomputable def toPathFibration (f : A ⟶ B) (g : C ⟶ B) :
    hoPullbackFunctor f g ⟶ hoPullbackFunctor f (𝟙 B) :=
  hoPullbackFunctor.map (𝟙 A) g (𝟙 B) (by simp) (by simp)

/-- The square of this base change is a homotopy pullback square at every level. -/
theorem isHomotopyPullback_toPathFibration_app (f : A ⟶ B) (g : C ⟶ B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((toPathFibration f g).app K) ((hoPullbackFunctor.snd f g).app K)
      ((hoPullbackFunctor.snd f (𝟙 B)).app K) (g.app K) := by
  have := kA K
  have := kB K
  have := kC K
  have : SSet.KanComplex ((hoPullbackFunctor f (𝟙 B)).obj K) :=
    kanComplex_hoPullback (f.app K) (𝟙 (B.obj K))
  have : Fibration ((hoPullbackFunctor.snd f (𝟙 B)).app K) :=
    fibration_hoPullback_snd (f.app K) (𝟙 (B.obj K))
  exact isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_hoPullback_map_snd_of_eq (g.app K) (f.app K) (𝟙 (B.obj K)) rfl)

/-- **Homotopy fibre products of Dwyer–Kan equivalences.** Dwyer–Kan equivalences of two factors to
complete n-fold Segal spaces and a levelwise weak homotopy equivalence of the bases induce a
Dwyer–Kan equivalence of the levelwise homotopy fibre products. -/
theorem isDwyerKanEquivalence_hoPullbackFunctor_map {f : A ⟶ B} {g : C ⟶ B} {f' : A' ⟶ B'}
    {g' : C' ⟶ B'} {α : A ⟶ A'} {γ : C ⟶ C'} {β : B ⟶ B'} (hf : f ≫ β = α ≫ f')
    (hg : g ≫ β = γ ≫ g') (sA : IsNFoldSegal A) (sB : IsNFoldSegal B)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (hA' : IsCompleteNFoldSegal A')
    (hB' : IsCompleteNFoldSegal B') (hC' : IsCompleteNFoldSegal C')
    (hβ : ∀ K, IsWeakEquivalence (β.app K)) (hα : IsDwyerKanEquivalence α)
    (hγ : IsDwyerKanEquivalence γ) :
    IsDwyerKanEquivalence (hoPullbackFunctor.map α γ β hf hg) := by
  have kA' : ∀ K, SSet.KanComplex (A'.obj K) := fun K => hA'.2.1 K.unop
  have kB' : ∀ K, SSet.KanComplex (B'.obj K) := fun K => hB'.2.1 K.unop
  have kC' : ∀ K, SSet.KanComplex (C'.obj K) := fun K => hC'.2.1 K.unop
  have kP : ∀ K, SSet.KanComplex ((hoPullbackFunctor f (𝟙 B)).obj K) := fun K =>
    kanComplex_hoPullback (f.app K) (𝟙 (B.obj K))
  have hP' := isCompleteNFoldSegal_hoPullbackFunctor f' (𝟙 B') hA' hB' hB'
  -- the path fibrations
  let φ : hoPullbackFunctor f (𝟙 B) ⟶ hoPullbackFunctor f' (𝟙 B') :=
    hoPullbackFunctor.map α β β hf (by simp)
  have w : ∀ {V W : NUpleSimplicialSpace.{u} n} (q : V ⟶ W) K,
      IsWeakEquivalence ((hoPullbackFunctor.fst q (𝟙 W)).app K) := fun q K =>
    isWeakEquivalence_hoPullback_fst_of_isIso (q.app K) (𝟙 _)
  have hφ : IsDwyerKanEquivalence φ := by
    have e : φ ≫ hoPullbackFunctor.fst f' (𝟙 B') = hoPullbackFunctor.fst f (𝟙 B) ≫ α :=
      hoPullbackFunctor.map_fst _ _ _ _ _
    have h := (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kP kA
      (w f)).comp_of_isNFoldSegal hα hA'.1
    exact (isDwyerKanEquivalence_iff_of_levelwise (e.trans (Category.id_comp _).symm)
      (isNFoldSegal_hoPullbackFunctor f (𝟙 B) sA sB sB) hP'.1
      (isNFoldSegal_hoPullbackFunctor f (𝟙 B) sA sB sB) hA'.1 (fun K => isWeakEquivalence_id _)
      (w f') kP (fun K => hP'.2.1 K.unop) kP kA').2 h
  refine isDwyerKanEquivalence_of_isHomotopyPullback
    (isHomotopyPullback_toPathFibration_app f g kA kB kC)
    (isHomotopyPullback_toPathFibration_app f' g' kA' kB' kC')
    ?_ ?_ ?_ hg (fun K => kanComplex_hoPullback (f.app K) (g.app K)) kP kC kB
    (isCompleteNFoldSegal_hoPullbackFunctor f' g' hA' hB' hC') hP' hC' hB' hβ hφ hγ
  · exact hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _
      ((Category.id_comp _).trans (Category.comp_id _).symm) hg
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact (hoPullbackFunctor_map_comp_snd hf hg).symm
  · exact (hoPullbackFunctor_map_comp_snd _ _).symm

end Functor

end AdditionalLemmas.Completion
