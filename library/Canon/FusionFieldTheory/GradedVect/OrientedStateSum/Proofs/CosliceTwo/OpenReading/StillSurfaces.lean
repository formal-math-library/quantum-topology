/-
Surfaces whose horizontal side is degenerate have a still first vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StillHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.StillSquares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# Surfaces with a degenerate horizontal side

The objects of the levels are pinned, so the levels of length zero do not see the grid.  An arrow
of the levels with paths from both ends to a point is therefore in the component of a degenerate
one as soon as the arrow is, so a surface whose horizontal side is in the component of a
degenerate one has a still first vertex.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_levelsModel_zero_map`: the levels of length zero
  do not see the grid.
* `FusionFieldTheory.CosliceTwo.exists_π₀_mk_point_of_horEdge`: **a surface with a degenerate
  horizontal side has a still first vertex.**
* `FusionFieldTheory.CosliceTwo.exists_π₀_mk_point_of_hasStillSide`: the same for a surface of
  length one over a square with a still side.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow restrict)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A point of a homotopy fibre product over a point in the image of a map of cospans, which is a
weak equivalence at the other two corners, is in the image up to a path. -/
theorem exists_π₀_mk_map_hoPullback {X Y W X' Y' W' : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex W] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex W'] {f : X ⟶ W} {g : Y ⟶ W} {f' : X' ⟶ W'} {g' : Y' ⟶ W'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} {c : W ⟶ W'} (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hb : HigherCat.IsWeakEquivalence b) (hc : HigherCat.IsWeakEquivalence c)
    (P : (hoPullback f' g') _⦋0⦌) (y : X _⦋0⦌)
    (hy : SSet.π₀.mk ((hoPullback.fst f' g').app (op ⦋0⦌) P) =
      SSet.π₀.mk (a.app (op ⦋0⦌) y)) :
    ∃ Q : (hoPullback f g) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.map a b c hf hg).app (op ⦋0⦌) Q) = SSet.π₀.mk P := by
  obtain ⟨P', h₁, h₂, h₃⟩ := exists_point_of_π₀_eq (SSet.const P : Δ[0] ⟶ hoPullback f' g')
    (a.app (op ⦋0⦌) y) ((hoPullback.snd f' g').app (op ⦋0⦌) P)
    (by rw [SSet.const_comp, SSet.yonedaEquiv_const, hy])
    (by rw [SSet.const_comp, SSet.yonedaEquiv_const])
  let R : Δ[0] ⟶ hoPullback (a ≫ f') g' :=
    hoPullback.mk (SSet.const y) (P' ≫ hoPullback.snd f' g') (P' ≫ hoPullback.path f' g')
      (by rw [← Category.assoc, SSet.const_comp, ← h₁, Category.assoc, hoPullback.condition₀,
        Category.assoc])
      (by rw [Category.assoc, hoPullback.condition₁, Category.assoc])
  let M₀ : hoPullback f g ⟶ hoPullback (a ≫ f') g' :=
    hoPullback.map (𝟙 X) b c (by rw [hf, Category.id_comp]) hg
  let M₁ : hoPullback (a ≫ f') g' ⟶ hoPullback f' g' :=
    hoPullback.map a (𝟙 Y') (𝟙 W') (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hM : M₀ ≫ M₁ = hoPullback.map a b c hf hg := by
    simp only [M₀, M₁, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  have hR : R ≫ M₁ = P' := hoPullback.hom_ext
    (by simp only [R, M₁, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc]
        rw [SSet.const_comp, h₁])
    (by simp [R, M₁])
    (by simp [R, M₁])
  obtain ⟨q, hq⟩ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id X) hb hc (by rw [hf, Category.id_comp]) hg).bijective_mapπ₀.2
      (SSet.π₀.mk (SSet.yonedaEquiv R))
  obtain ⟨Q, rfl⟩ := SSet.π₀.mk_surjective q
  refine ⟨Q, ?_⟩
  rw [← hM]
  have h := congrArg (SSet.mapπ₀ M₁) ((SSet.mapπ₀_mk _ _).symm.trans hq)
  simp only [SSet.mapπ₀_mk] at h
  refine h.trans ((congrArg SSet.π₀.mk ?_).trans (h₃.trans
    (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _))))
  rw [← hR]
  rfl

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- The spaces of the levels are Kan complexes. -/
theorem kanComplex_levelsModel (n : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((levelsModel Z m n).obj q) :=
  have := CobordismLow.Local.kanComplex_mapSpace_model (isTarget_levels hZ hZ' (op n))
    (CobordismLow.Local.corep (CobordismLow.Local.Index.mk m q.unop))
  Canon.kanComplex_of_iso
    (CobordismLow.Local.evalModel ((levels Z).obj (op n)) (CobordismLow.Local.Index.mk m q.unop))

/-- Pinned objects at length zero do not see the grid. -/
theorem isWeakEquivalence_restrictObjects_zero_map
    (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    HigherCat.IsWeakEquivalence ((((restrictObjects 2).obj S).obj (op ⦋0⦌)).map u) := by
  let e := restrictObjectsLevelIso S (op ⦋0⦌)
  let f := ((vertexMaps 2).app S).app (op ⦋0⦌)
  let g := Functor.whiskerRight ((zeroDegeneracies 2).app (S.obj (op ⦋0⦌)))
    (vertexPower.obj (op ⦋0⦌))
  have : IsIso (f.app q) := isIso_vertexMaps_app_app_zero S q
  have : IsIso (f.app q') := isIso_vertexMaps_app_app_zero S q'
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (e.hom.app q')) ?_
  rw [e.hom.naturality u]
  refine (isWeakEquivalence_of_isIso (e.hom.app q)).comp ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_snd_of_isIso (f.app q') (g.app q')) ?_
  dsimp only [hoPullbackFunctor]
  rw [hoPullback.map_snd]
  refine (isWeakEquivalence_hoPullback_snd_of_isIso (f.app q) (g.app q)).comp
    (@isWeakEquivalence_of_isIso _ _ _ ?_)
  change IsIso ((vertexPower.obj (op ⦋0⦌)).map (𝟙 _))
  infer_instance

/-- **The levels of length zero do not see the grid.** -/
theorem isWeakEquivalence_levelsModel_zero_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') : HigherCat.IsWeakEquivalence ((levelsModel Z m ⦋0⦌).map u) := by
  let L := Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m
  have hl :
      HigherCat.IsWeakEquivalence ((((levels Z).obj (op ⦋0⦌)).obj (m : SegalGamma)).map u) := by
    delta levels
    exact isWeakEquivalence_restrictObjects_zero_map ((basePinned Z).obj (m : SegalGamma)) u
  refine IsWeakEquivalence.of_comp_left
    (Codiagonal.isWeakEquivalence_toLevels ((levels Z).obj (op ⦋0⦌)) m q) ?_
  rw [← L.naturality u]
  exact hl.comp (Codiagonal.isWeakEquivalence_toLevels ((levels Z).obj (op ⦋0⦌)) m q')

variable {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

include hZ hZ' in
/-- **A surface with a degenerate horizontal side has a still first vertex**: if the side of its
arrow from the first vertex along the first direction is in the component of a degenerate one, so
is its point there. -/
theorem exists_π₀_mk_point_of_horEdge {n : SimplexCategory} {i j : Fin (n.len + 1)} (hij : i ≤ j)
    (φ : ((surfaces Z m z).obj (op n)) _⦋0⦌)
    (y : ((levelsModel Z m ⦋1⦌).obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrict ((levels Z).obj (op ⦋1⦌)) m (SimplexCategory.mkOfLe i j hij)
        (SimplexCategory.const ⦋0⦌ n i) (isBelow_mkOfLe_const hij _)).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk (((levelsModel Z m ⦋1⦌).map (pairHom (SimplexCategory.σ (0 : Fin 1))
        (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) y)) :
    ∃ x, SSet.π₀.mk ((surfaceData φ).point (SimplexCategory.mkOfLe i j hij)
        (SimplexCategory.const ⦋0⦌ n i) (isBelow_mkOfLe_const hij _)) =
      SSet.π₀.mk (((endsDomain Z m (totalPoint Z m z)).map
        (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x) := by
  have hK := kanComplex_levelsModel (m := m) hZ hZ'
  have hW := fun q ↦ @kanComplex_tensor _ _ (hK ⦋0⦌ q) (hK ⦋0⦌ q)
  have hU := fun (q : (Fin 2 → SimplexCategory)ᵒᵖ) ↦
    @kanComplex_of_isTerminal ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q)
      CartesianMonoidalCategory.isTerminalTensorUnit
  let u := (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op
  have : ∀ q, SSet.KanComplex ((levelsModel Z m ⦋0⦌ ⊗ levelsModel Z m ⦋0⦌).obj q) := hW
  let P := (surfaceData φ).point (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const ⦋0⦌ n i)
    (isBelow_mkOfLe_const hij _)
  have hP : (hoPullback.fst _ _).app (op ⦋0⦌) P = (restrict ((levels Z).obj (op ⦋1⦌)) m
      (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const ⦋0⦌ n i)
      (isBelow_mkOfLe_const hij _)).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) φ) := by
    dsimp only [P, surfaceData, surfaceRestrict]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.map_fst _ _ _ _ _) (op ⦋0⦌)) φ
  obtain ⟨Q, hQ⟩ := exists_π₀_mk_map_hoPullback
    ((bothEnds Z m).naturality u).symm
    ((lift (pointMapOf _ (totalPoint Z m z)) (pointMapOf _ (totalPoint Z m z))).naturality u).symm
    (@isWeakEquivalence_of_isIso _ _ _ (inferInstanceAs (IsIso (𝟙 (𝟙_ SSet.{0})))))
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_levelsModel_zero_map u))
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_levelsModel_zero_map u))))
    P y ((congrArg SSet.π₀.mk hP).trans hy)
  exact ⟨Q, hQ.symm⟩

include hZ hZ' in
/-- **A surface of length one over a square with a still side has a still first vertex.** -/
theorem exists_π₀_mk_point_of_hasStillSide (φ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌)
    (h : ∃ y, SSet.π₀.mk ((Codiagonal.horEdge ((levels Z).obj (op ⦋1⦌)) m).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk (((levelsModel Z m ⦋1⦌).map (pairHom (SimplexCategory.σ (0 : Fin 1))
        (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) y)) :
    ∃ x, SSet.π₀.mk ((surfaceData φ).point (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_mkOfLe_const (by decide) _)) =
      SSet.π₀.mk (((endsDomain Z m (totalPoint Z m z)).map
        (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x) := by
  obtain ⟨y, hy⟩ := h
  have e : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))
  refine exists_π₀_mk_point_of_horEdge hZ hZ' (by decide) φ y (Eq.trans ?_ hy)
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Codiagonal.restrict_congr e rfl _) (op ⦋0⦌)) _)

section Line

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0}
  {k : ∀ m : ℕ, 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) m}
  (hk : ∀ m : ℕ, k₀ ≫ familyTotalLabel T (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ = k m)

/-- A pair whose line lies over a square with a still side has a still horizontal side. -/
theorem HasStillSide.exists_horEdge (φ : ((pairsAt k m).obj (op ⦋1⦌)) _⦋0⦌)
    (h : HasStillSide (T := T) (m := m) ((hoPullback.fst _ _).app (op ⦋0⦌)
      ((lineOfPairAt hk m ⦋1⦌).app (op ⦋0⦌) φ))) :
    ∃ y, SSet.π₀.mk ((Codiagonal.horEdge (T.obj (op ⦋1⦌)) m).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk (((Codiagonal.levels (T.obj (op ⦋1⦌)) m).map
        (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) y) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, Eq.trans ?_ hy⟩
  have e := (hoPullback.map_fst _ _ _ _ _ :
    lineOfPairAt hk m ⦋1⦌ ≫ hoPullback.fst _ _ = _ ≫ 𝟙 _)
  exact congrArg (fun x ↦ SSet.π₀.mk ((Codiagonal.horEdge (T.obj (op ⦋1⦌)) m).app (op ⦋0⦌) x))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (e.trans (Category.comp_id _)) (op ⦋0⦌)) φ).symm

end Line

end FusionFieldTheory.CosliceTwo
