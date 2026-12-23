import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.UnitCorners
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.BirthValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardSheet

/-!
# The units before the handles of the members of the exchange

At either end of the exchange the source of the row before the handle is, over the cuts of the
birth, a point over the box of the corner of the row of a birth, and the end of that row a point
over its triangle.  So every 1-morphism over that point, with pins over the end, has zigzags.

## Main results

* `CobordismGeneral.Exchange.exists_zigzags_of_birthPieces`: **the units before the handles.**
* `CobordismGeneral.Exchange.exists_zigzags_of_birthRows`: the same at the rows of a member.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Exchange

/-- Faces of levels at last index zero have the vertices of faces of the plane. -/
theorem val_levelFace_eq_planeIndex {A G E a b : ℕ} {k₀ : Fin 2 → SimplexCategory}
    (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌) (k : ⦋0⦌ ⟶ ⦋E⦌)
    (η : (cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌) ⟶ k₀)
    (hf : ∀ x : Fin (a + 1), (f.toOrderHom x : ℕ) = ((η 0).toOrderHom x : ℕ))
    (hg : ∀ x : Fin (b + 1), (g.toOrderHom x : ℕ) = ((η 1).toOrderHom x : ℕ))
    (hk : (k.toOrderHom 0 : ℕ) = 0) :
    ∀ {j : ℕ} (r : Fin (j + 3))
      (i : Fin (((planeIndex j).obj ((cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌)) r).len + 1))
      (i' : Fin (levelLens j ⦋a⦌ ⦋b⦌ ⦋0⦌ r + 1)), (i' : ℕ) = i →
      (levelFace j f g k r i' : ℕ) = (((planeIndex j).map η r).toOrderHom i : ℕ) := by
  intro j
  induction j with
  | zero =>
    intro r i i' h
    fin_cases r
    · obtain rfl : i' = i := Fin.ext h
      exact hf i'
    · obtain rfl : i' = i := Fin.ext h
      exact hg i'
    · obtain rfl : i' = i := Fin.ext h
      change Fin 1 at i'
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      exact hk
  | succ j ih =>
    intro r
    cases r using Fin.cases with
    | zero => exact fun i i' h ↦ h
    | succ r => exact ih r

namespace Sheet

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)} {ι : Type}
  {O : ObjectModels j c Q ι} {A G E : ℕ} {S : Sheet O P A G E}
  (y : (criticalSub Q).toDiagram ⟶ Z) {a a' b e e' : ℕ}
  {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}

/-- Rows of images of points are points of parts. -/
theorem rowAt_imageAt_point (h : S.IsPiece f g k) (p : P)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, O.object y (S.word (f.toOrderHom i)) = mk i)
    {mk' : Fin (a' + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (η : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) ⟶ ⟨a', mk'⟩)
    (θ : ⦋e'⦌ ⟶ ⦋e⦌) {f' : ⦋a'⦌ ⟶ ⦋A⦌} {k' : ⦋e'⦌ ⟶ ⦋E⦌} (h' : S.IsPiece f' g k')
    (ef : ChainShape.Hom.index η ≫ f = f') (ek : θ ≫ k = k')
    (hmk' : ∀ i, O.object y (S.word (f'.toOrderHom i)) = mk' i) :
    rowAt θ (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map η) (point y h p hmk)) =
      point y h' p hmk' := by
  subst ef ek
  have h₁ : S.IsPiece (ChainShape.Hom.index η ≫ f) g k := by
    have := h.comp (ChainShape.Hom.index η) (𝟙 _) (𝟙 _)
    rwa [Category.id_comp, Category.id_comp] at this
  rw [imageAt_point y h p hmk η h₁ hmk', rowAt_point y h₁ p hmk' θ h']

end Sheet

variable {j c : ℕ} {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
  {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  {P : Type} [TopologicalSpace P] [T2Space P] {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1}
  (φ : (criticalSub (CriticalData.IsInFiltration (n := j + 3) (c + 2))).toDiagram ⟶ Local.model C)
  {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex} (hb : IsBirthEnd ε θ)

/-- **Parts over the cuts of a birth have the values of its corner.** -/
theorem imageAt_planeIso_chainForget_point {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌}
    {k : ⦋0⦌ ⟶ ⦋1⦌} (h : (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece f g k) (p : P)
    (hp : σ p = ε) {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Local.model C))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object φ
      ((exchangeSheet hc B₀ exchangeRows σ hσ).word (f.toOrderHom i)) = mk i)
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (hs : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.pairCorner)
    (hf : ∀ i, (f.toOrderHom i : ℕ) = ((θ 0).toOrderHom (α.toOrderHom i) : ℕ))
    (hg : ∀ i, (g.toOrderHom i : ℕ) = ((θ 1).toOrderHom (β.toOrderHom i) : ℕ))
    (hk : (k.toOrderHom 0 : ℕ) = 0) :
    imageAt (planeIso (lastThree j ⋙ Local.model C)).hom
        ((((chainForget (⟨a, mk⟩ : ChainShape (Objects
          (diagramTriple (lastThree j ⋙ Local.model C))))).app (op ⦋b⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (Sheet.point φ h p hmk)) =
      cellValue ((mapSpace.precomp
          (birthCorner B₀ ((saddleLabel (ContinuousMap.const P B₀) (exchangeCovector P)).comp
              ⟨fun u ↦ (u, p), continuous_id.prodMk continuous_const⟩) hc
            (CriticalData.IsInFiltration (c + 2)) hb ≫ eqToHom (planeReading_comp_eq _))
          (truncatedTwo j (Local.model C))).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) φ)))) α β hs := by
  rw [Sheet.chainForget_point φ h p hmk]
  refine planeIso_planarValue_eq_birthCorner φ hb hc h.isModel h.hasCritical p α β hs _
    (fun u ↦ rfl) (fun z ↦ ?_) fun r i i' hi ↦ ?_
  · change exchangeProfile σ (z, p) = _
    simp [exchangeProfile, hp]
  · let η : (cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌) ⟶ Local.pairIndex :=
      (pairFace α β : Local.Index.mk 1 Local.pairIndex ⟶
        Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)).2.unop ≫ θ
    have e := val_levelFace_eq_planeIndex f g k η hf hg hk r i i' hi
    have e' : (((planeIndex j).map η r).toOrderHom i : ℕ) =
        ((planeIndex j).map θ r).toOrderHom (((planeIndex j).map (pairFace α β :
          Local.Index.mk 1 Local.pairIndex ⟶
            Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)).2.unop r).toOrderHom i) := by
      simp [η, Functor.map_comp]
    simp only [exchangeSheet, exchangeBirthGrid, planeFace, exchangeGrid, stripGrid,
      MovingGrid.reindex, ContinuousMap.coe_mk, ContinuousMap.const_apply, hp]
    rw [e, e']
    exact ⟨rfl, rfl⟩

variable (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Local.model C)))
  {mark : Bool → Objects (diagramTriple (lastThree j ⋙ Local.model C))}
  (T : WordPoints (diagramTriple (lastThree j ⋙ Local.model C)) mark)
  {x y : Bool} (hxy : IsAlternating x y 1) (hyx : IsAlternating y x 1)

include hb hC hA in
/-- **The units before the handles of the members of the exchange.** A 1-morphism over the part
over the last two cuts of the birth and the two lowest rows, with pins at its end over the part
over the three cuts of the birth, has zigzags with some 1-morphism back. -/
theorem exists_zigzags_of_birthPieces {f : ⦋1⦌ ⟶ ⦋3⦌} {g : ⦋1⦌ ⟶ ⦋3⦌} {k : ⦋0⦌ ⟶ ⦋1⦌}
    {f₂ : ⦋2⦌ ⟶ ⦋3⦌} {g₂ : ⦋0⦌ ⟶ ⦋3⦌} {k₂ : ⦋0⦌ ⟶ ⦋1⦌}
    (h : (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece f g k)
    (h₂ : (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece f₂ g₂ k₂) (p : P) (hp : σ p = ε)
    (hf : ∀ i, (f.toOrderHom i : ℕ) = ((θ 0).toOrderHom
      ((SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom i) : ℕ))
    (hf₂ : ∀ i, (f₂.toOrderHom i : ℕ) = ((θ 0).toOrderHom
      ((SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom i) : ℕ))
    (hg : ∀ i, (g.toOrderHom i : ℕ) = (i : ℕ)) (hg₂ : (g₂.toOrderHom 0 : ℕ) = 1)
    (hk : (k.toOrderHom 0 : ℕ) = 0) (hk₂ : (k₂.toOrderHom 0 : ℕ) = 0)
    (hmk : ∀ i, (exchangeObjects hc B₀).object φ
      ((exchangeSheet hc B₀ exchangeRows σ hσ).word (f.toOrderHom i)) = ![mark x, mark x] i)
    (hmk₂ : ∀ i, (exchangeObjects hc B₀).object φ
      ((exchangeSheet hc B₀ exchangeRows σ hσ).word (f₂.toOrderHom i)) =
        ![mark x, mark y, mark x] i)
    (u : (T.wordSystem (isTripleSegal_diagramTriple hZ)).empty x ⟶
      (T.wordSystem (isTripleSegal_diagramTriple hZ)).loop hxy hyx)
    (cpt : levelPoint (pinned ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).obj
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape)) 0)
    (hue : mapPoint (pinnedι _) u.edge = Sheet.point φ h p hmk)
    (hct : mapPoint (pinnedι _) cpt = Sheet.point φ h₂ p hmk₂)
    (hm : markOf (pinnedMark _) cpt = ((T.wordSystem (isTripleSegal_diagramTriple hZ)).pair hxy hyx
      (rfl : 1 + 1 = 2)).pair.mark)
    (hend : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
      mapPoint (pinnedMap ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map
        (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).compMap)) cpt) :
    ∃ v₀, Nonempty
      ((T.wordSystem (isTripleSegal_diagramTriple hZ)).Zigzags hxy hyx u v₀) := by
  have hθ := hb.vertices.1
  exact exists_zigzags_of_isUnitCorner
    (isInjectivelyFibrant_lastThree j
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
    hZ (isSymmetricMonoidalComplete_truncatedTwo_model hC) (isAdjointable_truncatedTwo hC hA)
    T hxy hyx (isUnitCorner_birthCorner hb hc B₀ _ hC hA φ)
    (imageAt_planeIso_chainForget_point φ hb h p hp hmk _ _
      (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))) hf
      (fun i ↦ by rw [hg, hθ]; revert i; decide) hk)
    (imageAt_planeIso_chainForget_point φ hb h₂ p hp hmk₂ _ _
      (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) hf₂
      (fun i ↦ by
        change Fin 1 at i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hg₂, hθ]
        rfl) hk₂)
    u cpt hue hct hm hend

include hb hC hA in
/-- **The units before the handles, at the rows of a member.** The same when the value of the
1-morphism is the source of the image of the part of a row and that of its pins the image of the
first row of a column, both by maps onto the cuts of the birth. -/
theorem exists_zigzags_of_birthRows {a a₂ : ℕ} {F : ⦋a⦌ ⟶ ⦋3⦌} {F₂ : ⦋a₂⦌ ⟶ ⦋3⦌}
    {g : ⦋1⦌ ⟶ ⦋3⦌} {g₂ : ⦋0⦌ ⟶ ⦋3⦌}
    (h : (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece F g (𝟙 ⦋1⦌))
    (h₂ : (exchangeSheet hc B₀ exchangeRows σ hσ).IsPiece F₂ g₂ (𝟙 ⦋1⦌)) (p : P) (hp : σ p = ε)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Local.model C))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object φ
      ((exchangeSheet hc B₀ exchangeRows σ hσ).word (F.toOrderHom i)) = mk i)
    {mk₂ : Fin (a₂ + 1) → Objects (diagramTriple (lastThree j ⋙ Local.model C))}
    (hmk₂ : ∀ i, (exchangeObjects hc B₀).object φ
      ((exchangeSheet hc B₀ exchangeRows σ hσ).word (F₂.toOrderHom i)) = mk₂ i)
    (η : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Local.model C)))) ⟶
      edgeShape (mark x) (mark x))
    (η₂ : (⟨a₂, mk₂⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Local.model C)))) ⟶
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape)
    (hf : ∀ i : Fin 2, ((ChainShape.Hom.index η ≫ F).toOrderHom i : ℕ) = ((θ 0).toOrderHom
      ((SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom i) : ℕ))
    (hf₂ : ∀ i : Fin 3, ((ChainShape.Hom.index η₂ ≫ F₂).toOrderHom i : ℕ) = ((θ 0).toOrderHom
      ((SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom i) : ℕ))
    (hg : ∀ i, (g.toOrderHom i : ℕ) = (i : ℕ)) (hg₂ : (g₂.toOrderHom 0 : ℕ) = 1)
    (u : (T.wordSystem (isTripleSegal_diagramTriple hZ)).empty x ⟶
      (T.wordSystem (isTripleSegal_diagramTriple hZ)).loop hxy hyx)
    (cpt : levelPoint (pinned ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).obj
      (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).shape)) 0)
    (hue : mapPoint (pinnedι _) u.edge = edgeSource _ (imageAt
      ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map η)
        (Sheet.point φ h p hmk)))
    (hct : mapPoint (pinnedι _) cpt = mapPoint
      ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map η₂)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Sheet.point φ h₂ p hmk₂)))
    (hm : markOf (pinnedMark _) cpt = ((T.wordSystem (isTripleSegal_diagramTriple hZ)).pair hxy hyx
      (rfl : 1 + 1 = 2)).pair.mark)
    (hend : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
      mapPoint (pinnedMap ((chainFibre (diagramTriple (lastThree j ⋙ Local.model C))).map
        (pairShape (isTripleSegal_diagramTriple hZ) (mark x) (mark y) (mark x)).compMap)) cpt) :
    ∃ v₀, Nonempty
      ((T.wordSystem (isTripleSegal_diagramTriple hZ)).Zigzags hxy hyx u v₀) := by
  let θ₀ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
  have hwords : ∀ {a' : ℕ} {mk' : Fin (a' + 1) →
        Objects (diagramTriple (lastThree j ⋙ Local.model C))}
      {a : ℕ} {F : ⦋a⦌ ⟶ ⦋3⦌} {mk : Fin (a + 1) →
        Objects (diagramTriple (lastThree j ⋙ Local.model C))}
      (η : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Local.model C)))) ⟶
        ⟨a', mk'⟩)
      (_ : ∀ i, (exchangeObjects hc B₀).object φ
        ((exchangeSheet hc B₀ exchangeRows σ hσ).word (F.toOrderHom i)) = mk i)
      (i : Fin (a' + 1)),
      (exchangeObjects hc B₀).object φ ((exchangeSheet hc B₀ exchangeRows σ hσ).word
        ((ChainShape.Hom.index η ≫ F).toOrderHom i)) = mk' i :=
    fun η hmk i ↦ (hmk _).trans (η.mark_eq i)
  refine exists_zigzags_of_birthPieces φ hb hC hA hZ T hxy hyx
    (h.comp (ChainShape.Hom.index η) (𝟙 _) θ₀) (h₂.comp (ChainShape.Hom.index η₂) (𝟙 _) θ₀)
    p hp hf hf₂ (by simpa using hg) (by simpa using hg₂) rfl rfl (hwords η hmk) (hwords η₂ hmk₂)
    u cpt (hue.trans ?_) (hct.trans ?_) hm hend
  · exact (Sheet.rowAt_imageAt_point φ h p hmk η θ₀ (g := g)
      (h' := Category.id_comp g ▸ h.comp (ChainShape.Hom.index η) (𝟙 _) θ₀) rfl rfl
        (hwords η hmk)).trans (Sheet.point_congr φ _ p _ _ rfl (Category.id_comp g).symm rfl _)
  · refine (rowAt_imageAt _ _ _).symm.trans ?_
    exact (Sheet.rowAt_imageAt_point φ h₂ p hmk₂ η₂ θ₀
      (h' := Category.id_comp g₂ ▸ h₂.comp (ChainShape.Hom.index η₂) (𝟙 _) θ₀) rfl rfl
        (hwords η₂ hmk₂)).trans (Sheet.point_congr φ _ p _ _ rfl (Category.id_comp g₂).symm rfl _)

end CobordismGeneral.Exchange

end
