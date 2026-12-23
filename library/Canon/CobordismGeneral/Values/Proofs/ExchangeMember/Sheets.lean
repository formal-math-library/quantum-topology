import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberChains
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Pins

/-!
# Parts of one grid and their points of fibres

Let a planar function and one grid of intervals at a level be given, with an object for each
vertex of the first direction.  A part of the grid on which they are a model and whose slices
slide to these objects gives a point of the fibre over the sequence of its objects.  The faces of
these points are the points of smaller parts, and a path of parameters keeps the component.

## Main definitions

* `CobordismGeneral.Exchange.ObjectModels`: objects given by models over a point.
* `CobordismGeneral.Exchange.Sheet`, `Sheet.IsPiece`: the grid and its admissible parts.
* `CobordismGeneral.Exchange.Sheet.point`: the points.

## Main results

* `CobordismGeneral.Exchange.Sheet.imageAt_point`, `faceAt_point`, `rowAt_point`: faces.
* `CobordismGeneral.Exchange.Sheet.π₀_mk_point_eq`: paths of parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-- **Slides restrict to parts of the slice.** -/
theorem IsSlidable.reindex {b b' e e' : SimplexCategory}
    {D : MovingGrid P (levelLens j ⦋0⦌ b e)}
    {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ} {v m M : ℝ}
    (h : IsSlidable D (targetGrid P D₀ b e) q c v m M) (g : b' ⟶ b) (k : e' ⟶ e) :
    IsSlidable (D.reindex (levelFace j (𝟙 _) g k)) (targetGrid P D₀ b' e') q c v m M := by
  have hsub : ∀ p, planeSpan (D.reindex (levelFace j (𝟙 _) g k)) p ⊆ planeSpan D p :=
    fun p z hz s ↦ ⟨lt_of_le_of_lt (D.monotone_lo _ p (Fin.zero_le _)) (hz s).1,
      lt_of_lt_of_le (hz s).2 (D.monotone_hi _ p (Fin.le_last _))⟩
  have htarget : ∀ r x p,
      (targetGrid P D₀ b' e').lo r x p =
          (targetGrid P D₀ b e).lo r (levelFace j (𝟙 _) g k r x) p ∧
        (targetGrid P D₀ b' e').hi r x p =
          (targetGrid P D₀ b e).hi r (levelFace j (𝟙 _) g k r x) p :=
    fun r x p ↦ ⟨(repeatedGrid_face D₀ g k r x).1.symm, (repeatedGrid_face D₀ g k r x).2.symm⟩
  refine ⟨h.smooth, h.le, fun p x ↦ ?_, fun p z hz ↦ h.side p z (hsub p hz), h.value,
    fun p r hr x ↦ ?_, fun r hr x p ↦ h.untimed r hr _ p,
    fun r hr hr' x p t ht ↦
      ⟨fun z hz ↦ (h.timed r hr hr' _ p t ht).1 z (hsub p hz), (h.timed r hr hr' _ p t ht).2⟩⟩
  · rw [(htarget _ x p).1, (htarget _ x p).2]
    exact h.window p _
  · rw [(htarget _ x p).1, (htarget _ x p).2]
    exact h.lower p r hr _

/-- The identities of a level keep the intervals. -/
theorem levelFace_id (a b e : SimplexCategory) (r : Fin (j + 3))
    (x : Fin (levelLens j a b e r + 1)) : levelFace j (𝟙 a) (𝟙 b) (𝟙 e) r x = x := by
  have h : tripleMap (𝟙 a) (𝟙 b) (𝟙 e) = 𝟙 _ := by
    funext i
    fin_cases i <;> rfl
  change ((cubeVector j).map (tripleMap (𝟙 a) (𝟙 b) (𝟙 e)) r).toOrderHom x = x
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- Points given by the same value and the same paths are equal. -/
theorem VertexPaths.point_congr
    {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
    {χ : ChainShape (Objects W)} {p q : SimplexCategoryᵒᵖ}
    {z z' : Δ[0] ⟶ ((W.obj (op ⦋χ.len⦌)).obj p).obj q} (Q : VertexPaths χ z)
    (Q' : VertexPaths χ z') (hz : z = z') (h : ∀ v, Q.path v = Q'.path v) :
    Q.point = Q'.point := by
  subst hz
  exact congrArg VertexPaths.point (VertexPaths.ext (funext h))

/-- Objects given by models over a point: intervals and a constant value for each, one framing. -/
structure ObjectModels (j c : ℕ) (Q : CriticalData (j + 2 + 1) → Prop) (ι : Type) where
  /-- The intervals. -/
  grid : ι → MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)
  /-- The framing. -/
  framing : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))
  /-- The values. -/
  value : ι → ℝ
  isModel : ∀ s, IsPlanarModel (grid s) (fun _ ↦ value s) framing
  hasCritical : ∀ s, HasPlanarCriticalPoints (isModel s) 0 Q

variable {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)} {ι : Type}

/-- The object of a value. -/
abbrev ObjectModels.object (O : ObjectModels j c Q ι) (y : (criticalSub Q).toDiagram ⟶ Z)
    (s : ι) : Objects (diagramTriple (lastThree j ⋙ Z)) :=
  modelObject y (O.isModel s) (O.hasCritical s)

variable [T2Space P]

/-- A function, a grid of intervals at a level and the objects at the vertices of the first
direction. -/
structure Sheet (O : ObjectModels j c Q ι) (P : Type) [TopologicalSpace P] (A G E : ℕ) where
  /-- The intervals. -/
  grid : MovingGrid P (levelLens j ⦋A⦌ ⦋G⦌ ⦋E⦌)
  /-- The function. -/
  fn : Coord 2 × P → ℝ
  /-- The framing. -/
  framing : C(P, FramingSpace (c + 2) (j + 3))
  framing_eq : ∀ p, framing p = O.framing PUnit.unit
  /-- The label. -/
  tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))
  /-- The objects at the vertices. -/
  word : Fin (A + 1) → ι

namespace Sheet

variable {O : ObjectModels j c Q ι} {A G E : ℕ} (S : Sheet O P A G E)
  {a a' b b' e e' : ℕ}

/-- The intervals of a part. -/
abbrev part (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌) (k : ⦋e⦌ ⟶ ⦋E⦌) :
    MovingGrid P (levelLens j ⦋a⦌ ⦋b⦌ ⦋e⦌) :=
  S.grid.reindex (levelFace j f g k)

omit [T2Space P] in
/-- A part of a part is a part. -/
theorem part_reindex (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌) (k : ⦋e⦌ ⟶ ⦋E⦌) (f' : ⦋a'⦌ ⟶ ⦋a⦌)
    (g' : ⦋b'⦌ ⟶ ⦋b⦌) (k' : ⦋e'⦌ ⟶ ⦋e⦌) :
    (S.part f g k).reindex (levelFace j f' g' k') = S.part (f' ≫ f) (g' ≫ g) (k' ≫ k) := by
  simp only [part, MovingGrid.reindex, levelFace_comp]

/-- An admissible part: a model whose slices slide to the objects. -/
structure IsPiece (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌) (k : ⦋e⦌ ⟶ ⦋E⦌) : Prop where
  isModel : IsPlanarModel (S.part f g k) S.fn S.framing
  hasCritical : HasPlanarCriticalPoints isModel S.tag Q
  slidable : ∀ i : Fin (a + 1), ∃ m M,
    IsSlidable (S.part (SimplexCategory.const ⦋0⦌ ⦋A⦌ (f.toOrderHom i)) g k)
      (targetGrid P (O.grid (S.word (f.toOrderHom i))) ⦋b⦌ ⦋e⦌) S.fn c
      (O.value (S.word (f.toOrderHom i))) m M

variable {S} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}

/-- Parts of admissible parts are admissible. -/
theorem IsPiece.comp (h : S.IsPiece f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (g' : ⦋b'⦌ ⟶ ⦋b⦌)
    (k' : ⦋e'⦌ ⟶ ⦋e⦌) : S.IsPiece (f' ≫ f) (g' ≫ g) (k' ≫ k) := by
  have key : ∀ {D : MovingGrid P (levelLens j ⦋a'⦌ ⦋b'⦌ ⦋e'⦌)},
      (S.part f g k).reindex (levelFace j f' g' k') = D →
        ∃ hD : IsPlanarModel D S.fn S.framing, HasPlanarCriticalPoints hD S.tag Q := by
    rintro D rfl
    exact ⟨h.isModel.reindex _, HasPlanarCriticalPoints.reindex h.hasCritical f' g' k'⟩
  obtain ⟨hD, hQ⟩ := key (S.part_reindex f g k f' g' k')
  refine ⟨hD, hQ, fun i ↦ ?_⟩
  obtain ⟨m, M, h'⟩ := h.slidable (f'.toOrderHom i)
  have hs := h'.reindex g' k'
  rw [S.part_reindex, Category.id_comp] at hs
  exact ⟨m, M, hs⟩

/-- The lower end of the window of the slice at a vertex. -/
def IsPiece.low (h : S.IsPiece f g k) (i : Fin (a + 1)) : ℝ :=
  (h.slidable i).choose

/-- The upper end of that window. -/
def IsPiece.high (h : S.IsPiece f g k) (i : Fin (a + 1)) : ℝ :=
  (h.slidable i).choose_spec.choose

/-- The slice of an admissible part at a vertex slides. -/
theorem IsPiece.slidable_slice (h : S.IsPiece f g k) (i : Fin (a + 1)) :
    IsSlidable (sliceGrid (S.part f g k) i)
      (targetGrid P (O.grid (S.word (f.toOrderHom i))) ⦋b⦌ ⦋e⦌) S.fn c
      (O.value (S.word (f.toOrderHom i))) (h.low i) (h.high i) := by
  rw [sliceGrid, S.part_reindex, Category.id_comp, Category.id_comp, SimplexCategory.const_comp]
  exact (h.slidable i).choose_spec.choose_spec

variable (y : (criticalSub Q).toDiagram ⟶ Z) (h : S.IsPiece f g k) (p : P)
  {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
  (hmk : ∀ i, O.object y (S.word (f.toOrderHom i)) = mk i)

/-- The paths at the vertices of an admissible part. -/
abbrev paths : VertexPaths (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))
    (parameterPoint p ≫ planarValue y h.isModel h.hasCritical) :=
  memberPaths y (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) h.hasCritical
    (fun i ↦ O.hasCritical (S.word (f.toOrderHom i))) (fun i ↦ (hmk i).symm)
    h.slidable_slice p (S.framing_eq p)

/-- **The point of the fibre of an admissible part.** -/
def point : ((((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj ⟨a, mk⟩) _⦋b⦌) _⦋e⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (paths y h p hmk).point

/-- Points of equal parts are equal. -/
theorem point_congr {f₁ : ⦋a⦌ ⟶ ⦋A⦌} {g₁ : ⦋b⦌ ⟶ ⦋G⦌} {k₁ : ⦋e⦌ ⟶ ⦋E⦌}
    (h₁ : S.IsPiece f₁ g₁ k₁) (ef : f = f₁) (eg : g = g₁) (ek : k = k₁)
    (hmk₁ : ∀ i, O.object y (S.word (f₁.toOrderHom i)) = mk i) :
    point y h p hmk = point y h₁ p hmk₁ := by
  subst ef eg ek
  rfl

omit [T2Space P] in
/-- The intervals of a part of a part. -/
theorem part_lo_hi {f' : ⦋a'⦌ ⟶ ⦋a⦌} {g' : ⦋b'⦌ ⟶ ⦋b⦌} {k' : ⦋e'⦌ ⟶ ⦋e⦌}
    {F : ⦋a'⦌ ⟶ ⦋A⦌} {G' : ⦋b'⦌ ⟶ ⦋G⦌} {K : ⦋e'⦌ ⟶ ⦋E⦌} (hF : f' ≫ f = F) (hG : g' ≫ g = G')
    (hK : k' ≫ k = K) (r : Fin (j + 3)) (x : Fin (levelLens j ⦋a'⦌ ⦋b'⦌ ⦋e'⦌ r + 1)) (p : P) :
    (S.part f g k).lo r (levelFace j f' g' k' r x) p = (S.part F G' K).lo r x p ∧
      (S.part f g k).hi r (levelFace j f' g' k' r x) p = (S.part F G' K).hi r x p := by
  subst hF hG hK
  rw [← S.part_reindex]
  exact ⟨rfl, rfl⟩

/-- **Faces in the first direction** are points of parts. -/
theorem imageAt_point {mk' : Fin (a' + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (θ : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) ⟶ ⟨a', mk'⟩)
    (h' : S.IsPiece (ChainShape.Hom.index θ ≫ f) g k)
    (hmk' : ∀ i, O.object y (S.word ((ChainShape.Hom.index θ ≫ f).toOrderHom i)) = mk' i) :
    imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map θ) (point y h p hmk) =
      point y h' p hmk' := by
  have hb := fun r x (p : P) ↦ part_lo_hi (S := S) (f' := ChainShape.Hom.index θ) (g' := 𝟙 ⦋b⦌)
    (k' := 𝟙 ⦋e⦌) (f := f) (g := g) (k := k) rfl (Category.id_comp g) (Category.id_comp k) r x p
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have hz := parameterPoint_planarValue_fst (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part (ChainShape.Hom.index θ ≫ f) g k) y θ h.hasCritical h'.hasCritical
    (ContinuousMap.id P)
    (fun r x p ↦ (hb r x p).1) (fun r x p ↦ (hb r x p).2) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) p
  refine ((paths y h p hmk).map_point θ hz).trans (congrArg VertexPaths.point ?_)
  exact memberPaths_map (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part (ChainShape.Hom.index θ ≫ f) g k) y θ h.hasCritical h'.hasCritical
    (ContinuousMap.id P)
    (fun r x p ↦ (hb r x p).1) (fun r x p ↦ (hb r x p).2) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun i ↦ O.hasCritical (S.word (f.toOrderHom i))) (fun i ↦ (hmk i).symm)
    h.slidable_slice h'.slidable_slice p (S.framing_eq p)

/-- **Faces in the middle direction** are points of parts. -/
theorem faceAt_point (θ : ⦋b'⦌ ⟶ ⦋b⦌) (h' : S.IsPiece f (θ ≫ g) k) :
    faceAt θ (point y h p hmk) = point y h' p hmk := by
  have hb := fun r x (p : P) ↦ part_lo_hi (S := S) (f' := 𝟙 ⦋a⦌) (g' := θ) (k' := 𝟙 ⦋e⦌)
    (f := f) (g := g) (k := k) (Category.id_comp f) rfl (Category.id_comp k) r x p
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have hz := parameterPoint_planarValue_snd (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part f (θ ≫ g) k) y
    (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) h.hasCritical θ
    h'.hasCritical (ContinuousMap.id P) (fun r x p ↦ (hb r x p).1) (fun r x p ↦ (hb r x p).2)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p
  refine ((paths y h p hmk).level_point θ.op hz).trans (congrArg VertexPaths.point ?_)
  exact memberPaths_level (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part f (θ ≫ g) k) y (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))
    h.hasCritical
    (fun i ↦ O.hasCritical (S.word (f.toOrderHom i))) (fun i ↦ (hmk i).symm) h.slidable_slice θ
    h'.hasCritical h'.slidable_slice (ContinuousMap.id P) (fun r x p ↦ (hb r x p).1)
    (fun r x p ↦ (hb r x p).2) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p (S.framing_eq p)

/-- **Faces in the last direction** are points of parts. -/
theorem rowAt_point (θ : ⦋e'⦌ ⟶ ⦋e⦌) (h' : S.IsPiece f g (θ ≫ k)) :
    rowAt θ (point y h p hmk) = point y h' p hmk := by
  have hb := fun r x (p : P) ↦ part_lo_hi (S := S) (f' := 𝟙 ⦋a⦌) (g' := 𝟙 ⦋b⦌) (k' := θ)
    (f := f) (g := g) (k := k) (Category.id_comp f) (Category.id_comp g) rfl r x p
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have hz := parameterPoint_planarValue_last (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part f g (θ ≫ k)) y
    (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) h.hasCritical θ
    h'.hasCritical (ContinuousMap.id P) (fun r x p ↦ (hb r x p).1) (fun r x p ↦ (hb r x p).2)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p
  refine ((paths y h p hmk).last_point θ.op hz).trans (congrArg VertexPaths.point ?_)
  exact memberPaths_last (h' := h'.isModel) (tag' := S.tag)
    (D' := S.part f g (θ ≫ k)) y (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))
    h.hasCritical
    (fun i ↦ O.hasCritical (S.word (f.toOrderHom i))) (fun i ↦ (hmk i).symm) h.slidable_slice θ
    h'.hasCritical h'.slidable_slice (ContinuousMap.id P) (fun r x p ↦ (hb r x p).1)
    (fun r x p ↦ (hb r x p).2) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p (S.framing_eq p)

/-- **A path of parameters keeps the component of the point.** -/
theorem π₀_mk_point_eq [ContractibleSpace P] (γ : C(I, P)) :
    SSet.π₀.mk (point y h (γ 0) hmk) = SSet.π₀.mk (point y h (γ 1) hmk) :=
  π₀_memberPoint_eq y (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))
    h.hasCritical (fun i ↦ O.hasCritical (S.word (f.toOrderHom i)))
    (fun i ↦ (hmk i).symm) h.slidable_slice S.framing_eq _ _ γ rfl rfl

variable {P' : Type} [TopologicalSpace P'] [T2Space P'] {A' G' E' : ℕ} {S' : Sheet O P' A' G' E'}
  {f' : ⦋a⦌ ⟶ ⦋A'⦌} {g' : ⦋b⦌ ⟶ ⦋G'⦌} {k' : ⦋e⦌ ⟶ ⦋E'⦌}

/-- **Parts of two sheets agreeing along a map of parameters** have the same points. -/
theorem point_eq_of_agree (h' : S'.IsPiece f' g' k') (φ : C(P', P)) (p' : P')
    (hlo : ∀ r x t, (S.part f g k).lo r x (φ t) = (S'.part f' g' k').lo r x t)
    (hhi : ∀ r x t, (S.part f g k).hi r x (φ t) = (S'.part f' g' k').hi r x t)
    (hfn : ∀ z t, S.fn (z, φ t) = S'.fn (z, t)) (htag : ∀ u t, S.tag (u, φ t) = S'.tag (u, t))
    (hw : ∀ i, S.word (f.toOrderHom i) = S'.word (f'.toOrderHom i))
    (hmk' : ∀ i, O.object y (S'.word (f'.toOrderHom i)) = mk i) :
    point y h (φ p') hmk = point y h' p' hmk' := by
  have hB : ∀ t, S.framing (φ t) = S'.framing t := fun t ↦
    (S.framing_eq _).trans (S'.framing_eq t).symm
  refine congrArg SSet.yonedaEquiv (VertexPaths.point_congr _ _
    (parameterPoint_planarValue y ⟨a, mk⟩ h.hasCritical h'.hasCritical φ hlo hhi hfn hB htag p')
    fun i ↦ ?_)
  have key : ∀ {s : ι} {m M : ℝ},
      (hs' : IsSlidable (sliceGrid (S'.part f' g' k') i)
        (targetGrid P' (O.grid s) ⦋b⦌ ⦋e⦌) S'.fn c (O.value s) m M) →
      s = S.word (f.toOrderHom i) →
      slidePath y (h.slidable_slice i) S.framing S.tag (φ p') =
        slidePath y hs' S'.framing S'.tag p' := by
    rintro s m M hs' rfl
    exact slidePath_congr y (h.slidable_slice i) hs' φ (fun r x t ↦ hlo r _ t)
      (fun r x t ↦ hhi r _ t) hfn hB htag p'
  exact key (h'.slidable_slice i) (hw i).symm

variable (S) in
/-- Two parts of a sheet sliding linearly to one another. -/
def mix (f f₁ : ⦋a⦌ ⟶ ⦋A⦌) (g g₁ : ⦋b⦌ ⟶ ⦋G⦌) (k k₁ : ⦋e⦌ ⟶ ⦋E⦌) : Sheet O (P × I) a b e where
  grid := (S.part f g k).mix (S.part f₁ g₁ k₁)
  fn z := S.fn (z.1, z.2.1)
  framing := S.framing.comp ContinuousMap.fst
  framing_eq x := S.framing_eq x.1
  tag := S.tag.comp ((ContinuousMap.id _).prodMap ContinuousMap.fst)
  word := S.word ∘ f.toOrderHom

/-- **Parts sliding to one another** have points in one component. -/
theorem π₀_mk_point_mix [ContractibleSpace P] {f₁ : ⦋a⦌ ⟶ ⦋A⦌} {g₁ : ⦋b⦌ ⟶ ⦋G⦌}
    {k₁ : ⦋e⦌ ⟶ ⦋E⦌} (hm : (S.mix f f₁ g g₁ k k₁).IsPiece (𝟙 _) (𝟙 _) (𝟙 _))
    (h₁ : S.IsPiece f₁ g₁ k₁)
    (hmk₁ : ∀ i, O.object y (S.word (f₁.toOrderHom i)) = mk i)
    (hw : ∀ i, S.word (f.toOrderHom i) = S.word (f₁.toOrderHom i)) :
    SSet.π₀.mk (point y h p hmk) = SSet.π₀.mk (point y h₁ p hmk₁) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (P × I) := ContractibleSpace.prod P I
  have e₀ := point_eq_of_agree y hm hmk h ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0)) p
    (fun r x t ↦ by simp [part, mix, MovingGrid.reindex, MovingGrid.mix, levelFace_id])
    (fun r x t ↦ by simp [part, mix, MovingGrid.reindex, MovingGrid.mix, levelFace_id])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hmk
  have e₁ := point_eq_of_agree y hm hmk h₁ ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1)) p
    (fun r x t ↦ by simp [part, mix, MovingGrid.reindex, MovingGrid.mix, levelFace_id])
    (fun r x t ↦ by simp [part, mix, MovingGrid.reindex, MovingGrid.mix, levelFace_id])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw hmk₁
  rw [← e₀, ← e₁]
  exact π₀_mk_point_eq y hm hmk
    ((ContinuousMap.const I p).prodMk (ContinuousMap.id I))

end Sheet

end CobordismGeneral.Exchange
