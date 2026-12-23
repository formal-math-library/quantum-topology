/-
Disjoint unions of wall models and of their pictures.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ModelRelabel
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# Disjoint unions of models

Two models give one in the disjoint union of their bordisms, between the unions of their circles,
with the sheets of the first first.  Two pictures give one of the union, whose map is their
tensor product.

## Main results

* `FieldTheoryResults.RTDefect.modelSum`: the union of two models.
* `FieldTheoryResults.RTDefect.exists_modelSum_left`, `FieldTheoryResults.RTDefect.modelSum_sheet_cases`: its sheets.
* `FieldTheoryResults.RTDefect.exists_isPicture_sum`: the union of two pictures and its map.
-/

open CategoryTheory MonoidalCategory Set Function BordismB DGGPR DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Pieces

variable {P Q : ClosedOrientedManifold 2}

variable (k θ) in
/-- A sheet with its colour and bicollar. -/
structure SheetPiece (U : BordismB P Q) where
  /-- The colour. -/
  algebra : WallAlgebra θ
  /-- The sheet. -/
  sheet : FRS.WorldSheet k algebra.obj
  isWallSheet : IsWallSheet sheet
  connectedSpace : ConnectedSpace sheet.carrier
  /-- The bicollar. -/
  band : sheet.carrier × ℝ → U.carrier
  isLocalDiffeomorph_band :
    IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ band
  preserves_band : (sheet.orientation.prod FRS.realLine).Preserves U.orientation band

variable {U : BordismB P Q} {p q : SheetPiece k θ U}

/-- The points of a sheet, as those of an equal sheet. -/
private def piecePt (h : p = q) (x : q.sheet.carrier) : p.sheet.carrier :=
  cast (congrArg (fun r : SheetPiece k θ U => r.sheet.carrier) h.symm) x

/-- The insertions of a sheet, as those of an equal sheet. -/
private def pieceBdry (h : p = q) (i : q.sheet.Bdry) : p.sheet.Bdry :=
  cast (congrArg (fun r : SheetPiece k θ U => r.sheet.Bdry) h.symm) i

private theorem band_piecePt (h : p = q) (x : q.sheet.carrier) (t : ℝ) :
    p.band (piecePt h x, t) = q.band (x, t) := by
  subst h; rfl

private theorem bijective_piecePt (h : p = q) : Bijective (piecePt h) := by
  subst h; exact bijective_id

private theorem bijective_pieceBdry (h : p = q) : Bijective (pieceBdry h) := by
  subst h; exact bijective_id

private theorem mem_boundary_piecePt (h : p = q) (x : q.sheet.carrier) :
    piecePt h x ∈ (𝓡∂ 2).boundary p.sheet.carrier ↔ x ∈ (𝓡∂ 2).boundary q.sheet.carrier := by
  subst h; rfl

private theorem bdryPt_pieceBdry (h : p = q) (i : q.sheet.Bdry) :
    p.sheet.bdryPt (pieceBdry h i) = piecePt h (q.sheet.bdryPt i) := by
  subst h; rfl

private theorem isLocalDiffeomorph_piecePt (h : p = q)
    {r : EuclideanHalfSpace 1 × Circle → q.sheet.carrier}
    (hr : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ r) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (piecePt h ∘ r) := by
  subst h; exact hr

end Pieces

variable {S S' T T' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {Q : CircleModel θ T} {Q' : CircleModel θ T'} {V : BordismB S.surface S'.surface}
  {V' : BordismB T.surface T'.surface}

/-- A sheet of the first of two models, in the union of the bordisms. -/
private def leftPiece (M : WallModel k P P' V) (V' : BordismB T.surface T'.surface)
    (a : Fin M.count) : SheetPiece k θ (V.sum V') where
  algebra := M.algebra a
  sheet := M.sheet a
  isWallSheet := M.isWallSheet a
  connectedSpace := M.connectedSpace a
  band := Sum.inl ∘ M.band a
  isLocalDiffeomorph_band x :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (M.isLocalDiffeomorph_band a x)
  preserves_band :=
    (Manifold.Orientation.preserves_inl_comp_iff V.orientation V'.orientation _ _).2
      (M.preserves_band a)

/-- A sheet of the second of two models, in the union of the bordisms. -/
private def rightPiece (V : BordismB S.surface S'.surface) (N : WallModel k Q Q' V')
    (a : Fin N.count) : SheetPiece k θ (V.sum V') where
  algebra := N.algebra a
  sheet := N.sheet a
  isWallSheet := N.isWallSheet a
  connectedSpace := N.connectedSpace a
  band := Sum.inr ∘ N.band a
  isLocalDiffeomorph_band x :=
    isLocalDiffeomorphAt_inr_comp_iff.2 (N.isLocalDiffeomorph_band a x)
  preserves_band :=
    (Manifold.Orientation.preserves_inr_comp_iff V.orientation V'.orientation _ _).2
      (N.preserves_band a)

variable (M : WallModel k P P' V) (N : WallModel k Q Q' V')

/-- The sheets of the union, those of the first model first. -/
private def sumPiece : Fin (M.count + N.count) → SheetPiece k θ (V.sum V') :=
  Fin.addCases (motive := fun _ => SheetPiece k θ (V.sum V')) (leftPiece M V') (rightPiece V N)

private theorem sumPiece_left (a : Fin M.count) :
    sumPiece M N (Fin.castAdd N.count a) = leftPiece M V' a :=
  Fin.addCases_left a

private theorem sumPiece_right (a : Fin N.count) :
    sumPiece M N (Fin.natAdd M.count a) = rightPiece V N a :=
  Fin.addCases_right a

/-- The points of all sheets of the union. -/
private abbrev SumPoint : Type :=
  Σ a : Fin (M.count + N.count), (sumPiece M N a).sheet.carrier

/-- The points of the first model in the union. -/
private def leftPoint (x : Σ a, (M.sheet a).carrier) : SumPoint M N :=
  ⟨Fin.castAdd N.count x.1, piecePt (sumPiece_left M N x.1) x.2⟩

/-- The points of the second model in the union. -/
private def rightPoint (x : Σ a, (N.sheet a).carrier) : SumPoint M N :=
  ⟨Fin.natAdd M.count x.1, piecePt (sumPiece_right M N x.1) x.2⟩

private theorem injective_leftPoint : Injective (leftPoint M N) := by
  rintro ⟨a, x⟩ ⟨a', x'⟩ h
  obtain ⟨ha, hx⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Fin.castAdd_injective _ _ ha
  exact congrArg _ ((bijective_piecePt (sumPiece_left M N a)).1 (eq_of_heq hx))

private theorem injective_rightPoint : Injective (rightPoint M N) := by
  rintro ⟨a, x⟩ ⟨a', x'⟩ h
  obtain ⟨ha, hx⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Fin.natAdd_injective _ _ ha
  exact congrArg _ ((bijective_piecePt (sumPiece_right M N a)).1 (eq_of_heq hx))

private theorem leftPoint_ne_rightPoint (x y) : leftPoint M N x ≠ rightPoint M N y := fun h => by
  have := congrArg (fun z : SumPoint M N => (z.1 : ℕ)) h
  simp only [leftPoint, rightPoint, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The circle of an end of the union: of the first or of the second model. -/
private def splitEnd : Fin (P.count + Q.count) ⊕ Fin (P'.count + Q'.count) →
    (Fin P.count ⊕ Fin P'.count) ⊕ (Fin Q.count ⊕ Fin Q'.count) :=
  Sum.elim
    (Fin.addCases (motive := fun _ => (Fin P.count ⊕ Fin P'.count) ⊕ (Fin Q.count ⊕ Fin Q'.count))
      (fun i => .inl (.inl i)) fun i => .inr (.inl i))
    (Fin.addCases (motive := fun _ => (Fin P.count ⊕ Fin P'.count) ⊕ (Fin Q.count ⊕ Fin Q'.count))
      (fun i => .inl (.inr i)) fun i => .inr (.inr i))

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem splitEnd_inl_left (i : Fin P.count) :
    splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q') (.inl (Fin.castAdd Q.count i)) =
      .inl (.inl i) := by
  simp [splitEnd]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem splitEnd_inl_right (i : Fin Q.count) :
    splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q') (.inl (Fin.natAdd P.count i)) =
      .inr (.inl i) := by
  simp [splitEnd]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem splitEnd_inr_left (i : Fin P'.count) :
    splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q') (.inr (Fin.castAdd Q'.count i)) =
      .inl (.inr i) := by
  simp [splitEnd]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem splitEnd_inr_right (i : Fin Q'.count) :
    splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q') (.inr (Fin.natAdd P'.count i)) =
      .inr (.inr i) := by
  simp [splitEnd]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem bijective_splitEnd :
    Bijective (splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q')) := by
  constructor
  · rintro (i | i) (j | j) h <;>
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp_all [splitEnd]
  · rintro ((i | i) | (i | i))
    · exact ⟨.inl (Fin.castAdd _ i), by simp [splitEnd]⟩
    · exact ⟨.inr (Fin.castAdd _ i), by simp [splitEnd]⟩
    · exact ⟨.inl (Fin.natAdd _ i), by simp [splitEnd]⟩
    · exact ⟨.inr (Fin.natAdd _ i), by simp [splitEnd]⟩

variable {M N}

/-- A rim and a port on a sheet of the union. -/
private abbrev EndData (M : WallModel k P P' V) (N : WallModel k Q Q' V') : Type :=
  Σ a : Fin (M.count + N.count),
    (EuclideanHalfSpace 1 × Circle → (sumPiece M N a).sheet.carrier) × (sumPiece M N a).sheet.Bdry

variable (M N)

/-- The rims and ports of the union. -/
private def endData : (Fin P.count ⊕ Fin P'.count) ⊕ (Fin Q.count ⊕ Fin Q'.count) → EndData M N :=
  Sum.elim
    (fun b => ⟨Fin.castAdd N.count (M.owner b), piecePt (sumPiece_left M N _) ∘ M.rim b,
      pieceBdry (sumPiece_left M N _) (M.port b)⟩)
    fun b => ⟨Fin.natAdd M.count (N.owner b), piecePt (sumPiece_right M N _) ∘ N.rim b,
      pieceBdry (sumPiece_right M N _) (N.port b)⟩

/-- **The union of two models.** -/
def modelSum : WallModel k (S := S.sum T) (S' := S'.sum T') (circleModelSum P Q)
    (circleModelSum P' Q') (V.sum V') where
  count := M.count + N.count
  algebra a := (sumPiece M N a).algebra
  sheet a := (sumPiece M N a).sheet
  isWallSheet a := (sumPiece M N a).isWallSheet
  connectedSpace a := (sumPiece M N a).connectedSpace
  band a := (sumPiece M N a).band
  isLocalDiffeomorph_band a := (sumPiece M N a).isLocalDiffeomorph_band
  preserves_band a := (sumPiece M N a).preserves_band
  injective_band := by
    have cover : ∀ z : SumPoint M N, (∃ x, leftPoint M N x = z) ∨ ∃ x, rightPoint M N x = z := by
      rintro ⟨a, x⟩
      induction a using Fin.addCases with
      | left a =>
        obtain ⟨y, rfl⟩ := (bijective_piecePt (sumPiece_left M N a)).2 x
        exact .inl ⟨⟨a, y⟩, rfl⟩
      | right a =>
        obtain ⟨y, rfl⟩ := (bijective_piecePt (sumPiece_right M N a)).2 x
        exact .inr ⟨⟨a, y⟩, rfl⟩
    have hl : ∀ (x : Σ a, (M.sheet a).carrier) (t : ℝ),
        (sumPiece M N (leftPoint M N x).1).band ((leftPoint M N x).2, t) =
          Sum.inl (M.band x.1 (x.2, t)) := fun x t => band_piecePt (sumPiece_left M N x.1) x.2 t
    have hr : ∀ (x : Σ a, (N.sheet a).carrier) (t : ℝ),
        (sumPiece M N (rightPoint M N x).1).band ((rightPoint M N x).2, t) =
          Sum.inr (N.band x.1 (x.2, t)) := fun x t => band_piecePt (sumPiece_right M N x.1) x.2 t
    have key : ∀ (z z' : SumPoint M N) (t t' : ℝ),
        (sumPiece M N z.1).band (z.2, t) = (sumPiece M N z'.1).band (z'.2, t') →
          z = z' ∧ t = t' := by
      intro z z' t t' h
      rcases cover z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases cover z' with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [hl, hl] at h
        have e := M.injective_band (a₁ := ⟨x.1, (x.2, t)⟩) (a₂ := ⟨y.1, (y.2, t')⟩)
          (Sum.inl_injective h)
        exact ⟨congrArg (leftPoint M N)
          (congrArg (fun w : Σ a, (M.sheet a).carrier × ℝ =>
            (⟨w.1, w.2.1⟩ : Σ a, (M.sheet a).carrier)) e),
          congrArg (fun w : Σ a, (M.sheet a).carrier × ℝ => w.2.2) e⟩
      · rw [hl, hr] at h
        exact (Sum.inl_ne_inr h).elim
      · rw [hr, hl] at h
        exact (Sum.inr_ne_inl h).elim
      · rw [hr, hr] at h
        have e := N.injective_band (a₁ := ⟨x.1, (x.2, t)⟩) (a₂ := ⟨y.1, (y.2, t')⟩)
          (Sum.inr_injective h)
        exact ⟨congrArg (rightPoint M N)
          (congrArg (fun w : Σ a, (N.sheet a).carrier × ℝ =>
            (⟨w.1, w.2.1⟩ : Σ a, (N.sheet a).carrier)) e),
          congrArg (fun w : Σ a, (N.sheet a).carrier × ℝ => w.2.2) e⟩
    rintro ⟨a, x, t⟩ ⟨a', x', t'⟩ h
    obtain ⟨hz, rfl⟩ := key ⟨a, x⟩ ⟨a', x'⟩ t t' h
    cases hz
    rfl
  owner b := (endData M N (splitEnd b)).1
  algebra_owner b := by
    rcases b with i | i <;> induction i using Fin.addCases <;>
      simp only [splitEnd, endData, circleModelSum, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
        Fin.addCases_right, sumPiece_left, sumPiece_right] <;>
      first | exact M.algebra_owner _ | exact N.algebra_owner _
  rim b := (endData M N (splitEnd b)).2.1
  isLocalDiffeomorph_rim b := by
    rcases splitEnd b with b | b
    · exact isLocalDiffeomorph_piecePt (sumPiece_left M N _) (M.isLocalDiffeomorph_rim b)
    · exact isLocalDiffeomorph_piecePt (sumPiece_right M N _) (N.isLocalDiffeomorph_rim b)
  injective_rim := by
    rintro ⟨b, q⟩ ⟨b', q'⟩ h
    have key : ∀ c c', (⟨(endData M N c).1, (endData M N c).2.1 q⟩ : SumPoint M N) =
        ⟨(endData M N c').1, (endData M N c').2.1 q'⟩ → c = c' ∧ q = q' := by
      rintro (c | c) (c' | c') h
      · have e := M.injective_rim (a₁ := ⟨c, q⟩) (a₂ := ⟨c', q'⟩) (injective_leftPoint M N
          (a₁ := ⟨_, M.rim c q⟩) (a₂ := ⟨_, M.rim c' q'⟩) h)
        cases e
        exact ⟨rfl, rfl⟩
      · exact (leftPoint_ne_rightPoint M N ⟨_, M.rim c q⟩ ⟨_, N.rim c' q'⟩ h).elim
      · exact (leftPoint_ne_rightPoint M N ⟨_, M.rim c' q'⟩ ⟨_, N.rim c q⟩ h.symm).elim
      · have e := N.injective_rim (a₁ := ⟨c, q⟩) (a₂ := ⟨c', q'⟩) (injective_rightPoint M N
          (a₁ := ⟨_, N.rim c q⟩) (a₂ := ⟨_, N.rim c' q'⟩) h)
        cases e
        exact ⟨rfl, rfl⟩
    obtain ⟨hb, rfl⟩ := key _ _ h
    obtain rfl := bijective_splitEnd.1 hb
    rfl
  boundary_eq a x hx := by
    induction a using Fin.addCases with
    | left a =>
      obtain ⟨y, rfl⟩ := (bijective_piecePt (sumPiece_left M N a)).2 x
      obtain ⟨b, z, h⟩ := M.boundary_eq a y ((mem_boundary_piecePt _ y).1 hx)
      obtain ⟨b', hb'⟩ := (bijective_splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q')).2 (Sum.inl b)
      exact ⟨b', z, by rw [hb']; exact congrArg (leftPoint M N) h⟩
    | right a =>
      obtain ⟨y, rfl⟩ := (bijective_piecePt (sumPiece_right M N a)).2 x
      obtain ⟨b, z, h⟩ := N.boundary_eq a y ((mem_boundary_piecePt _ y).1 hx)
      obtain ⟨b', hb'⟩ := (bijective_splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q')).2 (Sum.inr b)
      exact ⟨b', z, by rw [hb']; exact congrArg (rightPoint M N) h⟩
  port b := (endData M N (splitEnd b)).2.2
  bdryPt_port b := by
    rcases splitEnd b with b | b
    · exact (bdryPt_pieceBdry (sumPiece_left M N _) _).trans
        (congrArg (piecePt (sumPiece_left M N _)) (M.bdryPt_port b))
    · exact (bdryPt_pieceBdry (sumPiece_right M N _) _).trans
        (congrArg (piecePt (sumPiece_right M N _)) (N.bdryPt_port b))
  exists_port a i := by
    induction a using Fin.addCases with
    | left a =>
      obtain ⟨j, rfl⟩ := (bijective_pieceBdry (sumPiece_left M N a)).2 i
      obtain ⟨b, h⟩ := M.exists_port a j
      obtain ⟨b', hb'⟩ := (bijective_splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q')).2 (Sum.inl b)
      exact ⟨b', by rw [hb']; exact congrArg (fun w : Σ a, (M.sheet a).Bdry =>
        (⟨Fin.castAdd N.count w.1, pieceBdry (sumPiece_left M N w.1) w.2⟩ :
          Σ a, (sumPiece M N a).sheet.Bdry)) h⟩
    | right a =>
      obtain ⟨j, rfl⟩ := (bijective_pieceBdry (sumPiece_right M N a)).2 i
      obtain ⟨b, h⟩ := N.exists_port a j
      obtain ⟨b', hb'⟩ := (bijective_splitEnd (P := P) (P' := P') (Q := Q) (Q' := Q')).2 (Sum.inr b)
      exact ⟨b', by rw [hb']; exact congrArg (fun w : Σ a, (N.sheet a).Bdry =>
        (⟨Fin.natAdd M.count w.1, pieceBdry (sumPiece_right M N w.1) w.2⟩ :
          Σ a, (sumPiece M N a).sheet.Bdry)) h⟩
  exists_product := by
    obtain ⟨δ, hδ, h⟩ := M.exists_product
    obtain ⟨δ', hδ', h'⟩ := N.exists_product
    refine ⟨min δ δ', lt_min hδ hδ', fun u hu z r => ?_⟩
    have hM := h u (hu.trans_le (min_le_left _ _)) z r
    have hN := h' u (hu.trans_le (min_le_right _ _)) z r
    have hband : ∀ c, (sumPiece M N (endData M N c).1).band ((endData M N c).2.1 (u, z), r) =
        Sum.elim (fun d => (Sum.inl (M.band (M.owner d) (M.rim d (u, z), r)) :
            V.carrier ⊕ V'.carrier))
          (fun d => Sum.inr (N.band (N.owner d) (N.rim d (u, z), r))) c := by
      rintro (c | c)
      · exact band_piecePt (sumPiece_left M N _) _ r
      · exact band_piecePt (sumPiece_right M N _) _ r
    refine ⟨fun i => ?_, fun i => ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        refine (hband _).trans ?_
        erw [splitEnd_inl_left i]
        refine (congrArg Sum.inl (hM.1 i)).trans ?_
        exact (congrArg (fun y => (V.sum V').inCollar (u, y))
          (congrFun (sumAnnulus_left P Q i) (z, r))).symm
      | right i =>
        refine (hband _).trans ?_
        erw [splitEnd_inl_right i]
        refine (congrArg Sum.inr (hN.1 i)).trans ?_
        exact (congrArg (fun y => (V.sum V').inCollar (u, y))
          (congrFun (sumAnnulus_right P Q i) (z, r))).symm
    · induction i using Fin.addCases with
      | left i =>
        refine (hband _).trans ?_
        erw [splitEnd_inr_left i]
        refine (congrArg Sum.inl (hM.2 i)).trans ?_
        exact (congrArg (fun y => (V.sum V').outCollar (u, y))
          (congrFun (sumAnnulus_left P' Q' i) (z, r))).symm
      | right i =>
        refine (hband _).trans ?_
        erw [splitEnd_inr_right i]
        refine (congrArg Sum.inr (hN.2 i)).trans ?_
        exact (congrArg (fun y => (V.sum V').outCollar (u, y))
          (congrFun (sumAnnulus_right P' Q' i) (z, r))).symm

variable {M N}

variable (M N)

/-- A sheet of the first model is a sheet of the union, with its colour and bicollar. -/
theorem exists_modelSum_left (b : Fin M.count) :
    ∃ (a : Fin (modelSum M N).count) (ψ : (M.sheet b).carrier → ((modelSum M N).sheet a).carrier),
      Bijective ψ ∧ (modelSum M N).algebra a = M.algebra b ∧
        ∀ x t, (modelSum M N).band a (ψ x, t) = Sum.inl (M.band b (x, t)) :=
  ⟨Fin.castAdd N.count b, piecePt (sumPiece_left M N b), bijective_piecePt _,
    congrArg SheetPiece.algebra (sumPiece_left M N b),
    fun x t => band_piecePt (sumPiece_left M N b) x t⟩

/-- A sheet of the second model is a sheet of the union, with its colour and bicollar. -/
theorem exists_modelSum_right (b : Fin N.count) :
    ∃ (a : Fin (modelSum M N).count) (ψ : (N.sheet b).carrier → ((modelSum M N).sheet a).carrier),
      Bijective ψ ∧ (modelSum M N).algebra a = N.algebra b ∧
        ∀ x t, (modelSum M N).band a (ψ x, t) = Sum.inr (N.band b (x, t)) :=
  ⟨Fin.natAdd M.count b, piecePt (sumPiece_right M N b), bijective_piecePt _,
    congrArg SheetPiece.algebra (sumPiece_right M N b),
    fun x t => band_piecePt (sumPiece_right M N b) x t⟩

/-- Every sheet of the union is one of the first or of the second model. -/
theorem modelSum_sheet_cases (a : Fin (modelSum M N).count) :
    (∃ (b : Fin M.count) (ψ : (M.sheet b).carrier → ((modelSum M N).sheet a).carrier),
      Bijective ψ ∧ (modelSum M N).algebra a = M.algebra b ∧
        ∀ x t, (modelSum M N).band a (ψ x, t) = Sum.inl (M.band b (x, t))) ∨
    ∃ (b : Fin N.count) (ψ : (N.sheet b).carrier → ((modelSum M N).sheet a).carrier),
      Bijective ψ ∧ (modelSum M N).algebra a = N.algebra b ∧
        ∀ x t, (modelSum M N).band a (ψ x, t) = Sum.inr (N.band b (x, t)) := by
  change Fin (M.count + N.count) at a
  induction a using Fin.addCases with
  | left b =>
    exact .inl ⟨b, piecePt (sumPiece_left M N b), bijective_piecePt _,
      congrArg SheetPiece.algebra (sumPiece_left M N b),
      fun x t => band_piecePt (sumPiece_left M N b) x t⟩
  | right b =>
    exact .inr ⟨b, piecePt (sumPiece_right M N b), bijective_piecePt _,
      congrArg SheetPiece.algebra (sumPiece_right M N b),
      fun x t => band_piecePt (sumPiece_right M N b) x t⟩

variable {M N}

/-- A placed figure followed by a map which keeps the differentials. -/
private theorem map_placedFigure_comp {Pm Qm Pm' Qm' : ClosedOrientedManifold 2}
    {W : BordismB Pm Qm} {W' : BordismB Pm' Qm'} {A : C} [FrobeniusObj A]
    {X : FRS.WorldSheet k A} (j : W.carrier → W'.carrier) (B : X.carrier × ℝ → W.carrier)
    (hj : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (hB : ∀ x, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) B x) (h : X.carrier → ℝ)
    (Nw : FRS.Network X) :
    BordismFigure.map j (placedFigure B h Nw) = placedFigure (j ∘ B) h Nw := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' Nw.strandFigure h) = _ '' Nw.strandFigure h
    rw [image_image]
    refine image_congr fun z _ => ?_
    have key : ∀ (y : W'.carrier) (a a' b b' : EuclideanSpace ℝ (Fin (2 + 1))) (c : C), a = a' →
        b = b' → (⟨y, a, b, c⟩ : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × C) = ⟨y, a', b', c⟩ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact key _ _ _ _ _ _ (mfderiv_comp_apply z.1 (hj _) (hB _) z.2.1).symm
      (mfderiv_comp_apply z.1 (hj _) (hB _) z.2.2.1).symm
  · show _ '' (_ '' Nw.couponFigure) = _ '' Nw.couponFigure
    rw [image_image]
    rfl

/-- **The union of two pictures** is a picture of the union, and its map is the tensor product of
theirs. -/
theorem exists_isPicture_sum {D : k} (Z : RTTheory k θ D)
    {G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V} (hG : M.IsPicture G)
    {G' : CobordismGraph (S := Q.marked true) (S' := Q'.marked false) V'} (hG' : N.IsPicture G') :
    ∃ G'' : CobordismGraph (S := (circleModelSum P Q).marked true)
        (S' := (circleModelSum P' Q').marked false) (V.sum V'),
      (modelSum M N).IsPicture G'' ∧ ∀ n n' : ℤ,
        (Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G, n⟩ ⊗ₘ
            Z.map (S := Q.marked true) (T := Q'.marked false) ⟨V', G', n'⟩) ≫ (Z.μ _ _).hom ≫
          eqToHom (congrArg Z.obj (marked_circleModelSum P' Q' false).symm) =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (marked_circleModelSum P Q true).symm) ≫
          Z.map (S := (circleModelSum P Q).marked true) (T := (circleModelSum P' Q').marked false)
            ⟨V.sum V', G'', n + n'⟩ := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  obtain ⟨G'', hfig'', hmap⟩ := exists_graph_eqToHom Z.map (X := V.sum V')
    (X₁ := V.sum V') (marked_circleModelSum P Q true) (marked_circleModelSum P' Q' false)
    HEq.rfl (G.juxtapose G' hδ)
  refine ⟨G'', ?_, fun n n' => ?_⟩
  · obtain ⟨DM, NM, hNM, hfM⟩ := hG
    obtain ⟨DN, NN, hNN, hfN⟩ := hG'
    let target : Fin (M.count + N.count) → BordismFigure C (V.sum V').carrier :=
      Fin.addCases (motive := fun _ => BordismFigure C (V.sum V').carrier)
        (fun a => BordismFigure.map (Sum.inl : V.carrier → _)
          (placedFigure (M.band a) (DM a).height (NM a)))
        (fun a => BordismFigure.map (Sum.inr : V'.carrier → _)
          (placedFigure (N.band a) (DN a).height (NN a)))
    have hinl : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inl : V.carrier → V.carrier ⊕ V'.carrier) x := fun x =>
      (ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)
    have hinr : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : V'.carrier → V.carrier ⊕ V'.carrier) x := fun x =>
      (ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)
    have hall : ∀ a, ∃ (D' : FRS.Double (sumPiece M N a).sheet)
        (N' : FRS.Network (sumPiece M N a).sheet), (N'.IsFRS D' ∧ ∃ F, FRS.IsCarried D' N' F) ∧
          placedFigure (sumPiece M N a).band D'.height N' = target a := by
      intro a
      induction a using Fin.addCases with
      | left a =>
        rw [sumPiece_left, show target (Fin.castAdd N.count a) = _ from Fin.addCases_left a]
        exact ⟨DM a, NM a, hNM a, (map_placedFigure_comp (W := V) (W' := V.sum V') _ _ hinl
          (fun x => (M.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp)) _ _).symm⟩
      | right a =>
        rw [sumPiece_right, show target (Fin.natAdd M.count a) = _ from Fin.addCases_right a]
        exact ⟨DN a, NN a, hNN a, (map_placedFigure_comp (W := V') (W' := V.sum V') _ _ hinr
          (fun x => (N.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp)) _ _).symm⟩
    choose D' N' hN' hfig using hall
    refine ⟨D', N', hN', (eq_of_heq hfig'').trans ?_⟩
    have hsup : (⨆ a, target a) = BordismFigure.map (Sum.inl : V.carrier → _) G.figure ⊔
        BordismFigure.map (Sum.inr : V'.carrier → _) G'.figure := by
      rw [← finSumFinEquiv.iSup_comp, iSup_sum, hfM, hfN]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, target, Fin.addCases_left,
        Fin.addCases_right]
      refine congrArg₂ _ ?_ ?_ <;> refine Prod.ext ?_ ?_ <;>
        simp only [BordismFigure.map, Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion,
          image_iUnion] <;>
        rfl
    refine Eq.trans ?_ (iSup_congr hfig).symm
    rw [hsup]
    exact Prod.ext (G.figure_juxtapose_fst G' hδ) (G.figure_juxtapose_snd G' hδ)
  · rw [hmap]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    let X : DecoratedCobordism ((P.marked true).sum (Q.marked true))
        ((P'.marked false).sum (Q'.marked false)) := ⟨V.sum V', G.juxtapose G' hδ, n + n'⟩
    have hu : DecoratedCobordism.IsDisjointUnion
        (S₁ := P.marked true) (S₁' := P'.marked false) (S₂ := Q.marked true)
        (S₂' := Q'.marked false) ⟨V, G, n⟩ ⟨V', G', n'⟩ X :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, G.figure_juxtapose_fst G' hδ,
        G.figure_juxtapose_snd G' hδ, rfl⟩
    exact (reassoc_of% (Z.isGraphTQFT.1.μ_natural _ _ X hu)) _

end FieldTheoryResults.RTDefect

end
