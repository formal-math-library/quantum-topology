import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerDeformation
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedMembers
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Sides

/-!
# Sheared caps on the corner

A cap-like family, its time before the last sheared by half of its first position, is a bordism
over each face of the corner with the intervals of the round cap: over the middle of the row a
face with the label lies over the upper interval of the last time, where the small first position
is independent of that time.  Families natural in the stage give a path of caps on the corner,
without critical points over its boundary where the only one has height minus one.

## Main definitions

* `CobordismGeneral.Values.cornerCutGrid`: the intervals of the round cap.
* `CobordismGeneral.Values.shearedFamily`, `shearedPath`: the caps on the corner.
* `CobordismGeneral.Values.shearedCapPath`, `shearedHemispherePath`: of the moving cap and of the
  hemisphere with its path of values.

## Main results

* `CobordismGeneral.Values.isRegular_shearedFamily`: **no critical points over the boundary.**
* `CobordismGeneral.Values.shearedCapBoundary_ι`: the boundary of the sheared cap.
* `CobordismGeneral.Values.value_shearedHemisphere_mem_offAxis`: the values over the boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index part vertexMap pairIndex)
open CobordismLow.Opens (fieldBord fieldBord_map_apply value)
open CobordismLow.Slices (IsRegular)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Slices (slicedType)
open Matrix
open CobordismGeneral.Generation (cubePairIndex cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le lastFace lastFace_snd
  exists_lastVertices exists_side_of_mem_cubeEnds)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j l l' : ℕ}

/-- The intervals of the round cap on the index of a pair times the cube. -/
def cornerCutGrid (j l : ℕ) : IntervalGrid (fun r ↦ (cubePairIndex j r).len) l :=
  (cubeSqueezeGrid roundGrid (ContinuousMap.id I) j).grid (ContinuousMap.const _ 1)

/-- The intervals of the cube. -/
theorem cornerCutGrid_cube {i : Fin (j + 2)} (hi : (i : ℕ) < j) (x) (s : TopologicalSimplex l) :
    (cornerCutGrid j l i).lo x s = -2 ∧ (cornerCutGrid j l i).hi x s = -1 ∨
      (cornerCutGrid j l i).lo x s = 1 ∧ (cornerCutGrid j l i).hi x s = 2 := by
  obtain ⟨h₁, h₂⟩ := prefixGrid_side roundGrid j i hi x (1 : I)
  have e₁ : (cornerCutGrid j l i).lo x s =
      ((![-9, 8] : Fin 2 → ℝ) (sideVertex x) + 1 / 2) * (3 / 17) - 1 / 2 := by
    change (if (i : ℕ) < j then _ else _) = _
    rw [if_pos hi]
    simp only [ContinuousMap.const_apply, h₁]
    norm_num [squeezeFactor]
  have e₂ : (cornerCutGrid j l i).hi x s =
      ((![-8, 9] : Fin 2 → ℝ) (sideVertex x) - 1 / 2) * (3 / 17) + 1 / 2 := by
    change (if (i : ℕ) < j then _ else _) = _
    rw [if_pos hi]
    simp only [ContinuousMap.const_apply, h₂]
    norm_num [squeezeFactor]
  rw [e₁, e₂]
  generalize sideVertex x = v
  fin_cases v <;> norm_num

/-- A vertex of the cube at each end. -/
theorem cornerCutGrid_outer {i : Fin (j + 2)} (hi : (i : ℕ) < j) (x) (s : TopologicalSimplex l) :
    -2 ≤ (cornerCutGrid j l i).lo x s ∧ (cornerCutGrid j l i).hi x s ≤ 2 ∧
      (0 : ℝ) ∉ Icc ((cornerCutGrid j l i).lo x s) ((cornerCutGrid j l i).hi x s) := by
  rcases cornerCutGrid_cube hi x s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> norm_num

variable {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)

/-- The intervals of a face of the corner. -/
abbrev cutFaceGrid (a : SimplexCategory) : IntervalGrid (fun i ↦ (d.2.unop i).len) a.len :=
  (cornerCutGrid j a.len).reindex (fun i ↦ vertexMap z i) (𝟙 a)

variable {z}

/-- **The intervals of a face of the corner in the last two directions**: the three last of the
row, over the middle one only the upper of the last time if the label is there. -/
theorem exists_cornerVertices (hz : Local.face z ∈ cubeCorner j) :
    ∃ (φ₀ : Fin ((d.2.unop (cutDir j)).len + 1) → Fin 4)
      (φ₁ : Fin ((d.2.unop (Fin.last (j + 1))).len + 1) → Fin 3),
      (∀ x, φ₀ x = 1 ∨ φ₀ x = 2 ∨ φ₀ x = 3) ∧ (∀ y, φ₁ y = 0 ∨ φ₁ y = 1) ∧
      (∀ x, φ₀ x ∈ (lastFace j (Local.face z)).1 0) ∧
      (∀ y, φ₁ y ∈ (lastFace j (Local.face z)).1 1) ∧
      ((0 : Fin 1) ∈ (Local.face z).2 → ∀ x, φ₀ x = 2 → ∀ y, φ₁ y = 1) ∧
      (∀ (a : SimplexCategory) (x) (s : TopologicalSimplex a.len),
        (cutFaceGrid z a (cutDir j)).lo x s = ![-4, -2, -(1 / 8), 1] (φ₀ x) ∧
        (cutFaceGrid z a (cutDir j)).hi x s = ![-3, -1, 1 / 8, 2] (φ₀ x)) ∧
      ∀ (a : SimplexCategory) (y) (s : TopologicalSimplex a.len),
        (cutFaceGrid z a (Fin.last (j + 1))).lo y s = ![-3, -(1 / 2), 2] (φ₁ y) ∧
        (cutFaceGrid z a (Fin.last (j + 1))).hi y s = ![-2, 1 / 2, 3] (φ₁ y) := by
  obtain ⟨ψ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) roundGrid j (Fin.last j).castSucc 0 rfl
  obtain ⟨ψ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) roundGrid j (Fin.last (j + 1)) 1 rfl
  obtain ⟨⟨hsub, hsub'⟩, hno⟩ := (hz : lastFace j (Local.face z) ∈ Local.pairCorner)
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨fun x ↦ ψ₀ (vertexMap z (cutDir j) x),
    fun y ↦ ψ₁ (vertexMap z (Fin.last (j + 1)) y),
    fun x ↦ (by decide : ∀ a ∈ ({1, 2, 3} : Finset (Fin 4)), a = 1 ∨ a = 2 ∨ a = 3) _
      (hsub (g₀ _ _ (hmem (cutDir j) x))),
    fun y ↦ (by decide : ∀ a ∈ ({0, 1} : Finset (Fin 3)), a = 0 ∨ a = 1) _
      (hsub' (g₁ _ _ (hmem (Fin.last (j + 1)) y))),
    fun x ↦ g₀ _ _ (hmem (cutDir j) x), fun y ↦ g₁ _ _ (hmem (Fin.last (j + 1)) y),
    fun hl x hx y ↦ ?_, fun a x s ↦ ?_, fun a y s ↦ ?_⟩
  · rcases (by decide : ∀ a ∈ ({0, 1} : Finset (Fin 3)), a = 0 ∨ a = 1) _
      (hsub' (g₁ _ _ (hmem (Fin.last (j + 1)) y))) with e | e
    · exact absurd ⟨(lastFace_snd j _).symm ▸ hl,
        Finset.singleton_subset_iff.2 (hx ▸ g₀ _ _ (hmem (cutDir j) x)),
        Finset.singleton_subset_iff.2 (e ▸ g₁ _ _ (hmem _ y))⟩ hno
    · exact e
  · obtain ⟨e₁, e₂⟩ := cubeSqueezeGrid_of_le (E := roundGrid) (c := ContinuousMap.id I)
      (show j ≤ ((cutDir j : Fin (j + 2)) : ℕ) from le_rfl) (vertexMap z (cutDir j) x)
    obtain ⟨f₁, f₂⟩ := h₀ (vertexMap z (cutDir j) x)
    change (cubeSqueezeGrid _ _ j).lo _ _ (1 : I) = _ ∧ (cubeSqueezeGrid _ _ j).hi _ _ (1 : I) = _
    rw [e₁, e₂, f₁, f₂]
    change roundLo ((1 : I) : ℝ) 0 _ = _ ∧ roundHi ((1 : I) : ℝ) 0 _ = _
    generalize ψ₀ (vertexMap z (cutDir j) x) = v
    change Fin 4 at v
    fin_cases v <;> norm_num [roundLo, roundHi]
  · obtain ⟨e₁, e₂⟩ := cubeSqueezeGrid_of_le (E := roundGrid) (c := ContinuousMap.id I)
      (show j ≤ ((Fin.last (j + 1) : Fin (j + 2)) : ℕ) from Nat.le_succ j)
      (vertexMap z (Fin.last (j + 1)) y)
    obtain ⟨f₁, f₂⟩ := h₁ (vertexMap z (Fin.last (j + 1)) y)
    change (cubeSqueezeGrid _ _ j).lo _ _ (1 : I) = _ ∧ (cubeSqueezeGrid _ _ j).hi _ _ (1 : I) = _
    rw [e₁, e₂, f₁, f₂]
    change roundLo ((1 : I) : ℝ) 1 _ = _ ∧ roundHi ((1 : I) : ℝ) 1 _ = _
    generalize ψ₁ (vertexMap z (Fin.last (j + 1)) y) = v
    change Fin 3 at v
    fin_cases v <;> norm_num [roundLo, roundHi]

/-- A point of a family with a new label has the label. -/
theorem mem_face_of_colour {k : Fin (j + 2) → ℕ} (τ : BordismFamily (j + 2) 1 k l)
    {p : Point (j + 2) l}
    (hp : p ∈ ⋃ β, ⋃ (γ) (_ : (Bridge.toCanonGamma.map z.1).toFun γ = some β), τ.part γ) :
    (0 : Fin 1) ∈ (Local.face z).2 := by
  simp only [mem_iUnion] at hp
  obtain ⟨β, γ, hγ, -⟩ := hp
  by_contra h
  exact Option.some_ne_none β (hγ.symm.trans (toFun_eq_none_of_notMem h γ))

variable {a b : SimplexCategory} {τ : BordismFamily (j + 2) 1 (boxLen (j + 1)) a.len}

/-- A point of a cap-like family with the label of a face is one of the family, with the label. -/
theorem IsCapLike.of_mem_colour {p : Point (j + 2) a.len}
    (hp : p ∈ (τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).total) :
    p ∈ τ.total ∧ (0 : Fin 1) ∈ (Local.face z).2 := by
  obtain ⟨β, -, γ, hγ, hp'⟩ := mem_iUnion.1 hp
  have hp'' : p ∈ τ.part γ := by simpa using hp'
  exact ⟨mem_iUnion.2 ⟨γ, hp''⟩, mem_face_of_colour τ (mem_iUnion.2 ⟨β,
    mem_iUnion.2 ⟨γ, mem_iUnion.2 ⟨hγ, hp''⟩⟩⟩)⟩

/-- Over the middle of the band the sheared tangent space surjects onto the last two times. -/
theorem IsCapLike.surjectsOnto_band (h : IsCapLike τ) {p : Point (j + 1 + 1) a.len}
    (hp' : p ∈ τ.total) (hlev : -(1 / 2) ≤ p.1.2 (Fin.last (j + 1))) (hx : |p.1.1 0| ≤ 1 / 4) :
    SurjectsOntoTimesFrom
      (Submodule.map (liftTime (cutDir j) (halfShear a.len p.2)).toLinearMap
        (verticalTangent τ.total p)) (cutDir j) := by
  intro w
  obtain ⟨e, he, w₁, w₂, w₃⟩ := h.band p hp' hlev hx (2 * w (cutDir j))
    (w (Fin.last (j + 1)))
  refine ⟨_, Submodule.mem_map_of_mem he, fun i' hi' ↦ ?_⟩
  change (liftTime (cutDir j) _ e).2 i' = _
  induction i' using Fin.lastCases with
  | last => rw [liftTime_snd_of_ne _ _ _ cutDir_ne_levelDir.symm, w₃]
  | cast i' =>
    obtain rfl : i' = Fin.last j := le_antisymm (Fin.le_last _) hi'
    rw [liftTime_snd_self, w₂, w₁]
    change 0 + (1 / 2 : ℝ) * _ = _
    ring

/-- On the two lower strips of the last time a cap-like family is submersive. -/
theorem IsCapLike.surjectsOnto_last (h : IsCapLike τ) {p : Point (j + 1 + 1) a.len}
    (hp' : p ∈ τ.total)
    (hr : p.1.2 (Fin.last (j + 1)) ∈ Icc (-3) (-2) ∨
      p.1.2 (Fin.last (j + 1)) ∈ Icc (-(1 / 2)) (1 / 2)) :
    SurjectsOntoTimesFrom (verticalTangent τ.total p) (Fin.last (j + 1)) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp'
  rw [show verticalTangent τ.total p = verticalTangent (τ.part β) p by
    simpa using ((τ.isOpenPullback_part β).verticalTangent_eq hβ).symm]
  rcases hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine (τ.isBordismFamily β).submersive p hβ _ (0 : Fin 2) ?_
    rw [h.lo_eq, h.hi_eq]
    norm_num [capLo]
    constructor <;> linarith
  · refine (τ.isBordismFamily β).submersive p hβ _ (1 : Fin 2) ?_
    rw [h.lo_eq, h.hi_eq]
    norm_num [capLo]
    constructor <;> linarith

/-- **A cap-like family may be sheared over each face of the corner.** -/
theorem IsCapLike.isLiftable_corner (h : IsCapLike τ) (hz : Local.face z ∈ cubeCorner j) :
    IsLiftable (cutDir j)
      (τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a))
      (cutFaceGrid z a) (halfShear a.len) where
  time_eq_zero p hp := h.time_eq_zero p (IsCapLike.of_mem_colour hp).1 _
  update_mem_box q hq i := by
    obtain ⟨φ₀, φ₁, hφ₀, hφ₁, -, -, -, e₀, e₁⟩ := exists_cornerVertices hz
    change Function.update q.1 (cutDir j) 0 i ∈
      Ioo ((τ.intervals i).lo 0 _) ((τ.intervals i).hi (Fin.last _) _)
    obtain ⟨hq₁, hq₂⟩ := hq i
    rw [h.lo_eq, h.hi_eq]
    induction i using Fin.lastCases with
    | last =>
      rw [Function.update_of_ne cutDir_ne_levelDir.symm]
      rw [(e₁ _ _ _).1] at hq₁
      rw [(e₁ _ _ _).2] at hq₂
      norm_num [capLo]
      constructor
      · rcases hφ₁ 0 with e | e <;> rw [e] at hq₁ <;> norm_num [Matrix.cons_val] at hq₁ <;> linarith
      · rcases hφ₁ (Fin.last _) with e | e <;> rw [e] at hq₂ <;>
          norm_num [Matrix.cons_val] at hq₂ <;> linarith
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Function.update_self]
        exact (capLo_gap (Fin.last j) (by simp)).1
      | cast i =>
        rw [Function.update_of_ne (by simp [Fin.ext_iff, i.isLt.ne])]
        have hi : ((i.castSucc.castSucc : Fin (j + 2)) : ℕ) < j := i.isLt
        have a₁ := (cornerCutGrid_outer hi (vertexMap z _ 0) q.2).1.trans_lt hq₁
        have a₂ := hq₂.trans_le (cornerCutGrid_outer hi (vertexMap z _ (Fin.last _)) q.2).2.1
        simp [capLo]
        constructor <;> linarith
  submersive p hp hbox i v hv := by
    obtain ⟨hp', hl⟩ := IsCapLike.of_mem_colour hp
    obtain ⟨φ₀, φ₁, hφ₀, hφ₁, -, -, hmid, e₀, e₁⟩ := exists_cornerVertices hz
    rw [show verticalTangent
        (τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).total p =
        verticalTangent τ.total p by
      simpa using (τ.isOpenPullback_reindex _ (fun _ ↦ OrderHom.id) (𝟙 a)).verticalTangent_eq hp]
    change (liftTime (cutDir j) _ p.1).2 i ∈ _ at hv
    rcases lt_trichotomy i (cutDir j) with hi | rfl | hi
    · exfalso
      rw [liftTime_snd_of_ne _ _ _ hi.ne] at hv
      obtain ⟨i', rfl⟩ : ∃ i' : Fin j, i = i'.castSucc.castSucc := ⟨⟨i, hi⟩, rfl⟩
      rw [h.time_eq_zero p hp' _] at hv
      exact (cornerCutGrid_outer hi (vertexMap z _ v) p.2).2.2 hv
    · rw [liftTime_snd_self, h.time_eq_zero p hp' _] at hv
      obtain ⟨b₁, b₂⟩ := _root_.abs_lt.1 (h.abs_lt p hp')
      obtain ⟨h₁, h₂⟩ := hv
      rw [(e₀ _ _ _).1] at h₁
      rw [(e₀ _ _ _).2] at h₂
      change _ ≤ 0 + (1 / 2 : ℝ) * p.1.1 0 at h₁
      change 0 + (1 / 2 : ℝ) * p.1.1 0 ≤ _ at h₂
      have hv2 : φ₀ v = 2 := by
        rcases hφ₀ v with e | e | e <;> rw [e] at h₁ h₂
        · change 0 + 1 / 2 * p.1.1 0 ≤ -1 at h₂
          linarith
        · exact e
        · change (1 : ℝ) ≤ 0 + 1 / 2 * p.1.1 0 at h₁
          linarith
      rw [hv2] at h₁ h₂
      change -(1 / 8 : ℝ) ≤ _ at h₁
      change _ ≤ (1 / 8 : ℝ) at h₂
      have hx : |p.1.1 0| ≤ 1 / 4 := by
        rw [abs_le]
        constructor <;> linarith
      have hlev : -(1 / 2) ≤ p.1.2 (Fin.last (j + 1)) := by
        have hb := (hbox (Fin.last (j + 1))).1
        change _ < (liftTime (cutDir j) _ p.1).2 (Fin.last (j + 1)) at hb
        rw [(e₁ _ _ _).1, hmid hl v hv2 0, liftTime_snd_of_ne _ _ _ cutDir_ne_levelDir.symm] at hb
        norm_num [Matrix.cons_val] at hb ⊢
        exact hb.le
      exact h.surjectsOnto_band hp' hlev hx
    · obtain rfl : i = Fin.last (j + 1) :=
        le_antisymm (Fin.le_last i) (show j + 1 ≤ (i : ℕ) from hi)
      refine surjectsOntoTimesFrom_map_liftTime hi (h.surjectsOnto_last hp' ?_) _
      rw [liftTime_snd_of_ne _ _ _ cutDir_ne_levelDir.symm] at hv
      obtain ⟨h₁, h₂⟩ := hv
      rw [(e₁ _ _ _).1] at h₁
      rw [(e₁ _ _ _).2] at h₂
      rcases hφ₁ v with e | e <;> rw [e] at h₁ h₂ <;> norm_num [Matrix.cons_val] at h₁ h₂
      exacts [Or.inl ⟨h₁, h₂⟩, Or.inr ⟨by linarith, by linarith⟩]

variable {D : FieldType (j + 2)}

variable (z) in
/-- **The sheared cap over a face of the corner.** -/
def shearedFamily (hz : Local.face z ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family) :
    StructuredFamily (fieldStructure D) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) a :=
  liftStructured (τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a))
    (IsCapLike.isLiftable_corner h hz)

/-- **Faces of sheared caps are sheared caps of the reindexed families.** -/
theorem shearedFamily_reindex {d' : Index (j + 2)} (u : d ⟶ d') (hz : Local.face z ∈ cubeCorner j)
    (hz' : Local.face (z ≫ u) ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family)
    (f : b ⟶ a) (h' : IsCapLike (τ.reindex some (fun _ ↦ OrderHom.id) f).family) :
    (shearedFamily z hz τ h).reindex (Bridge.toCanonGamma.map u.1).toFun
        (fun i ↦ (u.2.unop i).toOrderHom) f =
      shearedFamily (z ≫ u) hz' (τ.reindex some (fun _ ↦ OrderHom.id) f) h' := by
  have e : (τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).reindex
      (Bridge.toCanonGamma.map u.1).toFun (fun _ ↦ OrderHom.id) f =
      (τ.reindex some (fun _ ↦ OrderHom.id) f).reindex (Bridge.toCanonGamma.map (z ≫ u).1).toFun
        (fun _ ↦ OrderHom.id) (𝟙 b) := by
    refine (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).symm)
    simp only [Category.comp_id, Category.id_comp]
    congr 1
    funext γ
    change _ = (Bridge.toCanonGamma.map (z.1 ≫ u.1)).toFun γ
    rw [Functor.map_comp]
    rfl
  have hJ : (cutFaceGrid z a).reindex (fun i ↦ (u.2.unop i).toOrderHom) f =
      cutFaceGrid (z ≫ u) b :=
    rfl
  have h'' : IsLiftable (cutDir j)
      ((τ.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).reindex
        (Bridge.toCanonGamma.map u.1).toFun (fun _ ↦ OrderHom.id) f).family
      ((cutFaceGrid z a).reindex (fun i ↦ (u.2.unop i).toOrderHom) f)
      ((halfShear a.len).comp (TopologicalSimplex.map f)) := by
    rw [e, hJ, halfShear_comp]
    exact IsCapLike.isLiftable_corner h' hz'
  exact (liftStructured_reindex _ _ _ _ _ f h'').trans
    (liftStructured_congr e hJ (halfShear_comp f) h'' _)

/-- Equal data give equal sheared caps. -/
theorem shearedFamily_congr {z' : Index.mk 1 (cubePairIndex j) ⟶ d}
    {τ' : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a}
    {τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a} (e : z = z') (e' : τ = τ')
    (hz : Local.face z ∈ cubeCorner j) (hz' : Local.face z' ∈ cubeCorner j)
    (h : IsCapLike τ.family) (h' : IsCapLike τ'.family) :
    shearedFamily z hz τ h = shearedFamily z' hz' τ' h' := by
  subst e e'
  rfl

/-- The points of a sheared cap. -/
theorem mem_total_shearedFamily (hz : Local.face z ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family)
    {p : Point (j + 2) a.len} (hp : p ∈ (shearedFamily z hz τ h).family.total) :
    liftPoint (cutDir j) (-halfShear a.len) p ∈ τ.family.total ∧
      timeParam p ∈ (cutFaceGrid z a).box ∧ (0 : Fin 1) ∈ (Local.face z).2 := by
  obtain ⟨h₁, h₂⟩ := (mem_total_liftFamily (IsCapLike.isLiftable_corner h hz)).1 hp
  exact ⟨(IsCapLike.of_mem_colour h₁).1, h₂, (IsCapLike.of_mem_colour h₁).2⟩

/-- **The bottom is not over the boundary of the corner**: no point there comes from height minus
one with first position zero. -/
theorem not_bottom_of_mem_shearedFamily (hz : Local.face z ∈ cubeCornerBoundary j)
    (hz' : Local.face z ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family)
    {p : Point (j + 2) a.len} (hp : p ∈ (shearedFamily z hz' τ h).family.total) :
    ¬((liftPoint (cutDir j) (-halfShear a.len) p).1.1 0 = 0 ∧
      (liftPoint (cutDir j) (-halfShear a.len) p).1.2 (Fin.last (j + 1)) = -1) := by
  obtain ⟨hq, hbox, hl⟩ := mem_total_shearedFamily hz' τ h hp
  rintro ⟨hx, hh⟩
  change (liftTime (cutDir j) _ p.1).1 0 = 0 at hx
  change (liftTime (cutDir j) _ p.1).2 (Fin.last (j + 1)) = -1 at hh
  rw [liftTime_fst] at hx
  rw [liftTime_snd_of_ne _ _ _ cutDir_ne_levelDir.symm] at hh
  obtain ⟨φ₀, φ₁, hφ₀, hφ₁, hm₀, hm₁, hmid, e₀, e₁⟩ := exists_cornerVertices hz'
  have h0 : ∀ i : Fin (j + 1), p.1.2 i.castSucc = 0 := fun i ↦ by
    have ht := h.time_eq_zero _ hq i
    change (liftTime (cutDir j) _ p.1).2 i.castSucc = 0 at ht
    induction i using Fin.lastCases with
    | last => simpa [hx] using ht
    | cast i => rwa [liftTime_snd_of_ne _ _ _ (by simp [Fin.ext_iff, i.isLt.ne])] at ht
  rcases hz.2 with hG | hends
  swap
  · obtain ⟨i, hi, he⟩ := exists_side_of_mem_cubeEnds j hends
    have e : vertexMap z i 0 = vertexMap z i (Fin.last _) :=
      he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have ht : p.1.2 i = 0 := h0 ⟨i, hi.trans (Nat.lt_succ_self j)⟩
    obtain ⟨a₁, a₂⟩ := hbox i
    change (cornerCutGrid j _ i).lo (vertexMap z i 0) p.2 < p.1.2 i at a₁
    change p.1.2 i < (cornerCutGrid j _ i).hi (vertexMap z i (Fin.last _)) p.2 at a₂
    rw [ht] at a₁ a₂
    rw [← e] at a₂
    exact (cornerCutGrid_outer hi (vertexMap z i 0) p.2).2.2 ⟨a₁.le, a₂.le⟩
  obtain ⟨a₁, a₂⟩ := hbox (cutDir j)
  change _ < p.1.2 (cutDir j) at a₁
  change p.1.2 (cutDir j) < _ at a₂
  rw [(e₀ _ _ _).1, h0 (Fin.last j)] at a₁
  rw [(e₀ _ _ _).2, h0 (Fin.last j)] at a₂
  obtain ⟨b₁, b₂⟩ := hbox (Fin.last (j + 1))
  change _ < p.1.2 (Fin.last (j + 1)) at b₁
  change p.1.2 (Fin.last (j + 1)) < _ at b₂
  rw [(e₁ _ _ _).1, hh] at b₁
  rw [(e₁ _ _ _).2, hh] at b₂
  have c₀ : φ₁ 0 = 0 := by
    rcases hφ₁ 0 with e | e
    · exact e
    · rw [e] at b₁; norm_num [Matrix.cons_val] at b₁
  have c₁ : φ₁ (Fin.last _) = 1 := by
    rcases hφ₁ (Fin.last _) with e | e
    · rw [e] at b₂; norm_num [Matrix.cons_val] at b₂
    · exact e
  have hne : ∀ x, φ₀ x ≠ 2 := fun x e ↦ absurd (c₀.symm.trans (hmid hl x e 0)) (by decide)
  have d₀ : φ₀ 0 = 1 := by
    rcases hφ₀ 0 with e | e | e
    · exact e
    · exact absurd e (hne 0)
    · rw [e] at a₁
      change (1 : ℝ) < 0 at a₁
      linarith
  have d₁ : φ₀ (Fin.last _) = 3 := by
    rcases hφ₀ (Fin.last _) with e | e | e
    · rw [e] at a₂; norm_num [Matrix.cons_val] at a₂
    · exact absurd e (hne _)
    · exact e
  exact hG.2 ⟨(lastFace_snd j _).symm ▸ hl,
    Finset.insert_subset (d₀ ▸ hm₀ 0) (Finset.singleton_subset_iff.2 (d₁ ▸ hm₀ _)),
    Finset.insert_subset (c₀ ▸ hm₁ 0) (Finset.singleton_subset_iff.2 (c₁ ▸ hm₁ _))⟩

/-- **Over the boundary of the corner sheared caps have no critical point of the last time**, when
away from the height minus one of the point without positions they have none. -/
theorem isRegular_shearedFamily (hz : Local.face z ∈ cubeCornerBoundary j)
    (hz' : Local.face z ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family)
    (hcrit : ∀ p ∈ τ.family.total,
      SurjectsOntoTimesFrom (verticalTangent τ.family.total p) (Fin.last (j + 1)) ∨
        p.1.1 0 = 0 ∧ p.1.2 (Fin.last (j + 1)) = -1) :
    IsRegular (shearedFamily z hz' τ h).family := by
  intro p hp
  obtain ⟨hq, -, -⟩ := mem_total_shearedFamily hz' τ h hp
  show SurjectsOntoTimesFrom _ (Fin.last (j + 1))
  rw [show (shearedFamily z hz' τ h).family =
      liftFamily (IsCapLike.isLiftable_corner h hz') from rfl,
    verticalTangent_total_liftFamily (IsCapLike.isLiftable_corner h hz') hp,
    show verticalTangent
        (τ.family.reindex (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).total
        (liftPoint (cutDir j) (-halfShear a.len) p) =
      verticalTangent τ.family.total (liftPoint (cutDir j) (-halfShear a.len) p) by
      simpa using (τ.family.isOpenPullback_reindex (Bridge.toCanonGamma.map z.1).toFun
        (fun _ ↦ OrderHom.id) (𝟙 a)).verticalTangent_eq
          ((mem_total_liftFamily (IsCapLike.isLiftable_corner h hz')).1 hp).1]
  exact surjectsOntoTimesFrom_map_liftTime (Fin.castSucc_lt_last _)
    ((hcrit _ hq).resolve_right (not_bottom_of_mem_shearedFamily hz hz' τ h hp)) _

/-! ### The paths -/

section Path

variable (F : ∀ a : SimplexCategory,
    C(TopologicalSimplex a.len, I) → StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a)
  (hF : ∀ a g, IsCapLike (F a g).family)
  (hnat : ∀ (a b : SimplexCategory) g (f : b ⟶ a),
    F b (g.comp (TopologicalSimplex.map f)) = (F a g).reindex some (fun _ ↦ OrderHom.id) f)

/-- **The path of sheared caps on the corner** of families natural in the stage. -/
def shearedPath :
    (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ fieldBord D where
  app d :=
    { app := fun L ↦ ↾fun y ↦
        shearedFamily y.1.1 y.1.2 (F L.unop (intervalReading.read y.2)) (hF _ _)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
        have hn : F L'.unop (intervalReading.read ((Δ[1] : SSet.{0}).map f y.2)) =
            (F L.unop (intervalReading.read y.2)).reindex some (fun _ ↦ OrderHom.id) f.unop :=
          (congrArg (F L'.unop) (intervalReading.read_map f y.2)).trans (hnat _ _ _ _)
        change shearedFamily y.1.1 y.1.2
            (F L'.unop (intervalReading.read ((Δ[1] : SSet.{0}).map f y.2))) (hF _ _) =
          (shearedFamily y.1.1 y.1.2 (F L.unop (intervalReading.read y.2)) (hF _ _)).reindex some
            (fun _ ↦ OrderHom.id) f.unop
        exact ((shearedFamily_reindex (𝟙 d) y.1.2
          ((cubeCorner j).lower (Local.face_comp_le y.1.1 (𝟙 d)) y.1.2) _ _
          f.unop (hn ▸ hF _ _)).trans
            (shearedFamily_congr (Category.comp_id _) hn.symm _ y.1.2 _ (hF _ _))).symm }
  naturality d d' u := by
    ext L y
    refine Eq.trans ?_ (fieldBord_map_apply u _).symm
    have hi : (F L.unop (intervalReading.read y.2)).reindex some (fun _ ↦ OrderHom.id)
        (𝟙 L.unop) = F L.unop (intervalReading.read y.2) :=
      StructuredFamily.reindex_id _
    have hu : Local.face (y.1.1 ≫ u) ∈ cubeCorner j :=
      (cubeCorner j).lower (Local.face_comp_le y.1.1 u) y.1.2
    change shearedFamily (y.1.1 ≫ u) hu (F L.unop (intervalReading.read y.2)) (hF _ _) =
      (shearedFamily y.1.1 y.1.2 (F L.unop (intervalReading.read y.2)) (hF _ _)).reindex
        (Bridge.toCanonGamma.map u.1).toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)
    exact ((shearedFamily_reindex u y.1.2 hu (F L.unop (intervalReading.read y.2)) (hF _ _) (𝟙 _)
      (hi.symm ▸ hF _ _)).trans (shearedFamily_congr rfl hi hu hu _ (hF _ _))).symm

end Path

/-- **The path of sheared moving caps.** -/
def shearedCapPath (j : ℕ) : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (frameType (j + 2) (j + 2)) :=
  shearedPath (fun _ g ↦ capMember g) (fun _ g ↦ isCapLike_capMember g)
    fun _ _ g f ↦ patchField_comp_map (isPlaced_cap (j + 1)) _ _ g f

/-- **The path of sheared hemispheres.** -/
def shearedHemispherePath (j : ℕ) :
    (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      fieldBord (slicedType (j + 2)) :=
  shearedPath (fun _ g ↦ hemisphereMember g) (fun _ g ↦ isCapLike_hemisphereMember g)
    fun _ _ g f ↦ hemisphereMember_comp_map g f

/-- **The sheared cap**, at the last stage. -/
def shearedCap (j : ℕ) : (part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  Local.insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ shearedCapPath j

/-- The moving cap has one point where the last time is critical: no positions, height minus
one. -/
theorem surjectsOntoTimesFrom_capMember_or (g : C(TopologicalSimplex a.len, I))
    {p : Point (j + 2) a.len} (hp : p ∈ (capMember (n := j + 1) g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (capMember (n := j + 1) g).family.total p)
        (Fin.last (j + 1)) ∨
      p.1.1 0 = 0 ∧ p.1.2 (Fin.last (j + 1)) = -1 := by
  obtain ⟨i, y, hy, he⟩ := ((isPlaced_cap (j + 1)).mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hproj := projLinear_inclLinear (capPosition (y, g p.2), capTimes (y, g p.2))
  by_cases h0 : y = 0
  · subst h0
    rw [← he]
    refine Or.inr ⟨?_, ?_⟩
    · exact (congrFun (congrArg Prod.fst hproj) (0 : Fin (j + 2))).trans (by simp [capPosition])
    · refine (capTimes_last ((0 : Fin (j + 2) → ℝ), g p.2)).trans ?_
      norm_num [capHeight, squareSum]
      ring
  · left
    rw [(congrArg (fun M ↦ verticalTangent M p) ((isPlaced_cap (j + 1)).total_family g) :
        verticalTangent (capMember g).family.total p = _),
      (isPlaced_cap (j + 1)).verticalTangent_piece g _ trivial hy he]
    intro w
    refine ⟨_, Submodule.mem_map_of_mem ⟨(w (Fin.last (j + 1)) /
      (capSlope (g p.2 : ℝ) (squareSum y) * (2 * squareSum y))) • y, rfl⟩, fun r hr ↦ ?_⟩
    obtain rfl : r = Fin.last (j + 1) := le_antisymm (Fin.le_last r) hr
    change ((capPatches (j + 1)).deriv (0 : Fin 1) (y, g p.2) _).2 (Fin.last (j + 1)) = _
    rw [map_smul, deriv_cap]
    simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    rw [show y ⬝ᵥ y = squareSum y from rfl, div_mul_cancel₀]
    exact mul_ne_zero (capSlope_pos (g p.2).2 (squareSum_nonneg y)).ne'
      (mul_ne_zero two_ne_zero fun h ↦ h0 (dotProduct_self_eq_zero.1 h))

/-- **The path of the boundary of the sheared cap**, without critical points. -/
def shearedBoundaryPath (j : ℕ) :
    (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (regularFrames (j + 1)).toDiagram :=
  Local.Sub.lift (Functor.whiskerRight (Local.Sub.homOfLE
      (Local.part_mono (cubeCornerBoundary_le j))) _ ≫ shearedCapPath j) _ fun {_ _} y ↦
    isRegular_shearedFamily y.1.2 (cubeCornerBoundary_le j y.1.2)
      (capMember (intervalReading.read y.2)) (isCapLike_capMember _)
      fun _ hp ↦ surjectsOntoTimesFrom_capMember_or _ hp

/-- The boundary path is that of the caps. -/
theorem shearedBoundaryPath_ι (j : ℕ) :
    shearedBoundaryPath j ≫ (regularFrames (j + 1)).ι =
      Functor.whiskerRight (Local.Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j))) _ ≫
        shearedCapPath j :=
  rfl

/-- **The boundary of the sheared cap.** -/
def shearedCapBoundary (j : ℕ) :
    (part (cubeCornerBoundary j)).toDiagram ⟶ (regularFrames (j + 1)).toDiagram :=
  Local.insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
    shearedBoundaryPath j

/-- The boundary is that of the cap. -/
theorem shearedCapBoundary_ι (j : ℕ) :
    shearedCapBoundary j ≫ (regularFrames (j + 1)).ι =
      Local.Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ shearedCap j := by
  rw [shearedCapBoundary, Category.assoc, shearedBoundaryPath_ι, ← Category.assoc,
    ← Local.insertParam_naturality, Category.assoc]
  rfl

/-- **The sheared hemispheres lie over the lower half.** -/
theorem value_shearedHemisphere_mem (hz : Local.face z ∈ cubeCorner j)
    (g : C(TopologicalSimplex a.len, I))
    (p : (shearedFamily z hz (hemisphereMember g) (isCapLike_hemisphereMember g)).family.total) :
    (value (shearedFamily z hz (hemisphereMember g) (isCapLike_hemisphereMember g)) p).2 ∈
      halfTimes (j + 1) (-1) :=
  value_hemisphereMember_mem g _

/-- **Over the boundary of the corner the sheared hemispheres lie off the axis.** -/
theorem value_shearedHemisphere_mem_offAxis (hz : Local.face z ∈ cubeCornerBoundary j)
    (hz' : Local.face z ∈ cubeCorner j) (g : C(TopologicalSimplex a.len, I))
    (p : (shearedFamily z hz' (hemisphereMember g) (isCapLike_hemisphereMember g)).family.total) :
    (value (shearedFamily z hz' (hemisphereMember g) (isCapLike_hemisphereMember g)) p).2 ∈
      offAxis (j + 1) := by
  refine value_hemisphereMember_mem_offAxis g _ fun ht ↦
    not_bottom_of_mem_shearedFamily hz hz' _ _ p.2 ⟨?_, ht⟩
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_hemisphere (j + 1)).mem_total_family_iff g _).1
    (mem_total_shearedFamily hz' _ _ p.2).1
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change (liftPoint (cutDir j) (-halfShear a.len) p.1).1.2 (Fin.last (j + 1)) = -1 at ht
  rw [← he] at ht ⊢
  have hu0 : u = 0 := by
    replace ht : capHeight ((1 : I) : ℝ) (squareSum u) = -1 := (capTimes_last _).symm.trans ht
    have hs := squareSum_nonneg u
    rw [Set.Icc.coe_one, capHeight] at ht
    field_simp at ht
    exact dotProduct_self_eq_zero.1 (by rw [show u ⬝ᵥ u = squareSum u from rfl]; linarith)
  subst hu0
  exact (congrFun (congrArg Prod.fst (projLinear_inclLinear
    (capPosition ((0 : Fin (j + 2) → ℝ), (1 : I)), capTimes ((0 : Fin (j + 2) → ℝ), (1 : I)))))
      (0 : Fin (j + 2))).trans (by simp [capPosition])

end CobordismGeneral.Values
