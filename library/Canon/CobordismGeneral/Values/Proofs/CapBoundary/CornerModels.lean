import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerBoundary
import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner

/-!
# Models of caps on the corner

Intervals of the last two directions fit a profile on the corner when at the two outer vertices
of the row the profile is above the window, at the middle one below its upper interval, and its
critical values over the row are minus one, between the lower and upper intervals.  With the
intervals of the cube squeezed towards zero such data give models of births of index one on the
corner, without critical points over its boundary.

## Main definitions

* `CobordismGeneral.Values.cubeSqueezeGrid`: the intervals.
* `CobordismGeneral.Values.IsCornerProfile`: the conditions.

## Main results

* `CobordismGeneral.Values.IsCornerProfile.isBirthModel`
* `CobordismGeneral.Values.IsCornerProfile.deriv_ne_zero`: **no critical point on the boundary.**
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index vertexMap pairIndex)
open CobordismGeneral.Generation
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {P : Type} [TopologicalSpace P]

/-- The factor by which the centres of the intervals of the cube come nearer to zero. -/
def squeezeFactor (c : I) : ℝ := 1 - 14 / 17 * (c : ℝ)

/-- The factor lies between `3 / 17` and one. -/
theorem squeezeFactor_mem (c : I) : squeezeFactor c ∈ Icc (3 / 17 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := c.2
  exact ⟨by rw [squeezeFactor]; linarith, by rw [squeezeFactor]; linarith⟩

/-- **Intervals over the cube, squeezed.** -/
def cubeSqueezeGrid (E : MovingGrid P fun r ↦ (pairIndex r).len) (c : C(P, I)) (j : ℕ) :
    MovingGrid P fun r ↦ (cubePairIndex j r).len where
  lo r x := ⟨fun s ↦ if (r : ℕ) < j
      then ((prefixGrid E j).lo r x s + 1 / 2) * squeezeFactor (c s) - 1 / 2
      else (prefixGrid E j).lo r x s, by unfold squeezeFactor; split_ifs <;> fun_prop⟩
  hi r x := ⟨fun s ↦ if (r : ℕ) < j
      then ((prefixGrid E j).hi r x s - 1 / 2) * squeezeFactor (c s) + 1 / 2
      else (prefixGrid E j).hi r x s, by unfold squeezeFactor; split_ifs <;> fun_prop⟩
  lo_lt_hi r x s := by
    have h := (prefixGrid E j).lo_lt_hi r x s
    obtain ⟨h₀, h₁⟩ := squeezeFactor_mem (c s)
    have : 0 < ((prefixGrid E j).hi r x s - (prefixGrid E j).lo r x s) * squeezeFactor (c s) :=
      mul_pos (sub_pos.2 h) (by linarith)
    change (if (r : ℕ) < j
        then ((prefixGrid E j).lo r x s + 1 / 2) * squeezeFactor (c s) - 1 / 2
        else (prefixGrid E j).lo r x s) < if (r : ℕ) < j
        then ((prefixGrid E j).hi r x s - 1 / 2) * squeezeFactor (c s) + 1 / 2
        else (prefixGrid E j).hi r x s
    generalize (prefixGrid E j).lo r x s = a at h this ⊢
    generalize (prefixGrid E j).hi r x s = b at h this ⊢
    split_ifs
    · nlinarith
    · exact h
  monotone_lo r s := fun x y hxy ↦ by
    have h := (prefixGrid E j).monotone_lo r s hxy
    have := (squeezeFactor_mem (c s)).1
    change (if _ then _ else _) ≤ (if _ then _ else _)
    split_ifs
    · nlinarith
    · exact h
  monotone_hi r s := fun x y hxy ↦ by
    have h := (prefixGrid E j).monotone_hi r s hxy
    have := (squeezeFactor_mem (c s)).1
    change (if _ then _ else _) ≤ (if _ then _ else _)
    split_ifs
    · nlinarith
    · exact h

variable {E : MovingGrid P fun r ↦ (pairIndex r).len} {c : C(P, I)} {j : ℕ}

/-- The intervals of the last two directions are the given ones. -/
theorem cubeSqueezeGrid_of_le {i : Fin (j + 2)} (hi : j ≤ (i : ℕ)) (x) :
    (cubeSqueezeGrid E c j).lo i x = (prefixGrid E j).lo i x ∧
      (cubeSqueezeGrid E c j).hi i x = (prefixGrid E j).hi i x :=
  ⟨ContinuousMap.ext fun _ ↦ if_neg (not_lt.2 hi), ContinuousMap.ext fun _ ↦ if_neg (not_lt.2 hi)⟩

/-- An interval of the cube is left of `-1` or right of `1`. -/
theorem cubeSqueezeGrid_outside {i : Fin (j + 2)} (hi : (i : ℕ) < j) (x) (s : P) :
    (cubeSqueezeGrid E c j).hi i x s ≤ -1 ∨ 1 ≤ (cubeSqueezeGrid E c j).lo i x s := by
  obtain ⟨h₀, h₁⟩ := squeezeFactor_mem (c s)
  refine (prefixGrid_outside E j i hi x s).imp (fun h ↦ ?_) fun h ↦ ?_
  · change (if _ then _ else _) ≤ (-1 : ℝ)
    rw [if_pos hi]
    nlinarith
  · change (1 : ℝ) ≤ if _ then _ else _
    rw [if_pos hi]
    nlinarith

/-- **A profile which fits intervals on the corner.** -/
structure IsCornerProfile (E : MovingGrid P fun r ↦ (pairIndex r).len) (μ : ℝ × P → ℝ) : Prop where
  /-- The profile is smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- At the outer vertices it is above the window. -/
  side : ∀ s, ∀ x : Fin 4, x = 1 ∨ x = 3 → ∀ X ∈ Icc (E.lo 0 x s) (E.hi 0 x s),
    E.hi 1 (1 : Fin 3) s ≤ μ (X, s)
  /-- At the middle vertex it is below the upper interval. -/
  middle : ∀ s, ∀ X ∈ Icc (E.lo 0 (2 : Fin 4) s) (E.hi 0 (2 : Fin 4) s),
    μ (X, s) ≤ E.lo 1 (1 : Fin 3) s
  /-- Its critical values over the row are minus one. -/
  critical : ∀ s, ∀ X ∈ Ioo (E.lo 0 (1 : Fin 4) s) (E.hi 0 (3 : Fin 4) s),
    deriv (fun t ↦ μ (t, s)) X = 0 → μ (X, s) = -1
  /-- The lower interval is below minus one. -/
  bottom : ∀ s, E.hi 1 (0 : Fin 3) s < -1
  /-- The upper interval is above minus one. -/
  top : ∀ s, -1 < E.lo 1 (1 : Fin 3) s

namespace IsCornerProfile

variable {μ : ℝ × P → ℝ} (h : IsCornerProfile E μ) {d : Index (j + 2)}
  (z : Index.mk 1 (cubePairIndex j) ⟶ d)

include h in
/-- **The data are models of births on the corner.** -/
theorem isBirthModel (hz : Local.face z ∈ cubeCorner j) :
    IsBirthModel 1 (faceGrid (cubeSqueezeGrid E c j) z) μ (colour z) := by
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) E j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) E j (Fin.last (j + 1)) 1 rfl
  have e₀ : ∀ x, (cubeSqueezeGrid E c j).lo (Fin.last j).castSucc x = E.lo 0 (φ₀ x) ∧
      (cubeSqueezeGrid E c j).hi (Fin.last j).castSucc x = E.hi 0 (φ₀ x) := fun x ↦
    ⟨(cubeSqueezeGrid_of_le le_rfl x).1.trans (h₀ x).1,
      (cubeSqueezeGrid_of_le le_rfl x).2.trans (h₀ x).2⟩
  have e₁ : ∀ x, (cubeSqueezeGrid E c j).lo (Fin.last (j + 1)) x = E.lo 1 (φ₁ x) ∧
      (cubeSqueezeGrid E c j).hi (Fin.last (j + 1)) x = E.hi 1 (φ₁ x) := fun x ↦
    ⟨(cubeSqueezeGrid_of_le (Nat.le_succ j) x).1.trans (h₁ x).1,
      (cubeSqueezeGrid_of_le (Nat.le_succ j) x).2.trans (h₁ x).2⟩
  obtain ⟨⟨hsub, hsub'⟩, hno⟩ := (hz : lastFace j (Local.face z) ∈ Local.pairCorner)
  refine ⟨h.smooth, fun _ r hr i s ⟨a, b⟩ ↦ ?_, fun _ r hr hr' ↦ absurd hr' (by omega), ?_, ?_⟩
  · rcases cubeSqueezeGrid_outside (E := E) (c := c) (show (r : ℕ) < j by omega) (vertexMap z r i) s
      with e | e <;> simp only [MovingGrid.reindex] at a b <;> linarith
  all_goals intro ho s X hX hT
  all_goals simp only [MovingGrid.reindex, (e₀ _).1, (e₀ _).2, (e₁ _).1, (e₁ _).2] at hX hT ⊢
  all_goals
    have hl : (0 : Fin 1) ∈ (lastFace j (Local.face z)).2 := by
      rw [lastFace_snd]; exact (isSome_colour_iff z).1 ho
  all_goals have hb₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  all_goals
    have hle : E.hi 1 (φ₁ (vertexMap z (Fin.last (j + 1)) (Fin.last _))) s ≤
        E.hi 1 (1 : Fin 3) s :=
      E.monotone_hi 1 s ((by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x ≤ 1) _ (hsub' hb₁))
  · intro i hI
    rcases (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), x = 1 ∨ x = 2 ∨ x = 3) _
      (hsub (g₀ _ _ (hmem (Fin.last j).castSucc i))) with e | e | e
    · rw [e] at hI
      linarith [h.side s 1 (.inl rfl) X hI, hT.2]
    · rw [e] at hI
      have ha : φ₁ (vertexMap z (Fin.last (j + 1)) 0) = (1 : Fin 3) := by
        rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) _
          (hsub' (g₁ _ _ (hmem (Fin.last (j + 1)) 0))) with e' | e'
        · exact absurd ⟨hl, Finset.singleton_subset_iff.2 (e ▸ g₀ _ _ (hmem _ i)),
            Finset.singleton_subset_iff.2 (e' ▸ g₁ _ _ (hmem _ _))⟩ hno
        · exact e'
      rw [ha] at hT
      linarith [h.middle s X hI, hT.1]
    · rw [e] at hI
      linarith [h.side s 3 (.inr rfl) X hI, hT.2]
  · intro hd i hI
    have hu : E.lo 0 (1 : Fin 4) s ≤ E.lo 0 (φ₀ (vertexMap z (Fin.last j).castSucc 0)) s :=
      E.monotone_lo 0 s ((by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), 1 ≤ x) _
        (hsub (g₀ _ _ (hmem _ _))))
    have hv : E.hi 0 (φ₀ (vertexMap z (Fin.last j).castSucc (Fin.last _))) s ≤
        E.hi 0 (3 : Fin 4) s :=
      E.monotone_hi 0 s ((by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), x ≤ 3) _
        (hsub (g₀ _ _ (hmem _ _))))
    rw [h.critical s X ⟨hu.trans_lt hX.1, hX.2.trans_le hv⟩ hd] at hI
    rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) _
      (hsub' (g₁ _ _ (hmem (Fin.last (j + 1)) i))) with e | e <;> rw [e] at hI
    · linarith [h.bottom s, hI.2]
    · linarith [h.top s, hI.1]

include h in
/-- **On the boundary of the corner no critical point of the axis lies over the box.** -/
theorem deriv_ne_zero (hz : Local.face z ∈ cubeCornerBoundary j) (ho : (colour z).isSome) {s : P}
    {X : ℝ}
    (hlow : ∀ i : Fin (j + 2), (i : ℕ) < j →
      (0 : ℝ) ∈ Ioo ((faceGrid (cubeSqueezeGrid E c j) z).lo i 0 s)
        ((faceGrid (cubeSqueezeGrid E c j) z).hi i (Fin.last _) s))
    (hX : X ∈ Ioo ((faceGrid (cubeSqueezeGrid E c j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (cubeSqueezeGrid E c j) z).hi (Fin.last j).castSucc (Fin.last _) s))
    (hT : μ (X, s) ∈ Ioo ((faceGrid (cubeSqueezeGrid E c j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (cubeSqueezeGrid E c j) z).hi (Fin.last (j + 1)) (Fin.last _) s)) :
    deriv (fun t ↦ μ (t, s)) X ≠ 0 := fun hd ↦ by
  rcases hz.2 with hG | hends
  swap
  · obtain ⟨i, hi, he⟩ := exists_side_of_mem_cubeEnds j hends
    have e : vertexMap z i 0 = vertexMap z i (Fin.last _) :=
      he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨a, b⟩ := hlow i hi
    simp only [MovingGrid.reindex, ← e] at a b
    rcases cubeSqueezeGrid_outside (E := E) (c := c) hi (vertexMap z i 0) s with e' | e' <;>
        linarith
  have hl : (0 : Fin 1) ∈ (lastFace j (Local.face z)).2 := by
    rw [lastFace_snd]; exact (isSome_colour_iff z).1 ho
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) E j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) E j (Fin.last (j + 1)) 1 rfl
  simp only [MovingGrid.reindex, (cubeSqueezeGrid_of_le (E := E) (c := c)
      (show j ≤ ((Fin.last j).castSucc : Fin (j + 2)).val from le_rfl) _).1,
    (cubeSqueezeGrid_of_le (E := E) (c := c)
      (show j ≤ ((Fin.last j).castSucc : Fin (j + 2)).val from le_rfl) _).2, (h₀ _).1, (h₀ _).2]
    at hX
  simp only [MovingGrid.reindex, (cubeSqueezeGrid_of_le (E := E) (c := c)
      (show j ≤ (Fin.last (j + 1)).val from Nat.le_succ j) _).1,
    (cubeSqueezeGrid_of_le (E := E) (c := c)
      (show j ≤ (Fin.last (j + 1)).val from Nat.le_succ j) _).2, (h₁ _).1, (h₁ _).2] at hT
  have ha₀ := g₀ _ _ (hmem (Fin.last j).castSucc 0)
  have hb₀ := g₀ _ _ (hmem (Fin.last j).castSucc (Fin.last _))
  have ha₁ := g₁ _ _ (hmem (Fin.last (j + 1)) 0)
  have hb₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  have huv := φ₀.monotone ((vertexMap z (Fin.last j).castSucc).monotone (Fin.zero_le (Fin.last _)))
  obtain ⟨⟨⟨hsub, hsub'⟩, hno⟩, hsq⟩ := hG
  generalize φ₀ (vertexMap z (Fin.last j).castSucc 0) = a at hX ha₀ huv
  generalize φ₀ (vertexMap z (Fin.last j).castSucc (Fin.last _)) = b at hX hb₀ huv
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) 0) = a' at hT ha₁
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) (Fin.last _)) = b' at hT hb₁
  change Fin 4 at a b
  change Fin 3 at a' b'
  have hu : E.lo 0 (1 : Fin 4) s ≤ E.lo 0 a s :=
    E.monotone_lo 0 s ((by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), 1 ≤ x) _ (hsub ha₀))
  have hv : E.hi 0 b s ≤ E.hi 0 (3 : Fin 4) s :=
    E.monotone_hi 0 s ((by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), x ≤ 3) _ (hsub hb₀))
  have hv' := h.critical s X ⟨hu.trans_lt hX.1, hX.2.trans_le hv⟩ hd
  rw [hv'] at hT
  obtain rfl : a' = 0 := by
    rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) a' (hsub' ha₁)
      with rfl | rfl
    · rfl
    · linarith [h.top s, hT.1]
  obtain rfl : b' = 1 := by
    rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) b' (hsub' hb₁)
      with rfl | rfl
    · linarith [h.bottom s, hT.2]
    · rfl
  have hne : ∀ x ∈ (lastFace j (Local.face z)).1 0, x ≠ (2 : Fin 4) := fun x hx e ↦
    hno ⟨hl, Finset.singleton_subset_iff.2 (e ▸ hx), Finset.singleton_subset_iff.2 ha₁⟩
  rcases (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), x ≠ 2 → x = 1 ∨ x = 3) a (hsub ha₀)
      (hne a ha₀) with rfl | rfl
  · rcases (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), x ≠ 2 → x = 1 ∨ x = 3) b (hsub hb₀)
        (hne b hb₀) with rfl | rfl
    · linarith [h.side s 1 (.inl rfl) X ⟨hX.1.le, hX.2.le⟩, E.lo_lt_hi 1 (1 : Fin 3) s, h.top s]
    · exact hsq ⟨hl, Finset.insert_subset ha₀ (Finset.singleton_subset_iff.2 hb₀),
        Finset.insert_subset ha₁ (Finset.singleton_subset_iff.2 hb₁)⟩
  · obtain rfl : b = 3 := le_antisymm (Fin.le_last b) huv
    linarith [h.side s 3 (.inr rfl) X ⟨hX.1.le, hX.2.le⟩, E.lo_lt_hi 1 (1 : Fin 3) s, h.top s]

end IsCornerProfile

end CobordismGeneral.Values
