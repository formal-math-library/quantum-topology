import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Extension

/-!
# Star profiles and their points

A star profile in a grid of two directions is a star fold with its critical values, which have a
positive third derivative.  In every dimension and for every index this is all that the squeeze of
a star family reads: the points at which levels in the outer intervals of the last time are taken,
continuous in the parameter, and the profile continued to all of the line, which depends only on
the values on the fold.

## Main definitions

* `CobordismGeneral.Generation.StarProfile`: star profiles.
* `CobordismGeneral.Generation.StarProfile.lowerPoint`, `upperPoint`, `centre`: their points.
* `CobordismGeneral.Generation.StarProfile.extension`: the profile on all of the line.

## Main results

* `CobordismGeneral.Generation.StarProfile.lowerPoint_eq`, `upperPoint_eq`, `extension_eq`:
  the points and the extension depend only on the fold and the values on it.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin 2 → ℕ}

/-- A star fold with its critical values. -/
structure StarProfile (D : MovingGrid P k) where
  /-- The critical values. -/
  profile : ℝ × P → ℝ
  /-- The first times of the fold. -/
  foldSet : P → Set ℝ
  /-- The critical values are smooth along fibres. -/
  smooth : IsSmoothAlongFibres profile univ
  /-- Their third derivative is positive. -/
  third : ∀ s, HasPositiveThird fun x ↦ profile (x, s)
  /-- The fold is a star. -/
  star : IsStarFold D profile foldSet

namespace StarProfile

variable {D : MovingGrid P k} (C : StarProfile D) {θ θ' : ℝ}

/-- The first time at which the fraction `θ` of the first interval of the last time is taken. -/
def lowerPoint (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : C(P, ℝ) :=
  ⟨levelPoint C.profile C.foldSet (lowerLevel D θ),
    C.star.continuous_levelPoint C.smooth (isLevel_lowerLevel h₀ h₁) (lowerLevel D θ).continuous⟩

/-- The first time at which the fraction `θ`, from above, of the last interval of the last time is
taken. -/
def upperPoint (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : C(P, ℝ) :=
  ⟨levelPoint C.profile C.foldSet (upperLevel D θ),
    C.star.continuous_levelPoint C.smooth (isLevel_upperLevel h₀ h₁) (upperLevel D θ).continuous⟩

/-- The point at the middle of the first interval of the last time. -/
def centre : C(P, ℝ) := C.lowerPoint (1 / 2) (by norm_num) (by norm_num)

/-- A lower point is on the fold, at its level. -/
theorem lowerPoint_spec (h₀ : 0 < θ) (h₁ : θ < 1) (s : P) :
    C.lowerPoint θ h₀ h₁ s ∈ C.foldSet s ∧
      C.profile (C.lowerPoint θ h₀ h₁ s, s) = lowerLevel D θ s :=
  C.star.levelPoint_spec (isLevel_lowerLevel h₀ h₁) s

/-- An upper point is on the fold, at its level. -/
theorem upperPoint_spec (h₀ : 0 < θ) (h₁ : θ < 1) (s : P) :
    C.upperPoint θ h₀ h₁ s ∈ C.foldSet s ∧
      C.profile (C.upperPoint θ h₀ h₁ s, s) = upperLevel D θ s :=
  C.star.levelPoint_spec (isLevel_upperLevel h₀ h₁) s

/-- The points at lower fractions come first. -/
theorem lowerPoint_lt {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'} {h₁' : θ' < 1} (h : θ < θ')
    (s : P) : C.lowerPoint θ h₀ h₁ s < C.lowerPoint θ' h₀' h₁' s := by
  obtain ⟨hx, ex⟩ := C.lowerPoint_spec h₀ h₁ s
  refine (C.star.lt_levelPoint_iff C.smooth (isLevel_lowerLevel h₀' h₁') hx).1 ?_
  rw [ex]
  have := D.lo_lt_hi 1 0 s
  simp only [lowerLevel, ContinuousMap.coe_mk]
  nlinarith

/-- From above, the points at lower fractions come last. -/
theorem upperPoint_lt {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'} {h₁' : θ' < 1} (h : θ < θ')
    (s : P) : C.upperPoint θ' h₀' h₁' s < C.upperPoint θ h₀ h₁ s := by
  obtain ⟨hx, ex⟩ := C.upperPoint_spec h₀' h₁' s
  refine (C.star.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀ h₁) hx).1 ?_
  rw [ex]
  have := D.lo_lt_hi 1 (Fin.last _) s
  simp only [upperLevel, ContinuousMap.coe_mk]
  nlinarith

/-- The lower points come before the upper ones. -/
theorem lowerPoint_lt_upperPoint {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'} {h₁' : θ' < 1}
    (h : θ + θ' < 1) (s : P) : C.lowerPoint θ h₀ h₁ s < C.upperPoint θ' h₀' h₁' s := by
  obtain ⟨hx, ex⟩ := C.lowerPoint_spec h₀ h₁ s
  refine (C.star.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀' h₁') hx).1 ?_
  rw [ex]
  have := D.lo_lt_hi 1 0 s
  have := D.monotone_lo 1 s (Fin.zero_le (Fin.last (k 1)))
  have := D.monotone_hi 1 s (Fin.zero_le (Fin.last (k 1)))
  simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk]
  nlinarith

/-- A point of the fold above a lower level comes after the point at it. -/
theorem lowerPoint_lt_of_lt {h₀ : 0 < θ} {h₁ : θ < 1} {x : ℝ} {s : P} (hx : x ∈ C.foldSet s)
    (h : lowerLevel D θ s < C.profile (x, s)) : C.lowerPoint θ h₀ h₁ s < x := by
  refine lt_of_le_of_ne (not_lt.1 fun hlt ↦
    h.not_gt ((C.star.lt_levelPoint_iff C.smooth (isLevel_lowerLevel h₀ h₁) hx).2 hlt)) fun e ↦ ?_
  rw [← e, (C.lowerPoint_spec h₀ h₁ s).2] at h
  exact h.false

/-- A point of the fold below an upper level comes before the point at it. -/
theorem lt_upperPoint_of_lt {h₀ : 0 < θ} {h₁ : θ < 1} {x : ℝ} {s : P} (hx : x ∈ C.foldSet s)
    (h : C.profile (x, s) < upperLevel D θ s) : x < C.upperPoint θ h₀ h₁ s :=
  (C.star.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀ h₁) hx).1 h

/-- The fold contains the times between two of its points. -/
theorem Icc_subset_foldSet {s : P} {x y : ℝ} (hx : x ∈ C.foldSet s) (hy : y ∈ C.foldSet s) :
    Icc x y ⊆ C.foldSet s := by
  obtain ⟨p, q, -, hI, -⟩ := C.star.exists_eq_Ioo C.smooth s
  rw [hI] at hx hy ⊢
  exact (ordConnected_Ioo.out hx hy)

/-- The centre lies between the points at one eighth. -/
theorem centre_mem_Ioo (s : P) :
    C.centre s ∈ Ioo (C.lowerPoint (1 / 8) (by norm_num) (by norm_num) s)
      (C.upperPoint (1 / 8) (by norm_num) (by norm_num) s) :=
  ⟨C.lowerPoint_lt (by norm_num) s, C.lowerPoint_lt_upperPoint (by norm_num) s⟩

/-- The profile on all of the line, with its third derivative cut off outside the points at one
eighth, integrated from the centre. -/
def extension : ℝ × P → ℝ :=
  thirdExtension C.profile (C.lowerPoint (1 / 12) (by norm_num) (by norm_num))
    (C.lowerPoint (1 / 8) (by norm_num) (by norm_num)) C.centre
    (C.upperPoint (1 / 8) (by norm_num) (by norm_num))
    (C.upperPoint (1 / 12) (by norm_num) (by norm_num))

/-- The extension is smooth along fibres. -/
theorem isSmoothAlongFibres_extension : IsSmoothAlongFibres C.extension univ :=
  isSmoothAlongFibres_thirdExtension (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    C.smooth _

/-- The extension has positive third derivative. -/
theorem hasPositiveThird_extension (s : P) : HasPositiveThird fun x ↦ C.extension (x, s) :=
  hasPositiveThird_thirdExtension (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    C.smooth _ (C.third s)

/-- Between the points at one sixth the fold is there and the extension is the profile nearby. -/
theorem extension_of_mem {x : ℝ} {s : P}
    (hx : x ∈ Icc (C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s)
      (C.upperPoint (1 / 6) (by norm_num) (by norm_num) s)) :
    x ∈ C.foldSet s ∧ C.extension (x, s) = C.profile (x, s) ∧
      deriv (fun y ↦ C.extension (y, s)) x = deriv (fun y ↦ C.profile (y, s)) x := by
  have h : (fun y ↦ C.extension (y, s)) =ᶠ[𝓝 x] fun y ↦ C.profile (y, s) := by
    filter_upwards [Icc_mem_nhds
      ((C.lowerPoint_lt (θ := 1 / 8) (h₀ := by norm_num) (h₁ := by norm_num)
        (by norm_num) s).trans_le hx.1)
      (hx.2.trans_lt (C.upperPoint_lt (θ := 1 / 8) (h₀ := by norm_num) (h₁ := by norm_num)
        (by norm_num) s))] with y hy
    exact thirdExtension_eq_of_mem (C.lowerPoint_lt (by norm_num))
      (C.upperPoint_lt (by norm_num)) _ (Ioo_subset_Icc_self (C.centre_mem_Ioo s)) hy
  exact ⟨C.Icc_subset_foldSet (C.lowerPoint_spec _ _ s).1 (C.upperPoint_spec _ _ s).1 hx,
    h.self_of_nhds, h.deriv_eq⟩

/-! ### Dependence on the fold alone -/

variable {E : MovingGrid Q k} (C' : StarProfile E) {s : P} {t : Q}
  (hset : C'.foldSet t = C.foldSet s)
  (hprofile : ∀ x ∈ C.foldSet s, C'.profile (x, t) = C.profile (x, s))
  (hgrid : ∀ j, E.lo 1 j t = D.lo 1 j s ∧ E.hi 1 j t = D.hi 1 j s)

include hset hprofile in
/-- Equal levels are taken at equal points. -/
theorem levelPoint_eq {v : P → ℝ} {w : Q → ℝ} (e : w t = v s) :
    levelPoint C'.profile C'.foldSet w t = levelPoint C.profile C.foldSet v s := by
  refine congrArg sSup (Set.ext fun x ↦ ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq, hset, e]
  exact and_congr_right fun hx ↦ by rw [hprofile x hx]

include hset hprofile hgrid

/-- The lower points depend only on the fold. -/
theorem lowerPoint_eq (h₀ : 0 < θ) (h₁ : θ < 1) :
    C'.lowerPoint θ h₀ h₁ t = C.lowerPoint θ h₀ h₁ s :=
  C.levelPoint_eq C' hset hprofile (by simp [lowerLevel, hgrid])

/-- The upper points depend only on the fold. -/
theorem upperPoint_eq (h₀ : 0 < θ) (h₁ : θ < 1) :
    C'.upperPoint θ h₀ h₁ t = C.upperPoint θ h₀ h₁ s :=
  C.levelPoint_eq C' hset hprofile (by simp [upperLevel, hgrid])

/-- The extension depends only on the fold. -/
theorem extension_eq (x : ℝ) : C'.extension (x, t) = C.extension (x, s) := by
  refine congrFun (thirdExtension_congr (C.lowerPoint_lt (by norm_num))
    (C.upperPoint_lt (by norm_num)) C.smooth C.centre C'.smooth (C'.lowerPoint_lt (by norm_num))
    (C'.upperPoint_lt (by norm_num)) (C.lowerPoint_eq C' hset hprofile hgrid _ _)
    (C.lowerPoint_eq C' hset hprofile hgrid _ _) (C.lowerPoint_eq C' hset hprofile hgrid _ _)
    (C.upperPoint_eq C' hset hprofile hgrid _ _) (C.upperPoint_eq C' hset hprofile hgrid _ _)
    (C.centre_mem_Ioo s) fun y hy ↦ hprofile y ?_) x
  exact C.Icc_subset_foldSet (C.lowerPoint_spec _ _ s).1 (C.upperPoint_spec _ _ s).1
    (Ioo_subset_Icc_self hy)

end StarProfile

end CobordismGeneral.Generation
