/-
Flattening and shrinking the paths of bands.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandAgreement

/-!
# Flattening the path of a band

The path of a band is conjugate, by the paths that shrink its two end bands to the middle half of
the line, to the path of the middle half of the band run at flattened time.  The two shrinking
paths only depend on the end bands over the open unit interval.

## Main definitions and results

* `FusionFieldTheory.shrinkStart`, `FusionFieldTheory.shrinkEnd`: the shrinking part of the line.
* `FusionFieldTheory.IsBandRestriction.intervalVertex_eq`: shared ends of restrictions.
* `FusionFieldTheory.IsBand.exists_flattened`: **the conjugation.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The lower end of the part of the line at a stage of the shrinking. -/
def shrinkStart (s : ℝ) : ℝ := Real.smoothTransition s / 4

/-- The upper end of the part of the line at a stage of the shrinking. -/
def shrinkEnd (s : ℝ) : ℝ := 1 - Real.smoothTransition s / 4

/-- The ends of the part are in order. -/
theorem shrinkStart_lt_shrinkEnd (s : ℝ) : shrinkStart s < shrinkEnd s := by
  have := Real.smoothTransition.le_one s
  simp only [shrinkStart, shrinkEnd]
  linarith

/-- The lower end is smooth. -/
theorem contDiff_shrinkStart : ContDiff ℝ ∞ fun v : Fin 1 → ℝ => shrinkStart (v 0) :=
  (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)).div_const 4

/-- The upper end is smooth. -/
theorem contDiff_shrinkEnd : ContDiff ℝ ∞ fun v : Fin 1 → ℝ => shrinkEnd (v 0) :=
  contDiff_const.sub contDiff_shrinkStart

/-- A point of the line in a shrunk part of the open unit interval is in it. -/
theorem shrink_mem_Ioo (s : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - u) * shrinkStart s + u * shrinkEnd s ∈ Ioo (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  obtain ⟨h2, h3⟩ := hu
  simp only [shrinkStart, shrinkEnd]
  constructor <;> nlinarith

/-- Time on the square, the time on one line and the flattened one on the opposite. -/
def flatSquareTime (t : Fin 2 → ℝ) : Fin 1 → ℝ := fun _ =>
  (1 - Real.smoothTransition (t 0)) * t 1 +
    Real.smoothTransition (t 0) * Real.smoothTransition (3 * t 1 - 1)

/-- It is smooth. -/
theorem contDiff_flatSquareTime : ContDiff ℝ ∞ flatSquareTime := by
  refine contDiff_pi.2 fun _ => ?_
  have h : ContDiff ℝ ∞ fun t : Fin 2 → ℝ => Real.smoothTransition (t 0) :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)
  exact ((contDiff_const.sub h).mul (contDiff_apply ℝ ℝ 1)).add (h.mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).sub contDiff_const)))

/-- The map of coordinates of a vertex of the interval is constant. -/
theorem vertexMap_const (i : Fin 2) (t : Fin 0 → ℝ) :
    vertexMap (fun _ : Fin 1 => i) t = fun _ => ((i : ℕ) : ℝ) := by
  funext a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  fin_cases i <;>
    simp [vertexMap, ExtSimplex.map, ExtSimplex.pushforward, timePoint]

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {r : ℕ}

/-- Two restrictions of one band that meet share the vertex of their paths. -/
theorem IsBandRestriction.intervalVertex_eq {l : ℕ}
    {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} {c c' : (Fin 1 → ℝ) → Fin l → ℝ}
    {σ σ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : IsBandRestriction I J g A c σ) (h' : IsBandRestriction I J g A c' σ')
    (hb : IsBetween σ) (hb' : IsBetween σ') (i j : Fin 2)
    (e : c (fun _ => ((i : ℕ) : ℝ)) = c' (fun _ => ((j : ℕ) : ℝ))) :
    intervalVertex i ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb) =
      intervalVertex j ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb') := by
  have hs : StableStrTuple.spatial (fun _ : Fin 1 => i) σ =
      StableStrTuple.spatial (fun _ : Fin 1 => j) σ' := by
    refine (h.spatial _).unique (h'.spatial _) (funext fun t => ?_)
    simpa [Function.comp, vertexMap_const] using e
  have hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1)
      (StableStrTuple.spatial (fun _ : Fin 1 => i) σ) := by
    refine (hasUnitFaceFamily_const_iff 2 (oriented E) (zeroIndex 1) _).1 ?_
    have := (hasUnitFaceFamily_of_between hb).comp
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
    rwa [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero] at this
  exact (intervalVertex_comp_familyLift_symm _ i rfl hp).trans
    (intervalVertex_comp_familyLift_symm _ j hs.symm hp).symm

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
  {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
  {J : (Fin 1 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin 1 → ℝ) × (S × ℝ) → X}
  {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}

/-- **The path of a band is conjugate to its flattened middle half** by the paths that shrink its
ends, and these three paths have common ends. -/
theorem IsBand.exists_flattened (h : IsBand φ o I J g A)
    {σ σ' δ₀ δ₁ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσ : IsBandRestriction I J g A id σ)
    (hσ' : IsBandRestriction
      (narrowIntervals I (fun _ => 1 / 4) (fun _ => 3 / 4) contDiff_const contDiff_const
        fun _ => by norm_num)
      (fun t z => J t (z.1, (1 - z.2) * (1 / 4) + z.2 * (3 / 4)))
      (fun z => g (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4))))
      (fun z => (A (z.1, (z.2.1, (1 - z.2.2) * (1 / 4) + z.2.2 * (3 / 4)))).comp
        (scaleLine (3 / 4 - 1 / 4))) flatTime σ')
    (hδ : ∀ e : Fin 2, IsBandRestriction
      (narrowIntervals (comapIntervals I (fun _ : Fin 1 → ℝ => fun _ => ((e : ℕ) : ℝ))
          contDiff_const) (fun v => shrinkStart (v 0)) (fun v => shrinkEnd (v 0))
        contDiff_shrinkStart contDiff_shrinkEnd fun _ => shrinkStart_lt_shrinkEnd _)
      (fun t z => J (fun _ => ((e : ℕ) : ℝ))
        (z.1, (1 - z.2) * shrinkStart (t 0) + z.2 * shrinkEnd (t 0)))
      (fun z => g (fun _ => ((e : ℕ) : ℝ),
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0))))
      (fun z => (A (fun _ => ((e : ℕ) : ℝ),
        (z.2.1, (1 - z.2.2) * shrinkStart (z.1 0) + z.2.2 * shrinkEnd (z.1 0)))).comp
          (scaleLine (shrinkEnd (z.1 0) - shrinkStart (z.1 0)))) id (![δ₀, δ₁] e))
    (hb : IsBetween σ) (hb' : IsBetween σ') (hb₀ : IsBetween δ₀) (hb₁ : IsBetween δ₁)
    {a b : (closedCells 2 (n := 1) (oriented E)).Obj}
    (ha : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb) = SSet.const a)
    (hbv : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb) = SSet.const b) :
    ∃ (a' b' : (closedCells 2 (n := 1) (oriented E)).Obj)
      (h₀₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb₀) = SSet.const a)
      (h₀₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb₀) = SSet.const a')
      (h₁₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb₁) = SSet.const b)
      (h₁₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb₁) = SSet.const b')
      (h'₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb') = SSet.const a')
      (h'₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb') = SSet.const b'),
      pathHom _ h₀₀ h₀₁ ≫ pathHom _ h'₀ h'₁ = pathHom _ ha hbv ≫ pathHom _ h₁₀ h₁₁ := by
  -- the band over the square
  let p : (Fin 2 → ℝ) → ℝ := fun t => shrinkStart (t 0)
  let q : (Fin 2 → ℝ) → ℝ := fun t => shrinkEnd (t 0)
  have hp : ContDiff ℝ ∞ p :=
    (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)).div_const 4
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub hp
  have hpq : ∀ t, p t < q t := fun t => shrinkStart_lt_shrinkEnd _
  have hQ := (h.comap contDiff_flatSquareTime).narrow hp hq hpq
  let JQ : (Fin 2 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ) := fun t z =>
    J (flatSquareTime t) (z.1, (1 - z.2) * p t + z.2 * q t)
  let gQ : (Fin 2 → ℝ) × (S × ℝ) → X := fun z =>
    g (flatSquareTime z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1))
  let AQ : ∀ z, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gQ z) := fun z =>
    (A (flatSquareTime z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1))).comp
      (scaleLine (q z.1 - p z.1))
  let IQ := narrowIntervals (comapIntervals I _ contDiff_flatSquareTime) p q hp hq hpq
  have hst : Real.smoothTransition (0 : ℝ) = 0 ∧ Real.smoothTransition (1 : ℝ) = 1 :=
    ⟨Real.smoothTransition.zero, Real.smoothTransition.one⟩
  -- the common part of the four sides
  have base : ∀ (c : (Fin 1 → ℝ) → Fin 2 → ℝ) (f : (Fin 1 → ℝ) → Fin 1 → ℝ) (v : Fin 1 → ℝ),
      flatSquareTime (c v) = f v →
      BandsAgreeAt (fun t => J (flatSquareTime t)) (fun z => g (flatSquareTime z.1, z.2))
        (fun z => A (flatSquareTime z.1, z.2)) J g A (c v) (f v) univ := fun c f v e z _ =>
    ⟨congrArg (fun t => extendZeroProd r 3 (J t z)) e,
      fun w => bandValue_congr A (congrArg (·, z) e) rfl⟩
  have h₁ : IsBandRestriction IQ JQ gQ AQ (squareSide 0 1) σ' := by
    refine hσ'.congr contDiff_flatTime (contDiff_squareSide 0 1) ?_
      (fun t => (h.narrow contDiff_const contDiff_const fun _ => by norm_num).contMDiff_at t)
      hQ.contMDiff_at fun v => ?_
    · rw [comapIntervals_narrowIntervals I _ _ _ contDiff_flatTime (p' := fun _ => 1 / 4)
        (q' := fun _ => 3 / 4) contDiff_const contDiff_const (fun _ => by norm_num)
        (fun _ => rfl) (fun _ => rfl),
        comapIntervals_narrowIntervals (comapIntervals I _ contDiff_flatSquareTime) hp hq hpq
          (contDiff_squareSide 0 1) (p' := fun _ => 1 / 4) (q' := fun _ => 3 / 4) contDiff_const
          contDiff_const (fun _ => by norm_num)
          (fun v => by simp [p, shrinkStart, squareSide, hst.2])
          (fun v => by simp [q, shrinkEnd, squareSide, hst.2]; norm_num),
        comapIntervals_comapIntervals,
        comapIntervals_congr I (show flatSquareTime ∘ squareSide 0 1 = flatTime from
          funext fun v => funext fun _ => by simp [flatSquareTime, flatTime, squareSide, hst.2])]
    · refine ((base (squareSide 0 1) flatTime v ?_).narrow (p' := fun _ => (1 : ℝ) / 4)
        (q' := fun _ => (3 : ℝ) / 4) ?_ ?_ fun u _ => mem_univ _).symm
      · funext _
        simp [flatSquareTime, flatTime, squareSide, hst.2]
      · simp [p, shrinkStart, squareSide, hst.2]
      · simp [q, shrinkEnd, squareSide, hst.2]; norm_num
  have h₀ : IsBandRestriction IQ JQ gQ AQ (squareSide 0 0) σ := by
    refine hσ.congr contDiff_id (contDiff_squareSide 0 0) ?_ h.contMDiff_at hQ.contMDiff_at
      fun v => ?_
    · rw [comapIntervals_narrowIntervals (comapIntervals I _ contDiff_flatSquareTime) hp hq hpq
          (contDiff_squareSide 0 0) (p' := fun _ => 0) (q' := fun _ => 1) contDiff_const
          contDiff_const (fun _ => one_pos)
          (fun v => by simp [p, shrinkStart, squareSide, hst.1])
          (fun v => by simp [q, shrinkEnd, squareSide, hst.1]),
        narrowIntervals_zero_one _ _ _ _ (fun _ => rfl) (fun _ => rfl),
        comapIntervals_comapIntervals,
        comapIntervals_congr I (show flatSquareTime ∘ squareSide 0 0 = id from
          funext fun v => funext fun k => by
            obtain rfl : k = 0 := Subsingleton.elim _ _
            simp [flatSquareTime, squareSide, hst.1]) _ contDiff_id]
    · intro z _
      have e₁ : flatSquareTime (squareSide 0 0 v) = v := funext fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp [flatSquareTime, squareSide, hst.1]
      have e₂ : p (squareSide 0 0 v) = 0 ∧ q (squareSide 0 0 v) = 1 := by
        simp [p, q, shrinkStart, shrinkEnd, squareSide, hst.1]
      refine ⟨by simp [JQ, e₁, e₂], fun w => bandValue_congr A ?_ ?_⟩
      · simp [e₁, e₂]
      · simp [e₂, scaleLine]
  have hends : ∀ e : Fin 2,
      IsBandRestriction IQ JQ gQ AQ (squareSide 1 ((e : ℕ) : ℝ)) (![δ₀, δ₁] e) := fun e => by
    have he : ∀ v : Fin 1 → ℝ, flatSquareTime (squareSide 1 ((e : ℕ) : ℝ) v) =
        fun _ => ((e : ℕ) : ℝ) := fun v => funext fun _ => by
      fin_cases e
      · simp [flatSquareTime, squareSide]
      · simp [flatSquareTime, squareSide,
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
    refine (hδ e).congr contDiff_id (contDiff_squareSide 1 _) ?_
      (fun t => ((h.comap contDiff_const).narrow contDiff_shrinkStart contDiff_shrinkEnd
        fun _ => shrinkStart_lt_shrinkEnd _).contMDiff_at t) hQ.contMDiff_at fun v => ?_
    · rw [comapIntervals_narrowIntervals (comapIntervals I _ contDiff_flatSquareTime) hp hq hpq
          (contDiff_squareSide 1 _) (p' := fun v => shrinkStart (v 0))
          (q' := fun v => shrinkEnd (v 0)) contDiff_shrinkStart contDiff_shrinkEnd
          (fun _ => shrinkStart_lt_shrinkEnd _) (fun v => by simp [p, squareSide])
          (fun v => by simp [q, squareSide]),
        comapIntervals_comapIntervals, comapIntervals_congr I
          (show flatSquareTime ∘ squareSide 1 ((e : ℕ) : ℝ) = _ from funext he) _ contDiff_const,
        comapIntervals_narrowIntervals _ _ _ _ contDiff_id contDiff_shrinkStart contDiff_shrinkEnd
          (fun _ => shrinkStart_lt_shrinkEnd _) (fun _ => rfl) (fun _ => rfl),
        comapIntervals_comapIntervals]
      rfl
    · have hag : BandsAgreeAt (fun t => J (flatSquareTime t))
          (fun z => g (flatSquareTime z.1, z.2)) (fun z => A (flatSquareTime z.1, z.2))
          (fun _ : Fin 1 → ℝ => J fun _ => ((e : ℕ) : ℝ))
          (fun z => g (fun _ => ((e : ℕ) : ℝ), z.2)) (fun z => A (fun _ => ((e : ℕ) : ℝ), z.2))
          (squareSide 1 ((e : ℕ) : ℝ) v) v univ := fun z _ =>
        ⟨congrArg (fun t => extendZeroProd r 3 (J t z)) (he v),
          fun w => bandValue_congr A (congrArg (·, z) (he v)) rfl⟩
      refine (hag.narrow (p' := fun t => shrinkStart (t 0)) (q' := fun t => shrinkEnd (t 0))
        ?_ ?_ fun u _ => mem_univ _).symm
      · simp [p, squareSide]
      · simp [q, squareSide]
  -- the corners
  have h₁₀ := (hends 0).intervalVertex_eq h₁ hb₀ hb' 1 0
    (by funext k; fin_cases k <;> simp [squareSide])
  have h₁₁ := (hends 1).intervalVertex_eq h₁ hb₁ hb' 1 1
    (by funext k; fin_cases k <;> simp [squareSide])
  have h₀₀ := h₀.intervalVertex_eq (hends 0) hb hb₀ 0 0
    (by funext k; fin_cases k <;> simp [squareSide])
  have h₀₁ := h₀.intervalVertex_eq (hends 1) hb hb₁ 1 0
    (by funext k; fin_cases k <;> simp [squareSide])
  obtain ⟨a', ha'⟩ : ∃ a', intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb') = SSet.const a' :=
    ⟨_, SSet.const_comp _ _⟩
  obtain ⟨b', hb'₁⟩ : ∃ b', intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between hb') = SSet.const b' :=
    ⟨_, SSet.const_comp _ _⟩
  exact ⟨a', b', h₀₀.symm.trans ha, h₁₀.trans ha', h₀₁.symm.trans hbv, h₁₁.trans hb'₁, ha', hb'₁,
    pathHom_comp_pathHom_bandSquare hQ h₀ (σt := δ₁) (σq := δ₀) (by simpa using hends 1)
      (by simpa using hends 0) h₁ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _ _ _⟩

end FusionFieldTheory
