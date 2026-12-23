/-
The tangent vectors of the surfaces and edges of the levels at the cuts of a slab.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutRefinement

/-!
# The levels can be cut at the ends of the slabs

Where a height varies along the slices, the tangent planes of its level surface map onto the second
coordinate, and so do those of the retiming of the height and of the product of the surface with a
line, onto the coordinates from the second on. So the planar surfaces of the levels of a tower,
with any colours, have refinements at the ends of every slab.

## Main results

* `FusionFieldTheory.Handles.Tower.tangents_forgetColour`,
  `FusionFieldTheory.Handles.Tower.tangents_surface`: **the tangent vectors at a cut.**
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_cutPlanar`: **the cut level surfaces.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open Surface.StandardModel (centre radius radius_pos)
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

section Colours

variable {n m l : ℕ} {K : Fin m → SimplexCategory} {B : Type} [TopologicalSpace B]
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Colours do not change the tangent vectors. -/
theorem tangents_forgetColour
    {q : (((PBordStrGamma F (colourBundle B E) n (m + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 K))) _⦋l⦌}
    {p : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj (op (loopIndex 2 K))) _⦋l⦌}
    (hqp : (((PBordStrGamma.forgetColour B F E n (m + 2)).app (1 : ℕ)).app
      (op (loopIndex 2 K))).app (op ⦋l⦌) q = p) {a b r : ℝ}
    (hp : ∀ y ∈ GraphInf.support F E (p.1.2 0), |y.2.1 1 - a| ≤ r ∨ |y.2.1 1 - b| ≤ r →
      ∀ v : Fin (m + 2) → ℝ, ∃ z ∈ p.1.2 0, z.1.1 = y ∧ ∀ i, 1 ≤ i → z.1.2.2 i = v i) :
    ∀ y ∈ GraphInf.support F (colourBundle B E) (q.1.2 0), |y.2.1 1 - a| ≤ r ∨ |y.2.1 1 - b| ≤ r →
      ∀ v : Fin (m + 2) → ℝ, ∃ z ∈ q.1.2 0, z.1.1 = y ∧ ∀ i, 1 ≤ i → z.1.2.2 i = v i := by
  subst hqp
  rintro _ ⟨w, hw, rfl⟩ hy v
  obtain ⟨_, ⟨z, hz, rfl⟩, h, hv⟩ := hp w.1.1 ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hy v
  exact ⟨z, hz, h, hv⟩

end Colours

section Levels

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c a b r : ℝ} {Ψ : S → EuclideanSpace ℝ (Fin 3)}

/-- A level along which the height varies in the slice has a tangent vector with first coordinate
one. -/
theorem exists_tangent_eq_one (hT : ContDiff ℝ ∞ T) (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z)) (hΨc : ∀ z, T (Ψ z) = c) (z : S)
    (h : fderiv ℝ T (Ψ z) (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ T (Ψ z) (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) Ψ z v) 0 = 1 := by
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) Ψ z).toLinearMap
  let d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (fderiv ℝ T (Ψ z)).toLinearMap
  obtain ⟨k, hk, hk0⟩ : ∃ k : Fin 3, d (EuclideanSpace.single k 1) ≠ 0 ∧ k ≠ 0 := by
    rcases h with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  have hle : LinearMap.range D ≤ LinearMap.ker d := by
    rintro _ ⟨v, rfl⟩
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ) (T ∘ Ψ) z v =
        fderiv ℝ T (Ψ z) (mfderiv (𝓡 2) (𝓡 3) Ψ z v) := by
      rw [mfderiv_comp_apply z ((hT.differentiable (by simp)) _).mdifferentiableAt
        (hΨ.mdifferentiableAt (by simp)) v, mfderiv_eq_fderiv]
      rfl
    show fderiv ℝ T (Ψ z) (mfderiv (𝓡 2) (𝓡 3) Ψ z v) = 0
    rw [← h1, show T ∘ Ψ = fun _ => c from funext hΨc, mfderiv_const]
    rfl
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have heq : LinearMap.range D = LinearMap.ker d := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero
      (f := d) (fun h0 => hk (by rw [h0]; rfl))
    have hD : finrank ℝ (LinearMap.range D) = 2 :=
      (LinearMap.finrank_range_of_inj (hΨd z)).trans finrank_euclideanSpace_fin
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  obtain ⟨v, hv⟩ := heq.ge (show EuclideanSpace.single 0 1 -
    (d (EuclideanSpace.single 0 1) / d (EuclideanSpace.single k 1)) •
      EuclideanSpace.single k 1 ∈ LinearMap.ker d by simp [div_mul_cancel₀ _ hk])
  exact ⟨v, (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hv).trans
    (by simp [hk0.symm])⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **The tangent vectors of a planar level surface at a cut.** -/
theorem tangents_surface (hT : ContDiff ℝ ∞ T) (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z)) (hΨc : ∀ z, T (Ψ z) = c)
    (hvary : ∀ z, |Ψ z 0 - a| ≤ r ∨ |Ψ z 0 - b| ≤ r →
      fderiv ℝ T (Ψ z) (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T (Ψ z) (EuclideanSpace.single 2 1) ≠ 0)
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range fun z =>
      Total.toInf ((planeCoords (Ψ z)).1, (planeCoords (Ψ z)).2, ExtSimplex.vertex (0 : Fin 1)))
    (hmem : ∀ z v, ∃ e, ((Total.toInf ((planeCoords (Ψ z)).1, (planeCoords (Ψ z)).2,
        ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd 1 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun z => planeCoords (Ψ z)) z v)), e) ∈ p.1.2 0) :
    ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0),
      |y.2.1 1 - a| ≤ r ∨ |y.2.1 1 - b| ≤ r →
      ∀ v : Fin (0 + 2) → ℝ, ∃ z ∈ p.1.2 0, z.1.1 = y ∧ ∀ i, 1 ≤ i → z.1.2.2 i = v i := by
  intro y hy hnear v
  obtain ⟨z, rfl⟩ := hsupp.le hy
  obtain ⟨u, hu⟩ := exists_tangent_eq_one hT hΨ hΨd hΨc z (hvary z hnear)
  obtain ⟨e, he⟩ := hmem z (v 1 • u)
  refine ⟨_, he, rfl, fun i hi => ?_⟩
  obtain rfl : i = 1 := le_antisymm (Fin.le_last i) hi
  refine (congrArg (fun w : (Fin 1 → ℝ) × (Fin 2 → ℝ) => w.2 1)
    (mfderiv_continuousLinearMap_comp planeCoords (hΨ.mdifferentiableAt (x := z) (by simp))
      (v 1 • u))).trans ?_
  exact (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) (map_smul _ (v 1) u)).trans
    ((congrArg (v 1 * ·) hu).trans (mul_one _))

end Levels

section Chains

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : Stabilise.IsStabilisingIso Φ} {M : SlabMargins σ lam c η}

/-- The ends of a slab lie in the middle of the intervals. -/
theorem LevelChains.cut_bounds (T : LevelChains φ φ' hΦ M) (j : Fin g) :
    -2 ≤ centre g j - halfWidth g - T.ε ∧ centre g j + halfWidth g + T.ε ≤ 2 := by
  have hrad : |halfWidth g| ≤ radius g := by
    rw [abs_of_pos (halfWidth_pos j)]
    exact (half_lt_self (radius_pos j)).le
  have h₁ := abs_le.1 (abs_centre_add_le_one j hrad)
  have h₂ := abs_le.1 (abs_centre_add_le_one j (s := -halfWidth g) (by rwa [abs_neg]))
  exact ⟨by linarith [h₂.1, T.le_one], by linarith [h₁.2, T.le_one]⟩

/-- Round a level the height varies along the slices at the ends of a slab. -/
theorem LevelChains.vary_slab (T : LevelChains φ φ' hΦ M) (l : Fin (g + 1)) (j : Fin g)
    (q : EuclideanSpace ℝ (Fin 3)) (hq : |height g lam q - T.ts l.succ| ≤ T.ε)
    (hx : |q 0 - (centre g j - halfWidth g)| ≤ T.ε ∨
      |q 0 - (centre g j + halfWidth g)| ≤ T.ε) :
    fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0 := by
  have hw : 0 ≤ halfWidth g := (halfWidth_pos j).le
  rw [T.succ_eq] at hq
  obtain ⟨hq₁, hq₂⟩ := abs_le.1 hq
  refine M.slice j q ?_ ⟨?_, ?_⟩
  · refine le_trans ?_ T.le_eta
    rcases hx with hx | hx
    · refine le_trans ?_ hx
      have := abs_abs_sub_abs_le_abs_sub (q 0 - centre g j) (-halfWidth g)
      rw [abs_neg, abs_of_nonneg hw] at this
      exact this.trans (le_of_eq (congrArg abs (by ring)))
    · refine le_trans ?_ hx
      have := abs_abs_sub_abs_le_abs_sub (q 0 - centre g j) (halfWidth g)
      rw [abs_of_nonneg hw] at this
      exact this.trans (le_of_eq (congrArg abs (by ring)))
  · linarith [M.strictMono.monotone (Fin.zero_le l), T.le_eta]
  · linarith [M.strictMono.monotone (Fin.le_last l), M.last, T.le_eta]

/-- **The cut surface of a level, with any colour.** -/
theorem LevelChains.exists_cutPlanar {B : Type} [TopologicalSpace B] (T : LevelChains φ φ' hΦ M)
    (l : Fin (g + 1)) (j : Fin g)
    {q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 (0 + 2)).obj
      (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hq : (((PBordStrGamma.forgetColour B (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).app
      (1 : ℕ)).app (op (loopIndex 2 (zeroIndex 0)))).app (op ⦋0⦌) q = T.p l) :
    ∃ (hab : centre g j - halfWidth g ≤ centre g j + halfWidth g)
      (h₀ : ∀ s, (q.1.1 1).b 0 s ≤ centre g j - halfWidth g - T.ε)
      (h₁ : ∀ s, centre g j + halfWidth g + T.ε ≤ (q.1.1 1).a (Fin.last _) s)
      (q₃ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 (0 + 2)).obj
        (1 : ℕ)).obj (op (loopIndex 1 ((consFunctor 0).obj (⦋3⦌, zeroIndex 0))))) _⦋0⦌),
      q₃.1.1 = cutIntervals q.1.1 T.pos hab h₀ h₁ ∧ q₃.1.2 = q.1.2 ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 (0 + 2)).obj (1 : ℕ)).map
        (longCutFace (zeroIndex 0)).op).app (op ⦋0⦌) q₃ = q := by
  have hI : q.1.1 1 = (T.p l).1.1 1 := by rw [← hq]; rfl
  obtain ⟨hlo, hhi⟩ := T.cut_bounds j
  have he := eq_of_heq (T.p_intervals l 1)
  have h0 : ∀ s, (q.1.1 1).b 0 s ≤ centre g j - halfWidth g - T.ε := fun s => by
    rw [hI, he]
    show -4 + T.ε ≤ _
    linarith [T.le_one]
  have h1 : ∀ s, centre g j + halfWidth g + T.ε ≤ (q.1.1 1).a (Fin.last _) s := fun s => by
    rw [hI, he]
    show _ ≤ 4 - T.ε
    linarith [T.le_one]
  have hab : centre g j - halfWidth g ≤ centre g j + halfWidth g := by
    linarith [halfWidth_pos j]
  obtain ⟨γ, A, -, -, -, hmem⟩ := T.structured l
  have hc : ∀ z, height g lam (T.Ψ l z) = T.ts l.succ := fun z =>
    (T.range_eq l).le (mem_range_self z)
  exact ⟨hab, h0, h1, exists_cutRefinement q T.pos hab h0 h1 (tangents_forgetColour hq
    (tangents_surface (contDiff_height fun i => (M.lam_pos i).le) (T.smooth l)
      (T.mfderiv_injective l) hc (fun z hz => T.vary_slab l j _
        (by rw [hc, sub_self, abs_zero]; exact T.pos.le) hz)
      (T.support l) fun z v => ⟨_, hmem z v⟩))⟩

end Chains

end FusionFieldTheory.Handles.Tower
