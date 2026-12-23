/-
Grid position.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareUpright
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Grid position

Flat lower and upright upper axes in the square are carried by two shears to the centres of the
squares of a grid, so that every lower axis lies in a row and every upper one in a column.  Hence
moves lead from a diagram placed at the frame of the torus with axes off the first two grid
circles to one in grid position.

## Main definitions

* `FloerAnalysis.Link.IsGridPosition`: axes in the rows and columns of a grid.

## Main results

* `FloerAnalysis.Link.exists_gridPosition`: grid position is reached.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)
open FloerAnalysis.Grid (horizontal vertical squareCentre)

/-- Finitely many points of the interval are moved to the centres of as many equal parts, keeping
their order. -/
theorem exists_rankMove {n : ℕ} {r : Fin n → ℝ} (hr : Injective r) (hrI : ∀ i, r i ∈ Ioo 0 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (θ : ℝ → ℝ → ℝ), Manifold.IsSupportedFamily (Ioo 0 1) θ ∧
      ∀ i, θ 1 (r i) = ((σ i : ℝ) + 1 / 2) / n := by
  obtain ⟨θ, hθ, hθ1⟩ := exists_supportedFamily_monotone (p := r ∘ Tuple.sort r)
    (q := fun m : Fin n => ((m : ℝ) + 1 / 2) / n)
    ((Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective))
    (fun m m' hm => by
      have h : (m : ℝ) < (m' : ℝ) := by exact_mod_cast hm
      have hn : (0 : ℝ) < n := by exact_mod_cast m.pos
      show ((m : ℝ) + 1 / 2) / n < ((m' : ℝ) + 1 / 2) / n
      gcongr) (fun m => hrI _) fun m => by
      have hn : (0 : ℝ) < n := by exact_mod_cast m.pos
      have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast m.2
      exact ⟨by positivity, by rw [div_lt_one hn]; linarith⟩
  refine ⟨(Tuple.sort r)⁻¹, θ, hθ, fun i => ?_⟩
  have h := hθ1 ((Tuple.sort r)⁻¹ i)
  simpa only [comp_apply, ← Equiv.Perm.inv_def, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    using h

/-- Finitely many points of the interval lie in a closed band inside it. -/
theorem exists_band {n : ℕ} (r : Fin n → ℝ) (hrI : ∀ i, r i ∈ Ioo 0 1) :
    ∃ c d : ℝ, 0 < c ∧ d < 1 ∧ ∀ i, r i ∈ Icc c d := by
  set F : Finset ℝ := insert (1 / 2) (Finset.univ.image r)
  have hF : F.Nonempty := Finset.insert_nonempty _ _
  have hI : ∀ x ∈ F, x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hrI i
  have hm : ∀ i, r i ∈ F := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i))
  exact ⟨F.min' hF, F.max' hF, (hI _ (F.min'_mem hF)).1, (hI _ (F.max'_mem hF)).2,
    fun i => ⟨F.min'_le _ (hm i), F.le_max' _ (hm i)⟩⟩

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ}

/-- The axes `ξ`, `η` of a diagram on the surface of the frame `ι` lie in the rows and columns of a
grid: the pair `i` has its basepoint at the centre of the square `(χ i, ρ i)`, the lower axis at it
in the row `ρ i` and the upper one in the column `χ i`. -/
structure IsGridPosition {k : ℕ} (P : LinkPointed k) (e : P.D.Surface → M.carrier)
    (ι : AngleTorus → M.carrier) (π χ ρ : Equiv.Perm (Fin k)) (ξ η : Fin k → ℂ → P.D.Surface) :
    Prop where
  genus : P.D.genus = 1
  lower : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ
  upper : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η
  apply_w : ∀ i, e (P.w i) = ι (squareCentre k (χ i) (ρ i))
  apply_z : ∀ i, e (P.z (π i)) = ι (squareCentre k (χ i) (ρ (π i)))
  row : ∀ i, e '' (ξ i '' axisSeg) ⊆
    ι '' (squareChart '' {z | z ∈ unitSquare ∧ z.im * k = (ρ i : ℝ) + 1 / 2})
  col : ∀ i, e '' (η i '' axisSeg) ⊆
    ι '' (squareChart '' {z | z ∈ unitSquare ∧ z.re * k = (χ i : ℝ) + 1 / 2})

variable {N : SplittingNode M} {ι : AngleTorus → M.carrier} {s : OnComponents r}
  {L : Knot.Link (𝓡 3) M.carrier r} {k : ℕ} {comp : Fin k → Fin r} {π : Equiv.Perm (Fin k)}
  {α β : Fin k → ℂ → ℂ}

/-- A coordinate on a segment lies between those at the ends. -/
theorem apply_mem_Icc_of_mem_segment (f : ℂ →ₗ[ℝ] ℝ) {p q z : ℂ} {c d : ℝ}
    (hp : f p ∈ Icc c d) (hq : f q ∈ Icc c d) (hz : z ∈ segment ℝ p q) : f z ∈ Icc c d :=
  ((convex_Icc c d).linear_preimage f).segment_subset hp hq hz

/-- **Flat and upright axes go to grid position.** -/
theorem ReachesDrawing.exists_gridPosition_of_flat (hι : IsTorusFrame N ι)
    (h : ReachesDrawing s L N ι comp π α β) (hF : IsFlat π α Finset.univ)
    (hU : IsUpright π α β Finset.univ) :
    ∃ (P : LinkPointed k) (L' : Knot.Link (𝓡 3) M.carrier r) (e : P.D.Surface → M.carrier)
      (χ ρ : Equiv.Perm (Fin k)) (ξ η : Fin k → ℂ → P.D.Surface),
      LeadsTo s ⟨k, P, comp⟩ ∧ L.IsotopicB L' ∧
      P.IsPlacedFor L' comp N.middle.lowSide e ∧ IsGridPosition P e ι π χ ρ ξ η := by
  have hsub : ∀ i, α i (-1) ∈ unitSquare ∧ α i 1 ∈ unitSquare := fun i =>
    ⟨h.1.lower_subset i (mem_image_of_mem _ mem_axisSeg_ends.1),
      h.1.lower_subset i (mem_image_of_mem _ mem_axisSeg_ends.2)⟩
  have hu : ∀ i, (α (π i) (-1)).re = (α i 1).re ∧
      β i '' axisSeg = segment ℝ (α i 1) (α (π i) (-1)) := fun i =>
    ⟨(hU i (Finset.mem_univ i)).1.symm, (hU i (Finset.mem_univ i)).2⟩
  -- the shear of the abscissae
  obtain ⟨χ, θ, hθ, hθc⟩ := exists_rankMove hF.col fun i => (hsub i).2.1
  obtain ⟨c, d, hc, hd, hband⟩ := exists_band (fun i => (α i 1).im) fun i => (hsub i).2.2
  obtain ⟨Φ, hΦ, -, -, hΦe⟩ := exists_supportedFamily_fst hθ hc hd
  have h₁ := h.push hι hΦ
  have hbα : ∀ i, ∀ p ∈ α i '' axisSeg, Φ 1 p = ⟨θ 1 p.re, (α i 1).im⟩ := fun i p hp => by
    have e := hΦe 1 p.re p.im (hF.im_eq_of_mem hp ▸ hband i)
    rwa [Complex.eta, hF.im_eq_of_mem hp] at e
  have hbβ : ∀ i, ∀ p ∈ β i '' axisSeg, Φ 1 p = ⟨((χ i : ℝ) + 1 / 2) / k, p.im⟩ :=
    fun i p hp => by
      rw [(hu i).2] at hp
      have him := apply_mem_Icc_of_mem_segment Complex.imLm (hband i)
        (q := α (π i) (-1)) (by show (α (π i) (-1)).im ∈ _; rw [hF.im_eq]; exact hband _) hp
      have hre : p.re = (α i 1).re := by
        obtain ⟨a, b, -, -, hab, rfl⟩ := hp
        simp [(hu i).1, ← add_mul, hab]
      have e := hΦe 1 p.re p.im him
      rw [Complex.eta, hre, hθc] at e
      exact e
  -- the shear of the heights
  obtain ⟨ρ, σ, hσ, hσc⟩ := exists_rankMove hF.row fun i => (hsub i).2.2
  obtain ⟨c', d', hc', hd', hband'⟩ := exists_band (fun i : Fin k => ((χ i : ℝ) + 1 / 2) / k)
    fun i => by
      rw [← hθc i]
      exact hθ.mapsTo 1 (hsub i).2.1
  obtain ⟨Ψ, hΨ, hΨre, -, hΨe⟩ := exists_supportedFamily_snd hσ hc' hd'
  obtain ⟨hD, P, L', e, hs, hL, hP, hξ, hη⟩ := h₁.push hι hΨ
  obtain ⟨φ, hφ, hcc, -, hg⟩ := hι.exists_identification hP.toIsPlaced
  have hread : ∀ z, e (drawingChart e ι z) = ι (squareChart z) := fun z => by
    rw [hcc, ← hφ, comp_apply, φ.apply_symm_apply]
  have hα : ∀ i, ∀ p ∈ α i '' axisSeg,
      (Ψ 1 (Φ 1 p)).im = ((ρ i : ℝ) + 1 / 2) / k ∧ (Ψ 1 (Φ 1 p)).re = θ 1 p.re := fun i p hp => by
    rw [hbα i p hp]
    have hre : θ 1 p.re ∈ Icc c' d' := by
      rw [hF.image_eq] at hp
      have hz : θ 1 (α i (-1)).re ∈ Icc c' d' := by
        obtain ⟨m, rfl⟩ := π.surjective i
        rw [(hu m).1, hθc]; exact hband' m
      have hw : θ 1 (α i 1).re ∈ Icc c' d' := by rw [hθc]; exact hband' i
      have hm := strictMono_supportedFamily hθ 1
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      have hmem : (a • α i (-1) + b • α i 1).re ∈ segment ℝ (α i (-1)).re (α i 1).re :=
        ⟨a, b, ha, hb, hab, by simp⟩
      rw [segment_eq_uIcc] at hmem
      rcases le_total (α i (-1)).re (α i 1).re with hl | hl
      · rw [uIcc_of_le hl] at hmem
        exact ⟨hz.1.trans (hm.monotone hmem.1), (hm.monotone hmem.2).trans hw.2⟩
      · rw [uIcc_of_ge hl] at hmem
        exact ⟨hw.1.trans (hm.monotone hmem.1), (hm.monotone hmem.2).trans hz.2⟩
    rw [hΨe 1 _ _ hre]
    exact ⟨hσc i, rfl⟩
  have hβ : ∀ i, ∀ p ∈ β i '' axisSeg, (Ψ 1 (Φ 1 p)).re = ((χ i : ℝ) + 1 / 2) / k :=
    fun i p hp => by rw [hΨre, hbβ i p hp]
  have hk : ∀ i : Fin k, (k : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 i.pos.ne'
  refine ⟨P, L', e, χ, ρ, _, _, hs, hL, hP, hg, hξ, hη, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · rw [← hξ.right i, comp_apply, hread, ← squareChart_centre]
    refine congrArg (fun z => ι (squareChart z)) (Complex.ext ?_ ?_)
    · show (Ψ 1 (Φ 1 (α i 1))).re = _
      rw [(hα i _ (mem_image_of_mem _ mem_axisSeg_ends.2)).2, hθc]
    · exact (hα i _ (mem_image_of_mem _ mem_axisSeg_ends.2)).1
  · rw [← hξ.left (π i), comp_apply, hread, ← squareChart_centre]
    refine congrArg (fun z => ι (squareChart z)) (Complex.ext ?_ ?_)
    · show (Ψ 1 (Φ 1 (α (π i) (-1)))).re = _
      rw [(hα (π i) _ (mem_image_of_mem _ mem_axisSeg_ends.1)).2, (hu i).1, hθc]
    · exact (hα (π i) _ (mem_image_of_mem _ mem_axisSeg_ends.1)).1
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨hD.lower_subset i ⟨z, hz, rfl⟩, by
      show (Ψ 1 (Φ 1 (α i z))).im * k = _
      rw [(hα i _ (mem_image_of_mem _ hz)).1, div_mul_cancel₀ _ (hk i)]⟩, rfl⟩, (hread _).symm⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨hD.upper_subset i ⟨z, hz, rfl⟩, by
      show (Ψ 1 (Φ 1 (β i z))).re * k = _
      rw [hβ i _ (mem_image_of_mem _ hz), div_mul_cancel₀ _ (hk i)]⟩, rfl⟩, (hread _).symm⟩

/-- **Grid position is reached** from a diagram placed at the frame with axes off the first
horizontal and the first vertical circle. -/
theorem exists_gridPosition (hι : IsTorusFrame N ι) {P : LinkPointed k}
    {e : P.D.Surface → M.carrier} (h : P.IsPlacedFor L comp N.middle.lowSide e)
    {ξ η : Fin k → ℂ → P.D.Surface} (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    (hoff : Disjoint (e '' (axisSet ξ ∪ axisSet η))
      (ι '' (range (horizontal 1 0) ∪ range (vertical 1 0)))) :
    ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r)
      (L' : Knot.Link (𝓡 3) M.carrier r) (e' : Q.D.Surface → M.carrier)
      (π' χ ρ : Equiv.Perm (Fin k')) (ξ' η' : Fin k' → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧
      Q.IsPlacedFor L' comp' N.middle.lowSide e' ∧ IsGridPosition Q e' ι π' χ ρ ξ' η' := by
  obtain ⟨α, β, h₀⟩ := exists_reachesDrawing hι h hξ hη hoff
  obtain ⟨k', comp', π', α', β', h₁, hF, hU⟩ := h₀.exists_upright hι
  obtain ⟨Q, L', e', χ, ρ, ξ', η', hs, hL, hQ, hG⟩ := h₁.exists_gridPosition_of_flat hι hF hU
  exact ⟨k', Q, comp', L', e', π', χ, ρ, ξ', η', hs, hL, hQ, hG⟩

end FloerAnalysis.Link

end
