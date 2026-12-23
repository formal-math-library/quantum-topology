/-
Lemmas only: the hits of curves with the chain of the zero section, for a plane circle.
-/
import Canon.Lemmas.BareCurves.Brane.Sheets
import Canon.Lemmas.BareCurves.Disc.Area
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.BareCurves.PhaseRoom
import Canon.Lemmas.BareCurves.SumHits
import Canon.Lemmas.BareCurves.ZeroTurns
import Canon.Lemmas.Manifold.SignedZeros.Difference
import Canon.Lemmas.Manifold.SignedZeros.Graph

/-!
# Hits with the vertical chain

The chain of the zero section consists of the covectors `c e₃` and `-c e₃`.  A curve with boundary
on the conormal of a plane circle that stays above the plane `y₃ = 0` meets it where the plane part
of its covectors vanishes.  So the number of hits is the number of turns along the boundary, which
the area determines.

## Main result

* `BareCurves.exists_sheetHits_eq_circle`
-/

open Function KnotContact Manifold Metric Set SignedZeros SkeinCount SkeinsOnBranes.Flat Topology
open Homfly (shadow)
open SkeinsOnBranes (IsBoundaryLoops)
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The thickened disc. -/
private abbrev U : Opens (EuclideanSpace ℝ (Fin 3)) := thickening (ball 0 (1 / 2))

/-- The vertical covectors. -/
private def up (_ : Space) : Space := !₂[0, 0, 1]

/-- The chain. -/
private def chain : wall U ⊕ wall U → Phase := Sum.elim (zeroSheet up) (zeroSheet (-up))

/-- The coordinates of the chain. -/
private def coord : Phase →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.1 0, q.1 1, q.1 2, q.2 2]
      map_add' := fun r s => by ext i; fin_cases i <;> simp
      map_smul' := fun a r => by ext i; fin_cases i <;> simp }

/-- The values of the difference of a curve and the chain. -/
private def change : Room →L[ℝ] Room :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => (!₂[-r.2 0, -r.1 0], !₂[-r.2 1, -r.1 1, -r.2 2, r.2 3])
      map_add' := fun r s => by ext i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun a r => by ext i <;> fin_cases i <;> simp }

private theorem det_change_ne_zero : change.det ≠ 0 := fun h => by
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 h (LinearMap.ker_eq_bot'.2 fun r hr => ?_)
  have h1 (i : Fin 2) : (change r).1 i = 0 := congrArg (fun r : Room => r.1 i) hr
  have h2 (i : Fin 4) : (change r).2 i = 0 := congrArg (fun r : Room => r.2 i) hr
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h2 0
  have h6 := h2 1
  have h7 := h2 2
  have h8 := h2 3
  simp [change] at h3 h4 h5 h6 h7 h8
  ext i <;> fin_cases i <;> assumption

/-- The reflection that exchanges the sheets. -/
private def turn : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, v 2, -v 3]
      map_add' := fun r s => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a r => by ext i; fin_cases i <;> simp }

private theorem det_turn : turn.det = -1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis turn.toLinearMap =
        Matrix.diagonal ![1, 1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, turn]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    h, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- The points of the thickened disc. -/
private theorem mem_U {p : EuclideanSpace ℝ (Fin 3)} : p ∈ U ↔ ‖shadow p‖ < 1 / 2 := by
  change shadow p ∈ interior (ball 0 (1 / 2)) ↔ _
  rw [isOpen_ball.interior_eq, mem_ball_zero_iff]

private theorem mem_interior_wall {p : wall U} :
    p ∈ (𝓡∂ 4).interior (wall U) ↔ 0 < p.1.1 0 := by
  rw [← ModelWithCorners.compl_boundary, ModelWithCorners.boundary_open, mem_compl_iff,
    mem_preimage, mem_boundary_iff]
  exact p.1.2.lt_iff_ne'.symm

/-- The point of a sheet with the height `t` over the point `x`. -/
private def sheetPoint (q : ℝ × Space) : wall U :=
  ⟨aboveEdge q.1 (discInverse q.2), by
    show edgeInv _ ∈ U
    rw [edgeInv_aboveEdge]
    exact mem_U.2 (norm_shadow_discInverse_lt _)⟩

private theorem continuous_sheetPoint : Continuous sheetPoint :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((edgeLinear.continuous.comp (contDiff_discInverse.continuous.comp continuous_snd)).add
      (continuous_fst.abs.smul continuous_const)) _) _

private theorem sheetPoint_eq (p : wall U) : sheetPoint (p.1.1 0, discPoint (edgeInv p.1)) = p := by
  refine Subtype.ext ?_
  show aboveEdge (p.1.1 0) (discInverse (discPoint (edgeInv p.1))) = p.1
  rw [discInverse_discPoint (mem_U.1 p.2), aboveEdge_edgeInv]

private theorem height_sheetPoint (q : ℝ × Space) : (sheetPoint q).1.1 0 = |q.1| := by
  simp [sheetPoint, aboveEdge, edgeLinear_apply]

private theorem zeroSheet_sheetPoint (ξ : Space → Space) (q : ℝ × Space) :
    zeroSheet ξ (sheetPoint q) = (q.2, |q.1| • ξ q.2) := by
  have h1 : discPoint (edgeInv (sheetPoint q).1) = q.2 := by
    rw [sheetPoint, edgeInv_aboveEdge, discPoint_discInverse]
  rw [zeroSheet, h1, height_sheetPoint]

/-- **The orientation of the sheets.** -/
private theorem exists_sign : ∃ e : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    (e = Manifold.Orientation.euclidean 4 ∨ e = -Manifold.Orientation.euclidean 4) ∧
      ∀ p : wall U, 0 < p.1.1 0 →
        (halfOrientation.restrictOpens (wall U)).PreservesAt e (coord ∘ zeroSheet up) p ∧
        (halfOrientation.restrictOpens (wall U)).PreservesAt (-e) (coord ∘ zeroSheet (-up)) p := by
  have hΨ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (coord ∘ zeroSheet up : wall U → _) :=
    coord.contDiff.contMDiff.comp (contMDiff_zeroSheet (fun _ => mem_U.1) contDiff_const)
  have hc : IsPreconnected {p : wall U | 0 < p.1.1 0} := by
    have h1 : sheetPoint '' (Ioi 0 ×ˢ univ) = {p : wall U | 0 < p.1.1 0} := by
      ext p
      refine ⟨?_, fun hp => ⟨(p.1.1 0, discPoint (edgeInv p.1)), ⟨hp, trivial⟩, sheetPoint_eq p⟩⟩
      rintro ⟨q, hq, rfl⟩
      exact (abs_pos.2 (ne_of_gt hq.1)).trans_eq (height_sheetPoint q).symm
    exact h1 ▸ ((convex_Ioi (0 : ℝ)).prod convex_univ).isPreconnected.image _
      continuous_sheetPoint.continuousOn
  have hl (p : wall U) (hp : 0 < p.1.1 0) : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞
      (coord ∘ zeroSheet up) p := by
    let α (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
      edgeLinear (discInverse !₂[v 0, v 1, v 2]) + v 3 • EuclideanSpace.single 0 1
    have hα : ContDiff ℝ ∞ α := (edgeLinear.contDiff.comp (contDiff_discInverse.comp
      (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop))).add (by fun_prop)
    have h1 (p : wall U) : α (coord (zeroSheet up p)) = p.1.1 := by
      have h2 : !₂[coord (zeroSheet up p) 0, coord (zeroSheet up p) 1, coord (zeroSheet up p) 2] =
          discPoint (edgeInv p.1) := by
        ext i
        fin_cases i <;> rfl
      have h3 : coord (zeroSheet up p) 3 = |p.1.1 0| := by
        rw [abs_of_nonneg p.1.2]
        simp [coord, zeroSheet, up]
      refine Eq.trans ?_ (congrArg Subtype.val (aboveEdge_edgeInv p.1))
      simp only [α, h2, h3, discInverse_discPoint (mem_U.1 p.2)]
      rfl
    have h2 := (hα.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp p
      (hΨ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡∂ 4) (𝓡 4) (fun p : wall U => p.1.1) p _ :=
      hasMFDerivAt_wall (g := id) (hasFDerivAt_id _)
    have h4 := hasMFDerivAt_unique h2 ((funext h1 : α ∘ coord ∘ zeroSheet up = _) ▸ h3)
    let M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡∂ 4) (𝓡 4) (coord ∘ zeroSheet up) p
    have h5 : Injective M := fun v w h => by
      have h6 (v) : fderiv ℝ α (coord (zeroSheet up p)) (M v) = v := DFunLike.congr_fun h4 v
      rw [← h6 v, ← h6 w, h]
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (mem_interior_wall.2 hp)
      (.of_forall hΨ) ⟨h5, LinearMap.injective_iff_surjective (f := M.toLinearMap).1 h5⟩
  have hR (v) : (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      turn v := Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ (by
    rw [turn.fderiv, det_turn]
    norm_num)
  have hd (v) : MDifferentiableAt (𝓡 4) (𝓡 4) turn v :=
    turn.differentiableAt.mdifferentiableAt
  have h1 : coord ∘ zeroSheet (-up) = turn ∘ coord ∘ zeroSheet (U := U) up := by
    ext p i
    fin_cases i <;> simp [coord, turn, zeroSheet]
  rw [h1]
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (halfOrientation.restrictOpens (wall U)) (Manifold.Orientation.euclidean 4) (n := ∞) (by simp)
    hc hl with h | h
  · exact ⟨_, .inl rfl, fun p hp => ⟨h p hp,
      (hR _).comp (h p hp) (hd _) (hΨ.mdifferentiableAt (by simp))⟩⟩
  · exact ⟨_, .inr rfl, fun p hp => ⟨h p hp, (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (hR _)).comp (h p hp) (hd _) (hΨ.mdifferentiableAt (by simp))⟩⟩

/-- The point of the chain with given coordinates. -/
private def chainPoint (δ : ℤˣ) (v : EuclideanSpace ℝ (Fin 4)) : wall U ⊕ wall U :=
  (if δ = 1 then Sum.inl else Sum.inr) (sheetPoint (v 3, !₂[v 0, v 1, v 2]))

private theorem chainPoint_coord {δ : ℤˣ} {w : wall U ⊕ wall U}
    (hw : 0 < ((δ : ℤ) : ℝ) * (chain w).2 2) : chainPoint δ (coord (chain w)) = w := by
  rcases w with p | p <;> rcases Int.units_eq_one_or δ with rfl | rfl
  · have h1 : sheetPoint (coord (chain (.inl p)) 3, !₂[coord (chain (.inl p)) 0,
        coord (chain (.inl p)) 1, coord (chain (.inl p)) 2]) = p := by
      refine Eq.trans (congrArg sheetPoint (Prod.ext ?_ ?_)) (sheetPoint_eq p)
      · simp [chain, coord, zeroSheet, up]
      · ext i
        fin_cases i <;> rfl
    simpa [chainPoint] using h1
  · simp [chain, zeroSheet, up] at hw
    exact absurd hw p.1.2.not_gt
  · simp [chain, zeroSheet, up] at hw
    exact absurd hw p.1.2.not_gt
  · have h1 : sheetPoint (coord (chain (.inr p)) 3, !₂[coord (chain (.inr p)) 0,
        coord (chain (.inr p)) 1, coord (chain (.inr p)) 2]) = p := by
      refine Eq.trans (congrArg sheetPoint (Prod.ext (y := (-p.1.1 0, discPoint (edgeInv p.1)))
        ?_ ?_)) (Eq.trans ?_ (sheetPoint_eq p))
      · simp [chain, coord, zeroSheet, up]
      · ext i
        fin_cases i <;> rfl
      · simp [sheetPoint, aboveEdge]
    simpa [chainPoint] using h1

private theorem coord_chainPoint {δ : ℤˣ} {v : EuclideanSpace ℝ (Fin 4)}
    (hv : 0 < ((δ : ℤ) : ℝ) * v 3) : coord (chain (chainPoint δ v)) = v := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · have h1 : 0 < v 3 := by simpa using hv
    rw [chainPoint, if_pos rfl, chain, Sum.elim_inl, zeroSheet_sheetPoint, abs_of_pos h1]
    ext i
    fin_cases i <;> simp [coord, up]
  · have h1 : v 3 < 0 := by simpa using hv
    rw [chainPoint, if_neg (by decide), chain, Sum.elim_inr, zeroSheet_sheetPoint, abs_of_neg h1]
    ext i
    fin_cases i <;> simp [coord, up]

private theorem contMDiff_chain : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ chain :=
  .sumElim (contMDiff_zeroSheet (fun _ => mem_U.1) contDiff_const)
    (contMDiff_zeroSheet (fun _ => mem_U.1) contDiff_const.neg)

private theorem contMDiff_coord_chain :
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (coord ∘ chain) :=
  coord.contDiff.contMDiff.comp contMDiff_chain

private theorem mem_interior_chain {δ : ℤˣ} {w : wall U ⊕ wall U}
    (hw : 0 < ((δ : ℤ) : ℝ) * (chain w).2 2) : w ∈ (𝓡∂ 4).interior (wall U ⊕ wall U) := by
  have h1 (p : wall U) (hp : p.1.1 0 ≠ 0) : (𝓡∂ 4).IsInteriorPoint p :=
    mem_interior_wall.2 (p.1.2.lt_of_ne' hp)
  rcases w with p | p
  · exact ModelWithCorners.interiorPoint_inl p (h1 p fun h => by simp [chain, zeroSheet, h] at hw)
  · exact ModelWithCorners.interiorPoint_inr p (h1 p fun h => by simp [chain, zeroSheet, h] at hw)

/-- The orientation of the chain in its coordinates. -/
private theorem exists_jacobianSign : ∃ s : ℤˣ, ∀ κ, IsInsideAtlas
    ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U))) κ →
      ∀ (w : (𝓡∂ 4).interior (wall U ⊕ wall U)) (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * (chain w).2 2 →
        jacobianSign κ (fun w => coord (chain w)) w = s * δ := by
  obtain ⟨e, he, h⟩ := exists_sign
  have key {w : wall U ⊕ wall U} {δ : ℤˣ} (hw : 0 < ((δ : ℤ) : ℝ) * (chain w).2 2) :
      ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens
        (wall U))).PreservesAt (if δ = 1 then e else -e) (coord ∘ chain) w := by
    rcases w with p | p <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp [chain, zeroSheet, up] at hw
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (h p hw).1
    · exact absurd hw p.1.2.not_gt
    · exact absurd hw p.1.2.not_gt
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (h p hw).2
  rcases he with rfl | rfl
  · refine ⟨1, fun κ hκ w δ hw => ?_⟩
    have h1 := hκ.jacobianSign_eq (contMDiff_coord_chain w)
    rcases Int.units_eq_one_or δ with rfl | rfl
    · exact h1.1 (key hw)
    · exact h1.2 (key hw)
  · refine ⟨-1, fun κ hκ w δ hw => ?_⟩
    have h1 := hκ.jacobianSign_eq (contMDiff_coord_chain w)
    rcases Int.units_eq_one_or δ with rfl | rfl
    · exact h1.2 (key hw)
    · have h2 := key hw
      rw [if_neg (by decide), Manifold.Orientation.neg_neg] at h2
      exact h1.1 h2

/-- A surface above or below the plane hits the chain where the plane part of its covectors
vanishes. -/
private theorem exists_hasHits_chain : ∃ ε : ℤˣ, ∀ {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → Phase} {κ n},
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u → ∀ δ : ℤˣ, (∀ p, 0 < ((δ : ℤ) : ℝ) * (u p).2 2) →
      IsInsideAtlas (BorderedRiemannSurface.orientation S) κ →
        HasZeroNumber κ univ (fun p => !₂[(u p).2 0, (u p).2 1]) n →
          HasHits ((halfOrientation.restrictOpens (wall U)).sum
            (halfOrientation.restrictOpens (wall U))) univ (phaseRoom ∘ u) (phaseRoom ∘ chain)
              (ε * δ * n) := by
  obtain ⟨s, hs⟩ := exists_jacobianSign
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, (SignType.sign change.det : ℤ) = c := by
    rcases det_change_ne_zero.lt_or_gt with h | h
    exacts [⟨-1, by rw [sign_neg h]; rfl⟩, ⟨1, by rw [sign_pos h]; rfl⟩]
  refine ⟨c * s, fun {S _ _ _ u κ n} hu δ hδ hκ h => ?_⟩
  obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas
    ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
  have hus : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun p => coord (u p) := coord.contDiff.contMDiff.comp hu
  have hV : IsOpen {w : (𝓡∂ 4).interior (wall U ⊕ wall U) |
      0 < ((δ : ℤ) : ℝ) * (chain w).2 2} := by
    have h1 := contMDiff_chain.continuous
    exact isOpen_lt continuous_const (by fun_prop)
  have hz : Continuous fun p : (𝓡∂ 2).interior S => !₂[(u p).2 0, (u p).2 1] := by
    have h1 := hu.continuous
    fun_prop
  have h0 (p : S) : ∃ w : (𝓡∂ 4).interior (wall U ⊕ wall U),
      0 < ((δ : ℤ) : ℝ) * (chain w).2 2 ∧ coord (chain w) = coord (u p) := by
    have h1 := coord_chainPoint (δ := δ) (v := coord (u p)) (hδ p)
    have h2 : 0 < ((δ : ℤ) : ℝ) * (chain (chainPoint δ (coord (u p)))).2 2 :=
      (hδ p).trans_eq (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => ((δ : ℤ) : ℝ) * v 3) h1.symm)
    exact ⟨⟨_, mem_interior_chain h2⟩, h2, h1⟩
  have : Nonempty ((𝓡∂ 4).interior (wall U ⊕ wall U)) :=
    ⟨⟨.inl (sheetPoint (1, 0)), ModelWithCorners.interiorPoint_inl _ (mem_interior_wall.2 (by
      simp [height_sheetPoint]))⟩⟩
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : SignType, (σ : ℤ) = s * δ ∧ σ ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩]
  have h1 := IsOrientedAtlas.hasZeroNumber_graph
    (z := fun p : (𝓡∂ 2).interior S => !₂[(u p).2 0, (u p).2 1])
    (ψ := fun p : (𝓡∂ 2).interior S => coord (u p))
    (ψ₀ := fun w : (𝓡∂ 4).interior (wall U ⊕ wall U) => coord (chain w))
    hκ.isOrientedAtlas hκ'.isOrientedAtlas isOpen_univ hV hz.continuousOn
    (fun p _ => hκ.smoothAt (hus p)) (fun w _ => hκ'.smoothAt (contMDiff_coord_chain w))
    (fun w hw => (hs κ' hκ' w δ hw).trans hσ.symm) hσ0 (fun w hw w' hw' h =>
      Subtype.ext ((chainPoint_coord hw).symm.trans
        ((congrArg (chainPoint δ) h).trans (chainPoint_coord hw')))) (fun p _ _ => h0 p) h
  refine ⟨κ, κ', hκ, hκ', ?_⟩
  have h2 := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_clm_apply h1
    (B := fun _ => change) (s := SignType.sign change.det) (fun _ _ => contDiffAt_const)
    (fun _ _ => rfl) (sign_ne_zero.2 det_change_ne_zero)
  have h3 (p : S) (w : wall U ⊕ wall U) : change (!₂[(u p).2 0, (u p).2 1],
      coord (chain w) - coord (u p)) = phaseRoom (u p) - phaseRoom (chain w) := by
    rcases w with w | w <;> ext i <;> fin_cases i <;>
      simp [change, coord, phaseRoom, chain, zeroSheet, up] <;> ring
  rw [hc, hσ, ← mul_assoc, ← mul_assoc] at h2
  refine (Units.val_mul c s).symm ▸ (h2.congr fun r _ => h3 r.1 r.2).mono (subset_univ _)
    fun r _ h4 => ⟨trivial, ?_⟩
  have h5 := sub_eq_zero.1 (congrArg (fun r : Room => r.2 3) h4)
  exact (hδ r.1).trans_eq (congrArg _ (neg_injective h5))

/-- **The number of hits** of a curve above the plane and one below it with the chain of the zero
section: one for each turn of the covectors along the boundary, with different signs. -/
theorem exists_sheetHits_eq_circle : ∃ ε : ℤˣ, ∀ β > 0, ∀ u v : BareMap (range (circleBrane β)),
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ v.toFun →
      (∀ p, 0 < (u.toFun p).2 2) → (∀ p, (v.toFun p).2 2 < 0) → ∀ k l : ℤ,
        area u phase = k * (2 * Real.pi * β) → area v phase = l * (2 * Real.pi * β) →
          sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => !₂[0, 0, 1])
            (zeroSheet (-fun _ => !₂[0, 0, 1])) (u.sum v).toFun = ε * (k - l) := by
  obtain ⟨ε, h⟩ := exists_hasHits_chain
  refine ⟨ε, fun β hβ u v hu hv hu' hv' k l hk hl => ?_⟩
  have key (w : BareMap (range (circleBrane β))) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ w.toFun)
      (δ : ℤˣ) (hδ : ∀ p, 0 < ((δ : ℤ) : ℝ) * (w.toFun p).2 2) (k : ℤ)
      (hk : area w phase = k * (2 * Real.pi * β)) :
      HasHits ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens
        (wall U))) univ (phaseRoom ∘ w.toFun) (phaseRoom ∘ chain) (ε * δ * k) := by
    obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
      (BorderedRiemannSurface.orientation w.carrier) fun _ => rfl
    obtain ⟨m, hm, ha⟩ := exists_hasWinding_circle hβ hw
      (fun p _ h => by simpa [h] using hδ p) hγ
    obtain rfl : ∑ j, m j = k := Int.cast_injective (α := ℝ)
      (mul_right_cancel₀ (by positivity) (ha.symm.trans hk))
    obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation w.carrier)
    have hc : Continuous w.toFun := hw.continuous
    have h1 (i) : Continuous fun p => (w.toFun p).2 i := by fun_prop
    exact h hw δ hδ hκ (hasZeroNumber_eq_sum hγ hκ
      (Complex.equivRealProdCLM.symm.continuous.comp ((h1 0).prodMk (h1 1))) hm)
  have h1 := (key u hu 1 (by simpa using hu') k hk).sumElim
    (key v hv (-1) (by simpa using hv') l hl)
  rw [← Sum.comp_elim] at h1
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  have h2 : Continuous phaseRoom := hT ▸ T.continuous
  refine (h1.hitNumber_eq isOpen_univ
    (h2.comp (hu.continuous.sumElim hv.continuous)).continuousOn
    (h2.comp contMDiff_chain.continuous)).trans ?_
  push_cast
  ring

end BareCurves
