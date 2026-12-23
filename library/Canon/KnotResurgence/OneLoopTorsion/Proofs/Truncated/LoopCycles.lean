/-
The cycles of the cusp loops in the truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.CuspEdgeLoop
import Canon.Lemmas.SpineCalculus.OneLoop.ChainFlux

/-!
# A cusp loop and its edge loop

The crossings of a cusp loop, tensored with the null vector of its vertices, and the edge loop on
the truncation surface, tensored with the parallel section, differ by the boundary of the walls
between them: the ends of the walls cancel from step to step and inside every step.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_boundary_loopCrossings`: the two cycles are homologous.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

/-! ### The shapes of a wall -/

/-- The segment from the surface up to the first dimension of an order. -/
def riser (o : Perm (Fin 3)) : Shape 1 :=
  segShape (withZero (firstDim o)) (firstDim o) (by revert o; decide +kernel)

/-- The upper triangle of a wall. -/
def wallUpper (o : Perm (Fin 3)) : Shape 2 :=
  ⟨![withZero (firstTwo o), firstTwo o, firstDim o], by
    intro i j hij
    revert o i j
    decide +kernel⟩

/-- The lower triangle of a wall. -/
def wallLower (o : Perm (Fin 3)) : Shape 2 :=
  ⟨![withZero (firstTwo o), withZero (firstDim o), firstDim o], by
    intro i j hij
    revert o i j
    decide +kernel⟩

/-- The sides of a wall. -/
theorem select_wall (o : Perm (Fin 3)) :
    (wallUpper o).select (Fin.succAbove 0) (Fin.strictMono_succAbove 0) = lowShape o ∧
      (wallLower o).select (Fin.succAbove 0) (Fin.strictMono_succAbove 0) = riser o ∧
      (wallLower o).select (Fin.succAbove 1) (Fin.strictMono_succAbove 1) =
        (wallUpper o).select (Fin.succAbove 1) (Fin.strictMono_succAbove 1) ∧
      (wallLower o).select (Fin.succAbove 2) (Fin.strictMono_succAbove 2) = cuspSeg o ∧
      (wallUpper (o * swap 0 1)).select (Fin.succAbove 2) (Fin.strictMono_succAbove 2) =
        (wallUpper o).select (Fin.succAbove 2) (Fin.strictMono_succAbove 2) := by
  revert o
  decide +kernel

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (V : VertexLift T)

/-- The wall between the two segments at a side and those below them on the surface. -/
def sideWall (x : Flag T) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI 2 :=
  (chainHom hI γ ρ (wallUpper sideOrder) x - chainHom hI γ ρ (wallLower sideOrder) x) -
    (chainHom hI γ ρ (wallUpper (sideOrder * swap 0 1)) x -
      chainHom hI γ ρ (wallLower (sideOrder * swap 0 1)) x)

/-- The two segments on the surface below those at a side. -/
def cuspPair (x : Flag T) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI 1 :=
  chainHom hI γ ρ (cuspSeg sideOrder) x - chainHom hI γ ρ (cuspSeg (sideOrder * swap 0 1)) x

/-- The boundary of a wall. -/
theorem boundaryHom_sideWall (x : Flag T) (u : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 1 (sideWall hI γ ρ x u) =
      segPair hI γ ρ sideOrder x u - cuspPair hI γ ρ x u -
        (chainHom hI γ ρ (riser sideOrder) x u -
          chainHom hI γ ρ (riser (sideOrder * swap 0 1)) x u) := by
  have hb : ∀ c : Shape 2, boundaryHom hI γ ρ 1 (chainHom hI γ ρ c x u) =
      chainHom hI γ ρ (c.select (Fin.succAbove 0) (Fin.strictMono_succAbove 0)) x u -
        chainHom hI γ ρ (c.select (Fin.succAbove 1) (Fin.strictMono_succAbove 1)) x u +
        chainHom hI γ ρ (c.select (Fin.succAbove 2) (Fin.strictMono_succAbove 2)) x u := fun c => by
    refine (twistedBoundary_mulVec_chainAt hI γ ρ c x u).trans ?_
    rw [Fin.sum_univ_three]
    simp [chainHom, sub_eq_add_neg]
  obtain ⟨a0, a1, a2, a3, a4⟩ := select_wall sideOrder
  obtain ⟨b0, b1, b2, b3, -⟩ := select_wall (sideOrder * swap 0 1)
  simp only [sideWall, cuspPair, segPair, LinearMap.sub_apply, map_sub, hb, a0, a1, a2, a3, a4,
    b0, b1, b2, b3]
  abel

variable (L : T.CuspLoop)

/-- The flag at which a step is entered. -/
abbrev entryFlag (k : Fin (L.n + 1)) : Flag T :=
  ((L.step k).1, (L.step k).2 * swap 2 3)

/-- The null vectors of successive steps correspond. -/
theorem adjointMatrixHom_mulVec_flagVec_step (k : Fin (L.n + 1)) :
    Hyperbolic.adjointMatrixHom (V.sideMat (L.step k).1 ((L.step k).2 3)) *ᵥ
        flagVec V (L.step k) = flagVec V (L.step (k + 1)) := by
  rw [adjointMatrixHom_mulVec_flagVec]
  have h1 : (L.step (k + 1)).1 = (T.neighbourSide (L.step k).1 ((L.step k).2 3)).1 :=
    congrArg Prod.fst (L.tet_step_succ k)
  simp [flagVec, crossFlag, ← h1, L.vertex_step_succ k]

variable {V}
  (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

/-- The image of the crossings of a loop, step by step. -/
theorem faceHom_faceVec_loopCrossings :
    faceHom hI γ ρ V (V.faceVec (loopCrossings T ℂ L)) = ∑ k,
      (segPair hI γ ρ sideOrder (L.step k) (flagVec V (L.step k)) -
        segPair hI γ ρ sideOrder (entryFlag L k) (flagVec V (L.step k))) := by
  classical
  have hone : ∀ (t : T.Tet) (π : Perm (Fin 4)),
      V.faceVec (crossOut T ℂ t (π 3) (π 0)) = V.crossVec t (π 3) (flagVec V (t, π)) := by
    intro t π
    have e : crossChain t (π 3) (Pi.single (π 0) 1) = crossOut T ℂ t (π 3) (π 0) := by
      simp [crossChain, Pi.single_apply, ite_smul]
    rw [← e, V.faceVec_crossChain _ _ (Pi.single_eq_of_ne (π.injective.ne (by decide)) _)]
    simp [flagVec, Pi.single_apply, ite_smul]
  have hterm : ∀ k, faceHom hI γ ρ V
      (V.faceVec (crossOut T ℂ (L.step k).1 ((L.step k).2 3) ((L.step k).2 0))) =
        segPair hI γ ρ sideOrder (L.step k) (flagVec V (L.step k)) -
          segPair hI γ ρ sideOrder (entryFlag L (k + 1)) (flagVec V (L.step (k + 1))) := by
    intro k
    rw [hone, faceHom_crossVec, show ((L.step k).1, (L.step k).2) = L.step k from rfl,
      adjointMatrixHom_mulVec_flagVec_step, ← L.tet_step_succ k,
      ← segPair_sideOrder_eq hI γ ρ (L.step k).1 (L.step k).2,
      segPair_sideOrder_eq hI γ ρ (L.step (k + 1)).1 ((L.step (k + 1)).2 * swap 2 3)]
    simp [Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide]
  simp only [loopCrossings, map_sum, hterm, sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))
    fun k => segPair hI γ ρ sideOrder (entryFlag L k) (flagVec V (L.step k))

include hρ in
/-- The ends of the walls cancel around the loop. -/
theorem sum_riser_eq :
    ∑ k, (chainHom hI γ ρ (riser sideOrder) (L.step k) (flagVec V (L.step k)) -
        chainHom hI γ ρ (riser (sideOrder * swap 0 1)) (L.step k) (flagVec V (L.step k))) =
      ∑ k, (chainHom hI γ ρ (riser sideOrder) (entryFlag L k) (flagVec V (L.step k)) -
        chainHom hI γ ρ (riser (sideOrder * swap 0 1)) (entryFlag L k)
          (flagVec V (L.step k))) := by
  have hd : ((riser sideOrder).1 0).1 = {0, 2} ∧
      ((riser (sideOrder * swap 0 1)).1 0).1 = {0, 3} := by decide +kernel
  have h3 : ∀ k, chainHom hI γ ρ (riser (sideOrder * swap 0 1)) (entryFlag L k)
      (flagVec V (L.step k)) =
        chainHom hI γ ρ (riser (sideOrder * swap 0 1)) (L.step k) (flagVec V (L.step k)) := fun k =>
    chainAt_sameTet hI γ ρ _ (π := (L.step k).2) (fun d hd' i =>
      levels_mul_swap _ d (hd.2 ▸ hd') i) _
  have h2 : ∀ k, chainHom hI γ ρ (riser sideOrder) (L.step k) (flagVec V (L.step k)) =
      chainHom hI γ ρ (riser sideOrder) (entryFlag L (k + 1)) (flagVec V (L.step (k + 1))) := by
    intro k
    obtain ⟨h1, hb⟩ := Prod.ext_iff.1 (L.tet_step_succ k)
    refine (chainAt_crossFlag hI γ ρ hρ (riser sideOrder) (by rw [hd.1]; decide) (L.step k)
        _).trans ?_
    rw [adjointMatrixHom_mulVec_flagVec_step,
      show crossFlag (L.step k) = ((L.step (k + 1)).1, (crossFlag (L.step k)).2) from
        Prod.ext h1.symm rfl]
    refine chainAt_sameTet hI γ ρ _ (fun d hd' i => ?_) _
    refine levels_eq_of_ends _ _ ?_ ?_ d (by rw [hd.1] at hd'; simp at hd' ⊢; tauto) i
    · simp [crossFlag, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        L.vertex_step_succ k]
    · rw [crossFlag_apply_three]
      simpa [Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide] using hb.symm
  simp only [sum_sub_distrib, h3, h2]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))
    fun k => chainHom hI γ ρ (riser sideOrder) (entryFlag L k) (flagVec V (L.step k))

include hρ in
/-- The chain of the edge loop, step by step. -/
theorem edgeLoopChain_loopVertex :
    (triangulation hI).edgeLoopChain (loopVertex L) (cuspSection hI γ ρ V) = ∑ k,
      (cuspPair hI γ ρ (L.step k) (flagVec V (L.step k)) -
        cuspPair hI γ ρ (entryFlag L k) (flagVec V (L.step k))) := by
  classical
  have hvec : ∀ k j, flagVec V (loopFlag L k j) = flagVec V (L.step k) := fun k j => by
    rw [flagVec, (loopFlag_apply_zero L k j).1, (loopFlag_apply_zero L k j).2]
    rfl
  have hterm : ∀ (q : (triangulation hI).Simplex 1 × Fin 3) (k : Fin (L.n + 1)) (j : Fin 4),
      (if q.1.1 = {loopVertex L ((loopIndex L).symm (k, j)),
          loopVertex L ((loopIndex L).symm (k, j) + 1)} then
        (if loopVertex L ((loopIndex L).symm (k, j)) <
            loopVertex L ((loopIndex L).symm (k, j) + 1) then (1 : ℂ) else -1) *
          cuspSection hI γ ρ V (q.1.vertex 0) q.2
      else 0) = (if loopFrom j = 0 then (1 : ℂ) else -1) *
        chainHom hI γ ρ (loopShape j) (loopFlag L k j) (flagVec V (L.step k)) q := by
    intro q k j
    rw [loopVertex_pair]
    by_cases hq : q.1.1 = (cellAt (loopShape j) (loopFlag L k j)).support
    · have hv : q.1.vertex 0 =
          number T ((cellAt (loopShape j) (loopFlag L k j)).vertex 0) := by
        rw [← orderEmbOfFin_support]
        simp only [TriangulationB.Simplex.vertex, hq]
      have hmono : number T ((cellAt (loopShape j) (loopFlag L k j)).vertex 0) <
          number T ((cellAt (loopShape j) (loopFlag L k j)).vertex 1) :=
        strictMono_number_vertex (cellAt (loopShape j) (loopFlag L k j)) (by decide)
      rw [if_pos hq, hv, vertex_cellAt, cuspSection_number hI γ ρ hρ (zero_mem_loopShape j 0),
        hvec, chainHom, LinearMap.coe_mk, AddHom.coe_mk, chainAt, if_pos hq,
        loopVertex_add_one, loopVertex, Equiv.apply_symm_apply]
      rcases (by decide : ∀ j, loopFrom j = 0 ∨ loopFrom j = 1) j with e | e <;>
        simp [e, hmono, hmono.not_gt]
    · simp [chainHom, chainAt, hq]
  funext q
  simp only [TriangulationB.edgeLoopChain, Finset.sum_apply]
  rw [← (loopIndex L).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hterm q, Fin.sum_univ_four, cuspPair, LinearMap.sub_apply, Pi.sub_apply]
  simp [loopShape, loopFlag, loopFrom, entryFlag]
  ring

include hρ in
/-- **A cusp loop is its edge loop**: the image of its crossings and its edge loop, tensored with
the parallel section, differ by a boundary. -/
theorem exists_boundary_loopCrossings :
    ∃ w, inclMatrix hI γ ρ V 1 *ᵥ V.faceVec (loopCrossings T ℂ L) -
        (triangulation hI).edgeLoopChain (loopVertex L) (cuspSection hI γ ρ V) =
      (triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 1 *ᵥ w := by
  refine ⟨∑ k, (sideWall hI γ ρ (L.step k) (flagVec V (L.step k)) -
    sideWall hI γ ρ (entryFlag L k) (flagVec V (L.step k))), ?_⟩
  show _ = boundaryHom hI γ ρ 1 _
  rw [inclMatrix_one_mulVec, faceHom_faceVec_loopCrossings,
    edgeLoopChain_loopVertex hI γ ρ L hρ]
  simp only [map_sum, map_sub, boundaryHom_sideWall]
  have hr := sum_riser_eq hI γ ρ L hρ
  simp only [sum_sub_distrib] at hr ⊢
  linear_combination (norm := abel) hr

end SpineCalculus.OneLoop.Truncated

end
