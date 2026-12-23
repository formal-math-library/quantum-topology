/-
Lemmas only: the derivative of a chain at its boundary.
-/
import Canon.Lemmas.BareCurves.ChainHits
import Canon.Lemmas.BareCurves.EdgeDirections

/-!
# Chains at their boundary

At a boundary point the derivative of a chain is given by the threefold and by the direction in
which the chain leaves it.

## Main results

* `BareCurves.IsWall.exists_frame`: an oriented frame of the chain with these directions.
* `BareCurves.ChainSystem.exists_hasMFDerivAt`: the derivative in this frame, for a path of times.
-/

open Filter Manifold Metric Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

section Wall

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : W → Room} {U : Opens R3}
  {j : U → Room} {N : U → R3 →L[ℝ] Room} {P : Set U} {V : U → R3} {edge : U ⊕ U → W}

/-- The derivative of a chain along its boundary is that of the threefold. -/
theorem IsWall.mfderiv_comp_edge (h : IsWall j N P V o edge g) (m : U ⊕ U) (x : R3) :
    (show R4 →L[ℝ] Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (edge m))
      (show R4 from mfderiv (𝓡 3) (𝓡∂ 4) edge m x) =
        (show Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j (Sum.elim id id m) x) := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Room) (g ∘ edge) m _ :=
    (h.contMDiff.mdifferentiable (by simp) (edge m)).hasMFDerivAt.comp m
      (h.isBoundary.1.mdifferentiable one_ne_zero m).hasMFDerivAt
  rcases m with m | m
  · have h2 := (h1.comp m (hasMFDerivAt_inl (p := Sum.inl m) (q := m))).mfderiv
    rw [show (g ∘ edge) ∘ Sum.inl = j from funext fun m => h.apply_edge (.inl m)] at h2
    exact (DFunLike.congr_fun h2 x).symm
  · have h2 := (h1.comp m (hasMFDerivAt_inr (p := Sum.inr m) (q' := m))).mfderiv
    rw [show (g ∘ edge) ∘ Sum.inr = j from funext fun m => h.apply_edge (.inr m)] at h2
    exact (DFunLike.congr_fun h2 x).symm

/-- **The frame of a chain at its boundary**: an outward vector and the tangents of the
threefold. -/
theorem IsWall.exists_frame (h : IsWall j N P V o edge g) {m : U ⊕ U} (hm : Sum.elim id id m ∈ P) :
    ∃ (A : R4 ≃L[ℝ] R4) (c : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (edge m))),
      o.toFun (edge m) = (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation ∧
      (∀ i, A (EuclideanSpace.single i 1) = c i) ∧ (∃ κ < 0, ∀ y, A y 0 = κ * y 0) ∧
      ∀ y : R4, (show R4 →L[ℝ] Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (edge m)) (A y) =
        (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j (Sum.elim id id m)) !₂[y 1, y 2, y 3] +
          y 0 • Sum.elim (fun m => -N m (V m)) (fun m => N m (V m)) m := by
  obtain ⟨he, -, hr, hinj, hdim, hor⟩ := h.isBoundary
  obtain ⟨(ν : R4), hν, hν'⟩ := h.exists_ray m hm
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  let D : R3 →L[ℝ] R4 := mfderiv (𝓡 3) (𝓡∂ 4) edge m
  have hD (x : R3) : D x 0 = 0 :=
    Manifold.mfderiv_apply_zero_eq_zero (he.mdifferentiable one_ne_zero m)
      BoundarylessManifold.isInteriorPoint (hr ▸ mem_range_self m : edge m ∈ (𝓡∂ 4).boundary W) x
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v : Fin 4 → R4 := Fin.cons ν (D ∘ b)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' D.toLinearMap
      (LinearMap.ker_eq_bot.2 (hinj m)), fun h1 => hν0.ne ?_⟩
    have h2 : Submodule.span ℝ (range (D ∘ b)) ≤
        LinearMap.ker (EuclideanSpace.proj (0 : Fin 4) : R4 →L[ℝ] ℝ).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hD _
    exact h2 h1
  let c : Basis (Fin 4) ℝ R4 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hc (i : Fin 4) : c i = v i := by simp [c]
  let A : R4 ≃L[ℝ] R4 := (EuclideanSpace.equiv (Fin 4) ℝ).trans c.equivFunL.symm
  have hA (y : R4) : A y = D !₂[y 1, y 2, y 3] + y 0 • ν := by
    have h1 : (!₂[y 1, y 2, y 3] : R3) = y 1 • b 0 + y 2 • b 1 + y 3 • b 2 := by
      ext l
      fin_cases l <;> simp [b]
    have h2 : A y = ∑ l, y l • c l := c.equivFun_symm_apply _
    rw [h2, h1, Fin.sum_univ_four, hc, hc, hc, hc, map_add, map_add, map_smul, map_smul, map_smul]
    show y 0 • ν + y 1 • D (b 0) + y 2 • D (b 1) + y 3 • D (b 2) = _
    abel
  refine ⟨A, c, ?_, fun i => ?_, ⟨ν 0, hν0, fun y => ?_⟩, fun y => ?_⟩
  · refine ((hor m (b.reindex (finCongr finrank_euclideanSpace_fin.symm))
      (c.reindex (finCongr finrank_euclideanSpace_fin.symm)) ?_ fun i => ?_).1 ?_).symm
    · have h1 : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)) (Fin.cast hdim 0) = ν := by
        rw [Basis.reindex_apply]
        exact hc 0
      exact h1 ▸ hν
    · have h1 : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)) (Fin.cast hdim i.succ) =
          D (b.reindex (finCongr finrank_euclideanSpace_fin.symm) i) := by
        rw [Basis.reindex_apply, Basis.reindex_apply]
        exact (hc _).trans (Fin.cons_succ (α := fun _ => R4) ν (D ∘ b)
          ((finCongr finrank_euclideanSpace_fin.symm).symm i))
      exact h1
    · rcases m with m | m <;> exact Basis.orientation_reindex _ _
  · have h1 : A (EuclideanSpace.single i 1) = c i := by
      have h2 : A (EuclideanSpace.single i 1) = ∑ l, EuclideanSpace.single i (1 : ℝ) l • c l :=
        c.equivFun_symm_apply _
      simpa using h2
    exact h1
  · rw [hA, PiLp.add_apply, hD, zero_add, PiLp.smul_apply, smul_eq_mul, mul_comm]
  · rw [hA, map_add, map_smul]
    exact congrArg₂ (fun a b => a + y 0 • b) (h.mfderiv_comp_edge m _) hν'

end Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (C : ChainSystem part J i)

/-- The boundary points of a chain move along the threefold. -/
theorem ChainSystem.exists_mfderiv_core_eq {k : ι} {η : R3} (hη : η ∈ ball 0 1) {w : C.carrier k}
    (hw : w ∈ (𝓡∂ 4).boundary (C.carrier k)) {m : C.piece k} {t : ℝ}
    (hm : C.core k m = C.toFun k (t, η) w) : ∃ ξ : R3,
      (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) m) ξ =
        velocity Room (fun t => C.toFun k (t, η) w) t := by
  have h1 := C.isCore t k
  have h2 (m) : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) m) := by
    have h3 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 (h1.det_neg m).ne
    rw [not_not, LinearMap.ker_eq_bot'] at h3
    let D : R3 →L[ℝ] Room := mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) m
    refine (injective_iff_map_eq_zero D).2 fun x hx => congrArg Prod.fst (h3 (x, 0) ?_)
    refine (congrArg halves ?_).trans (map_zero halves)
    exact (congrArg₂ (· + ·) hx (map_zero (normalMap C.room (J t) i _))).trans (zero_add _)
  refine exists_mfderiv_eq_velocity ⟨Manifold.isImmersion_of_injective_mfderiv (by simp)
    h1.contMDiff h2, h1.isEmbedding⟩ ?_ ?_ hm
  · exact ((C.contMDiff_toFun k hη).comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
  · exact .of_forall fun t => C.mem_range_core hη hw

/-- The derivative of a chain at a boundary point, for a path of times. -/
theorem ChainSystem.exists_hasMFDerivAt {k : ι} {η : R3} (hη : η ∈ ball 0 1) (t : ℝ)
    (e : C.piece k ⊕ C.piece k) : ∃ (A : R4 ≃L[ℝ] R4)
      (c : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (C.edge k t e))) (g' : ℝ × R4 →L[ℝ] Room) (ξ : R3),
      (C.orientation k).toFun (C.edge k t e) =
        (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation ∧
      (∀ i, A (EuclideanSpace.single i 1) = c i) ∧ (∃ κ < 0, ∀ y, A y 0 = κ * y 0) ∧
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room)
        (fun q : ℝ × C.carrier k => C.toFun k (q.1, η) q.2) (t, C.edge k t e) g' ∧
      ∀ a y, g' (a, A y) = ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k)
        (Sum.elim id id e)).coprod (normalMap C.room (J t) i
          ⟨(Sum.elim id id e : C.piece k), C.piece_le k (Sum.elim id id e : C.piece k).2⟩))
            (a • ξ + !₂[y 1, y 2, y 3], -y 0 • Sum.elim (fun m : C.piece k => C.direction (t, η) m)
              (fun m : C.piece k => -C.direction (t, η) m) e) := by
  have h := C.isWall k t η hη
  obtain ⟨A, c, hc, hA, hκ, hAg⟩ := h.exists_frame (m := e) (mem_univ _)
  have h1 := (C.contMDiff_toFun k hη).mdifferentiable (by simp) (t, C.edge k t e)
  have hb : C.edge k t e ∈ (𝓡∂ 4).boundary (C.carrier k) := h.isBoundary.2.2.1 ▸ mem_range_self e
  obtain ⟨ξ, hξ⟩ := C.exists_mfderiv_core_eq hη hb (h.apply_edge e).symm
  refine ⟨A, c, _, ξ, hc, hA, hκ, h1.hasMFDerivAt, fun a y => ?_⟩
  let D : R3 →L[ℝ] Room := mfderiv (𝓡 3) 𝓘(ℝ, Room) (C.core k) (Sum.elim id id e)
  let N : R3 →L[ℝ] Room := normalMap C.room (J t) i
    ⟨(Sum.elim id id e : C.piece k), C.piece_le k (Sum.elim id id e : C.piece k).2⟩
  let v : R3 := Sum.elim (fun m : C.piece k => C.direction (t, η) m)
    (fun m : C.piece k => -C.direction (t, η) m) e
  let G' : ℝ →L[ℝ] Room :=
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Room) (fun s => C.toFun k (s, η) (C.edge k t e)) t
  have h2 : G' a = a • D ξ := by
    have h3 := map_smul G' a (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h3
    exact h3.trans (congrArg (a • ·) hξ.symm)
  have h3 : Sum.elim (fun m : C.piece k => -normalMap C.room (J t) i ⟨m, C.piece_le k m.2⟩
      (C.direction (t, η) m)) (fun m : C.piece k => normalMap C.room (J t) i ⟨m, C.piece_le k m.2⟩
        (C.direction (t, η) m)) e = -N v := by
    rcases e with e | e
    · rfl
    · exact (neg_neg _).symm.trans (congrArg Neg.neg (map_neg N _).symm)
  refine (mfderiv_prod_eq_add_apply h1).trans ((congrArg₂ (· + ·) h2 ((hAg y).trans
    (congrArg (fun x => D !₂[y 1, y 2, y 3] + y 0 • x) h3))).trans ?_)
  show _ = D (a • ξ + !₂[y 1, y 2, y 3]) + N (-y 0 • v)
  rw [map_add, map_smul, map_smul, neg_smul, smul_neg, add_assoc]

end BareCurves
