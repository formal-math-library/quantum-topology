/-
Collars of the two faces of a neat piece near a corner.
-/
import Canon.Lemmas.Checks.NeatPiece.Orientation

/-!
# The corners of a neat piece

At a corner of a neat piece end a part of the edge and a part of the boundary of the surface.  Their
collars compare in opposite ways with the orientation if both parts start, or both finish, at the
corner.

## Main results

* `Checks.NeatPiece.preservesAt_corner_iff`: this comparison.
-/

open Set Filter Topology Function Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks

/-- Two bases of a plane which are exchanged up to signs have opposite orientations. -/
theorem orientation_eq_neg_of_swap {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ} (hm : m = 1)
    (h : m + 1 = n) {C C' : Basis (Fin n) ℝ V}
    (h0 : ∀ i : Fin m, C' (Fin.cast h 0) = -C (Fin.cast h i.succ))
    (h1 : ∀ i : Fin m, C' (Fin.cast h i.succ) = -C (Fin.cast h 0)) :
    C'.orientation = -C.orientation := by
  subst hm
  subst h
  have h2 : C.det C' = -1 := by
    have h3 : C' 0 = -C 1 := h0 0
    have h4 : C' 1 = -C 0 := h1 0
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, h3, h4]
  refine (C.orientation_eq_or_eq_neg C'.orientation).resolve_left fun h5 => ?_
  have h6 := (Basis.orientation_eq_iff_det_pos C C').1 h5.symm
  rw [h2] at h6
  exact absurd h6 (by norm_num)

namespace NeatPiece

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N] {K : NeatPiece N}

/-- **The covectors at a corner**: each of them vanishes along one of the two faces, and is positive
on the vectors which point into the collars of this face and along the other face. -/
theorem exists_covector (w : K.Surface) : ∃ ℓ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
    ∀ {c : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → K.Surface} {x : Icc (0 : ℝ) 1} {k k' : Fin 2},
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c → c (halfLineMk 0, x) = w → k ≠ k' →
      (∀ z, c (halfLineMk 0, z) ∈ ![K.boundaryFace, K.edgeFace] k) →
      w ∈ ![K.boundaryFace, K.edgeFace] k' →
      (∀ v, ℓ k (mfderiv quarterPlane (𝓠 2) c (halfLineMk 0, x) (0, v)) = 0) ∧
      0 < ℓ k (mfderiv quarterPlane (𝓠 2) c (halfLineMk 0, x) (EuclideanSpace.single 0 1, 0)) ∧
      0 < ℓ k' (mfderiv quarterPlane (𝓠 2) c (halfLineMk 0, x) (0, EuclideanSpace.single 0 1)) := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨a, ha⟩ := K.exists_chart _ (val_mem w)
  let f : Fin 2 → K.Surface → ℝ := fun k y => a.coord (K.val y) k
  have hface : ∀ {y : K.Surface}, K.val y ∈ a.source → ∀ k,
      y ∈ ![K.boundaryFace, K.edgeFace] k ↔ f k y = 0 := fun hy =>
    Fin.forall_fin_two.2 ⟨mem_boundaryFace_iff hy, mem_edgeFace_iff hy⟩
  have hsrc : K.val ⁻¹' a.source ∈ 𝓝 w :=
    contMDiff_val.continuous.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds ha)
  have hcoord : MDifferentiableAt (𝓠 2) 𝓘(ℝ, E) (a.coord ∘ K.val) w :=
    (NeatChart.mdifferentiableAt_coord ha).comp w (contMDiff_val.mdifferentiable (by simp) w)
  let L : E →L[ℝ] E := mfderiv (𝓠 2) 𝓘(ℝ, E) (a.coord ∘ K.val) w
  have hL : Bijective L := by
    have h1 : L = _ := mfderiv_comp w (NeatChart.mdifferentiableAt_coord ha)
      (contMDiff_val.mdifferentiable (by simp) w)
    rw [h1]
    exact (NeatChart.bijective_mfderiv_coord ha).comp (bijective_mfderiv_val w)
  let ℓ : Fin 2 → E →L[ℝ] ℝ := fun k => (EuclideanSpace.proj k : E →L[ℝ] ℝ).comp L
  have hf : ∀ k, HasMFDerivAt (𝓠 2) 𝓘(ℝ, ℝ) (f k) w (ℓ k) := fun k =>
    (EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp w hcoord.hasMFDerivAt
  have hℓ : ∀ k, ℓ k ≠ 0 := fun k hk => by
    obtain ⟨v, hv⟩ := hL.2 (EuclideanSpace.single k 1)
    have h1 : ℓ k v = 1 := (congrArg (fun z : E => z k) hv).trans (by simp)
    rw [hk] at h1
    exact zero_ne_one h1
  have hpos : ∀ k, ∀ᶠ y in 𝓝 w, 0 ≤ f k y := fun k => by
    filter_upwards [hsrc] with y hy
    exact mem_range_quadrant.1 (a.pieceChart.coord_mem _ ⟨val_mem y, hy⟩).2 k
  refine ⟨ℓ, fun {c x k k'} hc hx hk h0 h0' => ?_⟩
  have hcd := hc.mdifferentiable (by simp) (halfLineMk 0, x)
  have hcb := (hc.mfderivToContinuousLinearEquiv (by simp) (halfLineMk 0, x)).bijective
  have hfx : ∀ k, HasMFDerivAt (𝓠 2) 𝓘(ℝ, ℝ) (f k) (c (halfLineMk 0, x)) (ℓ k) := by
    rw [hx]
    exact hf
  have hcx' : Tendsto c (𝓝 (halfLineMk 0, x)) (𝓝 w) := by
    rw [← hx]
    exact hc.contMDiff.continuous.tendsto _
  have hcx : Tendsto (fun z => c (halfLineMk 0, z)) (𝓝 x) (𝓝 w) :=
    hcx'.comp ((Continuous.prodMk_right (halfLineMk 0)).tendsto x)
  obtain ⟨h1, h2⟩ := mfderiv_bottom_eq_zero_and_pos (f := f k) hcd hcb.2 (hfx k).mdifferentiableAt
    (hfx k).mfderiv.symm (hℓ k) ((hcx.eventually hsrc).mono fun z hz => (hface hz k).1 (h0 z))
    (hcx'.eventually (hpos k))
  refine ⟨h1, h2, lt_of_le_of_ne ?_ fun h3 => ?_⟩
  · have h3 : MDifferentiableAt (𝓡∂ 1) (𝓠 2) (fun z => c (halfLineMk 0, z)) x :=
      hcd.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h4 := mfderiv_comp x (hfx k').mdifferentiableAt h3
    rw [(hfx k').mfderiv] at h4
    refine (mfderiv_nonneg_of_isLocalMin ((hfx k').mdifferentiableAt.comp x h3) ?_
      (v := u) ?_).trans_eq ((DFunLike.congr_fun h4 u).trans ?_)
    · filter_upwards [hcx.eventually (hpos k')] with z hz
      exact (congrArg (f k') hx).le.trans (((hface ha k').1 h0').le.trans hz)
    · rw [range_modelWithCornersEuclideanHalfSpace]
      have h5 := (chartAt (EuclideanHalfSpace 1) x x).2
      change 0 ≤ (chartAt (EuclideanHalfSpace 1) x x).1 0 + _
      simpa [u] using add_nonneg h5 zero_le_one
    · exact congrArg (ℓ k') (mfderiv_bottom hcd u).symm
  · have h4 : L (mfderiv quarterPlane (𝓠 2) c (halfLineMk 0, x) (0, u)) = 0 := by
      ext i
      obtain rfl | rfl : i = k ∨ i = k' := by omega
      exacts [h1 u, h3.symm]
    have h5 := hcb.1 ((hL.1 (h4.trans (map_zero L).symm)).trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) (by simpa [u] using congrArg (fun v => v 0) (Prod.mk.inj h5).2)

/-- **Collars at a corner.** -/
theorem preservesAt_corner_iff {o : Manifold.Orientation (𝓠 2) K.Surface}
    {G G' : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → K.Surface}
    (hG : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ G)
    (hG' : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ G')
    (hGe : ∀ s, G (halfLineMk 0, s) ∈ K.edgeFace)
    (hGb : ∀ s, G' (halfLineMk 0, s) ∈ K.boundaryFace) {s s' : Icc (0 : ℝ) 1}
    (hs : s = 0 ∨ s = 1) (hs' : s' = 0 ∨ s' = 1) (h : G (halfLineMk 0, s) = G' (halfLineMk 0, s'))
    (ho : (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).PreservesAt o G
      (halfLineMk 0, s)) :
    (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).PreservesAt o G' (halfLineMk 0, s') ↔
      s ≠ s' := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let E := EuclideanSpace ℝ (Fin 2)
  let O : K.Surface → _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun
  obtain ⟨ℓ, hℓ⟩ := K.exists_covector (G (halfLineMk 0, s))
  obtain ⟨h1, h2, h3⟩ := hℓ (k := 1) (k' := 0) hG rfl (by decide) hGe (h ▸ hGb s')
  obtain ⟨h1', h2', h3'⟩ := hℓ (k := 0) (k' := 1) hG' h.symm (by decide) hGb (hGe s)
  let F := EuclideanSpace ℝ (Fin 1)
  have hF : finrank ℝ F = 1 := finrank_euclideanSpace_fin
  have hdim : finrank ℝ F + 1 = finrank ℝ E := by rw [hF, finrank_euclideanSpace_fin]
  let b : Basis (Fin (finrank ℝ F)) ℝ F :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr hF.symm)
  have hb : ∀ i, b i = u := fun i => by simp [b, u, Subsingleton.elim _ (0 : Fin 1)]
  let D : F × F →L[ℝ] E := mfderiv quarterPlane (𝓠 2) G (halfLineMk 0, s)
  let D' : F × F →L[ℝ] E := mfderiv quarterPlane (𝓠 2) G' (halfLineMk 0, s')
  have hD : Bijective D := (hG.mfderivToContinuousLinearEquiv (by simp) (halfLineMk 0, s)).bijective
  have hD' : Bijective D' :=
    (hG'.mfderivToContinuousLinearEquiv (by simp) (halfLineMk 0, s')).bijective
  have hn : ℓ 1 (-D' (0, u)) < 0 := by
    rw [map_neg]
    exact neg_neg_of_pos h3'
  have hn' : ℓ 0 (-D (0, u)) < 0 := by
    rw [map_neg]
    exact neg_neg_of_pos h3
  obtain ⟨C, hC0, hC⟩ := exists_basis_cons hdim (L := D.toLinearMap ∘ₗ LinearMap.inr ℝ F F)
    (hD.1.comp fun _ _ e => congrArg Prod.snd e) b (ℓ := (ℓ 1).toLinearMap) h1 (ne_of_lt hn)
  obtain ⟨C', hC0', hC'⟩ := exists_basis_cons hdim (L := D'.toLinearMap ∘ₗ LinearMap.inr ℝ F F)
    (hD'.1.comp fun _ _ e => congrArg Prod.snd e) b (ℓ := (ℓ 0).toLinearMap) h1' (ne_of_lt hn')
  have h4 := preservesAt_neg_iff_of_covector (oP := Manifold.Orientation.icc 0 1) (o := o) hD (ℓ 1)
    h1 h2 hdim b C (by rw [hC0]; exact hn) hC
  have h4' := preservesAt_neg_iff_of_covector (oP := Manifold.Orientation.icc 0 1) (o := o) hD'
    (ℓ 0) h1' h2' hdim b C' (by rw [hC0']; exact hn') hC'
  have h5 : C'.orientation = -C.orientation := orientation_eq_neg_of_swap hF hdim
    (fun i => by rw [hC0', hC, hb]; rfl) fun i => by rw [hC', hC0, hb, neg_neg]; rfl
  have h6 : ∀ {t : Icc (0 : ℝ) 1}, t = 0 ∨ t = 1 →
      (b.orientation = (Manifold.Orientation.icc 0 1).toFun t ↔ t = 0) := by
    rintro t (rfl | rfl)
    · exact iff_of_true (if_pos one_pos).symm rfl
    · exact iff_of_false (fun h => Module.Ray.ne_neg_self _ (h.trans (if_neg (lt_irrefl _))))
        one_ne_zero
  have h7 : (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).PreservesAt o G'
      (halfLineMk 0, s') ↔ ¬(BordismB.halfLine.prod
        (Manifold.Orientation.icc 0 1)).PreservesAt (-o) G' (halfLineMk 0, s') :=
    ⟨fun h => h.not_neg, (Manifold.Orientation.preservesAt_or_neg _ _ hD').resolve_right⟩
  have h8 : C'.orientation = O (G' (halfLineMk 0, s')) ↔
      ¬C.orientation = O (G (halfLineMk 0, s)) := by
    rw [h, h5]
    rcases C.orientation_eq_or_eq_neg (O (G' (halfLineMk 0, s'))) with h9 | h9 <;> rw [h9]
    · exact iff_of_false (fun h => Module.Ray.ne_neg_self _ h.symm) fun h => h rfl
    · exact iff_of_true rfl (Module.Ray.ne_neg_self _)
  have h9 : ¬(s = 0 ↔ C.orientation = O (G (halfLineMk 0, s))) := fun e =>
    ho.not_neg (h4.2 ((h6 hs).trans e))
  have h10 : (s' = 0 ↔ s = 0) ↔ s = s' := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  exact h7.trans (not_congr (h4'.trans ((iff_congr (h6 hs')
    (h8.trans ((not_congr (not_iff.1 h9).symm).trans not_not))).trans h10)))

end NeatPiece

end Checks
