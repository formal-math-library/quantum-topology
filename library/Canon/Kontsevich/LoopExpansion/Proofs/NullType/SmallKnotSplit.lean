/-
A knot in a ball off the other components is split from them.
-/
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SmallBall
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram

/-!
# A small knot is split from the rest of a link

A round ball of the 3-sphere is carried by a boost and two rotations to the hemisphere over a
half-space.  So a link of the sphere some of whose components lie inside a ball and the others
outside is isotopic to the image of a link of space with these components on the two sides of a
plane, and a framed link with one component in a ball off the others to that of the two parts
joined.

## Main results

* `SkeinStructure.NullType.exists_isotopicB_toSphere_sides`: the two sides of a plane.
* `SkeinStructure.NullType.exists_join_of_mem_ball`: the split framed link.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Function Real Manifold

namespace SkeinStructure.NullType

/-- The angle to the centre decides on which side of a sphere a point lies. -/
theorem inner_sub_eq_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x p : sphere (0 : E) 1) (r : ℝ) :
    ⟪(p : E), (x : E)⟫ - (1 - r ^ 2 / 2) = (r ^ 2 - dist x p ^ 2) / 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, real_inner_comm,
    mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 p.2]
  ring

/-- A pull moves the level `c` to the level `0`. -/
theorem exists_sign_inner_spherePull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    ∃ T : ℝ, ∀ y : sphere (0 : E) 1,
      (c < ⟪v, (y : E)⟫ → 0 < ⟪v, (spherePull hv T y : E)⟫) ∧
        (⟪v, (y : E)⟫ < c → ⟪v, (spherePull hv T y : E)⟫ < 0) := by
  have h1 : 0 < (1 - c) / (1 + c) := div_pos (by linarith) (by linarith)
  refine ⟨log ((1 - c) / (1 + c)) / 2, fun y => ?_⟩
  set T := log ((1 - c) / (1 + c)) / 2 with hT
  set a := ⟪v, (y : E)⟫
  have hD := boost_denom_pos hv (cosh_sq_sub_sinh_sq T) (cosh_pos T) y
  have hexp : exp T = exp (-T) * ((1 - c) / (1 + c)) := by
    conv_rhs => rw [← exp_log h1]
    rw [← exp_add, hT]
    ring_nf
  have h2 : 1 + c ≠ 0 := by linarith
  have hnum : sinh T + cosh T * a = exp (-T) / (1 + c) * (a - c) := by
    rw [sinh_eq, cosh_eq, hexp]
    field_simp
    ring
  have hfac : 0 < exp (-T) / (1 + c) := div_pos (exp_pos _) (by linarith)
  rw [spherePull, inner_sphereBoost hv, hnum]
  exact ⟨fun h => div_pos (mul_pos hfac (sub_pos.2 h)) hD,
    fun h => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac (sub_neg.2 h)) hD⟩

variable {n m : ℕ}

/-- **The two sides of a sphere become the two sides of a plane.**  If some components of a link
of the 3-sphere lie inside a ball and the others outside, the link is isotopic to the image of a
link of space with these components in the half-space of positive first coordinate and the others
in that of negative first coordinate. -/
theorem exists_isotopicB_toSphere_sides
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (P : Fin n → Prop)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r : ℝ} (hr : 0 < r) (hr2 : r < 2)
    (hin : ∀ i, P i → ∀ t, dist (L i t) p < r) (hout : ∀ i, ¬P i → ∀ t, r < dist (L i t) p) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB K.toSphere ∧
      (∀ i, P i → ∀ t, 0 < K i t 0) ∧ ∀ i, ¬P i → ∀ t, K i t 0 < 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set v := (p : EuclideanSpace ℝ (Fin 4))
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  -- the sphere becomes the equator
  obtain ⟨T, hT⟩ := exists_sign_inner_spherePull hv (c := 1 - r ^ 2 / 2) (by nlinarith)
    (by nlinarith)
  obtain ⟨L₁, hL₁, happ⟩ := exists_isotopicB_spherePull L hv T
  -- the centre becomes a pole, and then the first axis
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole p
  set L₂ := L₁.rotate (R 1)
  set L₃ := L₂.rotate (InnerProductGeometry.coordRotation 3 0 (by decide) (π / 2)) with hL₃
  have hco : ∀ i t, (L₃ i t : EuclideanSpace ℝ (Fin 4)) 0 =
      ⟪v, (L₁ i t : EuclideanSpace ℝ (Fin 4))⟫ := fun i t => by
    rw [hL₃, Knot.Link.coe_rotate_apply, InnerProductGeometry.coordRotation_apply,
      if_neg (by decide), if_pos rfl, ← (R 1).inner_map_map, hR1]
    simp [L₂, EuclideanSpace.inner_single_left]
  have hsign : ∀ i t, (P i → 0 < (L₃ i t : EuclideanSpace ℝ (Fin 4)) 0) ∧
      (¬P i → (L₃ i t : EuclideanSpace ℝ (Fin 4)) 0 < 0) := by
    intro i t
    rw [hco, happ]
    have hd := inner_sub_eq_dist (L i t) p r
    refine ⟨fun hP => (hT _).1 ?_, fun hP => (hT _).2 ?_⟩
    · nlinarith [hin i hP t, @dist_nonneg _ _ (L i t) p]
    · nlinarith [hout i hP t]
  have hne : ∀ i t, L₃ i t ≠ Knot.spherePole := fun i t e => by
    have h0 : (L₃ i t : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by rw [e]; simp [Knot.spherePole]
    by_cases hP : P i
    · exact (h0 ▸ (hsign i t).1 hP).false
    · exact (h0 ▸ (hsign i t).2 hP).false
  obtain ⟨K, hK, hKapp⟩ := L₃.exists_toSphere_eq hne
  refine ⟨K, hK ▸ hL₁.trans ((L₁.isotopic_rotate_of_path hR0 hRs).trans
    (L₂.isotopic_rotate_coordRotation (by decide) _)), fun i hP t => ?_, fun i hP t => ?_⟩ <;>
    have hlt : (L₃ i t : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
      refine lt_of_le_of_ne ?_ (Knot.apply_three_ne_one_of_ne_spherePole (hne i t))
      have h := PiLp.norm_apply_le (L₃ i t : EuclideanSpace ℝ (Fin 4)) 3
      rw [mem_sphere_zero_iff_norm.1 (L₃ i t).2, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
  · rw [hKapp]
    simpa [Knot.stereoProj] using mul_pos (inv_pos.2 (sub_pos.2 hlt)) ((hsign i t).1 hP)
  · rw [hKapp]
    simpa [Knot.stereoProj] using
      mul_neg_of_pos_of_neg (inv_pos.2 (sub_pos.2 hlt)) ((hsign i t).2 hP)

/-- The curves of a framed link of period one read from its link of period `2π`. -/
theorem curve_eq_of_ofPeriodOne_eq {A : Canon.SpatialFramedLink} {a : Fin n ≃ Fin A.numComponents}
    {K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Knot.IntFramedLink.ofPeriodOne A a = K) (i : Fin n) (t : ℝ) :
    A.curve (a i) t = K.toLink i (2 * π * t) := by
  rw [← h, Knot.IntFramedLink.ofPeriodOne_toLink, Knot.Link.ofPeriodOne_apply,
    inv_mul_cancel_left₀ (by positivity)]

/-- **A knot in a ball off the other components is split from them.**  A framed link of the
3-sphere whose component `0` lies inside a ball and the others outside is isotopic to the image of
a framed knot of space on the one side of a plane joined with a framed link on the other, and
these represent the component `0` and the others. -/
theorem exists_join_of_mem_ball
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r : ℝ} (hr : 0 < r) (hr2 : r < 2)
    (hin : ∀ t, dist (L.toLink 0 t) p < r)
    (hout : ∀ (j : Fin m) t, r < dist (L.toLink j.succ t) p) :
    ∃ (A B : Canon.SpatialFramedLink) (h : A.IsApart B)
      (e : Fin (m + 1) ≃ Fin (A.join B h).numComponents) (a : Fin m ≃ Fin A.numComponents)
      (b : Fin 1 ≃ Fin B.numComponents),
      (∀ i t, A.curve i t 0 < 0) ∧ (∀ j t, 0 < B.curve j t 0) ∧
      e 0 = Fin.natAdd A.numComponents (b 0) ∧
      (∀ j : Fin m, e j.succ = Fin.castAdd B.numComponents (a j)) ∧
      L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne (A.join B h) e).toSphere.toLink ∧
      (∀ c, L.framing c = (A.join B h).framingNumber (e c)) ∧
      (L.toLink.sublink ⟨Fin.succ, Fin.succ_injective m⟩).IsotopicB
        (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink ∧
      (∀ j : Fin m, L.framing j.succ = A.framingNumber (a j)) ∧
      (L.toLink.component 0).IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere.toLink ∧
      L.framing 0 = B.framingNumber (b 0) := by
  obtain ⟨K, hK, hpos, hneg⟩ := exists_isotopicB_toSphere_sides L.toLink (· = 0) hr hr2
    (fun i hi t => by subst hi; exact hin t) fun i hi t => by
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      exact hout j t
  obtain ⟨A, a, hA⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne
    ⟨K.sublink ⟨Fin.succ, Fin.succ_injective m⟩, fun j => L.framing j.succ⟩
  obtain ⟨B, b, hB⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne
    ⟨K.component 0, fun _ => L.framing 0⟩
  have hAc : ∀ j t, A.curve (a j) t = K j.succ (2 * π * t) := fun j t =>
    curve_eq_of_ofPeriodOne_eq hA j t
  have hBc : ∀ t, B.curve (b 0) t = K 0 (2 * π * t) := fun t =>
    curve_eq_of_ofPeriodOne_eq hB 0 t
  have hAneg : ∀ i t, A.curve i t 0 < 0 := fun i t => by
    obtain ⟨j, rfl⟩ := a.surjective i
    rw [hAc]
    exact hneg _ (Fin.succ_ne_zero j) _
  have hBpos : ∀ j t, 0 < B.curve j t 0 := fun j t => by
    obtain ⟨i, rfl⟩ := b.surjective j
    rw [Subsingleton.elim i 0, hBc]
    exact hpos _ rfl _
  have h : A.IsApart B := fun i j s t e => lt_asymm (hAneg i s) (e ▸ hBpos j t)
  let e : Fin (m + 1) ≃ Fin (A.join B h).numComponents :=
    ((finCongr (Nat.add_comm m 1)).trans finSumFinEquiv.symm).trans
      (((Equiv.sumComm _ _).trans (a.sumCongr b)).trans finSumFinEquiv)
  have he0 : e 0 = Fin.natAdd A.numComponents (b 0) := by
    have h0 : finCongr (Nat.add_comm m 1) 0 = Fin.castAdd m (0 : Fin 1) := Fin.ext rfl
    simp only [e, Equiv.trans_apply, h0, finSumFinEquiv_symm_apply_castAdd]
    exact finSumFinEquiv_apply_right _
  have hes : ∀ j : Fin m, e j.succ = Fin.castAdd B.numComponents (a j) := fun j => by
    have h0 : finCongr (Nat.add_comm m 1) j.succ = Fin.natAdd 1 j :=
      Fin.ext (Nat.add_comm _ _)
    simp only [e, Equiv.trans_apply, h0, finSumFinEquiv_symm_apply_natAdd]
    exact finSumFinEquiv_apply_left _
  have hJ : (Knot.IntFramedLink.ofPeriodOne (A.join B h) e).toLink = K := by
    refine Knot.Link.ext fun c t => ?_
    simp only [Knot.IntFramedLink.ofPeriodOne_toLink, Knot.Link.ofPeriodOne_apply]
    cases c using Fin.cases with
    | zero =>
      rw [he0, Canon.SpatialFramedLink.join_curve_right, hBc, mul_inv_cancel_left₀ (by positivity)]
    | succ j =>
      rw [hes, Canon.SpatialFramedLink.join_curve_left, hAc, mul_inv_cancel_left₀ (by positivity)]
  have hAf : ∀ j : Fin m, L.framing j.succ = A.framingNumber (a j) := fun j =>
    (congrFun (congrArg Knot.IntFramedLink.framing hA) j).symm
  have hBf : L.framing 0 = B.framingNumber (b 0) :=
    (congrFun (congrArg Knot.IntFramedLink.framing hB) 0).symm
  refine ⟨A, B, h, e, a, b, hAneg, hBpos, he0, hes, ?_, fun c => ?_, ?_, hAf, ?_, hBf⟩
  · show L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne (A.join B h) e).toLink.toSphere
    rw [hJ]
    exact hK
  · cases c using Fin.cases with
    | zero => rw [he0, Canon.SpatialFramedLink.framingNumber_join_right, hBf]
    | succ j => rw [hes, Canon.SpatialFramedLink.framingNumber_join_left, hAf]
  · rw [hA]
    exact hK.sublink ⟨Fin.succ, Fin.succ_injective m⟩
  · rw [hB]
    exact hK.sublink _

end SkeinStructure.NullType

end
