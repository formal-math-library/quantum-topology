/-
Saddle steps between frames along bands in windows.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowSaddle
import Canon.Lemmas.Knot.Cobordism.GeneralPosition

/-!
# Saddle steps along bands in windows

A window is placed in space by an affine bijection of the plane and a change of the height by a
constant.  If the link of a frame has two antiparallel strands in a placed window, the link after
the band is in general position, as it has no new double point; so it has a frame, and the band
is a saddle step to that frame with the relations of the two frames.

## Main definitions

* `FarFloer.HaydenSundberg.windowPlacement`: the placement.

## Main results

* `FarFloer.HaydenSundberg.IsBandWindow.exists_saddle`.
-/

open scoped Manifold ContDiff Topology
open TopologicalFour.BallSurfaces Set Diagram

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n m : ℕ} {c : ℝ}

/-! ### The placement -/

/-- An affine bijection of the plane is smooth. -/
theorem contDiff_affineEquiv (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) :
    ContDiff ℝ ∞ e := by
  have h : (e : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) = fun x =>
      LinearMap.toContinuousLinearMap e.linear.toLinearMap x + e 0 :=
    funext fun x => by simpa using e.map_vadd 0 x
  rw [h]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- The velocity of a curve moved by an affine bijection of the plane. -/
theorem deriv_affineEquiv_comp (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    {γ : ℝ → (EuclideanSpace ℝ (Fin 2))} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) : deriv (fun s => e (γ s)) t = e.linear (deriv γ t) := by
  have e' : (fun s => e (γ s)) =
      fun s => LinearMap.toContinuousLinearMap e.linear.toLinearMap (γ s) + e 0 :=
    funext fun s => by simpa using e.map_vadd 0 (γ s)
  rw [e']
  exact ((((LinearMap.toContinuousLinearMap e.linear.toLinearMap).hasFDerivAt.comp_hasDerivAt t
    h.hasDerivAt)).add_const (e 0)).deriv

/-- A point over `v` at the height `z`. -/
def pointOver (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : (EuclideanSpace ℝ (Fin 3)) := point (v 0)
    (v 1) z

theorem vertProj_pointOver (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : vertProj (pointOver v z) = v
    := by
  ext i
  fin_cases i <;> simp [pointOver, vertProj]

theorem pointOver_vertProj (x : EuclideanSpace ℝ (Fin 3)) : pointOver (vertProj x) (x 2) = x := by
  ext i
  fin_cases i <;> simp [pointOver, vertProj]

theorem contDiff_pointOver {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2))}
    {g : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => pointOver (f x) (g x) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_euclidean.1 hf 0
  · exact contDiff_euclidean.1 hf 1
  · exact hg

/-- The map of space over the affine bijection `e` of the plane that raises by `z`. -/
def windowPlacement (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : ℝ) :
    (EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ (EuclideanSpace ℝ (Fin 3)) where
  toFun x := pointOver (e (vertProj x)) (x 2 + z)
  invFun x := pointOver (e.symm (vertProj x)) (x 2 - z)
  left_inv x := by
    simp only [vertProj_pointOver, AffineEquiv.symm_apply_apply]
    show pointOver (vertProj x) (x 2 + z - z) = x
    rw [add_sub_cancel_right, pointOver_vertProj]
  right_inv x := by
    simp only [vertProj_pointOver, AffineEquiv.apply_symm_apply]
    show pointOver (vertProj x) (x 2 - z + z) = x
    rw [sub_add_cancel, pointOver_vertProj]
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_pointOver
    ((contDiff_affineEquiv e).comp vertProjL.contDiff)
    ((contDiff_euclidean.1 contDiff_id 2).add contDiff_const))
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_pointOver
    ((contDiff_affineEquiv e.symm).comp vertProjL.contDiff)
    ((contDiff_euclidean.1 contDiff_id 2).sub contDiff_const))

theorem vertProj_windowPlacement (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    (z : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (windowPlacement e z x) = e (vertProj x) :=
  vertProj_pointOver _ _

theorem windowPlacement_apply_two (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    (z : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    windowPlacement e z x 2 = x 2 + z :=
  rfl

theorem mfderiv_windowPlacement_injective (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ]
    (EuclideanSpace ℝ (Fin 2))) (z : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (windowPlacement e z) x) := by
  rw [← (windowPlacement e z).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((windowPlacement e z).mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The link `L` placed. -/
def placedLink (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map (windowPlacement e z) (windowPlacement e z).contMDiff
    (windowPlacement e z).injective (mfderiv_windowPlacement_injective e z)

theorem placedLink_apply (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : placedLink e z L i t = windowPlacement e z (L i t) :=
  rfl

/-- Placing keeps general position, both ways. -/
theorem exists_isProjectionOf_placedLink_iff (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ]
    (EuclideanSpace ℝ (Fin 2))) (z : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ D : PlaneDiagram n, D.IsProjectionOf (placedLink e z L)) ↔
      ∃ D : PlaneDiagram n, D.IsProjectionOf L := by
  have hdiff : ∀ i t, DifferentiableAt ℝ (fun s => vertProj (L i s)) t := fun i t =>
    ((contDiff_vertProj_comp (L.contDiff i)).differentiable (by simp)) t
  have hd : ∀ i t, deriv (fun s => e (vertProj (L i s))) t =
      e.linear (deriv (fun s => vertProj (L i s)) t) := fun i t =>
    deriv_affineEquiv_comp e (hdiff i t)
  have hdet : ∀ (A : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))
      (u v : EuclideanSpace ℝ (Fin 2)),
      planeDet (A u) (A v) ≠ 0 ↔ planeDet u v ≠ 0 := by
    have key : ∀ (A : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))
        (u v : EuclideanSpace ℝ (Fin 2)), planeDet (A u) (A v) ≠ 0 → planeDet u v ≠ 0 := by
      intro A u v h h0
      exact h (by rw [← LinearEquiv.coe_coe, ← LinearMap.coe_toContinuousLinearMap',
        planeDet_map, h0, mul_zero])
    exact fun A u v => ⟨key A u v, fun h => key A.symm _ _ (by simpa using h)⟩
  rw [exists_isProjectionOf_iff (placedLink e z L) (fun i t => e (vertProj (L i t)))
      (fun i t => by rw [placedLink_apply, vertProj_windowPlacement]),
    exists_isProjectionOf_iff L (fun i t => vertProj (L i t)) (fun _ _ => rfl)]
  simp only [hd, ne_eq, e.injective.eq_iff, map_eq_zero_iff _ e.linear.injective]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall₄_congr fun i j s t => imp_congr_right fun _ => imp_congr_right fun _ =>
    hdet e.linear _ _

/-! ### General position after the band -/

theorem vertProj_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : vertProj (a • x) = a • vertProj x
    := by
  rw [← vertProjL_apply, map_smul, vertProjL_apply]

/-- The link after the band in a window is in general position if the link before it is. -/
theorem IsWindowTop.exists_isProjectionOf {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
        (hL : IsBandWindow L c) (hK : IsWindowTop L c K)
    (hD : ∃ D : PlaneDiagram n, D.IsProjectionOf L) :
    ∃ D : PlaneDiagram m, D.IsProjectionOf K := by
  rw [exists_isProjectionOf_iff L (fun i t => vertProj (L i t)) fun _ _ => rfl] at hD
  obtain ⟨hd, ht, h3⟩ := hD
  rw [exists_isProjectionOf_iff K (fun i t => vertProj (K i t)) fun _ _ => rfl]
  have hdL : ∀ i t, deriv (fun s => vertProj (L i s)) t = vertProj (deriv (L i) t) := fun i t =>
    deriv_vertProj_comp (((L.contDiff i).differentiable (by simp)) t)
  have hdK : ∀ k t, deriv (fun s => vertProj (K k s)) t = vertProj (deriv (K k) t) := fun k t =>
    deriv_vertProj_comp (((K.contDiff k).differentiable (by simp)) t)
  -- off the middle of the window the link after the band runs along the one before
  have hout : ∀ k t, (c < |K k t 0| ∨ 3 / 5 < |K k t 1|) →
      ∃ i θ, ∃ a : ℝ, 0 < a ∧ K k t = L i θ ∧ deriv (K k) t = a • deriv (L i) θ := by
    intro k t h
    obtain ⟨i, θ, hθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff L).1
      ((hL.mem_windowCarrier_iff_of_outside (p := (K k t, 1)) h).1
        ((hK.mem_carrier _).1 (Knot.Link.apply_mem_carrier K k t)))
    obtain ⟨a, ha, had⟩ := hK.outside k t i θ hθ.symm h
    exact ⟨i, θ, a, ha, hθ.symm, had⟩
  -- the vertical cylinder over the window
  have hin : ∀ k t, ¬ (c < |K k t 0| ∨ 3 / 5 < |K k t 1|) → K k t 2 = 0 := by
    intro k t h
    rw [not_or, not_lt, not_lt] at h
    exact ((hL.mem_windowCarrier_iff_of_mem_unitSquare 1 (h.1.trans hL.c_lt.le)
      (by linarith [h.2])).1 ((hK.mem_carrier _).1 (Knot.Link.apply_mem_carrier K k t))).1
  have hsame : ∀ k l s t, vertProj (K k s) = vertProj (K l t) → ¬ SameParam k l s t →
      ∃ i j θ φ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ K k s = L i θ ∧ deriv (K k) s = a • deriv (L i) θ ∧
        K l t = L j φ ∧ deriv (K l) t = b • deriv (L j) φ := by
    intro k l s t he hne
    have hxy : K k s 0 = K l t 0 ∧ K k s 1 = K l t 1 :=
      ⟨by simpa [vertProj] using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) he,
        by simpa [vertProj] using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) he⟩
    by_cases h : c < |K k s 0| ∨ 3 / 5 < |K k s 1|
    · obtain ⟨i, θ, a, ha, e1, e2⟩ := hout k s h
      obtain ⟨j, φ, b, hb, f1, f2⟩ := hout l t (by rw [← hxy.1, ← hxy.2]; exact h)
      exact ⟨i, j, θ, φ, a, b, ha, hb, e1, e2, f1, f2⟩
    · refine absurd (K.injective (eq_of_vertProj_eq he ?_)) hne
      rw [hin k s h, hin l t (by rw [← hxy.1, ← hxy.2]; exact h)]
  have hLK : ∀ {i j θ φ k l s t}, K k s = L i θ → K l t = L j φ →
      SameParam i j θ φ → SameParam k l s t := by
    rintro i j θ φ k l s t e1 e2 ⟨rfl, q, hq⟩
    refine K.injective ?_
    rw [e1, e2, ← (L.periodic i).sub_int_mul_eq q, ← hq, sub_sub_cancel]
  refine ⟨fun k t => ?_, fun k l s t he hne => ?_, fun k l o s t u he he' => ?_⟩
  · rw [hdK]
    by_cases h : c < |K k t 0| ∨ 3 / 5 < |K k t 1|
    · obtain ⟨i, θ, a, ha, -, e2⟩ := hout k t h
      rw [e2, vertProj_smul]
      exact smul_ne_zero ha.ne' (hdL i θ ▸ hd i θ)
    · rw [not_or, not_lt, not_lt] at h
      obtain ⟨a, ha, had⟩ := hK.inside k t (h.1.trans_lt hL.c_lt) (by linarith [h.2])
      rw [had, vertProj_smul]
      refine smul_ne_zero ha.ne' fun h0 => ?_
      have g0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h0
      have g1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h0
      simp [vertProj, levelField, point] at g0 g1
      have hmem := (hL.mem_windowCarrier_iff_of_inside (p := (K k t, 1)) (h.1.trans_lt hL.c_lt)
        (show |K k t 1| < 1 by linarith [h.2])).1
        ((hK.mem_carrier _).1 (Knot.Link.apply_mem_carrier K k t))
      have := sq_add_sq_pos (P := (K k t 0, K k t 1, 1)) hL.c_pos hmem.2 fun hN => by
        have h2 : |(1 : ℝ) - 1 / 2| < 1 / 16 := hN.2
        norm_num at h2
      rcases g0 with g0 | g0
      · exact hL.c_pos.ne' g0
      · simp [g0, g1] at this
  · obtain ⟨i, j, θ, φ, a, b, ha, hb, e1, e2, f1, f2⟩ := hsame k l s t he hne
    rw [hdK, hdK, e2, f2, vertProj_smul, vertProj_smul]
    have := ht i j θ φ (by rw [← e1, ← f1]; exact he) fun h => hne (hLK e1 f1 h)
    rw [hdL, hdL] at this
    simpa [planeDet, mul_assoc, mul_left_comm, ← mul_sub, ha.ne', hb.ne'] using this
  · by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    obtain ⟨i, j, θ, φ, -, -, -, -, e1, -, f1, -⟩ := hsame k l s t he n1
    obtain ⟨j', q, φ', ψ, -, -, -, -, f1', -, g1, -⟩ := hsame l o t u he' n2
    rcases h3 i j q θ φ ψ (by rw [← e1, ← f1]; exact he) (by rw [← f1, ← g1]; exact he') with
      h | h | h
    · exact n1 (hLK e1 f1 h)
    · exact n2 (hLK f1 g1 h)
    · exact n3 (hLK e1 g1 h)

/-- The middles of the strands are off the link after the band. -/
theorem IsBandWindow.notMem_windowCarrier_one {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsBandWindow L c) {x : EuclideanSpace ℝ (Fin 3)} (h0 : |x 0| = c) (h1 : |x 1| < 1 / 4) :
    (x, (1 : ℝ)) ∉ windowCarrier L c := by
  rw [hL.mem_windowCarrier_iff_of_inside (p := (x, 1)) (h0.trans_lt hL.c_lt)
    (show |x 1| < 1 by linarith)]
  rintro ⟨-, h⟩
  have h' : x 0 ^ 2 = c ^ 2 * bandLevel (x 1) 1 := sub_eq_zero.1 h
  rw [bandLevel_of_ge _ (by norm_num), ← sq_abs (x 0), h0] at h'
  have := bandShape_neg (show x 1 ^ 2 - 1 / 16 < 0 by nlinarith [sq_abs (x 1), abs_nonneg (x 1)])
  nlinarith [pow_pos hL.c_pos 2]

/-- The velocity of a placed curve. -/
theorem deriv_windowPlacement_comp (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    (z : ℝ) {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => windowPlacement e z (γ s)) t =
      fderiv ℝ (windowPlacement e z) (γ t) (deriv γ t) :=
  ((((windowPlacement e z).contMDiff.contDiff).differentiable (by simp) (γ t)).hasFDerivAt
    |>.comp_hasDerivAt t h.hasDerivAt).deriv

/-- **The saddle step of a band in a placed window.**  The link after it is the placed top of
the band; off the middle of the window it runs in the direction of the link before it. -/
theorem IsBandWindow.exists_saddle {X : Σ P : PD, P.Orientation} (F : Knot.Frame X)
    (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : ℝ)
        {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
            (hL : IsBandWindow L c)
    (hF : ∀ i t, F.link i t = windowPlacement e z (L i t)) :
    ∃ (Y : Σ P : PD, P.Orientation) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link)
      (s : Knot.MovieStep X Y), s.kind = .saddle ∧ Knot.IsSaddleStep F G E s ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ ((windowPlacement e z).symm x, t) ∈ windowCarrier L c) ∧
        (∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) G.n,
          IsWindowTop L c K ∧ ∀ i t, G.link i t = windowPlacement e z (K i t)) ∧
        ∀ k s i θ, G.link k s = F.link i θ →
          (c < |(windowPlacement e z).symm (G.link k s) 0| ∨
            3 / 5 < |(windowPlacement e z).symm (G.link k s) 1|) →
          ∃ a : ℝ, 0 < a ∧ deriv (G.link k) s = a • deriv (F.link i) θ := by
  obtain ⟨m, K, hK⟩ := hL.exists_isWindowTop
  obtain ⟨S, hS⟩ := hL.exists_windowCobordism hK
  have hFL : F.link = placedLink e z L := Knot.Link.ext hF
  obtain ⟨D, hD⟩ := (exists_isProjectionOf_placedLink_iff e z K).2
    (hK.exists_isProjectionOf hL ((exists_isProjectionOf_placedLink_iff e z L).1
      ⟨F.diagram, hFL ▸ F.isProjectionOf⟩))
  obtain ⟨Q, o, comp, par, hm⟩ := PD.exists_presents D
  let G : Knot.Frame ⟨Q, o⟩ :=
    ⟨m, placedLink e z K, D, hD, comp, par, hm,
      (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨E, hE⟩ := S.exists_spaceMap (windowPlacement e z) (L₀' := F.link)
    (L₁' := G.link) hF fun _ _ => rfl
  have hEmem : ∀ x t, (x, t) ∈ E.carrier ↔
      ((windowPlacement e z).symm x, t) ∈ windowCarrier L c := by
    intro x t
    rw [hE, hS]
    refine ⟨?_, fun h => ⟨_, h, by simp⟩⟩
    rintro ⟨⟨y, τ⟩, hy, hxy⟩
    rw [Knot.spaceProd_apply, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simpa using hy
  refine ⟨⟨Q, o⟩, G, E,
    (.saddle, fun d d' => F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d'),
      fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
      fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
      fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty),
    rfl, hL.isSaddleStep (windowPlacement e z) (a := 1) one_ne_zero (vertProj_windowPlacement e z)
      (fun x => by rw [windowPlacement_apply_two, one_mul])
      (fun x => by
        rw [hFL]
        exact Knot.LinkCobordism.mem_carrier_image_link _ (fun _ _ => rfl) x)
      hEmem
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    hEmem, ⟨K, hK, fun _ _ => rfl⟩, fun k s i θ hks h => ?_⟩
  have hKs : K k s = L i θ := by
    simpa [G, placedLink_apply, hF] using hks
  obtain ⟨a, ha, had⟩ := hK.outside k s i θ hKs (by simpa [G, placedLink_apply] using h)
  refine ⟨a, ha, ?_⟩
  show deriv (fun t => windowPlacement e z (K k t)) s = _
  rw [show (F.link i : ℝ → (EuclideanSpace ℝ (Fin 3))) = fun t => windowPlacement e z (L i t) from
      funext (hF i),
    deriv_windowPlacement_comp e z (((L.contDiff i).differentiable (by simp)) θ),
    deriv_windowPlacement_comp e z (((K.contDiff k).differentiable (by simp)) s), had, hKs,
    map_smul]

end FarFloer.HaydenSundberg

end
