/-
The corners of triangles whose edges in the third set can be pushed into the second.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corners
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Corners up to homotopy

Let every loop in the third set at a common point be homotopic to one in the second, as for the
tori of two waves in common bands.  Then two triangles with joined third corners have joined first
ones, whatever the size of the families and the genus.

## Main definitions

* `FarFloer.Signs.HasLoopsIn`: loops in the second set are homotopic to loops in the first.

## Main results

* `FarFloer.Signs.joined_corners_of_loops`: joined third corners give joined first ones.
* `FarFloer.Signs.joined_corners_converse_of_loops`: joined first corners give joined last ones.
* `FarFloer.Signs.hasLoopsIn_bandCurve`: the tori of waves have this property.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.Isotopy
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Signs

section

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X}

/-- At the common points of `T` and `T'` every loop in `T'` is homotopic to one in `T`. -/
def HasLoopsIn (T T' : Set X) : Prop :=
  ∀ ⦃y : X⦄, y ∈ T → ∀ L : Path y y, (∀ r, L r ∈ T') →
    ∃ L' : Path y y, (∀ r, L' r ∈ T) ∧ L.Homotopic L'

/-- Homotopic paths in two sets bound a disc between them. -/
theorem nonempty_whitneyClass_of_homotopic {x y : X} {p q : Path x y} (hp : ∀ r, p r ∈ Ta)
    (hq : ∀ r, q r ∈ Tb) (h : q.Homotopic p) : Nonempty (WhitneyClass Ta Tb x y) := by
  obtain ⟨H⟩ := h
  obtain ⟨u, hu, -⟩ := exists_isWhitneyDisk_of_homotopic hp hq H
  exact ⟨Quot.mk _ ⟨u, hu⟩⟩

open Path.Homotopic.Quotient

/-- A path undone and done again cancels. -/
theorem symm_trans_cancel {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

/-- **Joined corners up to homotopy.**  If loops in the third set are homotopic to loops in the
second and the common points of these two sets are joined, triangles whose third corners are
joined have joined first and middle corners. -/
theorem joined_corners_of_loops (hloop : HasLoopsIn Tb Tc)
    (hjoined : ∀ y y' : ↥(Tb ∩ Tc), Nonempty (WhitneyClass Tb Tc (y : X) y'))
    ⦃x x' : ↥(Ta ∩ Tb)⦄ ⦃y y' : ↥(Tb ∩ Tc)⦄ ⦃v v' : ↥(Ta ∩ Tc)⦄
    (ψ : TriangleClass Ta Tb Tc (x : X) y v) (ψ' : TriangleClass Ta Tb Tc (x' : X) y' v')
    (hv : Nonempty (WhitneyClass Ta Tc (v : X) v')) :
    Nonempty (WhitneyClass Ta Tb (x : X) x') ∧ Nonempty (WhitneyClass Tb Tc (y : X) y') := by
  refine ⟨?_, hjoined y y'⟩
  obtain ⟨φ⟩ := hv
  obtain ⟨φ'⟩ := hjoined y y'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep φ'
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, C, hA, hC, hAC⟩ := exists_paths_of_disc hu
  obtain ⟨B, E, hB, hE, hBE⟩ := exists_paths_of_disc hu'
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h₁⟩ := exists_paths_of_triangle ht
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h₂⟩ := exists_paths_of_triangle ht'
  obtain ⟨L, hL, hL'⟩ := hloop y.2.1 (((C₁.trans C).trans C₂.symm).trans E.symm)
    (mem_trans (mem_trans (mem_trans hC₁ hC) (mem_symm hC₂)) (mem_symm hE))
  refine nonempty_whitneyClass_of_homotopic (p := (A₁.trans A).trans A₂.symm)
    (q := (B₁.trans L).trans (B.trans B₂.symm))
    (mem_trans (mem_trans hA₁ hA) (mem_symm hA₂))
    (mem_trans (mem_trans hB₁ hL) (mem_trans hB (mem_symm hB₂))) (eq.1 ?_)
  have h₂' := eq.2 h₂.symm₂
  rw [Path.trans_symm] at h₂'
  simp only [mk_trans, mk_symm] at h₂'
  simp only [mk_trans, mk_symm, ← eq.2 hL', eq.2 hBE, eq.2 hAC, eq.2 h₁, h₂', trans_assoc,
    symm_trans_cancel]

/-- **Joined corners up to homotopy, read backwards.**  If loops in the second set are homotopic
to loops in the third and the common points of these two sets are joined, triangles whose first
corners are joined have joined last and middle corners. -/
theorem joined_corners_converse_of_loops (hloop : HasLoopsIn Tc Tb)
    (hjoined : ∀ y y' : ↥(Tb ∩ Tc), Nonempty (WhitneyClass Tb Tc (y : X) y'))
    ⦃x x' : ↥(Ta ∩ Tb)⦄ ⦃y y' : ↥(Tb ∩ Tc)⦄ ⦃v v' : ↥(Ta ∩ Tc)⦄
    (ψ : TriangleClass Ta Tb Tc (x : X) y v) (ψ' : TriangleClass Ta Tb Tc (x' : X) y' v')
    (hx : Nonempty (WhitneyClass Ta Tb (x : X) x')) :
    Nonempty (WhitneyClass Ta Tc (v : X) v') ∧ Nonempty (WhitneyClass Tb Tc (y : X) y') := by
  refine ⟨?_, hjoined y y'⟩
  obtain ⟨φ⟩ := hx
  obtain ⟨φ'⟩ := hjoined y y'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep φ'
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_paths_of_disc hu
  obtain ⟨F, E, hF, hE, hFE⟩ := exists_paths_of_disc hu'
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h₁⟩ := exists_paths_of_triangle ht
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h₂⟩ := exists_paths_of_triangle ht'
  obtain ⟨L, hL, hL'⟩ := hloop y.2.2 (((B₁.symm.trans B).trans B₂).trans F.symm)
    (mem_trans (mem_trans (mem_trans (mem_symm hB₁) hB) hB₂) (mem_symm hF))
  refine nonempty_whitneyClass_of_homotopic (p := (A₁.symm.trans A).trans A₂)
    (q := (C₁.symm.trans L).trans (E.trans C₂))
    (mem_trans (mem_trans (mem_symm hA₁) hA) hA₂)
    (mem_trans (mem_trans (mem_symm hC₁) hL) (mem_trans hE hC₂)) (eq.1 ?_)
  have h₁' := eq.2 h₁.symm₂
  rw [Path.trans_symm] at h₁'
  simp only [mk_trans, mk_symm] at h₁'
  simp only [mk_trans, mk_symm, ← eq.2 hL', eq.2 hFE, eq.2 hAB, eq.2 h₂, h₁', trans_assoc,
    symm_trans_cancel]

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ}

/-- **Loops on the tori of waves.**  A loop on the torus of one small wave at a common point is
homotopic in the bands to one on the torus of the other. -/
theorem hasLoopsIn_bandCurve (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) :
    HasLoopsIn (torus (range ∘ bandCurve G v)) (torus (range ∘ bandCurve G v')) := by
  intro y hy L hL
  have hC := hG.isCurveFamily_bandCurve hv'
  choose τ hτ using fun r => exists_param_of_mem_torus (hL r)
  have hτc : Continuous τ := by
    rw [(isClosedEmbedding_torusParam hC).isEmbedding.continuous_iff]
    exact L.continuous.congr fun r => (hτ r).symm
  let P : ∀ k, Path (τ 0 k) (τ 1 k) := fun k =>
    ⟨⟨fun r => τ r k, (continuous_apply k).comp hτc⟩, rfl, rfl⟩
  choose θ hθ using fun k => Circle.exists_angle (ContinuousMap.id Circle) (P k)
  have hτθ : ∀ r, SymmetricProductSpace.mk (fun k => G k (θ k r, wave v' (θ k r))) = L r :=
    fun r => Eq.trans (congrArg _ (funext fun k => by
      rw [← show Circle.exp (θ k r) = τ r k from hθ k r]
      exact (hG.bandCurve_exp hv' k (θ k r)).symm)) (hτ r)
  -- the two waves agree at the angles of the common point
  have hw : ∀ r, L r = y → ∀ k, wave v (θ k r) = wave v' (θ k r) := fun r hr k => by
    obtain ⟨p, hp, hpy⟩ := hy
    obtain ⟨e, he⟩ := (mk_fibres p fun k => G k (θ k r, wave v' (θ k r))).1
      (hpy.trans (hr.symm.trans (hτθ r).symm))
    obtain ⟨s, hs⟩ := (hG.range_bandCurve v (e k)).subset (hp (e k))
    obtain ⟨-, -, h0⟩ := hG.exists_eq_of_mem hv hv' (i := e k) (j := k) (s := s) (t := θ k r)
      (hs.trans (congrFun he k).symm)
    rwa [wave_sub, sub_eq_zero] at h0
  let w : I × I → ℝ → ℝ := fun z t => (1 - (z.1 : ℝ)) * wave v' t + z.1 * wave v t
  let F : C(I × I, SymmetricProductSpace S d) :=
    ⟨fun z => SymmetricProductSpace.mk fun k => G k (θ k z.2, w z (θ k z.2)),
      SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
        (hG.isBand k).contMDiff.continuous.comp (by
          have := (contDiff_wave v).continuous
          have := (contDiff_wave v').continuous
          fun_prop))⟩
  have hF : ∀ s r, L r = y → F (s, r) = y := fun s r hr => by
    refine Eq.trans ?_ ((hτθ r).trans hr)
    show SymmetricProductSpace.mk _ = SymmetricProductSpace.mk _
    refine congrArg _ (funext fun k => congrArg (G k) (Prod.ext rfl ?_))
    show (1 - (s : ℝ)) * wave v' (θ k r) + s * wave v (θ k r) = wave v' (θ k r)
    rw [hw r hr k]
    ring
  let L' : Path y y := ⟨⟨fun r => F (1, r), by fun_prop⟩, hF 1 0 L.source, hF 1 1 L.target⟩
  refine ⟨L', fun r => ⟨_, fun k => ?_, rfl⟩, ⟨⟨⟨F, fun r => ?_, fun r => rfl⟩, fun s r hr => ?_⟩⟩⟩
  · simp only [comp_apply, hG.range_bandCurve]
    exact ⟨θ k r, congrArg (G k) (Prod.ext rfl (by simp [w]))⟩
  · refine Eq.trans ?_ (hτθ r)
    show SymmetricProductSpace.mk _ = SymmetricProductSpace.mk _
    exact congrArg _ (funext fun k => congrArg (G k) (Prod.ext rfl (by simp [w])))
  · rcases hr with rfl | rfl
    exacts [(hF s 0 L.source).trans L.source.symm, (hF s 1 L.target).trans L.target.symm]

end FarFloer.Signs

end
