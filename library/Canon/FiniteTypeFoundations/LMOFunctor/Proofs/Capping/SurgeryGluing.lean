/-
Surgery on the framed link of a surgery presentation, glued from the topological tubes of the
presentation.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.TubeComparison
import Canon.Lemmas.FiniteTypeFoundations.Capping.BoxTubes
import Canon.Lemmas.FiniteTypeFoundations.Capping.FramedTube
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedPresentation
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.TraceUnique

/-!
# The surgery of a presentation

The tubes of a surgery presentation have the framings of the presentation as their directions
`1`.  So the surgery on the framed link of its circles is the exterior of these tubes filled
along their parallels, and the inclusion of that exterior is smooth and positive away from them.

## Main results

* `FiniteTypeFoundations.exists_isSurgery_sphereTube_gluing`.
-/

open Set Metric Topology Function Kontsevich
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The closed tube is the closure of the open one. -/
theorem closedTube_eq_closure_openTube {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) :
    T.closedTube = closure T.openTube := by
  refine Subset.antisymm ?_ (closure_minimal (T.closedTube_eq ▸ subset_union_left)
    T.isClosed_closedTube)
  refine iUnion_subset fun i => ?_
  have hc : Continuous (T i) := (T.contMDiff i).continuous
  refine Subset.trans ?_ (closure_mono (subset_iUnion (fun j => T j '' (univ ×ˢ ball 0 1)) i))
  refine Subset.trans ?_ (image_closure_subset_closure_image hc)
  rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]

/-- The points off the closed tubes and their images under a homeomorphism which carries open
tubes to open tubes. -/
theorem notMem_closedTube_of_homeomorph {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T T' : Knot.Tube L}
    (e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ x, e x ∈ T'.openTube ↔ x ∈ T.openTube) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ T.closedTube) : e x ∉ T'.closedTube := by
  rw [closedTube_eq_closure_openTube] at hx ⊢
  rw [← mem_preimage, e.preimage_closure, show e ⁻¹' T'.openTube = T.openTube from ext h]
  exact hx

/-- **The surgery on the framed circles of a presentation, glued from its tubes.** -/
theorem exists_isSurgery_sphereTube_gluing (S : FramedTangleB (g + f) k)
    (Lk : Matrix (Fin k) (Fin k) ℤ) (hLk : IsCircleLinkingMatrix S Lk)
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space} (hJ : AreTubesOf S K J) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (circleFramedLink3 S Lk).toSphere N.carrier N.orientation ∧
      ∃ (j : ↥(⋃ i, sphereTube S.toTangleB (J i) '' (univ ×ˢ ball 0 1))ᶜ → N.carrier)
        (η : Fin k → closedBall (0 : ℂ) 1 × Circle → N.carrier)
        (c : Fin k → Circle → ↥(⋃ i, sphereTube S.toTangleB (J i) '' (univ ×ˢ ball 0 1))ᶜ),
        (∀ i u, (c i u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          sphereTube S.toTangleB (J i) (u, ((1 : Circle) : ℂ))) ∧
        Manifold3.IsDehnFillingGluing j η
          (fun i => Subtype.val ⁻¹' (sphereTube S.toTangleB (J i) '' (univ ×ˢ sphere 0 1))) c ∧
        ∃ g₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier,
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ g₁
            (⋃ i, sphereTube S.toTangleB (J i) '' (univ ×ˢ closedBall 0 2))ᶜ ∧
          ∀ x : ↥(⋃ i, sphereTube S.toTangleB (J i) '' (univ ×ˢ ball 0 1))ᶜ,
            (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
              (⋃ i, sphereTube S.toTangleB (J i) '' (univ ×ˢ closedBall 0 2)) →
            j x = g₁ x ∧ (Manifold.sphereOrientation 3).PreservesAt N.orientation g₁ x := by
  set L := circleLink3 S.toTangleB with hL
  -- a smooth tube along the framings
  let u : Fin k → ℝ → Space := fun i t => ofBoxSpace (S.circleFrame i (t / (2 * Real.pi)))
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    ofBoxSpace.contDiff.comp ((S.circleFrame_contDiff i).comp (contDiff_id.div_const _))
  have hup : ∀ i, Periodic (u i) (2 * Real.pi) := fun i t => by
    have e : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by field_simp
    simp only [u, e, S.circleFrame_periodic i _]
  have hut : ∀ i t (c : ℝ), u i t ≠ c • deriv (L i) t := fun i t c e => by
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (2 * Real.pi)⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * Real.pi)⁻¹
    have h2 := ofBoxSpace.hasFDerivAt.comp_hasDerivAt t
      (((S.circle_contDiff i).differentiable (by simp) _).hasDerivAt.scomp t h1)
    have hd : deriv (L i) t = _ := h2.deriv
    rw [hd] at e
    simp only [u, map_smul, smul_smul] at e
    rw [← map_smul] at e
    exact S.circleFrame_not_tangent i _ _ (ofBoxSpace_injective e)
  have hlk : ∀ i, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Lk i i = Knot.curveLinkingNumber (L i) fun t => L i t + ε • u i t := fun i => by
    obtain ⟨ε₀, hε₀, h⟩ := hLk
    refine ⟨ε₀, hε₀, fun ε hε => (h ε hε i i).trans ?_⟩
    congr 1 <;> funext t
    · exact (ofBoxSpace_apply _).symm
    · rw [← ofBoxSpace.map_smul, hL, circleLink3_apply, ← map_add, ofBoxSpace_apply]
      rfl
  obtain ⟨T, hTlk, hTu⟩ := Knot.Tube.exists_along_fields L hu hup hut hlk
  obtain ⟨hg, hd⟩ := hJ.isOpenEmbedding_sphereTube
  have hdir : ∀ i, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ z : Circle, ∃ p,
      T.toSphere.circleTube i p = sphereTube S.toTangleB (J i) (z, (δ : ℂ)) ∧ 0 < p.2.re := by
    intro i
    obtain ⟨δ₀, hδ₀, h⟩ := T.exists_pos_forall_re_pos i (hTu i) (hJ.contDiff_boxTube i)
      (fun t w _ => hJ.boxTube_periodic i w t) (hJ.boxTube_zero i) (hJ.exists_fderiv_boxTube i)
    refine ⟨δ₀, hδ₀, fun δ hδ z => ?_⟩
    obtain ⟨p, hp, hre⟩ := h δ hδ (Complex.arg (z : ℂ))
    exact ⟨(Circle.exp p.1, p.2), (T.toSphere.circleTube_exp i p.1 p.2).trans
      (congrArg Knot.stereoInv hp), hre⟩
  obtain ⟨r, hr, hr0, hsub, hfill⟩ := exists_dehnFillingGluing_of_tubes T.toSphere hg hd
    (fun i z => congrArg Knot.stereoInv ((hJ.boxTube_zero i _).trans (T.core i _).symm)) hdir
  -- the surgery
  obtain ⟨N, hN⟩ := Kirby.exists_closedOrientedManifold_isSurgery (circleFramedLink3 S Lk)
  refine ⟨N, hN, ?_⟩
  obtain ⟨-, T₀, hfr, h₀, g₀, hg₀, hsm, hor⟩ := hN
  let T₁ : Knot.Tube (circleFramedLink3 S Lk).toSphere.toLink := T.toSphere.scale r hr
  obtain ⟨Ξ, e, hΞ, hopen, he⟩ := Kirby.Trace.exists_homeomorph_boundary_of_sphereLinkingNumber_eq
    T₁ T₀ fun i => by
      refine Eq.trans ?_ (hfr i).symm
      rw [show T₁.corePair i = (T.scale r hr).toSphere.corePair i from
        Knot.Link.ext fun _ _ => rfl]
      exact hTlk r hr hr0 i
  obtain ⟨c₁, hc₁, hG⟩ := Kirby.Trace.isDehnSurgeryVia_boundary_tube T₁
  obtain ⟨j, η, c, hc, hgl, hjo⟩ :=
    hfill N.carrier _ _ ⟨c₁, hc₁, hG.of_homeomorph_right (e.trans h₀.symm)⟩
  refine ⟨j, η, c, hc, hgl, g₀ ∘ Ξ, hsm.comp Ξ.contMDiff.contMDiffOn fun x hx =>
    notMem_closedTube_of_homeomorph Ξ.toHomeomorph hopen fun h => hx (hsub h), fun x hx => ?_⟩
  have hx1 : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T₁.closedTube :=
    fun h => hx (hsub h)
  have hxo : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T₁.openTube :=
    fun h => hx1 (T₁.closedTube_eq ▸ Or.inl h)
  have hΞx := notMem_closedTube_of_homeomorph Ξ.toHomeomorph hopen hx1
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hey⟩ := he x hxo
    rw [hjo x hx hxo]
    refine h₀.symm_apply_eq.2 (Subtype.ext ?_)
    refine (congrArg (fun z => Subtype.val (e z)) (Subtype.ext (a2 := y) hy.symm)).trans ?_
    exact hey.trans (hg₀ _ fun h => hxo ((hopen x).1 h)).symm
  · have hat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g₀ (Ξ x) :=
      hsm.contMDiffAt (T₀.isClosed_closedTube.isOpen_compl.mem_nhds hΞx)
    exact Manifold.Orientation.PreservesAt.comp (hor (Ξ x) hΞx)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hΞ x)
      (hat.mdifferentiableAt (by simp)) (Ξ.mdifferentiable (by simp) x)

end FiniteTypeFoundations

end
