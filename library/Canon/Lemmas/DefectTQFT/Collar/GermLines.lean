/-
The germ between two collars along which a ribbon graph is straight.
-/
import Canon.Lemmas.DefectTQFT.Collar.LineDerivative

/-!
# The germ between two straightening collars

Let a ribbon graph be straight near an end in a collar `c`, and let its figure contain the
straight ribbons of a second collar `c'` of the same end.  Then the germ `g` with `c' = c ∘ g`
keeps the short half lines over the marked points, and at their points multiplies the framing,
modulo the direction of the line, by positive numbers.

## Main results

* `DefectTQFT.exists_germ_keeps_lines`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {F : ClosedOrientedManifold 2}

/-- The germ between two collars in which a graph is straight keeps the lines over the marked
points, and sends their framings to positive multiples modulo the lines. -/
theorem exists_germ_keeps_lines {T : CobordismGraph (S := S) (S' := S') W}
    {c c' : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
    {P : Set (MarkedPoint C F)} (hP : P.Finite) (hpt : InjOn MarkedPoint.pt P) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hS : T.IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c')
    (hsub : ribbonsOver (collarLine c' top) P {v | -outward top * v ∈ Ioo 0 ε'} ⊆ T.figure.1)
    {g : EuclideanHalfSpace 1 × F.carrier → EuclideanHalfSpace 1 × F.carrier}
    {U : Set (EuclideanHalfSpace 1 × F.carrier)} (hU : IsOpen U)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U)
    (hg : ∀ q ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ g q)
    (hgc : ∀ q ∈ U, c (g q) = c' q) (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ δ > (0 : ℝ), (∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 < δ → q ∈ U) ∧
      ∀ p ∈ P, ∀ u ∈ Ico (0 : ℝ) δ, (g (halfLineMk u, p.pt)).2 = p.pt ∧
        ∃ b > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (fun y => (g (halfLineMk u, y)).2) p.pt p.vec :
          EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2)) := by
  have hσ : ∀ x : ℝ, -outward top * (-outward top * x) = x := outward_mul_self top
  have hgcont : ContinuousOn g U := fun q hq =>
    (hg q hq).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := (U ∩ g ⁻¹' {q | halfLineCoord q.1 < ε}) ∩ {q | halfLineCoord q.1 < ε'})
    ((hgcont.isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)).inter
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨⟨hU0 x, by
      show halfLineCoord (g (halfLineMk 0, x)).1 < ε
      rw [hg0 x, halfLineCoord_mk_of_nonneg le_rfl]
      exact hε⟩, by
      show halfLineCoord (halfLineMk 0) < ε'
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hε'⟩)
  have hmem : ∀ u ∈ Ico (0 : ℝ) δ, ∀ x,
      (halfLineMk u, x) ∈ U ∧ halfLineCoord (g (halfLineMk u, x)).1 < ε ∧ u < ε' := by
    intro u hu x
    obtain ⟨⟨h1, h2⟩, h3⟩ := hO (halfLineMk u, x) (by
      show halfLineCoord (halfLineMk u) < δ
      rw [halfLineCoord_mk_of_nonneg hu.1]
      exact hu.2)
    refine ⟨h1, h2, ?_⟩
    have h3' : halfLineCoord (halfLineMk u) < ε' := h3
    rwa [halfLineCoord_mk_of_nonneg hu.1] at h3'
  -- a framed point of `c'` is one of `c`
  have hmain : ∀ p ∈ P, ∀ u ∈ Ioo (0 : ℝ) δ, ∃ q ∈ P, (g (halfLineMk u, p.pt)).2 = q.pt ∧
      ∃ b > (0 : ℝ), ((mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) g (halfLineMk u, p.pt)
        ((0 : EuclideanSpace ℝ (Fin 1)), (p.vec : EuclideanSpace ℝ (Fin 2)))) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2 =
        b • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
    intro p hp u hu
    obtain ⟨hqU, hqε, huε⟩ := hmem u (Ioo_subset_Ico_self hu) p.pt
    set x₀ : EuclideanHalfSpace 1 × F.carrier := (halfLineMk u, p.pt) with hx₀
    set v : ℝ := -outward top * u with hv
    have hvu : -outward top * v = u := hσ u
    set B : EuclideanSpace ℝ (Fin (2 + 1)) :=
      (1 : ℝ) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c' top (v, y)) p.pt p.vec +
        (0 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => collarLine c' top (t, p.pt)) v 1
    obtain ⟨A, hz⟩ : ∃ A : EuclideanSpace ℝ (Fin (2 + 1)),
        (⟨collarLine c' top (v, p.pt), A, B, p.colour⟩ : Σ x : W.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ T.figure.1 :=
      ⟨_, hsub (mem_ribbonsOver_iff.2 ⟨p, hp, v, by rw [mem_ofPred_eq, hvu]; exact ⟨hu.1, huε⟩,
        1, one_pos, 1, one_pos, 0, rfl⟩)⟩
    have hpos : collarLine c' top (v, p.pt) = c (g x₀) := by
      show c' (halfLineMk (-outward top * v), p.pt) = _
      rw [hvu, hgc x₀ hqU]
    have hz' := hS.2.1.subset ⟨hz, ⟨g x₀, hqε, hpos.symm⟩⟩
    obtain ⟨q, hq, v', hv', α, -, β, hβ, γ, hzq⟩ := mem_ribbonsOver_iff.1 hz'
    have hptq : g x₀ = (halfLineMk (-outward top * v'), q.pt) :=
      hinj (hpos.symm.trans (congrArg Sigma.fst hzq))
    refine ⟨q, hq, congrArg Prod.snd hptq, β, hβ, ?_⟩
    have hB : B =
        β • (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c top (v', y)) q.pt q.vec :
          EuclideanSpace ℝ (Fin (2 + 1))) +
        γ • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => collarLine c top (t, q.pt)) v' 1 :
          EuclideanSpace ℝ (Fin (2 + 1))) :=
      congrArg (fun z : Σ x : W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
          (z.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hzq
    have hcd : ∀ y, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c y :=
      fun y => (hc y).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) g x₀ :=
      (hg x₀ hqU).mdifferentiableAt (by simp)
    set G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) g x₀ with hG
    set K : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk (-outward top * v'), q.pt) with hK
    have hS' : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c top (v', y)) q.pt q.vec :
        EuclideanSpace ℝ (Fin (2 + 1))) =
        K ((0 : EuclideanSpace ℝ (Fin 1)), (q.vec : EuclideanSpace ℝ (Fin 2))) :=
      mfderiv_face_slice (f := c) (a := halfLineMk (-outward top * v')) (x := q.pt) (hcd _) q.vec
    have hD' : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => collarLine c top (t, q.pt)) v' 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) = (-outward top) • K (halfAxis, 0) :=
      mfderiv_collarLine (show 0 < -outward top * v' from hv'.1) (hcd _)
    have hB' : B = K (G ((0 : EuclideanSpace ℝ (Fin 1)), (p.vec : EuclideanSpace ℝ (Fin 2)))) := by
      have h1 : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c' top (v, y)) p.pt p.vec :
          EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c' (halfLineMk (-outward top * v), p.pt)
            ((0 : EuclideanSpace ℝ (Fin 1)), (p.vec : EuclideanSpace ℝ (Fin 2))) :=
        mfderiv_face_slice (f := c') (a := halfLineMk (-outward top * v)) (x := p.pt)
          ((hc' _).mdifferentiableAt (by simp)) p.vec
      have h2 : (c' : _ → W.carrier) =ᶠ[𝓝 x₀] c ∘ g := by
        filter_upwards [hU.mem_nhds hqU] with y hy using (hgc y hy).symm
      have h3 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c' x₀ =
          (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (g x₀)).comp
            (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) g x₀) := by
        rw [h2.mfderiv_eq]
        exact mfderiv_comp x₀ (hcd _) hgd
      have h4 : B = (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => collarLine c' top (v, y)) p.pt p.vec :
          EuclideanSpace ℝ (Fin (2 + 1))) := by
        simp only [B]
        exact (congrArg₂ (· + ·) (one_smul ℝ _) (zero_smul ℝ _)).trans (add_zero _)
      refine h4.trans (h1.trans ?_)
      rw [hvu]
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) =>
          L ((0 : EuclideanSpace ℝ (Fin 1)), (p.vec : EuclideanSpace ℝ (Fin 2)))) h3).trans ?_
      exact congrArg (fun y => (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c y
        (G ((0 : EuclideanSpace ℝ (Fin 1)), (p.vec : EuclideanSpace ℝ (Fin 2)))) :
          EuclideanSpace ℝ (Fin (2 + 1)))) hptq
    have hKinj : Injective K :=
      ((hc (halfLineMk (-outward top * v'), q.pt)).mfderivToContinuousLinearEquiv
        (by simp)).injective
    set wp : EuclideanSpace ℝ (Fin 2) := p.vec
    set wq : EuclideanSpace ℝ (Fin 2) := q.vec
    have h5 : G ((0 : EuclideanSpace ℝ (Fin 1)), wp) =
        β • ((0 : EuclideanSpace ℝ (Fin 1)), wq) +
          (γ * -outward top) • (halfAxis, (0 : EuclideanSpace ℝ (Fin 2))) := by
      refine hKinj ((hB'.symm.trans hB).trans ?_)
      rw [map_add, map_smul, map_smul]
      exact congrArg₂ (· + ·) (congrArg (β • ·) hS')
        ((congrArg (γ • ·) hD').trans (smul_smul γ _ _))
    show (G ((0 : EuclideanSpace ℝ (Fin 1)), wp)).2 = β • wq
    rw [h5]
    simp
  refine ⟨δ, hδ, fun q hq => (hO q hq).1.1, fun p hp u hu => ?_⟩
  -- the position on the face is constant along the line
  have hmaps : MapsTo (fun t => (g (halfLineMk t, p.pt)).2) (Ico 0 δ) (MarkedPoint.pt '' P) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [hg0]
      exact mem_image_of_mem _ hp
    · obtain ⟨q, hq, h, -⟩ := hmain p hp t ⟨ht0, ht.2⟩
      exact ⟨q, hq, h.symm⟩
  have hcont : ContinuousOn (fun t => (g (halfLineMk t, p.pt)).2) (Ico 0 δ) :=
    continuous_snd.comp_continuousOn (hgcont.comp
      (continuous_halfLineMk.prodMk continuous_const).continuousOn fun t ht => (hmem t ht p.pt).1)
  have hconst : (g (halfLineMk u, p.pt)).2 = p.pt := by
    have h := isPreconnected_Ico.constant_of_mapsTo (hP.image _).isDiscrete hcont hmaps hu
      (show (0 : ℝ) ∈ Ico 0 δ from ⟨le_rfl, hδ⟩)
    simpa only [hg0] using h
  refine ⟨hconst, ?_⟩
  rcases hu.1.eq_or_lt with h0 | hu0
  · subst h0
    refine ⟨1, one_pos, ?_⟩
    have e : (fun y => (g (halfLineMk 0, y)).2) = id := funext fun y => by rw [hg0]; rfl
    rw [e, mfderiv_id, one_smul]
    rfl
  · obtain ⟨q, hq, h, b, hb, hd⟩ := hmain p hp u ⟨hu0, hu.2⟩
    obtain rfl : p = q := hpt hp hq (hconst.symm.trans h)
    refine ⟨b, hb, ?_⟩
    exact (snd_mfderiv_face (f := g) ((hg _ (hmem u hu p.pt).1).mdifferentiableAt (by simp))
      p.vec).trans hd

end DefectTQFT

end
