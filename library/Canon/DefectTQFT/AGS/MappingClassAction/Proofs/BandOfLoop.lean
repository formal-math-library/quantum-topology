import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.DefectTQFT.AGS.BandWindow
import Canon.Lemmas.DefectTQFT.AGS.CiliumPlane
import Canon.Lemmas.DefectTQFT.AGS.StandardModelGroup
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.TotallySplit

/-!
# The band of a simple loop of the standard graph

A loop of the surface of the standard pattern that is simple and meets the cilium only at the
vertex is the core of a smooth band in a closed surface.  The group of this surface less the point
`(1, 1)` of the band is free on the loops of the graph, with the word around the cilium becoming
the small circle of the band and the word of the loop becoming the core, up to inversion.

Route: the loop in the standard closed surface is carried onto a smooth curve by an isotopy; the
puncture is pushed down the plane of the cilium to a point next to the vertex, and inside the
window of a band about the curve to the point `(1, 1)`.  The loops once around the puncture
follow.

## Main results

* `DefectTQFT.AGS.exists_band_of_simpleLoop`
-/

open Set Function Metric Topology FactorizationHomology Surface
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

/-- A homeomorphism is bijective on the fundamental groups. -/
theorem bijective_mapOfEq_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (h : f x = y) :
    Bijective (FundamentalGroup.mapOfEq (f : C(X, Y)) h) := by
  have h' : f.symm y = x := by rw [← h, f.symm_apply_apply]
  refine ⟨LeftInverse.injective (g := FundamentalGroup.mapOfEq (f.symm : C(Y, X)) h') fun a => ?_,
    RightInverse.surjective (g := FundamentalGroup.mapOfEq (f.symm : C(Y, X)) h') fun a => ?_⟩
  all_goals
    induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ?_
    ext t
    simp

section Band

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- A band in the coordinates of the circle is a diffeomorphism onto an open set. -/
theorem exists_band_diffeomorph (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) {e : ℝ × ℝ → S}
    (he : Canon.IsAnnularBand (𝓡 2) e) :
    ∃ (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      ∀ x s, annulusMap Ψ (Circle.exp (2 * Real.pi * x), s) = Φ (e (x, s)) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hπ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (id : ℝ → ℝ)) :=
    (Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hπ
  have hcomp : b ∘ Prod.map (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (id : ℝ → ℝ) = e :=
    funext fun p => hbe p.1 p.2
  have hsurj : ∀ z : Circle × ℝ, ∃ p : ℝ × ℝ,
      Prod.map (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (id : ℝ → ℝ) p = z := fun z => by
    obtain ⟨a, ha⟩ := Circle.exp_surjective z.1
    exact ⟨(a / (2 * Real.pi), z.2), Prod.ext
      (by simp [mul_div_cancel₀ _ Real.two_pi_pos.ne', ha]) rfl⟩
  have hbs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ b := fun z => by
    obtain ⟨p, rfl⟩ := hsurj z
    exact IsLocalDiffeomorphAt.contMDiffAt_of_comp (H := ℝ × ℝ) (A := ℝ × ℝ) (hπ p)
      (hcomp ▸ he.contMDiff p)
  have hbl : ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ b z := fun z => by
    obtain ⟨p, rfl⟩ := hsurj z
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hbs y) ?_
    exact Manifold.bijective_mfderiv_of_comp_isLocalDiffeomorphAt (H := ℝ × ℝ) (M := ℝ × ℝ) (hπ p)
      (by simp)
      ((hbs _).mdifferentiableAt (by simp)) (hcomp ▸ he.bijective_mfderiv p)
  let U : TopologicalSpace.Opens M :=
    ⟨range (Φ ∘ b), (Φ.toHomeomorph.isOpenEmbedding.comp hb).isOpen_range⟩
  let r : Circle × ℝ → U := fun z => ⟨Φ (b z), z, rfl⟩
  have hr : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ r := fun z => by
    have h1 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        ((Subtype.val : U → M) ∘ r) z :=
      IsLocalDiffeomorphAt.comp (𝓡∂ 2) M (hbl z) (Φ.isLocalDiffeomorph (b z))
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r z)) h1 ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt
  have hbij : Bijective r := ⟨fun z z' h => hb.injective (Φ.injective (congrArg Subtype.val h)),
    fun u => by
      obtain ⟨z, hz⟩ := u.2
      exact ⟨z, Subtype.ext hz⟩⟩
  exact ⟨U, hr.diffeomorphOfBijective hbij, fun x s => congrArg Φ (hbe x s)⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The annulus may be turned and its two sides exchanged. -/
theorem exists_band_turn {U : TopologicalSpace.Opens M}
    (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (z₀ : Circle) {ε : ℝ}
    (hε : ε * ε = 1) :
    ∃ Ψ' : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U,
      (∀ z s, annulusMap Ψ' (z, s) = annulusMap Ψ (z₀ * z, ε * s)) ∧ core Ψ' = core Ψ := by
  let A : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.mulLeft z₀
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  let B : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun t => ε * t
      invFun := fun t => ε * t
      left_inv := fun t => show ε * (ε * t) = t by rw [← mul_assoc, hε, one_mul]
      right_inv := fun t => show ε * (ε * t) = t by rw [← mul_assoc, hε, one_mul]
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  refine ⟨(A.prodCongr B).trans Ψ, fun z s => rfl, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨z, s⟩, rfl, rfl⟩
    exact ⟨(z₀ * z, 0), rfl, congrArg (annulusMap Ψ) (Prod.ext rfl (mul_zero ε).symm)⟩
  · rintro ⟨⟨z, s⟩, rfl, rfl⟩
    exact ⟨(z₀⁻¹ * z, 0), rfl,
      congrArg (annulusMap Ψ) (Prod.ext (mul_inv_cancel_left z₀ z) (mul_zero ε))⟩

end Band

variable {g : ℕ}

/-- A simple closed curve of the standard surface is, up to a homeomorphism, the core of a smooth
band in a surface over the half-plane. -/
theorem exists_band_of_curve {C : Set (Surface.standard g)} (hC : IsSimpleClosedCurve C)
    {v : Surface.standard g} (hv : v ∈ C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M)
      (_ : Manifold.Orientation (𝓡∂ 2) M) (G : Surface.standard g ≃ₜ M)
      (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      IsOfType M g 0 0 ∧ annulusMap Ψ (1, 0) = G v ∧ core Ψ = G '' C := by
  have hS : IsOfType (Surface.standard g) g 0 0 :=
    isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hS.compactSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨c, F, -, -, -, hF⟩ := exists_isotopy_image_eq_smooth (M := Surface.standard g)
    isClosed_empty
    hC (disjoint_empty C)
  obtain ⟨M, _, _, _, oM, Φ, hM, -⟩ :=
    Skein.exists_halfSpace_model (standardOrientation g) hS
  obtain ⟨e, he, hce, -⟩ := c.exists_band (standardOrientation g).toOther
    (Module.finBasis ℝ (ℝ × ℝ)).orientation
  obtain ⟨U, Ψ, hΨ⟩ := exists_band_diffeomorph Φ he
  have hcore : core Ψ = (fun s => Φ s) '' c.range := by
    refine Set.ext fun m => ⟨?_, ?_⟩
    · rintro ⟨⟨z, s⟩, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      refine ⟨c (a / (2 * Real.pi)), mem_range_self _, ?_⟩
      have h := hΨ (a / (2 * Real.pi)) 0
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hce] at h
      exact h.symm
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(Circle.exp (2 * Real.pi * x), 0), rfl, (hΨ x 0).trans (congrArg Φ (hce x))⟩
  obtain ⟨x₀, hx₀⟩ : F 1 v ∈ c.range := hF ▸ mem_image_of_mem _ hv
  obtain ⟨Ψ', hΨ', hcore'⟩ := exists_band_turn Ψ (Circle.exp (2 * Real.pi * x₀)) (one_mul (1 : ℝ))
  refine ⟨M, inferInstance, hM.t2Space, hM.compactSpace, hM.connectedSpace, inferInstance,
    inferInstance, hM.boundarylessManifold (𝓡∂ 2), oM, (F 1).trans Φ.toHomeomorph, U, Ψ', hM,
    ?_, ?_⟩
  · rw [hΨ', mul_one, mul_zero, hΨ, hce]
    exact congrArg Φ hx₀
  · rw [hcore', hcore, ← hF, image_image]
    rfl

/-- **From a simple loop of the graph to a band.** -/
theorem exists_band_of_simpleLoop (hg : 0 < g)
    (γ : Path (basePoint (standardPattern g)) (basePoint (standardPattern g)))
    {w : FreeGroup (Fin (2 * g))}
    (hγ : FundamentalGroup.Concat.mk γ = graphClassHom (standardPattern g) w)
    (hinj : InjOn γ (Ico 0 1))
    (hcil : ∀ t, γ t ∈ cilium (standardPattern g) → t = 0 ∨ t = 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M)
      (_ : Manifold.Orientation (𝓡∂ 2) M) (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)
      (hc : Continuous (annulusMap Ψ)) (hi : Injective (annulusMap Ψ))
      (θ : FreeGroup (Fin (2 * g)) ≃* FundamentalGroup _ (bandBase hi)),
      IsOfType M g 0 0 ∧
      (θ (boundaryWord g) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hc hi)) ∨
        θ (boundaryWord g) =
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hc hi)))⁻¹) ∧
      (θ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop hc hi)) ∨
        θ w = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop hc hi)))⁻¹) := by
  obtain ⟨D, H, J, J', hD, hHe, hHr, hH, hJ, hJr, hJH, -, hJ', hbij, ⟨x, w₀, ℓ, ⟨a, ha⟩, hℓ, hR⟩,
    -, -⟩ := exists_standardModel_rim hg
  obtain ⟨P, hP, hP2, hPv, hPcil, hPdisc, habout⟩ := exists_ciliumPlane hg hD hHe hHr hH hJH
    (v := J' (basePoint (standardPattern g))) (hJ' _) w₀ ha ℓ hℓ
  -- the curve
  let γ' : Path (J' (basePoint (standardPattern g))) (J' (basePoint (standardPattern g))) :=
    γ.map J'.continuous
  have hγJ : ∀ t, (γ' t : Surface.standard g) = J (γ t) := fun t => hJ' _
  have hinj' : InjOn (γ'.map continuous_subtype_val) (Ico 0 1) := fun t ht t' ht' h =>
    hinj ht ht' (hJ.injective (by
      rw [← hγJ, ← hγJ]
      exact h))
  obtain ⟨η, hη, hηγ⟩ := exists_circleMap_of_injOn _ hinj'
  let C : Set (Surface.standard g) := range fun t => J (γ t)
  have hC : IsSimpleClosedCurve C := by
    have : C = range η := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨t, rfl⟩
        exact ⟨Circle.exp (2 * Real.pi * t), (hηγ t).trans (hγJ t)⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨b, rfl⟩ := Circle.exp_surjective z
        refine ⟨⟨Int.fract (b / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        show J (γ _) = _
        rw [← hγJ]
        refine (hηγ _).symm.trans (congrArg η (Circle.exp_eq_exp.2 ⟨-⌊b / (2 * Real.pi)⌋, ?_⟩))
        show 2 * Real.pi * Int.fract _ = _
        rw [Int.fract]
        field_simp
        push_cast
        ring
    rw [this]
    exact isSimpleClosedCurve_range_of_injective η hη
  have hvC : (J' (basePoint (standardPattern g)) : Surface.standard g) ∈ C :=
    ⟨0, by rw [hJ']; exact congrArg J γ.source⟩
  have hcol : ∀ s ∈ Icc (-2 : ℝ) 2, P !₂[0, s] ∈ C → s = -2 := by
    rintro s ⟨h1, h2⟩ ⟨t, ht⟩
    rcases lt_or_ge s 0 with h | h
    · obtain ⟨m, hm, hme⟩ := hPcil s h1 h
      have hb : γ t = basePoint (standardPattern g) := by
        rcases hcil t (hJ.injective (hme.trans ht.symm) ▸ hm) with h' | h' <;> rw [h']
        exacts [γ.source, γ.target]
      simp only [hb] at ht
      have he : (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) = !₂[0, -2] :=
        hP.injective (ht.symm.trans ((hJ' _).symm.trans hPv.symm))
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) he
    · exact absurd (hPdisc s h h2) fun hD' => (hJr.subset ⟨γ t, rfl⟩ : J (γ t) ∈ _)
        ((show J (γ t) = P !₂[0, s] from ht) ▸ hD')
  -- the band
  obtain ⟨M, _, _, _, _, _, _, _, oM, G, U, Ψ₁, hM, hΨ₁v, hΨ₁C⟩ := exists_band_of_curve hC hvC
  have hplanar : ∀ y : M, IsPlanarAt y := fun y => by
    have h : IsPlanarAt (G.symm y) :=
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) _, mem_chart_source _ _⟩
    simpa using h.map G.isOpenEmbedding
  let P' : EuclideanSpace ℝ (Fin 2) → M := G ∘ P
  have hP' : IsOpenEmbedding P' := G.isOpenEmbedding.comp hP
  have hP'v : P' !₂[0, -2] = annulusMap Ψ₁ (1, 0) := by
    show G (P _) = _
    rw [hPv, hΨ₁v]
  -- a point next to the vertex
  let N : Set M := annulusMap Ψ₁ '' ((Circle.exp '' Ioo (-3) 3) ×ˢ Ioo (-1 : ℝ) 1)
  have hN : IsOpen N := (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ₁).isOpenMap _
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).prod isOpen_Ioo)
  have hvN : P' !₂[0, -2] ∈ N := by
    rw [hP'v]
    exact ⟨(1, 0), ⟨⟨0, by norm_num, Circle.exp_zero⟩, by norm_num⟩, rfl⟩
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 (hN.preimage hP'.continuous) !₂[0, -2] hvN
  set τ := min (ρ / 4) 1 with hτd
  have hτ : 0 < τ := lt_min (by linarith) one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτρ : 4 * τ ≤ ρ := by linarith [min_le_left (ρ / 4) (1 : ℝ)]
  let b₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -2 + τ]
  let k : EuclideanSpace ℝ (Fin 2) → M := P' ∘ OpenPartialHomeomorph.univBall b₀ (2 * τ)
  have hk : IsOpenEmbedding k := hP'.comp (OpenPartialHomeomorph.isOpenEmbedding _
    (OpenPartialHomeomorph.univBall_source _ _))
  have hk0 : k 0 = P' b₀ := congrArg P' (OpenPartialHomeomorph.univBall_apply_zero _ _)
  have hkr : range k = P' '' ball b₀ (2 * τ) := by
    rw [range_comp, ← image_univ, ← OpenPartialHomeomorph.univBall_source b₀ (2 * τ),
      OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ (by linarith)]
  have hdb : dist b₀ !₂[0, -2] = τ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [b₀, Real.sqrt_sq hτ.le]
  have hkv : annulusMap Ψ₁ (1, 0) ∈ range k := by
    rw [hkr, ← hP'v]
    exact ⟨_, mem_ball'.2 (by rw [hdb]; linarith), rfl⟩
  have hkN : range k ⊆ N := by
    rw [hkr]
    rintro _ ⟨z, hz, rfl⟩
    refine hρN (mem_ball.2 ?_)
    have := dist_triangle z b₀ !₂[0, -2]
    rw [hdb] at this
    linarith [mem_ball.1 hz]
  have hqC : P' b₀ ∉ G '' C := by
    rintro ⟨y, hy, hye⟩
    have := hcol (-2 + τ) ⟨by linarith, by linarith⟩ (G.injective hye ▸ hy)
    linarith
  -- the band that has the point on its upper side
  obtain ⟨Ψ, hΨv, hΨC, hkj, hup⟩ :
      ∃ Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U,
        annulusMap Ψ (1, 0) = annulusMap Ψ₁ (1, 0) ∧ core Ψ = core Ψ₁ ∧
          range k ⊆ range (bandWindow (annulusMap Ψ)) ∧
          ∃ u, -1 < u 1 ∧ bandWindow (annulusMap Ψ) u = P' b₀ := by
    obtain ⟨⟨z, s⟩, ⟨⟨θ, hθ, rfl⟩, hs⟩, hq⟩ := hkN ⟨0, hk0⟩
    have hwin : ∀ (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (ε : ℝ), |ε| = 1 →
        (∀ z s, annulusMap Ψ (z, s) = annulusMap Ψ₁ (z, ε * s)) → ε * ε = 1 → 0 < ε * s →
        range k ⊆ range (bandWindow (annulusMap Ψ)) ∧
          ∃ u, -1 < u 1 ∧ bandWindow (annulusMap Ψ) u = P' b₀ := by
      intro Ψ ε hε hΨ hεε hpos
      have hmem : ∀ θ' s' : ℝ, θ' ∈ Ioo (-3 : ℝ) 3 → s' ∈ Ioo (-1 : ℝ) 1 →
          annulusMap Ψ₁ (Circle.exp θ', s') ∈ range (bandWindow (annulusMap Ψ)) := by
        intro θ' s' hθ' hs'
        have h1 : |ε * s'| < 1 := by rw [abs_mul, hε, one_mul]; exact abs_lt.2 hs'
        have h2 := mem_range_bandWindow (Ψ := annulusMap Ψ) (s := ε * s') (abs_lt.2 hθ') (by
          rw [abs_lt] at h1 ⊢
          constructor <;> linarith [h1.1, h1.2])
        rwa [hΨ, ← mul_assoc, hεε, one_mul] at h2
      refine ⟨hkN.trans ?_, ?_⟩
      · rintro _ ⟨⟨_, s'⟩, ⟨⟨θ', hθ', rfl⟩, hs'⟩, rfl⟩
        exact hmem θ' s' hθ' hs'
      · obtain ⟨u, hu⟩ := hmem θ s hθ hs
        rw [hq] at hu
        refine ⟨u, ?_, hu⟩
        have h1 := congrArg Prod.snd ((FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ₁).injective
          ((hΨ _ _).symm.trans (hu.trans hq.symm)))
        refine BandCoordinates.strictMono_squeeze.lt_iff_lt.1 ?_
        rw [squeeze_neg_one]
        have h2 : (1 + 2 * BandCoordinates.squeeze (u 1)) = ε * s := by
          simp only at h1
          rw [← h1, ← mul_assoc, hεε, one_mul]
        linarith
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · obtain ⟨Ψ, hΨ, hΨc⟩ := exists_band_turn Ψ₁ 1 (ε := -1) (by norm_num)
      simp only [one_mul] at hΨ
      exact ⟨Ψ, by rw [hΨ, mul_zero], hΨc,
        hwin Ψ (-1) (by norm_num) hΨ (by norm_num) (by linarith)⟩
    · refine absurd ?_ hqC
      rw [← hΨ₁C, ← hq]
      exact ⟨_, rfl, rfl⟩
    · exact ⟨Ψ₁, rfl, rfl, hwin Ψ₁ 1 abs_one (fun z s => by rw [one_mul]) (one_mul 1) (by linarith)⟩
  rw [← hΨv] at hP'v hkv
  rw [← hΨC] at hΨ₁C
  have hemb : IsEmbedding (annulusMap Ψ) :=
    (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ).isEmbedding
  let j := bandWindow (annulusMap Ψ)
  have hj : IsOpenEmbedding j := isOpenEmbedding_bandWindow hplanar hemb.continuous hemb.injective
  have hj0 : j 0 = annulusMap Ψ (1, 1) := bandWindow_zero
  have hCclosed : IsClosed (G '' C) :=
    (G.isClosedMap _ (isCompact_range (J.continuous.comp γ.continuous)).isClosed)
  -- the two pushes
  obtain ⟨h₁, hh₁, hfix₁, hout₁⟩ := exists_homeomorph_push_column hP' hCclosed
    (p := -2 + τ) (q := 2) (by linarith) fun s hs => by
      rintro ⟨y, hy, hye⟩
      have := hcol s ⟨by linarith [hs.1], hs.2⟩ (G.injective hye ▸ hy)
      linarith [hs.1]
  obtain ⟨u, hu, huq⟩ := hup
  obtain ⟨h₂, hh₂, hfix₂, hout₂⟩ := exists_homeomorph_push_upper hj hu
  have hfixC : ∀ m ∈ G '' C, h₂ m = m := fun m hm => by
    by_cases hmj : m ∈ range j
    · obtain ⟨u', rfl⟩ := hmj
      rw [← hΨ₁C] at hm
      exact hfix₂ u' (bandWindow_mem_core hemb.injective hm).le
    · exact hout₂ m hmj
  let f : Surface.standard g ≃ₜ M := (G.trans h₁).trans h₂
  have hfC : ∀ y ∈ C, f y = G y := fun y hy => by
    show h₂ (h₁ (G y)) = _
    rw [hfix₁ _ (mem_image_of_mem G hy), hfixC _ (mem_image_of_mem G hy)]
  have hf0 : f (D 0) = annulusMap Ψ (1, 1) := by
    rw [← hP2]
    show h₂ (h₁ (P' !₂[0, 2])) = _
    rw [hh₁, show (!₂[0, -2 + τ] : EuclideanSpace ℝ (Fin 2)) = b₀ from rfl, ← huq, hh₂, hj0]
  have hfv : f (J' (basePoint (standardPattern g))) = annulusMap Ψ (1, 0) := by
    rw [hfC _ hvC, ← hP'v]
    exact congrArg G hPv.symm
  let φ : ↥({D 0}ᶜ : Set (Surface.standard g)) ≃ₜ ↥({annulusMap Ψ (1, 1)}ᶜ : Set M) :=
    f.subtype fun y => by
      simp only [mem_compl_iff, mem_singleton_iff, ← hf0, f.injective.eq_iff]
  have hφv : φ (J' (basePoint (standardPattern g))) = bandBase hemb.injective := Subtype.ext hfv
  let Q : FreeGroup (Fin (2 * g)) ≃* FundamentalGroup.Concat ↥({D 0}ᶜ : Set (Surface.standard g))
      (J' (basePoint (standardPattern g))) := MulEquiv.ofBijective _ hbij
  let θ := (Q.trans (MulEquiv.inv' _).symm).trans
    (MulEquiv.ofBijective _ (bijective_mapOfEq_homeomorph φ hφv))
  let φC : C(↥({D 0}ᶜ : Set (Surface.standard g)), ↥({annulusMap Ψ (1, 1)}ᶜ : Set M)) := φ
  have hφv' : φC (J' (basePoint (standardPattern g))) = bandBase hemb.injective := hφv
  have hθ : ∀ b, θ b = (FundamentalGroup.mapOfEq φC hφv' (Q b).unop)⁻¹ := fun b =>
    map_inv (FundamentalGroup.mapOfEq φC hφv') (Q b).unop
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, oM, U, Ψ, hemb.continuous, hemb.injective, θ, hM, ?_, ?_⟩
  · -- the rim
    have hrangeP : range (h₁ ∘ P') = range P' := range_comp_eq_of_fixed h₁ hout₁
    have hrangej : range (h₂ ∘ j) = range j := range_comp_eq_of_fixed h₂ hout₂
    let Pf : EuclideanSpace ℝ (Fin 2) → M := fun v => f (P (v + !₂[0, 2]))
    have hPf : IsOpenEmbedding Pf := f.isOpenEmbedding.comp
      (hP.comp (Homeomorph.addRight _).isOpenEmbedding)
    have hPf0 : Pf 0 = annulusMap Ψ (1, 1) := by simp only [Pf, zero_add, hP2, hf0]
    have h1 : IsLoopAbout Pf (FundamentalGroup.mapOfEq φC hφv'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((w₀.trans ℓ).trans w₀.symm)))) :=
      habout.map hPf hPf0 _ hφv' fun z v hz => congrArg f hz
    let kf : EuclideanSpace ℝ (Fin 2) → M := h₂ ∘ k
    have hkf : IsOpenEmbedding kf := h₂.isOpenEmbedding.comp hk
    have hkf0 : kf 0 = annulusMap Ψ (1, 1) := by
      show h₂ (k 0) = _
      rw [hk0, ← huq, hh₂, hj0]
    have hkfv : (bandBase hemb.injective : M) ∈ range kf := by
      obtain ⟨v, hv⟩ := hkv
      refine ⟨v, ?_⟩
      show h₂ (k v) = _
      rw [hv]
      exact hfixC _ (hΨ₁C ▸ ⟨_, rfl, rfl⟩)
    obtain ⟨c, hc⟩ := exists_isLoopAbout hkf hkf0 hkfv
    have hsubj : range kf ⊆ range j := by
      show range (h₂ ∘ k) ⊆ _
      rw [range_comp h₂ k, ← hrangej, range_comp h₂ j]
      exact image_mono hkj
    have hsubP : range kf ⊆ range Pf := by
      have e : range Pf = h₂ '' range P' := by
        rw [← hrangeP, ← range_comp]
        exact ((Homeomorph.addRight (!₂[0, 2] : EuclideanSpace ℝ (Fin 2))).surjective).range_comp
          (fun v => h₂ (h₁ (P' v)))
      rw [e, range_comp, hkr]
      exact image_mono (image_subset_range _ _)
    have hcP := hc.mono hPf hPf0 hsubP
    have hcj := hc.mono hj hj0 hsubj
    have hrim := isLoopAbout_bandRimLoop hplanar hemb.continuous hemb.injective
    have hQR : (Q (boundaryWord g)).unop = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((w₀.trans ℓ).trans w₀.symm)) :=
      congrArg MulOpposite.unop hR
    rw [hθ, hQR]
    rcases h1.eq_or_eq_inv hcP with e | e <;> rw [e]
    · rcases hcj.eq_or_eq_inv hrim with e' | e' <;> rw [e']
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    · rcases hcj.eq_or_eq_inv hrim with e' | e' <;> rw [e', inv_inv]
      exacts [Or.inl rfl, Or.inr rfl]
  · -- the loop
    let l : Path (bandBase hemb.injective) (bandBase hemb.injective) :=
      (γ'.map φ.continuous).cast hφv.symm hφv.symm
    have hlC : ∀ t, (l t : M) ∈ annulusMap Ψ '' {p | p.2 = 0} := fun t => by
      show f (γ' t) ∈ core Ψ
      rw [hγJ, hfC _ (mem_range_self t), hΨ₁C]
      exact mem_image_of_mem G (mem_range_self t)
    have hlinj : InjOn l (Ico 0 1) := fun t ht t' ht' h =>
      hinj' ht ht' (congrArg Subtype.val (φ.injective h))
    have hQw : (Q w).unop = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
      show (FundamentalGroup.Concat.map J' rfl (graphClassHom (standardPattern g) w)).unop = _
      rw [← hγ, map_concat_mk]
      rfl
    have hmap : FundamentalGroup.mapOfEq φC hφv'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := by
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    rw [hθ, hQw, hmap]
    rcases eq_bandCoreLoop_or_inv hemb l hlC hlinj with e | e <;> rw [e]
    exacts [Or.inr rfl, Or.inl (inv_inv _)]

end DefectTQFT.AGS
