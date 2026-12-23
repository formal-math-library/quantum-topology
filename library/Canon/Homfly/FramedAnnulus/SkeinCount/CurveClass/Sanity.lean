import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscCycle

/-!
# Tests for the class of a curve

A map has a class exactly when it is continuous and sends the boundary into `L`, and the class is
unique.  On the closed disc it is the class of a disc of the library; a function counts its zeros,
and a reflection changes the sign.
-/

noncomputable section

open AlgebraicTopology Metric Set
open Canon.Models.CayleyDisc
open Canon.Models.DiscSimplexModel (root)
open JHolomorphic (discClass)
open scoped Manifold ContDiff

namespace SkeinCount.CurveClassSanity

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {X : Type} [TopologicalSpace X] {L : Set X} {u : S → X}
  {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- Exactly the continuous maps that send the boundary into `L` have a class, and only one. -/
theorem existsUnique_hasClass_iff [CompactSpace S] :
    (∃! A, HasClass L u A) ↔ Continuous u ∧ MapsTo u ((𝓡∂ 2).boundary S) L :=
  ⟨fun ⟨_, ⟨h, hL, _⟩, _⟩ => ⟨h, hL⟩, fun h => existsUnique_hasClass h.1 h.2⟩

/-- The inclusion of the disc in the plane has no class in the absolute homology of the plane. -/
theorem not_hasClass_absolute : ¬ ∃ A, HasClass (∅ : Set ℂ) val A := fun ⟨_, h⟩ =>
  h.2.1 ((mem_boundary_iff (pole true)).2 (norm_centre true))

/-- Only compact surfaces have a class. -/
theorem compactSpace (h : HasClass L u A) : CompactSpace S := by
  obtain ⟨_, _, z, hz, -⟩ := h
  have hK : IsCompact (⋃ σ ∈ z.support, range (SingularSimplex.toMap σ)) :=
    z.support.isCompact_biUnion fun σ _ =>
      isCompact_range (SingularSimplex.toMap σ).continuous
  refine ⟨hK.of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  refine closure_minimal (fun q hq => ?_) hK.isClosed ((𝓡∂ 2).dense_interior (M := S) p)
  by_contra h
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero hz.1 hq (hz.2.2 q hq) one_ne_zero
    (HomologousRel.of_mem ?_)
  rw [one_zsmul]
  refine (mem_singularChainsIn_iff z).2 fun σ hσ t ht => h ?_
  exact mem_biUnion hσ ⟨t, ht⟩

/-- On the closed disc the class is that of a disc. -/
theorem hasClass_disc {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1))
    (hL : MapsTo u (sphere 0 1) L) : HasClass L (fun p => u (val p)) A ↔ A = discClass L u := by
  have hc : Continuous fun p => u (val p) :=
    hu.comp_continuous continuous_val fun p => mem_closedBall_zero_iff.2 (norm_val_le p)
  obtain ⟨B, hB, hu⟩ := existsUnique_hasClass hc fun p hp =>
    hL (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))
  obtain ⟨_, _, z, hz, rfl⟩ := hasClass_iff.1 hB
  have h := relChainClass_push_disc hc hL hz
  exact ⟨fun hA => (hu A hA).trans h, fun hA => (hA.trans h.symm) ▸ hB⟩

/-- The class of the inclusion of the disc in the plane, away from zero. -/
theorem hasClass_val_iff (A) :
    HasClass ({0}ᶜ : Set ℂ) val A ↔ A = discClass ({0}ᶜ : Set ℂ) fun z => z :=
  hasClass_disc (u := fun z => z) continuousOn_id fun _ hz => ne_of_mem_sphere hz one_ne_zero

/-- This class is not zero. -/
theorem not_hasClass_val_zero : ¬ HasClass ({0}ᶜ : Set ℂ) val 0 := fun h =>
  zsmul_discClass_ne_zero one_ne_zero ((one_zsmul _).trans ((hasClass_val_iff 0).1 h).symm)

/-- A product of `n` different factors `z - a` with `|a| < 1` winds `n` times around zero. -/
theorem hasClass_prod {P : Finset ℂ} (hP : ∀ a ∈ P, ‖a‖ < 1) :
    HasClass ({0}ᶜ : Set ℂ) (fun p => ∏ a ∈ P, (val p - a))
      ((P.card : ℤ) • discClass ({0}ᶜ : Set ℂ) fun z => z) := by
  classical
  have hc : Continuous fun p => ∏ a ∈ P, (val p - a) :=
    continuous_finsetProd _ fun a _ => continuous_val.sub continuous_const
  have hv : ∀ a ∈ P, val (discRetraction a) = a := fun a ha => by
    show (max 1 ‖a‖)⁻¹ • a = a
    rw [max_eq_left (hP a ha).le, inv_one, one_smul]
  have h0 : ∀ p, ∏ a ∈ P, (val p - a) = 0 ↔ p ∈ P.image discRetraction := fun p => by
    simp only [Finset.prod_eq_zero_iff, sub_eq_zero, Finset.mem_image]
    exact exists_congr fun a => and_congr_right fun ha => by
      rw [← val_injective.eq_iff, hv a ha, eq_comm]
  have h1 : ∀ p ∈ P.image discRetraction, ‖val p‖ < 1 ∧ val p ∈ P := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    rw [hv a ha]
    exact ⟨hP a ha, ha⟩
  have hi : ∀ p ∈ P.image discRetraction, (𝓡∂ 2).IsInteriorPoint p := fun p hp => by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => (h1 p hp).1.ne ((mem_boundary_iff p).1 h)
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation Surface)
  refine hasClass_iff.2 ⟨hc, fun p hp hp0 => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1
    (hi p ((h0 p).1 hp0)) hp, z, hz, ?_⟩
  rw [relChainClass_push_zeros hc h0 hi (fun p hp => ?_) hz, Finset.card_image_of_injOn
    fun a ha b hb hab => (hv a ha).symm.trans ((congrArg val hab).trans (hv b hb))]
  have hf : HasDerivAt (fun w => (w - val p) * ∏ a ∈ P.erase (val p), (w - a))
      (∏ a ∈ P.erase (val p), (val p - a)) (val p) := by
    have hg : DifferentiableAt ℂ (fun w => ∏ a ∈ P.erase (val p), (w - a)) (val p) := by fun_prop
    refine (((hasDerivAt_id (val p)).sub_const (val p)).mul hg.hasDerivAt).congr_deriv ?_
    simp
  refine exists_hasDerivAt_chart (f := fun w => ∏ a ∈ P, (w - a)) (h1 p hp).1
    (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      (Finset.mul_prod_erase P (fun a => w - a) (h1 p hp).2).symm)) ?_
  exact Finset.prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm

/-- Read backwards, the disc has the opposite class. -/
theorem hasClass_reflection : HasClass ({0}ᶜ : Set ℂ) (fun p => root 1 * starRingEnd ℂ (val p))
    (-discClass ({0}ᶜ : Set ℂ) fun z => z) := by
  refine (hasClass_disc (u := fun z => root 1 * starRingEnd ℂ z) (by fun_prop) fun z hz => ?_).2 ?_
  · have h1 : root 1 ≠ 0 := by simp [root, Complex.ext_iff]
    simpa [h1] using ne_of_mem_sphere hz one_ne_zero
  · rw [JHolomorphic.Sanity.discClass_reflection, JHolomorphic.Sanity.discClass_id]

/-- Two discs have twice the class of one. -/
theorem hasClass_two_discs : HasClass ({0}ᶜ : Set ℂ) (Sum.elim val val)
    ((2 : ℤ) • discClass ({0}ᶜ : Set ℂ) fun z => z) := by
  rw [two_zsmul]
  exact ((hasClass_val_iff _).2 rfl).sumElim ((hasClass_val_iff _).2 rfl)

/-- The class does not depend on the parametrisation. -/
theorem hasClass_comp_biholomorphism {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    {e : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (he : BorderedRiemannSurface.IsBiholomorphism e) :
    HasClass L (u ∘ e) A ↔ HasClass L u A :=
  hasClass_comp_iff he

/-- The boundary of the class turns as often as the boundary curves, which have the surface on their
left: here `ψ` is any map of `L` to the circle, with the angles `g j` along these curves. -/
theorem turn_boundary [CompactSpace S] (h : HasClass L u A) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Function.Periodic (γ j) 1)
    (hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ 0 < BorderedRiemannSurface.boundarySpeed (γ j) univ t)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin n × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p)
    (ψ : C(L, Circle)) {g : Fin n → ℝ → ℝ} (hg : ∀ j, Continuous (g j))
    (hψ : ∀ j t (ht : u (γ j t) ∈ L), Circle.exp (g j t) = ψ ⟨u (γ j t), ht⟩) :
    SkeinsOnBranes.turn ψ ((relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom A) =
      ∑ j, (g j 1 - g j 0) :=
  h.turn_boundary hγ hb hu ψ hg hψ

end SkeinCount.CurveClassSanity

end
