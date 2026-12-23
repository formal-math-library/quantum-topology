/-
The universal base is dominated by open sets of Euclidean spaces near its compact sets.
-/
import Canon.Lemmas.ChernSimons.Universal.ChainsToFinite
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Canon.Lemmas.Geometry.Manifold.SmoothDomination

/-!
# Domination of the universal base

Near a compact set the orbit space of the frames of `ℓ²` is deformed into that of the frames of
finitely many coordinates, which near a compact set is a smooth retract of an open set of a
Euclidean space.

## Main results

* `PrincipalBundle.IsSmooth.isDominatedNear_of_deformation`: a deformation into a bundle over a
  finite-dimensional manifold dominates compact sets.
* `ChernSimons.Universal.isDominatedNear_frameBase`: the universal base is dominated.
-/

open Bundle MulOpposite Set Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] {HN : Type}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless] {N : Type}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [Nonempty N]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G N} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- A compact set in the image of an open set of the total space that is deformed equivariantly into
a bundle over a finite-dimensional manifold is dominated. -/
theorem IsSmooth.isDominatedNear_of_deformation (hP : P.IsSmooth IM I IP) (hQ : Q.IsSmooth IN I IQ)
    {W : Set P.E} (hW : IsOpen W) {r : P.E → Q.E} (hr : ContMDiffOn IP IQ ∞ r W)
    (hrG : ∀ (g : G) p, p ∈ W → r (op g • p) = op g • r p)
    {ι : Q.E → P.E} {j : N → M} (hj : ContMDiff IN IM ∞ j)
    (hjι : ∀ q, j (Q.proj q) = P.proj (ι q))
    {K : ℝ × P.E → P.E} (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) IP ∞ K (univ ×ˢ W))
    (hKG : ∀ (g : G) t p, p ∈ W → K (t, op g • p) = op g • K (t, p))
    (hK₀ : ∀ p ∈ W, K (0, p) = p) (hK₁ : ∀ p ∈ W, K (1, p) = ι (r p))
    {C : Set M} (hC : IsCompact C) (hCW : C ⊆ P.proj '' W) : IsDominatedNear IM C := by
  have hQr : ContMDiffOn IP IN ∞ (fun p => Q.proj (r p)) W := hQ.contMDiff_proj.comp_contMDiffOn hr
  have hdr (V : TopologicalSpace.Opens M) (hV : (V : Set M) ⊆ P.proj '' W) :=
    hP.exists_descent (IT := 𝓘(ℝ, ℝ)) (T := ℝ) hW (f := fun x => Q.proj (r x.2))
      (hQr.comp contMDiff_snd.contMDiffOn fun x hx => hx.2) (fun g t p hp => by
        show Q.proj (r (op g • p)) = Q.proj (r p)
        rw [hrG g p hp, Q.proj_smul]) hV
  let V₁ : TopologicalSpace.Opens M := ⟨P.proj '' W, P.isOpenMap_proj W hW⟩
  obtain ⟨f₁, hf₁, hfr₁⟩ := hdr V₁ Subset.rfl
  have hC₁ : IsCompact ((fun b : V₁ => f₁ (0, b)) '' (Subtype.val ⁻¹' C)) :=
    (IsInducing.subtypeVal.isCompact_preimage' hC (by rw [Subtype.range_coe]; exact hCW)).image
      (hf₁.continuous.comp (Continuous.prodMk_right 0))
  obtain ⟨d, κ, U, ρ, W', hκ, hU, hρ, hW', hCW', hκW'⟩ :=
    exists_smooth_retraction_near_isCompact (I := IN) hC₁
  let V : TopologicalSpace.Opens M := ⟨P.proj '' (W ∩ (fun p => Q.proj (r p)) ⁻¹' W'),
    P.isOpenMap_proj _ (hQr.continuousOn.isOpen_inter_preimage hW hW')⟩
  have hV : (V : Set M) ⊆ P.proj '' W := image_mono inter_subset_left
  obtain ⟨f, hf, hfr⟩ := hdr V hV
  obtain ⟨h, hh, hhK⟩ := hP.exists_descent (IT := 𝓘(ℝ, ℝ)) (T := ℝ) hW (f := fun x => P.proj (K x))
    (hP.contMDiff_proj.comp_contMDiffOn hK) (fun g t p hp => by
      show P.proj (K (t, op g • p)) = P.proj (K (t, p))
      rw [hKG g t p hp, P.proj_smul]) hV
  have hfV (x : V) : f (0, x) ∈ W' := by
    obtain ⟨p, ⟨hp, hpW⟩, hpx⟩ := x.2
    have h' := hfr 0 p (hpx ▸ x.2) hp
    simp only [hpx] at h'
    exact h' ▸ hpW
  refine ⟨V, EuclideanSpace ℝ (Fin d), inferInstance, inferInstance, ⟨U, hU⟩,
    fun x => ⟨κ (f (0, x)), (hκW' _ (hfV x)).1⟩, fun u => j (ρ u), h, fun b hb => ?_, ?_, ?_, hh,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hCW hb
    refine ⟨p, ⟨hp, hCW' ⟨⟨P.proj p, mem_image_of_mem _ hp⟩, hb, ?_⟩⟩, rfl⟩
    exact hfr₁ 0 p (mem_image_of_mem _ hp) hp
  · exact fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (hκ.comp (hf.comp (contMDiff_const.prodMk contMDiff_id)) x)
  · exact hj.comp (hρ.comp_contMDiff contMDiff_subtype_val fun u => u.2)
  · obtain ⟨p, ⟨hp, -⟩, hpx⟩ := x.2
    have h' := hhK 0 p (hpx ▸ x.2) hp
    simp only [hpx] at h'
    rw [h', hK₀ p hp, hpx]
  · obtain ⟨p, ⟨hp, -⟩, hpx⟩ := x.2
    have h' := hhK 1 p (hpx ▸ x.2) hp
    have h'' := hfr 0 p (hpx ▸ x.2) hp
    simp only [hpx] at h' h''
    show h (1, x) = j (ρ (κ (f (0, x))))
    rw [(hκW' _ (hfV x)).2, h', h'', hK₁ p hp, hjι]

end PrincipalBundle

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] (R : FrameRep I G)

/-- **The universal base is dominated** by open sets of Euclidean spaces near its compact sets. -/
theorem isDominatedNear_frameBase {C : Set (frameBase R EllTwo)} (hC : IsCompact C) :
    IsDominatedNear 𝓘(ℝ, frameModel R EllTwo) C := by
  obtain ⟨N₁, hN₁⟩ := exists_subset_image_truncatable R hC
  set N := max R.n N₁
  have hne := nonempty_truncatable R (le_max_left R.n N₁)
  obtain ⟨r, D, hr, hrG, -, hD, hDG, hD₀, hD₁⟩ := exists_truncation R hne
  have := finiteDimensional_frameModel R (EuclideanSpace ℂ (Fin N))
  have : Nonempty (frameBase R (EuclideanSpace ℂ (Fin N))) :=
    ⟨frameProj R _ (r hne.some)⟩
  exact (frameBundle_isSmooth R EllTwo).isDominatedNear_of_deformation
    (frameBundle_isSmooth R (EuclideanSpace ℂ (Fin N))) (isOpen_truncatable R N) (r := r) hr hrG
    (ι := FrameSpace.map (coordIncl N) (adjoint_coordIncl_comp N))
    (contMDiff_frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N))
    (fun F => (frameProj_map R (coordIncl N) (adjoint_coordIncl_comp N) F).symm) (K := D) hD hDG hD₀
    (fun F hF => FrameSpace.ext (hD₁ F hF)) hC
    (hN₁.trans (image_mono (truncatable_mono R (le_max_right R.n N₁))))

end ChernSimons.Universal
