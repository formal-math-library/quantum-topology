/-
An isotopy that brings the zero level of a height to the middle of the annuli near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Collar
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Shear
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollarGermRel
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Straightening a level near the sutures

Let a function vanish on the sutures and increase across each open annulus.  In a side collar its
zero level near a suture is the graph of a function of the depth and the point of the circle,
which vanishes at depth zero.  A shift along the coordinate by a cut-off of that function is an
isotopy that fixes the boundary and carries the level to the middle `coord = 0`.

## Main results

* `Sutured.Moves.SideCollar.exists_straightening`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Moves

open Manifold (halfLineCoord halfLineMk)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

namespace SideCollar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (C : SideCollar γ)

/-- The collar over the `i`-th collar of an annulus, in depth, angle and coordinate. -/
def band (i : Fin γ.numAnnuli) (q : (EuclideanHalfSpace 1 × Circle) × ℝ) : M :=
  C.collar (q.1.1, γ.collarToBoundary i (q.1.2, q.2))

theorem isLocalDiffeomorph_band (i : Fin γ.numAnnuli) :
    IsLocalDiffeomorph (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (C.band i) := by
  let e : ((EuclideanHalfSpace 1 × Circle) × ℝ)
      ≃ₘ^∞⟮((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ), (𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))⟯
        EuclideanHalfSpace 1 × Circle × ℝ :=
    { toEquiv := Equiv.prodAssoc _ _ _
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  intro q
  exact IsLocalDiffeomorphAt.comp (𝓡∂ 3) M
    (IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorph q)
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
        (γ.isLocalDiffeomorph_collarToBoundary i)) (e q)))
    (C.isLocalDiffeomorph _)

theorem injective_band (i : Fin γ.numAnnuli) : Injective (C.band i) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (C.isOpenEmbedding.injective h)
  obtain ⟨h3, h4⟩ := Prod.mk.inj (γ.injective_collarToBoundary i h2)
  exact Prod.ext (Prod.ext h1 h3) h4

theorem isOpenEmbedding_band (i : Fin γ.numAnnuli) : Topology.IsOpenEmbedding (C.band i) :=
  .of_continuous_injective_isOpenMap (C.isLocalDiffeomorph_band i).contMDiff.continuous
    (C.injective_band i) (C.isLocalDiffeomorph_band i).isLocalHomeomorph.isOpenMap

theorem disjoint_range_band {i j : Fin γ.numAnnuli} (h : i ≠ j) :
    Disjoint (range (C.band i)) (range (C.band j)) :=
  disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ => h (γ.eq_of_collarToBoundary_eq
    (Prod.mk.inj (C.isOpenEmbedding.injective (ha.trans hb.symm))).2).1

theorem band_boundary (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    C.band i ((halfLineMk 0, z), t) = γ.collar i (z, t) :=
  C.apply_zero _

theorem coord_band {i : Fin γ.numAnnuli} {q : (EuclideanHalfSpace 1 × Circle) × ℝ}
    (hx : halfLineCoord q.1.1 ≤ 2) (ht : |q.2| ≤ 3 / 2) : C.coord (C.band i q) = q.2 := by
  rw [band, C.coord_apply hx, C.coordinate_collar, Profile.saturate_of_abs_le ht]

/-- In the collar over an annulus, a shift along the coordinate straightens the zero level of a
function that increases across the annulus. -/
theorem exists_straightening_annulus (i : Fin γ.numAnnuli) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ z t, t ∈ Ioo (-1 : ℝ) 1 → 0 < deriv (fun s => f (γ.collar i (z, s))) t)
    (hsut : ∀ z, f (γ.suture i z) = 0) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q) ∧
      (∀ τ q, q ∉ range (C.band i) → H τ q = q) ∧
      ∀ z, ∀ᶠ q in 𝓝 (γ.suture i z),
        (f ((H 1).symm q) < 0 ↔ C.coord q < 0) ∧ (f ((H 1).symm q) = 0 ↔ C.coord q = 0) := by
  set I2 := (𝓡∂ 1).prod (𝓡 1)
  set F : (EuclideanHalfSpace 1 × Circle) × ℝ → ℝ := f ∘ C.band i
  have hF : ContMDiff (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    hf.comp (C.isLocalDiffeomorph_band i).contMDiff
  -- the derivative across
  set D : (EuclideanHalfSpace 1 × Circle) × ℝ → ℝ := fun q =>
    mfderiv (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F q
      ((0, 1) : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
  have hDs : Continuous D := by
    have h1 : ContMDiff (I2.prod 𝓘(ℝ, ℝ)) I2.tangent ∞
        fun q : (EuclideanHalfSpace 1 × Circle) × ℝ =>
          (⟨q.1, 0⟩ : TangentBundle I2 (EuclideanHalfSpace 1 × Circle)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace I2)).comp contMDiff_fst
    have h2 : ContMDiff (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : (EuclideanHalfSpace 1 × Circle) × ℝ => (⟨q.2, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      ((contMDiff_vectorSpace_iff_contDiff (V := fun t : ℝ => (1 : TangentSpace 𝓘(ℝ, ℝ) t))).2
        contDiff_const).comp contMDiff_snd
    exact ContMDiff.continuous (I := I2.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) fun q =>
      Manifold.contMDiffAt_mfderiv_apply (hF q)
        ((contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)) q)
  have hDd : ∀ p t, HasDerivAt (fun s => F (p, s)) (D (p, t)) t := by
    intro p t
    have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (I2.prod 𝓘(ℝ, ℝ))
        (fun s : ℝ => ((p, s) : (EuclideanHalfSpace 1 × Circle) × ℝ)) t _ :=
      (hasMFDerivAt_const p t).prodMk (hasMFDerivAt_id t)
    have h := ((hF (p, t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hl
    have h' : HasDerivAt (fun s => F (p, s)) _ t :=
      HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (hasMFDerivAt_iff_hasFDerivAt.1 h)
    refine h'.congr_deriv ?_
    rfl
  -- the signs near depth zero
  have hline : ∀ z, StrictMonoOn (fun t => f (γ.collar i (z, t))) (Icc (-1) 1) := fun z =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.continuous.comp ((γ.collar i).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn
      fun t ht => hpos z t (interior_Icc (a := (-1 : ℝ)) (b := 1) ▸ ht)
  obtain ⟨δ₁, hδ₁, hnear⟩ : ∃ δ₁ > 0, ∀ q : (EuclideanHalfSpace 1 × Circle) × ℝ,
      halfLineCoord q.1.1 < δ₁ → |q.2| ≤ 1 / 2 →
        0 < D q ∧ (q.2 ≤ -(1 / 4) → F q < 0) ∧ (1 / 4 ≤ q.2 → 0 < F q) := by
    have hev : ∀ a : Circle × ℝ, a ∈ univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) →
        ∀ᶠ q : (EuclideanHalfSpace 1 × Circle) × ℝ in 𝓝 ((halfLineMk 0, a.1), a.2),
          0 < D q ∧ (q.2 ≤ -(1 / 4) → F q < 0) ∧ (1 / 4 ≤ q.2 → 0 < F q) := by
      rintro ⟨z, t⟩ ⟨-, ht⟩
      have hfc : (fun s => F ((halfLineMk 0, z), s)) = fun s => f (γ.collar i (z, s)) :=
        funext fun s => congrArg f (C.band_boundary i z s)
      have hI : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hD0 : 0 < D ((halfLineMk 0, z), t) := by
        rw [← (hDd (halfLineMk 0, z) t).deriv, hfc]
        exact hpos z t hI
      have hs0 : f (γ.collar i (z, 0)) = 0 := hsut z
      have hm : t < 0 → F ((halfLineMk 0, z), t) < 0 := fun h => by
        show f _ < 0
        rw [C.band_boundary, ← hs0]
        exact hline z (Ioo_subset_Icc_self hI) ⟨by norm_num, by norm_num⟩ h
      have hp : 0 < t → 0 < F ((halfLineMk 0, z), t) := fun h => by
        show 0 < f _
        rw [C.band_boundary, ← hs0]
        exact hline z ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hI) h
      refine (hDs.continuousAt.eventually (lt_mem_nhds hD0)).and (Eventually.and ?_ ?_)
      · rcases lt_or_ge t 0 with h | h
        · exact (hF.continuous.continuousAt.eventually (gt_mem_nhds (hm h))).mono fun q hq _ => hq
        · exact (continuous_snd.continuousAt.eventually
            (lt_mem_nhds (show -(1 / 4 : ℝ) < t by linarith))).mono fun q hq h' =>
              absurd h' (not_le.2 hq)
      · rcases lt_or_ge 0 t with h | h
        · exact (hF.continuous.continuousAt.eventually (lt_mem_nhds (hp h))).mono fun q hq _ => hq
        · exact (continuous_snd.continuousAt.eventually
            (gt_mem_nhds (show t < 1 / 4 by linarith))).mono fun q hq h' =>
              absurd h' (not_le.2 hq)
    let S : Set (EuclideanHalfSpace 1 × (Circle × ℝ)) :=
      interior {a | |a.2.2| ≤ 1 / 2 → 0 < D ((a.1, a.2.1), a.2.2) ∧
        (a.2.2 ≤ -(1 / 4) → F ((a.1, a.2.1), a.2.2) < 0) ∧
        (1 / 4 ≤ a.2.2 → 0 < F ((a.1, a.2.1), a.2.2))}
    obtain ⟨u, v, hu, -, hsu, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := halfLineMk 0))
      ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)))
      (isOpen_interior (s := _)) (n := S) (by
        rintro ⟨r, a⟩ ⟨hr, ha⟩
        obtain rfl : r = halfLineMk 0 := hr
        refine mem_interior_iff_mem_nhds.2 ?_
        have hc : Continuous fun b : EuclideanHalfSpace 1 × Circle × ℝ =>
            ((b.1, b.2.1), b.2.2) := by fun_prop
        filter_upwards [(hc.continuousAt (x := (halfLineMk 0, a))).eventually (hev a ha)] with b hb
        exact fun _ => hb)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hu.preimage Manifold.continuous_halfLineMk).mem_nhds (hsu rfl :
        halfLineMk 0 ∈ u))
    refine ⟨δ, hδ, fun q hx ht => ?_⟩
    have hmem : q.1.1 ∈ u := by
      have := hball (show halfLineCoord q.1.1 ∈ Metric.ball (0 : ℝ) δ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero,
          abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
        exact hx)
      simpa using this
    exact interior_subset (huv (mk_mem_prod hmem
      (hv (show (q.1.2, q.2) ∈ univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) from
        ⟨mem_univ _, abs_le.1 ht⟩)))) ht
  -- freeze the depth and cut off along the coordinate
  obtain ⟨ρ, hρs, hρid, -, -, -, hρ0, hρle⟩ :=
    Manifold.exists_plateau (show 0 < δ₁ / 3 by positivity)
  set G₀ : (EuclideanHalfSpace 1 × Circle) × ℝ → ℝ := fun q =>
    F ((halfLineMk (ρ (halfLineCoord q.1.1)), q.1.2), q.2)
  have hG₀ : ContMDiff (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G₀ := by
    refine hF.comp (((Manifold.contMDiff_halfLineMk_comp (hρs.contMDiff.comp
      (Manifold.contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_fst)))
        fun q => hρ0 _ (Manifold.halfLineCoord_nonneg _)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd)
  have hx₁ : ∀ r : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMk (ρ (halfLineCoord r))) ≤ 2 * (δ₁ / 3) := fun r => by
    rw [Manifold.halfLineCoord_mk_of_nonneg (hρ0 _ (Manifold.halfLineCoord_nonneg _))]
    exact hρle _
  have hx₁' : ∀ r : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMk (ρ (halfLineCoord r))) < δ₁ := fun r =>
    lt_of_le_of_lt (hx₁ r) (by linarith)
  obtain ⟨B₀, hB₀⟩ := ((((isCompact_Icc (a := (0 : ℝ)) (b := 2 * (δ₁ / 3))).image
    Manifold.continuous_halfLineMk).prod (isCompact_univ (X := Circle))).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hF.continuous.continuousOn
  set B := max B₀ 1
  set ε := 1 / (4 * B)
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hε : 0 < ε := by positivity
  have hG₀b : ∀ q : (EuclideanHalfSpace 1 × Circle) × ℝ, |q.2| ≤ 1 → |ε * G₀ q| ≤ 1 / 4 := by
    intro q hq
    have h := hB₀ ((halfLineMk (ρ (halfLineCoord q.1.1)), q.1.2), q.2)
      ⟨⟨⟨halfLineCoord (halfLineMk (ρ (halfLineCoord q.1.1))),
        ⟨Manifold.halfLineCoord_nonneg _, hx₁ _⟩, Manifold.halfLineMk_coord _⟩, mem_univ _⟩,
        abs_le.1 hq⟩
    rw [Real.norm_eq_abs] at h
    have h' : |G₀ q| ≤ B := h.trans (le_max_left _ _)
    rw [abs_mul, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left h' hε.le).trans_eq ?_
    simp only [ε]
    field_simp
  set b : ℝ → ℝ := fun t => depthBump (1 / 4) (t ^ 2) with hbdef
  have hbs : ContDiff ℝ ∞ b := (contDiff_depthBump _).comp (contDiff_id.pow 2)
  have hb1 : ∀ t : ℝ, t ^ 2 ≤ 1 / 8 → b t = 1 := fun t ht =>
    depthBump_eq_one (by norm_num) (by linarith)
  have hb0 : ∀ t : ℝ, 1 / 2 ≤ |t| → b t = 0 := fun t ht =>
    depthBump_eq_zero (by norm_num) (by nlinarith [sq_abs t])
  have hb01 : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t => depthBump_mem_Icc _ _
  have hbd : ∀ t, HasDerivAt b (deriv b t) t := fun t =>
    ((hbs.differentiable (by simp)) t).hasDerivAt
  have hanti : Antitone (depthBump (1 / 4)) := fun s t hst => sub_le_sub_left
    (Real.smoothTransition.monotone (by linarith)) 1
  have hbt : ∀ t, t * deriv b t ≤ 0 := fun t => by
    have hb' : HasDerivAt b (deriv (depthBump (1 / 4)) (t ^ 2) * (2 * t)) t := by
      refine ((((contDiff_depthBump (1 / 4)).differentiable (by simp)) (t ^ 2)).hasDerivAt.comp t
        (hasDerivAt_pow 2 t)).congr_deriv ?_
      simp
    rw [hb'.deriv]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (hanti.deriv_nonpos (x := t ^ 2)) (sq_nonneg t)]
  have hbflat : ∀ t : ℝ, t ^ 2 < 1 / 8 → deriv b t = 0 := fun t ht => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      (((continuous_pow 2).continuousAt.eventually (gt_mem_nhds ht)).mono fun u hu =>
        hb1 u hu.le), deriv_const]
  have hbfar : ∀ t : ℝ, 1 / 2 < |t| → deriv b t = 0 := fun t ht => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun u hu => hb0 u hu.le),
      deriv_const]
  set G : (EuclideanHalfSpace 1 × Circle) × ℝ → ℝ := fun q =>
    b q.2 * (ε * G₀ q) + (1 - b q.2) * q.2
  set dG : (EuclideanHalfSpace 1 × Circle) × ℝ → ℝ := fun q =>
    deriv b q.2 * (ε * G₀ q - q.2) +
      (b q.2 * (ε * D ((halfLineMk (ρ (halfLineCoord q.1.1)), q.1.2), q.2)) + (1 - b q.2))
  have hG : ContMDiff (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G :=
    ((hbs.contMDiff.comp contMDiff_snd).mul (contMDiff_const.mul hG₀)).add
      ((contMDiff_const.sub (hbs.contMDiff.comp contMDiff_snd)).mul contMDiff_snd)
  have hGd : ∀ p t, HasDerivAt (fun s => G (p, s)) (dG (p, t)) t := fun p t => by
    refine (((hbd t).mul ((hDd (halfLineMk (ρ (halfLineCoord p.1)), p.2) t).const_mul ε)).add
      (((hbd t).const_sub 1).mul (hasDerivAt_id t))).congr_deriv ?_
    simp only [dG, G₀, id]
    ring
  have hGpos : ∀ q, 0 < dG q := by
    intro q
    rcases le_or_gt |q.2| (1 / 2) with hq | hq
    · obtain ⟨hD, hn, hp⟩ := hnear ((halfLineMk (ρ (halfLineCoord q.1.1)), q.1.2), q.2) (hx₁' _) hq
      have h2 : 0 < b q.2 * (ε * D ((halfLineMk (ρ (halfLineCoord q.1.1)), q.1.2), q.2)) +
          (1 - b q.2) := by
        rcases (hb01 q.2).1.eq_or_lt with h | h
        · rw [← h]; simp
        · linarith [mul_pos h (mul_pos hε hD), (hb01 q.2).2]
      have h1 : 0 ≤ deriv b q.2 * (ε * G₀ q - q.2) := by
        rcases lt_or_ge (q.2 ^ 2) (1 / 8) with h | h
        · rw [hbflat _ h, zero_mul]
        · obtain ⟨hl, hu⟩ := abs_le.1 (hG₀b q (by linarith))
          rcases lt_or_ge 0 q.2 with hs | hs
          · have : deriv b q.2 ≤ 0 := by nlinarith [hbt q.2]
            exact mul_nonneg_of_nonpos_of_nonpos this (by nlinarith)
          · have hs' : q.2 < 0 := lt_of_le_of_ne hs fun e => by rw [e] at h; norm_num at h
            have : 0 ≤ deriv b q.2 := by nlinarith [hbt q.2]
            exact mul_nonneg this (by nlinarith)
      show 0 < dG q
      simp only [dG]
      linarith
    · simp [dG, hbfar _ hq, hb0 _ hq.le]
  have hGB : ∀ q, |G q - q.2| ≤ 1 := by
    intro q
    rcases le_or_gt |q.2| (1 / 2) with hq | hq
    · have h := hG₀b q (by linarith)
      rw [show G q - q.2 = b q.2 * (ε * G₀ q - q.2) by simp only [G]; ring, abs_mul,
        abs_of_nonneg (hb01 _).1]
      calc b q.2 * |ε * G₀ q - q.2| ≤ 1 * (1 / 4 + 1 / 2) :=
            mul_le_mul (hb01 _).2 ((abs_sub _ _).trans (add_le_add h hq)) (abs_nonneg _)
              zero_le_one
        _ ≤ 1 := by norm_num
    · simp [G, hb0 _ hq.le]
  have := Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace 1
  obtain ⟨φ, hφ, hroot⟩ := exists_smooth_root hG hGd hGpos hGB
  have hφ0 : ∀ z, φ (halfLineMk 0, z) = 0 := fun z => by
    have h : G ((halfLineMk 0, z), 0) = 0 := by
      have h0 : ρ 0 = 0 := hρid 0 (by positivity)
      have : G₀ ((halfLineMk 0, z), 0) = 0 := by
        simp only [G₀, Manifold.halfLineCoord_mk, max_self, h0]
        show f (C.band i _) = 0
        rw [C.band_boundary]
        exact hsut z
      simp [G, this]
    exact (((hroot (halfLineMk 0, z) 0).2.1 h)).symm
  -- the depth below which the shift is small
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hbs.continuous_deriv (by simp)).continuousOn
  set c₀ := min (1 / 8) (1 / (2 * max K 1))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨r₁, hr₁, hφsmall⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (N := Circle) (O := {p | |φ p| < c₀}) (isOpen_lt hφ.continuous.abs continuous_const)
    fun z => by simp [hφ0, hc₀]
  set r := min r₁ (δ₁ / 3)
  have hr : 0 < r := lt_min hr₁ (by positivity)
  set sh : EuclideanHalfSpace 1 × Circle → ℝ := fun p => depthBump r (halfLineCoord p.1) * φ p
  have hsh : ContMDiff I2 𝓘(ℝ, ℝ) ∞ sh :=
    ((contDiff_depthBump r).contMDiff.comp (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst)).mul hφ
  have hsh0 : ∀ p, r ≤ halfLineCoord p.1 → sh p = 0 := fun p hp => by
    simp [sh, depthBump_eq_zero hr hp]
  have hshs : ∀ p, |sh p| ≤ c₀ := fun p => by
    rcases le_or_gt r (halfLineCoord p.1) with hp | hp
    · rw [hsh0 p hp, abs_zero]
      exact hc₀.le
    · have h1 : |φ p| < c₀ := hφsmall p (lt_of_lt_of_le hp (min_le_left _ _))
      rw [abs_mul, abs_of_nonneg (depthBump_mem_Icc _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (depthBump_mem_Icc _ _).2).trans h1.le
  set g : ℝ → (EuclideanHalfSpace 1 × Circle) × ℝ → (EuclideanHalfSpace 1 × Circle) × ℝ :=
    fun s q => (q.1, q.2 - Real.smoothTransition s * sh q.1 * b q.2)
  have hgG : ∀ s, ContMDiff (I2.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : (EuclideanHalfSpace 1 × Circle) × ℝ =>
        q.2 - Real.smoothTransition s * sh q.1 * b q.2 := fun s =>
    contMDiff_snd.sub ((contMDiff_const.mul (hsh.comp contMDiff_fst)).mul
      (hbs.contMDiff.comp contMDiff_snd))
  have hgd : ∀ s p t, HasDerivAt (fun u => u - Real.smoothTransition s * sh p * b u)
      ((fun q : (EuclideanHalfSpace 1 × Circle) × ℝ =>
        1 - Real.smoothTransition s * sh q.1 * deriv b q.2) (p, t)) t := fun s p t =>
    (hasDerivAt_id t).sub ((hbd t).const_mul _)
  have hgpos : ∀ s (q : (EuclideanHalfSpace 1 × Circle) × ℝ),
      0 < 1 - Real.smoothTransition s * sh q.1 * deriv b q.2 := fun s q => by
    rcases le_or_gt |q.2| 1 with hq | hq
    · have h1 : |Real.smoothTransition s * sh q.1 * deriv b q.2| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        have hk : |deriv b q.2| ≤ max K 1 := (hK _ (abs_le.1 hq)).trans (le_max_left _ _)
        calc _ ≤ 1 * (1 / (2 * max K 1)) * max K 1 := by
              gcongr
              · exact Real.smoothTransition.le_one _
              · exact (hshs _).trans (min_le_right _ _)
          _ = 1 / 2 := by field_simp
      linarith [(abs_le.1 h1).2]
    · simp [hbfar q.2 (by linarith)]
  have hgB : ∀ s (q : (EuclideanHalfSpace 1 × Circle) × ℝ),
      |q.2 - Real.smoothTransition s * sh q.1 * b q.2 - q.2| ≤ 1 := fun s q => by
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul]
    refine mul_le_one₀ (mul_le_one₀ ?_ (abs_nonneg _) ?_) (abs_nonneg _) ?_
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · exact (hshs _).trans ((min_le_left _ _).trans (by norm_num))
    · rw [abs_of_nonneg (hb01 _).1]
      exact (hb01 _).2
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod (I2.prod 𝓘(ℝ, ℝ))) (I2.prod 𝓘(ℝ, ℝ)) ∞
      fun a : ℝ × ((EuclideanHalfSpace 1 × Circle) × ℝ) => g a.1 a.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).sub
      (((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        (hsh.comp (contMDiff_fst.comp contMDiff_snd))).mul
        (hbs.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))))
  obtain ⟨H, hH, hHψ, hHid, hHout⟩ := Manifold.exists_diffeomorph_family_extend
    (C.isOpenEmbedding_band i) (C.isLocalDiffeomorph_band i).contMDiff
    (fun q => ((C.isLocalDiffeomorph_band i q).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := g) hgs (fun s => bijective_shear (hgd s) (hgpos s) (hgB s))
    (fun s q => bijective_mfderiv_shear (hgG s) (hgd s) (hgpos s) q)
    (((isCompact_Icc.image Manifold.continuous_halfLineMk).prod (isCompact_univ (X := Circle))).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) :
      IsCompact (((halfLineMk '' Icc 0 r) ×ˢ univ) ×ˢ Icc (-1 : ℝ) 1))
    fun s q hq => by
      refine Prod.ext rfl ?_
      show q.2 - _ = q.2
      by_cases hx : r ≤ halfLineCoord q.1.1
      · simp [hsh0 _ hx]
      · by_cases ht : 1 / 2 ≤ |q.2|
        · simp [hb0 _ ht]
        · exact absurd ⟨⟨⟨halfLineCoord q.1.1, ⟨Manifold.halfLineCoord_nonneg _,
            (not_le.1 hx).le⟩, Manifold.halfLineMk_coord _⟩, mem_univ _⟩,
            abs_le.1 ((not_le.1 ht).le.trans (by norm_num))⟩ hq
  refine ⟨H, hH, fun q => hHid 0 ?_ q, fun τ q hq => ?_, fun τ q hq =>
    hHout τ q fun h => hq (image_subset_range _ _ h), fun z => ?_⟩
  · funext q
    simp [g]
  · by_cases h : q ∈ range (C.band i)
    · obtain ⟨⟨⟨u, z⟩, t⟩, rfl⟩ := h
      have hu : u = halfLineMk 0 := by
        refine Manifold.halfLine_ext ?_
        simp only [Manifold.halfLineCoord_mk, max_self]
        by_contra h0
        exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (C.mem_interior u _ ((Manifold.halfLineCoord_nonneg u).lt_of_ne' h0)) hq
      subst hu
      rw [hHψ]
      simp [g, sh, hφ0]
    · exact hHout τ q fun h' => h (image_subset_range _ _ h')
  have hmem : ∀ᶠ q in 𝓝 (γ.suture i z), q ∈ C.band i '' {a |
      halfLineCoord a.1.1 < min (r / 2) 2 ∧ |a.2| < 1 / 8} := by
    refine ((C.isOpenEmbedding_band i).isOpenMap _ ((isOpen_lt
      (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_fst))
        continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))).mem_nhds
      ⟨((halfLineMk 0, z), 0), ⟨by simp [hr], by simp⟩, C.band_boundary i z 0⟩
  filter_upwards [hmem] with q hq
  obtain ⟨⟨p, t⟩, ⟨hx, ht⟩, rfl⟩ := hq
  obtain ⟨⟨p', t'⟩, hpt⟩ := (bijective_shear (hgd 1) (hgpos 1) (hgB 1)).2 (p, t)
  obtain rfl : p' = p := congrArg Prod.fst hpt
  have ht' : t' - Real.smoothTransition 1 * sh p' * b t' = t := congrArg Prod.snd hpt
  have hxr : halfLineCoord p'.1 ≤ r / 2 := (hx.trans_le (min_le_left _ _)).le
  rw [Real.smoothTransition.one, one_mul] at ht'
  have hsym : (H 1).symm (C.band i (p', t)) = C.band i (p', t') := by
    refine EquivLike.injective (H 1) ?_
    rw [(H 1).apply_symm_apply, hHψ]
    simp [g, ht']
  rw [hsym, C.coord_band (hx.trans_le (min_le_right _ _)).le
    (show |t| ≤ 3 / 2 by linarith [show |t| < 1 / 8 from ht])]
  have hshp : sh p' = φ p' := by simp [sh, depthBump_eq_one hr hxr]
  rw [hshp] at ht'
  have hφc : |φ p'| < 1 / 8 := lt_of_lt_of_le
    (hφsmall p' (lt_of_le_of_lt hxr (by linarith [min_le_left r₁ (δ₁ / 3)]))) (min_le_left _ _)
  have ht'' : |t'| ≤ 1 / 4 := by
    have h1 : |φ p' * b t'| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg (hb01 _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb01 _).2).trans hφc.le
    calc |t'| = |t + φ p' * b t'| := by rw [← ht']; ring_nf
      _ ≤ 1 / 8 + 1 / 8 := (abs_add_le _ _).trans (add_le_add (le_of_lt ht) h1)
      _ = 1 / 4 := by norm_num
  have hbt' : b t' = 1 := hb1 t' (by nlinarith [sq_abs t', abs_nonneg t'])
  rw [hbt', mul_one] at ht'
  have hG0 : G (p', t') = ε * f (C.band i (p', t')) := by
    have : halfLineMk (ρ (halfLineCoord p'.1)) = p'.1 := by
      rw [hρid _ (by linarith [min_le_right r₁ (δ₁ / 3)]), Manifold.halfLineMk_coord]
    simp [G, hbt', G₀, this, F]
  obtain ⟨hl, he⟩ := hroot p' t'
  rw [hG0] at hl he
  constructor
  · rw [← ht', sub_neg, ← hl]
    exact ⟨fun h => mul_neg_of_pos_of_neg hε h, fun h => (pos_iff_neg_of_mul_neg h).1 hε⟩
  · rw [← ht', sub_eq_zero, ← he]
    simp [hε.ne']

/-- **Straightening.**  A function that vanishes on the sutures and increases across the open
annuli is carried by an isotopy that fixes the boundary to one whose zero level near the sutures
is the middle of the collar. -/
theorem exists_straightening {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ i z t, t ∈ Ioo (-1 : ℝ) 1 → 0 < deriv (fun s => f (γ.collar i (z, s))) t)
    (hsut : ∀ i z, f (γ.suture i z) = 0) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q) ∧
      ∀ i z, ∀ᶠ q in 𝓝 (γ.suture i z),
        (f ((H 1).symm q) < 0 ↔ C.coord q < 0) ∧ (f ((H 1).symm q) = 0 ↔ C.coord q = 0) := by
  classical
  suffices h : ∀ A : Finset (Fin γ.numAnnuli), ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q) ∧
      (∀ j ∉ A, ∀ τ, ∀ q ∈ range (C.band j), H τ q = q) ∧
      ∀ i ∈ A, ∀ z, ∀ᶠ q in 𝓝 (γ.suture i z),
        (f ((H 1).symm q) < 0 ↔ C.coord q < 0) ∧ (f ((H 1).symm q) = 0 ↔ C.coord q = 0) by
    obtain ⟨H, h1, h2, h3, -, h5⟩ := h Finset.univ
    exact ⟨H, h1, h2, h3, fun i => h5 i (Finset.mem_univ i)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert i A hiA ih =>
    obtain ⟨H, hH, h0, hb, hfix, hgood⟩ := ih
    obtain ⟨K, hK, k0, kb, kout, kgood⟩ :=
      C.exists_straightening_annulus i hf (hpos i) (hsut i)
    refine ⟨fun t => (H t).trans (K t), hK.comp (contMDiff_fst.prodMk hH), fun q => ?_,
      fun τ q hq => ?_, fun j hj τ q hq => ?_, fun j hj z => ?_⟩
    · simp [h0, k0]
    · simp [hb τ q hq, kb τ q hq]
    · rw [Finset.mem_insert, not_or] at hj
      simp [hfix j hj.2 τ q hq,
        kout τ q ((C.disjoint_range_band hj.1).notMem_of_mem_left hq)]
    · have hnhd : range (C.band j) ∈ 𝓝 (γ.suture j z) :=
        (C.isOpenEmbedding_band j).isOpen_range.mem_nhds ⟨_, C.band_boundary j z 0⟩
      rcases Finset.mem_insert.1 hj with rfl | hjA
      · filter_upwards [kgood z, hnhd] with q hq hqr
        have hin : (K 1).symm q ∈ range (C.band j) := by
          by_contra h
          have := kout 1 _ h
          rw [(K 1).apply_symm_apply] at this
          exact h (this ▸ hqr)
        have : (H 1).symm ((K 1).symm q) = (K 1).symm q := by
          conv_lhs => rw [← hfix j hiA 1 _ hin]
          exact (H 1).symm_apply_apply _
        simpa [this] using hq
      · have hne : j ≠ i := fun h => hiA (h ▸ hjA)
        filter_upwards [hgood j hjA z, hnhd] with q hq hqr
        have : (K 1).symm q = q := by
          conv_lhs => rw [← kout 1 q ((C.disjoint_range_band hne).notMem_of_mem_left hqr)]
          exact (K 1).symm_apply_apply q
        simpa [this] using hq

end SideCollar

end Sutured.Moves
