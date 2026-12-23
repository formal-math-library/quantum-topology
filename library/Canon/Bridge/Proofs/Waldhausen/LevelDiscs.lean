/-
Compressing discs, their parallel copies and the bands on their rims.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.RimChart
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc

/-!
# Compressing discs of part of a regular zero set

Let `S` be a part of the regular zero set of `H` that is closed, as is the rest.  A singular disc
in `0 ≤ H` with rim in `S` whose rim bounds no disc in `S` gives an embedded one with these
properties, meeting the zeros in its rim only and with the rim in any given open set about the
old one.  Near it there are coordinates, in which the part above a small height is the unit disc,
and the rim is the core of a band.

## Main results

* `WaldhausenSphere.exists_levelDisc`: the embedded disc.
* `WaldhausenSphere.LevelDisc.exists_chart`: the coordinates.
* `WaldhausenSphere.LevelDisc.exists_fill`: discs made of the part above a height and the rest.
* `WaldhausenSphere.LevelDisc.exists_band`: the band on the rim.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- The plane as Euclidean space. -/
private abbrev planeIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The inverse identification of the plane with the complex numbers keeps norms. -/
private theorem norm_planeIso_symm {p : EuclideanSpace ℝ (Fin 2)} :
    ‖planeIso.symm p‖ = ‖p‖ := planeIso.symm.norm_map p

/-- The identification of the complex numbers with the plane maps the closed unit disc into
itself. -/
private theorem planeIso_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    planeIso z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  mem_closedBall_zero_iff.2 ((planeIso.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))

/-- The unit circle and the unit sphere of the Euclidean plane. -/
private def circleToSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun u := ⟨planeIso u, mem_sphere_zero_iff_norm.2
    ((planeIso.norm_map _).trans (Circle.norm_coe u))⟩
  invFun p := ⟨planeIso.symm p, mem_sphere_zero_iff_norm.2
    (norm_planeIso_symm.trans (mem_sphere_zero_iff_norm.1 p.2))⟩
  left_inv _ := Subtype.ext (planeIso.symm_apply_apply _)
  right_inv _ := Subtype.ext (planeIso.apply_symm_apply _)
  continuous_toFun := (planeIso.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (planeIso.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- A loop of a set is null-homotopic there exactly when it bounds a singular disc there. -/
theorem nullhomotopic_iff_exists_disc {Z : Set N} (γ : C(Circle, {x // x ∈ Z})) :
    γ.Nullhomotopic ↔ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) Z ∧ ∀ u : Circle, F u = γ u := by
  classical
  rw [Circle.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g ⟨z, hz⟩ : N) else γ 1, ?_,
      fun z hz => ?_, fun u => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp g.continuous).congr fun z => ?_
      rw [domRestrict_apply, dif_pos z.2]
      rfl
    · simp only [dif_pos hz]
      exact (g ⟨z, hz⟩).2
    · simp only [dif_pos (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)]
      rw [← hg]
      rfl
  · rintro ⟨F, hF, hFZ, hFγ⟩
    exact ⟨⟨fun z => ⟨F z, hFZ z.2⟩,
      (hF.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _⟩,
      fun u => Subtype.ext (hFγ u)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {H h : N → ℝ} {U : Set N}

/-- An embedded disc of `0 ≤ H` meeting the zeros in its rim only, which lies in `U` and in the
part `h = 0` and bounds no disc there, cut out by a function transverse to the level. -/
structure LevelDisc (H h : N → ℝ) (U : Set N) where
  /-- The disc. -/
  toFun : ℂ → N
  /-- An open set about the disc. -/
  domain : Set N
  /-- The function cutting out the disc. -/
  cut : N → ℝ
  isOpen_domain : IsOpen domain
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ cut domain
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  injOn : InjOn toFun (closedBall 0 1)
  image_eq : toFun '' closedBall 0 1 = {y | y ∈ domain ∧ cut y = 0 ∧ 0 ≤ H y}
  eq_zero_iff : ∀ z ∈ closedBall (0 : ℂ) 1, H (toFun z) = 0 ↔ ‖z‖ = 1
  mfderiv_cut : ∀ y ∈ toFun '' closedBall 0 1,
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cut y v ≠ (0 : ℝ)
  mfderiv_pair : ∀ y ∈ toFun '' closedBall 0 1, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cut y v ≠ (0 : ℝ)
  mapsTo_rim : MapsTo toFun (sphere 0 1) {x | h x = 0 ∧ x ∈ U}
  not_exists_disc : ¬ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
    MapsTo F (closedBall 0 1) {x | h x = 0} ∧ EqOn F toFun (sphere 0 1)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A singular disc whose rim bounds no disc in `h = 0` gives an embedded one. -/
theorem exists_levelDisc [CompactSpace N] (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) (hh : Continuous h)
    (hsub : ∀ x, h x = 0 → H x = 0)
    (hclosed : IsClosed {x | H x = 0 ∧ h x ≠ 0}) (hU : IsOpen U) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ H (F z))
    (hFrim : ∀ z ∈ sphere 0 1, h (F z) = 0 ∧ F z ∈ U)
    (hFess : ¬ ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) {x | h x = 0} ∧ EqOn F' F (sphere 0 1)) :
    Nonempty (LevelDisc H h U) := by
  classical
  obtain ⟨F₁, hF₁, hF₁pos, hF₁eq⟩ := Chartwise.exists_pushed_disc hH hreg
    (isClosed_eq hH.continuous continuous_const).isCompact hF hF0
  set W : Set N := U ∪ {x | h x ≠ 0}
  have hW : IsOpen W := hU.union (isOpen_ne_fun hh continuous_const)
  have hball : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ closedBall 0 1 →
      planeIso.symm p ∈ closedBall (0 : ℂ) 1 := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_planeIso_symm.trans_le (mem_closedBall_zero_iff.1 hp))
  have hsph : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      planeIso.symm p.1 ∈ sphere (0 : ℂ) 1 := fun p =>
    mem_sphere_zero_iff_norm.2 (norm_planeIso_symm.trans (mem_sphere_zero_iff_norm.1 p.2))
  have hrim₁ : ∀ z ∈ sphere (0 : ℂ) 1, h (F₁ z) = 0 ∧ F₁ z ∈ U := fun z hz => by
    rw [hF₁eq z (mem_sphere_zero_iff_norm.1 hz)]
    exact hFrim z hz
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun p => ⟨F₁ (planeIso.symm p.1), Or.inl (hrim₁ _ (hsph p)).2,
        hsub _ (hrim₁ _ (hsph p)).1⟩,
      (hF₁.comp_continuous (planeIso.symm.continuous.comp continuous_subtype_val)
        fun p => sphere_subset_closedBall (hsph p)).subtype_mk _⟩
  let x₀ : {x // h x = 0} := ⟨F 1, (hFrim 1 (by simp)).1⟩
  let pick : {x // x ∈ W ∧ H x = 0} → {x // h x = 0} := fun x =>
    if hx : h x.1 = 0 then ⟨x.1, hx⟩ else x₀
  have hclopen : IsClopen {x : {x // x ∈ W ∧ H x = 0} | h x.1 = 0} := by
    refine ⟨isClosed_eq (hh.comp continuous_subtype_val) continuous_const, ?_⟩
    have heq : {x : {x // x ∈ W ∧ H x = 0} | h x.1 = 0} =
        Subtype.val ⁻¹' {x | H x = 0 ∧ h x ≠ 0}ᶜ := by
      ext x
      exact ⟨fun hx hx' => hx'.2 hx, fun hx => not_not.1 fun hne => hx ⟨x.2.2, hne⟩⟩
    rw [heq]
    exact hclosed.isOpen_compl.preimage continuous_subtype_val
  have hpick : Continuous pick := by
    have hfun : (fun x => (pick x : N)) = fun x : {x // x ∈ W ∧ H x = 0} =>
        if h x.1 = 0 then x.1 else (x₀ : N) := funext fun x => by
      by_cases hx : h x.1 = 0 <;> simp [pick, hx]
    refine Continuous.subtype_mk (f := fun x => (pick x : N)) ?_ fun x => (pick x).2
    rw [hfun]
    exact continuous_if (fun x hx => absurd hx (by simp [hclopen.frontier_eq]))
      continuous_subtype_val.continuousOn continuous_const.continuousOn
  let ρ : C({x // x ∈ W ∧ H x = 0}, {x // h x = 0}) := ⟨pick, hpick⟩
  let circ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨circleToSphere, circleToSphere.continuous⟩
  have hcirc : ∀ u : Circle, planeIso.symm (circ u).1 = (u : ℂ) :=
    fun u => planeIso.symm_apply_apply _
  have hρ : ∀ x, h x.1 = 0 → (ρ x : N) = x.1 := fun x hx => by simp [ρ, pick, dif_pos hx]
  have hnull : ¬ (ρ.comp γ).Nullhomotopic := fun hn => by
    obtain ⟨F', hF', hF'Z, hF'γ⟩ :=
      (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) _).1 (hn.comp_left circ)
    refine hFess ⟨F', hF', hF'Z, fun z hz => ?_⟩
    refine (hF'γ ⟨z, hz⟩).trans ((hρ _ (hrim₁ _ (hsph _)).1).trans ?_)
    exact (congrArg F₁ (hcirc _)).trans (hF₁eq z (mem_sphere_zero_iff_norm.1 hz))
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hδ, hess⟩ :=
    exists_smooth_levelDisc_of_map hW hH.contMDiffOn (fun x _ => hreg x)
      (F := fun p => F₁ (planeIso.symm p))
      (hF₁.comp planeIso.symm.continuous.continuousOn hball)
      (fun p hp => by
        rcases (mem_closedBall_zero_iff.1 (hball p hp)).lt_or_eq with h1 | h1
        · exact ⟨Or.inr fun h0 => (hF₁pos _ h1).ne' (hsub _ h0), (hF₁pos _ h1).le⟩
        · exact ⟨Or.inl (hrim₁ _ (mem_sphere_zero_iff_norm.2 h1)).2,
            (hsub _ (hrim₁ _ (mem_sphere_zero_iff_norm.2 h1)).1).ge⟩)
      γ (fun p => rfl) ρ hnull
  -- the rim lies in the part `h = 0`
  have : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hδ0 : ∀ u : Circle, h (δ (circ u)).1 = 0 := by
    rcases isClopen_iff.1 (hclopen.preimage (δ.comp circ).continuous) with he | he
    · refine absurd ⟨x₀, ?_⟩ hess
      have hconst : ρ.comp δ = ContinuousMap.const _ x₀ := by
        ext p : 1
        have hp : h (δ p).1 ≠ 0 := fun h0 => (Set.eq_empty_iff_forall_notMem.1 he)
          (circleToSphere.symm p) (show h (δ (circ (circleToSphere.symm p))).1 = 0 by
            rwa [show circ (circleToSphere.symm p) = p from circleToSphere.apply_symm_apply p])
        simp [ρ, pick, dif_neg hp]
      rw [hconst]
    · exact fun u => he.symm.subset (mem_univ u)
  let f : ℂ → N := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then φ ⟨planeIso z, planeIso_mem hz⟩
    else φ ⟨0, by simp⟩
  have hf : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1),
      f z = φ ⟨planeIso z, planeIso_mem hz⟩ := fun z hz => dif_pos hz
  have himage : f '' closedBall 0 1 = range φ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hf z hz]
      exact mem_range_self _
    · rintro ⟨p, rfl⟩
      refine ⟨planeIso.symm p.1, hball _ p.2, ?_⟩
      rw [hf _ (hball _ p.2)]
      exact congrArg φ (Subtype.ext (planeIso.apply_symm_apply _))
  have hfrim : ∀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1),
      f z = (δ (circ ⟨z, hz⟩)).1 := fun z hz => by
    rw [hf z (sphere_subset_closedBall hz), hδ]
    rfl
  exact ⟨{
    toFun := f
    domain := O
    cut := G
    isOpen_domain := hO
    contMDiffOn := hG
    continuousOn := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hφ.comp ((planeIso.continuous.comp continuous_subtype_val).subtype_mk
        fun z : closedBall (0 : ℂ) 1 => planeIso_mem z.2)).congr fun z => ?_
      exact (hf z z.2).symm
    injOn := fun a ha b hb hab => by
      rw [hf a ha, hf b hb] at hab
      exact planeIso.injective (congrArg Subtype.val (hφi hab))
    image_eq := himage.trans hrange
    eq_zero_iff := fun z hz => by
      rw [hf z hz, hrim]
      simp
    mfderiv_cut := himage.symm ▸ hdG
    mfderiv_pair := himage.symm ▸ hind
    mapsTo_rim := fun z hz => by
      rw [hfrim z hz]
      exact ⟨hδ0 _, (δ _).2.1.resolve_right (not_not.2 (hδ0 _))⟩
    not_exists_disc := by
      rintro ⟨F', hF', hF'Z, hF'f⟩
      apply hess
      have hn : ((ρ.comp δ).comp circ).Nullhomotopic :=
        (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) _).2 ⟨F', hF', hF'Z,
          fun u => (hF'f u.2).trans ((hfrim _ u.2).trans (hρ _ (hδ0 u)).symm)⟩
      have h2 := hn.comp_left
        (⟨circleToSphere.symm, circleToSphere.symm.continuous⟩ : C(_, Circle))
      rwa [ContinuousMap.comp_assoc, show circ.comp
        (⟨circleToSphere.symm, circleToSphere.symm.continuous⟩ : C(_, Circle)) =
          ContinuousMap.id _ from ContinuousMap.ext circleToSphere.apply_symm_apply,
        ContinuousMap.comp_id] at h2 }⟩

/-- A function of the plane times a line that is constant on the unit circle at height zero has a
derivative across the circle there if its restriction to the plane has one. -/
private theorem fderiv_radial_ne_zero {f : ℂ × ℝ → ℝ} {g : ℂ → ℝ} {ε : ℝ}
    (hfd : ∀ u ∈ sphere (0 : ℂ) 1, DifferentiableAt ℝ f (u, 0))
    (hfu : ∀ u ∈ sphere (0 : ℂ) 1, f (u, 0) = ε)
    (hfg : ∀ w ∈ closedBall (0 : ℂ) 1, g w = f (w, 0)) {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hg : fderiv ℝ g u ≠ 0) : fderiv ℝ f (u, 0) (u, 0) ≠ 0 := fun h0 => by
  have hu1 := mem_sphere_zero_iff_norm.1 hu
  have htan : fderiv ℝ f (u, 0) (Complex.I * u, 0) = 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => ((Complex.exp (t * Complex.I) * u, 0) : ℂ × ℝ))
        (Complex.I * u, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * u) (Complex.I * u) 0 := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp.mul_const u)
      exact h1.prodMk (hasDerivAt_const _ _)
    have h2 := (hfd u hu).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
    refine h2.unique ((hasDerivAt_const (0 : ℝ) ε).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hfu _ (mem_sphere_zero_iff_norm.2 ?_)))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hu1]
  apply hg
  have hdiff : DifferentiableAt ℝ g u :=
    by_contra fun hn => hg (fderiv_zero_of_not_differentiableAt hn)
  have h1 : HasFDerivWithinAt (fun w => f (w, 0))
      ((fderiv ℝ f (u, 0)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) (closedBall 0 1) u :=
    HasFDerivAt.hasFDerivWithinAt ((hfd u hu).hasFDerivAt.comp u (f := fun w : ℂ => (w, (0 : ℝ)))
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0 : ℝ) u)))
  have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) u :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) u
      (sphere_subset_closedBall hu)
  rw [huniq.eq hdiff.hasFDerivAt.hasFDerivWithinAt
    (h1.congr hfg (hfg u (sphere_subset_closedBall hu)))]
  ext v
  have hv : ((v, 0) : ℂ × ℝ) = (v * (starRingEnd ℂ) u).re • (u, (0 : ℝ)) +
      (v * (starRingEnd ℂ) u).im • (Complex.I * u, (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp)
    have hcc : u * (starRingEnd ℂ) u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]
      simp
    show v = (v * (starRingEnd ℂ) u).re • u + (v * (starRingEnd ℂ) u).im • (Complex.I * u)
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      mul_assoc, mul_comm ((starRingEnd ℂ) u) u, hcc, mul_one]
  show fderiv ℝ f (u, 0) (v, 0) = 0
  rw [hv, map_add, map_smul, map_smul, h0, htan]
  simp

/-- Coordinates about the unit circle in which a function constant on it is the height, when the
function has a derivative across the circle. -/
private theorem exists_straightening {U : Set (ℂ × ℝ)} (hU : IsOpen U) {f : ℂ × ℝ → ℝ} {ε : ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hKU : ∀ u ∈ sphere (0 : ℂ) 1, ((u, 0) : ℂ × ℝ) ∈ U)
    (hfu : ∀ u ∈ sphere (0 : ℂ) 1, f (u, 0) = ε)
    (hrad : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ f (u, 0) (u, 0) ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), Φ.source ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Φ.symm Φ.target ∧
      (∀ u ∈ sphere (0 : ℂ) 1, ((u, 0) : ℂ × ℝ) ∈ Φ.source ∧ Φ (u, 0) = (u, 0)) ∧
      ∀ p, (Φ p).2 = f p - ε := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ u ∈ sphere (0 : ℂ) 1,
      fderiv ℝ f (u, 0) (0, 1) ≠ k * fderiv ℝ f (u, 0) (u, 0) := by
    have hc : ∀ v : ℂ → ℂ × ℝ, Continuous v →
        ContinuousOn (fun u => fderiv ℝ f (u, 0) (v u)) (sphere 0 1) := fun v hv =>
      ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp
        (continuousOn_id.prodMk continuousOn_const) hKU).clm_apply hv.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image
      ((hc (fun _ => (0, 1)) continuous_const).div (hc (fun u => (u, 0)) (by fun_prop)) hrad)
    refine ⟨M + 1, fun u hu he => ?_⟩
    have := hM (mem_image_of_mem _ hu)
    simp only [Pi.div_apply, he, mul_div_cancel_right₀ _ (hrad u hu)] at this
    linarith
  set P : ℂ × ℝ → ℂ × ℝ := fun p => ((1 + k * p.2) • p.1, f p - ε)
  have hP : ContDiffOn ℝ ∞ P U :=
    ((contDiff_const.add (contDiff_const.mul contDiff_snd)).smul contDiff_fst).contDiffOn.prodMk
      (hf.sub contDiffOn_const)
  have hPK : ∀ u ∈ sphere (0 : ℂ) 1, P (u, 0) = (u, 0) := fun u hu => by simp [P, hfu u hu]
  obtain ⟨Φ, hKΦ, hΦU, hΦP, hΦs, hΦs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) rfl
    ((isCompact_sphere (0 : ℂ) 1).image (f := fun u => ((u, 0) : ℂ × ℝ)) (by fun_prop)) hU
    (image_subset_iff.2 hKU) hP.contMDiffOn
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; rwa [hPK a ha, hPK b hb] at hab)
    fun x hx => by
      obtain ⟨u, hu, rfl⟩ := hx
      have hd1 : HasFDerivAt (fun p : ℂ × ℝ => 1 + k * p.2)
          (k • ContinuousLinearMap.snd ℝ ℂ ℝ) (u, 0) :=
        (hasFDerivAt_snd.const_mul k).const_add 1
      have hd2 := hd1.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := ((u, 0) : ℂ × ℝ)))
      have hd := hd2.prodMk (((hf.contDiffAt (hU.mem_nhds (hKU u hu))).differentiableAt
        (by simp)).hasFDerivAt.sub_const ε)
      have hinj : Injective (fderiv ℝ P (u, 0)) := (injective_iff_map_eq_zero _).2 fun w hw => by
        rw [show fderiv ℝ P (u, 0) = _ from hd.fderiv] at hw
        obtain ⟨v, t⟩ := w
        have h1 : (1 + k * 0) • v + (k * t) • u = 0 := by simpa using congrArg Prod.fst hw
        have h2 : fderiv ℝ f (u, 0) (v, t) = 0 := congrArg Prod.snd hw
        have hv : v = (-(k * t)) • u := by
          rw [mul_zero, add_zero, one_smul] at h1
          rw [neg_smul, eq_neg_iff_add_eq_zero]
          exact h1
        have hw' : ((v, t) : ℂ × ℝ) = (-(k * t)) • (u, (0 : ℝ)) + t • ((0 : ℂ), (1 : ℝ)) :=
          Prod.ext (by simp [hv]) (by simp)
        rw [hw', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
        have ht : t = 0 := by_contra fun ht => hk u hu (mul_left_cancel₀ ht (by linarith))
        simp [hv, ht]
      obtain ⟨Φl, hΦl, hΦl'⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hP.contMDiffOn
        (hKU u hu) (x := ((u, 0) : ℂ × ℝ)) (by
          rw [mfderiv_eq_fderiv]
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := (fderiv ℝ P (u, 0)).toLinearMap) rfl).1 hinj⟩)
      refine ⟨Φl.invFun, ?_, ?_⟩
      · rw [hΦl' hΦl]
        exact Φl.contMDiffOn_invFun.contMDiffAt (Φl.open_target.mem_nhds (Φl.map_source hΦl))
      · filter_upwards [Φl.open_source.mem_nhds hΦl] with y hy
        rw [hΦl' hy]
        exact Φl.left_inv hy
  exact ⟨Φ, hΦU, hΦs, hΦs', fun u hu => ⟨hKΦ (mem_image_of_mem _ hu), hΦP ▸ hPK u hu⟩,
    fun p => hΦP ▸ rfl⟩

omit [T2Space N] in
/-- A chart whose unit circle at height zero lies at height `ε` of `H`, and is crossed by it,
gives a band on the circle carried to the level by a flow. -/
private theorem exists_band_of_circle {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    {δ : ℝ} {Ω : Set N} (hflow : IsFlowCollar H Φ X δ Ω)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {V : Set N} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (hVh : ∀ y ∈ V, h (collarProjection H Φ y) = 0) {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hes : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {ε : ℝ} {g₀ : ℂ → ℝ}
    (hcircle : ∀ u ∈ sphere (0 : ℂ) 1,
      ((u, 0) : ℂ × ℝ) ∈ e.source ∧ H (e (u, 0)) = ε ∧ e (u, 0) ∈ V)
    (hg₀ : ∀ w ∈ closedBall (0 : ℂ) 1, g₀ w = H (e (w, 0)))
    (hg₀d : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ g₀ u ≠ 0) :
    ∃ a : Band h, ∀ u ∈ sphere (0 : ℂ) 1, a.toFun u = collarProjection H Φ (e (u, 0)) := by
  have hf : ContDiffOn ℝ ∞ (fun p => H (e p)) e.source :=
    contMDiffOn_iff_contDiffOn.1 (hH.comp_contMDiffOn hes)
  obtain ⟨Ψ, hΨe, hΨs, hΨs', hΨK, hΨH⟩ := exists_straightening e.open_source hf
    (fun u hu => (hcircle u hu).1) (fun u hu => (hcircle u hu).2.1)
    fun u hu => fderiv_radial_ne_zero
      (fun u hu => (hf.contDiffAt (e.open_source.mem_nhds (hcircle u hu).1)).differentiableAt
        (by simp))
      (fun u hu => (hcircle u hu).2.1) hg₀ hu (hg₀d u hu)
  let g : ℂ → N := fun w => e (Ψ.symm (w, 0))
  set W₁ : Set ℂ := (fun w => (w, (0 : ℝ))) ⁻¹' Ψ.target
  have hW₁ : IsOpen W₁ := Ψ.open_target.preimage (by fun_prop)
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g W₁ :=
    hes.comp (hΨs'.comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun w hw => hw)
      fun w hw => hΨe (Ψ.map_target hw)
  have hgu : ∀ u ∈ sphere (0 : ℂ) 1, u ∈ W₁ ∧ g u = e (u, 0) := fun u hu => by
    obtain ⟨hus, hΨu⟩ := hΨK u hu
    refine ⟨show (u, (0 : ℝ)) ∈ Ψ.target from hΨu ▸ Ψ.map_source hus, congrArg e ?_⟩
    nth_rw 1 [← hΨu]
    rw [Ψ.left_inv hus]
  have hback : ∀ w ∈ W₁, Φ ε (collarProjection H Φ (g w)) = g w := fun w hw => by
    have h1 := hΨH (Ψ.symm (w, 0))
    rw [Ψ.right_inv hw] at h1
    have h2 := hflow.flow_projection (g w)
    rwa [show H (g w) = ε from sub_eq_zero.1 h1.symm] at h2
  have hgt : ∀ w ∈ W₁, g w ∈ e.target ∧ Ψ (e.symm (g w)) = (w, 0) := fun w hw =>
    ⟨e.map_source (hΨe (Ψ.map_target hw)),
      (congrArg Ψ (e.left_inv (hΨe (Ψ.map_target hw)))).trans (Ψ.right_inv hw)⟩
  set W₂ : Set ℂ := W₁ ∩ g ⁻¹' V
  obtain ⟨a, haeq, -⟩ := Band.exists_of_nhds (h := h)
    (f := fun w => collarProjection H Φ (g w))
    (hgs.continuousOn.isOpen_inter_preimage hW₁ hV)
    (fun u hu => ⟨(hgu u hu).1, by rw [mem_preimage, (hgu u hu).2]; exact (hcircle u hu).2.2⟩)
    (hflow.contMDiffOn_projection.comp (hgs.mono inter_subset_left) fun w hw => hVΩ hw.2)
    (fun v hv w hw hvw => by
      have hgg : g v = g w := by
        rw [← hback v hv.1, ← hback w hw.1]
        exact congrArg (Φ ε) hvw
      exact congrArg Prod.fst
        ((hgt v hv.1).2.symm.trans ((congrArg (fun y => Ψ (e.symm y)) hgg).trans (hgt w hw.1).2)))
    (fun w hw => by
      refine ⟨fun y => (Ψ (e.symm (Φ ε y))).1, ?_, ?_⟩
      · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y => Ψ (e.symm y)) (g w) :=
          (hΨs.contMDiffAt (Ψ.open_source.mem_nhds (by
            rw [e.left_inv (hΨe (Ψ.map_target hw.1))]
            exact Ψ.map_target hw.1))).comp (g w)
            (hes'.contMDiffAt (e.open_target.mem_nhds (hgt w hw.1).1))
        have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y => Ψ (e.symm (Φ ε y)))
            (collarProjection H Φ (g w)) :=
          h1.comp_of_eq (hflow.contMDiff_time ε).contMDiffAt (hback w hw.1)
        exact (contDiff_fst.contMDiff.contMDiffAt).comp _ h2
      · filter_upwards [hW₁.mem_nhds hw.1] with v hv
        show (Ψ (e.symm (Φ ε (collarProjection H Φ (g v))))).1 = v
        rw [hback v hv, (hgt v hv).2])
    fun w hw => hVh _ hw.2
  exact ⟨a, fun u hu => (haeq hu).trans (congrArg (collarProjection H Φ) (hgu u hu).2)⟩

omit [T2Space N] in
/-- A disc at or above a small height is prolonged along a flow down to the level. -/
private theorem exists_disc_to_level {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    {δ : ℝ} {Ω : Set N} (hflow : IsFlowCollar H Φ X δ Ω) {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    {j : ℂ → N} (hj : Continuous j) (hjD : ∀ z ∈ closedBall (0 : ℂ) 1, ε ≤ H (j z))
    (hjS : ∀ u ∈ sphere (0 : ℂ) 1, H (j u) = ε ∧ j u ∈ Ω) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) {x | 0 ≤ H x} ∧
      EqOn F (collarProjection H Φ ∘ j) (sphere 0 1) := by
  classical
  refine ⟨fun z => if ‖z‖ ≤ 1 / 2 then j ((2 : ℝ) • z)
    else Φ (-(ε * (2 * ‖z‖ - 1))) (j (‖z‖⁻¹ • z)), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ContinuousOn.if (fun z hz => ?_) (by fun_prop) ?_
    · have h12 : ‖z‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hz.2
      norm_num [h12, hflow.zero]
    · refine hflow.continuous_flow.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      refine hj.comp_continuousOn ((continuous_norm.continuousOn.inv₀ fun z hz => ?_).smul
        continuousOn_id)
      have h12 := (closure_lt_subset_le continuous_const continuous_norm)
        (show z ∈ closure {z : ℂ | 1 / 2 < ‖z‖} by simpa [not_le] using hz.2)
      exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h12)
  · have hz1 := mem_closedBall_zero_iff.1 hz
    show 0 ≤ H (if _ then _ else _)
    split_ifs with h12
    · have hmem : (2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
        linarith
      exact hε.le.trans (hjD _ hmem)
    · have hn : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
        linarith
      obtain ⟨hval, hΩ⟩ := hjS _ (mem_sphere_zero_iff_norm.2 hn)
      have hm := hflow.move _ hΩ (-(ε * (2 * ‖z‖ - 1))) (by
        rw [hval, abs_of_nonneg (by nlinarith)]
        nlinarith)
      rw [hm.2, hval]
      nlinarith
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    simp only [comp_apply, collarProjection, hz1, inv_one, one_smul, (hjS z hz).1]
    rw [if_neg (by norm_num)]
    norm_num

namespace LevelDisc

/-- Below a small height the disc has coordinates in which the part at or above the height is the
unit disc, the height having no critical point on its circle. -/
theorem exists_chart (D : LevelDisc H h U) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      ∃ (j : ℂ → N) (e : OpenPartialHomeomorph (ℂ × ℝ) N), Continuous j ∧ Injective j ∧
        j '' closedBall 0 1 = {y ∈ D.toFun '' closedBall 0 1 | ε ≤ H y} ∧
        (∀ z, H (j z) = ε ↔ ‖z‖ = 1) ∧
        (∀ z, ‖z‖ = 1 → fderiv ℝ (H ∘ j) z ≠ 0) ∧
        (∀ z, ‖z‖ ≤ 1 → (z, 0) ∈ e.source ∧ e (z, 0) = j z) ∧
        ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target := by
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N := fun p => D.toFun (planeIso.symm p.1)
  have hmem : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      planeIso.symm p.1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 (norm_planeIso_symm.trans_le (mem_closedBall_zero_iff.1 p.2))
  have hφ : Continuous φ := D.continuousOn.comp_continuous
    (planeIso.symm.continuous.comp continuous_subtype_val) hmem
  have himage : range φ = D.toFun '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_image_of_mem _ (hmem p)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨planeIso z, planeIso_mem hz⟩, congrArg D.toFun (planeIso.symm_apply_apply z)⟩
  obtain ⟨ε₀, hε₀, hdisc⟩ := Chartwise.exists_discChart D.isOpen_domain D.contMDiffOn
    hH.contMDiffOn hφ (fun a b hab => Subtype.ext (planeIso.symm.injective
      (D.injOn (hmem a) (hmem b) hab)))
    (himage.trans D.image_eq)
    (fun p => (D.eq_zero_iff _ (hmem p)).trans (by rw [norm_planeIso_symm]))
    (himage.symm ▸ D.mfderiv_cut) (himage.symm ▸ D.mfderiv_pair)
    (fun y _ h0 => by
      by_contra! hall
      exact hreg y h0 (ContinuousLinearMap.ext hall))
    isOpen_univ fun _ _ _ => mem_univ _
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  obtain ⟨j, e, hj, hjr, hjeq, hjlt, -, hjd, hej, -, -, hes, hes'⟩ := hdisc ε hε hεlt
  refine ⟨j, e, hj.continuous, hj.injective, ?_, hjeq, hjd, hej, hes, hes'⟩
  have hle : ∀ z, ε ≤ H (j z) ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, le_iff_lt_or_eq, le_iff_lt_or_eq, hjlt, eq_comm, hjeq]
  ext y
  rw [mem_ofPred_eq, D.image_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := hjr.subset (mem_range_self z)
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.le⟩, (hle z).2 hz⟩
  · rintro ⟨⟨hyO, hyG, -⟩, hy⟩
    obtain ⟨z, rfl⟩ := hjr.symm.subset ⟨hyO, hyG, hε.trans_le hy⟩
    exact mem_image_of_mem j ((hle z).1 hy)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A disc filling the part above the height and a map of the rest agreeing with it at the height
make a disc with the rim of that map. -/
theorem exists_fill (D : LevelDisc H h U) (hH : Continuous H) {j : ℂ → N} {ε : ℝ} (hε : 0 < ε)
    (hj : Continuous j) (hji : Injective j)
    (himage : j '' closedBall 0 1 = {y ∈ D.toFun '' closedBall 0 1 | ε ≤ H y})
    (hjeq : ∀ z, H (j z) = ε ↔ ‖z‖ = 1) {Y : Set N} {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFY : MapsTo F (closedBall 0 1) Y) {r : N → N}
    (hr' : ContinuousOn r {y ∈ D.toFun '' closedBall 0 1 | H y ≤ ε})
    (hrY : MapsTo r {y ∈ D.toFun '' closedBall 0 1 | H y ≤ ε} Y)
    (hagree : ∀ z ∈ sphere (0 : ℂ) 1, F z = r (j z)) :
    ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) Y ∧
      EqOn G (r ∘ D.toFun) (sphere 0 1) := by
  classical
  set G : ℂ → N := fun z =>
    if ε ≤ H (D.toFun z) then F (invFunOn j (closedBall 0 1) (D.toFun z)) else r (D.toFun z)
  have hc : ContinuousOn (fun z => H (D.toFun z)) (closedBall 0 1) :=
    hH.comp_continuousOn D.continuousOn
  have hin : MapsTo D.toFun (closedBall 0 1 ∩ {z | ε ≤ H (D.toFun z)}) (j '' closedBall 0 1) :=
    fun z hz => himage.symm.subset ⟨mem_image_of_mem _ hz.1, hz.2⟩
  have hlow : MapsTo D.toFun (closedBall 0 1 ∩ {z | H (D.toFun z) ≤ ε})
      {y ∈ D.toFun '' closedBall 0 1 | H y ≤ ε} := fun z hz => ⟨mem_image_of_mem _ hz.1, hz.2⟩
  have hlowG : ∀ z ∈ closedBall (0 : ℂ) 1, H (D.toFun z) ≤ ε → G z = r (D.toFun z) := by
    intro z hz hle
    by_cases hge : ε ≤ H (D.toFun z)
    · obtain ⟨u, hu, hue⟩ := hin ⟨hz, hge⟩
      have hu1 : u ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 ((hjeq u).1 (hue ▸ le_antisymm hle hge))
      simp only [G, if_pos hge, ← hue, hji.injOn.leftInvOn_invFunOn hu]
      exact hagree u hu1
    · simp only [G, if_neg hge]
  have hinv : ContinuousOn (invFunOn j (closedBall 0 1)) (j '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hj.continuousOn hji.injOn
  have hclosed : ∀ C : Set ℝ, IsClosed C →
      IsClosed (closedBall (0 : ℂ) 1 ∩ {z | H (D.toFun z) ∈ C}) :=
    fun C hC => hc.preimage_isClosed_of_isClosed isClosed_closedBall hC
  refine ⟨G, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (ContinuousOn.union_of_isClosed (s := closedBall 0 1 ∩ {z | ε ≤ H (D.toFun z)})
      (t := closedBall 0 1 ∩ {z | H (D.toFun z) ≤ ε}) ?_ ?_ (hclosed (Ici ε) isClosed_Ici)
      (hclosed (Iic ε) isClosed_Iic)).mono
      fun z hz => (le_total ε (H (D.toFun z))).imp (fun h' => ⟨hz, h'⟩) fun h' => ⟨hz, h'⟩
    · exact (hF.comp (hinv.comp (D.continuousOn.mono inter_subset_left) hin)
        fun z hz => invFunOn_mem (hin hz)).congr fun z hz => if_pos hz.2
    · exact (hr'.comp (D.continuousOn.mono inter_subset_left) hlow).congr
        fun z hz => hlowG z hz.1 hz.2
  · by_cases hge : ε ≤ H (D.toFun z)
    · simp only [G, if_pos hge]
      exact hFY (invFunOn_mem (hin ⟨hz, hge⟩))
    · simp only [G, if_neg hge]
      exact hrY ⟨mem_image_of_mem _ hz, (not_le.1 hge).le⟩
  · have h0 : H (D.toFun z) = 0 :=
      (D.eq_zero_iff z (sphere_subset_closedBall hz)).2 (mem_sphere_zero_iff_norm.1 hz)
    exact hlowG z (sphere_subset_closedBall hz) (h0.le.trans hε.le)

/-- The rim of the disc is, up to a small motion across the level, the core of an essential band
of `h` which bounds a singular disc in `0 ≤ H`. -/
theorem exists_band [CompactSpace N] (D : LevelDisc H h U)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) (hsub : ∀ x, h x = 0 → H x = 0)
    (hclosed : IsClosed {x | H x = 0 ∧ h x ≠ 0}) (hU : IsOpen U) :
    ∃ a : Band h, a.IsEssential ∧ a.IsNullIn {x | 0 ≤ H x} ∧ a.core ⊆ U := by
  classical
  set Z' : Set N := {x | H x = 0 ∧ h x ≠ 0}
  obtain ⟨Φ, X, δ, Ω, hflow, hΩ, -, hδ⟩ := exists_isFlowCollar isOpen_univ hH.contMDiffOn
    (isClosed_eq hH.continuous continuous_const).isCompact (subset_univ _) hreg fun _ hx => hx
  set π := collarProjection H Φ
  have hzero : ∀ {x}, H x = 0 → x ∈ Ω := fun hx => hΩ hx
  set V : Set N := Ω ∩ π ⁻¹' (U ∩ Z'ᶜ)
  have hV : IsOpen V := hflow.contMDiffOn_projection.continuousOn.isOpen_inter_preimage
    hflow.isOpen (hU.inter hclosed.isOpen_compl)
  set R := D.toFun '' closedBall 0 1
  have hR : IsCompact R := (isCompact_closedBall _ _).image_of_continuousOn D.continuousOn
  have hR0 : ∀ y ∈ R, 0 ≤ H y := fun y hy => (D.image_eq.subset hy).2.2
  have hπ0 : ∀ y ∈ R, H y = 0 → y ∈ V := by
    rintro _ ⟨z, hz, rfl⟩ h0
    have hrim := D.mapsTo_rim (mem_sphere_zero_iff_norm.2 ((D.eq_zero_iff z hz).1 h0))
    exact ⟨hzero h0, by rw [mem_preimage, show π (D.toFun z) = D.toFun z from
      hflow.projection_self h0]
                        exact ⟨hrim.2, fun hx => hx.2 hrim.1⟩⟩
  obtain ⟨ε₁, hε₁, hlow⟩ : ∃ ε₁ > (0 : ℝ), ∀ y ∈ R, H y < ε₁ → y ∈ V := by
    obtain ⟨b, hb, hle⟩ := (hR.diff hV).exists_forall_le' hH.continuous.continuousOn (a := 0)
      fun y hy => (hR0 y hy.1).lt_of_ne fun h0 => hy.2 (hπ0 y hy.1 h0.symm)
    exact ⟨b, hb, fun y hy hlt => by_contra fun hn => (hle y ⟨hy, hn⟩).not_gt hlt⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := D.exists_chart hH hreg
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ (lt_min hε₁ hδ))
  obtain ⟨j, e, hj, hji, himage, hjeq, hjd, hej, hes, hes'⟩ :=
    hchart ε hε (hεlt.trans_le (min_le_left _ _))
  have hεε₁ : ε < ε₁ := hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : ε < δ := hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hjV : ∀ z ∈ sphere (0 : ℂ) 1, j z ∈ V := fun z hz =>
    hlow _ (himage.subset (mem_image_of_mem j (sphere_subset_closedBall hz))).1
      (((hjeq z).2 (mem_sphere_zero_iff_norm.1 hz)).trans_lt hεε₁)
  have hπh : ∀ y ∈ V, h (π y) = 0 := fun y hy => not_not.1 fun hne =>
    hy.2.2 ⟨(hflow.projection_mem hy.1).2, hne⟩
  have hje : ∀ u ∈ sphere (0 : ℂ) 1, ((u, 0) : ℂ × ℝ) ∈ e.source ∧ e (u, 0) = j u :=
    fun u hu => hej u (mem_sphere_zero_iff_norm.1 hu).le
  obtain ⟨a, ha⟩ := exists_band_of_circle hflow hH hV (fun _ hy => hy.1) hπh hes hes' (ε := ε)
    (g₀ := H ∘ j)
    (fun u hu => ⟨(hje u hu).1, (hje u hu).2.symm ▸ (hjeq u).2 (mem_sphere_zero_iff_norm.1 hu),
      (hje u hu).2.symm ▸ hjV u hu⟩)
    (fun w hw => congrArg H (hej w (mem_closedBall_zero_iff.1 hw)).2.symm)
    fun u hu => hjd u (mem_sphere_zero_iff_norm.1 hu)
  have haj : ∀ u ∈ sphere (0 : ℂ) 1, a.toFun u = π (j u) := fun u hu =>
    (ha u hu).trans (congrArg π (hje u hu).2)
  refine ⟨a, fun hn => ?_, ?_, ?_⟩
  · obtain ⟨F, hF, hFZ, hFa⟩ := (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) _).1 hn
    obtain ⟨G, hG, hGZ, hGD⟩ := D.exists_fill hH.continuous hε hj hji himage hjeq hF hFZ
      (r := π) (hflow.contMDiffOn_projection.continuousOn.mono fun y hy =>
        (hlow y hy.1 (hy.2.trans_lt hεε₁)).1)
      (fun y hy => hπh y (hlow y hy.1 (hy.2.trans_lt hεε₁)))
      fun u hu => (hFa ⟨u, hu⟩).trans (haj u hu)
    refine D.not_exists_disc ⟨G, hG, hGZ, fun z hz => (hGD hz).trans ?_⟩
    exact hflow.projection_self (hsub _ (D.mapsTo_rim hz).1)
  · obtain ⟨F, hF, hF0, hFj⟩ := exists_disc_to_level hflow hε hεδ hj
      (fun z hz => (himage.subset (mem_image_of_mem j hz)).2)
      fun u hu => ⟨(hjeq u).2 (mem_sphere_zero_iff_norm.1 hu), (hjV u hu).1⟩
    exact ⟨F, hF, hF0, fun z hz => (hFj hz).trans (haj z hz).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [haj u hu]
    exact (hjV u hu).2.1

end LevelDisc

end WaldhausenSphere
