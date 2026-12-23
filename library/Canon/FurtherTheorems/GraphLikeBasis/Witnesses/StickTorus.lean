/-
A solid torus with one coloured point, over the annulus with a loop and a stick.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimArc
import Canon.Lemmas.Skein.StickGraph
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.SolidTorus

/-!
# The solid torus with one coloured point

The solid torus is a rounded product over the annulus. The annulus is made wider, until the tip of
the loop with a stick lies on its rim. The end of the stick is then a banded point of the torus.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_onePoint`: a rounded product which a graph
  meets in one end on the rim is a handlebody with one coloured point.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_moved`: rounded products over diffeomorphic
  surfaces.
* `FurtherTheorems.GraphLikeBasis.StickTorus.exists_isPlanarHandlebody`: the solid torus.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE nV' nE' : ℕ} {G : StripGraph F nV nE}
  {G' : StripGraph F nV' nE'} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {o : Manifold.Orientation (𝓡 2) F} {point' : Fin nV' → ℕ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- A **handlebody with one coloured point**: let the rounded product `{(x, t) | t² ≤ ρ x}` contain
a graph with one end, and let it meet the rim in this end only. -/
theorem IsFlatPresentation.exists_onePoint (hκ : IsFlatPresentation G' o point' (.empty S) H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {h : Fin nE × Bool}
    (hG : G.pointEnds = {h}) {c : ℝ → F} (hcr : IsRimArc ρ c)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, G.strip h.1 (if h.2 then 1 else 0, t) = c t)
    (hin : ∀ x ∈ G.pointSurface, 0 < ρ x ∨ ∃ t ∈ Icc (-1 : ℝ) 1, c t = x) (point : Fin nV → ℕ) :
    ∃ (P : BandedPoints S) (H' : ExtendedBordismB E S) (κ' : H'.toBordismB.carrier → F × ℝ),
      P.count = 1 ∧ (∀ i, P.colour i = point (G.ends h.1 h.2)) ∧
        IsFlatPresentation G o point P H' κ' ∧
        Nonempty (H'.toBordismB.carrier ≃ₜ H.toBordismB.carrier) := by
  have hbij := hκ.bijective_mfderiv
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hbij hρ hr h0
  obtain ⟨γ, hγ, hγd, hγc⟩ := hκ.exists_rimLift hr hint hcr
  obtain ⟨k, hk, hki, hk0, d, hd, hkd⟩ := GraphLikeBasis.exists_levelCollar hκ.contMDiff
    hκ.injective hbij hρ hr h0 H.toBordismB.isLocalDiffeomorph_outCollar
    H.toBordismB.injective_outCollar fun y => H.toBordismB.boundary_eq.superset
      (Or.inr ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn
  let P : BandedPoints S :=
    { count := 1
      interval := fun _ => γ
      colour := fun _ => point (G.ends h.1 h.2)
      contMDiffOn_interval := fun _ => hγ.contMDiffOn
      mfderivWithin_interval_ne_zero := fun _ t ht => by
        rw [mfderivWithin_eq_mfderiv (hu t ht) (hγ.mdifferentiableAt (by simp))]
        exact hγd t
      interval_injective := fun i j t ht s hs e => ⟨Subsingleton.elim i j,
        hcr.injOn ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
          (congrArg Prod.fst ((hγc t).symm.trans ((congrArg (fun y => κ (H.toBordismB.outCollar
            (Manifold.halfLineMk 0, y))) e).trans (hγc s))))⟩ }
  refine ⟨P, ⟨H.toBordismB.withOutCollar k hk hki hk0, H.weight⟩, κ, rfl, fun _ => rfl, ?_,
    ⟨.refl _⟩⟩
  exact
    { contMDiff := hκ.contMDiff
      injective := hκ.injective
      preserves := hκ.preserves
      range_eq := ⟨ρ, hρ, hr, hc, h0⟩
      inside := fun x hx => by
        have hx0 : 0 ≤ ρ x := by
          rcases hin x hx with h | ⟨t, -, rfl⟩
          exacts [h.le, (hcr.eq_zero t).ge]
        obtain ⟨y, hy⟩ := hr.superset (show ((x, 0) : F × ℝ).2 ^ 2 ≤ ρ ((x, 0) : F × ℝ).1 by
          simpa using hx0)
        refine ⟨y, hy, fun hb => ?_⟩
        rcases hin x hx with h | ⟨t, ht, rfl⟩
        · exact absurd ((hint y).2 (by simpa [hy] using h))
            ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb)
        · exact ⟨0, t, ht, (hk0 _).trans (hκ.injective ((hγc t).trans hy.symm))⟩
      ends := fun i => ⟨h, by simp [hG], rfl, 1, Or.inl rfl, fun t ht => by
        rw [one_mul, he t ht, ← hγc t]
        exact congrArg κ (hk0 _)⟩
      points := fun h' hh' => by
        obtain rfl : h' = h := Finset.mem_singleton.1 (hG ▸ hh')
        refine ⟨0, ?_⟩
        rw [he 0 (by norm_num), ← hγc 0]
        exact congrArg κ (hk0 _)
      level := ⟨d, hd, fun i r hr t ht => by
        have h0 : (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t))).2 = 0 :=
          congrArg Prod.snd (hγc t)
        exact (hkd (Manifold.halfLineMk r, γ t)
          ((Manifold.halfLineCoord_mk_of_nonneg hr.1).trans_lt hr.2)
          (by rw [h0, abs_zero]; exact hd)).1.trans h0⟩
      directed := fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij }

/-- The banded graph without vertices. -/
def emptyGraph (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] :
    StripGraph F 0 0 where
  ends := fun e => e.elim0
  disc := fun v => v.elim0
  strip := fun e => e.elim0
  valence_le := fun v => v.elim0
  disc_homeomorph := fun v => v.elim0
  disjoint_disc := fun v => v.elim0
  contMDiffOn_strip := fun e => e.elim0
  mfderivWithin_strip_injective := fun e => e.elim0
  strip_injective := fun e => e.elim0
  strip_inter_disc := fun e => e.elim0

omit [T2Space F] [IsEmpty E.surface.carrier] in
/-- A rounded product over a surface is one over a diffeomorphic surface. -/
theorem IsFlatPresentation.exists_moved {F' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] [T2Space F']
    (hκ : IsFlatPresentation G' o point' (.empty S) H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F') :
    ∃ (o' : Manifold.Orientation (𝓡 2) F') (κ' : H.toBordismB.carrier → F' × ℝ),
      IsFlatPresentation (emptyGraph F') o' Fin.elim0 (.empty S) H κ' ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ ∘ Φ.symm) ∧ range κ' = {q | q.2 ^ 2 ≤ (ρ ∘ Φ.symm) q.1} ∧
      (∀ c, IsCompact {x | c ≤ (ρ ∘ Φ.symm) x}) ∧
      ∀ x, (ρ ∘ Φ.symm) x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ρ ∘ Φ.symm) x ≠ 0 := by
  have hρ' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ ∘ Φ.symm) := hρ.comp Φ.symm.contMDiff
  have hr' : range (fun w => (Φ (κ w).1, (κ w).2)) = {q | q.2 ^ 2 ≤ (ρ ∘ Φ.symm) q.1} := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      show (κ w).2 ^ 2 ≤ ρ (Φ.symm (Φ (κ w).1))
      rw [Φ.symm_apply_apply]
      exact hr.subset (mem_range_self w)
    · intro hq
      obtain ⟨w, hw⟩ := hr.superset (show ((Φ.symm q.1, q.2) : F × ℝ).2 ^ 2 ≤
        ρ ((Φ.symm q.1, q.2) : F × ℝ).1 from hq)
      exact ⟨w, by simp [hw]⟩
  have hc' : ∀ c, IsCompact {x | c ≤ (ρ ∘ Φ.symm) x} := fun c =>
    Φ.symm.toHomeomorph.isCompact_preimage.2 (hc c)
  have hb : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) Φ.symm x) := fun x =>
    ((Φ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h0' : ∀ x, (ρ ∘ Φ.symm) x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ρ ∘ Φ.symm) x ≠ 0 := fun x hx h => by
    rw [mfderiv_comp x (hρ.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))] at h
    refine h0 _ hx (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (hb x).2 v
    exact DFunLike.congr_fun h u
  let o' := o.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp)) hb
  have hd : MDifferentiable (𝓡 2) (𝓡 2) Φ := Φ.mdifferentiable (by simp)
  have ho : o.Preserves o' Φ :=
    (Manifold.Orientation.preserves_comap o Φ.symm (Φ.symm.contMDiff.of_le (by simp)) hb).of_inverse
      Φ.symm_apply_apply (Φ.symm.mdifferentiable (by simp)) hd
  refine ⟨o', fun w => (Φ (κ w).1, (κ w).2), ?_, hρ', hr', hc', h0'⟩
  exact
    { contMDiff := (Φ.contMDiff.comp (contMDiff_fst.comp hκ.contMDiff)).prodMk
        (contMDiff_snd.comp hκ.contMDiff)
      injective := fun w w' h => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact hκ.injective (Prod.ext (Φ.injective h₁) h₂)
      preserves := fun w => ((ho.prodMap (Manifold.Orientation.Preserves.id _) hd
        mdifferentiable_id) (κ w)).comp (hκ.preserves w) ((hd.prodMap mdifferentiable_id) (κ w))
          (hκ.contMDiff.mdifferentiableAt (by simp))
      range_eq := ⟨_, hρ', hr', hc', h0'⟩
      inside := fun x hx => by
        simp [StripGraph.pointSurface] at hx
      ends := fun i => i.elim0
      points := fun h => h.1.elim0
      level := ⟨1, one_pos, fun i => i.elim0⟩
      directed := fun i => i.elim0 }

namespace StickTorus

open SolidTorus Skein.RingGraph

/-- The open annulus, stretched by the factor `s` in the direction of the radius. -/
def stretch (s : ℝ) (x : region) : region :=
  ⟨(radius (s * width ‖x.1‖) / ‖x.1‖) • x.1, by
    have hn : 0 < ‖x.1‖ := zero_lt_one.trans x.2.1
    show 1 < ‖_‖ ∧ ‖_‖ < 3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (div_pos (zero_lt_one.trans (radius_mem_Ioo _).1) hn), div_mul_cancel₀ _ hn.ne']
    exact radius_mem_Ioo _⟩

/-- The radius of a stretched point. -/
theorem norm_stretch (s : ℝ) (x : region) : ‖(stretch s x).1‖ = radius (s * width ‖x.1‖) := by
  have hn : 0 < ‖x.1‖ := zero_lt_one.trans x.2.1
  show ‖(radius (s * width ‖x.1‖) / ‖x.1‖) • x.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos
    (div_pos (zero_lt_one.trans (radius_mem_Ioo _).1) hn), div_mul_cancel₀ _ hn.ne']

/-- Stretching can be undone. -/
theorem stretch_stretch {s t : ℝ} (h : t * s = 1) (x : region) : stretch t (stretch s x) = x := by
  have hn : ‖x.1‖ ≠ 0 := (zero_lt_one.trans x.2.1).ne'
  have hr : radius (s * width ‖x.1‖) ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo _).1).ne'
  refine Subtype.ext ?_
  show (radius (t * width ‖(stretch s x).1‖) / ‖(stretch s x).1‖) •
    (radius (s * width ‖x.1‖) / ‖x.1‖) • x.1 = x.1
  rw [norm_stretch, width_radius, ← mul_assoc, h, one_mul, radius_width x.2, smul_smul,
    div_mul_div_cancel₀ hr, div_self hn, one_smul]

/-- Stretching is smooth. -/
theorem contMDiff_stretch (s : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (stretch s) := fun x => by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hn : x.1 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans x.2.1)
  have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) =>
      (radius (s * width ‖y‖) / ‖y‖) • y) x.1 :=
    ((contDiffAt_const.add (contDiffAt_const.mul ((Real.contDiff_arctan.contDiffAt).comp x.1
      (contDiffAt_const.mul (contDiffAt_width_norm x.2))))).div (contDiffAt_norm ℝ hn)
        (norm_ne_zero_iff.2 hn)).smul contDiffAt_id
  exact h.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

/-- The stretched annulus is the annulus. -/
def stretchDiffeomorph {s : ℝ} (hs : s ≠ 0) : region ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ region where
  toFun := stretch s
  invFun := stretch s⁻¹
  left_inv := stretch_stretch (inv_mul_cancel₀ hs)
  right_inv := stretch_stretch (mul_inv_cancel₀ hs)
  contMDiff_toFun := contMDiff_stretch s
  contMDiff_invFun := contMDiff_stretch s⁻¹

/-- The rounding function of the annulus up to the tip of the stick. -/
def wideRounding : region → ℝ :=
  rounding ∘ (stretchDiffeomorph (show (4 / 3 : ℝ) ≠ 0 by norm_num)).symm

/-- The values of the rounding function. -/
theorem wideRounding_half (b : Bool) (q : ℝ × ℝ) :
    wideRounding (half b q) = 9 / 16 * (4 - q.2 ^ 2) := by
  show 9 / 4 - width ‖(stretch (4 / 3)⁻¹ (half b q)).1‖ ^ 2 = _
  rw [norm_stretch, width_radius, show ‖(half b q).1‖ = radius q.2 from norm_halfPlane b q,
    width_radius]
  ring

/-- The rim at the tip of the stick. -/
def rim (t : ℝ) : region := half true (1 / 2 + t / 16, 2)

/-- The stick ends there. -/
theorem stick_one (t : ℝ) : StickGraph.stick (1, t) = rim t := by
  show half true (1 / 2 + t * (2 - 1) / 16, 1 + 1) = half true (1 / 2 + t / 16, 2)
  norm_num

/-- It is smooth. -/
theorem contMDiff_rim : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ rim :=
  (contMDiff_half true).comp
    (show ContDiff ℝ ∞ fun t : ℝ => ((1 / 2 + t / 16, 2) : ℝ × ℝ) by fun_prop).contMDiff

/-- It is an arc of the rim. -/
theorem isRimArc_rim : IsRimArc wideRounding rim where
  contMDiff := contMDiff_rim
  mfderiv_ne_zero t h := by
    have hl : HasFDerivAt (fun t : ℝ => ((1 / 2 + t / 16, 2) : ℝ × ℝ))
        (((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) t := by
      refine (((hasFDerivAt_id t).mul_const (1 / 16)).const_add (1 / 2)).prodMk
        (hasFDerivAt_const 2 t) |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [div_eq_mul_inv]
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Subtype.val ∘ rim) t = 0 := by
      rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (contMDiff_rim.mdifferentiableAt (by simp)), h]
      exact ContinuousLinearMap.comp_zero _
    have h2 :=
      ((contMDiff_halfPlane true).contDiff.differentiable (by simp) _).hasFDerivAt.comp t hl
    have h3 : fderiv ℝ (halfPlane true) (1 / 2 + t / 16, 2) (1 / 16, 0) = 0 := by
      have h4 : _ = (0 : EuclideanSpace ℝ (Fin 2)) :=
        DFunLike.congr_fun (h2.fderiv.symm.trans (mfderiv_eq_fderiv.symm.trans h1)) 1
      simpa using h4
    have h5 := fderiv_halfPlane_injective true _ (h3.trans (map_zero _).symm)
    norm_num at h5
  eq_zero t := by
    rw [rim, wideRounding_half]
    norm_num
  injOn t ht s hs h := by
    have key : ∀ t ∈ Icc (-2 : ℝ) 2, 1 / 2 + t / 16 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := congrArg Prod.fst (half_eq_half (key t ht) (key s hs) h).1
    dsimp only at h1
    linarith

/-- The only end of the loop with a stick is that of the stick. -/
theorem pointEnds_graph : StickGraph.graph.pointEnds = {(1, true)} := by
  decide

/-- The graph lies inside, except for the end of the stick. -/
theorem pos_or_mem_rim {x : region} (hx : x ∈ StickGraph.graph.pointSurface) :
    0 < wideRounding x ∨ ∃ t ∈ Icc (-1 : ℝ) 1, rim t = x := by
  have hpos : ∀ (b : Bool) {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      0 < wideRounding (half b q) := fun b q hq => by
    rw [wideRounding_half]
    nlinarith [hq.2.1, hq.2.2]
  rcases hx with hx | hx
  · simp only [mem_iUnion] at hx
    obtain ⟨v, hv, hx⟩ := hx
    fin_cases v
    · obtain ⟨q, hq, rfl⟩ := hx
      exact Or.inl (hpos true hq)
    · exact absurd (by decide) hv
  · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hx
    fin_cases e
    · exact Or.inl (hpos false hq)
    · rcases hq.1.2.lt_or_eq with h | h
      · refine Or.inl ((wideRounding_half true (StickGraph.stickParam q)).symm ▸ ?_)
        have h0 := hq.1.1
        simp only [StickGraph.stickParam]
        nlinarith
      · exact Or.inr ⟨q.2, hq.2, (stick_one q.2).symm.trans (by rw [← h]; rfl)⟩

/-- **The solid torus with one coloured point.** It is a planar handlebody over the loop with a
stick, which ends in the point. -/
theorem exists_isPlanarHandlebody (point : Fin 2 → ℕ) :
    ∃ (o : Manifold.Orientation (𝓡 2) region) (P : BandedPoints flatTorusExtended)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → region × ℝ),
      P.count = 1 ∧ (∀ i, P.colour i = point 1) ∧
        IsPlanarHandlebody StickGraph.graph o point P H κ ∧
        Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) := by
  obtain ⟨H, N, j₁, j₂, hG, hc, hrange, hbd⟩ := exists_torusGluing
  have hr := normSq_coords_le hrange
  obtain ⟨o, ho⟩ := exists_isPlanarHandlebody_present hG hr hrange hbd
  have hr' : range (present hr) = {q | q.2 ^ 2 ≤ rounding q.1} := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      show (present hr w).2 ^ 2 ≤ 9 / 4 - width _ ^ 2
      linarith [present_sq hr w, hr w]
    · intro h
      have h' : q.2 ^ 2 ≤ 9 / 4 - width ‖q.1.1‖ ^ 2 := h
      exact exists_present_eq hr hrange (by linarith)
  obtain ⟨o', κ, hκ, h₁, h₂, h₃, h₄⟩ := (ho fun _ => 0).isFlatPresentation.exists_moved
    contMDiff_rounding hr'
    isCompact_le_rounding (fun _ => mfderiv_rounding_ne_zero)
    (stretchDiffeomorph (show (4 / 3 : ℝ) ≠ 0 by norm_num))
  obtain ⟨P, H', κ', hP, hPc, hκ', ⟨e⟩⟩ := hκ.exists_onePoint h₁ h₂ h₃ h₄ pointEnds_graph
    isRimArc_rim (fun t _ => stick_one t) (fun x hx => pos_or_mem_rim hx) point
  obtain ⟨e'⟩ := nonempty_homeomorph_handlebody hG hrange
  exact ⟨o', P, H', κ', hP, hPc, isPlanarHandlebody_iff.2 ⟨hκ',
    inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier),
    ⟨1, nonempty_homeomorph_region⟩, StickGraph.isDeformationRetract_support⟩, ⟨e.trans e'⟩⟩

end StickTorus

end FurtherTheorems.GraphLikeBasis
