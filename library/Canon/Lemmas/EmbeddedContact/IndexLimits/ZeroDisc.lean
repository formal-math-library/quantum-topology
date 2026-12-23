/-
The zeros of a section of the contact planes along surfaces as intersections with a disc.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.Index.Coordinates
import Canon.Lemmas.EmbeddedContact.Index.FunctionCoordinates
import Canon.Lemmas.EmbeddedContact.Index.Triangular
import Canon.Lemmas.EmbeddedContact.IndexLimits.ZeroCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation
import Canon.Lemmas.Manifold.SignedZeros.Restrict

/-!
# Zeros of a section as intersections with a disc

Near a transverse zero along a holomorphic curve, the zeros of a section of the contact planes form
a disc in the symplectisation.  Surfaces meet this disc as often as the section vanishes along them.

## Main definitions

* `EmbeddedContact.IsSectionChart`: coordinates that straighten the zeros of a section.

## Main results

* `EmbeddedContact.exists_isSectionChart`: there are such coordinates near a transverse zero.
* `EmbeddedContact.IsSectionChart.hasZeroCount`: the number of zeros in these coordinates.
* `EmbeddedContact.exists_disc_of_zeroSign_ne_zero`: the disc.
-/

open Filter Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ φ : (x : M) → TangentSpace (𝓡 3) x} {Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ)}

variable (α J ψ φ Θ) in
/-- The complex coordinates `Θ` of the symplectisation are positive, and the first of them is the
quotient of the section `ψ` of the contact planes by the section `φ`, which has no zeros there. -/
structure IsSectionChart : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Θ.symm Θ.target
  volume_pos : ∀ q ∈ Θ.target, 0 < volume α (Θ.symm q).2 fun i =>
    (show ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm q)
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] i)
  contMDiffAt : ∀ q ∈ Θ.source, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, φ x⟩ : TangentBundle (𝓡 3) M)) q.2
  ne_zero : ∀ q ∈ Θ.source, α q.2 (fun _ => φ q.2) = 0 ∧ φ q.2 ≠ 0
  fst_eq : ∀ q ∈ Θ.source, (Θ q).1 = sectionRatio α J id φ ψ q.2

/-- There are such coordinates near a transverse zero of `ψ` along a surface. -/
theorem exists_isSectionChart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M}
    {z : D}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g z) (h0 : ψ (g z).2 = 0)
    (hs : zeroSign α (fun z => (g z).2) (fun z => ψ (g z).2) z ≠ 0) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 (g z)) :
    ∃ φ Θ, IsSectionChart α J ψ φ Θ ∧ g z ∈ Θ.source ∧ Θ.source ⊆ W := by
  obtain ⟨φ, hφα, hφ0, hφ⟩ := exists_localFrame hα hJ (g z).2
  have hc := (chartAt (EuclideanSpace ℝ (Fin 3)) (g z).2).open_source
  have hc' := mem_chart_source (EuclideanSpace ℝ (Fin 3)) (g z).2
  have hφg := hφ.contMDiffAt (hc.mem_nhds hc')
  obtain ⟨N, hN, hNo, hgN⟩ := mem_nhds_iff.1 (inter_mem (hc.mem_nhds hc')
    (eventually_ne_zero (f := id) hφg.continuousAt hφ0))
  have hφN := hφ.mono (hN.trans inter_subset_left)
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (sectionRatio α J id φ ψ) N := fun x hx =>
    contMDiffWithinAt_planeCoord hα hJ (f := id) (hφN x hx) hψ.contMDiffAt.contMDiffWithinAt (hφα x)
      (hN hx).2
  obtain ⟨L, hL, hLs⟩ := exists_hasFDerivAt_sectionRatio hα hJ (f := fun z => (g z).2)
    (w := fun z => φ (g z).2) (s := fun z => ψ (g z).2)
    (hφg.continuousAt.comp (f := fun z => (g z).2) hg.continuousAt.snd) (hφα _) hφ0
    ((hψ _).comp z (f := fun z => (g z).2) (contMDiffAt_snd.comp z hg)) h0
  let G := g ∘ (chartAt ℂ z).symm
  have hGz : G (chartAt ℂ z z) = g z := congrArg g ((chartAt ℂ z).left_inv (mem_chart_source ℂ z))
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × M => sectionRatio α J id φ ψ q.2) (interior W ∩ Prod.snd ⁻¹' N) :=
    hf.comp contMDiffOn_snd fun q hq => hq.2
  have hU : IsOpen (interior W ∩ Prod.snd ⁻¹' N) :=
    isOpen_interior.inter (hNo.preimage continuous_snd)
  have hGU : G (chartAt ℂ z z) ∈ interior W ∩ Prod.snd ⁻¹' N :=
    hGz ▸ ⟨mem_interior_iff_mem_nhds.2 hW, hgN⟩
  obtain ⟨Θ, hΘz, hΘU, hΘf, hΘ, hΘ', hpos⟩ := exists_coordinates hα hU hF hGU fun w => by
    have h1 := mfderiv_comp (chartAt ℂ z z) ((hF.contMDiffAt (hU.mem_nhds hGU)).mdifferentiableAt
      (by simp)) ((contMDiffAt_comp_chartAt_symm (n := ⊤) hg).mdifferentiableAt (by simp))
    obtain ⟨h, rfl⟩ : ∃ h, L h = w := (L.toContinuousLinearEquivOfDetNeZero fun h =>
      hs (by rw [← hLs, h, sign_zero]; rfl)).surjective w
    refine ⟨mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (chartAt ℂ z z) h, ?_⟩
    rw [mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun (hL.fderiv.symm.trans h1) h).symm
  exact ⟨φ, Θ, ⟨hΘ, hΘ', hpos, fun q hq => hφN.contMDiffAt (hNo.mem_nhds (hΘU hq).2),
    fun q hq => ⟨hφα _, (hN (hΘU hq).2).2⟩, hΘf⟩, hGz ▸ hΘz,
    fun q hq => interior_subset (hΘU hq).1⟩

/-- The quotient of two vectors is zero if and only if the first is zero. -/
theorem sectionRatio_eq_zero_iff {X : Type*} {f : X → M} {w v : X → EuclideanSpace ℝ (Fin 3)}
    {x : X} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : α (f x) (fun _ => w x) = 0 ∧ w x ≠ 0) (hv : α (f x) (fun _ => v x) = 0) :
    sectionRatio α J f w v x = 0 ↔ v x = 0 := by
  refine ⟨fun h0 => by_contra fun h1 => sectionRatio_ne_zero hα hJ hw.1 hw.2 hv h1 h0, fun h0 => ?_⟩
  rw [sectionRatio, h0, map_zero]

section Disc

variable (h : IsSectionChart α J ψ φ Θ) (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) {ζ : ℂ} {ε : ℝ}
  (hε : 0 < ε) {Δ : ℂ → ℝ × M} (hΔ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Δ)
  (hΔΘ : ∀ w ∈ ball (0 : ℂ) 1, Δ w ∈ Θ.source ∧ Θ (Δ w) = (0, ζ + ε * w))
include h hα hJ hψ hε hΔ hΔΘ

/-- **The sign of an intersection** with the disc where the first coordinate is zero. -/
theorem IsSectionChart.intersectionSign_eq {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M} {z : D}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g z) (h0 : ψ (g z).2 = 0) (hz : g z = Δ 0) :
    intersectionSign α g Δ z 0 = zeroSign α (fun z => (g z).2) (fun z => ψ (g z).2) z := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgΘ : g z ∈ Θ.source := hz ▸ (hΔΘ 0 h00).1
  obtain ⟨L, hL, hLs⟩ := exists_hasFDerivAt_sectionRatio hα hJ (f := fun z => (g z).2)
    (w := fun z => φ (g z).2) (s := fun z => ψ (g z).2)
    ((h.contMDiffAt _ hgΘ).continuousAt.comp (f := fun z => (g z).2) hg.continuousAt.snd)
    (h.ne_zero _ hgΘ).1 (h.ne_zero _ hgΘ).2
    ((hψ _).comp z (f := fun z => (g z).2) (contMDiffAt_snd.comp z hg)) h0
  have hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => ζ - (Θ (g z)).2) z :=
    contMDiffAt_const.sub (contDiff_snd.contMDiff.contMDiffAt.comp z
      ((h.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds hgΘ)).comp z hg))
  have h1 := jacobianSign_triangular (r := (z, (0 : ℂ)))
    (g := sectionRatio α J (fun z => (g z).2) (fun z => φ (g z).2) fun z => ψ (g z).2) hε hL
      ((contDiffAt_comp_chartAt_symm hb).differentiableAt (by simp))
  rw [← hLs, ← h1, ← jacobianSign_coordinates h.contMDiffOn h.contMDiffOn_symm h.volume_pos
    (r := (z, 0)) (hg.of_le (by simp)) (hΔ.contMDiffAt.of_le (by simp)) hz hgΘ]
  refine isOrientedAtlas_pairChart.jacobianSign_congr ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem h00),
    (hg.continuousAt.comp_of_eq continuousAt_fst rfl).eventually
      (Θ.open_source.eventually_mem hgΘ)] with r hr hr'
  rw [(hΔΘ _ hr).2]
  exact Prod.ext ((zero_sub _).trans (congrArg Neg.neg (h.fst_eq _ hr'))) (add_sub_right_comm ..)

/-- **The zeros along a surface** are counted by the intersections with the disc. -/
theorem IsSectionChart.hasZeroCount [CompactSpace M] [T2Space M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {u : Parametrisation M} (hu : IsFramedSurface α ψ u)
    {O : Set u.Domain} (hO : IsOpen O) (hOu : O ⊆ u.interior)
    (hc : IsCompact {z ∈ O | ψ (u.map z).2 = 0}) {a : ℝ}
    (hB : ∀ z ∈ O, ψ (u.map z).2 = 0 → raise (-a) (u.map z) ∈
      Θ.source ∩ Θ ⁻¹' {p | ‖ζ - p.2‖ < ε}) {n : ℤ}
    (hn : HasIntersectionNumber α (O ×ˢ ball 0 1) u.map (fun w => raise a (Δ w)) n) :
    HasZeroCount α ψ u O n := by
  classical
  obtain ⟨hm, hC, hT, hs, -⟩ := id hu
  let g (z : u.Domain) : ℝ × M := raise (-a) (u.map z)
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g u.interior := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + -a :=
      (contDiff_id.add contDiff_const).contMDiff
    refine ((h1.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hs)).prodMk
      (contMDiff_snd.comp_contMDiffOn hs)).congr fun z _ => ?_
    first
      | rfl
      | exact Prod.ext (add_comm _ _) rfl
  let f (z : u.Domain) : M := (u.map z).2
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f u.interior := contMDiff_snd.comp_contMDiffOn hs
  have hfψ := hψ.comp_contMDiffOn hf
  let V : Set u.Domain := O ∩ g ⁻¹' (Θ.source ∩ Θ ⁻¹' {p | ‖ζ - p.2‖ < ε})
  have hV : IsOpen V := (hg.continuousOn.mono hOu).isOpen_inter_preimage hO
    (Θ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const))
  have hVu : V ⊆ u.interior := inter_subset_left.trans hOu
  have hcV : {z ∈ O | ψ (f z) = 0} ⊆ V := fun z hz => ⟨hz.1, hB z hz.1 hz.2⟩
  obtain ⟨K, hK, hcK, hKV⟩ := exists_compact_between hc hV hcV
  obtain ⟨s, L, hL, hLV, hs', hsα, hsL, hfin, hsign⟩ := exists_zeroSign_ne_zero hα hJ hV
    (hf.mono hVu) (hfψ.mono hVu) (fun z _ => hψα (f z)) hK hKV fun z hz h0 =>
      hz.2 (hcK ⟨hz.1.1, h0⟩)
  let r (s : u.Domain → EuclideanSpace ℝ (Fin 3)) : u.Domain → ℂ :=
    sectionRatio α J f (fun z => φ (f z)) s
  have hφ (z) (hz : z ∈ V) : α (f z) (fun _ => φ (f z)) = 0 ∧ φ (f z) ≠ 0 := h.ne_zero (g z) hz.2.1
  have hφs (z) (hz : z ∈ V) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, φ (f z)⟩ : TangentBundle (𝓡 3) M)) z :=
    (h.contMDiffAt (g z) hz.2.1).comp z (hf.contMDiffAt (u.isOpen_interior.mem_nhds (hVu hz)))
  have hr0 (s) (hs : ∀ z ∈ V, α (f z) (fun _ => s z) = 0) (z) (hz : z ∈ V) :
      r s z = 0 ↔ s z = 0 :=
    sectionRatio_eq_zero_iff (f := f) (w := fun z => φ (f z)) hα hJ (hφ z hz) (hs z hz)
  have hΘg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => Θ (g z)) V :=
    h.contMDiffOn.comp (hg.mono hVu) fun z hz => hz.2.1
  have hrs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (r s) V := fun z hz =>
    contMDiffWithinAt_planeCoord hα hJ (f := f) (hφs z hz).contMDiffWithinAt (hs' z hz)
      (hφ z hz).1 (hφ z hz).2
  have hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => ζ - (Θ (g z)).2) V :=
    contMDiffOn_const.sub (contDiff_snd.contMDiff.comp_contMDiffOn hΘg)
  have hΘ1 : ContinuousOn (fun z => (Θ (g z)).1) V := hΘg.continuousOn.fst
  have hΘr (z) (hz : z ∈ V) : (Θ (g z)).1 = r (fun z => ψ (f z)) z := h.fst_eq (g z) hz.2.1
  have hr (z) (hz : z ∈ V \ (L ∪ {z ∈ O | ψ (f z) = 0})) :
      r s z = (Θ (g z)).1 ∧ (Θ (g z)).1 ≠ 0 := by
    rw [hΘr z hz.1]
    refine ⟨?_, fun h0 => hz.2 (.inr ⟨hz.1.1, (hr0 _ (fun z _ => hψα (f z)) z hz.1).1 h0⟩)⟩
    have h1 := hsL z ⟨hz.1, fun h => hz.2 (.inl h)⟩
    simp only [r, sectionRatio, h1]
  have hZ : (hfin.toFinset : Set u.Domain) = {z ∈ V | r s z = 0} := by
    ext z
    simpa using fun hz => (hr0 s hsα z hz).symm
  have hn' (z) (hz : z ∈ hfin.toFinset) : zeroSign α f s z ≠ 0 ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (r s ∘ (chartAt ℂ z).symm) L (chartAt ℂ z z) ∧
        SignType.sign L.det = zeroSign α f s z := by
    obtain ⟨hzV, hz0⟩ := hfin.mem_toFinset.1 hz
    exact ⟨hsign z hzV hz0, exists_hasFDerivAt_sectionRatio hα hJ (f := f) (w := fun z => φ (f z))
      (hφs z hzV).continuousAt (hφ z hzV).1 (hφ z hzV).2 (hs'.contMDiffAt (hV.mem_nhds hzV)) hz0⟩
  have hΩ := hV.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1))
  have heq : EqOn (fun q : u.Domain × ℂ => (-(Θ (g q.1)).1, ζ - (Θ (g q.1)).2 + ε * q.2))
      (fun q => Θ (Δ q.2) - Θ (g q.1)) (V ×ˢ ball 0 1) := fun q hq => by
    dsimp only
    rw [(hΔΘ _ hq.2).2]
    exact Prod.ext (zero_sub _).symm (add_sub_right_comm ..).symm
  have hcont : ContinuousOn (fun q : u.Domain × ℂ => Θ (Δ q.2) - Θ (g q.1)) (V ×ˢ ball 0 1) :=
    (Θ.continuousOn.comp (hΔ.continuous.comp_continuousOn continuousOn_snd)
      fun q hq => (hΔΘ _ hq.2).1).sub (hΘg.continuousOn.comp continuousOn_fst fun q hq => hq.1)
  have h1 := isOrientedAtlas_pairChart.hasZeroNumber_of_subset hΩ hΩ (hcont.congr heq) hcont
    (hasZeroNumber_triangular hV (hL.union hc) (union_subset hLV hcV) hΘ1 hrs hb hr hε
      (fun z hz => hz.2.2) hZ hn') (fun q hq _ => hq) (fun q hq _ => hq)
        (heq.mono inter_subset_left)
  have h2 := (hasIntersectionNumber_of_coordinates h.contMDiffOn h.contMDiffOn_symm h.volume_pos hα
    hV isOpen_univ hΩ (prod_mono le_rfl (subset_univ _)) (hg.mono hVu) hΔ.contMDiffOn
    (fun q hq => ⟨hq.1.2.1, (hΔΘ _ hq.2).1⟩) h1).mono (prod_mono inter_subset_left le_rfl)
    fun q hq (h2 : g q.1 = Δ q.2) => by
      obtain ⟨h3, h4⟩ := hΔΘ _ hq.2
      rw [← h2] at h3 h4
      have h5 := (h.fst_eq _ h3).symm.trans (congrArg Prod.fst h4)
      exact ⟨hcV ⟨hq.1, (sectionRatio_eq_zero_iff (f := id) hα hJ (h.ne_zero _ h3) (hψα _)).1 h5⟩,
        hq.2⟩
  have hΔa : (fun w => raise (-a) (raise a (Δ w))) = Δ :=
    funext fun w => Prod.ext (by simp [raise]) rfl
  have h3 : HasIntersectionNumber α (O ×ˢ ball 0 1) g (fun w => raise (-a) (raise a (Δ w))) n :=
    hn.raise (-a)
  rw [hΔa] at h3
  obtain rfl := h3.unique hα he (hO.prod isOpen_ball) (((hg.continuousOn.mono hOu).comp
    continuousOn_fst fun q hq => hq.1).prodMk (hΔ.continuous.comp continuous_snd).continuousOn) h2
  let S (z : u.Domain) : EuclideanSpace ℝ (Fin 3) := if z ∈ V then s z else ψ (f z)
  have hSψ (z) (hz : z ∉ L) : S z = ψ (f z) := by
    by_cases h4 : z ∈ V
    · exact (if_pos h4).trans (hsL z ⟨h4, hz⟩)
    · exact if_neg h4
  have hSs (z) (hz : z ∈ V) : S =ᶠ[𝓝 z] s := (hV.eventually_mem hz).mono fun z hz => if_pos hz
  have hSz {z} (hz : z ∈ hfin.toFinset) : zeroSign α f S z = zeroSign α f s z :=
    zeroSign_congr (hSs z (hfin.mem_toFinset.1 hz).1)
  refine ⟨S, L, hL, hLV.trans inter_subset_left, fun z hz => ContMDiffAt.contMDiffWithinAt ?_,
    fun z hz => ?_, fun z hz => hSψ z hz.2, hfin.toFinset, ?_, fun z hz => ?_,
    Finset.sum_congr rfl fun z hz => hSz hz⟩
  · by_cases h4 : z ∈ L
    · refine (hs'.contMDiffAt (hV.mem_nhds (hLV h4))).congr_of_eventuallyEq ?_
      filter_upwards [hSs z (hLV h4)] with z' hz'
      exact congrArg (fun v => (⟨f z', v⟩ : TangentBundle (𝓡 3) M)) hz'
    · refine (hfψ.contMDiffAt (u.isOpen_interior.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds h4] with z' hz'
      exact congrArg (fun v => (⟨f z', v⟩ : TangentBundle (𝓡 3) M)) (hSψ z' hz')
  · by_cases h4 : z ∈ V
    · rw [(hSs z h4).eq_of_nhds]
      exact hsα z h4
    · rw [show S z = ψ (f z) from if_neg h4]
      exact hψα _
  · ext z
    rw [hfin.coe_toFinset]
    constructor
    · exact fun h4 => ⟨h4.1.1, (if_pos h4.1).trans h4.2⟩
    · intro h4
      have h5 : z ∈ V := by_contra fun h5 => h5 (hcV ⟨h4.1, (if_neg h5).symm.trans h4.2⟩)
      exact ⟨h5, (if_pos h5).symm.trans h4.2⟩
  · exact (hSz hz).trans_ne (hn' z hz).1

end Disc

/-- **Intersections with a disc** count the zeros of a section along surfaces near a transverse zero
along a curve. -/
theorem exists_disc_of_zeroSign_ne_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {v : Parametrisation M} (hv : v.IsCurve α J) {z : v.Domain}
    (hz : z ∈ v.interior) (h0 : ψ (v.map z).2 = 0)
    (hs : zeroSign α (fun z => (v.map z).2) (fun z => ψ (v.map z).2) z ≠ 0) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 (v.map z)) :
    ∃ (B : Set (ℝ × M)) (D : ℂ → ℝ × M), IsOpen B ∧ v.map z ∈ B ∧ B ⊆ W ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = v.map z ∧ InjOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (W ∩ {q | ψ q.2 = 0}) ∧ intersectionSign α v.map D z 0 =
        zeroSign α (fun z => (v.map z).2) (fun z => ψ (v.map z).2) z ∧
      ∀ (a : ℝ) (u : Parametrisation M) (O : Set u.Domain) (n : ℤ), IsFramedSurface α ψ u →
        IsOpen O → O ⊆ u.interior → IsCompact {z ∈ O | ψ (u.map z).2 = 0} →
        (∀ z ∈ O, ψ (u.map z).2 = 0 → raise (-a) (u.map z) ∈ B) →
          HasIntersectionNumber α (O ×ˢ ball 0 1) u.map (fun w => raise a (D w)) n →
            HasZeroCount α ψ u O n := by
  obtain ⟨-, hT, -, hm, hsm, -⟩ := id hv
  have hg := hsm.contMDiffAt (v.isOpen_interior.mem_nhds hz)
  obtain ⟨φ, Θ, h, hzΘ, hΘW⟩ := exists_isSectionChart hα hJ hψ hg h0 hs hW
  let ζ : ℂ := (Θ (v.map z)).2
  have hΘz : Θ (v.map z) = (0, ζ) := Prod.ext ((h.fst_eq _ hzΘ).trans
    ((sectionRatio_eq_zero_iff (f := id) hα hJ (h.ne_zero _ hzΘ) (hψα _)).2 h0)) rfl
  obtain ⟨ε, hε, hεΘ⟩ := Metric.isOpen_iff.1 Θ.open_target _ (Θ.map_source hzΘ)
  obtain ⟨ρ, hρ, hρ2, hρ1⟩ := exists_contDiff_eventuallyEq_id (isOpen_ball (x := (0 : ℂ)) (ε := 2))
    (closedBall_subset_ball one_lt_two)
  have hε2 := half_pos hε
  let δ (w : ℂ) : ℂ × ℂ := (0, ζ + (ε / 2 : ℝ) * ρ w)
  have hδ (w : ℂ) : δ w ∈ Θ.target := by
    refine hεΘ ?_
    rw [hΘz, mem_ball, Prod.dist_eq, dist_self, dist_self_add_left, norm_mul,
      Complex.norm_of_nonneg hε2.le]
    exact max_lt hε (by nlinarith [mem_ball_zero_iff.1 (hρ2 w)])
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun w => Θ.symm (δ w) :=
    h.contMDiffOn_symm.comp_contMDiff
      (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul hρ))).contMDiff hδ
  have hDΘ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
      Θ.symm (δ w) ∈ Θ.source ∧ Θ (Θ.symm (δ w)) = (0, ζ + (ε / 2 : ℝ) * w) := by
    refine ⟨Θ.map_target (hδ w), (Θ.right_inv (hδ w)).trans ?_⟩
    simp only [δ, (hρ1 w (mem_closedBall_zero_iff.1 hw)).eq_of_nhds, id]
  have hD0 : Θ.symm (δ 0) = v.map z := by
    obtain ⟨h1, h2⟩ := hDΘ 0 (mem_closedBall_self zero_le_one)
    exact Θ.injOn h1 hzΘ (by rw [h2, hΘz, mul_zero, add_zero])
  refine ⟨Θ.source ∩ Θ ⁻¹' {p | ‖ζ - p.2‖ < ε / 2}, fun w => Θ.symm (δ w),
    Θ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const), ⟨hzΘ, ?_⟩,
    inter_subset_left.trans hΘW, hD, hD0, fun w hw w' hw' hww => ?_, fun w hw => ?_,
    h.intersectionSign_eq hα hJ hψ hε2 hD (fun w hw => hDΘ w (ball_subset_closedBall hw)) hg h0
      hD0.symm, fun a u O n hu hO hOu hc hB hn => h.hasZeroCount hα hJ hψ hε2 hD
        (fun w hw => hDΘ w (ball_subset_closedBall hw)) he hψα hu hO hOu hc hB hn⟩
  · exact (congrArg norm (sub_self ζ)).trans_lt (norm_zero.trans_lt hε2)
  · have h1 := (hDΘ w hw).2.symm.trans ((congrArg Θ hww).trans (hDΘ w' hw').2)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε2.ne')
      (add_left_cancel (congrArg Prod.snd h1))
  · obtain ⟨h1, h2⟩ := hDΘ w hw
    exact ⟨hΘW h1, (sectionRatio_eq_zero_iff (f := id) hα hJ (h.ne_zero _ h1) (hψα _)).1
      ((h.fst_eq _ h1).symm.trans (congrArg Prod.fst h2))⟩

end EmbeddedContact
