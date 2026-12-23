import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Feet
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.FamilyImage

/-!
# Images of banded families

Maps along the fibres, smooth and injective with injective derivatives on the strata of a banded
family, which respect supports, reflections, moves along the radial lines and projections, carry
it to a banded family.  Being banded is local in the parameters.

## Main results

* `IsFibrewiseSubmanifold.image_injOn`: the image of one stratum.
* `StrataCoords.IsBanded.image`: the image of a banded family.
* `StrataCoords.IsBanded.of_locally`: locality in the parameters.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Type}
  [TopologicalSpace P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The derivative along the fibre carries the tangent space of a member into that of the image. -/
theorem map_tangent_le {Φ : E × P → E'} {W : Set (E × P)} (hΦ : IsSmoothAlongFibres Φ W)
    {T : Set (E × P)} {S : Set (E' × P)} (hTS : ∀ q ∈ T, (Φ q, q.2) ∈ S) {q : E × P}
    (hq : q ∈ W) :
    (StrataCoords.tangent T q).map (fibreDeriv Φ q).toLinearMap ≤
      StrataCoords.tangent S (Φ q, q.2) := by
  rw [StrataCoords.tangent, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine tangentConeAt_mono ?_ ((hΦ.hasFDerivAt hq).hasFDerivWithinAt.mapsTo_tangent_cone hv)
  rintro _ ⟨e, he, rfl⟩
  exact hTS (e, q.2) he

variable [T2Space P] [LocallyCompactSpace P] {d : ℕ} {T : Set (E × P)} {D : Set P}
  {Φ : E × P → E'}

/-- **Images of fibrewise submanifolds.** A family compact over the compact sets of an open set of
parameters goes to a fibrewise submanifold under a map along the fibres which is injective on
every member with injective derivatives on the tangent spaces, and these go onto those of the
image. -/
theorem _root_.Canon.Bordism.IsFibrewiseSubmanifold.image_injOn
    (hT : IsFibrewiseSubmanifold d T) (hD : IsOpen D) (hdom : ∀ q ∈ T, q.2 ∈ D)
    (hcpt : ∀ K ⊆ D, IsCompact K → IsCompact (T ∩ Prod.snd ⁻¹' K))
    (hΦ : IsSmoothAlongFibres Φ (Prod.snd ⁻¹' D)) (hinj : InjOn (fun q ↦ (Φ q, q.2)) T)
    (hd : ∀ q ∈ T, InjOn (fibreDeriv Φ q) (StrataCoords.tangent T q)) :
    IsFibrewiseSubmanifold d ((fun q ↦ (Φ q, q.2)) '' T) ∧
      ∀ q ∈ T, StrataCoords.tangent ((fun q ↦ (Φ q, q.2)) '' T) (Φ q, q.2) =
        (StrataCoords.tangent T q).map (fibreDeriv Φ q).toLinearMap := by
  have hsub : IsFibrewiseSubmanifold d ((fun q ↦ (Φ q, q.2)) '' T) := by
    rintro _ ⟨q₀, hq₀, rfl⟩
    obtain ⟨Ψ, L, hqΨ, hL, hΨ2, hΨs, hΨi, hΨm⟩ := hT q₀ hq₀
    obtain ⟨π₀, hπ₀⟩ := L.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype L)
    let π : E →L[ℝ] L := LinearMap.toContinuousLinearMap π₀
    have hπ : ∀ v : L, π v = v := fun v ↦ DFunLike.congr_fun hπ₀ v
    let c : L × P → E × P := fun x ↦ ((x.1 : E), x.2)
    have hc : Continuous c :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    let p : L × P → E := fun x ↦ (Ψ.symm (c x)).1
    let O : Set (L × P) := c ⁻¹' Ψ.target ∩ Prod.snd ⁻¹' D
    have hO : IsOpen O := (Ψ.open_target.preimage hc).inter (hD.preimage continuous_snd)
    have hp : IsSmoothAlongFibres p O :=
      (hΨi.comp_right Ψ.open_target L.subtypeL).mono fun x hx ↦ hx.1
    have hpsymm : ∀ x ∈ O, Ψ.symm (c x) = (p x, x.2) := fun x hx ↦ Prod.ext rfl (by
      have := hΨ2 _ (Ψ.map_target hx.1)
      rw [Ψ.right_inv hx.1] at this
      exact this.symm)
    have hpT : ∀ x ∈ O, (p x, x.2) ∈ T := fun x hx ↦ by
      rw [← hpsymm x hx, hΨm _ (Ψ.map_target hx.1), Ψ.right_inv hx.1]
      exact x.1.2
    have hg : IsSmoothAlongFibres (fun x ↦ Φ (p x, x.2)) O :=
      hΦ.comp hp hO (hD.preimage continuous_snd) fun x hx ↦ hx.2
    set x₀ : L × P := (π (Ψ q₀).1, q₀.2)
    have hcx₀ : c x₀ = Ψ q₀ :=
      Prod.ext (congrArg Subtype.val (hπ ⟨_, (hΨm q₀ hqΨ).1 hq₀⟩)) (hΨ2 q₀ hqΨ).symm
    have hx₀ : x₀ ∈ O := ⟨by
      show c x₀ ∈ Ψ.target
      rw [hcx₀]
      exact Ψ.map_source hqΨ, hdom q₀ hq₀⟩
    have hpx₀ : p x₀ = q₀.1 := by
      show (Ψ.symm (c x₀)).1 = _
      rw [hcx₀, Ψ.left_inv hqΨ]
    have hdp : HasFDerivAt (fun l ↦ p (l, x₀.2)) (fibreDeriv p x₀) x₀.1 := hp.hasFDerivAt hx₀
    have hmem : ∀ᶠ l in 𝓝 x₀.1, (l, x₀.2) ∈ O :=
      (hO.preimage (Continuous.prodMk_left x₀.2)).mem_nhds hx₀
    have hgd : fibreDeriv (fun x ↦ Φ (p x, x.2)) x₀ =
        (fibreDeriv Φ q₀).comp (fibreDeriv p x₀) := by
      have hdΦ : HasFDerivAt (fun e ↦ Φ (e, x₀.2)) (fibreDeriv Φ q₀) (p x₀) := by
        rw [hpx₀]
        exact hΦ.hasFDerivAt (q := q₀) (hdom q₀ hq₀)
      exact (HasFDerivAt.comp (g := fun e ↦ Φ (e, x₀.2)) x₀.1 hdΦ hdp).fderiv
    have hpinj : Function.Injective (fibreDeriv p x₀) := by
      refine injective_of_comp_eq (f' := fun e ↦ (Ψ (e, x₀.2)).1) (ι := L.subtypeL)
        Subtype.val_injective hdp (hΨs.hasFDerivAt (q := (p x₀, x₀.2)) ?_)
        (hmem.mono fun l hl ↦ ?_)
      · rw [← hpsymm x₀ hx₀]
        exact Ψ.map_target hx₀.1
      · show (Ψ (p (l, x₀.2), x₀.2)).1 = l
        rw [← hpsymm (l, x₀.2) hl, Ψ.right_inv hl.1]
    have hginj : Function.Injective (fibreDeriv (fun x ↦ Φ (p x, x.2)) x₀) := by
      have htan : ∀ v, fibreDeriv p x₀ v ∈ StrataCoords.tangent T q₀ := fun v ↦ by
        have h' := mem_span_tangentConeAt_of_map (M := {e | (e, x₀.2) ∈ T}) hdp
          (hmem.mono fun l hl ↦ hpT _ hl) v
        rwa [show p (x₀.1, x₀.2) = q₀.1 from hpx₀] at h'
      rw [hgd]
      exact fun v w hvw ↦ hpinj (hd q₀ hq₀ (htan v) (htan w) hvw)
    have h := exists_chart_of_parametrisation hO hg hx₀ hginj
      (S := (fun q ↦ (Φ q, q.2)) '' T) (fun x hx ↦ ⟨_, hpT x hx, rfl⟩) fun O' hO' ↦ ?_
    · obtain ⟨Θ, L', h1, h2, h3⟩ := h
      refine ⟨Θ, L', ?_, h2.trans hL, h3⟩
      rwa [hpx₀] at h1
    -- the points of the image near the point come from nearby
    let q' : E × P → L × P := fun z ↦ (π (Ψ z).1, z.2)
    let W₁ : Set (E × P) := Ψ.source ∩ q' ⁻¹' interior O'
    have hW₁ : IsOpen W₁ :=
      ((π.continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn Ψ.continuousOn)).prodMk
          continuous_snd.continuousOn).isOpen_inter_preimage Ψ.open_source isOpen_interior
    obtain ⟨K, hK, hKD, hKc⟩ := local_compact_nhds (hD.mem_nhds (hdom q₀ hq₀))
    have hC : IsClosed ((fun z ↦ (Φ z, z.2)) '' (T ∩ Prod.snd ⁻¹' K ∩ W₁ᶜ)) :=
      (((hcpt K hKD hKc).inter_right hW₁.isClosed_compl).image_of_continuousOn
        ((hΦ.continuousOn.mono fun z hz ↦ hKD hz.1.2).prodMk
          continuous_snd.continuousOn)).isClosed
    have hnot : (Φ q₀, q₀.2) ∉ (fun z ↦ (Φ z, z.2)) '' (T ∩ Prod.snd ⁻¹' K ∩ W₁ᶜ) := by
      rintro ⟨z, ⟨⟨hz, -⟩, hzW⟩, he⟩
      obtain rfl := hinj hz hq₀ he
      exact hzW ⟨hqΨ, mem_interior_iff_mem_nhds.2 hO'⟩
    rw [show Φ (p x₀, x₀.2) = Φ q₀ by rw [hpx₀]]
    filter_upwards [hC.isOpen_compl.mem_nhds hnot,
      continuous_snd.continuousAt.preimage_mem_nhds (x := (Φ q₀, q₀.2)) hK] with y hy hyK
    rintro ⟨z, hz, rfl⟩
    have hzW : z ∈ W₁ := by_contra fun h' ↦ hy ⟨z, ⟨⟨hz, hyK⟩, h'⟩, rfl⟩
    refine ⟨π (Ψ z).1, interior_subset hzW.2, ?_⟩
    have hcz : c (π (Ψ z).1, z.2) = Ψ z :=
      Prod.ext (congrArg Subtype.val (hπ ⟨_, (hΨm z hzW.1).1 hz⟩)) (hΨ2 z hzW.1).symm
    show Φ ((Ψ.symm (c (π (Ψ z).1, z.2))).1, z.2) = Φ z
    rw [hcz, Ψ.left_inv hzW.1]
  refine ⟨hsub, fun q hq ↦ (Submodule.eq_of_le_of_finrank_le
    (map_tangent_le hΦ (T := T) (S := (fun q ↦ (Φ q, q.2)) '' T)
      (fun q hq ↦ ⟨q, hq, rfl⟩) (hdom q hq)) ?_).symm⟩
  let A := (fibreDeriv Φ q).toLinearMap.domRestrict (StrataCoords.tangent T q)
  have hA : Function.Injective A := fun v w h ↦ Subtype.ext (hd q hq v.2 w.2 h)
  refine (hsub.finrank_span_tangentConeAt (p := (Φ q, q.2)) ⟨q, hq, rfl⟩).le.trans ?_
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hA]
  exact (hT.finrank_span_tangentConeAt hq).ge

namespace StrataCoords

variable {k : ℕ} {B : StrataCoords E k} {B' : StrataCoords E' k} {d : Fin (k + 1) → ℕ}
  {T : Fin (k + 1) → Set (E × P)} {ε ε' : P → ℝ} {Φ : Fin (k + 1) → E × P → E'}

/-- **Images of banded families.** Maps along the fibres which are injective with injective
derivatives on the strata and respect the supports and the bands carry a banded family to a
banded family. -/
theorem IsBanded.image (h : B.IsBanded d T D ε) (hε : ContinuousOn ε' D)
    (hpos : ∀ s ∈ D, 0 < ε' s) (hΦ : ∀ j, IsSmoothAlongFibres (Φ j) (Prod.snd ⁻¹' D))
    (hinj : ∀ j, InjOn (fun q ↦ (Φ j q, q.2)) (T j))
    (hd : ∀ j, ∀ q ∈ T j, InjOn (fibreDeriv (Φ j) q) (tangent (T j) q))
    (hsupp : ∀ j, ∀ q ∈ T j, B'.proj j (Φ j q) = Φ j q)
    (hflip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ T j,
      Φ j (B.flip i q.1, q.2) = B'.flip i (Φ j q))
    (hrad : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ T j,
      |B'.radial i (Φ j q)| < ε' q.2 → |B.radial i q.1| < ε q.2)
    (hproj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ T j,
      |B.radial i q.1| < ε q.2 → Φ i.succ (B.proj i.succ q.1, q.2) = B'.proj i.succ (Φ j q))
    (hslide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ T j,
      |B.radial i q.1| < ε q.2 → ∀ a : ℝ, |a| < ε' q.2 →
        |a| < ε q.2 ∧ Φ j (B.slide i a q.1, q.2) = B'.slide i a (Φ j q)) :
    B'.IsBanded d (fun j ↦ (fun q ↦ (Φ j q, q.2)) '' T j) D ε' := by
  have hsub := fun j ↦ (h.submanifold j).image_injOn h.isOpen_dom (h.dom j)
    (h.compact j) (hΦ j) (hinj j) (hd j)
  refine ⟨⟨?_, fun j ↦ (hsub j).1, ?_, ?_, ?_, ?_, ?_⟩, h.isOpen_dom, hε, hpos,
    fun j K hKD hK ↦ ?_⟩
  · rintro j _ ⟨q, hq, rfl⟩
    exact h.dom j q hq
  · rintro j _ ⟨q, hq, rfl⟩
    exact hsupp j q hq
  · rintro i j hij _ ⟨q, hq, rfl⟩
    exact ⟨_, h.flip_mem i j hij q hq, Prod.ext (hflip i j hij q hq) rfl⟩
  · rintro i j hij _ ⟨q, hq, rfl⟩ hb
    have hb' := hrad i j hij q hq hb
    exact ⟨_, h.proj_mem i j hij q hq hb', Prod.ext (hproj i j hij q hq hb') rfl⟩
  · rintro i j hij _ ⟨q, hq, rfl⟩ hb a ha
    have hb' := hrad i j hij q hq hb
    obtain ⟨ha', he⟩ := hslide i j hij q hq hb' a ha
    exact ⟨_, h.slide_mem i j hij q hq hb' a ha', Prod.ext he rfl⟩
  · rintro i j hij _ ⟨q, hq, rfl⟩ hb
    have hb' := hrad i j hij q hq hb
    have hq' := h.proj_mem i j hij q hq hb'
    show (tangent _ (Φ j q, q.2)).map _ = tangent _ (B'.proj i.succ (Φ j q), q.2)
    rw [← hproj i j hij q hq hb', (hsub j).2 q hq, (hsub i.succ).2 _ hq',
      ← h.submersive i j hij q hq hb', ← Submodule.map_comp, ← Submodule.map_comp]
    refine SetLike.coe_injective ?_
    rw [Submodule.map_coe, Submodule.map_coe]
    refine Set.EqOn.image_eq (LinearMap.eqOn_span' fun v hv ↦ ?_)
    -- near the point the two composites agree on the member
    have hband : {e : E | |B.radial i e| < ε q.2} ∈ 𝓝 q.1 :=
      (isOpen_lt (B.radial i).continuous.abs continuous_const).mem_nhds hb'
    let M : Set E := {e | (e, q.2) ∈ T j} ∩ {e | |B.radial i e| < ε q.2}
    have hv' : v ∈ tangentConeAt ℝ M q.1 := by
      rwa [tangentConeAt_congr (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hband))]
    have h1 : HasFDerivWithinAt (fun e ↦ B'.proj i.succ (Φ j (e, q.2)))
        ((B'.proj i.succ).comp (fibreDeriv (Φ j) q)) M q.1 :=
      ((B'.proj i.succ).hasFDerivAt.comp q.1
        ((hΦ j).hasFDerivAt (h.dom j q hq))).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun e ↦ Φ i.succ (B.proj i.succ e, q.2))
        ((fibreDeriv (Φ i.succ) (B.proj i.succ q.1, q.2)).comp (B.proj i.succ)) M q.1 :=
      (HasFDerivAt.comp (g := fun e ↦ Φ i.succ (e, q.2)) q.1
        ((hΦ i.succ).hasFDerivAt (q := (B.proj i.succ q.1, q.2)) (h.dom j q hq))
        (B.proj i.succ).hasFDerivAt).hasFDerivWithinAt
    have h3 := h2.congr (f₁ := fun e ↦ B'.proj i.succ (Φ j (e, q.2)))
      (fun e he ↦ (hproj i j hij (e, q.2) he.1 he.2).symm) (hproj i j hij q hq hb').symm
    exact h1.unique_on h3 hv'
  · convert (h.compact j K hKD hK).image_of_continuousOn
      (((hΦ j).continuousOn.mono fun z hz ↦ hKD hz.2).prodMk continuous_snd.continuousOn) using 1
    refine Set.ext fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      exact ⟨q, ⟨hq, hy⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hy⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, hy⟩

omit [T2Space P] [LocallyCompactSpace P] in
/-- A banded family is banded with every smaller positive width. -/
theorem IsBanded.mono_width {ε' : P → ℝ} (h : B.IsBanded d T D ε) (hε : ContinuousOn ε' D)
    (hpos : ∀ s ∈ D, 0 < ε' s) (hle : ∀ s ∈ D, ε' s ≤ ε s) : B.IsBanded d T D ε' where
  isOpen_dom := h.isOpen_dom
  continuous_width := hε
  width_pos := hpos
  dom := h.dom
  submanifold := h.submanifold
  compact := h.compact
  support := h.support
  flip_mem := h.flip_mem
  proj_mem i j hij q hq hb := h.proj_mem i j hij q hq (hb.trans_le (hle _ (h.dom j q hq)))
  slide_mem i j hij q hq hb a ha := h.slide_mem i j hij q hq (hb.trans_le (hle _ (h.dom j q hq)))
    a (ha.trans_le (hle _ (h.dom j q hq)))
  submersive i j hij q hq hb := h.submersive i j hij q hq (hb.trans_le (hle _ (h.dom j q hq)))

/-- A family banded near every parameter is banded. -/
theorem IsBanded.of_locally {S : Fin (k + 1) → Set (E × P)} (hD : IsOpen D)
    (hε : ContinuousOn ε D) (hpos : ∀ s ∈ D, 0 < ε s) (hdom : ∀ j, ∀ q ∈ S j, q.2 ∈ D)
    (h : ∀ s ∈ D, ∃ U, IsOpen U ∧ s ∈ U ∧
      B.IsBanded d (fun j ↦ S j ∩ Prod.snd ⁻¹' U) U ε) :
    B.IsBanded d S D ε := by
  choose U hU hsU hband using h
  have hslice : ∀ (j) (q : E × P) (s) (hs : s ∈ D), q.2 ∈ U s hs →
      tangent (S j ∩ Prod.snd ⁻¹' U s hs) q = tangent (S j) q := fun j q s hs hq ↦ by
    show Submodule.span ℝ _ = Submodule.span ℝ _
    rw [show {e | (e, q.2) ∈ S j ∩ Prod.snd ⁻¹' U s hs} = {e | (e, q.2) ∈ S j} from
      Set.ext fun e ↦ and_iff_left hq]
  refine ⟨⟨hdom, fun j ↦ IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_,
    ?_, ?_, ?_, ?_, ?_⟩, hD, hε, hpos, fun j K hKD hK ↦ ?_⟩
  · have hqD := hdom j q hq
    exact ⟨_, _, (hband _ hqD).submanifold j, ⟨hq, hsU _ hqD⟩,
      (hU _ hqD).preimage continuous_snd, hsU _ hqD,
      fun z hz ↦ ⟨fun hzS ↦ ⟨hzS, hz⟩, fun hzS ↦ hzS.1⟩⟩
  · intro j q hq
    exact (hband _ (hdom j q hq)).support j q ⟨hq, hsU _ (hdom j q hq)⟩
  · intro i j hij q hq
    exact ((hband _ (hdom j q hq)).flip_mem i j hij q ⟨hq, hsU _ (hdom j q hq)⟩).1
  · intro i j hij q hq hb
    exact ((hband _ (hdom j q hq)).proj_mem i j hij q ⟨hq, hsU _ (hdom j q hq)⟩ hb).1
  · intro i j hij q hq hb a ha
    exact ((hband _ (hdom j q hq)).slide_mem i j hij q ⟨hq, hsU _ (hdom j q hq)⟩ hb a ha).1
  · intro i j hij q hq hb
    have hs := hdom j q hq
    have h' := (hband _ hs).submersive i j hij q ⟨hq, hsU _ hs⟩ hb
    rwa [hslice j q _ hs (hsU _ hs),
      hslice i.succ (B.proj i.succ q.1, q.2) _ hs (hsU _ hs)] at h'
  · choose C hC hCU hCc using fun s : D ↦ local_compact_nhds ((hU s s.2).mem_nhds (hsU s s.2))
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun s : D ↦ interior (C s))
      (fun _ ↦ isOpen_interior)
      fun s hs ↦ mem_iUnion.2 ⟨⟨s, hKD hs⟩, mem_interior_iff_mem_nhds.2 (hC ⟨s, hKD hs⟩)⟩
    have heq : S j ∩ Prod.snd ⁻¹' K =
        ⋃ s ∈ t, (S j ∩ Prod.snd ⁻¹' U s s.2) ∩ Prod.snd ⁻¹' (K ∩ C s) := by
      refine Set.ext fun q ↦ ⟨fun ⟨hq, hqK⟩ ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨s, hs, hqC⟩ := mem_iUnion₂.1 (ht hqK)
        exact mem_iUnion₂.2 ⟨s, hs, ⟨hq, hCU s (interior_subset hqC)⟩, hqK,
          interior_subset hqC⟩
      · obtain ⟨s, -, ⟨hq', -⟩, hqK, -⟩ := mem_iUnion₂.1 hq
        exact ⟨hq', hqK⟩
    rw [heq]
    exact t.finite_toSet.isCompact_biUnion fun s _ ↦ (hband s s.2).compact j _
      (inter_subset_right.trans (hCU s)) (hK.inter_right (hCc s).isClosed)

end StrataCoords

end CobordismSingularities.StrataSmoothing
