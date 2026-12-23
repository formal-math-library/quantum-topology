/-
A band over a simple arc made transverse by twists of the surface.
-/
import Canon.Bridge.Proofs.MullerSkein.Collapse.EndTwist
import Canon.Bridge.Proofs.MullerSkein.SideArcPush
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.VerticalArcHeight

/-!
# A band over a simple arc made transverse by twists of the surface

The ends of a band over a simple arc may be tangent to the boundary. Twists about its end points
which fix the boundary carry it to an isotopic band with transverse ends. As they are
diffeomorphisms off the end points, an arc inside a face of a triangulation stays inside a face
of the moved triangulation.

## Main definitions and results

* `Canon.MarkedSurface.IsBoundaryTwist`: a twist of the surface fixed on the boundary and smooth
  off a set of its points;
* `Canon.MarkedSurface.exists_boundaryTwist_transverse`: twists making a band transverse at one
  point;
* `Canon.MarkedSurface.exists_boundaryTwist_transverse_ends`: at both ends;
* `Canon.MarkedSurface.IsBoundaryTwist.exists_homeomorph`: the last one on the complement.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {Q Q' : Set S.carrier} {τ τ' : ℝ → S.carrier → S.carrier}

/-- A continuous family of bijections of the surface from the identity, fixed on the boundary,
smooth and orientation-preserving off the set `Q`. -/
structure IsBoundaryTwist (Q : Set S.carrier) (τ : ℝ → S.carrier → S.carrier) : Prop where
  /-- The family is continuous. -/
  continuous : Continuous fun q : ℝ × S.carrier => τ q.1 q.2
  /-- Off `Q` it is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    (fun q : ℝ × S.carrier => τ q.1 q.2) {q | q.2 ∉ Q}
  /-- It starts at the identity. -/
  time_zero : ∀ x, τ 0 x = x
  /-- Each map is a bijection. -/
  bijective : ∀ u, Function.Bijective (τ u)
  /-- The boundary is fixed. -/
  apply_of_mem_boundary : ∀ u, ∀ x ∈ S.boundary, τ u x = x
  /-- Off `Q` the orientation is kept. -/
  preservesAt : ∀ u, ∀ x ∉ Q,
    (_root_.Manifold.Orientation.ofOther S.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther S.orientation) (τ u) x

namespace IsBoundaryTwist

variable (h : IsBoundaryTwist Q τ)
include h

/-- Only boundary points go to the boundary. -/
lemma mem_boundary_iff (u : ℝ) (x : S.carrier) : τ u x ∈ S.boundary ↔ x ∈ S.boundary :=
  ⟨fun hx => (h.bijective u).injective ((h.apply_of_mem_boundary u _ hx)) ▸ hx,
    fun hx => by rwa [h.apply_of_mem_boundary u x hx]⟩

/-- Off `Q` each map is smooth. -/
lemma contMDiffAt (u : ℝ) {x : S.carrier} (hQ : IsClosed Q) (hx : x ∉ Q) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (τ u) x :=
  (h.contMDiffOn.contMDiffAt ((hQ.isOpen_compl.preimage continuous_snd).mem_nhds
    (x := (u, x)) hx)).comp x
    (f := fun y : S.carrier => (u, y)) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Two twists follow one another. -/
lemma comp (h' : IsBoundaryTwist Q' τ') (hQ : IsClosed Q) (hQ' : IsClosed Q')
    (hb : Q' ⊆ S.boundary) :
    IsBoundaryTwist (Q ∪ Q') fun u => τ' u ∘ τ u := by
  have hout : ∀ u, ∀ x ∉ Q ∪ Q', τ u x ∉ Q' := fun u x hx hm => by
    have hxb := (h.mem_boundary_iff u x).1 (hb hm)
    rw [h.apply_of_mem_boundary u x hxb] at hm
    exact hx (.inr hm)
  refine ⟨h'.continuous.comp (continuous_fst.prodMk h.continuous), ?_, fun x => ?_,
    fun u => (h'.bijective u).comp (h.bijective u), fun u x hx => ?_, fun u x hx => ?_⟩
  · exact h'.contMDiffOn.comp (contMDiffOn_fst.prodMk (h.contMDiffOn.mono
      fun q (hq : q.2 ∉ Q ∪ Q') hm => hq (.inl hm))) fun q hq => hout q.1 q.2 hq
  · simp [h.time_zero, h'.time_zero]
  · simp [h.apply_of_mem_boundary u x hx, h'.apply_of_mem_boundary u x hx]
  · exact (h'.preservesAt u _ (hout u x hx)).comp (h.preservesAt u x fun hm => hx (.inl hm))
      ((h'.contMDiffAt u hQ' (hout u x hx)).mdifferentiableAt (by simp))
      ((h.contMDiffAt u hQ fun hm => hx (.inl hm)).mdifferentiableAt (by simp))

/-- The last map of a twist on an open set that misses `Q` and holds the interior. -/
theorem exists_homeomorph (hQ : IsClosed Q) {U : TopologicalSpace.Opens S.carrier}
    (hQU : ∀ x ∈ U, x ∉ Q) (hU : (U : Set S.carrier)ᶜ ⊆ S.boundary)
    {o' : _root_.Manifold.Orientation (𝓡∂ 2) U}
    (ho' : o'.Preserves (_root_.Manifold.Orientation.ofOther S.orientation) Subtype.val) :
    ∃ φ : U ≃ₜ U, (∀ x : U, (φ x : S.carrier) = τ 1 x) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ ∧ o'.Preserves o' φ := by
  set f : S.carrier → S.carrier := τ 1
  have hfc : Continuous f := h.continuous.comp (continuous_const.prodMk continuous_id)
  let e : S.carrier ≃ₜ S.carrier :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f (h.bijective 1))
  have hmem : ∀ x, x ∈ U ↔ e x ∈ U := fun x => by
    show x ∈ U ↔ f x ∈ U
    by_cases hx : x ∈ S.boundary
    · rw [show f x = x from h.apply_of_mem_boundary 1 x hx]
    · exact iff_of_true (not_not.1 fun hn => hx (hU hn))
        (not_not.1 fun hn => hx ((h.mem_boundary_iff 1 x).1 (hU hn)))
  let φ : U ≃ₜ U := e.subtype hmem
  have hval : ∀ x : U, (φ x : S.carrier) = f x := fun x => rfl
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ := fun x => by
    refine (ContMDiffAt.subtypeVal_comp_iff U φ x).1 ?_
    exact (h.contMDiffAt 1 hQ (hQU _ x.2)).comp x (contMDiff_subtype_val x)
  refine ⟨φ, hval, hsm, fun x => ?_⟩
  have hv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S.carrier) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  have h1 : o'.PreservesAt (_root_.Manifold.Orientation.ofOther S.orientation)
      ((Subtype.val : U → S.carrier) ∘ φ) x := by
    rw [show (Subtype.val : U → S.carrier) ∘ φ = f ∘ Subtype.val from funext hval]
    exact (h.preservesAt 1 x (hQU _ x.2)).comp (ho' x)
      ((h.contMDiffAt 1 hQ (hQU _ x.2)).mdifferentiableAt (by simp)) hv
  exact _root_.Manifold.Orientation.PreservesAt.of_comp_left (ho' (φ x)) h1
    ((contMDiff_subtype_val (n := ∞) (φ x)).mdifferentiableAt (by simp))
    ((hsm x).mdifferentiableAt (by simp))

end IsBoundaryTwist

variable {X : Set S.carrier} {a : ℝ × ℝ → S.carrier × ℝ}

open BoundaryBox BoundaryBox.EndGerm in
/-- Twists about one point which carry a band over a simple arc through tangles to a band with
transverse ends at this point, keeping transverse ends transverse. -/
theorem exists_boundaryTwist_transverse
    (hp : _root_.Skein.IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hv : ∀ q ∈ _root_.Skein.bandRect, (a q).1 = (a (q.1, 0)).1)
    (hinj : InjOn (fun t => (a (t, 0)).1) (Ioo 0 1)) {p : S.carrier} (hpb : p ∈ S.boundary) :
    ∃ τ, IsBoundaryTwist {p} τ ∧
      (∀ u, _root_.Skein.IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
        fun _ : Fin 1 => Prod.map (τ u) id ∘ a) ∧
      _root_.Skein.IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun _ : ℝ => fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S.carrier × ℝ))
        (fun u => fun _ : Fin 1 => Prod.map (τ u) id ∘ a) ∧
      ∀ b, ((a (endParam b, 0)).1 = p ∨ endVelocity S (fun t => (a (t, 0)).1) b 0 ≠ 0) →
        endVelocity S (fun t => τ 1 (a (t, 0)).1) b 0 ≠ 0 := by
  classical
  set γ : ℝ → S.carrier := fun t => (a (t, 0)).1 with hγdef
  obtain ⟨hγ, hγ', hζ, hpos, hdist⟩ := hp.curve_height hv
  have hrect0 : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ _root_.Skein.bandRect := fun t ht =>
    ⟨ht, by simp⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.boundary ↔ t = 0 ∨ t = 1 := fun t ht => by
    have h := hp.1.2.2.2.2.1 0 (t, 0) (hrect0 t ht)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    exact ⟨fun hb => h.1 ⟨hb, mem_univ _⟩, fun he => (h.2 he).1⟩
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0 := fun t ht h0 =>
    hγ' t ht (ContinuousLinearMap.ext_ring h0)
  have hX : γ 0 ∈ X ∧ γ 1 ∈ X :=
    ⟨(hp.2.1 0 0 (by simp) 0 (by simp)).1, (hp.2.1 0 1 (by simp) 0 (by simp)).1⟩
  -- the curve from each end
  set δ : Bool → ℝ → S.carrier := fun b t => γ (fromEndTime b t) with hδdef
  have hδ : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ b) (Icc 0 1) := fun b =>
    hγ.comp (contMDiff_iff_contDiff.2 (contDiff_fromEndTime b)).contMDiffOn
      fun t ht => fromEndTime_mem ht
  have hvδ : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (δ b) t ≠ 0 := fun b t ht => by
    cases b
    · exact hvel t ht
    · show curveVelocityWithin S true (fun t => γ (1 - t)) t ≠ 0
      rw [curveVelocityWithin_reverse ht
        (hγ.mdifferentiableOn (by simp) _ (fromEndTime_mem (b := true) ht)), neg_ne_zero]
      exact hvel _ (fromEndTime_mem (b := true) ht)
  -- a box without the other ends
  obtain ⟨B, hBsub⟩ := exists_boundaryBox hpb
    (U := ({γ 0, γ 1} \ {p} : Set S.carrier)ᶜ)
    (((toFinite _).sdiff).isClosed.isOpen_compl) fun h => h.2 rfl
  have hoff : ∀ b, γ (endParam b) ≠ p → γ (endParam b) ∉ B.nbhd := fun b hb hn =>
    hBsub hn ⟨by cases b <;> simp [endParam], hb⟩
  have hg : ∀ b, γ (endParam b) = p → Nonempty (B.EndGerm (δ b)) := fun b hb =>
    B.exists_endGerm (hδ b) (hvδ b 0 (left_mem_Icc.2 zero_le_one))
      (by simp only [δ, fromEndTime_zero, hb])
  let g : ∀ b, γ (endParam b) = p → B.EndGerm (δ b) := fun b hb => (hg b hb).some
  -- the curve away from the windows
  set K : Set S.carrier := γ '' {t ∈ Icc (0 : ℝ) 1 |
    ∀ b (hb : γ (endParam b) = p), (g b hb).width ≤ fromEndTime b t} with hKdef
  have hKc : IsClosed K :=
    ((isCompact_Icc.of_isClosed_subset (by
      refine isClosed_Icc.inter ?_
      show IsClosed {t : ℝ | ∀ b (hb : γ (endParam b) = p), (g b hb).width ≤ fromEndTime b t}
      simp only [ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun hb => isClosed_le continuous_const
        (contDiff_fromEndTime b).continuous) fun t ht => ht.1).image_of_continuousOn
          (hγ.continuousOn.mono fun t ht => ht.1)).isClosed
  have hKp : p ∉ K := by
    rintro ⟨t, ⟨ht, hw⟩, e⟩
    rcases (hbd t ht).1 (e ▸ hpb) with rfl | rfl
    · exact (hw false e).not_gt (by simpa using (g false e).width_pos)
    · exact (hw true e).not_gt (by simpa using (g true e).width_pos)
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧
      (∀ b (hb : γ (endParam b) = p), ρ < ‖B.coord (δ b (g b hb).width)‖) ∧
      ∀ x ∈ B.nbhd, ‖B.coord x‖ < ρ → x ∉ K := by
    refine ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      ((eventually_all.2 fun b => ?_).and ?_)
    · by_cases hb : γ (endParam b) = p
      · filter_upwards [(eventually_lt_nhds ((g b hb).norm_pos ⟨(g b hb).width_pos, le_rfl⟩)
          ).filter_mono nhdsWithin_le_nhds] with ρ hρ _ using hρ
      · exact .of_forall fun ρ h' => absurd h' hb
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B.coord '' B.nbhd :=
        ⟨p, B.mem_nbhd, B.coord_self⟩
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
        ((B.contMDiffOn_point.continuousOn 0 h0).preimage_mem_nhdsWithin
          (hKc.isOpen_compl.mem_nhds (by rw [B.point_zero]; exact hKp)))
      filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with ρ hρ x hx hxρ
      have := hsub ⟨mem_ball_zero_iff.2 (hxρ.trans hρ), mem_image_of_mem _ hx⟩
      rwa [mem_preimage, B.point_coord x hx] at this
  obtain ⟨ρ, ⟨hρ1, hρw, hρK⟩, hρ⟩ := (hev.and eventually_mem_nhdsWithin).exists
  rw [mem_Ioi] at hρ
  -- the width
  set c : Bool → ℝ → ℝ := fun b r =>
    if hb : γ (endParam b) = p then (1 - (g b hb).G r ^ 2) / 2 else 1 with hcdef
  have hc : ∀ b, ContinuousOn (c b) (Ioc 0 ρ) ∧ ∀ r ∈ Ioc 0 ρ, 0 < c b r := fun b => by
    by_cases hb : γ (endParam b) = p
    swap
    · simp only [c, dif_neg hb]
      exact ⟨continuousOn_const, fun r _ => one_pos⟩
    simp only [c, dif_pos hb]
    have hsub : Ioc 0 ρ ⊆ Ioc 0 ‖B.coord (δ b (g b hb).width)‖ :=
      Ioc_subset_Ioc_right (hρw b hb).le
    refine ⟨(continuousOn_const.sub (((g b hb).continuousOn_G.mono hsub).pow 2)).div_const 2,
      fun r hr => half_pos (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 ?_))⟩
    obtain ⟨t, ht, rfl⟩ := (g b hb).surj r (hsub hr)
    rw [← (g b hb).slope_eq t ht]
    have ht' : fromEndTime b t ∈ Icc (0 : ℝ) 1 :=
      fromEndTime_mem ⟨ht.1.le, ht.2.trans (by linarith [(g b hb).width_le])⟩
    refine HalfPolar.abs_slope_lt ((B.coord_nonneg _ ((g b hb).mem t (Ioc_subset_Icc_self ht))
      ).lt_of_ne fun e => ?_)
    have hw := (g b hb).width_le
    rcases (hbd _ ht').1 ((B.coord_zero_iff _ ((g b hb).mem t (Ioc_subset_Icc_self ht))).1 e.symm)
      with h | h <;> cases b <;> simp [fromEndTime] at h <;> linarith [ht.1, ht.2]
  obtain ⟨w, hw, hw0, hwc⟩ := HalfPolar.exists_width hρ
      (continuous_min.comp_continuousOn ((hc false).1.prodMk (hc true).1))
    fun r hr => lt_min ((hc false).2 r hr) ((hc true).2 r hr)
  set τ := fun u => B.endTwist w ρ u
  have hτ : IsBoundaryTwist {p} τ :=
    ⟨B.continuous_endTwist hρ hρ1 hw hw0,
      (B.contMDiffOn_endTwist hρ hρ1 hw hw0).mono fun q hq => by simpa using hq,
      B.endTwist_time_zero hρ hρ1 w, B.bijective_endTwist hρ hρ1 hw0,
      fun u x hx => B.endTwist_of_mem_boundary hρ hρ1 hw0 u hx,
      fun u x hx => B.preservesAt_endTwist hρ hρ1 hw hw0 u (by simpa using hx)⟩
  -- near an end at the point the moved curve is the push
  have hpush : ∀ b (hb : γ (endParam b) = p) (u t : ℝ), t ∈ Icc (0 : ℝ) (3 / 4) →
      τ u (δ b t) = (g b hb).push 0 ρ u t := fun b hb u t ht => by
    refine (g b hb).endTwist_eq_push hρ hw0 (fun r hr => ?_) u
      ⟨ht.1, ht.2.trans (by norm_num)⟩ fun hwt hn => not_lt.1 fun hlt => hρK _ hn hlt
        ⟨fromEndTime b t, ⟨fromEndTime_mem ⟨ht.1, ht.2.trans (by norm_num)⟩, fun b' hb' => ?_⟩,
          rfl⟩
    · have : w r ≤ c b r := (hwc r hr).trans (by cases b <;> simp)
      simp only [c, dif_pos hb] at this
      linarith
    · rcases eq_or_ne b' b with rfl | hne
      · simpa using hwt
      · have := (g b' hb').width_le
        cases b <;> cases b' <;> simp [fromEndTime] at hne ⊢ <;> linarith [ht.2]
  -- the piece at each end
  have hne : ∀ b, γ (endParam b) ≠ p → ∀ t ∈ Icc (0 : ℝ) (3 / 4), δ b t ≠ p := fun b hb t ht e => by
    have ht' : fromEndTime b t ∈ Icc (0 : ℝ) 1 := fromEndTime_mem ⟨ht.1, ht.2.trans (by norm_num)⟩
    rcases (hbd _ ht').1 (show γ (fromEndTime b t) ∈ S.boundary by
      rw [show γ (fromEndTime b t) = p from e]; exact hpb) with h | h <;>
      cases b <;> simp [fromEndTime] at h <;> first
        | linarith [ht.2]
        | exact hb (by simpa [δ, fromEndTime, endParam, h] using e)
  set Δ : Bool → ℝ → ℝ → S.carrier := fun b u t => τ u (δ b t) with hΔdef
  have hΔ : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => Δ b x.1 x.2)
      (univ ×ˢ Icc 0 (3 / 4)) := fun b => by
    have hI : Icc (0 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
    by_cases hb : γ (endParam b) = p
    · exact (((g b hb).contMDiffOn_push (by norm_num) hρ (hρw b hb) hρ1 (hδ b)).mono
        (prod_mono subset_rfl hI)).congr fun x hx => hpush b hb x.1 x.2 hx.2
    · refine hτ.contMDiffOn.comp ((contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn.prodMk
        ((hδ b).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun x hx => hI hx.2))
        fun x hx => ?_
      simpa using hne b hb x.2 hx.2
  set Γ : ℝ → ℝ → S.carrier := fun u t => τ u (γ t) with hΓdef
  have hΓΔ : ∀ b u t, Γ u t = Δ b u (fromEndTime b t) := fun b u t => by simp [Γ, Δ, δ]
  have hcover : ∀ t : ℝ, ∃ b, fromEndTime b t < 3 / 4 := fun t => by
    rcases lt_or_ge t (3 / 4) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by simp only [fromEndTime_true]; linarith⟩
  have hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => Γ x.1 x.2)
      (univ ×ˢ Icc 0 1) := by
    intro x hx
    obtain ⟨b, hb⟩ := hcover x.2
    have hO : IsOpen {y : ℝ × ℝ | fromEndTime b y.2 < 3 / 4} :=
      isOpen_lt ((contDiff_fromEndTime b).continuous.comp continuous_snd) continuous_const
    have hc' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => Γ x.1 x.2)
        ((univ ×ˢ Icc 0 1) ∩ {y | fromEndTime b y.2 < 3 / 4}) :=
      ((hΔ b).comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        ((contDiff_fromEndTime b).comp contDiff_snd))).contMDiffOn fun y hy =>
          ⟨mem_univ _, (fromEndTime_mem hy.1.2).1, hy.2.le⟩).congr fun y _ => hΓΔ b y.1 y.2
    exact (hc' x ⟨hx, hb⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hO.mem_nhds hb))
  have hΓu : ∀ u, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ u) (Icc 0 1) := fun u =>
    hΓ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
      fun t ht => ⟨mem_univ u, ht⟩
  -- velocities
  have hΓv : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (Γ u) t ≠ 0 := by
    intro u t ht
    by_cases hend : ∃ b, γ (endParam b) = p ∧ fromEndTime b t < 3 / 4
    · obtain ⟨b, hb, hbt⟩ := hend
      have he : EqOn (fun t => Γ u (fromEndTime b t)) ((g b hb).push 0 ρ u) (Icc 0 (3 / 4)) :=
        fun s hs => by
          show Γ u (fromEndTime b s) = _
          rw [hΓΔ b, fromEndTime_fromEndTime]
          exact hpush b hb u s hs
      set s := fromEndTime b t with hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := fromEndTime_mem ht
      have hev' : (fun t => Γ u (fromEndTime b t)) =ᶠ[𝓝[Icc 0 1] s] (g b hb).push 0 ρ u := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbt)] with y hy hy'
        exact he ⟨hy.1, le_of_lt hy'⟩
      have hP : curveVelocityWithin S true (fun t => Γ u (fromEndTime b t)) s ≠ 0 := by
        show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) _ (Icc 0 1) s (1 : ℝ) ≠ 0
        rw [hev'.mfderivWithin_eq (hev'.self_of_nhdsWithin hs01)]
        exact (g b hb).velocity_push_ne_zero (by norm_num) hρ (hρw b hb) hρ1 (hδ b) (hvδ b) u hs01
      cases b
      · exact hP
      · rw [show s = 1 - t from rfl] at hP
        simp only [fromEndTime_true] at hP
        rw [curveVelocityWithin_reverse (t := 1 - t) (fromEndTime_mem (b := true) ht)
          ((hΓu u).mdifferentiableOn (by simp) _ (by simpa using ht)), neg_ne_zero,
          sub_sub_cancel] at hP
        exact hP
    · push Not at hend
      obtain ⟨b, hb⟩ := hcover t
      have hx : γ t ≠ p := fun e => by
        have hbp : γ (endParam b) ≠ p := fun h' => (hend b h').not_gt hb
        refine hne b hbp (fromEndTime b t) ⟨(fromEndTime_mem ht).1, hb.le⟩ ?_
        simp only [δ, fromEndTime_fromEndTime, e]
      have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (τ u) (γ t) :=
        (hτ.contMDiffAt u isClosed_singleton hx).mdifferentiableAt (by simp)
      show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (τ u ∘ γ) (Icc 0 1) t (1 : ℝ) ≠ 0
      rw [mfderiv_comp_mfderivWithin t hd (hγ.mdifferentiableOn (by simp) t ht)
        ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
      obtain ⟨A, hA, -⟩ := hτ.preservesAt u (γ t) hx
      intro h0
      exact hvel t ht (A.injective ((hA _).trans (h0.trans (map_zero A).symm)))
  have hΓb : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, Γ u t ∈ S.boundary ↔ t = 0 ∨ t = 1 := fun u t ht =>
    (hτ.mem_boundary_iff u _).trans (hbd t ht)
  have hfix : ∀ u b, Γ u (endParam b) = γ (endParam b) := fun u b =>
    hτ.apply_of_mem_boundary u _ ((hbd _ (by cases b <;> simp [endParam])).2
      (by cases b <;> simp [endParam]))
  have hEq : ∀ u, ∀ q ∈ _root_.Skein.bandRect,
      (Prod.map (τ u) id ∘ a) q = (Γ u q.1, (a q).2) := fun u q hq =>
    Prod.ext (congrArg (τ u) (hv q hq)) rfl
  refine ⟨τ, hτ, fun u => ?_, ⟨fun i => i.elim0, fun _ => ?_⟩, fun b hb => ?_⟩
  · refine _root_.Skein.IsTangleParam.congr_arcs
      (_root_.Skein.isTangleParam_curve_height (fun i : Fin 0 => i.elim0) (hΓu u)
      (fun t ht h0 => hΓv u t ht (congrArg (fun f => f (1 : ℝ)) h0)) hζ hpos
      (fun t ht t' ht' e => hinj ht ht' ((hτ.bijective u).injective e)) (hΓb u)
      ⟨(hfix u false).symm ▸ hX.1, (hfix u true).symm ▸ hX.2⟩ fun hcc => hdist ?_)
        fun _ q hq => hEq u q hq
    rwa [show Γ u 0 = γ 0 from hfix u false, show Γ u 1 = γ 1 from hfix u true] at hcc
  · exact ((hΓ.comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd))).contMDiffOn fun x hx => ⟨mem_univ _, hx.2.1⟩).prodMk
        (contMDiffOn_iff_contDiffOn.2 (hζ.comp contDiff_snd.contDiffOn fun x hx => hx.2))).congr
      fun x hx => hEq x.1 x.2 hx.2
  · by_cases hbp : γ (endParam b) = p
    · have hcoord : differential (𝓡∂ 2) (𝓡 2) B.coord p (endVelocity S (Γ 1) b) =
          (g b hbp).scaled 0 1 0 := by
        have e : endVelocity S (Γ 1) b = curveVelocityWithin S true ((g b hbp).push 0 ρ 1) 0 := by
          have hev' : (fun t => Γ 1 (fromEndTime b t)) =ᶠ[𝓝[Icc 0 1] 0]
              (g b hbp).push 0 ρ 1 := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4))]
              with y hy hy'
            rw [hΓΔ b, fromEndTime_fromEndTime]
            exact hpush b hbp 1 y ⟨hy.1, le_of_lt hy'⟩
          have hvz : curveVelocityWithin S true (fun t => Γ 1 (fromEndTime b t)) 0 =
              curveVelocityWithin S true ((g b hbp).push 0 ρ 1) 0 := by
            show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => Γ 1 (fromEndTime b t)) (Icc 0 1) (0 : ℝ)
                (1 : ℝ) =
              mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((g b hbp).push 0 ρ 1) (Icc 0 1) (0 : ℝ) (1 : ℝ)
            rw [hev'.mfderivWithin_eq (hev'.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one))]
            rfl
          rw [← hvz]
          cases b
          · exact one_smul ℝ _
          · show (-1 : ℝ) • curveVelocityWithin S true (Γ 1) 1 =
              curveVelocityWithin S true (fun t => Γ 1 (1 - t)) 0
            rw [curveVelocityWithin_reverse (left_mem_Icc.2 zero_le_one)
              ((hΓu 1).mdifferentiableOn (by simp) _ (by simp)), sub_zero, neg_one_smul]
        rw [e]
        exact (g b hbp).coord_velocity_push (by norm_num) hρ (hρw b hbp) hρ1 (hδ b)
      show endVelocity S (Γ 1) b 0 ≠ 0
      intro h0
      have hz := (B.differential_zero_iff B.mem_nbhd hpb _).2 h0
      rw [hcoord] at hz
      refine (HalfPolar.twist_apply_zero_pos ((g b hbp).mem_domain 0
        ⟨le_rfl, (g b hbp).width_pos.le⟩) (g b hbp).q_nonneg (by norm_num) ?_).ne' hz
      simp [Real.smoothTransition.one]
      norm_num
    · have hid : τ 1 =ᶠ[𝓝 (γ (endParam b))] id :=
        (B.eventually_endTwist_eq hρ hρ1 w fun h => hoff b hbp h.1).mono fun y hy => hy 1
      have hI : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
      have hev' : Γ 1 =ᶠ[𝓝[Icc 0 1] (endParam b)] γ :=
        (hγ.continuousOn _ hI).eventually hid
      have e : endVelocity S (Γ 1) b = endVelocity S γ b := by
        show _ • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ 1) (Icc 0 1) (endParam b) (1 : ℝ) =
          _ • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) (endParam b) (1 : ℝ)
        rw [hev'.mfderivWithin_eq (hfix 1 b)]
        rfl
      show endVelocity S (Γ 1) b 0 ≠ 0
      rw [e]
      exact hb.resolve_left hbp

/-- A band over a simple arc is carried through tangles by twists about its end points to a band
with transverse ends. -/
theorem exists_boundaryTwist_transverse_ends
    (hp : _root_.Skein.IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hv : ∀ q ∈ _root_.Skein.bandRect, (a q).1 = (a (q.1, 0)).1)
    (hinj : InjOn (fun t => (a (t, 0)).1) (Ioo 0 1)) (hX : X ⊆ S.boundary)
    {R : Type*} [CommRing R] (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (q : Rˣ)
    (A : _root_.Skein.MarkedTangle (𝓡∂ 2) X)
    (hA : A.1.1 = _root_.Skein.bandSystemSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a) :
    ∃ τ, IsBoundaryTwist {(a (0, 0)).1, (a (1, 0)).1} τ ∧
      (∀ b, endVelocity S (fun t => τ 1 (a (t, 0)).1) b 0 ≠ 0) ∧
      ∃ A' : _root_.Skein.MarkedTangle (𝓡∂ 2) X,
        _root_.Skein.IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
          (fun _ : Fin 1 => Prod.map (τ 1) id ∘ a) ∧
        A'.1.1 = _root_.Skein.bandSystemSet (fun i : Fin 0 => i.elim0)
          (fun _ : Fin 1 => Prod.map (τ 1) id ∘ a) ∧
        _root_.Skein.MullerSkein.mk o X R q A = _root_.Skein.MullerSkein.mk o X R q A' := by
  have hb : ∀ t ∈ ({0, 1} : Set ℝ), (a (t, 0)).1 ∈ S.boundary := fun t ht =>
    hX (hp.2.1 0 t ht 0 (by simp)).1
  obtain ⟨τ, hτ, hpτ, hdτ, heτ⟩ := exists_boundaryTwist_transverse hp hv hinj (hb 0 (by simp))
  obtain ⟨τ', hτ', hpτ', hdτ', heτ'⟩ := exists_boundaryTwist_transverse (a := Prod.map (τ 1) id ∘ a)
    (hpτ 1) (fun x hx => congrArg (τ 1) (hv x hx))
    (fun t ht t' ht' e => hinj ht ht' ((hτ.bijective 1).injective e))
    (p := (a (1, 0)).1) (hb 1 (by simp))
  refine ⟨fun u => τ' u ∘ τ u, hτ.comp hτ' isClosed_singleton isClosed_singleton
    (singleton_subset_iff.2 (hb 1 (by simp))), fun b => ?_, ?_⟩
  · cases b
    · exact heτ' false (.inr (heτ false (.inl rfl)))
    · exact heτ' true (.inl (by simpa [endParam] using
        hτ.apply_of_mem_boundary 1 _ (hb 1 (by simp))))
  · set c : Fin 0 → ℝ × ℝ → S.carrier × ℝ := fun i => i.elim0
    set σ : Fin 1 → Bool → Unit := fun _ _ => ()
    set a₁ : ℝ × ℝ → S.carrier × ℝ := Prod.map (τ 1) id ∘ a
    set a₂ : ℝ × ℝ → S.carrier × ℝ := Prod.map (τ' 1) id ∘ a₁
    have e : Prod.map (τ' 1 ∘ τ 1) id ∘ a = a₂ := rfl
    have hid : ∀ {ξ : ℝ → S.carrier → S.carrier}, (∀ x, ξ 0 x = x) →
        ∀ f : ℝ × ℝ → S.carrier × ℝ, Prod.map (ξ 0) id ∘ f = f :=
      fun hξ f => funext fun x => Prod.ext (hξ _) rfl
    have hends : A.1.2 = _root_.Skein.bandEnds (fun _ : Fin 1 => a) σ := by
      obtain ⟨_, _, cA, aA, σA, hpA, hBA, hEA⟩ := A.2
      funext l
      rw [hEA, bandEnds_eq_inter_boundary hpA, bandEnds_eq_inter_boundary hp, ← hBA, hA]
    let A₁ : _root_.Skein.MarkedTangle (𝓡∂ 2) X :=
      ⟨(_root_.Skein.bandSystemSet c fun _ : Fin 1 => a₁,
        _root_.Skein.bandEnds (fun _ : Fin 1 => a₁) σ), 0, 1, c, _, σ, hpτ 1, rfl, rfl⟩
    let A₂ : _root_.Skein.MarkedTangle (𝓡∂ 2) X :=
      ⟨(_root_.Skein.bandSystemSet c fun _ : Fin 1 => a₂,
        _root_.Skein.bandEnds (fun _ : Fin 1 => a₂) σ), 0, 1, c, _, σ, hpτ' 1, rfl, rfl⟩
    refine ⟨A₂, e ▸ hpτ' 1, by rw [e], ?_⟩
    have h₁ : A.IsotopicB A₁ :=
      ⟨0, 1, fun _ => c, fun u _ => Prod.map (τ u) id ∘ a, σ, hdτ, fun u _ => hpτ u, by
        simp only [hid hτ.time_zero]
        exact Prod.ext hA hends, rfl⟩
    have h₂ : A₁.IsotopicB A₂ :=
      ⟨0, 1, fun _ => c, fun u _ => Prod.map (τ' u) id ∘ a₁, σ, hdτ', fun u _ => hpτ' u, by
        simp only [hid hτ'.time_zero]
        rfl, rfl⟩
    exact (_root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ h₁).trans
      (_root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ h₂)

end Canon.MarkedSurface
