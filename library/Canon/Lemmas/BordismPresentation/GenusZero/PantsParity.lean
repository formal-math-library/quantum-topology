/-
The half twist changes the orientation class of the standard seams of the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.SeamOrientation
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.PantsMarkingClasses
import Canon.Surface.Homeotopy

/-!
# The parity of seam markings of the pair of pants

* `BordismPresentation.PantsParity.not_image_halfTwist`: no chart of the pair of pants carries the
  standard seams, and also their half twisted images, onto images of the standard seams under
  homeomorphisms which fix the boundary.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface Surface.Planar Surface.PantsModel
open BordismPresentation.SeamOrientation

noncomputable section

namespace BordismPresentation.PantsParity

/-- A homeomorphism of a bounded closed set of the plane which fixes what is outside an open
subset extends by the identity. -/
theorem exists_extension {D U : Set ℂ} (hD : IsClosed D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hUD : U ⊆ D) (h : D ≃ₜ D) (hfix : ∀ x : D, (x : ℂ) ∉ U → h x = x) :
    ∃ (K : ℂ ≃ₜ ℂ) (R : ℝ), (∀ z, R ≤ ‖z‖ → K z = z) ∧ ∀ x : D, K x = h x := by
  classical
  let ext : (D ≃ₜ D) → ℂ → ℂ := fun f z => if hz : z ∈ D then (f ⟨z, hz⟩ : ℂ) else z
  have hcont : ∀ f : D ≃ₜ D, (∀ x : D, (x : ℂ) ∉ U → f x = x) → Continuous (ext f) := by
    intro f hf
    rw [← continuousOn_univ, ← union_compl_self U]
    refine (ContinuousOn.union_of_isClosed ?_ ?_ hD hU.isClosed_compl).mono
      (union_subset_union hUD subset_rfl)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp f.continuous).congr fun x => by simp [ext]
    · refine continuousOn_id.congr fun z hz => ?_
      by_cases hzD : z ∈ D
      · simp [ext, hzD, hf ⟨z, hzD⟩ hz]
      · simp [ext, hzD]
  have hinv : ∀ (f : D ≃ₜ D) z, ext f.symm (ext f z) = z := by
    intro f z
    by_cases hz : z ∈ D <;> simp [ext, hz]
  have hfix' : ∀ x : D, (x : ℂ) ∉ U → h.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hfix x hx]
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨⟨⟨ext h, ext h.symm, hinv h, fun z => by simpa using hinv h.symm z⟩, hcont h hfix,
    hcont h.symm hfix'⟩, R + 1, fun z hz => ?_, fun x => ?_⟩
  · have hzD : z ∉ D := fun hzD => by linarith [hR z hzD]
    exact dif_neg hzD
  · exact dif_pos x.2

/-- A homeomorphism of the pair of pants fixing the boundary, extended to the plane. -/
theorem exists_positive_extension {k : Pants ≃ₜ Pants}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) :
    ∃ K : ℂ ≃ₜ ℂ, Positive K ∧ ∀ x : Pants, K x = k x := by
  have hb : Bornology.IsBounded pants.carrier :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
      (carrier_eq ▸ fun z hz => hz.1)
  obtain ⟨K, R, hR, hK⟩ := exists_extension pants.isClosed_carrier hb pants.isOpen_inner
    pants.inner_subset_carrier k fun x hx => hk x (by rw [boundary_eq]; exact ⟨x.2, hx⟩)
  exact ⟨K, positive_id.homeo_comp K hR, hK⟩

/-- The corners are the lowest points of the circles. -/
theorem range_corner : range corner = vertices 2 pantsHoles := by
  rw [vertices_eq]
  ext z
  simp [corner]
  tauto

/-- The seams of the triangle are the standard seams. -/
theorem range_edge : range edge = standardSeams := by
  ext s
  simp [edge, corner, standardSeams, Fin.exists_fin_succ, eq_comm]
  rw [segment_symm ℝ outerPoint rightPoint, segment_symm ℝ rightPoint leftPoint]
  tauto

theorem corner_injective : Function.Injective corner := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      simp [corner, leftPoint, rightPoint, outerPoint, Complex.ext_iff] at e
      try norm_num at e

theorem corner_mem_edge_iff {i k : Fin 3} : corner i ∈ edge k ↔ i ≠ k := by
  refine ⟨fun h e => ?_, fun h => ?_⟩
  · subst e
    have := (form_ofPlane_of_mem_edge h).1
    fin_cases i <;> norm_num [form, ofPlane, corner, leftPoint, rightPoint, outerPoint] at this
  · fin_cases i <;> fin_cases k <;> first
      | exact absurd rfl h
      | exact left_mem_segment ℝ _ _
      | exact right_mem_segment ℝ _ _

/-- The triangle lies in the open pair of pants but for its corners. -/
theorem triangle_subset : triangle ⊆ openHoledDisc 2 pantsHoles ∪ range corner := by
  rintro _ ⟨w, hw, rfl⟩
  have h0 : form 0 w ≤ 1 := (form_le_gauge 0 w).trans hw
  have h1 : form 1 w ≤ 1 := (form_le_gauge 1 w).trans hw
  have h2 : form 2 w ≤ 1 := (form_le_gauge 2 w).trans hw
  simp [form] at h0 h1 h2
  by_cases hc : toPlane w ∈ range corner
  · exact Or.inr hc
  refine Or.inl ?_
  have hne : ∀ k, toPlane w ≠ corner k := fun k e => hc ⟨k, e.symm⟩
  have hl : ¬ (w.re = 1 ∧ w.im = 0) := fun ⟨a, b⟩ => hne 0 (by
    apply Complex.ext <;> simp [toPlane, corner, leftPoint, a, b]; norm_num)
  have ho : ¬ (w.re = 0 ∧ w.im = 1) := fun ⟨a, b⟩ => hne 1 (by
    apply Complex.ext <;> simp [toPlane, corner, outerPoint, a, b]; norm_num)
  have hr : ¬ (w.re = -1 ∧ w.im = -1) := fun ⟨a, b⟩ => hne 2 (by
    apply Complex.ext <;> simp [toPlane, corner, rightPoint, a, b]; norm_num)
  have key : ∀ (v : ℂ) (r : ℝ), 0 ≤ r → (r ^ 2 < v.re * v.re + v.im * v.im → r < ‖v‖) ∧
      (v.re * v.re + v.im * v.im < r ^ 2 → ‖v‖ < r) := by
    intro v r hr'
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact ⟨fun h => by nlinarith [norm_nonneg v], fun h => by nlinarith [norm_nonneg v]⟩
  rw [mem_openHoledDisc_pants]
  refine ⟨(key _ 2 zero_le_two).2 ?_, (key _ _ (by norm_num)).1 ?_, (key _ _ (by norm_num)).1 ?_⟩
  · simp [toPlane]
    rcases lt_trichotomy w.re 0 with hx | hx | hx
    · nlinarith
    · have hy : w.im < 1 := lt_of_le_of_ne (by linarith) fun e => ho ⟨hx, e⟩
      nlinarith
    · nlinarith
  · simp [toPlane]
    rcases eq_or_ne w.re 1 with hx | hx
    · have hy : w.im < 0 := lt_of_le_of_ne (by linarith) fun e => hl ⟨hx, e⟩
      nlinarith
    · nlinarith [mul_self_pos.2 (sub_ne_zero.2 hx)]
  · simp [toPlane]
    rcases eq_or_ne w.re (-1) with hx | hx
    · have hy : -1 < w.im := lt_of_le_of_ne (by linarith) fun e => hr ⟨hx, e.symm⟩
      nlinarith
    · have hx' : w.re + 1 ≠ 0 := fun e => hx (by linarith)
      nlinarith [mul_self_pos.2 hx']

/-- A chart of the pair of pants, read in the plane: it is injective on the open part with the
corners, preserves orientation inside, and permutes the corners. -/
theorem chart_plane {φ : ℂ → Pants}
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    ContinuousOn (fun z => (φ z : ℂ)) (holedDisc 2 pantsHoles) ∧
      InjOn (fun z => (φ z : ℂ)) (openHoledDisc 2 pantsHoles ∪ range corner) ∧
      (∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt (fun z => (φ z : ℂ)) z) ∧
      ∃ π : Equiv.Perm (Fin 3), ∀ k, (φ (corner k) : ℂ) = corner (π k) := by
  obtain ⟨hinj, hbd⟩ := injOn_vertices hφ
  obtain ⟨hc, hi, hcut, hori, -, hv⟩ := hφ
  have hU := eq_of_isCutComponent hcut
  have hval : ContinuousOn (fun z => (φ z : ℂ)) (holedDisc 2 pantsHoles) :=
    continuous_subtype_val.comp_continuousOn hc
  have hopen : IsOpen (openHoledDisc 2 pantsHoles) := inner_eq ▸ pants.isOpen_inner
  have hsub : openHoledDisc 2 pantsHoles ⊆ holedDisc 2 pantsHoles := by
    rw [← inner_eq, ← carrier_eq]
    exact pants.inner_subset_carrier
  refine ⟨hval, ?_, fun z hz => ?_, ?_⟩
  · rw [range_corner, injOn_union]
    · refine ⟨fun a ha b hb e => hi ha hb (Subtype.ext e),
        fun a ha b hb e => hinj ha hb (Subtype.ext e), fun a ha b hb e => ?_⟩
      have h1 : φ a ∈ lift '' pants.inner := hU ▸ mem_image_of_mem φ ha
      rw [lift_image pants.inner_subset_carrier, Subtype.ext e] at h1
      have h2 := hbd hb
      rw [boundary_eq] at h2
      exact h2.2 h1
    · rw [disjoint_left]
      exact fun a ha hb => (vertices_subset hb).2 (inner_eq ▸ ha)
  · have hgi : InjOn (fun z => (φ z : ℂ)) (openHoledDisc 2 pantsHoles) :=
      fun a ha b hb e => hi ha hb (Subtype.ext e)
    refine (Complex.isOrientationPreservingAt_or_conj hopen (hval.mono hsub) hgi hz).resolve_right
      fun h => not_preservesOrientationAt_conj (hori z hz) ?_
    have hin : (φ z : ℂ) ∈ pants.inner := by
      have h1 : φ z ∈ lift '' pants.inner := hU ▸ mem_image_of_mem φ hz
      rwa [lift_image pants.inner_subset_carrier] at h1
    have h2 := PreservesOrientationAt.comp_right
      (φ := lift) (g := (fun z => (φ z : ℂ)) ∘ conj) (z := conj z)
      (by simpa using preservesOrientationAt_lift hin) ((h.conj Complex.conjCLE).congr
        (Filter.Eventually.of_forall fun w => by
          have e : Complex.conjCLE.symm w = conj w :=
            Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm
          simp [e]))
    exact h2.congr (Filter.Eventually.of_forall fun w => lift_val (φ (conj w)))
  · have hmem : ∀ k, ∃ j, corner j = (φ (corner k) : ℂ) := fun k => by
      have hk : corner k ∈ vertices 2 pantsHoles := range_corner ▸ mem_range_self k
      have h : φ (corner k) ∈ eSurface.markedPoints := (hv hk).resolve_left (notMem_empty _)
      rwa [eSurface, mem_preimage, ← range_corner] at h
    choose π hπ using hmem
    have hπi : Function.Injective π := fun a b e => corner_injective (hinj
      (range_corner ▸ mem_range_self a) (range_corner ▸ mem_range_self b)
      (Subtype.ext (by rw [← hπ, ← hπ, e])))
    exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi), fun k => (hπ k).symm⟩

/-- Positive maps with equal families of seams and corresponding corners correspond seam by
seam. -/
theorem edges_eq_of_seams {g g' : ℂ → ℂ} (hg : InjOn g triangle) (π : Equiv.Perm (Fin 3))
    (hπ : ∀ k, g' (corner k) = g (corner (π k)))
    (h : (fun s => g' '' s) '' standardSeams = (fun s => g '' s) '' standardSeams) (k : Fin 3) :
    g' '' edge k = g '' edge (π k) := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ : g' '' edge k ∈ (fun s => g '' s) '' range edge := by
    rw [range_edge, ← h, ← range_edge]
    exact mem_image_of_mem _ (mem_range_self k)
  beta_reduce at hm
  suffices m = π k by rw [← hm, this]
  by_contra hne
  have hj : π.symm m ≠ k := fun e => hne (by rw [← e, Equiv.apply_symm_apply])
  have h1 : g' (corner (π.symm m)) ∈ g '' edge m :=
    hm ▸ mem_image_of_mem g' (corner_mem_edge_iff.2 hj)
  rw [hπ, Equiv.apply_symm_apply] at h1
  obtain ⟨q, hq, he⟩ := h1
  have hc : corner m ∈ triangle := by
    exact edge_subset (m + 1) (corner_mem_edge_iff.2 (by fin_cases m <;> decide))
  exact corner_mem_edge_iff.1 (hg (edge_subset _ hq) hc he ▸ hq) rfl

/-- The half twist exchanges the two inner corners. -/
theorem halfTwist_corner (k : Fin 3) :
    halfTwist (corner k) = corner (Equiv.swap 0 2 k) := by
  fin_cases k <;>
    simp [corner, Equiv.swap_apply_def, halfTwist_leftPoint, halfTwist_rightPoint,
      halfTwist_outerPoint]

/-- No chart of the pair of pants carries both the standard seams and their half twisted images
onto images of the standard seams by homeomorphisms which fix the boundary. -/
theorem not_image_halfTwist {φ : ℂ → Pants}
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ)
    {k₀ k₁ : Pants ≃ₜ Pants} (h₀ : k₀ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (h₁ : k₁ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (hs₀ : (fun s => φ '' s) '' standardSeams =
      (fun A => k₀ '' A) '' ((fun s => lift '' s) '' standardSeams))
    (hs₁ : (fun s => φ '' (halfTwist '' s)) '' standardSeams =
      (fun A => k₁ '' A) '' ((fun s => lift '' s) '' standardSeams)) : False := by
  obtain ⟨hc, hi, hori, π, hπ⟩ := chart_plane hφ
  have htri : triangle ⊆ holedDisc 2 pantsHoles := fun z hz => by
    rw [← carrier_eq]
    rcases triangle_subset hz with h | h
    · exact pants.inner_subset_carrier (inner_eq ▸ h)
    · exact (vertices_subset (range_corner ▸ h)).1
  have hcentre : centre ∈ openHoledDisc 2 pantsHoles :=
    (triangle_subset centre_mem).resolve_right fun ⟨k, hk⟩ => centre_notMem_edge (k + 1)
      (hk ▸ corner_mem_edge_iff.2 (by fin_cases k <;> decide))
  let g : ℂ → ℂ := fun z => (φ z : ℂ)
  have hg : Positive g := positive_of_isOrientationPreservingAt (hc.mono htri)
    (hi.mono triangle_subset) (hori _ hcentre)
  have hht : MapsTo halfTwist triangle (openHoledDisc 2 pantsHoles ∪ range corner) := by
    intro z hz
    rcases triangle_subset hz with h | ⟨k, rfl⟩
    · exact Or.inl (halfTwist_mem_iff.2 h)
    · exact Or.inr ⟨_, (halfTwist_corner k).symm⟩
  have hg' : Positive (g ∘ halfTwist) := by
    refine positive_of_isOrientationPreservingAt
      (hc.comp halfTwistHomeo.continuous.continuousOn fun z hz => ?_)
      (hi.comp halfTwistHomeo.injective.injOn hht) ?_
    · rw [← carrier_eq]
      rcases hht hz with h | h
      · exact pants.inner_subset_carrier (inner_eq ▸ h)
      · exact (vertices_subset (range_corner ▸ h)).1
    · exact IsOrientationPreservingAt.comp (hori _ (halfTwist_mem_iff.2 hcentre))
        (isOrientationPreservingAt_halfTwist _)
  have transfer : ∀ {k : Pants ≃ₜ Pants} {f : ℂ → Pants} {K : ℂ → ℂ}, (∀ x : Pants, K x = k x) →
      (fun s => f '' s) '' standardSeams =
        (fun A => k '' A) '' ((fun s => lift '' s) '' standardSeams) →
      (fun s => (fun z => (f z : ℂ)) '' s) '' standardSeams =
        (fun s => K '' s) '' standardSeams := by
    intro k f K hK e
    have e' := congrArg (fun F => (fun A : Set Pants => Subtype.val '' A) '' F) e
    simp only [image_image] at e'
    refine e'.trans (image_congr fun s hs => image_congr fun z hz => ?_)
    rw [← hK, val_lift ((seams_subset isPantsSeams_standardSeams hs).1 hz)]
  obtain ⟨K₀, hK₀, e₀⟩ := exists_positive_extension h₀
  obtain ⟨K₁, hK₁, e₁⟩ := exists_positive_extension h₁
  have hfixc : ∀ {k : Pants ≃ₜ Pants} {K : ℂ → ℂ}, k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) →
      (∀ x : Pants, K x = k x) → ∀ i, K (corner i) = corner i := by
    intro k K hk hK i
    have hv : corner i ∈ vertices 2 pantsHoles := range_corner ▸ mem_range_self i
    have h := hK (lift (corner i))
    rwa [hk _ (lift_endpoint hv), val_lift (vertices_subset hv).1] at h
  have hcases : ∀ q : Equiv.Perm (Fin 3), (∃ i j, i ≠ j ∧ q = Equiv.swap i j) ∨
      ∃ i j, i ≠ j ∧ q * Equiv.swap 0 2 = Equiv.swap i j := by decide
  rcases hcases π with ⟨i, j, hij, hq⟩ | ⟨i, j, hij, hq⟩
  · have hedge := edges_eq_of_seams (g' := g) hK₀.injOn π
      (fun k => (hπ k).trans (hfixc h₀ e₀ _).symm) (transfer e₀ hs₀)
    exact not_positive_swap hK₀ hg hij fun k => hq ▸ hedge k
  · have hs : (fun s => (fun z => (φ (halfTwist z) : ℂ)) '' s) '' standardSeams =
        (fun s => K₁ '' s) '' standardSeams :=
      transfer (f := φ ∘ halfTwist) e₁
        ((image_congr fun s _ => image_comp φ halfTwist s).trans hs₁)
    have hedge := edges_eq_of_seams (g' := g ∘ halfTwist) hK₁.injOn (π * Equiv.swap 0 2)
      (fun k => by
        rw [Function.comp_apply, halfTwist_corner, Equiv.Perm.mul_apply, hfixc h₁ e₁]
        exact hπ _) hs
    exact not_positive_swap hK₁ hg' hij fun k => hq ▸ hedge k

end BordismPresentation.PantsParity
