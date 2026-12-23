import Canon.Lemmas.DecompositionSpace.StarConvexShrink
import Canon.Lemmas.Topology.ShrinkingCriterion
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Shrinking null decompositions

A set with a coordinate neighbourhood in which it becomes star-shaped shrinks in null families.
If the fibres of a map of a compact metric space form a null family and those with more than one
point shrink in null families, then the map satisfies the shrinking criterion: a homeomorphism,
as close as desired to the identity when seen in the target, makes all fibres small.
-/

open Set Metric Function

namespace DecompositionSpace

variable {X : Type*} [MetricSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism of the model that is the identity outside a compact subset of the target of a
chart extends by the identity to a homeomorphism of the space. -/
theorem exists_extension_by_id {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target)
    (h : Y ≃ₜ Y) (hh : EqOn h id Cᶜ) :
    ∃ H : X ≃ₜ X, (∀ x ∈ e.source, H x = e.symm (h (e x))) ∧ EqOn H id (e.symm '' C)ᶜ := by
  classical
  set D := e.symm '' C with hD
  have hDc : IsCompact D := hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)
  have hDs : D ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hCt hy)
  have maps : ∀ k : Y ≃ₜ Y, EqOn k id Cᶜ → MapsTo k e.target e.target := by
    intro k hk y hy
    by_cases hm : k y ∈ C
    · exact hCt hm
    · rwa [k.injective (hk hm)]
  have hmem : ∀ x ∈ e.source, x ∉ D → e x ∉ C := fun x hx hxD hc =>
    hxD ⟨e x, hc, e.left_inv hx⟩
  have hsymm : EqOn h.symm id Cᶜ := fun y hy => by
    rw [id, Homeomorph.symm_apply_eq]; exact (hh hy).symm
  set F : (Y ≃ₜ Y) → X → X := fun k x => if x ∈ e.source then e.symm (k (e x)) else x with hF
  have Fid : ∀ k : Y ≃ₜ Y, EqOn k id Cᶜ → ∀ x ∉ D, F k x = x := fun k hk x hx => by
    by_cases hs : x ∈ e.source
    · simp only [hF, if_pos hs]
      rw [hk (hmem x hs hx), id, e.left_inv hs]
    · simp [hF, hs]
  have Fcont : ∀ k : Y ≃ₜ Y, EqOn k id Cᶜ → Continuous (F k) := by
    intro k hk
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hs : x ∈ e.source
    · refine ContinuousOn.continuousAt ?_ (e.open_source.mem_nhds hs)
      exact ((e.continuousOn_symm.comp (k.continuous.comp_continuousOn e.continuousOn)
        fun z hz => maps k hk (e.map_source hz))).congr fun z hz => if_pos hz
    · exact continuousAt_id.congr
        (Filter.eventually_of_mem (hDc.isClosed.isOpen_compl.mem_nhds fun hc => hs (hDs hc))
          fun z hz => (Fid k hk z hz).symm)
  have Finv : ∀ k l : Y ≃ₜ Y, EqOn l id Cᶜ → (∀ y, k (l y) = y) →
      LeftInverse (F k) (F l) := by
    intro k l hl hkl x
    by_cases hs : x ∈ e.source
    · have ht : l (e x) ∈ e.target := maps l hl (e.map_source hs)
      simp only [hF, if_pos hs, if_pos (e.map_target ht), e.right_inv ht, hkl, e.left_inv hs]
    · simp [hF, hs]
  exact ⟨{ toFun := F h
           invFun := F h.symm
           left_inv := Finv h.symm h hh h.symm_apply_apply
           right_inv := Finv h h.symm hsymm h.apply_symm_apply
           continuous_toFun := Fcont h hh
           continuous_invFun := Fcont h.symm hsymm },
    fun x hx => if_pos hx, fun x hx => Fid h hh x hx⟩

/-- A uniformly continuous map on a bounded set takes a null family to a null family. -/
theorem null_image {Y : Type*} [MetricSpace Y] {φ : X → Y} {C : Set X} (hC : IsCompact C)
    (hφ : ContinuousOn φ C) {𝓛 : Set (Set X)}
    (hnull : ∀ δ : ℝ, 0 < δ → {L ∈ 𝓛 | δ ≤ diam L}.Finite) (hb : ∀ L ∈ 𝓛, IsCompact L)
    {δ : ℝ} (hδ : 0 < δ) :
    {L' ∈ (fun L => φ '' (L ∩ C)) '' 𝓛 | δ ≤ diam L'}.Finite := by
  obtain ⟨a, ha, hmod⟩ :=
    uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hφ) (δ / 2) (half_pos hδ)
  refine ((hnull a ha).image fun L => φ '' (L ∩ C)).subset ?_
  rintro _ ⟨⟨L, hL, rfl⟩, hd⟩
  refine ⟨L, ⟨hL, ?_⟩, rfl⟩
  by_contra hc
  push Not at hc
  have hsmall : diam (φ '' (L ∩ C)) ≤ δ / 2 := diam_le_of_forall_dist_le (by positivity) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hmod x hx.2 y hy.2
      ((dist_le_diam_of_mem (hb L hL).isBounded hx.1 hy.1).trans_lt hc)).le)
  linarith

/-- Shrinking in null families is detected in a chart: a compact set inside the source of a
chart shrinks in null families if its image does. -/
theorem shrinksInNullFamilies_of_chart {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (e : OpenPartialHomeomorph X Y) {K : Set X} (hKs : K ⊆ e.source) (hK : IsCompact K)
    (hS : ShrinksInNullFamilies (e '' K)) : ShrinksInNullFamilies K := by
  intro 𝓛 h𝓛 hnull U hU hKU ε hε
  have hKt : e '' K ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (hKs hx)
  obtain ⟨δ, hδ, hδt⟩ := (hK.image_of_continuousOn (e.continuousOn.mono hKs)
    ).exists_cthickening_subset_open e.open_target hKt
  set C := cthickening δ (e '' K) with hCdef
  have hC : IsCompact C :=
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)).cthickening
  set D := e.symm '' C with hD
  have hDc : IsCompact D := hC.image_of_continuousOn (e.continuousOn_symm.mono hδt)
  have hDs : D ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hδt hy)
  set O := e.source ∩ e ⁻¹' thickening δ (e '' K) with hOdef
  have hO : IsOpen O := e.isOpen_inter_preimage isOpen_thickening
  have hKO : K ⊆ O := fun x hx =>
    ⟨hKs hx, self_subset_thickening hδ _ (mem_image_of_mem e hx)⟩
  have hOD : O ⊆ D := fun x hx =>
    ⟨e x, thickening_subset_cthickening _ _ hx.2, e.left_inv hx.1⟩
  obtain ⟨a, ha, hasub⟩ := hK.exists_thickening_subset_open (hU.inter hO)
    (subset_inter hKU hKO)
  obtain ⟨b, hb, -, hbL⟩ := exists_thickening_avoids hK h𝓛 hnull (half_pos ha) isOpen_univ
    (subset_univ K)
  set V := thickening (min b (a / 2)) K with hV
  have hVO : V ⊆ U ∩ O := fun x hx => hasub (thickening_mono
    ((min_le_right _ _).trans (half_le_self ha.le)) _ hx)
  have hVs : V ⊆ e.source := fun x hx => (hVO hx).2.1
  have hnear : ∀ L ∈ 𝓛, ¬ Disjoint V L → L ⊆ D := by
    intro L hL hmeet x hx
    obtain ⟨z, hzV, hzL⟩ := not_disjoint_iff.mp hmeet
    have hdiam : diam L < a / 2 := by
      by_contra hc
      exact hmeet ((hbL L hL (not_lt.mp hc)).mono_left
        (thickening_mono (min_le_left _ _) _))
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.mp hzV
    refine hOD (hasub (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)).2
    linarith [dist_triangle x z k, dist_le_diam_of_mem (h𝓛 L hL).1.isBounded hx hzL,
      min_le_right b (a / 2)]
  have hW : IsOpen (e '' V) := e.isOpen_image_of_subset_source isOpen_thickening hVs
  have hKW : e '' K ⊆ e '' V := image_mono (self_subset_thickening (lt_min hb (half_pos ha)) K)
  obtain ⟨m, hm, hmod⟩ := uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous (e.continuousOn_symm.mono hδt)) ε hε
  set 𝓛' : Set (Set Y) := (fun L => e '' (L ∩ D)) '' 𝓛 with h𝓛'
  obtain ⟨g, hgfix, hgK, hgL⟩ := hS 𝓛' (by
      rintro _ ⟨L, hL, rfl⟩
      refine ⟨((h𝓛 L hL).1.inter_right hDc.isClosed).image_of_continuousOn
        (e.continuousOn.mono (inter_subset_right.trans hDs)), disjoint_left.mpr ?_⟩
      rintro _ ⟨x, hx, rfl⟩ ⟨k, hk, hkx⟩
      exact disjoint_left.mp (h𝓛 L hL).2 hx.1
        (e.injOn (hKs hk) (hDs hx.2) hkx ▸ hk))
    (fun d hd => null_image hDc (e.continuousOn.mono hDs) hnull (fun L hL => (h𝓛 L hL).1) hd)
    (e '' V) hW hKW (m / 2) (half_pos hm)
  have hWC : e '' V ⊆ C := image_subset_iff.mpr fun x hx =>
    thickening_subset_cthickening δ _ (hVO hx).2.2
  obtain ⟨H, hH1, hH2⟩ := exists_extension_by_id e hC hδt g
    fun y hy => hgfix fun hc => hy (hWC hc)
  have hfix : ∀ x ∉ V, H x = x := fun x hx => by
    by_cases hs : x ∈ e.source
    · rw [hH1 x hs, hgfix (fun ⟨z, hz, hzx⟩ => hx (e.injOn (hVs hz) hs hzx ▸ hz)), id,
        e.left_inv hs]
    · exact hH2 fun hc => hs (hDs hc)
  have hgC : ∀ y ∈ C, g y ∈ C := fun y hy => by
    by_contra hc
    exact hc (by rw [g.injective (hgfix fun h' => hc (hWC h'))]; exact hy)
  have hdist : ∀ x ∈ D, ∀ y ∈ D, dist (g (e x)) (g (e y)) ≤ m / 2 →
      dist (H x) (H y) ≤ ε := by
    intro x hx y hy hle
    rw [hH1 x (hDs hx), hH1 y (hDs hy)]
    have hin : ∀ z ∈ D, e z ∈ C := by
      rintro _ ⟨w, hw, rfl⟩; rwa [e.right_inv (hδt hw)]
    exact (hmod _ (hgC _ (hin x hx)) _ (hgC _ (hin y hy)) (hle.trans_lt (half_lt_self hm))).le
  refine ⟨H, fun x hx => hfix x fun hc => hx (hVO hc).1, fun x hx y hy => ?_, fun L hL => ?_⟩
  · exact hdist x (hOD (hKO hx)) y (hOD (hKO hy))
      (hgK _ (mem_image_of_mem e hx) _ (mem_image_of_mem e hy))
  · by_cases hmeet : Disjoint V L
    · exact Or.inl fun x hx => hfix x fun hc => disjoint_left.mp hmeet hc hx
    have hLD : L ⊆ D := hnear L hL hmeet
    rcases hgL _ (mem_image_of_mem _ hL) with hf | hf
    · refine Or.inl fun x hx => ?_
      rw [hH1 x (hDs (hLD hx)), hf ⟨x, ⟨hx, hLD hx⟩, rfl⟩, id, e.left_inv (hDs (hLD hx))]
      rfl
    · exact Or.inr fun x hx y hy => hdist x (hLD hx) y (hLD hy)
        (hf _ ⟨x, ⟨hx, hLD hx⟩, rfl⟩ _ ⟨y, ⟨hy, hLD hy⟩, rfl⟩)

/-- A compact set that some chart carries onto a star-shaped set shrinks in null families. -/
theorem shrinksInNullFamilies_of_chart_starConvex [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X} (hKs : K ⊆ e.source) (hK : IsCompact K)
    {c : E} (hstar : StarConvex ℝ c (e '' K)) : ShrinksInNullFamilies K :=
  shrinksInNullFamilies_of_chart e hKs hK
    (shrinksInNullFamilies_starConvex (hK.image_of_continuousOn (e.continuousOn.mono hKs)) hstar)

/-- Shrinking theorem for null decompositions: if the fibres of a map of a compact metric space
form a null family and each fibre with two points shrinks in null families, then some
homeomorphism, fixed on a closed set away from those fibres and arbitrarily close to the identity
as seen in the target, makes every fibre small. -/
theorem exists_homeomorph_shrink_fibres [CompactSpace X] {Y : Type*} [MetricSpace Y] {f : X → Y}
    (hf : Continuous f) (hnull : ∀ δ : ℝ, 0 < δ → {y | δ ≤ diam (f ⁻¹' {y})}.Finite)
    (hshr : ∀ y, (f ⁻¹' {y}).Nontrivial → ShrinksInNullFamilies (f ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hAf : ∀ y, (f ⁻¹' {y}).Nontrivial → Disjoint A (f ⁻¹' {y}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧ (∀ y, diam (h '' (f ⁻¹' {y})) < ε) ∧
      EqOn h id A := by
  set ε' := ε / 3 with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ a ∈ {y | ε' ≤ diam (f ⁻¹' {y})},
      ∀ b ∈ {y | ε' ≤ diam (f ⁻¹' {y})}, a ≠ b → 2 * r < dist a b := by
    have hfin := ((hnull ε' hε').prod (hnull ε' hε')).subset
      (fun p (hp : p ∈ {p : Y × Y | ε' ≤ diam (f ⁻¹' {p.1}) ∧ ε' ≤ diam (f ⁻¹' {p.2}) ∧
        p.1 ≠ p.2}) => show p ∈ _ ×ˢ _ from ⟨hp.1, hp.2.1⟩)
    rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
      have : (a, b) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨ha, hb, hab⟩
      simp [he] at this
    · obtain ⟨p, hp, hmin⟩ := hfin.toFinset.exists_min_image (fun p => dist p.1 p.2) hne
      have hpos := dist_pos.mpr (hfin.mem_toFinset.mp hp).2.2
      refine ⟨dist p.1 p.2 / 3, by positivity, fun a ha b hb hab => ?_⟩
      linarith [hmin (a, b) (hfin.mem_toFinset.mpr ⟨ha, hb, hab⟩)]
  set ρ := min r ε' with hρdef
  have hρ : 0 < ρ := lt_min hr hε'
  have key : ∀ S : Finset Y, (∀ y ∈ S, ε' ≤ diam (f ⁻¹' {y})) →
      ∃ h : X ≃ₜ X, (∀ x, (∀ y ∈ S, ρ ≤ dist (f x) y) → h x = x) ∧ EqOn h id A ∧
        (∀ x, dist (f (h x)) (f x) ≤ 2 * ε') ∧
        ∀ y, EqOn h id (f ⁻¹' {y}) ∧ y ∉ S ∨
          ∀ x ∈ f ⁻¹' {y}, ∀ x' ∈ f ⁻¹' {y}, dist (h x) (h x') ≤ ε' := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ _ => rfl,
        fun x => by simp; positivity, fun y => Or.inl ⟨fun _ _ => rfl, Finset.notMem_empty y⟩⟩
    | @insert k S hkS ih =>
      intro hbig
      obtain ⟨h, hsupp, hhA, hclose, hsize⟩ := ih fun y hy => hbig y (Finset.mem_insert_of_mem hy)
      have hk : ε' ≤ diam (f ⁻¹' {k}) := hbig k (Finset.mem_insert_self k S)
      have hknt : (f ⁻¹' {k}).Nontrivial := by
        by_contra hc
        linarith [diam_subsingleton (not_nontrivial_iff.mp hc)]
      have hfar : ∀ x, dist (f x) k < ρ → ∀ y ∈ S, ρ ≤ dist (f x) y := by
        intro x hx y hy
        have hd := hsep k hk y (hbig y (Finset.mem_insert_of_mem hy)) fun he => hkS (he ▸ hy)
        linarith [dist_triangle_left k y (f x), min_le_left r ε']
      have hfixk : EqOn h id (f ⁻¹' {k}) := fun x hx =>
        hsupp x (hfar x (by rw [hx]; simpa using hρ))
      have hcpt : ∀ y, IsCompact (f ⁻¹' {y}) := fun y =>
        (isClosed_singleton.preimage hf).isCompact
      set 𝓛 : Set (Set X) := (fun y => h '' (f ⁻¹' {y})) '' {k}ᶜ with h𝓛
      obtain ⟨g, hgU, hgk, hgL⟩ := hshr k hknt 𝓛 (by
          rintro _ ⟨y, hy, rfl⟩
          refine ⟨(hcpt y).image h.continuous, disjoint_left.mpr ?_⟩
          rintro _ ⟨x, hx, rfl⟩ hxk
          have hxe : x = h x := h.injective (hfixk hxk).symm
          rw [← hxe] at hxk
          exact hy (hx.symm.trans hxk))
        (fun δ hδ => by
          obtain ⟨a, ha, hmod⟩ := uniformContinuous_iff.mp
            (CompactSpace.uniformContinuous_of_continuous h.continuous) (δ / 2) (half_pos hδ)
          refine ((hnull a ha).image fun y => h '' (f ⁻¹' {y})).subset ?_
          rintro _ ⟨⟨y, -, rfl⟩, hd⟩
          refine ⟨y, ?_, rfl⟩
          by_contra hc
          have hsmall : diam (h '' (f ⁻¹' {y})) ≤ δ / 2 :=
            diam_le_of_forall_dist_le (by positivity) (by
              rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
              exact (hmod ((dist_le_diam_of_mem (hcpt y).isBounded hx hx').trans_lt
                (not_le.mp hc))).le)
          linarith)
        (f ⁻¹' ball k ρ \ A) ((isOpen_ball.preimage hf).sdiff hA)
        (fun x hx => ⟨by simpa [show f x = k from hx] using hρ,
          fun hxA => disjoint_left.mp (hAf k hknt) hxA hx⟩) ε' hε'
      have hgU' : ∀ x, g x = x ∨ (dist (f x) k < ρ ∧ dist (f (g x)) k < ρ) := by
        intro x
        rcases em (g x = x) with he | he
        · exact Or.inl he
        refine Or.inr ⟨?_, ?_⟩ <;> by_contra hc
        · exact he (hgU fun h' => hc (by simpa using h'.1))
        · exact he (g.injective (hgU fun h' => hc (by simpa using h'.1)))
      refine ⟨h.trans g, fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun y => ?_⟩
      · rw [Homeomorph.trans_apply, hsupp x fun y hy => hx y (Finset.mem_insert_of_mem hy)]
        exact hgU fun h' => (hx k (Finset.mem_insert_self k S)).not_gt (by simpa using h'.1)
      · rw [Homeomorph.trans_apply, hhA hx]
        exact hgU fun h' => h'.2 hx
      · rcases hgU' (h x) with he | ⟨h1, h2⟩
        · rw [Homeomorph.trans_apply, he]; exact hclose x
        · rw [Homeomorph.trans_apply]
          have hx : h x = x := h.injective (hsupp (h x) (hfar (h x) h1))
          rw [hx] at h1 h2 ⊢
          linarith [dist_triangle_right (f (g x)) (f x) k, min_le_right r ε']
      · rcases eq_or_ne y k with rfl | hyk
        · refine Or.inr fun x hx x' hx' => ?_
          simp only [Homeomorph.trans_apply, hfixk hx, hfixk hx', id]
          exact hgk x hx x' hx'
        rcases hgL _ ⟨y, hyk, rfl⟩ with hg | hg
        · rcases hsize y with hy | hy
          · exact Or.inl ⟨fun x hx => (hg (mem_image_of_mem h hx)).trans (hy.1 hx),
              fun hc => (Finset.mem_insert.mp hc).elim hyk hy.2⟩
          · refine Or.inr fun x hx x' hx' => ?_
            simp only [Homeomorph.trans_apply, hg (mem_image_of_mem h hx),
              hg (mem_image_of_mem h hx'), id]
            exact hy x hx x' hx'
        · exact Or.inr fun x hx x' hx' =>
            hg _ (mem_image_of_mem h hx) _ (mem_image_of_mem h hx')
  obtain ⟨h, -, hhA, hclose, hsize⟩ := key (hnull ε' hε').toFinset
    fun y hy => (hnull ε' hε').mem_toFinset.mp hy
  refine ⟨h, fun x => (hclose x).trans_lt (by linarith), fun y => ?_, hhA⟩
  rcases hsize y with ⟨hid, hy⟩ | hy
  · rw [hid.image_eq, image_id]
    rw [(hnull ε' hε').mem_toFinset] at hy
    simp only [mem_ofPred_eq, not_le] at hy
    linarith
  · refine (diam_le_of_forall_dist_le (C := ε') hε'.le ?_).trans_lt (by linarith)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact hy x hx x' hx'

/-- A surjection of compact metric spaces whose fibres form a null family, those with two points
shrinking in null families, is a uniform limit of homeomorphisms that agree with it on a closed
set away from those fibres. -/
theorem exists_homeomorph_near_of_null [CompactSpace X] {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f)
    (hnull : ∀ δ : ℝ, 0 < δ → {y | δ ≤ diam (f ⁻¹' {y})}.Finite)
    (hshr : ∀ y, (f ⁻¹' {y}).Nontrivial → ShrinksInNullFamilies (f ⁻¹' {y}))
    {A : Set X} (hA : IsClosed A) (hAf : ∀ y, (f ⁻¹' {y}).Nontrivial → Disjoint A (f ⁻¹' {y}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, dist (f x) (g x) < ε) ∧ EqOn g f A :=
  ShrinkingCriterion.exists_homeomorph_near_eqOn hf hs
    (fun _ hδ => exists_homeomorph_shrink_fibres hf hnull hshr hA hAf hδ) hε

end DecompositionSpace
