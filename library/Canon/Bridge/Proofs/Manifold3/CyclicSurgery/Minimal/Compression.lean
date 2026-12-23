/-
Labels of a surface compressed along a disc that may cross the core of a filling.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Sides
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressLabelling

/-!
# Compressions that may cross the core of a filling

A space `W` contains a space `M` and a closed set `C` off `M`, the core of a filling, and the
complement of `C` retracts to `M`. A surface of `M` with labelled complement is compressed in `W`
along a chart whose outer shell lies in `M`. If the loops on the inner side off `C`, seen in `M`,
fix the label there and all its neighbours, the part of the compressed surface in `M` has a
labelled complement with equal or adjacent labels on the two sides, unchanged off the core of the
chart.

With `C` empty this is the labelling of a compression inside `M`.

## Main definitions

* `Manifold3.CyclicSurgery.IsShadow`: a path of `M` that is the retraction of a path of `W \ C`.

## Main results

* `Manifold3.CyclicSurgery.exists_labelling_compressed_sidesNear`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold unitInterval

namespace Manifold3.CyclicSurgery

open Canon

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {x₀ : M} {j : C(M, W)} {C : Set W}
  {r : C(↥Cᶜ, M)} {A : Set W}

/-- The path `η` of `M` is the retraction of a path of `A` off `C` between the same points. -/
def IsShadow (j : C(M, W)) (r : C(↥Cᶜ, M)) (A : Set W) {a b : M} (η : Path a b) : Prop :=
  ∃ γ : Path (j a) (j b), ∀ t, γ t ∈ A ∧ ∃ h : γ t ∈ Cᶜ, r ⟨γ t, h⟩ = η t

/-- Shadows compose. -/
theorem IsShadow.trans {a b c : M} {η : Path a b} {η' : Path b c} (h : IsShadow j r A η)
    (h' : IsShadow j r A η') : IsShadow j r A (η.trans η') := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨γ', hγ'⟩ := h'
  refine ⟨γ.trans γ', fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  exacts [hγ _, hγ' _]

/-- Shadows turn round. -/
theorem IsShadow.symm {a b : M} {η : Path a b} (h : IsShadow j r A η) :
    IsShadow j r A η.symm := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ.symm, fun t => by simpa using hγ _⟩

/-- Shadows in a set are shadows in a larger one. -/
theorem IsShadow.mono {A' : Set W} {a b : M} {η : Path a b} (h : IsShadow j r A η) (hA : A ⊆ A') :
    IsShadow j r A' η := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, fun t => ⟨hA (hγ t).1, (hγ t).2⟩⟩

/-- Points joined in `A` off `C` are joined by a shadow. -/
theorem exists_isShadow (hr : ∀ y (h : j y ∈ Cᶜ), r ⟨j y, h⟩ = y) {a b : M}
    (h : JoinedIn (A \ C) (j a) (j b)) : ∃ η : Path a b, IsShadow j r A η := by
  let γ := h.somePath
  let η : Path a b :=
    { toFun := fun t => r ⟨γ t, (h.somePath_mem t).2⟩
      continuous_toFun := r.continuous.comp (γ.continuous.subtype_mk _)
      source' := by simp [hr, γ]
      target' := by simp [hr, γ] }
  exact ⟨η, γ, fun t => ⟨(h.somePath_mem t).1, (h.somePath_mem t).2, rfl⟩⟩

/-- A path of `M` in `A` is its own shadow. -/
theorem isShadow_of_forall_mem (hr : ∀ y (h : j y ∈ Cᶜ), r ⟨j y, h⟩ = y)
    (hjC : ∀ y, j y ∉ C) {a b : M} (η : Path a b) (hη : ∀ t, j (η t) ∈ A) :
    IsShadow j r A η :=
  ⟨η.map j.continuous, fun t => ⟨hη t, hjC _, hr _ _⟩⟩

variable [T2Space W] [ChartedSpace (EuclideanHalfSpace 3) W]
  {V : Type*} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} {S : Set M} {S₀ : Set W}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) W}

/-- The part with norm below one in a compression chart. -/
private def innerPart (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) W) : Set W :=
  e '' {p ∈ e.source | ‖p.1‖ < 1}

omit [T2Space W] in
/-- The loops of the whole chart off the core act as loops of the inner side. -/
private theorem exists_inner_shadow (he : IsCompressionChart S₀ e) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hC : ∀ p ∈ e.source, c ≤ ‖p.1‖ → e p ∉ C)
    {a : M} {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ e.source) (hqa : e q = j a)
    (hqc : ‖q.1‖ = c) {η : Path a a} (hη : IsShadow j r e.target η) :
    ∃ η' : Path a a, IsShadow j r (innerPart e) η' ∧ η.Homotopic η' := by
  obtain ⟨γ, hγ⟩ := hη
  -- the factor that pushes a point into the disc of radius `c`
  let k : I → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s p =>
    (((1 - (s : ℝ)) + s * (c / max ‖p.1‖ c)) • p.1, p.2)
  have hmax : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, 0 < max ‖p.1‖ c := fun p =>
    lt_max_of_lt_right hc0
  have hfac : ∀ (s : I) (p : EuclideanSpace ℝ (Fin 2) × ℝ),
      0 < (1 - (s : ℝ)) + s * (c / max ‖p.1‖ c) ∧ (1 - (s : ℝ)) + s * (c / max ‖p.1‖ c) ≤ 1 := by
    intro s p
    have h1 : c / max ‖p.1‖ c ≤ 1 := (div_le_one (hmax p)).2 (le_max_right _ _)
    have h2 : 0 < c / max ‖p.1‖ c := div_pos hc0 (hmax p)
    constructor
    · rcases s.2.2.lt_or_eq with h | h
      · nlinarith [s.2.1]
      · rw [h]; linarith
    · nlinarith [s.2.1, s.2.2]
  have hkn : ∀ s p, ‖(k s p).1‖ = ((1 - (s : ℝ)) + s * (c / max ‖p.1‖ c)) * ‖p.1‖ := fun s p => by
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (hfac s p).1]
  have hks : ∀ s, ∀ p ∈ e.source, k s p ∈ e.source := fun s p hp => by
    obtain ⟨h1, h2⟩ := he.norm_lt_of_mem_source hp
    refine he.mem_source ?_ h2
    rw [hkn]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hfac s p).2) h1
  have hkC : ∀ s, ∀ p ∈ e.source, e p ∉ C → e (k s p) ∉ C := fun s p hp hpC => by
    rcases le_or_gt ‖p.1‖ c with h | h
    · have : c / max ‖p.1‖ c = 1 := by rw [max_eq_right h, div_self hc0.ne']
      convert hpC using 3
      simp [k, this]
    · refine hC _ (hks s p hp) ?_
      rw [hkn, max_eq_left h.le]
      have : 0 < ‖p.1‖ := hc0.trans h
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ this.ne']
      nlinarith [s.2.1, s.2.2]
  let P : I → EuclideanSpace ℝ (Fin 2) × ℝ := fun t => e.symm (γ t)
  have hP : Continuous P := e.continuousOn_symm.comp_continuous γ.continuous fun t => (hγ t).1
  have hPs : ∀ t, P t ∈ e.source := fun t => e.map_target (hγ t).1
  have heP : ∀ t, e (P t) = γ t := fun t => e.right_inv (hγ t).1
  have hPC : ∀ t, e (P t) ∉ C := fun t => by
    rw [heP]
    exact (hγ t).2.1
  have hend : ∀ s t, γ t = j a → e (k s (P t)) = γ t := fun s t ht => by
    have hPq : P t = q := by simp [P, ht, ← hqa, e.left_inv hq]
    rw [ht, hPq, ← hqa]
    congr 1
    simp [k, hqc, div_self hc0.ne']
  let H : I × I → W := fun st => e (k st.1 (P st.2))
  have hHc : Continuous H := by
    refine e.continuousOn.comp_continuous ?_ fun st => hks _ _ (hPs _)
    simp only [k]
    have hf : Continuous fun st : I × I => P st.2 := hP.comp continuous_snd
    refine ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
        ((hf.fst.norm).max continuous_const) fun st => (hmax _).ne'))).smul hf.fst).prodMk hf.snd)
  have hHC : ∀ st, H st ∈ Cᶜ := fun st => hkC _ _ (hPs _) (hPC _)
  let R : I × I → M := fun st => r ⟨H st, hHC st⟩
  have hRc : Continuous R := r.continuous.comp (hHc.subtype_mk _)
  have hR0 : ∀ t, R (0, t) = η t := fun t => by
    obtain ⟨_, h, hrt⟩ := hγ t
    rw [← hrt]
    refine congrArg r (Subtype.ext ?_)
    show e (k 0 (P t)) = γ t
    simp [k, heP]
  have hRend : ∀ s t, γ t = j a → R (s, t) = η t := fun s t ht => by
    obtain ⟨_, h, hrt⟩ := hγ t
    rw [← hrt]
    exact congrArg r (Subtype.ext (hend s t ht))
  let η' : Path a a :=
    { toFun := fun t => R (1, t)
      continuous_toFun := hRc.comp (Continuous.prodMk_right 1)
      source' := (hRend 1 0 γ.source).trans η.source
      target' := (hRend 1 1 γ.target).trans η.target }
  refine ⟨η', ⟨{ toFun := fun t => H (1, t)
                 continuous_toFun := hHc.comp (Continuous.prodMk_right 1)
                 source' := (hend 1 0 γ.source).trans γ.source
                 target' := (hend 1 1 γ.target).trans γ.target }, fun t => ?_⟩, ⟨?_⟩⟩
  · refine ⟨⟨k 1 (P t), ⟨hks _ _ (hPs t), ?_⟩, rfl⟩, hHC (1, t), rfl⟩
    rw [hkn]
    rcases le_or_gt ‖(P t).1‖ c with h | h
    · simp only [Set.Icc.coe_one, sub_self, zero_add, one_mul, max_eq_right h, div_self hc0.ne']
      linarith
    · simp only [Set.Icc.coe_one, sub_self, zero_add, one_mul, max_eq_left h.le]
      rw [div_mul_cancel₀ _ (hc0.trans h).ne']
      exact hc1
  · exact
    { toFun := R
      continuous_toFun := hRc
      map_zero_left := hR0
      map_one_left := fun t => rfl
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        exacts [hRend s 0 γ.source, hRend s 1 γ.target] }

/-- A surface of `M` with equal or adjacent labels on its sides is compressed along a chart of `W`
whose outer shell lies in `M`. When the inner side off the core is connected, misses the surface
seen in `M` and has loops fixing the label and its neighbours, the new surface in `M` again has
such a labelling, agreeing with the old one off the core of the chart. -/
theorem exists_labelling_compressed_sidesNear (hj : IsEmbedding j)
    (hjC : ∀ y, j y ∉ C) (hr : ∀ y (h : j y ∈ Cᶜ), r ⟨j y, h⟩ = y)
    (hS : ∀ y, j y ∈ S₀ ↔ y ∈ S) (he : IsCompressionChart S₀ e) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (houter : ∀ p ∈ e.source, ρ < ‖p.1‖ → e p ∈ range j)
    (hin : ∀ p ∈ e.source, ‖p.1‖ < 1 → ∀ h : e p ∈ Cᶜ, r ⟨e p, h⟩ ∉ S)
    (hconn : IsPathConnected ((e '' {p ∈ e.source | ‖p.1‖ < 1}) \ C))
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ) (hside : SidesNear T L)
    (hloop : ∀ (a : M) (ha : a ∈ Sᶜ), j a ∈ e '' {p ∈ e.source | ‖p.1‖ < 1} → ∀ η : Path a a,
      IsShadow j r (e '' {p ∈ e.source | ‖p.1‖ < 1}) η →
      ∀ (p : Path.Homotopic.Quotient x₀ a) (w : V),
        w = L.toFun a ha p ∨ T.Adj (L.toFun a ha p) w →
        FundamentalGroup.fromPath ((p.trans (.mk η)).trans p.symm) • w = w) :
    ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (j ⁻¹' compressed S₀ e)ᶜ,
      SidesNear T L' ∧
      ∀ (y : M) (hy' : y ∈ (j ⁻¹' compressed S₀ e)ᶜ) (hy : y ∈ Sᶜ),
        j y ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) →
        ∀ p, L'.toFun y hy' p = L.toFun y hy p := by
  classical
  set K : Set M := j ⁻¹' (e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)))
  have hK : IsClosed K := he.isClosed_image_core.preimage j.continuous
  have hKt : ∀ y ∈ K, j y ∈ e.target := fun y hy => he.image_core_subset hy
  set c : ℝ := (1 + ρ) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hρc : ρ < c := by linarith
  have hC : ∀ p ∈ e.source, c ≤ ‖p.1‖ → e p ∉ C := fun p hp h hpC => by
    obtain ⟨y, hy⟩ := houter p hp (hρc.trans_le h)
    exact hjC y (hy ▸ hpC)
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖(s • u, (0 : ℝ)).1‖ = s := fun s hs => by
    simp [norm_smul, hu, abs_of_nonneg hs]
  have hsrc : ∀ s : ℝ, 0 ≤ s → s < 2 → (s • u, (0 : ℝ)) ∈ e.source := fun s h0 h2 =>
    he.mem_source (by rw [hnorm s h0]; exact h2) (by simp)
  obtain ⟨ya, hya⟩ := houter _ (hsrc c hc0.le (by linarith)) (by rw [hnorm c hc0.le]; exact hρc)
  obtain ⟨yb, hyb⟩ := houter _ (hsrc (3 / 2) (by norm_num) (by norm_num))
    (by rw [hnorm _ (by norm_num)]; linarith)
  have hya_in : j ya ∈ innerPart e :=
    hya ▸ ⟨_, ⟨hsrc c hc0.le (by linarith), by rw [hnorm c hc0.le]; exact hc1⟩, rfl⟩
  have hmemS : ∀ p ∈ e.source, ‖p.1‖ ≠ 1 → ∀ y, j y = e p → y ∈ Sᶜ := fun p hp hne y hy hyS =>
    hne ((he.mem_iff p hp).1 (hy ▸ (hS y).2 hyS))
  have hyaS : ya ∈ Sᶜ := hmemS _ (hsrc c hc0.le (by linarith))
    (by rw [hnorm c hc0.le]; exact hc1.ne) ya hya
  have hybS : yb ∈ Sᶜ := hmemS _ (hsrc (3 / 2) (by norm_num) (by norm_num))
    (by rw [hnorm _ (by norm_num)]; norm_num) yb hyb
  -- the outer shell, and the whole chart off the core, are path connected
  set Sh : Set W := e '' {p | ‖p.1‖ ∈ Ioo ρ 2 ∧ p.2 ∈ Ioo (-1 : ℝ) 1}
  have hShs : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ∈ Ioo ρ 2 ∧ p.2 ∈ Ioo (-1 : ℝ) 1} ⊆
      e.source := fun p hp => he.mem_source hp.1.2 (abs_lt.2 hp.2)
  have hShp : IsPathConnected Sh := (isPathConnected_shell hρ0.le (by linarith)
    ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num)))).image'
      (e.continuousOn.mono hShs)
  have hpc : IsPathConnected (e.target \ C) := by
    have he' : e.target \ C = (innerPart e \ C) ∪ Sh := by
      ext x
      constructor
      · rintro ⟨hxt, hxC⟩
        have hs := e.map_target hxt
        rcases lt_or_ge ‖(e.symm x).1‖ 1 with h | h
        · exact Or.inl ⟨⟨_, ⟨hs, h⟩, e.right_inv hxt⟩, hxC⟩
        · exact Or.inr ⟨_, ⟨⟨by linarith, (he.norm_lt_of_mem_source hs).1⟩,
            abs_lt.1 (he.norm_lt_of_mem_source hs).2⟩, e.right_inv hxt⟩
      · rintro (⟨⟨p, hp, rfl⟩, hxC⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨e.map_source hp.1, hxC⟩
        · obtain ⟨y, hy⟩ := houter p (hShs hp) hp.1.1
          exact ⟨e.map_source (hShs hp), hy ▸ hjC y⟩
    rw [he']
    exact hconn.union hShp ⟨j ya, ⟨hya_in, hjC ya⟩,
      ⟨_, ⟨⟨by rw [hnorm c hc0.le]; exact hρc, by rw [hnorm c hc0.le]; linarith⟩, by simp⟩,
        hya.symm⟩⟩
  -- loops of the chart at the inner point fix the label there and its neighbours
  have hfix : ∀ (η : Path ya ya), IsShadow j r e.target η →
      ∀ (p : Path.Homotopic.Quotient x₀ ya) (w : V),
        w = L.toFun ya hyaS p ∨ T.Adj (L.toFun ya hyaS p) w →
        FundamentalGroup.fromPath ((p.trans (.mk η)).trans p.symm) • w = w := by
    intro η hη p w hw
    obtain ⟨η', hη', hom⟩ := exists_inner_shadow he hc0 hc1 hC (hsrc c hc0.le (by linarith))
      hya.symm (hnorm c hc0.le) hη
    rw [Path.Homotopic.Quotient.eq.2 hom]
    exact hloop ya hyaS hya_in η' hη' p w hw
  -- across the rim the labels are equal or adjacent
  obtain ⟨ys, hys⟩ := houter _ (hsrc 1 zero_le_one one_lt_two)
    (by rw [hnorm 1 zero_le_one]; exact hρ1)
  have hysS : ys ∈ S := (hS ys).1 (hys ▸ (he.mem_iff _ (hsrc 1 zero_le_one one_lt_two)).2
    (hnorm 1 zero_le_one))
  obtain ⟨O, hO, hOside⟩ := hside ys hysS
  obtain ⟨N, hN, hNO⟩ := hj.isInducing.isOpen_iff.1 (isOpen_interior (s := O))
  have hysN : j ys ∈ N := by
    rw [← mem_preimage, hNO]
    exact mem_interior_iff_mem_nhds.2 hO
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > (0 : ℝ), ∀ s ∈ Icc (1 - ε) (1 + ε), e (s • u, 0) ∈ N := by
    have hcont : ContinuousAt (fun s : ℝ => e (s • u, 0)) 1 := by
      refine ContinuousAt.comp (g := e) ?_ (by fun_prop)
      exact e.continuousAt (hsrc 1 zero_le_one one_lt_two)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hcont.preimage_mem_nhds (hN.mem_nhds (hys ▸ hysN)))
    refine ⟨ε / 2, by linarith, fun s hs => h ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set d : ℝ := min ε (min (1 - c) (1 / 2))
  have hd0 : 0 < d := lt_min hε (lt_min (by linarith) (by norm_num))
  have hdε : d ≤ ε := min_le_left _ _
  have hdc : d ≤ 1 - c := (min_le_right _ _).trans (min_le_left _ _)
  have hdh : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hseg : ∀ lo hi : ℝ, ρ < lo → lo ≤ hi → hi < 2 →
      ∀ a b, j a = e (lo • u, 0) → j b = e (hi • u, 0) →
      ∃ η : Path a b, ∀ t, ∃ s ∈ Icc lo hi, j (η t) = e (s • u, 0) := by
    intro lo hi hlo hle hhi a b ha hb
    have hmem : ∀ t : I, (1 - (t : ℝ)) * lo + t * hi ∈ Icc lo hi := fun t =>
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    have hex : ∀ t : I, ∃ y, j y = e (((1 - (t : ℝ)) * lo + t * hi) • u, 0) := fun t =>
      houter _ (hsrc _ (by linarith [(hmem t).1, hρ0]) (by linarith [(hmem t).2]))
        (by rw [hnorm _ (by linarith [(hmem t).1, hρ0])]; linarith [(hmem t).1])
    choose f hf using hex
    let η : Path a b :=
      { toFun := f
        continuous_toFun := hj.continuous_iff.2 (by
          rw [show j ∘ f = fun t : I => e (((1 - (t : ℝ)) * lo + t * hi) • u, (0 : ℝ)) from
            funext hf]
          refine e.continuousOn.comp_continuous (by fun_prop) fun t =>
            hsrc _ (by linarith [(hmem t).1, hρ0]) (by linarith [(hmem t).2]))
        source' := hj.injective (by rw [hf, ha]; simp)
        target' := hj.injective (by rw [hf, hb]; simp) }
    exact ⟨η, fun t => ⟨_, hmem t, hf t⟩⟩
  obtain ⟨y₁, hy₁⟩ := houter _ (hsrc (1 - d) (by linarith) (by linarith))
    (by rw [hnorm _ (by linarith)]; linarith)
  obtain ⟨y₂, hy₂⟩ := houter _ (hsrc (1 + d) (by linarith) (by linarith))
    (by rw [hnorm _ (by linarith)]; linarith)
  obtain ⟨θ₁, hθ₁⟩ := hseg c (1 - d) hρc (by linarith) (by linarith) ya y₁ hya hy₁
  obtain ⟨θ₂, hθ₂⟩ := hseg (1 - d) (1 + d) (by linarith) (by linarith) (by linarith) y₁ y₂ hy₁ hy₂
  obtain ⟨θ₃, hθ₃⟩ := hseg (1 + d) (3 / 2) (by linarith) (by linarith) (by norm_num) y₂ yb hy₂ hyb
  have hsegS : ∀ s : ℝ, 0 ≤ s → s < 2 → s ≠ 1 → ∀ y, j y = e (s • u, 0) → y ∈ Sᶜ :=
    fun s h0 h2 h1 y hy => hmemS _ (hsrc s h0 h2) (by rw [hnorm s h0]; exact h1) y hy
  have hy₁S := hsegS (1 - d) (by linarith) (by linarith) (by linarith) y₁ hy₁
  have hy₂S := hsegS (1 + d) (by linarith) (by linarith) (by linarith) y₂ hy₂
  set θ : Path ya yb := (θ₁.trans θ₂).trans θ₃
  have hθsh : IsShadow j r e.target θ := by
    have key : ∀ {a b : M} (η : Path a b) (lo hi : ℝ), 0 ≤ lo → hi < 2 →
        (∀ t, ∃ s ∈ Icc lo hi, j (η t) = e (s • u, 0)) → IsShadow j r e.target η :=
      fun η lo hi h0 h2 h => isShadow_of_forall_mem hr hjC η fun t => by
        obtain ⟨s, hs, he'⟩ := h t
        exact he' ▸ e.map_source (hsrc s (h0.trans hs.1) (hs.2.trans_lt h2))
    exact ((key θ₁ _ _ hc0.le (by linarith) hθ₁).trans
      (key θ₂ _ _ (by linarith) (by linarith) hθ₂)).trans
      (key θ₃ _ _ (by linarith) (by norm_num) hθ₃)
  have hrim : ∀ p : Path.Homotopic.Quotient x₀ ya,
      L.toFun yb hybS (p.trans (.mk θ)) = L.toFun ya hyaS p ∨
        T.Adj (L.toFun ya hyaS p) (L.toFun yb hybS (p.trans (.mk θ))) := by
    intro p
    have h1 : L.toFun y₁ hy₁S (p.trans (.mk θ₁)) = L.toFun ya hyaS p :=
      L.map_path ya y₁ hyaS hy₁S p θ₁ fun t => by
        obtain ⟨s, hs, he'⟩ := hθ₁ t
        exact hsegS s (hc0.le.trans hs.1) (by linarith [hs.2]) (by linarith [hs.2]) _ he'
    have h3 : L.toFun yb hybS ((p.trans (.mk (θ₁.trans θ₂))).trans (.mk θ₃)) =
        L.toFun y₂ hy₂S (p.trans (.mk (θ₁.trans θ₂))) :=
      L.map_path y₂ yb hy₂S hybS _ θ₃ fun t => by
        obtain ⟨s, hs, he'⟩ := hθ₃ t
        exact hsegS s (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1]) _ he'
    have h2 := hOside y₁ y₂ hy₁S hy₂S (p.trans (.mk θ₁)) θ₂ fun t => by
      obtain ⟨s, hs, he'⟩ := hθ₂ t
      refine interior_subset (hNO.le ?_)
      show j (θ₂ t) ∈ N
      exact he' ▸ hεN s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [h1, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans] at h2
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans] at h3
    rw [h3]
    exact h2
  -- labels read from either base point do not depend on the shadow
  have hinv_a : ∀ {y : M} (η η' : Path y ya), IsShadow j r e.target η →
      IsShadow j r e.target η' → ∀ (p : Path.Homotopic.Quotient x₀ y),
      L.toFun ya hyaS (p.trans (.mk η)) = L.toFun ya hyaS (p.trans (.mk η')) ∧
      L.toFun yb hybS ((p.trans (.mk η)).trans (.mk θ)) =
        L.toFun yb hybS ((p.trans (.mk η')).trans (.mk θ)) := by
    intro y η η' hη hη' p
    set q := p.trans (Path.Homotopic.Quotient.mk η') with hq
    set l : Path ya ya := η'.symm.trans η
    set g := FundamentalGroup.fromPath ((q.trans (.mk l)).trans q.symm) with hg
    have hgq : g.toPath.trans q = p.trans (.mk η) := by
      show ((q.trans (.mk l)).trans q.symm).trans q = _
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, hq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η'),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have hgfix : ∀ w, w = L.toFun ya hyaS q ∨ T.Adj (L.toFun ya hyaS q) w → g⁻¹ • w = w :=
      fun w hw => inv_smul_eq_iff.2 (hfix l (hη'.symm.trans hη) q w hw).symm
    refine ⟨?_, ?_⟩
    · rw [← hgq, L.map_loop]
      exact hgfix _ (Or.inl rfl)
    · rw [← hgq, Path.Homotopic.Quotient.trans_assoc, L.map_loop]
      exact hgfix _ (hrim q)
  -- the labels carried from the two sides
  have hex : ∀ y, j y ∈ e.target → ∃ η : Path y ya, IsShadow j r e.target η := fun y hy =>
    exists_isShadow hr (hpc.joinedIn _ ⟨hy, hjC y⟩ _ ⟨image_subset_iff.2
      (fun p hp => e.map_source hp.1) hya_in, hjC ya⟩)
  choose ch hch using hex
  let lab : ∀ y, j y ∈ e.target → Bool → Path.Homotopic.Quotient x₀ y → V := fun y hy b p =>
    if b then L.toFun ya hyaS (p.trans (.mk (ch y hy)))
    else L.toFun yb hybS ((p.trans (.mk (ch y hy))).trans (.mk θ))
  have hlab_adj : ∀ y hy b b' p, lab y hy b' p = lab y hy b p ∨
      T.Adj (lab y hy b p) (lab y hy b' p) := by
    intro y hy b b' p
    have h := hrim (p.trans (.mk (ch y hy)))
    rcases Bool.eq_false_or_eq_true b with rfl | rfl <;>
      rcases Bool.eq_false_or_eq_true b' with rfl | rfl <;> simp only [lab, ↓reduceIte,
        Bool.false_eq_true]
    · exact Or.inl trivial
    · exact h.imp_right id
    · exact h.imp Eq.symm SimpleGraph.Adj.symm
    · exact Or.inl trivial
  have hlab_path : ∀ y z hy hz b p (η : Path y z), IsShadow j r e.target η →
      lab z hz b (p.trans (.mk η)) = lab y hy b p := by
    intro y z hy hz b p η hη
    obtain ⟨h1, h2⟩ := hinv_a (η.trans (ch z hz)) (ch y hy) (hη.trans (hch z hz)) (hch y hy) p
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc] at h1 h2
    rcases Bool.eq_false_or_eq_true b with rfl | rfl <;>
      simp only [lab, ↓reduceIte, Bool.false_eq_true]
    exacts [h1, h2]
  -- the side of a point of the chart
  set gap : M → ℝ := fun y => ‖(e.symm (j y)).1‖ ^ 2 - compressionProfile (e.symm (j y)).2
  have hgap : ∀ y, j y ∈ e.target → ContinuousAt gap y := fun y hy => by
    have h1 : ContinuousAt (fun x => e.symm (j x)) y :=
      (e.continuousAt_symm hy).comp j.continuous.continuousAt
    exact (h1.fst.norm.pow 2).sub (compressionProfile.contDiff.continuous.continuousAt.comp h1.snd)
  set W' : Set M := (j ⁻¹' compressed S₀ e)ᶜ
  have hoff : ∀ y, y ∉ K → (y ∈ W' ↔ y ∈ Sᶜ) := fun y hy =>
    not_congr ((he.mem_compressed_iff_of_notMem_core hy).trans (hS y))
  have hne : ∀ y ∈ W', j y ∈ e.target → gap y ≠ 0 := fun y hy hyt h => hy (by
    rw [mem_preimage, ← e.right_inv hyt, IsCompressionChart.mem_compressed_iff (e.map_target hyt)]
    exact sub_eq_zero.1 h)
  let side : M → Bool := fun y => decide (gap y < 0)
  let f : ∀ y ∈ W', Path.Homotopic.Quotient x₀ y → V := fun y hy p =>
    if h : y ∈ K then lab y (hKt y h) (side y) p else L.toFun y ((hoff y h).1 hy) p
  -- off the core nothing changes
  have hagree : ∀ y (hy : j y ∈ e.target) (hyS : y ∈ Sᶜ), y ∉ K → ∀ p,
      lab y hy (side y) p = L.toFun y hyS p := by
    intro y hy hyS hyK p
    set P := e.symm (j y)
    have hPs : P ∈ e.source := e.map_target hy
    have heP : e P = j y := e.right_inv hy
    obtain ⟨hP2, hPt⟩ := he.norm_lt_of_mem_source hPs
    have hP1 : ‖P.1‖ ≠ 1 := fun h =>
      hyS ((hS y).1 (heP ▸ (he.mem_iff P hPs).2 h))
    rcases hP1.lt_or_gt with h | h
    · have h34 : 3 / 4 < |P.2| := not_le.1 fun hle =>
        hyK ⟨P, ⟨by simpa using h.le, abs_le.1 hle⟩, heP⟩
      have hs : side y = true := decide_eq_true (by
        show ‖P.1‖ ^ 2 - compressionProfile P.2 < 0
        rw [compressionProfile.eq_one h34.le]
        nlinarith [norm_nonneg P.1])
      rw [hs]
      simp only [lab, ↓reduceIte]
      obtain ⟨η, hη⟩ := exists_isShadow (A := innerPart e) hr
        (hconn.joinedIn (j y) ⟨⟨P, ⟨hPs, h⟩, heP⟩, hjC y⟩ (j ya) ⟨hya_in, hjC ya⟩)
      rw [(hinv_a (ch y hy) η (hch y hy)
        (hη.mono (image_subset_iff.2 fun q hq => e.map_source hq.1)) p).1]
      refine L.map_path y ya hyS hyaS p η fun t => ?_
      obtain ⟨γ, hγ⟩ := hη
      obtain ⟨⟨q, hq, hqt⟩, hC', hrt⟩ := hγ t
      rw [← hrt, mem_compl_iff]
      have := hin q hq.1 hq.2 (hqt.symm ▸ hC')
      convert this using 3
      exact Subtype.ext hqt.symm
    · have hs : side y = false := decide_eq_false (by
        show ¬ ‖P.1‖ ^ 2 - compressionProfile P.2 < 0
        nlinarith [compressionProfile.le_one P.2])
      rw [hs]
      simp only [lab, Bool.false_eq_true, ↓reduceIte]
      set Shell : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
        {p | ‖p.1‖ ∈ Ioo (1 : ℝ) 2 ∧ p.2 ∈ Ioo (-1 : ℝ) 1}
      have hShells : Shell ⊆ e.source := fun q hq => he.mem_source hq.1.2 (abs_lt.2 hq.2)
      have hpcs : IsPathConnected (e '' Shell) := (isPathConnected_shell zero_le_one one_lt_two
        ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num)))).image'
          (e.continuousOn.mono hShells)
      have hJ := hpcs.joinedIn (j y) ⟨P, ⟨⟨h, hP2⟩, abs_lt.1 hPt⟩, heP⟩ (j yb)
        ⟨_, ⟨by rw [hnorm _ (by norm_num)]; norm_num, by simp⟩, hyb.symm⟩
      have hJC : JoinedIn (e '' Shell \ C) (j y) (j yb) :=
        ⟨hJ.somePath, fun t => ⟨hJ.somePath_mem t, by
          obtain ⟨q, hq, hqt⟩ := hJ.somePath_mem t
          rw [← hqt]
          exact hC q (hShells hq) (by linarith [hq.1.1])⟩⟩
      obtain ⟨η, hη⟩ := exists_isShadow hr hJC
      have hηθ : IsShadow j r e.target (η.trans θ.symm) :=
        (hη.mono (image_subset_iff.2 fun q hq => e.map_source (hShells hq))).trans hθsh.symm
      rw [(hinv_a (ch y hy) _ (hch y hy) hηθ p).2, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
      refine L.map_path y yb hyS hybS p η fun t => ?_
      obtain ⟨γ, hγ⟩ := hη
      obtain ⟨⟨q, hq, hqt⟩, hC', hrt⟩ := hγ t
      obtain ⟨y', hy'⟩ := houter q (hShells hq) (by linarith [hq.1.1])
      rw [← hrt, show (⟨γ t, hC'⟩ : ↥Cᶜ) = ⟨j y', hjC y'⟩ from
        Subtype.ext (hqt.symm.trans hy'.symm), hr]
      exact hmemS q (hShells hq) (by linarith [hq.1.1]) y' hy'
  have hf : ∀ y (hy : y ∈ W') (hyt : j y ∈ e.target) p, f y hy p = lab y hyt (side y) p := by
    intro y hy hyt p
    by_cases h : y ∈ K
    · simp only [f, dif_pos h]
    · simp only [f, dif_neg h]
      exact (hagree y hyt _ h p).symm
  have hloop' : ∀ (y : M) (hy : y ∈ W') (g : FundamentalGroup M x₀)
      (p : Path.Homotopic.Quotient x₀ y), f y hy (g.toPath.trans p) = g⁻¹ • f y hy p := by
    intro y hy g p
    by_cases h : y ∈ K
    · simp only [f, dif_pos h, lab]
      split_ifs
      · rw [Path.Homotopic.Quotient.trans_assoc]
        exact L.map_loop _ _ g _
      · have := L.map_loop yb hybS g ((p.trans (.mk (ch y (hKt y h)))).trans (.mk θ))
        rwa [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc] at this
    · simp only [f, dif_neg h]
      exact L.map_loop _ _ g _
  have hlocal : ∀ z ∈ W', ∃ O' ∈ 𝓝 z, ∀ (a b : M) (ha : a ∈ W') (hb : b ∈ W')
      (p : Path.Homotopic.Quotient x₀ a) (η : Path a b), (∀ t, η t ∈ O' ∩ W') →
      f b hb (p.trans (.mk η)) = f a ha p := by
    intro z hz
    by_cases hzt : j z ∈ e.target
    · have hd := (hne z hz hzt)
      set G : Set M := j ⁻¹' e.target ∩ {y | side y = side z}
      have hG : G ∈ 𝓝 z := by
        refine inter_mem ((e.open_target.preimage j.continuous).mem_nhds hzt) ?_
        rcases hd.lt_or_gt with h | h
        · filter_upwards [(hgap z hzt).preimage_mem_nhds (Iio_mem_nhds h)] with y hy
          exact (decide_eq_true (p := gap y < 0) hy).trans (decide_eq_true h).symm
        · filter_upwards [(hgap z hzt).preimage_mem_nhds (Ioi_mem_nhds h)] with y hy
          exact (decide_eq_false (p := gap y < 0) (not_lt.2 (le_of_lt hy))).trans
            (decide_eq_false (not_lt.2 h.le)).symm
      refine ⟨G, hG, fun a b ha hb p η hη => ?_⟩
      have ha' : a ∈ G := η.source ▸ (hη 0).1
      have hb' : b ∈ G := η.target ▸ (hη 1).1
      rw [hf b hb hb'.1, hf a ha ha'.1, show side b = side z from hb'.2,
        show side a = side z from ha'.2]
      exact hlab_path a b ha'.1 hb'.1 _ p η
        (isShadow_of_forall_mem hr hjC η fun t => (hη t).1.1)
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds fun h => hzt (hKt z h), fun a b ha hb p η hη => ?_⟩
      have haK : a ∉ K := η.source ▸ (hη 0).1
      have hbK : b ∉ K := η.target ▸ (hη 1).1
      simp only [f, dif_neg haK, dif_neg hbK]
      exact L.map_path a b _ _ p η fun t => (hoff _ (hη t).1).1 (hη t).2
  refine ⟨Labelling.ofLocal f hloop' hlocal, ?_, fun y hy' hy hyK p => ?_⟩
  · intro x hx
    by_cases hxt : j x ∈ e.target
    · refine ⟨j ⁻¹' e.target, (e.open_target.preimage j.continuous).mem_nhds hxt,
        fun y z hy hz p η hη => ?_⟩
      have hyt : j y ∈ e.target := by simpa using hη 0
      have hzt : j z ∈ e.target := by simpa using hη 1
      show f z hz _ = f y hy p ∨ T.Adj (f y hy p) (f z hz _)
      rw [hf y hy hyt, hf z hz hzt,
        hlab_path y z hyt hzt _ p η (isShadow_of_forall_mem hr hjC η hη)]
      exact hlab_adj y hyt _ _ p
    · have hxK : x ∉ K := fun h => hxt (hKt x h)
      obtain ⟨O', hO', h'⟩ := hside x ((hS x).1 ((he.mem_compressed_iff_of_notMem_core hxK).1 hx))
      refine ⟨O' ∩ Kᶜ, inter_mem hO' (hK.isOpen_compl.mem_nhds hxK), fun y z hy hz p η hη => ?_⟩
      have hyK : y ∉ K := η.source ▸ (hη 0).2
      have hzK : z ∉ K := η.target ▸ (hη 1).2
      show f z hz _ = f y hy p ∨ T.Adj (f y hy p) (f z hz _)
      simp only [f, dif_neg hyK, dif_neg hzK]
      exact h' y z _ _ p η fun t => (hη t).1
  · show f y hy' p = _
    simp only [f, dif_neg (show y ∉ K from hyK)]

end Manifold3.CyclicSurgery
