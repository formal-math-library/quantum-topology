import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.Sum
import Canon.Lemmas.CobordismLow.Transfer.Relabelling
import Canon.Lemmas.CobordismLow.Transfer.ShearPlaneMap
import Canon.Lemmas.CobordismLow.WhiskerLeft
import Canon.Lemmas.CobordismLow.WhiskerRightExists

/-!
# Transfers of whiskerings

If `T` is a transfer of `S`, then a whiskering of `T` is a transfer of the corresponding
whiskering of `S`, along the relabellings glued with the relabelling of the whiskering bordisms.
On the right both whiskerings must use one profile and one correction of the frame.

## Main results

* `CobordismLow.FramedTwoBordism.IsTransfer.whiskerLeft`: transfers of left whiskerings.
* `CobordismLow.FramedTwoBordism.IsTransfer.whiskerRight`: transfers of right whiskerings.
* `CobordismLow.FramedTwoBordism.IsTransfer.exists_whiskerLeft`, `exists_whiskerRight`: such
  whiskerings exist.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface FramedBordism

/-- An isomorphism over the plane between surfaces that are sheets of framed 0-manifolds after a
time is a fixed map of positions on each line after that time. -/
theorem FramedSurface.PlaneMap.pos_eq_on_sheet {S T : FramedSurface} (P : PlaneMap S T)
    {Y Y' : FramedPoints} {s a : ℝ} {u : Ambient}
    (hS : ∀ t, a < t → ((s, (t, u)) : SurfaceSpace) ∈ S.carrier)
    (hT : ∀ t v, a < t → ((s, (t, v)) : SurfaceSpace) ∈ T.carrier → v ∈ Y'.carrier)
    {e : Y.Bijection Y'} {R : ℝ}
    (hR : ∀ t, a < t → R < t → P.pos (s, (t, u)) = e.toFun u) {t : ℝ} (ht : a < t) :
    P.pos (s, (t, u)) = e.toFun u := by
  have hc : ContinuousOn (fun τ : ℝ ↦ (overPlane P.pos (s, (τ, u))).2.2) (Ioi a) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn
      (P.isFramedMap.contDiffOn.continuousOn.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun τ hτ ↦ hS τ hτ)
  have hm : MapsTo (fun τ : ℝ ↦ (overPlane P.pos (s, (τ, u))).2.2) (Ioi a)
      (Y'.carrier : Set Ambient) := fun τ hτ ↦ hT τ _ hτ (P.isFramedMap.mapsTo (hS τ hτ))
  have key := isPreconnected_Ioi.constant_of_mapsTo Y'.carrier.finite_toSet.isDiscrete hc hm
    (mem_Ioi.2 ht) (mem_Ioi.2 (show a < max a R + 1 by linarith [le_max_left a R]))
  exact key.trans (hR _ (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)))

namespace FramedTwoBordism

variable {W W' X X' Y Y' Z Z' : FramedPoints} {e₀ : W.Bijection W'} {e : X.Bijection X'}
  {e' : Y.Bijection Y'} {e'' : Z.Bijection Z'}
  {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}
  {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
  {S : FramedTwoBordism M N} {T : FramedTwoBordism M' N'}

/-- Left whiskerings of a 2-bordism and of a transfer of it, by a bordism and a relabelled one,
are transfers along the glued relabellings. -/
theorem IsTransfer.whiskerLeft (h : IsTransfer r r' S T) {A : FramedBordism W X}
    {A' : FramedBordism W' X'} (s : Relabelling e₀ e A A')
    {U : FramedTwoBordism (A.comp M) (A.comp N)} {U' : FramedTwoBordism (A'.comp M') (A'.comp N')}
    (hU : IsWhiskerLeft A S U) (hU' : IsWhiskerLeft A' T U') :
    IsTransfer (s.glue r) (s.glue r') U U' := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨η₁, hη₁, hA, hS⟩ := hU
  obtain ⟨η₂, hη₂, hA', hT⟩ := hU'
  rw [← s.length_eq] at hA' hT
  obtain ⟨δs, hδs, hs⟩ := s.exists_collar
  set L := A.length
  set η := min (min η₁ η₂) (min δ δs)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hδ hδs)
  have i₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have i₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have i₃ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have i₄ : η ≤ δs := (min_le_right _ _).trans (min_le_right _ _)
  set W₁ : Set (ℝ × ℝ) := {x | x.2 < L + η}
  set W₂ : Set (ℝ × ℝ) := {x | L - η < x.2}
  have hS₁ : AgreeOn (heightTime ⁻¹' W₁) U.toSurface A.toSurface :=
    hA.mono fun q hq ↦ lt_of_lt_of_le (show q.2.1 < L + η from hq) (by linarith)
  have hT₁ : AgreeOn (heightTime ⁻¹' W₁) U'.toSurface A'.toSurface :=
    hA'.mono fun q hq ↦ lt_of_lt_of_le (show q.2.1 < L + η from hq) (by linarith)
  have hS₂ : AgreeOn (heightTime ⁻¹' W₂) U.toSurface (S.toSurface.translate 0 L) :=
    hS.mono fun q hq ↦ lt_of_le_of_lt (by linarith) (show L - η < q.2.1 from hq)
  have hT₂ : AgreeOn (heightTime ⁻¹' W₂) U'.toSurface (T.toSurface.translate 0 L) :=
    hT.mono fun q hq ↦ lt_of_le_of_lt (by linarith) (show L - η < q.2.1 from hq)
  have hmem : ∀ q ∈ U.toSurface.carrier, heightTime q ∈ W₂ →
      ((q.1, (q.2.1 - L, q.2.2)) : SurfaceSpace) ∈ S.toSurface.carrier := fun q hq h ↦ by
    have := mem_translate.1 ((hS₂ q h).1.1 hq)
    rwa [sub_zero] at this
  have hpos : ∀ q : SurfaceSpace,
      (P.translate 0 L).pos q = P.pos (q.1, (q.2.1 - L, q.2.2)) := fun q ↦ by
    rw [PlaneMap.pos_translate]
    congr 1
    simp [Prod.sub_def]
  obtain ⟨Q, hQ₁, hQ₂⟩ := PlaneMap.exists_glue (W₁ := W₁) (W₂ := W₂)
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    (fun x ↦ (lt_or_ge x.2 (L + η)).imp id fun h ↦ show L - η < x.2 by linarith)
    hS₁ hS₂ hT₁ hT₂ s.toPlaneMap (P.translate 0 L) (fun q hq h₁ h₂ ↦ by
      have h₁' : q.2.1 < L + η := h₁
      have h₂' : L - η < q.2.1 := h₂
      rw [hpos, (hP _ (hmem q hq h₂)).1 (show q.2.1 - L < δ by linarith)]
      exact (hs q ((hS₁ q h₁).1.1 hq)).2 (show L - δs < q.2.1 by linarith))
  set R' := max (R + L) (max R L)
  have j₁ : R + L ≤ R' := le_max_left _ _
  have j₂ : R ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have j₃ : L ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Q, R', η, hη, fun q hq ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun hs' ↦ ?_, fun hs' ↦ ?_⟩⟩
  · have h₁ : heightTime q ∈ W₁ := show q.2.1 < L + η by linarith [A.length_nonneg]
    exact (hQ₁ q hq h₁).trans ((hs q ((hS₁ q h₁).1.1 hq)).1 (by linarith))
  · have h₂ : heightTime q ∈ W₂ := show L - η < q.2.1 by linarith
    rw [hQ₂ q hq h₂, hpos]
    exact (hP _ (hmem q hq h₂)).2.1 (show R < q.2.1 - L by linarith)
  · rcases le_or_gt q.2.1 L with ht | ht
    · have h₁ : heightTime q ∈ W₁ := show q.2.1 < L + η by linarith
      exact (hQ₁ q hq h₁).trans (s.pos_glue_left r (q := q.2) ht).symm
    · have h₂ : heightTime q ∈ W₂ := show L - η < q.2.1 by linarith
      rw [hQ₂ q hq h₂, hpos, s.pos_glue_right r (q := q.2) ht]
      exact (hP _ (hmem q hq h₂)).2.2.1 (show q.1 < -R by linarith)
  · rcases le_or_gt q.2.1 L with ht | ht
    · have h₁ : heightTime q ∈ W₁ := show q.2.1 < L + η by linarith
      exact (hQ₁ q hq h₁).trans (s.pos_glue_left r' (q := q.2) ht).symm
    · have h₂ : heightTime q ∈ W₂ := show L - η < q.2.1 by linarith
      rw [hQ₂ q hq h₂, hpos, s.pos_glue_right r' (q := q.2) ht]
      exact (hP _ (hmem q hq h₂)).2.2.2 (show R < q.1 by linarith)

/-- Right whiskerings of a 2-bordism and of a transfer of it, by a bordism and a relabelled one,
made with one profile and one correction of the frame, are transfers along the glued
relabellings. -/
theorem IsTransfer.whiskerRight (h : IsTransfer r r' S T) {A : FramedBordism Y Z}
    {A' : FramedBordism Y' Z'} (s : Relabelling e' e'' A A')
    {U : FramedTwoBordism (M.comp A) (N.comp A)} {U' : FramedTwoBordism (M'.comp A') (N'.comp A')}
    {c μ : ℝ → ℝ} {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') (hc : IsProfile M.length N.length c)
    (hS : AgreeOn (rightOfCurve fun x ↦ c x - η) S.toSurface Y.sheet)
    (hUl : AgreeOn (leftOfCurve fun x ↦ c x + η) U.toSurface S.toSurface)
    (hUr : ∀ q ∈ rightOfCurve (fun x ↦ c x - η),
      (q ∈ U.toSurface.carrier ↔ unshear c q ∈ A.toSurface.carrier) ∧
        U.toSurface.frame q = A.toSurface.shearFrame c μ q)
    (hT : AgreeOn (rightOfCurve fun x ↦ c x - η') T.toSurface Y'.sheet)
    (hUl' : AgreeOn (leftOfCurve fun x ↦ c x + η') U'.toSurface T.toSurface)
    (hUr' : ∀ q ∈ rightOfCurve (fun x ↦ c x - η'),
      (q ∈ U'.toSurface.carrier ↔ unshear c q ∈ A'.toSurface.carrier) ∧
        U'.toSurface.frame q = A'.toSurface.shearFrame c μ q) :
    IsTransfer (r.glue s) (r'.glue s) U U' := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨δs, hδs, hs⟩ := s.exists_collar
  obtain ⟨K, hKl, hKr⟩ := hc.exists_eq
  obtain ⟨D, hD⟩ := exists_abs_le_of_eq_const hc.contDiff.continuous hKl hKr
  set θ := min (min η η') (min δ δs)
  have hθ : 0 < θ := lt_min (lt_min hη hη') (lt_min hδ hδs)
  have i₁ : θ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have i₂ : θ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have i₃ : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have i₄ : θ ≤ δs := (min_le_right _ _).trans (min_le_right _ _)
  set W₁ : Set (ℝ × ℝ) := {x | x.2 < c x.1 + θ}
  set W₂ : Set (ℝ × ℝ) := {x | c x.1 - θ < x.2}
  have hW₁ : IsOpen W₁ :=
    isOpen_lt continuous_snd ((hc.contDiff.continuous.comp continuous_fst).add continuous_const)
  have hW₂ : IsOpen W₂ :=
    isOpen_lt ((hc.contDiff.continuous.comp continuous_fst).sub continuous_const) continuous_snd
  have hW : IsOpen (heightTime ⁻¹' W₂) := hW₂.preimage continuous_heightTime
  have hS₁ : AgreeOn (heightTime ⁻¹' W₁) U.toSurface S.toSurface :=
    hUl.mono fun q hq ↦ lt_of_lt_of_le (show q.2.1 < c q.1 + θ from hq) (by linarith)
  have hT₁ : AgreeOn (heightTime ⁻¹' W₁) U'.toSurface T.toSurface :=
    hUl'.mono fun q hq ↦ lt_of_lt_of_le (show q.2.1 < c q.1 + θ from hq) (by linarith)
  obtain ⟨P₂, hP₂⟩ := exists_planeMap_shear A.isHeightInvariant A'.isHeightInvariant hW
    hc.contDiff s.isFramedMap s.isFramedMap_inv s.left_inv s.right_inv
    (fun q (hq : c q.1 - θ < q.2.1) ↦ hUr q (show c q.1 - η < q.2.1 by linarith))
    (fun q (hq : c q.1 - θ < q.2.1) ↦ hUr' q (show c q.1 - η' < q.2.1 by linarith))
  have hmem : ∀ q ∈ U.toSurface.carrier, heightTime q ∈ W₂ →
      unshear c q ∈ A.toSurface.carrier := fun q hq (h : c q.1 - θ < q.2.1) ↦
    (hUr q (show c q.1 - η < q.2.1 by linarith)).1.1 hq
  obtain ⟨Q, hQ₁, hQ₂⟩ := PlaneMap.exists_glue hW₁ hW₂
    (fun x ↦ (lt_or_ge x.2 (c x.1 + θ)).imp id fun h ↦ show c x.1 - θ < x.2 by linarith)
    hS₁ (agreeOn_restrict hW).symm hT₁ (agreeOn_restrict hW).symm P P₂
    (fun q hq h₁ h₂ ↦ by
      have h₁' : q.2.1 < c q.1 + θ := h₁
      have h₂' : c q.1 - θ < q.2.1 := h₂
      rw [hP₂, (hs _ (hmem q hq h₂)).1 (show q.2.1 - c q.1 < δs by linarith)]
      have hqY : q.2.2 ∈ Y.carrier :=
        (hS q (show c q.1 - η < q.2.1 by linarith)).1.1 ((hS₁ q h₁).1.1 hq)
      refine P.pos_eq_on_sheet (s := q.1) (a := c q.1 - θ) (R := R) (fun t ht ↦ ?_)
        (fun t v ht hv ↦ ?_) (fun t ha ht ↦ ?_) h₂'
      · exact (hS _ (show c q.1 - η < t by linarith)).1.2 hqY
      · exact (hT _ (show c q.1 - η' < t by linarith)).1.1 hv
      · exact (hP (q.1, (t, q.2.2))
          ((hS _ (show c q.1 - η < t by linarith)).1.2 hqY)).2.1 ht)
  set R' := max (max R K) (D + A.length)
  have j₁ : R ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have j₂ : K ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
  have j₃ : D + A.length ≤ R' := le_max_right _ _
  refine ⟨Q, R', θ, hθ, fun q hq ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun hs' ↦ ?_, fun hs' ↦ ?_⟩⟩
  · have h₁ : heightTime q ∈ W₁ := show q.2.1 < c q.1 + θ by linarith [hc.nonneg q.1]
    exact (hQ₁ q hq h₁).trans ((hP q ((hS₁ q h₁).1.1 hq)).1 (by linarith))
  · have hcD : c q.1 ≤ D := (le_abs_self _).trans (hD q.1)
    have h₂ : heightTime q ∈ W₂ := show c q.1 - θ < q.2.1 by linarith [A.length_nonneg]
    rw [hQ₂ q hq h₂, hP₂]
    exact (hs _ (hmem q hq h₂)).2 (show A.length - δs < q.2.1 - c q.1 by linarith)
  · have hcs : c q.1 = M.length := hKl q.1 (by linarith)
    rcases le_or_gt q.2.1 M.length with ht | ht
    · have h₁ : heightTime q ∈ W₁ := show q.2.1 < c q.1 + θ by linarith
      rw [hQ₁ q hq h₁, r.pos_glue_left s (q := q.2) ht]
      exact (hP q ((hS₁ q h₁).1.1 hq)).2.2.1 (by linarith)
    · have h₂ : heightTime q ∈ W₂ := show c q.1 - θ < q.2.1 by linarith
      rw [hQ₂ q hq h₂, hP₂, r.pos_glue_right s (q := q.2) ht]
      simp [unshear, hcs]
  · have hcs : c q.1 = N.length := hKr q.1 (by linarith)
    rcases le_or_gt q.2.1 N.length with ht | ht
    · have h₁ : heightTime q ∈ W₁ := show q.2.1 < c q.1 + θ by linarith
      rw [hQ₁ q hq h₁, r'.pos_glue_left s (q := q.2) ht]
      exact (hP q ((hS₁ q h₁).1.1 hq)).2.2.2 (by linarith)
    · have h₂ : heightTime q ∈ W₂ := show c q.1 - θ < q.2.1 by linarith
      rw [hQ₂ q hq h₂, hP₂, r'.pos_glue_right s (q := q.2) ht]
      simp [unshear, hcs]

/-- A 2-bordism and a transfer of it have left whiskerings that are transfers. -/
theorem IsTransfer.exists_whiskerLeft (h : IsTransfer r r' S T) {A : FramedBordism W X}
    {A' : FramedBordism W' X'} (s : Relabelling e₀ e A A') :
    ∃ U U', IsWhiskerLeft A S U ∧ IsWhiskerLeft A' T U' ∧
      IsTransfer (s.glue r) (s.glue r') U U' := by
  obtain ⟨U, hU⟩ := exists_isWhiskerLeft A S
  obtain ⟨U', hU'⟩ := exists_isWhiskerLeft A' T
  exact ⟨U, U', hU, hU', h.whiskerLeft s hU hU'⟩

/-- A 2-bordism and a transfer of it have right whiskerings that are transfers: both are made
with one profile beyond the two surfaces and one switch serving both whiskering bordisms. -/
theorem IsTransfer.exists_whiskerRight (h : IsTransfer r r' S T) {A : FramedBordism Y Z}
    {A' : FramedBordism Y' Z'} (s : Relabelling e' e'' A A') :
    ∃ U U', IsWhiskerRight S A U ∧ IsWhiskerRight T A' U' ∧
      IsTransfer (r.glue s) (r'.glue s) U U' := by
  obtain ⟨μ₁, η₁, hη₁, hμ₁, hμ₁0, hμ₁R, ht₁⟩ := A.exists_switch
  obtain ⟨μ₂, η₂, hη₂, hμ₂, hμ₂0, hμ₂R, ht₂⟩ := A'.exists_switch
  obtain ⟨δ₁, hδ₁, hA, -⟩ := A.exists_collar
  obtain ⟨δ₂, hδ₂, hA', -⟩ := A'.exists_collar
  obtain ⟨c, η, hη, hle, hc, hS, hT⟩ := exists_common_profile S T r.length_eq r'.length_eq
    (lt_min (lt_min hη₁ hη₂) (lt_min hδ₁ hδ₂))
  set μ : ℝ → ℝ := fun x ↦ 1 - (1 - μ₁ x) * (1 - μ₂ x) with hμdef
  have hμ : ContDiff ℝ ∞ μ :=
    contDiff_const.sub ((contDiff_const.sub hμ₁).mul (contDiff_const.sub hμ₂))
  simp only [le_min_iff] at hle
  have hμ0 : ∀ x < η, μ x = 0 := fun x hx ↦ by
    simp [hμdef, hμ₁0 x (by linarith), hμ₂0 x (by linarith)]
  have hμR : ∃ R, ∀ x, R < x → μ x = 0 := ⟨max A.length A'.length, fun x hx ↦ by
    simp only [max_lt_iff] at hx
    simp [hμdef, hμ₁R x (by linarith), hμ₂R x (by linarith)]⟩
  have hμ1 : ∀ x, μ₁ x = 1 ∨ μ₂ x = 1 → μ x = 1 := fun x hx ↦ by
    rcases hx with hx | hx <;> simp [hμdef, hx]
  obtain ⟨U, hUl, hUr⟩ := exists_isWhiskerRight_of_profile S A hη hc hμ hμ0 hμR
    (fun p hp hp' ↦ ht₁ p hp fun h ↦ hp' (hμ1 _ (Or.inl h))) hS
    (hA.mono fun q (hq : q.2.1 < η) ↦ show q.2.1 < δ₁ by linarith)
  have hc' : IsProfile M'.length N'.length c := r.length_eq ▸ r'.length_eq ▸ hc
  obtain ⟨U', hUl', hUr'⟩ := exists_isWhiskerRight_of_profile T A' hη hc' hμ hμ0 hμR
    (fun p hp hp' ↦ ht₂ p hp fun h ↦ hp' (hμ1 _ (Or.inr h))) hT
    (hA'.mono fun q (hq : q.2.1 < η) ↦ show q.2.1 < δ₂ by linarith)
  exact ⟨U, U', ⟨c, μ, η, hη, hc, hμ, hμ0, hS, hUl, hUr⟩,
    ⟨c, μ, η, hη, hc', hμ, hμ0, hT, hUl', hUr'⟩,
    h.whiskerRight s hη hη hc hS hUl hUr hT hUl' hUr'⟩

end FramedTwoBordism

end CobordismLow
