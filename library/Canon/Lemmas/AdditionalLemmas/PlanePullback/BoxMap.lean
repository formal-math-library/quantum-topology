import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Change

/-!
# Pullbacks of embedded bordisms along maps of boxes

A family of bordisms embedded in `ℝ^r × ℝ^d` is pulled back along a smooth family of maps of the box
coordinates. The result is a family again if the maps are transverse to it: together with the
directions which the family reaches because it is cut there, they reach all directions.

## Main definitions

* `AdditionalLemmas.IsBoxMap`: the maps of boxes that are transverse to all families with given cuts.
* `AdditionalLemmas.boxPullback`: the pullback of a family of embedded bordisms.

## Main results

* `AdditionalLemmas.mem_verticalSpace_boxPreimage`: its vertical tangent spaces.
-/

open Set HigherBord AdditionalLemmas.PBordSegal
open scoped ContDiff

namespace AdditionalLemmas

variable {r n d l : ℕ} {k k' : Fin d → ℕ}

/-- A smooth family of maps from the boxes of the intervals `K` to those of the intervals `I` is
transverse to the families with the intervals `I` if the coordinates before the first cut of the
image move in all directions, already when the coordinates from the first cut on are fixed. -/
structure IsBoxMap (I : ∀ j, IntSimplex (k j) l) (K : ∀ j, IntSimplex (k' j) l)
    (ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ) : Prop where
  smooth : ∃ G : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ, ContDiff ℝ ∞ G ∧
    ∀ t s, G (t, s.1) = ψ t s
  box : ∀ z ∈ boxFamily K, (ψ z.1 z.2, z.2) ∈ boxFamily I
  transverse : ∀ z ∈ boxFamily K, ∀ w : Fin d → ℝ,
    (∀ j j', j' ≤ j → ψ z.1 z.2 j' ∈ cuts (I j') z.2 → w j = 0) →
      ∃ t, fderiv ℝ (ψ · z.2) z.1 t = w ∧
        ∀ j j', j' ≤ j → z.1 j' ∈ cuts (K j') z.2 → t j = 0

variable {K : ∀ j, IntSimplex (k' j) l} {ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ}

/-- The map of total spaces that a map of boxes gives. -/
def boxTotal (ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ) (x : Total r d l) : Total r d l :=
  (x.1, ψ x.2.1 x.2.2, x.2.2)

section Ambient

variable {G : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ}

/-- The map of ambient spaces that a map of box coordinates gives. -/
def boxAmbient (r : ℕ) (G : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (e : Ambient r d l) :
    Ambient r d l :=
  (e.1, G e.2, e.2.2)

/-- The derivative of the map of ambient spaces. -/
theorem hasFDerivAt_boxAmbient (hG : ContDiff ℝ ∞ G) (e : Ambient r d l) :
    HasFDerivAt (boxAmbient r G) ((ContinuousLinearMap.fst ℝ _ _).prod
      (((fderiv ℝ G e.2).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) e :=
  hasFDerivAt_fst.prodMk ((((hG.differentiable (by simp)) e.2).hasFDerivAt.comp e
    hasFDerivAt_snd).prodMk (hasFDerivAt_snd.comp e hasFDerivAt_snd))

/-- The derivative of a map of box coordinates along the box. -/
theorem fderiv_box (hG : ContDiff ℝ ∞ G) (hψ : ∀ t s, G (t, s.1) = ψ t s) (t : Fin d → ℝ)
    (s : ExtSimplex l) (v : Fin d → ℝ) :
    fderiv ℝ G (t, s.1) (v, 0) = fderiv ℝ (ψ · s) t v := by
  have h : HasFDerivAt (fun t => G (t, s.1)) _ t :=
    ((hG.differentiable (by simp)) (t, s.1)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t s.1)
  simp only [hψ] at h
  rw [h.fderiv]
  rfl

/-- The map of ambient spaces extends the map of total spaces. -/
theorem boxAmbient_toAmbient (hψ : ∀ t s, G (t, s.1) = ψ t s) (x : Total r d l) :
    boxAmbient r G x.toAmbient = (boxTotal ψ x).toAmbient :=
  Prod.ext rfl (Prod.ext (hψ _ _) rfl)

/-- The preimage of a family under the map of ambient spaces. -/
theorem boxAmbient_preimage_image (hψ : ∀ t s, G (t, s.1) = ψ t s) (M : Set (Total r d l)) :
    boxAmbient r G ⁻¹' (Total.toAmbient '' M) = Total.toAmbient '' (boxTotal ψ ⁻¹' M) := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨y, hy, hye⟩
    have he : Total.toAmbient (e.1, e.2.1, y.2.2) = e :=
      Prod.ext rfl (Prod.ext rfl (congrArg (fun z => z.2.2) hye))
    rw [← he, boxAmbient_toAmbient hψ] at hye
    exact ⟨_, Total.toAmbient_injective hye ▸ hy, he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (boxAmbient_toAmbient hψ x).symm⟩

end Ambient

/-- The total space of the pullback of a family along a map of boxes. -/
def boxPreimage (K : ∀ j, IntSimplex (k' j) l) (ψ : (Fin d → ℝ) → ExtSimplex l → Fin d → ℝ)
    (M : Set (Total r d l)) : Set (Total r d l) :=
  {x | x.2 ∈ boxFamily K ∧ boxTotal ψ x ∈ M}

/-- The map of total spaces that a map of boxes gives is continuous. -/
theorem continuous_boxTotal {I : ∀ j, IntSimplex (k j) l} (h : IsBoxMap I K ψ) :
    Continuous (boxTotal (r := r) ψ) := by
  obtain ⟨G, hG, hGψ⟩ := h.smooth
  have h1 : Continuous fun x : Total r d l => (x.2.1, x.2.2.1) := by fun_prop
  exact continuous_fst.prodMk (((hG.continuous.comp h1).congr fun x => hGψ _ _).prodMk
    (continuous_snd.comp continuous_snd))

/-- The pullback of a family along a map of boxes has local equations. Their kernels reach all
directions of the simplex, together with all values of the box coordinates from a cut one on, and
the vertical vectors in them are those which the derivative of the map sends to the family. -/
theorem exists_equation_boxPreimage (σ : PBordSimplex r n d k l) (h : IsBoxMap σ.I K ψ)
    {x : Total r d l} (hx : x ∈ boxPreimage K ψ σ.M) :
    ∃ (c : ℕ) (F F' : Ambient r d l → Fin c → ℝ), c + (n + l) = Module.finrank ℝ (Ambient r d l) ∧
      IsLocalEquation (Total.toAmbient '' σ.M) (boxTotal ψ x).toAmbient F ∧
      IsLocalEquation (Total.toAmbient '' boxPreimage K ψ σ.M) x.toAmbient F' ∧
      (∀ v t, fderiv ℝ F' x.toAmbient (v, t, 0) =
        fderiv ℝ F (boxTotal ψ x).toAmbient (v, fderiv ℝ (ψ · x.2.2) x.2.1 t, 0)) ∧
      (∀ e, fderiv ℝ F' x.toAmbient e = 0 → ∑ j, e.2.2 j = 0) ∧
      ∀ (t : Fin d → ℝ) (v : Fin (l + 1) → ℝ), ∑ j, v j = 0 → ∃ e, fderiv ℝ F' x.toAmbient e = 0 ∧
        e.2.2 = v ∧ ∀ j j', j' ≤ j → x.2.1 j' ∈ cuts (K j') x.2.2 → e.2.1 j = t j := by
  obtain ⟨G, hG, hGψ⟩ := h.smooth
  obtain ⟨c, F, hc, hF, hsum, hdir⟩ := exists_equation σ hx.2
  obtain ⟨W, hW, hWK⟩ := exists_isOpen_ambient_box r K
  have hΦ := hasFDerivAt_boxAmbient (r := r) hG
  have hx' := boxAmbient_toAmbient (r := r) hGψ x
  have hΦs : ContDiff ℝ ∞ (boxAmbient r G) :=
    contDiff_fst.prodMk ((hG.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))
  set Φ := boxAmbient r G
  have hFΦ : ∀ e, fderiv ℝ (F ∘ Φ) x.toAmbient e =
      fderiv ℝ F (boxTotal ψ x).toAmbient (e.1, fderiv ℝ G (x.2.1, x.2.2.1) e.2, e.2.2) := by
    intro e
    rw [fderiv_comp _ (hF.1.differentiable (by simp) _) (hΦ _).differentiableAt, (hΦ _).fderiv, hx']
    rfl
  -- every value of the equation is reached with prescribed directions
  have key : ∀ (y : Ambient r d l) (t : Fin d → ℝ) (v : Fin (l + 1) → ℝ), ∑ j, v j = ∑ j, y.2.2 j →
      ∃ e : Ambient r d l, fderiv ℝ (F ∘ Φ) x.toAmbient e =
        fderiv ℝ F (boxTotal ψ x).toAmbient y ∧ e.2.2 = v ∧
          ∀ j j', j' ≤ j → x.2.1 j' ∈ cuts (K j') x.2.2 → e.2.1 j = t j := by
    intro y t v hv
    obtain ⟨e, he, he₂, he₁⟩ := hdir (y.2.1 - fderiv ℝ G (x.2.1, x.2.2.1) (t, v)) (y.2.2 - v)
      (by simp [Finset.sum_sub_distrib, hv])
    obtain ⟨u, hu, hu'⟩ := h.transverse _ hx.1
      (y.2.1 - fderiv ℝ G (x.2.1, x.2.2.1) (t, v) - e.2.1) fun j j' hj hj' =>
        sub_eq_zero.2 (he₁ j j' hj hj').symm
    refine ⟨(y.1 - e.1, t + u, v), ?_, rfl, fun j j' hj hj' => ?_⟩
    · have h1 : fderiv ℝ G (x.2.1, x.2.2.1) (t + u, v) = y.2.1 - e.2.1 := by
        rw [show ((t + u, v) : (Fin d → ℝ) × (Fin (l + 1) → ℝ)) = (t, v) + (u, 0) by simp, map_add,
          fderiv_box hG hGψ, hu]
        abel
      rw [hFΦ, h1, show ((y.1 - e.1, y.2.1 - e.2.1, v) : Ambient r d l) = y - e from
        Prod.ext rfl (Prod.ext rfl (by simp [he₂])), map_sub, he, sub_zero]
    · simp [hu' j j' hj hj']
  refine ⟨c, F, F ∘ Φ, hc, hF, ⟨hF.1.comp hΦs, fun y => ?_, ?_⟩, fun v t => ?_, fun e he => ?_,
    fun t v hv => ?_⟩
  · obtain ⟨y, rfl⟩ := hF.2.1 y
    obtain ⟨e, he, -⟩ := key y 0 y.2.2 rfl
    exact ⟨e, he⟩
  · obtain ⟨U, hU, hxU, hMU⟩ := hF.2.2
    refine ⟨Φ ⁻¹' U ∩ W, (hU.preimage hΦs.continuous).inter hW, ⟨?_, (hWK x).2 hx.1⟩, ?_⟩
    · rwa [mem_preimage, hx']
    · have hM : Total.toAmbient '' boxPreimage K ψ σ.M = Φ ⁻¹' (Total.toAmbient '' σ.M) ∩ W := by
        rw [boxAmbient_preimage_image hGψ, ← Total.image_inter_box _ K hWK]
        exact congrArg _ (Set.ext fun x => and_comm)
      ext e
      have := Set.ext_iff.1 hMU (Φ e)
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply, hM] at this ⊢
      tauto
  · rw [hFΦ, ← fderiv_box hG hGψ]
  · exact hsum (e.1, fderiv ℝ G (x.2.1, x.2.2.1) e.2, e.2.2) ((hFΦ e).symm.trans he)
  · obtain ⟨e, he, he'⟩ := key 0 t v (by simpa using hv)
    exact ⟨e, by simpa using he, he'⟩

/-- **The pullback of a family** of embedded bordisms along a map of boxes. -/
def boxPullback (σ : PBordSimplex r n d k l) (h : IsBoxMap σ.I K ψ) : PBordSimplex r n d k' l where
  I := K
  M := boxPreimage K ψ σ.M
  subset_box x hx := hx.1
  isBounded := σ.isBounded.subset <| by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨_, hx.2, rfl⟩
  isClosed x hx hxK := ⟨hxK, σ.isClosed _ ((continuous_boxTotal h).closure_preimage_subset _
    (closure_mono (fun _ hy => hy.2) hx)) (h.box _ hxK)⟩
  proper C hC hCc := by
    have hc : Continuous fun z : (Fin d → ℝ) × ExtSimplex l => (ψ z.1 z.2, z.2) :=
      (continuous_boxTotal (r := 0) h).snd.comp (Continuous.prodMk_right 0)
    have h1 := ((σ.proper _ (image_subset_iff.2 fun y hy => h.box y (hC hy))
      (hCc.image hc)).prod hCc).inter_right (isClosed_eq (continuous_snd.comp continuous_fst)
        (hc.comp continuous_snd))
    refine (congrArg IsCompact (Set.ext fun x => Iff.intro ?_ fun hx => ?_)).mp (h1.image
      (f := fun z : Total r d l × (Fin d → ℝ) × ExtSimplex l => (z.1.1, z.2)) (by fun_prop))
    · rintro ⟨z, ⟨⟨⟨hz, -⟩, hzC⟩, hzG⟩, rfl⟩
      refine ⟨⟨hC hzC, ?_⟩, hzC⟩
      rwa [show boxTotal ψ (z.1.1, z.2) = z.1 from Prod.ext rfl hzG.symm]
    · exact ⟨(boxTotal ψ x, x.2), ⟨⟨⟨hx.1.2, x.2, hx.2, rfl⟩, hx.2⟩, rfl⟩, rfl⟩
  submersion x hx := by
    obtain ⟨c, -, F, hc, -, hF, -, h1, h2⟩ := exists_equation_boxPreimage σ h hx
    refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he => (mem_simplexDirection _).2 (h1 e he),
      fun v hv => ?_⟩
    obtain ⟨e, he, hev, -⟩ := h2 0 v ((mem_simplexDirection _).1 hv)
    exact ⟨e, he, hev⟩
  cut_submersive j c x hx ha hb := by
    obtain ⟨c', -, F, hc, -, hF, -, h1, h2⟩ := exists_equation_boxPreimage σ h hx
    refine ⟨⟨x, hx, rfl⟩, c', F, hc, hF,
      fun e he => ⟨trivial, (mem_simplexDirection _).2 (h1 e he)⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hev, het⟩ := h2 (fun j' => open scoped Classical in
      if h : j ≤ j' then w.1 ⟨j', h⟩ else 0) w.2 ((mem_simplexDirection _).1 hw.2)
    exact ⟨e, he, Prod.ext (funext fun j' => (het j' j j'.2 (mem_iUnion.2 ⟨c, ha, hb⟩)).trans
      (dif_pos j'.2)) hev⟩

/-- A vector is a vertical tangent vector of the pullback if the derivative of the map of boxes
sends it to one of the family. -/
theorem mem_verticalSpace_boxPreimage (σ : PBordSimplex r n d k l) (h : IsBoxMap σ.I K ψ)
    {x : Total r d l} (hx : x ∈ boxPreimage K ψ σ.M) {a : (Fin r → ℝ) × (Fin d → ℝ)} :
    a ∈ verticalSpace (boxPreimage K ψ σ.M) x ↔
      (a.1, fderiv ℝ (ψ · x.2.2) x.2.1 a.2) ∈ verticalSpace σ.M (boxTotal ψ x) := by
  obtain ⟨c, F, F', -, hF, hF', hFF', -⟩ := exists_equation_boxPreimage σ h hx
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap,
    tangentSpace_eq_ker hF ⟨_, hx.2, rfl⟩, tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩]
  exact Eq.congr (hFF' _ _) rfl

end AdditionalLemmas
