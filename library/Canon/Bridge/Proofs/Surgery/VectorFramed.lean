import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Knot.SelfLinking

/-!
# Framed links with a vector field in period `2π` and in period one

A framed link `Knot.FramedLink` of `ℝ³` is a framed link `Canon.SpatialFramedLink` after the
change of parameter `t ↦ 2πt`, the field being read at the same points. Its framing numbers are
the Gauss linking integrals of the components with their small push-offs, divided by `4π`, so for
a knot they are the self-linking number. Framed links are equivalent exactly when they are
isotopic in period one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Filter

namespace Knot

namespace FramedLink

variable {n : ℕ}

/-- A framed link of period `2π` as a framed link of period one, by `t ↦ 2πt`. -/
def toPeriodOneFramed (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Canon.SpatialFramedLink where
  toLink := K.toLink.toPeriodOne
  framing i t := K.framing i (2 * π * t)
  isFraming i :=
    { smooth := (K.contDiff_framing i).comp (contDiff_const.mul contDiff_id)
      periodic := fun t => by
        simp only [mul_add, mul_one]
        exact K.periodic_framing i _
      ne_smul_deriv := fun t c h => K.not_tangent i (2 * π * t) (c * (2 * π)) (by
        rw [h, mul_smul]
        exact congrArg (c • ·) (Link.deriv_curve_comp_const_mul (K.toFun i) (2 * π) t)) }

/-- The link of a framed link of period one. -/
@[simp] theorem toPeriodOneFramed_toLink (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    K.toPeriodOneFramed.toLink = K.toLink.toPeriodOne := rfl

/-- The framing vectors of a framed link of period one. -/
@[simp] theorem toPeriodOneFramed_framing (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) :
    K.toPeriodOneFramed.framing i t = K.framing i (2 * π * t) := rfl

/-- A framed link of period one as a framed link of period `2π`, by `t ↦ t / 2π`, its components
numbered by an equivalence. -/
def ofPeriodOneFramed (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) :
    FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toLink := Link.ofPeriodOne F.toLink e
  framing i t := F.framing (e i) ((2 * π)⁻¹ * t)
  contDiff_framing' i := (F.isFraming _).smooth.comp (contDiff_const.mul contDiff_id)
  periodic_framing' i t := by
    simp only [mul_add, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
    exact (F.isFraming _).periodic _
  not_tangent' i t c h := (F.isFraming (e i)).ne_smul_deriv ((2 * π)⁻¹ * t) (c * (2 * π)⁻¹) (by
    rw [h, mul_smul]
    exact congrArg (c • ·) (Link.deriv_curve_comp_const_mul (F.curve (e i)) (2 * π)⁻¹ t))

/-- Passing to period one and back gives the same framed link. -/
theorem ofPeriodOneFramed_toPeriodOneFramed (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ofPeriodOneFramed K.toPeriodOneFramed (Equiv.refl _) = K := by
  refine ext' (fun i t => ?_) fun i t => ?_
  · show K.toFun i (2 * π * ((2 * π)⁻¹ * t)) = _
    rw [mul_inv_cancel_left₀ (by positivity)]
  · show K.framing i (2 * π * ((2 * π)⁻¹ * t)) = _
    rw [mul_inv_cancel_left₀ (by positivity)]

/-- The Gauss integral of a component and its push-off, read in period one. -/
theorem gaussLinkingIntegral_pushOff_toPeriodOneFramed
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) {ε : ℝ}
    (hne : ∀ s t, K.toFun i s ≠ K.pushoff i ε t) :
    Canon.gaussLinkingIntegral (K.toPeriodOneFramed.curve i)
        (K.toPeriodOneFramed.pushOff i ε) =
      linkingIntegral (K.toFun i) (K.pushoff i ε) / (4 * π) := by
  have hc : K.toPeriodOneFramed.curve i = fun t => K.toFun i (2 * π * t) := rfl
  have hp : K.toPeriodOneFramed.pushOff i ε = fun t => K.pushoff i ε (2 * π * t) := rfl
  have hs : ContDiff ℝ ∞ (K.pushoff i ε) :=
    (K.toLink.contDiff i).add ((K.contDiff_framing i).const_smul ε)
  have hper : Periodic (K.pushoff i ε) (2 * π) := fun t =>
    show K.toFun i (t + 2 * π) + ε • K.framing i (t + 2 * π) = _ by
      rw [K.periodic_framing i t]
      exact congrArg (· + _) (K.toLink.periodic i t)
  rw [hc, hp]
  exact gaussLinkingIntegral_comp_two_pi (α := K.toFun i) (β := K.pushoff i ε)
    ((K.toLink.contDiff i).of_le (by simp)) (hs.of_le (by simp)) (K.toLink.periodic i) hper hne

/-- The framing numbers in period one are the integers `k i` for which small push-offs have
Gauss linking integral `4π k i` with their components. -/
theorem exists_forall_linkingIntegral_pushoff_eq_framingNumber
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.pushoff i ε) =
          4 * π * K.toPeriodOneFramed.framingNumber i ∧
        ∃ P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2, P 0 = K.toFun i ∧ P
            1 = K.pushoff i ε := by
  obtain ⟨k, ε₀, hε₀, hk⟩ := K.exists_int_forall_linkingIntegral_pushoff
  have hkn : ∀ i, K.toPeriodOneFramed.framingNumber i = k i := fun i => by
    refine Canon.SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ i ?_
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    obtain ⟨hI, P, hP0, hP1⟩ := hk ε hε.1 hε.2 i
    refine (K.gaussLinkingIntegral_pushOff_toPeriodOneFramed i fun s t h => ?_).trans ?_
    · rw [← hP0, ← hP1] at h
      exact absurd (P.injective h).1 (by decide)
    · rw [hI]
      field_simp
  exact ⟨ε₀, hε₀, fun ε h0 h1 i => ⟨by rw [hkn i]; exact (hk ε h0 h1 i).1, (hk ε h0 h1 i).2⟩⟩

/-- The framing number in period one of a framed knot is its self-linking number. -/
theorem isSelfLinkingNumber_iff_framingNumber (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {z : ℤ}
    :
    K.IsSelfLinkingNumber z ↔ K.toPeriodOneFramed.framingNumber (0 : Fin 1) = z := by
  obtain ⟨ε₀, hε₀, hk⟩ := K.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have key : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 2, P 0 = K.toFun 0 →
      P 1 = K.pushoff 0 ε →
        P.linkingNumber 0 1 = K.toPeriodOneFramed.framingNumber (0 : Fin 1) := by
    intro ε h0 h1 P hP0 hP1
    rw [P.linkingNumber_of_ne (by decide), hP0, hP1, (hk ε h0 h1 0).1,
      mul_div_cancel_left₀ _ (by positivity), round_intCast]
  constructor
  · rintro ⟨ε₁, hε₁, h⟩
    obtain ⟨P, hP0, hP1, hz⟩ := h (min ε₁ ε₀) (lt_min hε₁ hε₀) (min_le_left _ _)
    exact (key _ (lt_min hε₁ hε₀) (min_le_right _ _) P hP0 hP1).symm.trans hz
  · rintro rfl
    refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
    obtain ⟨P, hP0, hP1⟩ := (hk ε h0 h1 0).2
    exact ⟨P, hP0, hP1, key ε h0 h1 P hP0 hP1⟩

/-- Isotopic framed links have the same framing numbers in period one. -/
theorem IsotopicB.framingNumber_toPeriodOneFramed_eq
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsotopicB K') (i : Fin n) :
    K'.toPeriodOneFramed.framingNumber i = K.toPeriodOneFramed.framingNumber i := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨a, ha, hK⟩ := K.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  obtain ⟨b, hb, hK'⟩ := K'.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have h0 : (0 : ℝ) < min ε₁ (min a b) := lt_min hε₁ (lt_min ha hb)
  have e := h₁ _ h0 (min_le_left _ _) i
  rw [(hK _ h0 ((min_le_right _ _).trans (min_le_left _ _)) i).1,
    (hK' _ h0 ((min_le_right _ _).trans (min_le_right _ _)) i).1] at e
  exact_mod_cast (mul_left_cancel₀ (by positivity : (4 * π) ≠ 0) e).symm

/-- Isotopic framed links are isotopic in period one, with the same numbers of components. -/
theorem IsotopicB.isIsotopicVia_toPeriodOneFramed {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsotopicB K') :
    K.toPeriodOneFramed.IsIsotopicVia K'.toPeriodOneFramed (Equiv.refl _) := by
  have hn := h.framingNumber_toPeriodOneFramed_eq
  obtain ⟨G, hG, -, h0, h1⟩ := h
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry fun u t => (G u).toFun i (2 * π * t)) := fun i =>
    (hG i).comp (f := fun p : ℝ × ℝ => (p.1, 2 * π * p.2))
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents),
      ∀ i, M.curve (e i) = fun t => (G u).toFun i (2 * π * t) :=
    fun u _ => ⟨(G u).toLink.toPeriodOne, Equiv.refl (Fin n), fun i => rfl⟩
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun i u t => (G u).toFun i (2 * π * t)) hH (a := 0) (b := 1) hfam
  simp only [h0, h1] at hψ
  exact Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := K.toPeriodOneFramed)
    (G := K'.toPeriodOneFramed) (Equiv.refl (Fin n)) ψ (fun _ => .id) hψ hn

/-- Equivalent framed links are isotopic in period one. -/
theorem Equivalent.isIsotopic_toPeriodOneFramed {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.Equivalent K') : K.toPeriodOneFramed.IsIsotopic K'.toPeriodOneFramed := by
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  have hv : ∀ i : Fin n, K.framing i = K.framing (σ (σ.symm i)) := fun i => by
    rw [Equiv.apply_symm_apply]
  have hc : ∀ i : Fin n, K.toFun i = K.toFun (σ (σ.symm i)) := fun i => by
    rw [Equiv.apply_symm_apply]
  refine Canon.SpatialFramedLink.IsIsotopic.trans
    (G := (K.reindex σ).toPeriodOneFramed) ⟨σ.symm, Canon.AmbientIsotopy.refl,
    fun _ => .id, fun (i : Fin n) t => congrFun (hc i) _, fun (i : Fin n) => ?_⟩
    ⟨_, hσ.isIsotopicVia_toPeriodOneFramed⟩
  have hl : ∀ t : ℝ, (K.reindex σ).toPeriodOneFramed.curve (σ.symm i) t =
      K.toPeriodOneFramed.curve i t := fun t => (congrFun (hc i) _).symm
  have hr : ∀ t : ℝ, (K.reindex σ).toPeriodOneFramed.framing (σ.symm i) t =
      K.toPeriodOneFramed.framing i t := fun t => (congrFun (hv i) _).symm
  have := (K.toPeriodOneFramed.isFraming i).homotopic_refl
  simp only [Canon.AmbientIsotopy.refl, Canon.CircleReparam.id]
  convert this using 1
  · exact funext hl
  · funext t; simp
  · exact funext hr

/-- A smooth family of framed links of period one gives an isotopy between framed links of period
`2π` that are its ends read by `t ↦ t / 2π`. -/
theorem isotopicB_of_periodOne_family {Γ W : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u i, Periodic (Γ u i) 1) (hd : ∀ u i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hW : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 i p.2)
    (hfr : ∀ u i, Canon.IsFraming (Γ u i) (W u i)) {L L' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h₀ : ∀ i t, L.toFun i t = Γ 0 i ((2 * π)⁻¹ * t))
    (h₀' : ∀ i t, L.framing i t = W 0 i ((2 * π)⁻¹ * t))
    (h₁ : ∀ i t, L'.toFun i t = Γ 1 i ((2 * π)⁻¹ * t))
    (h₁' : ∀ i t, L'.framing i t = W 1 i ((2 * π)⁻¹ * t)) : L.IsotopicB L' := by
  have hπ : (2 * π) ≠ 0 := by positivity
  refine isotopic_of_family L L' (fun u i t => Γ u i ((2 * π)⁻¹ * t))
    (fun u i t => W u i ((2 * π)⁻¹ * t))
    (fun i => (hΓ i).comp (f := fun p : ℝ × ℝ => (p.1, (2 * π)⁻¹ * p.2))
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun i => (hW i).comp (f := fun p : ℝ × ℝ => (p.1, (2 * π)⁻¹ * p.2))
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun u _ i t => ?_) (fun u _ i t => ?_) (fun u _ i j a b h => ?_) (fun u _ i t => ?_)
    (fun u _ i t c h => ?_) (fun i t => (h₀ i t).symm) (fun i t => (h₀' i t).symm)
    (fun i t => (h₁ i t).symm) (fun i t => (h₁' i t).symm)
  · simp only [mul_add, inv_mul_cancel₀ hπ]
    exact hper u i _
  · rw [Link.deriv_curve_comp_const_mul]
    exact smul_ne_zero (inv_ne_zero hπ) (hd u i _)
  · obtain ⟨hij, k, hk⟩ := hinj u i j _ _ h
    refine ⟨hij, -k, ?_⟩
    field_simp at hk
    push_cast
    linear_combination -hk
  · simp only [mul_add, inv_mul_cancel₀ hπ]
    exact (hfr u i).periodic _
  · rw [Link.deriv_curve_comp_const_mul, smul_smul] at h
    exact (hfr u i).ne_smul_deriv _ _ h

/-- Framed links of period one that are isotopic are, read in period `2π` with matching numbers of
components, isotopic as framed links. -/
theorem isotopicB_ofPeriodOneFramed {F G : Canon.SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (a : Fin n ≃ Fin F.numComponents) :
    (ofPeriodOneFramed F a).IsotopicB (ofPeriodOneFramed G (a.trans e)) := by
  obtain ⟨ψ, r, H, K⟩ := h
  choose W hWs hWf hW0 hW1 using K
  have hψu : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) := fun u =>
    ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψu' : ∀ u, ContDiff ℝ ∞ (ψ.invFun u) := fun u =>
    ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ (g : Fin F.numComponents → Canon.CircleReparam) i,
      Periodic (fun t => G.curve (e i) ((g i).toFun t)) 1 :=
    fun g i => Canon.periodic_comp_circleReparam (G.periodic _) _
  have hinj : ∀ (g : Fin F.numComponents → Canon.CircleReparam) i j s t,
      G.curve (e (a i)) ((g (a i)).toFun s) = G.curve (e (a j)) ((g (a j)).toFun t) →
        i = j ∧ ∃ k : ℤ, t = s + k := by
    intro g i j s t h
    obtain rfl : i = j := a.injective (e.injective (G.eq_imp _ _ _ _ h).1)
    exact ⟨rfl, G.toLink.exists_int_of_comp_circleReparam_eq _ _ h⟩
  -- the links between the three deformations
  let M : Canon.Link :=
    { numComponents := F.numComponents
      curve := fun i t => G.curve (e i) ((r i).toFun t)
      smooth := fun i => (G.smooth _).comp (r i).smooth
      periodic := fun i => hper r i
      deriv_ne_zero := fun i => G.toLink.deriv_comp_circleReparam_ne_zero _ _
      eq_imp := fun i j s t h => by
        obtain rfl : i = j := e.injective (G.eq_imp _ _ _ _ h).1
        exact ⟨rfl, G.toLink.exists_int_of_comp_circleReparam_eq _ _ h⟩ }
  let M₀ : Canon.SpatialFramedLink := ⟨M, fun i => W i 0, fun i => hWf i 0⟩
  let M₁ : Canon.SpatialFramedLink := ⟨M, fun i => W i 1, fun i => hWf i 1⟩
  have h1 : (ofPeriodOneFramed F a).IsotopicB (ofPeriodOneFramed M₀ a) := by
    refine isotopicB_of_periodOne_family (Γ := fun u i t => ψ.toFun u (F.curve (a i) t))
      (W := fun u i t => fderiv ℝ (ψ.toFun u) (F.curve (a i) t) (F.framing (a i) t))
      (fun i => ψ.smooth.comp (contDiff_fst.prodMk ((F.smooth _).comp contDiff_snd)))
      (fun u i => (F.periodic _).comp _) (fun u i t hz => ?_) (fun u i j s t he => ?_)
      (fun i => ?_)
      (fun u i => (F.isFraming _).map (hψu u) (hψu' u) (ψ.left_inv u) (F.smooth _) (F.periodic _))
      (fun i t => (ψ.map_zero _).symm) (fun i t => ?_) (fun i t => (H _ _).symm)
      fun i t => congrFun (hW0 (a i)) _
    · have hd := ((hψu u).differentiable (by simp) (F.curve (a i) t)).hasFDerivAt.comp_hasDerivAt t
        ((F.smooth (a i)).differentiable (by simp) t).hasDerivAt
      have hinv := ((hψu' u).differentiable (by simp)
        (ψ.toFun u (F.curve (a i) t))).hasFDerivAt.comp_hasDerivAt t hd
      rw [show ψ.invFun u ∘ ψ.toFun u ∘ F.curve (a i) = F.curve (a i) from
        funext fun x => ψ.left_inv u _] at hinv
      refine F.deriv_ne_zero (a i) t (hinv.deriv.trans ?_)
      rw [← hd.deriv, show ψ.toFun u ∘ F.curve (a i) = fun t => ψ.toFun u (F.curve (a i) t) from
        rfl, hz, map_zero]
    · obtain ⟨h', k, hk⟩ := F.eq_imp _ _ _ _
        (by simpa [ψ.left_inv] using congrArg (ψ.invFun u) he)
      exact ⟨a.injective h', k, hk⟩
    · have he : (fun p : ℝ × ℝ =>
          fderiv ℝ (ψ.toFun p.1) (F.curve (a i) p.2) (F.framing (a i) p.2)) = fun p =>
          fderiv ℝ (uncurry ψ.toFun) (p.1, F.curve (a i) p.2) (0, F.framing (a i) p.2) := by
        funext p
        exact DFunLike.congr_fun ((ψ.smooth.differentiable (by simp) _).hasFDerivAt.comp
          (f := fun x => (p.1, x)) (F.curve (a i) p.2)
          ((hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id _))).fderiv _
      rw [he]
      exact ((ψ.smooth.fderiv_right (by norm_num)).comp
        (contDiff_fst.prodMk ((F.smooth _).comp contDiff_snd))).clm_apply
        (contDiff_const.prodMk ((F.isFraming _).smooth.comp contDiff_snd))
    · simp [show ψ.toFun 0 = id from funext ψ.map_zero, ofPeriodOneFramed]
  have h2 : (ofPeriodOneFramed M₀ a).IsotopicB (ofPeriodOneFramed M₁ a) :=
    isotopicB_of_periodOne_family (Γ := fun _ i => M.curve (a i)) (W := fun u i => W (a i) u)
      (fun i => (M.smooth _).comp contDiff_snd) (fun _ i => M.periodic _)
      (fun _ i => M.deriv_ne_zero _)
      (fun _ i j s t h => ⟨a.injective (M.eq_imp _ _ _ _ h).1, (M.eq_imp _ _ _ _ h).2⟩)
      (fun i => hWs (a i)) (fun u i => hWf (a i) u) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) fun _ _ => rfl
  refine (h1.trans h2).trans (isotopicB_of_periodOne_family
    (Γ := fun u i t => G.curve (e (a i)) (((r (a i)).path (1 - u)).toFun t))
    (W := fun u i t => G.framing (e (a i)) (((r (a i)).path (1 - u)).toFun t))
    (fun i => (G.smooth _).comp ((r (a i)).contDiff_path.comp
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd)))
    (fun u i => hper (fun j => (r j).path (1 - u)) _)
    (fun u i => G.toLink.deriv_comp_circleReparam_ne_zero _ _)
    (fun u => hinj fun j => (r j).path (1 - u))
    (fun i => (G.isFraming _).smooth.comp ((r (a i)).contDiff_path.comp
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd)))
    (fun u i => (G.isFraming _).comp ((r (a i)).path (1 - u)).smooth
      (fun t => ⟨1, by simp [((r (a i)).path (1 - u)).map_add_one]⟩) (G.smooth _))
    (fun i t => by simp [Canon.CircleReparam.path, ofPeriodOneFramed, M₁, M])
    (fun i t => by simp [Canon.CircleReparam.path, ofPeriodOneFramed, M₁, hW1])
    (fun i t => by simp [Canon.CircleReparam.path, ofPeriodOneFramed])
    fun i t => by simp [Canon.CircleReparam.path, ofPeriodOneFramed])

/-- Framed links are equivalent exactly when they are isotopic in period one. -/
theorem equivalent_iff_isIsotopic_toPeriodOneFramed
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    K.Equivalent K' ↔ K.toPeriodOneFramed.IsIsotopic K'.toPeriodOneFramed := by
  refine ⟨Equivalent.isIsotopic_toPeriodOneFramed, ?_⟩
  rintro ⟨e, he⟩
  let σ : Equiv.Perm (Fin n) := e
  have h := isotopicB_ofPeriodOneFramed he (Equiv.refl (Fin n))
  have h₀ : ofPeriodOneFramed K.toPeriodOneFramed (Equiv.refl (Fin n)) = K :=
    ofPeriodOneFramed_toPeriodOneFramed K
  have hK : ofPeriodOneFramed K'.toPeriodOneFramed ((Equiv.refl (Fin n)).trans e) =
      K'.reindex σ := by
    refine ext' (fun i t => ?_) fun i t => ?_
    · show K'.toFun (σ i) (2 * π * ((2 * π)⁻¹ * t)) = _
      rw [mul_inv_cancel_left₀ (by positivity)]
      rfl
    · show K'.framing (σ i) (2 * π * ((2 * π)⁻¹ * t)) = _
      rw [mul_inv_cancel_left₀ (by positivity)]
      rfl
  exact ((IsotopicB.of_eq h₀.symm).trans (h.trans (IsotopicB.of_eq hK))).equivalent.trans
    (equivalent_reindex K' σ).symm

end FramedLink

end Knot
