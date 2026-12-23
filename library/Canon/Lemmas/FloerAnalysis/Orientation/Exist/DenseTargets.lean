/-
Framings and signs are tested on a dense set of right-hand sides.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SmallerSpaces

/-!
# Dense sets of right-hand sides

A border frames a realised Fredholm operator exactly when its extended equation has one solution for
every right-hand side of a dense subspace, and the signs along a path of operators are the same when
only these right-hand sides are admitted.

## Main results

* `FloerAnalysis.Orientation.Realisation.transportSign_iff_of_dense`: the same framings and signs.
* `FloerAnalysis.Orientation.Realisation.Realises.congr`: maps with the same values on the good
  unknowns are realised together.
-/

open Filter Set SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The bordered extension depends continuously on the operator and on the vectors. -/
private theorem continuousOn_bordered {X : Type*} [TopologicalSpace X] {S : Set X} {m n : ℕ}
    {L : X → W →L[ℝ] E} (hL : ContinuousOn L S) {e : X → Fin m → E} (he : ContinuousOn e S)
    (ℓ : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    ContinuousOn (fun x => bordered (L x) (e x) ℓ M) S := by
  have h1 : ContinuousOn (fun x => (L x).comp (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))) S :=
    ((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W E).flip
      (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous.comp_continuousOn hL
  have h2 : ContinuousOn (fun x => ∑ j, ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ W (Fin m → ℝ))).smulRight (e x j)) S :=
    continuousOn_finsetSum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ (W × (Fin m → ℝ)) E _).continuous.comp_continuousOn
        (continuousOn_pi.1 he j)
  have h3 := (h1.add h2).prodMk (continuousOn_const (c := (ContinuousLinearMap.pi ℓ).comp
    (ContinuousLinearMap.fst ℝ W (Fin m → ℝ)) + (LinearMap.toContinuousLinearMap M.mulVecLin).comp
      (ContinuousLinearMap.snd ℝ W (Fin m → ℝ))))
  have h4 := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := W × (Fin m → ℝ)) (F := E)
    (G := Fin n → ℝ) ℝ).continuous.comp_continuousOn h3
  exact h4

/-- The operators of a compact family stay bijective when a parameter moves a little. -/
private theorem eventually_bijective {X V V' : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [CompleteSpace V'] {F : X → ℝ → V →L[ℝ] V'} {x₀ : X} {S : Set ℝ} (hS : IsCompact S)
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (univ ×ˢ S))
    (h : ∀ t ∈ S, Function.Bijective (F x₀ t)) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ S, Function.Bijective (F x t) := by
  refine (hS.eventually_forall_of_forall_eventually (P := fun x t => t ∈ S →
    Function.Bijective (F x t)) fun t ht => ?_).mono fun x h t ht => h t ht ht
  have hopen := (ContinuousLinearEquiv.isOpen (E := V) (F := V') (𝕜 := ℝ)).mem_nhds
    ⟨ContinuousLinearEquiv.ofBijective (F x₀ t) (LinearMap.ker_eq_bot.2 (h t ht).1)
      (LinearMap.range_eq_top.2 (h t ht).2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  refine (eventually_nhdsWithin_iff.1 ((hF (x₀, t) ⟨mem_univ _, ht⟩).eventually hopen)).mono ?_
  rintro ⟨x, t'⟩ h' ht'
  obtain ⟨u, hu⟩ := h' ⟨mem_univ _, ht'⟩
  rw [show F x t' = _ from hu.symm]
  exact u.bijective

namespace Realisation

variable {U0 : Submodule ℝ U} {T0 T1 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A realisation of a map realises every map with the same values on the good unknowns. -/
theorem Realises.congr {R : Realisation U0 T0 Q0 W E} {D D' : U → T} {L : W →L[ℝ] E}
    (h : R.Realises D L) (hD : ∀ u ∈ U0, D' u = D u) : R.Realises D' L where
  isLinearMap := (funext fun u : U0 => hD u u.2 : (fun u : U0 => D' u) = fun u : U0 => D u) ▸
    h.isLinearMap
  mapsTo u := hD u u.2 ▸ h.mapsTo u
  comm u := (h.comm u).trans (congrArg R.tgt (Subtype.ext (hD u u.2).symm))
  regular := h.regular

variable [CompleteSpace W] [CompleteSpace E]

/-- A border that frames a compact family can be moved to one with vectors in a dense subspace. -/
private theorem exists_isFraming_mem (R : Realisation U0 T0 Q0 W E)
    (hd : ∀ (y : E) (η : ℝ), 0 < η → ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} {S : Set ℝ} (hS : IsCompact S) (hR : ∀ t ∈ S, R.Realises (D t) (L t))
    (hL : ∀ t ∈ S, IsFredholm (L t)) (hc : ContinuousOn L S) {b : Border U T} {t₀ : ℝ}
    (ht₀ : t₀ ∈ S) (hb : ∀ t ∈ S, b.IsFraming (D t) U0 T0 Q0) :
    ∃ b' : Border U T, (∀ j, b'.ψ j ∈ T1) ∧ ∀ t ∈ S, b'.IsFraming (D t) U0 T0 Q0 := by
  have hψ := (hb t₀ ht₀).1
  have hQ := (hb t₀ ht₀).2.1
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hQ
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_bijective
    (F := fun e t => bordered (L t) e ℓ b.M) hS
    (continuousOn_bordered (hc.comp continuousOn_snd fun p hp => hp.2) continuousOn_fst ℓ b.M)
    fun t ht => (R.isFraming_iff (hR t ht) (hL t ht) b hψ hQ ℓ hℓ).1 (hb t ht))
  choose f hf hfe using fun j => hd (R.tgt ⟨b.ψ j, hψ j⟩) ε hε
  have h2 := h1 ((dist_pi_lt_iff hε).2 fun j => (dist_eq_norm _ _).trans_lt (hfe j))
  let b' : Border U T := ⟨b.m, b.n, fun j => f j, b.Q, b.M⟩
  exact ⟨b', hf, fun t ht => (R.isFraming_iff (hR t ht) (hL t ht) b' (fun j => (f j).2) hQ ℓ hℓ).2
    (h2 t ht)⟩

/-- Framings can be tested on a dense set of right-hand sides. -/
private theorem isFraming_iff_of_dense (R : Realisation U0 T0 Q0 W E) (hT : T1 ≤ T0)
    (hd : ∀ (y : E) (η : ℝ), 0 < η → ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η) {D : U → T}
    {L : W →L[ℝ] E} (hR : R.Realises D L) (hL : IsFredholm L) {b : Border U T}
    (hψ : ∀ j, b.ψ j ∈ T1) : b.IsFraming D U0 T1 Q0 ↔ b.IsFraming D U0 T0 Q0 := by
  refine ⟨fun hb => ?_, fun hb => ⟨hψ, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun f hf =>
    hb.2.2.2.2 f (hT hf)⟩⟩
  let U1 : Submodule ℝ U := (T1.comap (IsLinearMap.mk' _ hR.isLinearMap)).map U0.subtype
  have hle : U1 ≤ U0 := Submodule.map_subtype_le _ _
  have hD (u : U) (hu : u ∈ U0) : D u ∈ T1 ↔ u ∈ U1 :=
    ⟨fun h => ⟨⟨u, hu⟩, h, rfl⟩, by rintro ⟨v, h, rfl⟩; exact h⟩
  refine (IsDense.isFraming_iff ⟨hle, hT, hd⟩ hR hL hD hψ).1 ⟨hψ, hb.2.1,
    fun u hu v hv => hb.2.2.1 u (hle hu) v (hle hv), fun c u hu => hb.2.2.2.1 c u (hle hu),
    fun f hf y => (existsUnique_congr fun x => and_congr_left fun hx => ?_).1 (hb.2.2.2.2 f hf y)⟩
  have h1 : D x.1 + ∑ j, x.2 j • b.ψ j = f := congrArg Prod.fst hx
  exact ⟨fun hu => (hD _ hu).1 (eq_sub_of_add_eq h1 ▸
    T1.sub_mem hf (T1.sum_mem fun j _ => T1.smul_mem _ (hψ j))), fun hu => hle hu⟩

/-- **Dense right-hand sides.**  Framings of the operators of a path, and the signs along it, are
the same when only the right-hand sides of a dense subspace are admitted. -/
theorem transportSign_iff_of_dense (R : Realisation U0 T0 Q0 W E) (hT : T1 ≤ T0)
    (hd : ∀ (y : E) (η : ℝ), 0 < η → ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t))
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t)) (hc : ContinuousOn L (Icc 0 1)) {f g : Border U T}
    (hf : ∀ j, f.ψ j ∈ T1) (hg : ∀ j, g.ψ j ∈ T1) :
    (∀ t ∈ Icc (0 : ℝ) 1, (f.IsFraming (D t) U0 T1 Q0 ↔ f.IsFraming (D t) U0 T0 Q0)) ∧
      ∀ s : ℤ, TransportSign D U0 T1 Q0 f g s ↔ TransportSign D U0 T0 Q0 f g s := by
  have hF {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Border U T} (hb : ∀ j, b.ψ j ∈ T1) :
      b.IsFraming (D t) U0 T1 Q0 ↔ b.IsFraming (D t) U0 T0 Q0 :=
    R.isFraming_iff_of_dense hT hd (hR t ht) (hL t ht) hb
  have hS {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : Border U T} (ha : ∀ j, a.ψ j ∈ T1)
      (hb : ∀ j, b.ψ j ∈ T1) : relSign (D t) U0 T1 Q0 a b = relSign (D t) U0 T0 Q0 a b := by
    rw [relSign, relSign, hF ht ha, hF ht hb]
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hI {N : ℕ} {r : Fin (N + 2) → ℝ} (h0 : r 0 = 0) (h1 : r (Fin.last (N + 1)) = 1)
      (hr : StrictMono r) (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (mem_Icc_of_subdivision h0 h1 hr _).1 (mem_Icc_of_subdivision h0 h1 hr _).2
  have key {s : ℤ} (hs : TransportSign D U0 T1 Q0 f g s) : TransportSign D U0 T0 Q0 f g s := by
    obtain ⟨-, N, r, b, h0, h1, hr, hb, -, rfl⟩ := hs
    have hsub := hI h0 h1 hr
    have hψ (i : Fin (N + 1)) (j) : (b i).ψ j ∈ T1 :=
      (hb i _ (left_mem_Icc.2 (hr i.castSucc_lt_succ).le)).1 j
    have hb' (i : Fin (N + 1)) : ∀ t ∈ Icc (r i.castSucc) (r i.succ),
        (b i).IsFraming (D t) U0 T0 Q0 := fun t ht => (hF (hsub i ht) (hψ i)).1 (hb i t ht)
    refine ⟨fun t ht => R.isLinearOn (hR t ht), N, r, b, h0, h1, hr, hb', fun i w hw y =>
      R.continuousOn_solve (fun t ht => hR t (hsub i ht)) (fun t ht => hL t (hsub i ht))
        (hc.mono (hsub i)) (hb' i) w hw y, ?_⟩
    rw [hS e0 hf (hψ 0), hS e1 (hψ _) hg]
    refine congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_))
    exact (hS (mem_Icc_of_subdivision h0 h1 hr _) (hψ _) (hψ _)).symm
  refine ⟨fun t ht => hF ht hf, fun s => ⟨key, fun hs => ?_⟩⟩
  obtain ⟨-, N, r, b, h0, h1, hr, hb, -, -⟩ := id hs
  have hsub := hI h0 h1 hr
  choose b' hψ hb' using fun i : Fin (N + 1) => R.exists_isFraming_mem hd isCompact_Icc
    (fun t ht => hR t (hsub i ht)) (fun t ht => hL t (hsub i ht)) (hc.mono (hsub i))
    (left_mem_Icc.2 (hr i.castSucc_lt_succ).le) (hb i)
  have hs' : TransportSign D U0 T1 Q0 f g _ := ⟨fun t ht => .of_isLinearMap (hR t ht).isLinearMap,
    N, r, b', h0, h1, hr, fun i t ht => (hF (hsub i ht) (hψ i)).2 (hb' i t ht), fun i w hw y =>
      R.continuousOn_solve (fun t ht => hR t (hsub i ht)) (fun t ht => hL t (hsub i ht))
        (hc.mono (hsub i)) (hb' i) w (hT hw) y, rfl⟩
  rwa [hs.eq_sign (key hs')]

end Realisation

end FloerAnalysis.Orientation

end
