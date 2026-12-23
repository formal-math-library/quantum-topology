/-
Isotopies of framed links are induced by diffeomorphisms of space.
-/
import Canon.Lemmas.Checks.FramedTangleDeformation
import Canon.Lemmas.Knot.Framed

/-!
# Isotopies of framed links by diffeomorphisms

Le and Murakami deform framed links by one-parameter families of diffeomorphisms of space. In a
normed space of dimension three this gives the relation `Knot.FramedLink.IsotopicB`, which is
defined by smooth families of framed links.

## Main results

* `Checks.FramedLinkDeformation.isotopicB_iff`: isotopy of framed links by diffeomorphisms.
-/

open Set Function Knot
open scoped ContDiff Topology Manifold

namespace Checks.FramedLinkDeformation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Points of a link near the point of parameter `a` have a parameter near `a`. -/
theorem exists_nhds_abs_sub_lt (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (L i a), ∀ j t, L j t ∈ U → j = i ∧ ∃ k : ℤ, |t - k * (2 * Real.pi) - a| < ε := by
  have hpi := Real.pi_pos
  let S : Fin n → Set ℝ := fun j => Icc (a - Real.pi) (a + Real.pi) ∩ {t | j ≠ i ∨ ε ≤ |t - a|}
  have hS : ∀ j, IsCompact (S j) := fun j => by
    refine isCompact_Icc.inter_right ?_
    by_cases hj : j = i
    · simpa [hj] using isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · simp [hj]
  have hK : IsCompact (⋃ j, L j '' S j) :=
    isCompact_iUnion fun j => (hS j).image (L.contMDiff j).continuous
  refine ⟨(⋃ j, L j '' S j)ᶜ, hK.isClosed.isOpen_compl.mem_nhds ?_, fun j t ht => ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    rintro j t ⟨ht, h⟩ he
    obtain ⟨rfl, k, hk⟩ := L.injective he
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := by
        have h2 : |t - a| ≤ Real.pi := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
        nlinarith [abs_nonneg (k : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have h3 : t - a = 0 := by rw [hk, hk0]; simp
    rcases h with h | h
    · exact h rfl
    · rw [h3, abs_zero] at h
      linarith
  · obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t
      (a - Real.pi)
    have hper : L j (t - k • (2 * Real.pi)) = L j t := (L.periodic j).sub_zsmul_eq k
    have h1 : t - k • (2 * Real.pi) ∉ S j := fun h => ht (mem_iUnion.2 ⟨j, _, h, hper⟩)
    have h2 : ¬ (j ≠ i ∨ ε ≤ |t - k • (2 * Real.pi) - a|) := fun h => h1
      ⟨⟨hk.1, by linarith [hk.2]⟩, h⟩
    push Not at h2
    exact ⟨h2.1, k, by simpa using h2.2⟩

/-- A family of diffeomorphisms read in other linear coordinates. -/
theorem isSupportedFamily_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : F ≃L[ℝ] E) {Θ : ℝ → E → E} (h : Manifold.IsSupportedFamily univ Θ) :
    Manifold.IsSupportedFamily univ fun u x => e.symm (Θ u (e x)) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, hC'⟩ := h
  have key : ∀ {Φ : ℝ → E → E}, ContDiff ℝ ∞ (uncurry Φ) →
      ContDiff ℝ ∞ (uncurry fun u x => e.symm (Φ u (e x))) := fun hΦ =>
    e.symm.contDiff.comp (hΦ.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  refine ⟨key h1, fun x => by simp [h2], ⟨fun u x => e.symm (Θ' u (e x)), key h3, fun u x => ?_⟩,
    e.symm '' C, hC.image e.symm.continuous, subset_univ _, fun u x hx => ?_⟩
  · simp [h4]
  · change e.symm (Θ u (e x)) = x
    rw [hC' u (e x) fun h => hx ⟨_, h, by simp⟩, e.symm_apply_apply]

/-- **Isotopy by diffeomorphisms**: in a space of dimension three two framed links are isotopic
exactly when a family of diffeomorphisms of space, from the identity on, deforms the first with its
field into the second with its field. -/
theorem isotopicB_iff [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3)
    {L L' : FramedLink F n} :
    L.IsotopicB L' ↔ ∃ Θ : ℝ → F → F, Manifold.IsSupportedFamily univ Θ ∧
      ∀ i t, Θ 1 (L.toFun i t) = L'.toFun i t ∧
        fderiv ℝ (Θ 1) (L.toFun i t) (L.framing i t) = L'.framing i t := by
  constructor
  · rintro ⟨G, hc, hv, rfl, rfl⟩
    let e : F ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
    have hd : ∀ s i t, deriv (fun t => e ((G s).toFun i t)) t = e (deriv ((G s).toFun i) t) :=
      fun s i t => (e.hasFDerivAt.comp_hasDerivAt t
        (((G s).toLink.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    have key := FurtherNotions.exists_supportedFamily_framed (I := Fin n) (D := fun _ => univ)
      (c := fun i s t => e ((G s).toFun i t)) (ν := fun i s t => e ((G s).framing i t))
      (fun i => e.contDiff.comp (hc i)) (fun i => e.contDiff.comp (hv i)) ?_ ?_ ?_ ?_
    · obtain ⟨Θ, τ, hΘ, -, -, hτ, -, h⟩ := key
      refine ⟨_, isSupportedFamily_conj e hΘ, fun i t => ?_⟩
      obtain ⟨h1, -, h2⟩ := h i t (mem_univ t) 1
      simp only [hτ] at h1 h2
      refine ⟨by simp [h1], ?_⟩
      have h3 : HasFDerivAt (fun x => e.symm (Θ 1 (e x)))
          ((e.symm : (ℝ × ℝ × ℝ) →L[ℝ] F).comp ((fderiv ℝ (Θ 1) (e ((G 0).toFun i t))).comp
            (e : F →L[ℝ] ℝ × ℝ × ℝ))) ((G 0).toFun i t) :=
        e.symm.hasFDerivAt.comp _
          (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp _ e.hasFDerivAt)
      rw [h3.fderiv]
      simp [h2]
    · refine isCompact_iUnion fun i => ?_
      rw [image_univ]
      exact ((G 0).toLink.periodic_comp_left e i).compact_of_continuous (by positivity)
        (e.continuous.comp ((G 0).toLink.contDiff i).continuous)
    · intro i a _ ε hε
      obtain ⟨U, hU, h⟩ := exists_nhds_abs_sub_lt (G 0).toLink i a hε
      refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU),
        fun j t _ ht => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t (by simpa using ht)
      refine ⟨_, hk, fun s => ?_⟩
      have hp : ∀ {f : ℝ → F}, Periodic f (2 * Real.pi) → f t = f (t - k * (2 * Real.pi)) :=
        fun hf => (hf.sub_int_mul_eq k).symm
      have hp' : Periodic (deriv ((G s).toFun j)) (2 * Real.pi) := fun x => by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · x) (funext ((G s).toLink.periodic j))
      exact ⟨congrArg e (hp ((G s).toLink.periodic j)), by rw [hd, hd, hp hp'],
        congrArg e (hp ((G s).periodic_framing j))⟩
    · intro i s t _
      rw [hd, LinearIndependent.pair_iff' (by simpa using (G s).toLink.deriv_ne_zero i t)]
      intro a ha
      exact (G s).not_tangent i t a (e.injective (by simpa using ha.symm))
    · intro s i j t _ t' _ he
      obtain ⟨rfl, k, hk⟩ := (G s).toLink.injective (e.injective he)
      have := ((G 0).toLink.periodic i).int_mul k t'
      rw [← hk, add_sub_cancel] at this
      exact congrArg e this
  · rintro ⟨Θ, hΘ, h⟩
    have hid : Θ 0 = id := funext hΘ.2.1
    have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 (L.toFun i p.2) := fun i =>
      hΘ.1.comp (contDiff_fst.prodMk ((L.toLink.contDiff i).comp contDiff_snd))
    have hv : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        fderiv ℝ (Θ p.1) (L.toFun i p.2) (L.framing i p.2) := fun i =>
      ContDiff.fderiv_apply (f := fun p : ℝ × ℝ => Θ p.1) (m := ∞)
        (hΘ.1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
        ((L.toLink.contDiff i).comp contDiff_snd) ((L.contDiff_framing i).comp contDiff_snd)
        (by simp)
    have hd : ∀ u i t, deriv (fun t => Θ u (L.toFun i t)) t =
        fderiv ℝ (Θ u) (L.toFun i t) (deriv (L.toFun i) t) := fun u i t =>
      (((hΘ.contDiff u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((L.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    have hu : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
      contDiff_const.prodMk contDiff_id
    refine ⟨fun u => FramedLink.ofContDiff (fun i t => Θ u (L.toFun i t))
      (fun i t => fderiv ℝ (Θ u) (L.toFun i t) (L.framing i t)) (fun i => (hc i).comp (hu u))
      (fun i => L.toLink.periodic_comp_left (Θ u) i) (fun i t => ?_)
      (L.toLink.injective_comp_left (hΘ.bijective u).injective) (fun i => (hv i).comp (hu u))
      (fun i t => ?_) (fun i t c => ?_), hc, hv,
      FramedLink.ext' (fun i t => hΘ.2.1 _) fun i t => ?_,
      FramedLink.ext' (fun i t => (h i t).1) fun i t => (h i t).2⟩
    · rw [hd]
      exact fun h0 => L.toLink.deriv_ne_zero i t
        ((hΘ.bijective_fderiv u _).injective (h0.trans (map_zero _).symm))
    · simp only [L.toLink.periodic i t, L.periodic_framing i t]
    · rw [hd, ← map_smul]
      exact fun h0 => L.not_tangent i t c ((hΘ.bijective_fderiv u _).injective h0)
    · change fderiv ℝ (Θ 0) _ _ = _
      rw [hid, fderiv_id, ContinuousLinearMap.id_apply]

end Checks.FramedLinkDeformation
