import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# The twist along a band depends only on its core

Two bands with the same core are joined, after narrowing and up to the signs of their parameters,
by a map isotopic to the identity. Hence their twists differ by such maps and possibly by the
sense of turning. Everything takes place inside any open set which contains both bands.

## Main results

* `CobordismLow.exists_twist_eq_comp`: twists along bands joined by a family differ by an isotopy;
* `CobordismLow.exists_twist_eq_of_core`: twists along bands with the same core;
* `CobordismLow.twist_mem_of_core`: closed classes of maps contain the twist along every band
  about a curve as soon as they contain those along one;
* `CobordismLow.diffeomorph_twist_mem_of_core`: the same for classes of diffeomorphisms.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Set M}

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The twist along a band fixes what lies outside its middle strip over one period. -/
theorem twist_eq_self_of_notMem {e : ℝ × ℝ → M} (he : IsAnnularBand I e) (n : ℤ) {x : M}
    (hx : x ∉ e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) : Band.twist e n x = x := by
  by_cases hxr : x ∈ range e
  · obtain ⟨⟨u, s⟩, rfl⟩ := hxr
    refine Band.twist_apply_of_notMem_Icc he n fun hs ↦ hx
      ⟨(Int.fract u, s), ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, ?_⟩
    rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
  · exact Band.twist_of_notMem hxr n

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The twist along a band, with the twist in the opposite sense as its inverse. -/
theorem exists_twist_diffeomorph {e : ℝ × ℝ → M} (he : IsAnnularBand I e) (n : ℤ) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, ⇑φ = Band.twist e n ∧ ⇑φ.symm = Band.twist e (-n) :=
  ⟨{ toFun := Band.twist e n
     invFun := Band.twist e (-n)
     left_inv := fun x ↦ by rw [← Band.twist_add he, neg_add_cancel, Band.twist_zero he]
     right_inv := fun x ↦ by rw [← Band.twist_add he, add_neg_cancel, Band.twist_zero he]
     contMDiff_toFun := Band.contMDiff_twist he n
     contMDiff_invFun := Band.contMDiff_twist he (-n) }, rfl, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth family of bands inside a set changes the twist by an isotopy inside the set. -/
theorem exists_twist_eq_comp {e : ℝ → ℝ × ℝ → M}
    (hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞ fun p : ℝ × (ℝ × ℝ) ↦ e p.1 p.2)
    (he : ∀ t, IsAnnularBand I (e t)) (heV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, e t q ∈ V) (n : ℤ) :
    ∃ k, IsIsotopicToIdIn I V k ∧ Band.twist (e 1) n = k ∘ Band.twist (e 0) n := by
  obtain ⟨T, hT, hT'⟩ := exists_twist_diffeomorph (he 0) n
  choose φ hφ hφ' using fun t ↦ exists_twist_diffeomorph (he (Real.smoothTransition t)) n
  set C : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))
  set K := (fun p : ℝ × (ℝ × ℝ) ↦ e p.1 p.2) '' C
  have hρ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      fun p : ℝ × M ↦ (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun x ↦ Band.twist (e 1) n (T.symm x), ⟨fun t ↦ T.symm.trans (φ t), ?_, ?_, fun x ↦ ?_,
    ?_, K, (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hs.continuous, ?_, ?_⟩,
    funext fun x ↦ ?_⟩
  · refine (((Band.contMDiff_twist_family hs he n).comp hσ).comp
      (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd))).congr fun p ↦ ?_
    exact congrFun (hφ p.1) (T.symm p.2)
  · refine (T.contMDiff.comp ((Band.contMDiff_twist_family hs he (-n)).comp hσ)).congr
      fun p ↦ ?_
    exact congrArg T (congrFun (hφ' p.1) p.2)
  · rw [Diffeomorph.coe_trans, comp_apply, hφ 0, Real.smoothTransition.zero, ← hT]
    exact T.apply_symm_apply x
  · rw [Diffeomorph.coe_trans, hφ 1, Real.smoothTransition.one]
    rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact heV p.1 hp.1 p.2
  · intro t x hx
    have h : ∀ u ∈ Icc (0 : ℝ) 1, x ∉ e u '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) :=
      fun u hu ⟨q, hq, hqx⟩ ↦ hx ⟨(u, q), ⟨hu, hq⟩, hqx⟩
    rw [Diffeomorph.coe_trans, comp_apply, hφ t, hT',
      twist_eq_self_of_notMem (he 0) _ (h 0 ⟨le_rfl, zero_le_one⟩)]
    exact twist_eq_self_of_notMem (he _) _ (h _ (hρ t))
  · change _ = Band.twist (e 1) n (T.symm (Band.twist (e 0) n x))
    rw [← hT, T.symm_apply_apply]

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A band with its height changed by an immersion of the line is a band. -/
theorem isAnnularBand_comp_height {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hinj : Injective v) (hd : ∀ s, deriv v s ≠ 0) :
    IsAnnularBand I fun q ↦ e (q.1, v q.2) := by
  refine he.comp_planeMap (G := fun q ↦ (q.1, v q.2)) (contDiff_fst.prodMk (hv.comp contDiff_snd))
    (fun q ↦ by ext <;> simp) (injective_id.prodMap hinj) fun q ↦ ?_
  have hq : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, v q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv v q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk
      ((hv.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
  rw [hq.fderiv]
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_,
    fun w ↦ ⟨(w.1, w.2 / deriv v q.2), ?_⟩⟩
  · simp [hd q.2, Prod.ext_iff] at hw
    exact Prod.ext hw.1 hw.2
  · ext <;> simp [mul_div_cancel₀ _ (hd q.2)]

/-- The squeeze of the line has positive derivative. -/
theorem hasDerivAt_squeezeLine {w : ℝ} (hw : 0 < w) (s : ℝ) :
    ∃ d > 0, HasDerivAt (squeezeLine w) d s :=
  ⟨w * (2 / Real.pi) * (1 / (1 + s ^ 2)), by positivity, (Real.hasDerivAt_arctan s).const_mul _⟩

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A band squeezed into a strip about its core is a band. -/
theorem isAnnularBand_squeeze {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {w : ℝ} (hw : 0 < w) :
    IsAnnularBand I fun q ↦ e (q.1, squeezeLine w q.2) :=
  isAnnularBand_comp_height he (contDiff_squeezeLine w) (strictMono_squeezeLine hw).injective
    fun s ↦ by
      obtain ⟨d, hd, h⟩ := hasDerivAt_squeezeLine hw s
      exact h.deriv ▸ hd.ne'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Narrowing a band changes the twist by an isotopy inside the band. -/
theorem exists_twist_squeeze_eq_comp {e : ℝ × ℝ → M} (he : IsAnnularBand I e)
    (heV : range e ⊆ V) {w : ℝ} (hw : 0 < w) (n : ℤ) :
    ∃ k, IsIsotopicToIdIn I V k ∧
      Band.twist (fun q ↦ e (q.1, squeezeLine w q.2)) n = k ∘ Band.twist e n := by
  set v : ℝ → ℝ → ℝ := fun t s ↦ s + Real.smoothTransition t * (squeezeLine w s - s) with hv
  have hvs : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ v p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (((contDiff_squeezeLine w).comp contDiff_snd).sub contDiff_snd))
  have hpos : ∀ t s, 0 < deriv (v t) s := fun t s ↦ by
    obtain ⟨d, hd, h⟩ := hasDerivAt_squeezeLine hw s
    rw [hv, ((hasDerivAt_id' s).fun_add ((h.fun_sub (hasDerivAt_id' s)).const_mul _)).deriv]
    have h0 := Real.smoothTransition.nonneg t
    rcases (Real.smoothTransition.le_one t).lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg h0 hd.le]
    · rw [h1]; linarith
  have hsm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞
      fun p : ℝ × (ℝ × ℝ) ↦ e (p.2.1, v p.1 p.2.2) := by
    have h : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1, v p.1 p.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        (hvs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    exact he.contMDiff.comp (h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  obtain ⟨k, hk, h⟩ := exists_twist_eq_comp (e := fun t q ↦ e (q.1, v t q.2)) hsm
    (fun t ↦ isAnnularBand_comp_height he (hvs.comp (contDiff_const.prodMk contDiff_id))
      (strictMono_of_deriv_pos (hpos t)).injective fun s ↦ (hpos t s).ne')
    (fun t _ q ↦ heV ⟨_, rfl⟩) n
  refine ⟨k, hk, ?_⟩
  simpa [hv] using h

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Changing the signs of the parameters of a band multiplies the turns of the twist by the
product of the signs. -/
theorem exists_twist_signs_eq {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (he' : IsAnnularBand I fun q : ℝ × ℝ ↦ e (σ * q.1, τ * q.2)) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ n,
      Band.twist (fun q : ℝ × ℝ ↦ e (σ * q.1, τ * q.2)) n = Band.twist e (m * n) := by
  obtain ⟨m, hm, hstep⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ s, ∃ j : ℤ,
      σ * Band.step s = m * Band.step (τ * s) + j := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact ⟨1, .inl rfl, fun s ↦ ⟨0, by simp⟩⟩
    · exact ⟨-1, .inr rfl, fun s ↦ ⟨1, by simp [Band.step_neg]⟩⟩
    · exact ⟨-1, .inr rfl, fun s ↦ ⟨0, by simp⟩⟩
    · exact ⟨1, .inl rfl, fun s ↦ ⟨-1, by simp [Band.step_neg]; ring⟩⟩
  refine ⟨m, hm, fun n ↦ funext fun x ↦ ?_⟩
  by_cases hx : x ∈ range fun q : ℝ × ℝ ↦ e (σ * q.1, τ * q.2)
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hstep q.2
    rw [Band.twist_apply he' n q, Band.twist_apply he]
    change e (σ * (q.1 + n * Band.step q.2), τ * q.2) =
      e (σ * q.1 + (m * n : ℤ) * Band.step (τ * q.2), τ * q.2)
    rw [show σ * (q.1 + n * Band.step q.2) =
      σ * q.1 + (m * n : ℤ) * Band.step (τ * q.2) + ((n * j : ℤ) : ℝ) by
        push_cast; linear_combination (n : ℝ) * hj, he.apply_add_int]
  · rw [Band.twist_of_notMem hx, Band.twist_of_notMem]
    rintro ⟨q, rfl⟩
    refine hx ⟨(σ * q.1, τ * q.2), ?_⟩
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp

/-- Twists along two bands in an open set with the same core differ by isotopies inside the set
and possibly by the sense of turning. -/
theorem exists_twist_eq_of_core {e e' : ℝ × ℝ → M} (he : IsAnnularBand I e)
    (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ ↦ e (x, 0)) = range fun x : ℝ ↦ e' (x, 0))
    (hV : IsOpen V) (heV : range e ⊆ V) (he'V : range e' ⊆ V) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ n, ∃ k k', IsIsotopicToIdIn I V k ∧ IsIsotopicToIdIn I V k' ∧
      Band.twist e n = k ∘ Band.twist e' (m * n) ∘ k' := by
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hlin⟩ :=
    he.exists_isIsotopicToIdIn_linear he' hcore hV fun x ↦ he'V ⟨_, rfl⟩
  obtain ⟨g', hg', hg'g, -⟩ := hg.exists_inverse
  have hw := isAnnularBand_squeeze he hε
  have hw' := isAnnularBand_squeeze he' hε
  have heq : g ∘ (fun q : ℝ × ℝ ↦ e (q.1, squeezeLine ε q.2)) =
      fun q : ℝ × ℝ ↦ e' (σ * q.1, squeezeLine ε (τ * q.2)) := funext fun q ↦ by
    rw [comp_apply, hlin _ (abs_squeezeLine_lt hε q.2)]
    rcases hτ with rfl | rfl <;> simp [squeezeLine_neg]
  obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
  have hgw := hw.diffeomorph_comp φ
  rw [hφ] at hgw
  obtain ⟨m, hm, hms⟩ := exists_twist_signs_eq hw' hσ hτ (heq ▸ hgw)
  refine ⟨m, hm, fun n ↦ ?_⟩
  obtain ⟨k₁, hk₁, h₁⟩ := exists_twist_squeeze_eq_comp he heV hε n
  obtain ⟨l₁, hl₁, hlk₁, -⟩ := hk₁.exists_inverse
  obtain ⟨k₂, hk₂, h₂⟩ := exists_twist_squeeze_eq_comp he' he'V hε (m * n)
  refine ⟨l₁ ∘ g' ∘ k₂, g, hl₁.comp (hg'.comp hk₂), hg, funext fun x ↦ ?_⟩
  have hconj := Band.comp_twist hg.bijective hw hgw n x
  rw [heq, hms] at hconj
  have hx : g' (g (Band.twist (fun q ↦ e (q.1, squeezeLine ε q.2)) n x)) =
      k₁ (Band.twist e n x) := by rw [hg'g, h₁]; rfl
  simp only [comp_apply]
  rw [← hlk₁ (Band.twist e n x), ← hx, hconj, h₂]
  rfl

/-- A class of maps closed under composition which contains the isotopies inside an open set and
the twists along one band in it contains those along every band in it with the same core. -/
theorem twist_mem_of_core {G : (M → M) → Prop} (hiso : ∀ h, IsIsotopicToIdIn I V h → G h)
    (hcomp : ∀ g h, G g → G h → G (g ∘ h)) {e e' : ℝ × ℝ → M} (he : IsAnnularBand I e)
    (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ ↦ e (x, 0)) = range fun x : ℝ ↦ e' (x, 0))
    (hV : IsOpen V) (heV : range e ⊆ V) (he'V : range e' ⊆ V)
    (hG : ∀ n, G (Band.twist e' n)) (n : ℤ) : G (Band.twist e n) := by
  obtain ⟨m, -, h⟩ := exists_twist_eq_of_core he he' hcore hV heV he'V
  obtain ⟨k, k', hk, hk', heq⟩ := h n
  rw [heq]
  exact hcomp _ _ (hiso k hk) (hcomp _ _ (hG _) (hiso k' hk'))

/-- A class of diffeomorphisms closed under composition which contains the compactly supported
isotopies and the twists along one band contains those along every band with the same core. -/
theorem diffeomorph_twist_mem_of_core {G : (M ≃ₘ⟮I, I⟯ M) → Prop}
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hiso : ∀ φ : M ≃ₘ⟮I, I⟯ M, IsCompactlyIsotopicToId I φ → G φ)
    {e e' : ℝ × ℝ → M} (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ ↦ e (x, 0)) = range fun x : ℝ ↦ e' (x, 0))
    (hG : ∀ (φ : M ≃ₘ⟮I, I⟯ M) (n : ℤ), ⇑φ = Band.twist e' n → G φ)
    (φ : M ≃ₘ⟮I, I⟯ M) (n : ℤ) (hφ : ⇑φ = Band.twist e n) : G φ := by
  have h : ∀ h : M → M, IsIsotopicToIdIn I univ h → ∃ ψ : M ≃ₘ⟮I, I⟯ M, ⇑ψ = h ∧ G ψ :=
    fun h hh ↦ by
      obtain ⟨ψ, rfl⟩ := hh.exists_diffeomorph
      exact ⟨ψ, rfl, hiso ψ hh.isCompactlyIsotopicToId⟩
  obtain ⟨ψ, hψ, hψG⟩ := twist_mem_of_core (G := fun T ↦ ∃ ψ : M ≃ₘ⟮I, I⟯ M, ⇑ψ = T ∧ G ψ)
    h (fun _ _ ⟨α, hα, hαG⟩ ⟨β, hβ, hβG⟩ ↦ ⟨β.trans α, by rw [← hα, ← hβ]; rfl,
      htrans _ _ hβG hαG⟩)
    he he' hcore isOpen_univ (subset_univ _) (subset_univ _)
    (fun m ↦ by
      obtain ⟨ψ, hψ, -⟩ := exists_twist_diffeomorph he' m
      exact ⟨ψ, hψ, hG ψ m hψ⟩) n
  rwa [Diffeomorph.ext (congrFun (hφ.trans hψ.symm))]

end CobordismLow
