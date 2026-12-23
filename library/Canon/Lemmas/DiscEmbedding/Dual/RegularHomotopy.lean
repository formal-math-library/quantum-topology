/-
Compactly supported regular homotopies and the moves which give them.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DomainImplant
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Regular homotopies with compact support

Two maps on a part `s` of a manifold are regularly homotopic inside an open set `O` of the domain
when a smooth family of immersions of `s` joins them and is constant outside a compact subset of
`O`. Such homotopies compose, and a flow implanted in a piece of the domain gives one.  So do
chains of such implants, which moreover carry tubular neighbourhoods along.

## Main results

* `DiscEmbedding.IsRegularHomotopicOn.trans`: composition.
* `DiscEmbedding.IsLiftOn.isRegularHomotopicOn`: an implanted flow is a regular homotopy.
* `DiscEmbedding.IsImplantChain.isRegularHomotopicOn`: so is a chain of them.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The maps `f` and `f'` are joined by a smooth family of immersions of `s` which is constant
outside a compact subset of `O` and stands still wherever it or the start is at the boundary of `M`,
so that no point is moved to the boundary or away from it. -/
def IsRegularHomotopicOn (J : ModelWithCorners ℝ EX HX) (I : ModelWithCorners ℝ EM HM)
    (s O : Set X) (f f' : X → M) : Prop :=
  ∃ (H : ℝ × X → M) (K : Set X), IsCompact K ∧ K ⊆ O ∧
    ContMDiffOn (𝓘(ℝ).prod J) I ∞ H (univ ×ˢ s) ∧
    (∀ t, ∀ x ∈ s, Injective (mfderivWithin J I (fun y => H (t, y)) s x)) ∧
    (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = f' x) ∧ (∀ t, ∀ x ∉ K, H (t, x) = f x) ∧
    ∀ t, ∀ x ∈ s, ¬I.IsInteriorPoint (H (t, x)) ∨ ¬I.IsInteriorPoint (f x) → H (t, x) = f x

variable {J : ModelWithCorners ℝ EX HX} {I : ModelWithCorners ℝ EM HM} {s O : Set X}
  {f f' f'' : X → M}

/-- An immersion is regularly homotopic to itself. -/
theorem IsRegularHomotopicOn.refl (hf : ContMDiffOn J I ∞ f s)
    (hinj : ∀ x ∈ s, Injective (mfderivWithin J I f s x)) : IsRegularHomotopicOn J I s O f f :=
  ⟨fun p => f p.2, ∅, isCompact_empty, empty_subset _,
    hf.comp contMDiffOn_snd fun _ hp => hp.2, fun _ x hx => hinj x hx, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Outside a compact subset of `O` the end of a regular homotopy agrees with its start. -/
theorem IsRegularHomotopicOn.exists_eqOn_compl (h : IsRegularHomotopicOn J I s O f f') :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ EqOn f' f Kᶜ := by
  obtain ⟨H, K, hK, hKO, -, -, -, h1, hfix, -⟩ := h
  exact ⟨K, hK, hKO, fun x hx => (h1 x).symm.trans (hfix 1 x hx)⟩

/-- The end of a regular homotopy is smooth. -/
theorem IsRegularHomotopicOn.contMDiffOn (h : IsRegularHomotopicOn J I s O f f') :
    ContMDiffOn J I ∞ f' s := by
  obtain ⟨H, K, -, -, hH, -, -, h1, -, -⟩ := h
  exact (hH.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id).contMDiffOn
    fun x hx => ⟨mem_univ _, hx⟩).congr fun x _ => (h1 x).symm

/-- The end of a regular homotopy is an immersion. -/
theorem IsRegularHomotopicOn.injective_mfderivWithin (h : IsRegularHomotopicOn J I s O f f')
    {x : X} (hx : x ∈ s) : Injective (mfderivWithin J I f' s x) := by
  obtain ⟨H, K, -, -, -, hinj, -, h1, -, -⟩ := h
  have : (fun y => H (1, y)) = f' := funext h1
  exact this ▸ hinj 1 x hx

/-- Regular homotopies compose. -/
theorem IsRegularHomotopicOn.trans (h : IsRegularHomotopicOn J I s O f f')
    (h' : IsRegularHomotopicOn J I s O f' f'') : IsRegularHomotopicOn J I s O f f'' := by
  obtain ⟨A, K, hK, hKO, hA, hAi, hA0, hA1, hAK, hAb⟩ := h
  obtain ⟨B, L, hL, hLO, hB, hBi, hB0, hB1, hBL, hBb⟩ := h'
  set σ := Real.smoothTransition with hσ
  set a : ℝ → ℝ := fun t => σ (3 * t) with ha
  set b : ℝ → ℝ := fun t => σ (3 * t - 2) with hb
  set H : ℝ × X → M := fun p => if p.1 ≤ 1 / 2 then A (a p.1, p.2) else B (b p.1, p.2) with hH
  have hfst : ∀ p : ℝ × X, p.1 < 2 / 3 → H p = A (a p.1, p.2) := fun p hp => by
    simp only [hH]
    split_ifs with hc
    · rfl
    · rw [show b p.1 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hB0,
        show a p.1 = 1 from Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hc]), hA1]
  have hsnd : ∀ p : ℝ × X, 1 / 3 < p.1 → H p = B (b p.1, p.2) := fun p hp => by
    simp only [hH]
    split_ifs with hc
    · rw [show b p.1 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hB0,
        show a p.1 = 1 from Real.smoothTransition.one_of_one_le (by linarith), hA1]
    · rfl
  have hac : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hbc : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hpart : ∀ {c : ℝ → ℝ} (_ : ContDiff ℝ ∞ c) {F : ℝ × X → M}
      (_ : ContMDiffOn (𝓘(ℝ).prod J) I ∞ F (univ ×ˢ s)),
      ContMDiffOn (𝓘(ℝ).prod J) I ∞ (fun p : ℝ × X => F (c p.1, p.2)) (univ ×ˢ s) := by
    intro c hc F hF
    exact hF.comp (((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      fun p hp => ⟨mem_univ _, hp.2⟩
  refine ⟨H, K ∪ L, hK.union hL, union_subset hKO hLO, fun p hp => ?_, fun t x hx => ?_,
    fun x => ?_, fun x => ?_, fun t x hx => ?_, fun t x hx hb => ?_⟩
  · rcases le_or_gt p.1 (1 / 2) with hc | hc
    · refine (hpart hac hA p hp).congr_of_eventuallyEq ?_ (hfst p (by linarith))
      exact eventually_nhdsWithin_of_eventually_nhds
        ((continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith : p.1 < 2 / 3))).mono
          fun r hr => hfst r hr)
    · refine (hpart hbc hB p hp).congr_of_eventuallyEq ?_ (hsnd p (by linarith))
      exact eventually_nhdsWithin_of_eventually_nhds
        ((continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith : 1 / 3 < p.1))).mono
          fun r hr => hsnd r hr)
  · by_cases hc : t ≤ 1 / 2
    · rw [show (fun y => H (t, y)) = fun y => A (a t, y) from funext fun y => if_pos hc]
      exact hAi _ x hx
    · rw [show (fun y => H (t, y)) = fun y => B (b t, y) from funext fun y => if_neg hc]
      exact hBi _ x hx
  · rw [hfst (0, x) (by norm_num), show a 0 = 0 from
      Real.smoothTransition.zero_of_nonpos (by norm_num), hA0]
  · rw [hsnd (1, x) (by norm_num), show b 1 = 1 from
      Real.smoothTransition.one_of_one_le (by norm_num), hB1]
  · simp only [hH]
    split_ifs
    · exact hAK _ x fun h => hx (Or.inl h)
    · rw [hBL _ x fun h => hx (Or.inr h), ← hA1 x]
      exact hAK _ x fun h => hx (Or.inl h)
  · simp only [hH] at hb ⊢
    split_ifs at hb ⊢ with hc
    · exact hAb _ x hx hb
    · have h0 : ¬I.IsInteriorPoint (f x) → f' x = f x := fun h =>
        (hA1 x).symm.trans (hAb 1 x hx (Or.inr h))
      have h1 : B (b t, x) = f' x := hBb _ x hx (hb.imp_right fun h => by rwa [h0 h])
      refine h1.trans (hb.elim (fun h => ?_) h0)
      rw [h1, ← hA1 x] at h
      exact (hA1 x).symm.trans (hAb 1 x hx (Or.inl h))

variable [T2Space X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → M} {N : Set E}
  {U K : Set X} {ι : X → E}

/-- A flow supported in a compact subset of `N` and implanted in a piece of the domain of an
immersion is a regular homotopy. -/
theorem IsLiftOn.isRegularHomotopicOn (hι : IsLiftOn q N f U ι)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) (hK : IsCompact K) (hKU : K ⊆ U)
    (hUO : U ⊆ O) {C : Set E} (hC : C ⊆ N) {Θ : ℝ → E → E}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hadd : ∀ r t z, Θ (r + t) z = Θ r (Θ t z)) (hfix : ∀ t, ∀ z ∉ C, Θ t z = z)
    (hfixU : ∀ t, ∀ x ∈ U, x ∉ K → Θ t (ι x) = ι x) (hs : UniqueMDiffOn J s)
    (hf : ContMDiffOn J I ∞ f s) (hinj : ∀ x ∈ s, Injective (mfderivWithin J I f s x)) :
    IsRegularHomotopicOn J I s O f (domainImplant f q U ι (Θ 1)) := by
  have hback : ∀ t z, Θ (-t) (Θ t z) = z := fun t z => by rw [← hadd, neg_add_cancel, h0]
  have hmaps : ∀ t, ∀ z ∈ N, Θ t z ∈ N := by
    intro t z hz
    by_contra hc
    have h1 := hback t z
    rw [hfix (-t) _ fun h => hc (hC h)] at h1
    exact hc (h1.symm ▸ hz)
  have hslice : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t =>
    hΘ.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  refine ⟨fun p => domainImplant f q U ι (Θ p.1) p.2, K, hK, hKU.trans hUO, fun p hp => ?_,
    fun t x hx => ?_, fun x => ?_, fun _ => rfl, fun t x hx => hι.domainImplant_eq (hfixU t) hx,
    fun t x _ hb => ?_⟩
  · exact hι.contMDiffWithinAt_domainImplant hq hK.isClosed hKU
      (h := fun r : ℝ × E => Θ r.1 r.2) hΘ hmaps hfixU (hf p.2 hp.2)
  · refine hι.injective_mfderivWithin_domainImplant hq hK.isClosed hKU (hslice t)
      (hmaps t) (hfixU t) (fun z => ?_) (hs x hx) (hf x hx) (hinj x hx)
    have h2 := fderiv_comp z ((hslice (-t)).differentiable (by simp) (Θ t z))
      ((hslice t).differentiable (by simp) z)
    rw [show Θ (-t) ∘ Θ t = id from funext (hback t), fderiv_id] at h2
    exact LeftInverse.injective (g := fderiv ℝ (Θ (-t)) (Θ t z)) fun v =>
      (congrArg (fun L : E →L[ℝ] E => L v) h2).symm
  · by_cases hxU : x ∈ U
    · simp only [domainImplant_of_mem _ hxU, h0, hι.apply_eq x hxU]
    · exact domainImplant_of_notMem _ hxU
  · by_cases hxU : x ∈ U
    · have hqi : ∀ z ∈ N, I.IsInteriorPoint (q z) := fun z hz =>
        ((hq z hz).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      refine absurd hb (not_or.2 ⟨not_not.2 ?_, not_not.2 ?_⟩)
      · show I.IsInteriorPoint (domainImplant f q U ι (Θ t) x)
        rw [domainImplant_of_mem _ hxU]
        exact hqi _ (hmaps t _ (hι.mapsTo hxU))
      · rw [← hι.apply_eq x hxU]
        exact hqi _ (hι.mapsTo hxU)
    · exact domainImplant_of_notMem _ hxU

/-- The map `f'` is the map `f` with the time-one map of a flow implanted in an open piece of `O`:
the flow is supported in a compact subset of the domain of a local diffeomorphism `q` along which
the piece is lifted, and fixes the neighbourhoods of the lifted points outside a compact set. -/
def IsImplantStep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ EM HM) (O : Set X) (f f' : X → M) : Prop :=
  ∃ (q : E → M) (N C : Set E) (Θ : ℝ → E → E) (U K : Set X) (ι : X → E),
    IsOpen N ∧ (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) ∧ C ⊆ N ∧
    ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ z, Θ 0 z = z) ∧
    (∀ r t z, Θ (r + t) z = Θ r (Θ t z)) ∧ (∀ t, ∀ z ∉ C, Θ t z = z) ∧
    IsLiftOn q N f U ι ∧ IsCompact K ∧ K ⊆ U ∧ U ⊆ O ∧
    (∀ x ∈ U, x ∉ K → ∀ᶠ p in 𝓝 (ι x), ∀ t, Θ t p = p) ∧ f' = domainImplant f q U ι (Θ 1)

/-- A chain of implants inside `O`. -/
def IsImplantChain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ EM HM) (O : Set X) : (X → M) → (X → M) → Prop :=
  Relation.ReflTransGen (IsImplantStep E I O)

/-- A chain of implants is a regular homotopy of an immersion. -/
theorem IsImplantChain.isRegularHomotopicOn (h : IsImplantChain E I O f f') (hs : UniqueMDiffOn J s)
    (hf : ContMDiffOn J I ∞ f s) (hinj : ∀ x ∈ s, Injective (mfderivWithin J I f s x)) :
    IsRegularHomotopicOn J I s O f f' := by
  induction h with
  | refl => exact .refl hf hinj
  | @tail g g' _ hstep ih =>
    obtain ⟨q, N, C, Θ, U, K, ι, -, hq, hC, hΘ, h0, hadd, hfix, hι, hK, hKU, hUO, hfixE, rfl⟩ :=
      hstep
    exact ih.trans (hι.isRegularHomotopicOn hq hK hKU hUO hC hΘ h0 hadd hfix
      (fun t x hx hxK => (hfixE x hx hxK).self_of_nhds t) hs ih.contMDiffOn
      fun x hx => ih.injective_mfderivWithin hx)

end DiscEmbedding
