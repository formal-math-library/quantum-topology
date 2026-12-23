/-
A double branched covering over a plane that meets the branch set once is the squaring map.
-/
import Canon.Lemmas.BranchedCover.Connected
import Canon.Lemmas.BranchedCover.Sheets
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The square root chart

Over an embedded plane which meets the branch set in the image of the origin alone and whose
punctured part has connected preimage, a double branched covering is the squaring map: a lift of
the exponential map of twice the argument changes sheets when the argument grows by `π i`, so it
factors through the exponential map, and the one point over the origin fills the hole.

## Main results

* `BranchedCover.exists_sqrt_chart`.
-/

open Set Topology Manifold3 Filter

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **The square root chart.**  Over an embedded plane which meets the branch set at the origin
alone, with connected preimage of the punctured plane, the covering is `w ↦ w ^ 2`. -/
theorem exists_sqrt_chart [T2Space M] (h : IsDoubleBranchedCover p B) {c : ℂ → X} (hc : IsEmbedding c)
    (h0 : c 0 ∈ B) (hB : ∀ z, z ≠ 0 → c z ∉ B) (hconn : IsPreconnected (p ⁻¹' (c '' {0}ᶜ))) :
    ∃ G : ℂ → M, IsEmbedding G ∧ (∀ w, p (G w) = c (w ^ 2)) ∧ range G = p ⁻¹' range c := by
  classical
  have hpc := continuous_of_isDoubleBranchedCover h
  have hsq : ∀ z, Complex.exp z ^ 2 = Complex.exp (2 * z) := fun z => by
    rw [← Complex.exp_nat_mul]; norm_num
  obtain ⟨s, hs, hne, hall⟩ := exists_sheets_of_map h
    (⟨fun z => c (Complex.exp z ^ 2), hc.continuous.comp (by fun_prop)⟩ : C(ℂ, X))
    fun z => hB _ (pow_ne_zero _ (Complex.exp_ne_zero z))
  set π' : ℂ := (Real.pi : ℂ) * Complex.I
  have hexp : ∀ z, Complex.exp (z + π') = -Complex.exp z := fun z => by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  -- a half turn changes the sheet
  have hshift : ∀ i : Fin 2, ∀ z, s i (z + π') = s (1 - i) z := by
    have hp' : ∀ i z, p (s i (z + π')) = c (Complex.exp z ^ 2) := fun i z => by
      rw [hs]; show c (Complex.exp (z + π') ^ 2) = _; rw [hexp, neg_sq]
    -- equality in one point is equality everywhere
    have huniv : ∀ i j : Fin 2, ∀ z₀, s i (z₀ + π') = s j z₀ → ∀ z, s i (z + π') = s j z := by
      intro i j z₀ he
      have hmem : ∀ (g : C(ℂ, M)) (hg : ∀ z, p (g z) = c (Complex.exp z ^ 2)) (z : ℂ),
          g z ∈ p ⁻¹' Bᶜ := fun g hg z => by
        rw [mem_preimage, hg]
        exact hB _ (pow_ne_zero _ (Complex.exp_ne_zero z))
      let g : C(ℂ, M) := ⟨fun z => s i (z + π'), (s i).continuous.comp (by fun_prop)⟩
      have h1 := (isCoveringMap_restrictPreimage h).eq_of_comp_eq
        (g₁ := fun z => (⟨g z, hmem g (hp' i) z⟩ : p ⁻¹' Bᶜ))
        (g₂ := fun z => ⟨s j z, hmem (s j) (hs j) z⟩)
        (g.continuous.subtype_mk _) ((s j).continuous.subtype_mk _)
        (funext fun z => Subtype.ext ((hp' i z).trans (hs j z).symm)) z₀ (Subtype.ext he)
      exact fun z => congrArg Subtype.val (congrFun h1 z)
    intro i
    obtain ⟨j, hj⟩ := hall (s i (0 + π')) 0 (hp' i 0)
    have hjz := huniv i j 0 hj.symm
    suffices j ≠ i by
      have e : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
      exact e ▸ hjz
    rintro rfl
    -- otherwise the sheets separate the preimage
    obtain ⟨k, hk⟩ : ∃ k, k ≠ j := ⟨1 - j, by fin_cases j <;> simp⟩
    have hjk : ∀ z, s j z ≠ s k z := fun z e => by
      fin_cases j <;> fin_cases k <;> first | exact hk rfl | exact hne z e | exact hne z e.symm
    have hkz : ∀ z, s k (z + π') = s k z := fun z => by
      obtain ⟨l, hl⟩ := hall (s k (z + π')) z (hp' k z)
      by_cases hlj : l = j
      · subst hlj
        exact absurd ((hjz z).trans hl) (hjk _)
      · rw [← hl, show l = k by fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all]
    have hperiod : ∀ i : Fin 2, (∀ z, s i (z + π') = s i z) → ∀ (n : ℤ) z,
        s i (z + n * π') = s i z := by
      intro i hi n
      induction n with
      | zero => simp
      | succ m ih =>
        intro z
        rw [show z + ((m + 1 : ℤ) : ℂ) * π' = z + π' + (m : ℂ) * π' by push_cast; ring]
        exact (ih (z + π')).trans (hi z)
      | pred m ih =>
        intro z
        rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * π' = z - π' + ((-(m : ℤ) : ℤ) : ℂ) * π' by
          push_cast; ring, ih, ← hi (z - π'), sub_add_cancel]
    have hsub : p ⁻¹' (c '' {0}ᶜ) ⊆ range (s j) ∪ range (s k) := fun y ⟨w, hw, e⟩ => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
      have hr0 : r ≠ 0 := fun e0 => hw (by simp [← hr, e0])
      obtain ⟨l, hl⟩ := hall y (Complex.log r) (by rw [← e]; show c w = _; simp [Complex.exp_log hr0, hr])
      by_cases hlj : l = j
      · exact Or.inl ⟨_, hlj ▸ hl⟩
      · exact Or.inr ⟨_, (show l = k by fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all) ▸ hl⟩
    have hdis : ∀ z z', s j z ≠ s k z' := fun z z' e => by
      have e1 := congrArg p e
      rw [hs, hs] at e1
      have e2 : Complex.exp (2 * z) = Complex.exp (2 * z') := by
        rw [← hsq, ← hsq]; exact hc.injective e1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
      have hz : z = z' + n * π' := by simp only [π']; linear_combination hn / 2
      rw [hz, hperiod j hjz] at e
      exact hjk z' e
    -- each sheet is open, as the covering is a local homeomorphism there
    have hopen : ∀ i, IsOpen (Subtype.val ⁻¹' range (s i) : Set (p ⁻¹' (c '' {0}ᶜ))) := by
      intro i
      have hsm : ∀ z, s i z ∈ p ⁻¹' (c '' {0}ᶜ) := fun z =>
        ⟨_, pow_ne_zero _ (Complex.exp_ne_zero z), (hs i z).symm⟩
      rw [isOpen_iff_mem_nhds]
      rintro ⟨y, hy⟩ ⟨z₀, rfl⟩
      obtain ⟨-, U, hxU, hU, -, H, hH⟩ := h.1 (p (s i z₀))
        (by rw [hs]; exact hB _ (pow_ne_zero _ (Complex.exp_ne_zero z₀)))
      -- the sheet of the point
      let T : Set (p ⁻¹' U) := {q | (H q).2 = (H ⟨s i z₀, hxU⟩).2}
      have hT : IsOpen (Subtype.val '' T) :=
        (hU.preimage hpc).isOpenMap_subtype_val _
          ((isOpen_discrete {(H ⟨s i z₀, hxU⟩).2}).preimage (continuous_snd.comp H.continuous))
      have hz : (s i) ⁻¹' (Subtype.val '' T) ∈ 𝓝 z₀ :=
        (hT.preimage (s i).continuous).mem_nhds ⟨⟨s i z₀, hxU⟩, rfl, rfl⟩
      have hmap : ((fun w : ℂ => w ^ 2) ∘ Complex.exp) ''
          ((s i) ⁻¹' (Subtype.val '' T)) ∈ 𝓝 (Complex.exp z₀ ^ 2) := by
        have ho : IsOpenMap ((fun w : ℂ => w ^ 2) ∘ Complex.exp) :=
          isOpenMap_sq.comp Complex.isOpenMap_exp
        exact ho.image_mem_nhds hz
      obtain ⟨V, hV, hVeq⟩ := hc.isInducing.isOpen_iff.1 (isOpen_interior
        (s := ((fun w : ℂ => w ^ 2) ∘ Complex.exp) '' ((s i) ⁻¹' (Subtype.val '' T))))
      have hpV : p (s i z₀) ∈ V := by
        rw [hs]
        exact (hVeq.ge (mem_interior_iff_mem_nhds.2 hmap) :)
      refine mem_of_superset ((continuous_subtype_val.continuousAt).preimage_mem_nhds
        (((hV.preimage hpc).inter hT).mem_nhds ⟨hpV, ⟨⟨s i z₀, hxU⟩, rfl, rfl⟩⟩)) ?_
      rintro ⟨y', hy'⟩ hmem
      obtain ⟨hyV, q, hqT, hqy⟩ : p y' ∈ V ∧ y' ∈ Subtype.val '' T := hmem
      obtain ⟨w, -, hw⟩ := hy'
      have hw' : w ∈ interior (((fun w : ℂ => w ^ 2) ∘ Complex.exp) ''
          ((s i) ⁻¹' (Subtype.val '' T))) := hVeq.le (show c w ∈ V from hw ▸ hyV)
      obtain ⟨z, ⟨q', hq'T, hq'⟩, hzw⟩ := interior_subset hw'
      refine ⟨z, ?_⟩
      have e : p q'.1 = p q.1 := by
        rw [hq', hs, hqy]
        exact (congrArg c hzw).trans hw
      have eH : H q' = H q :=
        Prod.ext (Subtype.ext ((hH q').trans (e.trans (hH q).symm))) (hq'T.trans hqT.symm)
      show s i z = y'
      rw [← hq', ← hqy, H.injective eH]
    have hpre := isPreconnected_iff_preconnectedSpace.1 hconn
    have hcl : IsClopen (Subtype.val ⁻¹' range (s j) : Set (p ⁻¹' (c '' {0}ᶜ))) := by
      refine ⟨⟨?_⟩, hopen j⟩
      convert hopen k using 1
      ext ⟨y, hy⟩
      exact ⟨fun hnj => (hsub hy).resolve_left hnj,
        fun ⟨z', e'⟩ ⟨z, e⟩ => hdis z z' (e.trans e'.symm)⟩
    have hk0 : s k 0 ∈ p ⁻¹' (c '' {0}ᶜ) :=
      ⟨_, pow_ne_zero _ (Complex.exp_ne_zero 0), (hs k 0).symm⟩
    have hj0 : s j 0 ∈ p ⁻¹' (c '' {0}ᶜ) :=
      ⟨_, pow_ne_zero _ (Complex.exp_ne_zero 0), (hs j 0).symm⟩
    rcases isClopen_iff.1 hcl with h1 | h1
    · exact (h1.le (show (⟨_, hj0⟩ : p ⁻¹' (c '' {0}ᶜ)) ∈ _ from ⟨0, rfl⟩) : False)
    · obtain ⟨z, hz⟩ := h1.ge (mem_univ (⟨_, hk0⟩ : p ⁻¹' (c '' {0}ᶜ)))
      exact hdis z 0 hz
  -- periodic by a whole turn
  have hper : ∀ (n : ℤ) z, s 0 (z + n * (2 * π')) = s 0 z := by
    have h2 : ∀ z, s 0 (z + 2 * π') = s 0 z := fun z => by
      rw [show z + 2 * π' = z + π' + π' by ring, hshift, hshift]; rfl
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      intro z
      rw [show z + ((m + 1 : ℤ) : ℂ) * (2 * π') = z + 2 * π' + ((m : ℤ) : ℂ) * (2 * π') by
        push_cast; ring, ih, h2]
    | pred m ih =>
      intro z
      rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * π') = z - 2 * π' + ((-(m : ℤ) : ℤ) : ℂ) *
        (2 * π') by push_cast; ring, ih, ← h2 (z - 2 * π'), sub_add_cancel]
  have hfac : ∀ {z z'}, Complex.exp z = Complex.exp z' → s 0 z = s 0 z' := fun {z z'} e => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    rw [hn, show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = n * (2 * π') by simp only [π']; ring,
      hper]
  obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_of_mem h h0
  let G : ℂ → M := fun w => if w = 0 then y₀ else s 0 (Complex.log w)
  have hG : ∀ z, G (Complex.exp z) = s 0 z := fun z => by
    simp only [G, if_neg (Complex.exp_ne_zero z)]
    exact hfac (Complex.exp_log (Complex.exp_ne_zero z))
  have hpG : ∀ w, p (G w) = c (w ^ 2) := fun w => by
    by_cases hw : w = 0
    · simp [G, hw, hy₀]
    · rw [← Complex.exp_log hw, hG, hs]; rfl
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · intro V hV
      have hpb : p (G w) ∈ B := by rw [hpG, hw]; simpa using h0
      obtain ⟨W, hW, hWV⟩ := exists_nhds_preimage_subset h hpb hV
      rw [hpG] at hW
      refine mem_map.2 (mem_of_superset
        ((hc.continuous.comp (continuous_pow 2)).continuousAt.preimage_mem_nhds hW) fun v hv =>
          hWV (show p (G v) ∈ W from (hpG v).symm ▸ hv))
    · -- a branch of the logarithm near the point
      set d := Complex.log w
      have hlog : ContinuousAt (fun v => d + Complex.log (v / w)) w :=
        continuousAt_const.add ((continuousAt_clog (by simp [hw])).comp
          (continuousAt_id.div_const w))
      refine ((s 0).continuous.continuousAt.comp hlog).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      rw [Function.comp_apply, ← hG, Complex.exp_add, Complex.exp_log hw,
        Complex.exp_log (div_ne_zero hv hw), mul_div_cancel₀ _ hw]
  have hneg : ∀ w, w ≠ 0 → G (-w) = s 1 (Complex.log w) := fun w hw => by
    rw [show -w = Complex.exp (Complex.log w + π') by rw [hexp, Complex.exp_log hw], hG, hshift]
    rfl
  have hGi : Function.Injective G := fun w w' e => by
    have e1 : w ^ 2 = w' ^ 2 := hc.injective (by rw [← hpG, ← hpG, e])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h' | h'
    · exact h'
    · subst h'
      by_cases hw' : w' = 0
      · simp [hw']
      · rw [hneg w' hw', ← Complex.exp_log hw', hG, Complex.exp_log hw'] at e
        exact absurd e.symm (hne _)
  have hrange : range G = p ⁻¹' range c := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, (hpG w).symm⟩
    · rintro ⟨v, hv⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
      by_cases hr0 : r = 0
      · exact ⟨0, (huniq (G 0) ((hpG 0).trans (by simp))).trans
          (huniq y (hv.symm.trans (by simp [← hr, hr0]))).symm⟩
      · obtain ⟨l, hl⟩ := hall y (Complex.log r)
          (by rw [← hv]; show c v = _; simp [Complex.exp_log hr0, hr])
        fin_cases l
        · exact ⟨r, by rw [← Complex.exp_log hr0, hG]; exact hl⟩
        · exact ⟨-r, (hneg r hr0).trans hl⟩
  -- proper onto the preimage, as squaring is proper
  let k : p ⁻¹' range c → ℂ := fun y => hc.toHomeomorph.symm ⟨p y, y.2⟩
  let G' : ℂ → p ⁻¹' range c := fun w => ⟨G w, _, (hpG w).symm⟩
  have hk : Continuous k := hc.toHomeomorph.symm.continuous.comp
    ((hpc.comp continuous_subtype_val).subtype_mk _)
  have hkG : k ∘ G' = fun w => w ^ 2 := funext fun w => by
    refine hc.injective ?_
    show c (hc.toHomeomorph.symm ⟨p (G w), _⟩) = c (w ^ 2)
    exact (congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply _)).trans (hpG w)
  have hG' : IsClosedEmbedding G' := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hGc.subtype_mk _) (fun w w' e => hGi (congrArg Subtype.val e))
    (isProperMap_of_comp_of_t2 (hGc.subtype_mk _) hk (hkG ▸ isProperMap_sq)).isClosedMap
  exact ⟨G, IsEmbedding.subtypeVal.comp hG'.isEmbedding, hpG, hrange⟩

end BranchedCover
