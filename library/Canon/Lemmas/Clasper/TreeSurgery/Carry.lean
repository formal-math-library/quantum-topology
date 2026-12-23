/-
Ambient isotopies of a vector space which carry a compact set along a motion avoiding a closed set.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Carrying a compact set past a fixed closed set

If a smooth motion of a finite-dimensional space moves a compact set `A` without ever meeting a
closed set `B`, a compactly supported isotopy which fixes `B` moves `A` to the same final
position.  The isotopy is a finite composite of maps `x ↦ x + g x` with `g` of small derivative,
so no flow of a vector field is needed.

## Main results

* `Clasper.SupportedIsotopy.exists_ofDisplacement`: small displacements give isotopies.
* `Clasper.SupportedIsotopy.exists_carryOn`: the carrying lemma for a motion of a part of the
  space; `Clasper.SupportedIsotopy.exists_carry`: the same for a motion of the whole space.
* `Clasper.SupportedIsotopy.exists_compress`: a compact set in a star-shaped open set can be
  pulled into any neighbourhood of the centre.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.SupportedIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth time-dependent displacement that starts at zero, vanishes outside a compact set and
is a contraction in the space variable gives a supported isotopy. -/
theorem exists_ofDisplacement {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) {S : Set E}
    (hS : IsCompact S) (h0 : ∀ x, g (0, x) = 0) (hout : ∀ t, ∀ x ∉ S, g (t, x) = 0)
    (hsmall : ∀ t x, ‖fderiv ℝ (fun y => g (t, y)) x‖ ≤ 1 / 2) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support = S ∧ ∀ t x, ψ.toFun t x = x + g (t, x) := by
  have hgt : ∀ t, ContDiff ℝ ∞ fun y => g (t, y) := fun t =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hinv : ∀ t, ∃ K : E → E, LeftInverse K (fun x => x + g (t, x)) ∧
      RightInverse K (fun x => x + g (t, x)) := fun t => by
    obtain ⟨K, -, h1, h2⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
      (hgt t) (c := 1 / 2) (by norm_num) fun x => by
        rw [← NNReal.coe_le_coe]; simpa using hsmall t x
    exact ⟨K, h1, h2⟩
  choose K hKl hKr using hinv
  set F : ℝ × E → ℝ × E := fun p => (p.1, p.2 + g p)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_snd.add hg)
  have hFinj : Injective F := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h
    exact Prod.ext rfl ((hKl t).injective h2)
  have hbij : ∀ p : ℝ × E, Bijective (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) F p) := by
    rintro ⟨t, x⟩
    rw [mfderiv_eq_fderiv]
    have hdg : DifferentiableAt ℝ g (t, x) := hg.differentiable (by simp) _
    have hd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (ContinuousLinearMap.snd ℝ ℝ E + fderiv ℝ g (t, x))) (t, x) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hdg.hasFDerivAt)
    rw [hd.fderiv]
    have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (ContinuousLinearMap.snd ℝ ℝ E + fderiv ℝ g (t, x))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨s, w⟩ := v
      obtain ⟨h1, h2⟩ : s = 0 ∧ w + fderiv ℝ g (t, x) (s, w) = 0 := by simpa using hv
      subst h1
      have h4 : HasFDerivAt (fun y => g (t, y))
          ((fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hdg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
      have h3 : fderiv ℝ g (t, x) (0, w) = fderiv ℝ (fun y => g (t, y)) x w := by
        rw [h4.fderiv]; rfl
      have h5 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
        calc ‖w‖ = ‖fderiv ℝ (fun y => g (t, y)) x w‖ := by
              rw [← h3, ← norm_neg w, neg_eq_of_add_eq_zero_right h2]
          _ ≤ 1 / 2 * ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hsmall t x) (norm_nonneg w))
      have : w = 0 := norm_le_zero_iff.1 (by linarith)
      simp [this]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (ContinuousLinearMap.snd ℝ ℝ E + fderiv ℝ g (t, x))).toLinearMap)).1 hinj⟩
  have hKsm : ContDiff ℝ ∞ fun p : ℝ × E => K p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 ?_
    rintro ⟨t, y⟩
    have hsec : ∀ p : ℝ × E, invFunOn F univ p = (p.1, K p.1 p.2) := by
      intro p
      have h : F (p.1, K p.1 p.2) = p := Prod.ext rfl (hKr p.1 p.2)
      conv_lhs => rw [← h]
      exact hFinj.injOn.leftInvOn_invFunOn (mem_univ _)
    have h1 := (contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × E)) (J := 𝓘(ℝ, ℝ × E)) (j := F)
      isOpen_univ (fun p _ => BoundarylessManifold.isInteriorPoint) hF.contMDiff.contMDiffOn
      hFinj.injOn (fun p _ => hbij p) (x := (t, K t y)) (mem_univ _)).contDiffAt
    rw [show F (t, K t y) = (t, y) from Prod.ext rfl (hKr t y)] at h1
    rw [funext hsec] at h1
    exact h1.snd
  refine ⟨{
    toFun := fun t x => x + g (t, x)
    invFun := K
    support := S
    left_inv := fun t x => hKl t x
    right_inv := fun t x => hKr t x
    contMDiff_toFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_snd.add hg).contMDiff
    contMDiff_invFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hKsm.contMDiff
    map_zero := fun x => by simp [h0]
    isCompact_support := hS
    support_subset_interior := fun x _ => BoundarylessManifold.isInteriorPoint
    fixed := fun t x hx => by simp [hout t x hx] }, rfl, fun t x => rfl⟩

/-- **Carrying lemma for a motion that is defined near the set only.**  Let `κ` be smooth on
`ℝ × O` and let `(v, x) ↦ (v, κ v x)` be injective with bijective differential on an open subset
`W` of `ℝ × O` that contains `[a, b] × A`, `A` compact.  If the images of `A` at the times in
`[a, b]` miss the closed set `B` and lie in the open set `V`, then an isotopy supported in `V`,
fixing `B` and the common fixed points of the motion in `W`, carries the position of `A` at time
`a` to its position at time `b`, point by point. -/
theorem exists_carryOn {κ : ℝ → E → E} {O : Set E} (hO : IsOpen O) {W : Set (ℝ × E)}
    (hW : IsOpen W)
    (hWO : W ⊆ univ ×ˢ O) (hκ : ContDiffOn ℝ ∞ (fun p : ℝ × E => κ p.1 p.2) (univ ×ˢ O))
    (hinj : InjOn (fun p : ℝ × E => (p.1, κ p.1 p.2)) W)
    (hder : ∀ p ∈ W, Bijective (fderiv ℝ (fun p : ℝ × E => (p.1, κ p.1 p.2)) p))
    {a b : ℝ} (hab : a ≤ b) {A B V : Set E} (hA : IsCompact A) (hAW : Icc a b ×ˢ A ⊆ W)
    (hB : IsClosed B) (hV : IsOpen V) (hdisj : ∀ v ∈ Icc a b, ∀ x ∈ A, κ v x ∉ B)
    (hAV : ∀ v ∈ Icc a b, ∀ x ∈ A, κ v x ∈ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ V ∧ (∀ t, ∀ x ∈ B, ψ.toFun t x = x) ∧
      (∀ t x, (∀ v ∈ Icc a b, (v, x) ∈ W ∧ κ v x = x) → ψ.toFun t x = x) ∧
      ∀ x ∈ A, ψ.toFun 1 (κ a x) = κ b x := by
  set F : ℝ × E → ℝ × E := fun p => (p.1, κ p.1 p.2) with hFdef
  have hF : ContDiffOn ℝ ∞ F W := (contDiff_fst.contDiffOn.prodMk hκ).mono hWO
  have hbij : ∀ p ∈ W, Bijective (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) F p) := fun p hp => by
    rw [mfderiv_eq_fderiv]
    exact hder p hp
  have hint : W ⊆ (𝓘(ℝ, ℝ × E) : ModelWithCorners ℝ (ℝ × E) (ℝ × E)).interior (ℝ × E) :=
    fun p _ => BoundarylessManifold.isInteriorPoint
  have hFW : IsOpen (F '' W) :=
    (isOpen_image_of_bijective_mfderiv hW hint hF.contMDiffOn hbij).1
  -- the inverse of the motion at each time
  set ι : ℝ → E → E := fun v y => (invFunOn F W (v, y)).2 with hιdef
  have hι : ∀ q ∈ F '' W, (q.1, ι q.1 q.2) ∈ W ∧ κ q.1 (ι q.1 q.2) = q.2 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × E => ι q.1 q.2) q := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : invFunOn F W (F p) = p := hinj.leftInvOn_invFunOn hp
    refine ⟨?_, ?_, ?_⟩
    · show (p.1, (invFunOn F W (F p)).2) ∈ W
      rwa [h1]
    · show κ p.1 (invFunOn F W (F p)).2 = κ p.1 p.2
      rw [h1]
    · exact ((contMDiffAt_invFunOn hW hint hF.contMDiffOn hinj hbij hp).contDiffAt).snd
  have hιA : ∀ v x, (v, x) ∈ W → ι v (κ v x) = x := fun v x h =>
    congrArg Prod.snd (hinj.leftInvOn_invFunOn h)
  -- the compact track of `A` and a cut-off function equal to one on it
  set C : Set (ℝ × E) := F '' (Icc a b ×ˢ A) with hCdef
  have hC : IsCompact C :=
    (isCompact_Icc.prod hA).image_of_continuousOn (hF.continuousOn.mono hAW)
  have hCU : C ⊆ F '' W ∩ univ ×ˢ (V ∩ Bᶜ) := by
    rintro _ ⟨⟨v, x⟩, ⟨hv, hx⟩, rfl⟩
    exact ⟨mem_image_of_mem F (hAW ⟨hv, hx⟩), mem_univ _, hAV v hv x hx, hdisj v hv x hx⟩
  obtain ⟨L₀, hL₀, hCL, hLU⟩ :=
    exists_compact_between hC (hFW.inter (isOpen_univ.prod (hV.inter hB.isOpen_compl))) hCU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × E)
    (isOpen_interior (s := L₀)).isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.2 hCL)
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχout : ∀ q ∉ L₀, χ q = 0 := fun q hq => hχ0 fun h => hq (interior_subset h)
  set L : Set E := Prod.snd '' L₀ with hLdef
  have hL : IsCompact L := hL₀.image continuous_snd
  have hLV : L ⊆ V ∩ Bᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hLU hq).2.2
  -- the displacement between two times
  set G : (ℝ × ℝ) × E → E :=
    fun p => χ (p.1.1, p.2) • (κ p.1.2 (ι p.1.1 p.2) - p.2) with hGdef
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : (p.1.1, p.2) ∈ F '' W
    · obtain ⟨h1, -, h2⟩ := hι _ hp
      have hq : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E => (p.1.1, p.2)) p :=
        ((contDiff_fst.fst).prodMk contDiff_snd).contDiffAt
      have h3 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E => (p.1.2, ι p.1.1 p.2)) p :=
        (contDiff_fst.snd).contDiffAt.prodMk (ContDiffAt.comp p (f := fun p : (ℝ × ℝ) × E =>
          (p.1.1, p.2)) (g := fun q : ℝ × E => ι q.1 q.2) h2 hq)
      have h4 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E => κ p.1.2 (ι p.1.1 p.2)) p :=
        ContDiffAt.comp p (g := fun q : ℝ × E => κ q.1 q.2)
          (hκ.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, (hWO h1).2⟩)) h3
      exact (hχs.contDiffAt.comp p hq).smul (h4.sub contDiffAt_snd)
    · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      have h1 : (p.1.1, p.2) ∉ L₀ := fun h => hp (hLU h).1
      filter_upwards [(hL₀.isClosed.isOpen_compl.preimage
        (f := fun p : (ℝ × ℝ) × E => (p.1.1, p.2)) (by fun_prop)).mem_nhds h1] with q hq
      simp [hGdef, hχout _ hq]
  set D : (ℝ × ℝ) × E → E →L[ℝ] E :=
    fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) with hDdef
  have hD : ∀ w x, fderiv ℝ (fun y => G (w, y)) x = D (w, x) := fun w x =>
    ((hG.differentiable (by simp) (w, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right w x)).fderiv
  have hDc : Continuous D :=
    (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  have hGdiag : ∀ v y, G ((v, v), y) = 0 := fun v y => by
    by_cases h : (v, y) ∈ F '' W
    · simp [hGdef, (hι _ h).2.1]
    · simp [hGdef, hχout _ fun hh => h (hLU hh).1]
  have hDdiag : ∀ v x, D ((v, v), x) = 0 := fun v x => by
    rw [← hD, funext (hGdiag v)]
    simp
  have hDout : ∀ w, ∀ x ∉ L, D (w, x) = 0 := fun w x hx => by
    rw [← hD]
    have : (fun y => G (w, y)) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [hGdef, hχout (w.1, y) fun h => hy (mem_image_of_mem Prod.snd h)]
    rw [this.fderiv_eq]
    simp
  -- a step length for which every displacement is a contraction
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Icc a b, ∀ v' : ℝ, |v' - v| < δ → ∀ x,
      ‖D ((v, v'), x)‖ ≤ 1 / 2 := by
    have hdiag : IsCompact ((fun p : ℝ × E => ((p.1, p.1), p.2)) '' (Icc a b ×ˢ L)) :=
      (isCompact_Icc.prod hL).image (by fun_prop)
    have hopen : IsOpen {p : (ℝ × ℝ) × E | ‖D p‖ < 1 / 2} :=
      isOpen_lt hDc.norm continuous_const
    obtain ⟨δ, hδ, hsub⟩ := hdiag.exists_thickening_subset_open hopen <| by
      rintro _ ⟨p, -, rfl⟩
      simp [hDdiag]
    refine ⟨δ, hδ, fun v hv v' hv' x => ?_⟩
    by_cases hx : x ∈ L
    · refine (hsub ?_).le
      rw [mem_thickening_iff]
      refine ⟨((v, v), x), ⟨(v, x), ⟨hv, hx⟩, rfl⟩, ?_⟩
      simp only [Prod.dist_eq, Real.dist_eq, dist_self]
      simpa [hδ] using hv'
    · simp [hDout _ x hx]
  -- one step
  have hstep : ∀ v ∈ Icc a b, ∀ v' ∈ Icc a b, |v' - v| < δ →
      ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ L ∧ (∀ t, ∀ x ∈ B, ψ.toFun t x = x) ∧
        (∀ t x, (∀ u ∈ Icc a b, (u, x) ∈ W ∧ κ u x = x) → ψ.toFun t x = x) ∧
        ∀ x ∈ A, ψ.toFun 1 (κ v x) = κ v' x := by
    intro v hv v' hv' hvv
    set s : ℝ → ℝ := fun t => v + Real.smoothTransition t * (v' - v) with hsdef
    have hs : ContDiff ℝ ∞ s :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hsI : ∀ t, s t ∈ Icc a b ∧ |s t - v| < δ := fun t => by
      have h0 := Real.smoothTransition.nonneg t
      have h1 := Real.smoothTransition.le_one t
      refine ⟨?_, ?_⟩
      · obtain ⟨hv1, hv2⟩ := hv
        obtain ⟨hv1', hv2'⟩ := hv'
        constructor <;> simp only [hsdef] <;>
          nlinarith [mul_nonneg h0 (sub_nonneg.2 hv1'), mul_nonneg (sub_nonneg.2 h1)
            (sub_nonneg.2 hv1), mul_nonneg h0 (sub_nonneg.2 hv2'),
            mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hv2)]
      · simp only [hsdef, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hvv
    obtain ⟨ψ, hψS, hψ⟩ := exists_ofDisplacement
      (g := fun p : ℝ × E => G ((v, s p.1), p.2))
      (hG.comp ((contDiff_const.prodMk (hs.comp contDiff_fst)).prodMk contDiff_snd)) hL
      (fun x => by simpa [hsdef, Real.smoothTransition.zero_of_nonpos le_rfl] using hGdiag v x)
      (fun t x hx => by simp [hGdef, hχout (v, x) fun h => hx (mem_image_of_mem Prod.snd h)])
      (fun t x => by
        show ‖fderiv ℝ (fun y => G ((v, s t), y)) x‖ ≤ 1 / 2
        rw [hD]; exact hδD v hv _ (hsI t).2 x)
    refine ⟨ψ, hψS.le, fun t x hx => ?_, fun t x hx => ?_, fun x hx => ?_⟩
    · rw [hψ]
      have : χ (v, x) = 0 := hχout _ fun h => (hLU h).2.2.2 hx
      simp [hGdef, this]
    · rw [hψ]
      have h1 : ι v x = x := by
        conv_lhs => rw [← (hx v hv).2]
        exact hιA v x (hx v hv).1
      simp [hGdef, h1, (hx _ (hsI t).1).2]
    · rw [hψ]
      have : χ (v, κ v x) = 1 := hχ1 ⟨(v, x), ⟨hv, hx⟩, rfl⟩
      simp [hGdef, hsdef, this, hιA v x (hAW ⟨hv, hx⟩), Real.smoothTransition.one_of_one_le le_rfl]
  -- composition of the steps
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  set m : ℕ := n + 1
  set v : ℕ → ℝ := fun i => a + i * ((b - a) / m) with hvdef
  have hm : (0 : ℝ) < m := by positivity
  have hvI : ∀ i ≤ m, v i ∈ Icc a b := fun i hi => by
    have h1 : (i : ℝ) / m ≤ 1 := (div_le_one hm).2 (by exact_mod_cast hi)
    have h2 : (0 : ℝ) ≤ i / m := by positivity
    simp only [hvdef, ← mul_div_assoc, mul_div_right_comm, mem_Icc]
    constructor <;> nlinarith
  have hlen : ∀ i, |v (i + 1) - v i| < δ := fun i => by
    have h1 : v (i + 1) - v i = (b - a) / m := by simp only [hvdef]; push_cast; ring
    rw [h1, abs_of_nonneg (div_nonneg (by linarith) hm.le), div_lt_iff₀ hm]
    rw [div_lt_iff₀ hδ] at hn
    have : (m : ℝ) = n + 1 := by simp [m]
    nlinarith
  have key : ∀ i ≤ m, ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ L ∧
      (∀ t, ∀ x ∈ B, ψ.toFun t x = x) ∧
      (∀ t x, (∀ u ∈ Icc a b, (u, x) ∈ W ∧ κ u x = x) → ψ.toFun t x = x) ∧
      ∀ x ∈ A, ψ.toFun 1 (κ a x) = κ (v i) x := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨SupportedIsotopy.refl, empty_subset _, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun x _ => ?_⟩
      simp [hvdef, SupportedIsotopy.refl]
    | succ i ih =>
      obtain ⟨ψ, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨φ, k1, k2, k3, k4⟩ := hstep _ (hvI i (by omega)) _ (hvI (i + 1) hi) (hlen i)
      refine ⟨ψ.trans φ, union_subset h1 k1, fun t x hx => ?_, fun t x hx => ?_, fun x hx => ?_⟩
      · rw [trans_toFun, h2 t x hx, k2 t x hx]
      · rw [trans_toFun, h3 t x hx, k3 t x hx]
      · rw [trans_toFun, h4 x hx, k4 x hx]
  obtain ⟨ψ, h1, h2, h3, h4⟩ := key m le_rfl
  have hvm : v m = b := by
    simp only [hvdef]
    rw [mul_div_cancel₀ _ hm.ne']
    ring
  exact ⟨ψ, h1.trans fun x hx => (hLV hx).1, h2, h3, fun x hx => by rw [h4 x hx, hvm]⟩

/-- **Carrying lemma.**  Let `κ` be a smooth family of diffeomorphisms of a finite-dimensional
space and suppose that for the times `v` in `[a, b]` the image of the compact set `A` under `κ v`
misses the closed set `B` and lies in the open set `V`.  Then an isotopy supported in `V`, fixing
`B` and the common fixed points of the family, carries the position of `A` at time `a` to its
position at time `b`, point by point. -/
theorem exists_carry {κ κ' : ℝ → E → E} (hκ : ContDiff ℝ ∞ fun p : ℝ × E => κ p.1 p.2)
    (hκ' : ContDiff ℝ ∞ fun p : ℝ × E => κ' p.1 p.2) (hl : ∀ v x, κ' v (κ v x) = x)
    (hr : ∀ v x, κ v (κ' v x) = x) {a b : ℝ} (hab : a ≤ b) {A B V : Set E} (hA : IsCompact A)
    (hB : IsClosed B) (hV : IsOpen V) (hdisj : ∀ v ∈ Icc a b, ∀ x ∈ A, κ v x ∉ B)
    (hAV : ∀ v ∈ Icc a b, ∀ x ∈ A, κ v x ∈ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ V ∧ (∀ t, ∀ x ∈ B, ψ.toFun t x = x) ∧
      (∀ t x, (∀ v ∈ Icc a b, κ v x = x) → ψ.toFun t x = x) ∧
      ∀ x ∈ A, ψ.toFun 1 (κ a x) = κ b x := by
  have hκ'κ : LeftInverse (fun p : ℝ × E => (p.1, κ' p.1 p.2))
      (fun p : ℝ × E => (p.1, κ p.1 p.2)) := fun p => Prod.ext rfl (hl p.1 p.2)
  have hder : ∀ p : ℝ × E, Bijective (fderiv ℝ (fun p : ℝ × E => (p.1, κ p.1 p.2)) p) := by
    intro p
    have hd := ((contDiff_fst.prodMk hκ).differentiable (by simp) p).hasFDerivAt
    have hd' := ((contDiff_fst.prodMk hκ').differentiable (by simp)
      (p.1, κ p.1 p.2)).hasFDerivAt
    have h := (hd'.comp p hd).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq
        (f₁ := (fun q : ℝ × E => (q.1, κ' q.1 q.2)) ∘ fun q : ℝ × E => (q.1, κ q.1 q.2))
        (.of_forall hκ'κ))
    have hinj := LeftInverse.injective (g := fderiv ℝ (fun q : ℝ × E => (q.1, κ' q.1 q.2))
      (p.1, κ p.1 p.2)) fun v => DFunLike.congr_fun h v
    have hp : (p.1, κ' p.1 (κ p.1 p.2)) = p := hκ'κ p
    have h' := (HasFDerivAt.comp (p.1, κ p.1 p.2) (g := fun q : ℝ × E => (q.1, κ q.1 q.2))
      (by rw [hp]; exact hd) hd').unique ((hasFDerivAt_id _).congr_of_eventuallyEq
        (f₁ := (fun q : ℝ × E => (q.1, κ q.1 q.2)) ∘ fun q : ℝ × E => (q.1, κ' q.1 q.2))
        (.of_forall fun q => Prod.ext rfl (hr q.1 q.2)))
    exact ⟨hinj, RightInverse.surjective (g := fderiv ℝ (fun q : ℝ × E => (q.1, κ' q.1 q.2))
      (p.1, κ p.1 p.2)) fun v => DFunLike.congr_fun h' v⟩
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_carryOn (κ := κ) isOpen_univ isOpen_univ (by simp)
    hκ.contDiffOn hκ'κ.injective.injOn
    (fun p _ => hder p) hab hA (subset_univ _) hB hV hdisj hAV
  exact ⟨ψ, h1, h2, fun t x hx => h3 t x fun v hv => ⟨mem_univ _, hx v hv⟩, h4⟩

/-- A compact subset of an open set which is star-shaped about `c` can be pulled into any
neighbourhood of `c` by an isotopy supported in that open set, moving each point along its
segment to `c`. -/
theorem exists_compress {U K : Set E} {c : E} (hU : IsOpen U) (hstar : StarConvex ℝ c U)
    (hK : IsCompact K) (hKU : K ⊆ U) {W : Set E} (hW : W ∈ 𝓝 c) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ U ∧
      ∀ x ∈ K, ψ.toFun 1 x ∈ W := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN, hN0⟩ : ∃ N : ℝ, Real.exp (-N) * (R + ‖c‖ + 1) < r ∧ 0 ≤ N := by
    refine ⟨max 0 (Real.log ((R + ‖c‖ + 1) / r) + 1), ?_, le_max_left _ _⟩
    have hpos : (0 : ℝ) < R + ‖c‖ + 1 := by positivity
    have h1 : Real.exp (-(max 0 (Real.log ((R + ‖c‖ + 1) / r) + 1))) <
        r / (R + ‖c‖ + 1) := by
      rw [← Real.lt_log_iff_exp_lt (by positivity), Real.log_div hr.ne' hpos.ne']
      rw [Real.log_div hpos.ne' hr.ne']
      linarith [le_max_right (0 : ℝ) (Real.log (R + ‖c‖ + 1) - Real.log r + 1)]
    calc _ < r / (R + ‖c‖ + 1) * (R + ‖c‖ + 1) := mul_lt_mul_of_pos_right h1 hpos
      _ = r := div_mul_cancel₀ _ hpos.ne'
  have hκ : ContDiff ℝ ∞ fun p : ℝ × E => c + Real.exp (-p.1) • (p.2 - c) :=
    contDiff_const.add ((contDiff_fst.neg.exp).smul (contDiff_snd.sub contDiff_const))
  have hκ' : ContDiff ℝ ∞ fun p : ℝ × E => c + Real.exp p.1 • (p.2 - c) :=
    contDiff_const.add ((contDiff_fst.exp).smul (contDiff_snd.sub contDiff_const))
  obtain ⟨ψ, h1, -, -, h4⟩ := exists_carry (κ := fun v x => c + Real.exp (-v) • (x - c))
    (κ' := fun v x => c + Real.exp v • (x - c)) hκ hκ'
    (fun v x => by simp [smul_smul, ← Real.exp_add])
    (fun v x => by simp [smul_smul, ← Real.exp_add]) hN0 hK isClosed_empty hU
    (fun _ _ _ _ => notMem_empty _) (fun v hv x hx => by
      have := hstar (hKU hx) (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hv.1)))
        (Real.exp_pos (-v)).le (sub_add_cancel _ _)
      convert this using 1
      module)
  refine ⟨ψ, h1, fun x hx => hball ?_⟩
  have h5 := h4 x hx
  simp only [neg_zero, Real.exp_zero, one_smul, add_sub_cancel] at h5
  rw [h5, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h6 : ‖x - c‖ ≤ R + ‖c‖ + 1 := by linarith [norm_sub_le x c, hKR x hx]
  exact (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans_lt hN

end Clasper.SupportedIsotopy
