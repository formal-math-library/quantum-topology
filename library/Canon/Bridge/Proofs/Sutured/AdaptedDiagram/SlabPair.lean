/-
The pair in normal form on a slab about a good decomposing surface.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabEstimate

/-!
# The pair on a slab

For a thin slab the blended pair increases off its zeros and the edges.  A bump that is one on
`|s| ≤ 5 c / 2` and zero from `|s| = 3 c` on joins it to the pair of the boundary on the manifold;
off the image of the middle of the triple slab nothing changes.

## Main results

* `Sutured.DecomposingSurface.exists_isSlab`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable {S : DecomposingSurface γ} {f : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {g : S.Surface → ℝ} {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {lam a : S.Surface → ℝ}
  {c c₁ : ℝ} {U : Set M} {u N : Set S.Surface}

/-- A pair on the triple slab that is the boundary pair near the boundary of the surface extends
to the manifold, unchanged off the image of the rest of the triple slab. -/
theorem exists_extend_slab (hp : S.IsBoundaryPair f w U c₁) {F : S.Surface × ℝ → ℝ}
    {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p}
    (hF : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F)
    (hV : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ fun p =>
      (⟨p, V p⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)))
    (hc : 0 < c) (hu : ∀ p : S.Surface × ℝ, p.1 ∈ u → |p.2| ≤ 3 * c →
      F p = f (S.tube p) ∧ V p = S.pullField w p)
    (hle : ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
      |F p| ≤ 1 ∧ (p.1 ∈ (𝓡∂ 2).interior S.Surface → |F p| < 1)) :
    ∃ (g' : M → ℝ) (w' : ∀ q : M, TangentSpace (𝓡∂ 3) q),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g' ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ p : S.Surface × ℝ, |p.2| ≤ 5 / 2 * c → g' (S.tube p) = F p ∧
        w' (S.tube p) = mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p (V p)) ∧
      (∀ q ∉ S.tube '' ((uᶜ : Set S.Surface) ×ˢ Icc (-(3 * c)) (3 * c)),
        g' q = f q ∧ w' q = w q) ∧
      (∀ q, g' q ∈ Icc (-1 : ℝ) 1) ∧ ∀ q ∈ (𝓡∂ 3).interior M, g' q ∈ Ioo (-1 : ℝ) 1 := by
  have := S.t2Space_surface
  obtain ⟨hts, hte, -, htb, -, -, -⟩ := S.isDecomposingTube
  have hloc := S.isLocalDiffeomorph_tube
  let χ : ContDiffBump (0 : ℝ) := ⟨5 / 2 * c, 3 * c, by positivity, by linarith⟩
  have hχ0 : ∀ {s : ℝ}, 3 * c ≤ |s| → χ s = 0 := fun {s} hs =>
    χ.zero_of_le_dist (by simpa using hs)
  have hχ1 : ∀ {s : ℝ}, |s| ≤ 5 / 2 * c → χ s = 1 := fun {s} hs =>
    χ.one_of_mem_closedBall (by simpa using hs)
  set K : Set (S.Surface × ℝ) := univ ×ˢ Icc (-(3 * c)) (3 * c)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hχK : ∀ p ∉ K, χ p.2 = 0 := fun p hp' =>
    hχ0 (le_of_lt (not_le.1 fun h => hp' ⟨mem_univ _, abs_le.1 h⟩))
  let D₁ : S.Surface × ℝ → ℝ := fun p => χ p.2 * (F p - f (S.tube p))
  let D₂ : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p := fun p =>
    χ p.2 • (V p - S.pullField w p)
  let g' : M → ℝ := fun q => f q + extend S.tube D₁ 0 q
  let w' : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => w q + Manifold.pushFieldZero S.tube D₂ q
  have hgt : ∀ p, g' (S.tube p) = f (S.tube p) + χ p.2 * (F p - f (S.tube p)) := fun p => by
    show f (S.tube p) + _ = _
    rw [hte.injective.extend_apply]
  have hwt : ∀ p, w' (S.tube p) = mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p
      (S.pullField w p + D₂ p) := fun p => by
    show w (S.tube p) + _ = _
    rw [Manifold.pushFieldZero_apply hte.injective, map_add, S.mfderiv_pullField]
  have hout : ∀ q ∉ S.tube '' ((uᶜ : Set S.Surface) ×ˢ Icc (-(3 * c)) (3 * c)),
      g' q = f q ∧ w' q = w q := by
    intro q hq
    by_cases hr : q ∈ range S.tube
    · obtain ⟨p, rfl⟩ := hr
      have h0 : χ p.2 = 0 ∨ F p = f (S.tube p) ∧ V p = S.pullField w p := by
        by_cases hs : 3 * c ≤ |p.2|
        · exact Or.inl (hχ0 hs)
        · rw [not_le] at hs
          exact Or.inr (hu p (of_not_not fun h => hq ⟨p, ⟨h, abs_le.1 hs.le⟩, rfl⟩) hs.le)
      rw [hgt, hwt, ← S.mfderiv_pullField w p]
      rcases h0 with h0 | ⟨h1, h2⟩
      · exact ⟨by rw [h0, zero_mul, add_zero], by simp only [D₂, h0, zero_smul, add_zero]⟩
      · exact ⟨by rw [h1, sub_self, mul_zero, add_zero],
          by simp only [D₂, h2, sub_self, smul_zero, add_zero]⟩
    · refine ⟨?_, ?_⟩
      · show f q + _ = f q
        rw [extend_apply' _ _ _ (fun ⟨p, hp'⟩ => hr ⟨p, hp'⟩)]
        exact add_zero _
      · show w q + _ = w q
        rw [Manifold.pushFieldZero_of_notMem_range D₂ hr, add_zero]
  refine ⟨g', w', hp.contMDiff_height.add (Manifold.contMDiff_extend_zero hloc hte.injective
      (((χ.contDiff.contMDiff).comp contMDiff_snd).mul (hF.sub (hp.contMDiff_height.comp hts))) hK
      fun p hp' => by simp only [D₁, hχK p hp', zero_mul]),
    hp.contMDiff_field.add_section (Manifold.contMDiff_pushFieldZero hloc hte.injective
      (((χ.contDiff.contMDiff).comp contMDiff_snd).smul_section
        (hV.sub_section (S.contMDiff_pullField hp.contMDiff_field))) hK
      fun p hp' => by simp only [D₂, hχK p hp', zero_smul]),
    fun p hp' => ⟨?_, ?_⟩, hout, ?_, ?_⟩
  · rw [hgt, hχ1 hp', one_mul, add_sub_cancel]
  · rw [hwt]
    simp only [D₂, hχ1 hp', one_smul, add_sub_cancel]
  · intro q
    by_cases hr : q ∈ S.tube '' ((uᶜ : Set S.Surface) ×ˢ Icc (-(3 * c)) (3 * c))
    · obtain ⟨p, ⟨-, hs⟩, rfl⟩ := hr
      rw [hgt, show f (S.tube p) + χ p.2 * (F p - f (S.tube p)) =
        (1 - χ p.2) * f (S.tube p) + χ p.2 * F p by ring]
      exact (convex_Icc (-1 : ℝ) 1) (hp.mem_Icc _) (abs_le.1 (hle p (abs_le.2 hs)).1)
        (sub_nonneg.2 χ.le_one) χ.nonneg (sub_add_cancel _ _)
    · rw [(hout q hr).1]
      exact hp.mem_Icc q
  · intro q hq
    by_cases hr : q ∈ S.tube '' ((uᶜ : Set S.Surface) ×ˢ Icc (-(3 * c)) (3 * c))
    · obtain ⟨p, ⟨-, hs⟩, rfl⟩ := hr
      have hpi : p.1 ∈ (𝓡∂ 2).interior S.Surface := by
        rw [← (𝓡∂ 2).compl_boundary]
        exact fun h => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hq ((htb p).2 h)
      rw [hgt, show f (S.tube p) + χ p.2 * (F p - f (S.tube p)) =
        (1 - χ p.2) * f (S.tube p) + χ p.2 * F p by ring]
      exact (convex_Ioo (-1 : ℝ) 1) (hp.mem_Ioo _ hq)
        (_root_.abs_lt.1 ((hle p (abs_le.2 hs)).2 hpi))
        (sub_nonneg.2 χ.le_one) χ.nonneg (sub_add_cancel _ _)
    · rw [(hout q hr).1]
      exact hp.mem_Ioo q hq

namespace IsBlend

variable (hb : S.IsBlend f w U g X lam a u N)
include hb

/-- For a thin slab each zero of the field on the surface has a box. -/
theorem eventually_box : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ g' : M → ℝ,
    (∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c → g' (S.tube p) = S.slabHeight f g lam a c p) →
      ∀ z, X z = 0 → ∃ e r, S.IsSaddleBox c g' (S.slabField w X lam a c) a g X z e r := by
  suffices h : ∀ z ∈ {z | X z = 0}, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ g' : M → ℝ,
      (∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c → g' (S.tube p) = S.slabHeight f g lam a c p) →
        ∃ e r, S.IsSaddleBox c g' (S.slabField w X lam a c) a g X z e r from
    (hb.finite.eventually_all.2 h).mono fun c h g' hg z hz => h z hz g' hg
  intro z hz
  obtain ⟨hgz, e, r, η, he, hze, hsrc, hr, hη, hbox, hlin, hinc, hax⟩ := hb.exists_box z hz
  filter_upwards [eventually_mul_lt hη 4] with c hc g' hg
  refine ⟨e, r, he, hze, fun x hx => (hsrc hx).1, hr, hbox, hgz, hlin, hinc,
    fun x hx => (hb.eq_saddleZone x (hsrc hx).2).2,
    fun x hx s _ => (hb.slab_eq_saddle (c := c) (p := (x, s)) (hsrc hx).2).2,
    fun x hx s hs => (hg (x, s) hs).trans (hb.slab_eq_saddle (p := (x, s)) (hsrc hx).2).1,
    fun x hx h1 h2 => ?_, fun x hx h1 h2 => ?_⟩
  · have h := hax x hx 0 h1 fun i hi => by
      fin_cases i
      exacts [absurd rfl hi, h2]
    simp only [Fin.val_zero, zero_lt_one, if_true] at h
    linarith
  · have h := hax x hx 1 h1 fun i hi => by
      fin_cases i
      exacts [h2, absurd rfl hi]
    simp only [Fin.val_one, lt_irrefl, if_false, one_mul] at h
    linarith

/-- The blended pair of a slab thin enough is in normal form on it. -/
theorem exists_isSlab_of_bounds (hp : S.IsBoundaryPair f w U c₁) (hc : 0 < c)
    (hc4 : c < 1 / 4) (hc₁ : 3 * c < c₁)
    (hψ : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ 2 * c → ψ t = 1) ∧
      (∀ t, 1 / 2 ≤ |t| → ψ t = 0) ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, |deriv ψ t| * c ≤ 1 / 4)
    (hpos : ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c → (p.1 ∈ u → S.tube p ∈ U) ∧
      (S.tube p ∉ γ.edges → S.slabField w X lam a c p ≠ 0 →
        0 < (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p
          (S.slabField w X lam a c p))))
    (hle : ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c → |S.slabHeight f g lam a c p| ≤ 1 ∧
      (p.1 ∈ (𝓡∂ 2).interior S.Surface → |S.slabHeight f g lam a c p| < 1))
    (hfib : ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
      |(show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))| * c ≤ 1 / 4)
    (hzero : ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
      (S.slabField w X lam a c p = 0 ↔ X p.1 = 0 ∧ |p.2| = c))
    (hbox : ∀ g' : M → ℝ,
      (∀ p : S.Surface × ℝ, |p.2| ≤ 2 * c → g' (S.tube p) = S.slabHeight f g lam a c p) →
        ∀ z, X z = 0 → ∃ e r, S.IsSaddleBox c g' (S.slabField w X lam a c) a g X z e r) :
    ∃ g' w' U', S.IsSlab c g' w' (S.slabField w X lam a c) a g X U' {z | X z = 0} := by
  obtain ⟨hts, hte, htd, htb, -, -, -⟩ := S.isDecomposingTube
  obtain ⟨hFs, hVs⟩ := hb.contMDiff_slab hp c
  obtain ⟨g', w', hg's, hw's, hin, hout, hIcc, hIoo⟩ := exists_extend_slab hp hFs hVs hc
    (u := u) (fun p hp' hs => hb.slab_eq_boundary hp hp' (lt_of_le_of_lt hs hc₁)) hle
  set C : Set M := S.tube '' ((uᶜ : Set S.Surface) ×ˢ Icc (-(3 * c)) (3 * c))
  have hC : IsClosed C := ((hb.isOpen_boundaryZone.isClosed_compl.isCompact.prod
    isCompact_Icc).image hts.continuous).isClosed
  have hbC : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ C := by
    rintro _ hq ⟨p, ⟨hpu, -⟩, rfl⟩
    exact hpu (hb.boundary_subset ((htb p).1 hq))
  have hd : ∀ p : S.Surface × ℝ, |p.2| < 5 / 2 * c →
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (g' ∘ S.tube) p =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p := fun p hp' =>
    Filter.EventuallyEq.mfderiv_eq (by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd)
        (continuous_const (y := 5 / 2 * c))).mem_nhds hp'] with r hr
      exact (hin r (le_of_lt hr)).1)
  have hRb : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun q hq => γ.boundary_eq.superset
    (hq.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inl (Or.inr h)))
  have heb : ∀ q ∈ γ.edges, q ∈ (𝓡∂ 3).boundary M := by
    rintro q ⟨i, z, rfl | rfl⟩ <;> exact γ.collar_subset i (mem_range_self _)
  set U' : Set M := S.tube '' (univ ×ˢ Ioo (-(2 * c)) (2 * c)) ∪ (U ∩ Cᶜ)
  have hcases : ∀ q ∈ U', q ∈ U ∩ Cᶜ ∨
      ∃ p : S.Surface × ℝ, |p.2| < 2 * c ∧ S.tube p = q ∧ q ∉ γ.edges := by
    rintro q (⟨p, ⟨-, hp'⟩, rfl⟩ | h)
    · by_cases he : S.tube p ∈ γ.edges
      · exact Or.inl ⟨hp.boundary_subset (heb _ he), hbC _ (heb _ he)⟩
      · exact Or.inr ⟨p, _root_.abs_lt.2 hp', rfl, he⟩
    · exact Or.inl h
  have hev : ∀ q ∈ Cᶜ, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q :=
    fun q hq => Filter.EventuallyEq.mfderiv_eq (by
      filter_upwards [hC.isOpen_compl.mem_nhds hq] with r hr
      exact (hout r hr).1)
  have hinc : ∀ q ∈ U', q ∉ γ.edges → w' q ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q (w' q)) := by
    intro q hq he hw0
    rcases hcases q hq with ⟨h1, h2⟩ | ⟨p, hp', rfl, -⟩
    · rw [hev q h2, (hout q h2).2]
      exact hp.increases q h1 he
    · rw [(hin p (by linarith)).2] at hw0 ⊢
      refine lt_of_lt_of_eq ((hpos p (by linarith)).2 he fun h => hw0 (by rw [h, map_zero])) ?_
      refine (DFunLike.congr_fun (hd p (by linarith)).symm _).trans ?_
      exact mfderiv_comp_apply p ((hg's _).mdifferentiableAt (by simp))
        ((hts _).mdifferentiableAt (by simp)) _
  refine ⟨g', w', U', hc, hc4, hψ, hg's, hw's,
    (hte.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).union (hp.isOpen.inter hC.isOpen_compl),
    fun q hq => Or.inr ⟨hp.boundary_subset hq, hbC q hq⟩,
    fun p hp' => Or.inl ⟨p, ⟨mem_univ _, _root_.abs_lt.1 (by linarith)⟩, rfl⟩,
    fun q hq => (hout q (hbC q (hRb (Or.inr hq)))).1.trans (hp.eq_rMinus q hq),
    fun q hq => (hout q (hbC q (hRb (Or.inl hq)))).1.trans (hp.eq_rPlus q hq),
    fun i z => (hout _ (hbC _ (γ.collar_subset i (mem_range_self _)))).1.trans (hp.eq_suture i z),
    hIcc, hIoo, fun q => ?_, fun q hq hw0 => ?_, hinc,
    fun p hp' => (hin p (by linarith)).2.symm,
    fun p _ => slabField_snd p, hb.contMDiff_factor, fun x => (hb.factor_mem_Icc x).1,
    fun x hx => (hb.eq_boundaryZone x (hb.boundary_subset hx)).2, fun p hp' => ?_, hb.finite,
    fun q hq => ?_, fun z hz => hbox g' (fun p hp' => (hin p (by linarith)).1) z hz⟩
  · by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · rw [(hout q (hbC q hq)).2]
      exact hp.isBoundaryVector q
    · exact ⟨fun h => absurd (hRb (Or.inl h.1)) hq, fun h => absurd (hRb (Or.inr h.1)) hq,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hq⟩
  · intro h0
    by_cases he : q ∈ γ.edges
    · rcases hcases q hq with ⟨h1, h2⟩ | ⟨p, -, -, h⟩
      · exact (hp.ne_zero q h1).2 ((hev q h2).symm.trans h0)
      · exact h he
    · have := hinc q hq he hw0
      rw [h0] at this
      exact lt_irrefl _ this
  · rw [hd p (by linarith)]
    exact hfib p (by linarith)
  · constructor
    · intro hw0
      rcases hcases q hq with ⟨h1, h2⟩ | ⟨p, hp', rfl, -⟩
      · exact absurd ((hout q h2).2.symm.trans hw0) (hp.ne_zero q h1).1
      · rw [(hin p (by linarith)).2] at hw0
        obtain ⟨h1, h2⟩ := (hzero p (by linarith)).1 ((htd p).1 (hw0.trans (map_zero _).symm))
        exact ⟨p.1, h1, p.2, h2, rfl⟩
    · rintro ⟨z, hz, s, hs, rfl⟩
      rw [(hin (z, s) (by show |s| ≤ _; rw [hs]; linarith)).2,
        (hzero (z, s) (by show |s| ≤ _; rw [hs]; linarith)).2 ⟨hz, hs⟩, map_zero]

end IsBlend

/-- A pair in normal form on some slab about a good surface with vertical slices. -/
theorem exists_isSlab (hT : γ.tori = ∅) (hS : S.IsGood) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hv : S.HasVerticalSlices c₀) :
    ∃ (c : ℝ) (g : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
      (V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p) (a h : S.Surface → ℝ)
      (X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x) (U : Set M) (Z : Set S.Surface),
      c ≤ c₀ ∧ S.IsSlab c g w V a h X U Z := by
  obtain ⟨f, w, U, c₁, hc₁₀, hp⟩ := S.exists_isBoundaryPair hT hc₀ hv
  obtain ⟨g, X, lam, a, u, N, hb⟩ := S.exists_isBlend hT hS hp
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((ψ.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  have hψ : ∀ t, |deriv ψ t| ≤ |K| := fun t => by
    by_cases ht : |t| ≤ 1
    · exact (hK t (abs_le.1 ht)).trans (le_abs_self K)
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)), deriv_const, abs_zero]
      · exact abs_nonneg K
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 ht)] with r hr
      exact ψ.zero_of_le_dist (by
        show (1 : ℝ) / 2 ≤ dist r 0
        rw [Real.dist_eq, sub_zero]
        linarith [show (1 : ℝ) < |r| from hr])
  obtain ⟨c, hc, hc8, hcK, hcc₁, hpos, hle, hfib, hzero, hbox⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_mul_lt one_pos 8).and
      ((eventually_mul_lt (by norm_num : (0 : ℝ) < 1 / 4) |K|).and
      ((eventually_mul_lt hp.pos 3).and
      ((hb.eventually_pos hp).and ((hb.eventually_abs_le hp).and
      ((hb.eventually_fibre_bound hp).and ((hb.eventually_zero hp).and
      hb.eventually_box)))))))).exists
  replace hc : 0 < c := hc
  obtain ⟨g', w', U', hs⟩ := hb.exists_isSlab_of_bounds hp hc (by linarith) hcc₁
    ⟨ψ, ψ.contDiff, fun t ht => ψ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      show |t| ≤ 1 / 4
      linarith), fun t ht => ψ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact ht), fun t => ⟨ψ.nonneg, ψ.le_one⟩, fun t =>
      (mul_le_mul_of_nonneg_right (hψ t) hc.le).trans hcK.le⟩ hpos hle hfib hzero hbox
  exact ⟨c, g', w', _, a, g, X, U', _, by linarith, hs⟩

end DecomposingSurface

end Sutured
