/-
The base of the model exists for every handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideBase

/-!
# Existence of the base

For a slide off a closed set the pants in normal form have a widening off that set and the other
circles.  Round bands about the kept and the old circle lie in the widening; bands about the
other circles avoid it.

## Main results

* `FloerAnalysis.HS.exists_slideBase`: the base exists, its cores being the circles slid from.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- A point in round coordinates lies in every set that holds the circle through it about the
centre. -/
theorem roundPoint_mem {k R δ : ℝ} {V : Set ℂ} {p : ℝ × ℝ}
    (h : range (roundCurve (k - roundRadius R δ p.2) (k + roundRadius R δ p.2)) ⊆ V) :
    roundPoint k R δ p ∈ V :=
  h ⟨Circle.exp p.1, by
    rw [roundCurve, roundPoint, Circle.coe_exp,
      show (k - roundRadius R δ p.2 + (k + roundRadius R δ p.2)) / 2 = k by ring,
      show (k + roundRadius R δ p.2 - (k - roundRadius R δ p.2)) / 2 = roundRadius R δ p.2 by ring]⟩

/-- At heights of at most two the radius changes by at most four units. -/
theorem abs_roundRadius_sub_le {R δ y : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hy : |y| ≤ 2) :
    |roundRadius R δ y - R| ≤ 4 * δ := by
  have h1 : |δ * y| ≤ 2 * δ := by rw [abs_mul, abs_of_pos hδ]; nlinarith
  have h2 : R ≤ Real.sqrt (R ^ 2 + (δ * y) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h3 : Real.sqrt (R ^ 2 + (δ * y) ^ 2) ≤ R + |δ * y| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (δ * y), abs_nonneg (δ * y)]
  obtain ⟨a, b⟩ := abs_le.1 h1
  unfold roundRadius
  rw [abs_le]
  constructor <;> linarith

/-- The core of a round band is the circle. -/
theorem range_roundBand_core {S : Type*} (ψ : ℂ → S) {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ) :
    (range fun θ => roundBand ψ ((l + r) / 2) ((r - l) / 2) δ (θ, 0)) = ψ '' roundCircle l r := by
  have hR : 0 < (r - l) / 2 := by linarith
  have h := range_roundPoint_cos (k := (l + r) / 2) hR hδ (η := 0)
  simp only [zero_div, zero_mul, add_zero, zero_pow two_ne_zero, Real.sqrt_sq hR.le] at h
  rw [show (l + r) / 2 - (r - l) / 2 = l by ring, show (l + r) / 2 + (r - l) / 2 = r by ring] at h
  rw [← h, ← range_comp]
  congr 1
  funext θ
  simp [roundBand, heightClamp]

variable {D : PointedDiagram} {K : Set D.Surface} {b : Fin D.d → Circle → D.Surface}

/-- **The base exists.** -/
theorem exists_slideBase (hK : IsClosed K)
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hbK : ∀ i, Disjoint (range (b i)) K) (h : IsSmoothHandleslide K b D.upper) :
    ∃ B : SlideBase D K, (range fun l => range fun θ => B.shell l (θ, 0)) = range (range ∘ b) := by
  classical
  obtain ⟨σ, i, j, hij, hsame, U, P, hU, hsub, hinj, hP, hd, hPK, hPb, hABC⟩ := h
  obtain ⟨p, ψ, O, hψ, hpO, hpants, hC, hB, hA⟩ := exists_pantsDisc hU hsub hinj hP hd hABC
  have hne : σ i ≠ σ j := σ.injective.ne hij
  set X := K ∪ ⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, range (b l) with hX
  have hXc : IsClosed X := hK.union ((Set.toFinite _).isClosed_biUnion fun l _ =>
    (isCompact_range (hb l).contMDiff.continuous).isClosed)
  have hPX : Disjoint (ψ '' p.pants) X := by
    rw [hpants]
    refine disjoint_union_right.2 ⟨hPK, ?_⟩
    simp only [disjoint_iUnion_right]
    exact fun l hl => hPb l hl.1 hl.2
  -- the window
  obtain ⟨ε, hε, hεV⟩ := p.exists_margin
    (hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hXc.isOpen_compl)
    fun z hz => ⟨hpO hz, fun hx => disjoint_left.1 hPX (mem_image_of_mem ψ hz) hx⟩
  obtain ⟨t₀, ⟨hsmall₀, hsub₀⟩, ht₀⟩ :=
    ((p.eventually_enlarge_subset hε).and self_mem_nhdsWithin).exists
  have ht₀' : 0 < t₀ := ht₀
  set δ := t₀ / 16 with hδdef
  have hδ : 0 < δ := by positivity
  have hsmall : p.IsSmall (8 * δ) := by
    obtain ⟨-, a, b, c, d, e⟩ := hsmall₀
    refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  set Big := (p.enlarge hsmall₀).pants with hBig
  set Vo := interior Big with hVo
  have hBigc : IsCompact Big := (p.enlarge hsmall₀).isCompact_pants
  have hcont : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  have hinner : (p.enlarge hsmall).pants ⊆ Vo := by
    refine fun z hz => interior_maximal (s := Big) (t := {z | roundForm (p.outLeft - t₀)
      (p.outRight + t₀) z < 0 ∧ 0 < roundForm (p.oldLeft + t₀) (p.oldRight - t₀) z ∧
      0 < roundForm (p.keptLeft + t₀) (p.keptRight - t₀) z}) ?_ ?_ ?_
    · exact fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
    · exact (isOpen_lt (hcont _ _) continuous_const).inter
        ((isOpen_lt continuous_const (hcont _ _)).inter (isOpen_lt continuous_const (hcont _ _)))
    · obtain ⟨z1, z2, z3⟩ := hz
      simp only [PantsShape.enlarge] at z1 z2 z3
      have e1 := PantsShape.roundForm_sub_add (p.outLeft - 8 * δ) (p.outRight + 8 * δ)
        (t₀ - 8 * δ) z
      have e2 := PantsShape.roundForm_sub_add (p.oldLeft + t₀) (p.oldRight - t₀) (t₀ - 8 * δ) z
      have e3 := PantsShape.roundForm_sub_add (p.keptLeft + t₀) (p.keptRight - t₀)
        (t₀ - 8 * δ) z
      ring_nf at e1 e2 e3 z1 z2 z3 ⊢
      obtain ⟨-, a, b, c, d, e⟩ := hsmall₀
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt]
  set pt : ℂ := ((p.outLeft : ℝ) : ℂ)
  have hptmem : pt ∈ (p.enlarge hsmall).pants := p.ofReal_mem_enlarge hsmall
    (Or.inl (Or.inl ⟨by linarith, by linarith [p.outLeft_lt]⟩))
  set W := connectedComponentIn Vo pt with hW
  have hWopen : IsOpen W := isOpen_interior.connectedComponentIn
  have hinW : (p.enlarge hsmall).pants ⊆ W :=
    (isPreconnected_pants _).subset_connectedComponentIn hptmem hinner
  have hWBig : W ⊆ Big := (connectedComponentIn_subset _ _).trans interior_subset
  have hBigV : Big ⊆ O ∩ ψ ⁻¹' Xᶜ := hsub₀.trans hεV
  have hWX : Disjoint (ψ '' W) X :=
    disjoint_left.2 fun x ⟨z, hz, hzx⟩ hx => (hBigV (hWBig hz)).2 (hzx ▸ hx)
  -- the bands of the other circles
  have hClosed : IsClosed (K ∪ ψ '' Big) := hK.union
    (hBigc.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono
      (hBigV.trans inter_subset_left))).isClosed
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hb hbd
  let ν := {l : Fin D.d // l ≠ i ∧ l ≠ j}
  set γ : ν → ℝ → D.Surface := fun l θ => b l.1 (Circle.exp θ) with hγ
  have hrange : ∀ l : ν, range (γ l) = range (b l.1) := fun l =>
    Circle.exp_surjective.range_comp (b l.1)
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand (γ := γ)
    (fun l => (hb l.1).contMDiff.comp contMDiff_circleExp)
    (fun l θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun l s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff l.1)]
      exact hfam.velocity_ne_zero l.1 _)
    (fun l s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective l.1 h)
      exact ⟨m, by linarith⟩)
    (fun l m hlm => by
      show Disjoint (range (γ l)) (range (γ m))
      rw [hrange, hrange]
      exact hbd (Subtype.coe_ne_coe.2 hlm))
    hClosed (fun l => by
      rw [hrange]
      refine disjoint_union_right.2 ⟨hbK l.1, disjoint_left.2 fun x hx ⟨z, hz, hzx⟩ => ?_⟩
      exact (hBigV hz).2 (hzx ▸ Or.inr (mem_iUnion₂.2 ⟨l.1, l.2, hx⟩)))
  -- all the bands
  set kk := (p.keptLeft + p.keptRight) / 2
  set Rk := (p.keptRight - p.keptLeft) / 2
  set kj := (p.oldLeft + p.oldRight) / 2
  set Rj := (p.oldRight - p.oldLeft) / 2
  have hRk : 0 < Rk := by have := p.kept_lt; positivity
  have hRj : 0 < Rj := by have := p.old_lt; positivity
  have hsm := hsmall
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := hsm
  have := p.outLeft_lt
  have := p.oldRight_lt
  have := p.keptRight_lt
  have hkin : ∀ θ y, |y| ≤ 2 → roundPoint kk Rk δ (θ, y) ∈ W := fun θ y hy => by
    obtain ⟨a, b⟩ := abs_le.1 (abs_roundRadius_sub_le hRk hδ hy)
    refine hinW (roundPoint_mem (p.range_roundCurve_subset_enlarge hsmall ?_ ?_ ?_))
    · simp only [kk, Rk] at a b ⊢; linarith
    · refine Or.inl (Or.inr ⟨?_, ?_⟩) <;> simp only [kk, Rk] at a b ⊢ <;> linarith
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [kk, Rk] at a b ⊢ <;> linarith
  have hjin : ∀ θ y, |y| ≤ 2 → roundPoint kj Rj δ (θ, y) ∈ W := fun θ y hy => by
    obtain ⟨a, b⟩ := abs_le.1 (abs_roundRadius_sub_le hRj hδ hy)
    refine hinW (roundPoint_mem (p.range_roundCurve_subset_enlarge hsmall ?_ ?_ ?_))
    · simp only [kj, Rj] at a b ⊢; linarith
    · refine Or.inl (Or.inl ⟨?_, ?_⟩) <;> simp only [kj, Rj] at a b ⊢ <;> linarith
    · refine Or.inl (Or.inr ⟨?_, ?_⟩) <;> simp only [kj, Rj] at a b ⊢ <;> linarith
  have hWO : W ⊆ O := hWBig.trans (hBigV.trans inter_subset_left)
  set band : Fin D.d → ℝ × ℝ → D.Surface := fun l =>
    if hi : σ.symm l = i then roundBand ψ kk Rk δ
    else if hj : σ.symm l = j then roundBand ψ kj Rj δ
    else G ⟨σ.symm l, hi, hj⟩ with hband
  have hbk : band (σ i) = roundBand ψ kk Rk δ := by simp [hband]
  have hbj : band (σ j) = roundBand ψ kj Rj δ := by simp [hband, hij.symm]
  have hother : ∀ (l : Fin D.d) (hl : σ.symm l ≠ i ∧ σ.symm l ≠ j),
      band l = G ⟨σ.symm l, hl⟩ := fun l hl => by simp [hband, hl.1, hl.2]
  have hkind : ∀ l, band l = roundBand ψ kk Rk δ ∧ l = σ i ∨
      band l = roundBand ψ kj Rj δ ∧ l = σ j ∨
      ∃ hl : σ.symm l ≠ i ∧ σ.symm l ≠ j, band l = G ⟨σ.symm l, hl⟩ := by
    intro l
    by_cases h1 : σ.symm l = i
    · obtain rfl : l = σ i := by rw [← h1, Equiv.apply_symm_apply]
      exact Or.inl ⟨hbk, rfl⟩
    by_cases h2 : σ.symm l = j
    · obtain rfl : l = σ j := by rw [← h2, Equiv.apply_symm_apply]
      exact Or.inr (Or.inl ⟨hbj, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, hother l ⟨h1, h2⟩⟩)
  have hclamp : ∀ y : ℝ, |heightClamp y| ≤ 2 := abs_heightClamp_le
  have hWpts : ∀ k R, (∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ W) → ∀ q,
      roundBand ψ k R δ q ∈ ψ '' W := fun k R hin q => mem_image_of_mem ψ (hin _ _ (hclamp _))
  have hGW : ∀ (l : ν) (q : ℝ × ℝ), |q.2| < 1 → G l q ∉ ψ '' W := fun l q hq hm =>
    hGK l q hq (Or.inr (image_mono hWBig hm))
  have hkj : ∀ q q', roundBand ψ kk Rk δ q ≠ roundBand ψ kj Rj δ q' := fun q q' he => by
    have hz := hψ.injOn (hWO (hkin _ _ (hclamp _))) (hWO (hjin _ _ (hclamp _))) he
    have h1 := norm_roundPoint_sub (k := kk) (δ := δ) hRk (q.1, heightClamp q.2)
    have h2 := norm_roundPoint_sub (k := kj) (δ := δ) hRj (q'.1, heightClamp q'.2)
    rw [hz] at h1
    have h3 := norm_sub_le_norm_sub_add_norm_sub (kj : ℂ)
      (roundPoint kj Rj δ (q'.1, heightClamp q'.2)) (kk : ℂ)
    rw [h1, norm_sub_rev, norm_sub_rev (kj : ℂ), h2, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    obtain ⟨-, a⟩ := abs_le.1 (abs_roundRadius_sub_le hRk hδ (hclamp q.2))
    obtain ⟨-, b⟩ := abs_le.1 (abs_roundRadius_sub_le hRj hδ (hclamp q'.2))
    have := le_abs_self (kk - kj)
    simp only [kk, Rk, kj, Rj] at *
    linarith
  have hfamily : Isotopy.IsBandFamily K band := by
    refine ⟨fun l => ?_, fun l l' q q' hq hq' he => ?_, fun l q hq => ?_⟩
    · rcases hkind l with ⟨e, -⟩ | ⟨e, -⟩ | ⟨hl, e⟩ <;> rw [e]
      exacts [isBand_roundBand hψ hRk hδ fun θ y hy => hWO (hkin θ y hy),
        isBand_roundBand hψ hRj hδ fun θ y hy => hWO (hjin θ y hy), hG _]
    · rcases hkind l with ⟨e, el⟩ | ⟨e, el⟩ | ⟨hl, e⟩ <;>
        rcases hkind l' with ⟨e', el'⟩ | ⟨e', el'⟩ | ⟨hl', e'⟩ <;> rw [e, e'] at he
      · exact el.trans el'.symm
      · exact absurd he (hkj q q')
      · exact absurd (he ▸ hWpts _ _ hkin q) (hGW _ q' hq')
      · exact absurd he.symm (hkj q' q)
      · exact el.trans el'.symm
      · exact absurd (he ▸ hWpts _ _ hjin q) (hGW _ q' hq')
      · exact absurd (he.symm ▸ hWpts _ _ hkin q') (hGW _ q hq)
      · exact absurd (he.symm ▸ hWpts _ _ hjin q') (hGW _ q hq)
      · exact σ.symm.injective (congrArg Subtype.val (hGd _ _ q q' hq hq' he))
    · rcases hkind l with ⟨e, -⟩ | ⟨e, -⟩ | ⟨hl, e⟩ <;> rw [e]
      · exact fun hK' => disjoint_left.1 hWX (hWpts _ _ hkin q) (Or.inl hK')
      · exact fun hK' => disjoint_left.1 hWX (hWpts _ _ hjin q) (Or.inl hK')
      · exact fun hK' => hGK _ q hq (Or.inl hK')
  have hcore : ∀ l, (range fun θ => band (σ l) (θ, 0)) = range (b l) := by
    intro l
    rcases hkind (σ l) with ⟨e, el⟩ | ⟨e, el⟩ | ⟨hl, e⟩
    · rw [e, σ.injective el]
      exact (range_roundBand_core ψ p.kept_lt hδ).trans hA
    · rw [e, σ.injective el]
      exact (range_roundBand_core ψ p.old_lt hδ).trans hB
    · rw [e]
      simp only [hG0]
      rw [hrange]
      simp
  refine ⟨⟨σ i, σ j, hne, p, δ, hsmall, ψ, O, W, hψ, hWopen,
    isPreconnected_connectedComponentIn, hWO, hinW, hWX.mono_right subset_union_left, band,
    hfamily, hbk, hbj, fun l h1 h2 q hq => ?_, hC.symm, fun l hl => ?_⟩, ?_⟩
  · rcases hkind l with ⟨-, e⟩ | ⟨-, e⟩ | ⟨hl', e⟩
    · exact absurd e h1
    · exact absurd e h2
    · rw [e]; exact hGW _ q hq
  · obtain ⟨m, rfl⟩ := σ.surjective l
    rw [hsame m fun e => hl (e ▸ rfl), hcore]
  · refine Subset.antisymm (range_subset_iff.2 fun l => ⟨σ.symm l, ?_⟩)
      (range_subset_iff.2 fun l => ⟨σ l, hcore l⟩)
    show range (b (σ.symm l)) = range fun θ => band l (θ, 0)
    rw [← hcore, Equiv.apply_symm_apply]

end FloerAnalysis.HS
