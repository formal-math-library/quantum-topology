/-
Axial homeomorphisms of a disc with holes are isotopic to the identity.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.AxialIsotopy.Cell
import Canon.Lemmas.BordismPresentation.GenusZero.Model

/-!
# Axial homeomorphisms are isotopically trivial

A homeomorphism of the plane which commutes with conjugation, keeps the upper half plane and
fixes everything off a round disc with round holes centred on the real axis is isotopic to the
identity through such homeomorphisms: the isotopy of the lower cell is mirrored.

## Main results

* `BordismPresentation.GenusZero.exists_axialFamily`.
* `BordismPresentation.GenusZero.modelIsotopic_one_of_axial`.
-/

open Set Metric Surface
open scoped ComplexConjugate Topology

noncomputable section

namespace BordismPresentation.GenusZero

/-- A continuous bijection of the plane which is the identity outside a round disc is a
homeomorphism. -/
theorem exists_homeo_of_fixed {k : ℂ → ℂ} (hk : Continuous k) (hb : Function.Bijective k) {a : ℂ}
    {R : ℝ} (hfix : ∀ z, R ≤ ‖z - a‖ → k z = z) : ∃ h : ℂ ≃ₜ ℂ, ⇑h = k := by
  set e : ℂ ≃ ℂ := Equiv.ofBijective k hb
  have hin : MapsTo k (closedBall a R) (closedBall a R) := by
    intro z hz
    by_contra h
    rw [mem_closedBall, dist_eq_norm, not_le] at h
    have := hb.1 (hfix _ h.le)
    rw [this] at h
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith
  have himg : k '' closedBall a R = closedBall a R := by
    refine hin.image_subset.antisymm fun y hy => ?_
    obtain ⟨z, rfl⟩ := hb.2 y
    refine ⟨z, ?_, rfl⟩
    by_contra h
    rw [mem_closedBall, dist_eq_norm, not_le] at h
    rw [hfix z h.le, mem_closedBall, dist_eq_norm] at hy
    linarith
  have h1 : ContinuousOn e.symm (closedBall a R) := by
    have := Jordan.continuousOn_invFunOn (isCompact_closedBall a R) hk.continuousOn hb.1.injOn
    rw [himg] at this
    refine this.congr fun y hy => hb.1 ?_
    rw [Function.invFunOn_eq (himg.symm.subset hy)]
    exact e.apply_symm_apply y
  have h2 : ContinuousOn e.symm {y | R ≤ ‖y - a‖} := by
    refine continuousOn_id.congr fun y hy => hb.1 ?_
    exact (e.apply_symm_apply y).trans (hfix y hy).symm
  refine ⟨⟨e, hk, ?_⟩, rfl⟩
  rw [← continuousOn_univ, show (univ : Set ℂ) = closedBall a R ∪ {y | R ≤ ‖y - a‖} from
    (eq_univ_of_forall fun z => (le_total ‖z - a‖ R).imp (fun h => by
      simpa [dist_eq_norm] using h) id).symm]
  exact h1.union_of_isClosed h2 isClosed_closedBall
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))

/-- The height of the upper arcs of round holes with centres `c` and radii `ρ` on the axis. -/
def holesArc {ι : Type*} [Fintype ι] (c ρ : ι → ℝ) (x : ℝ) : ℝ :=
  √(Finset.univ.sup fun i => (max (ρ i) 0 ^ 2 - (x - c i) ^ 2).toNNReal : NNReal)

theorem continuous_holesArc {ι : Type*} [Fintype ι] (c ρ : ι → ℝ) :
    Continuous (holesArc c ρ) := by
  have h : Continuous fun x : ℝ =>
      Finset.univ.sup fun i => (max (ρ i) 0 ^ 2 - (x - c i) ^ 2).toNNReal :=
    Continuous.finset_sup_apply fun i _ => continuous_real_toNNReal.comp (by fun_prop)
  exact Real.continuous_sqrt.comp (NNReal.continuous_coe.comp h)

theorem holesArc_le_iff {ι : Type*} [Fintype ι] {c ρ : ι → ℝ} {x y : ℝ} (hy : 0 ≤ y) :
    holesArc c ρ x ≤ y ↔ ∀ i, max (ρ i) 0 ^ 2 ≤ (x - c i) ^ 2 + y ^ 2 := by
  have hsup : ((Finset.univ.sup fun i =>
      (max (ρ i) 0 ^ 2 - (x - c i) ^ 2).toNNReal : NNReal) : ℝ) ≤ y ^ 2 ↔
      ∀ i, (max (ρ i) 0 ^ 2 - (x - c i) ^ 2).toNNReal ≤ (y ^ 2).toNNReal := by
    rw [← Real.toNNReal_le_toNNReal_iff (sq_nonneg y), Real.toNNReal_coe, Finset.sup_le_iff]
    simp
  rw [holesArc, Real.sqrt_le_iff, and_iff_right hy, hsup]
  refine forall_congr' fun i => ?_
  rw [Real.toNNReal_le_toNNReal_iff (sq_nonneg y)]
  constructor <;> intro h <;> linarith

theorem exists_holesArc_eq {ι : Type*} [Fintype ι] {c ρ : ι → ℝ} {x : ℝ}
    (h : 0 < holesArc c ρ x) :
    ∃ i, 0 < ρ i ∧ (x - c i) ^ 2 + holesArc c ρ x ^ 2 = ρ i ^ 2 := by
  set f : ι → NNReal := fun i => (max (ρ i) 0 ^ 2 - (x - c i) ^ 2).toNNReal with hf
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    simp [holesArc, hc] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne f
  have hpos : 0 < max (ρ i) 0 ^ 2 - (x - c i) ^ 2 := by
    by_contra hc
    rw [holesArc, hi, hf] at h
    simp only [Real.toNNReal_of_nonpos (not_lt.1 hc), NNReal.coe_zero, Real.sqrt_zero] at h
    exact lt_irrefl _ h
  have hρ : 0 < ρ i := by
    by_contra hc
    rw [max_eq_right (not_lt.1 hc)] at hpos
    nlinarith
  refine ⟨i, hρ, ?_⟩
  rw [holesArc, hi, hf, Real.coe_toNNReal _ hpos.le, Real.sq_sqrt hpos.le, max_eq_left hρ.le]
  ring

/-- **An axial homeomorphism of a disc with holes on its axis is isotopic to the identity.** -/
theorem exists_axialFamily {ι : Type*} [Fintype ι] {a R : ℝ} (hR : 0 < R) {c ρ : ι → ℝ}
    (hin : ∀ i, |c i - a| + ρ i < R) {g : ℂ ≃ₜ ℂ} (hconj : ∀ z, g (conj z) = conj (g z))
    (him : ∀ z : ℂ, 0 < z.im → 0 < (g z).im)
    (hfix : ∀ z : ℂ, R ≤ ‖z - a‖ ∨ (∃ i, ‖z - c i‖ ≤ ρ i) → g z = z) :
    ∃ F : C(unitInterval × ℂ, ℂ), (∀ z, F (0, z) = g z) ∧ (∀ z, F (1, z) = z) ∧
      ∀ t, ∃ h : ℂ ≃ₜ ℂ, (∀ z, h z = F (t, z)) ∧
        ∀ z, g z = z → R ≤ ‖z - a‖ ∨ (∃ i, ‖z - c i‖ ≤ ρ i) → h z = z := by
  classical
  set Fix : Set ℂ := {z | R ≤ ‖z - a‖ ∨ ∃ i, ‖z - c i‖ ≤ ρ i} with hFix
  set u := holesArc c ρ with hu
  set v := discArc a R with hv
  have hu0 : ∀ x, 0 ≤ u x := fun x => Real.sqrt_nonneg _
  have hlt : ∀ x, |x - a| < R → u x < v x := by
    intro x hx
    have hvp := discArc_pos hx
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨i, hρ, he⟩ := exists_holesArc_eq (c := c) (ρ := ρ) (x := x) (hvp.trans_le hc)
    have hvs : v x ^ 2 = R ^ 2 - (x - a) ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 hx])
    have h1 : |x - c i| ≤ ρ i := abs_le_of_sq_le_sq (by nlinarith) hρ.le
    have h2 : (x - a) ^ 2 + u x ^ 2 ≤ (ρ i + |c i - a|) ^ 2 := by
      have h3 : (x - a) ^ 2 = (x - c i) ^ 2 + 2 * (x - c i) * (c i - a) + |c i - a| ^ 2 := by
        rw [sq_abs]; ring
      have h4 : (x - c i) * (c i - a) ≤ |x - c i| * |c i - a| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (c i - a), mul_le_mul_of_nonneg_right h1 (abs_nonneg (c i - a))]
    nlinarith [hin i, abs_nonneg (c i - a)]
  have hle : ∀ x ∈ Icc (a - R) (a + R), u x ≤ v x := by
    intro x hx
    rcases lt_or_eq_of_le (show |x - a| ≤ R from abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      with h | h
    · exact (hlt x h).le
    · by_contra hc
      rw [not_le] at hc
      have hv0 : v x = 0 := by
        rw [hv, discArc, ← sq_abs (x - a), h, sub_self, Real.sqrt_zero]
      obtain ⟨i, hρ, he⟩ := exists_holesArc_eq (c := c) (ρ := ρ) (x := x) (hv0 ▸ hc)
      have h1 : |x - c i| ≤ ρ i := abs_le_of_sq_le_sq (by nlinarith) hρ.le
      have := abs_add_le (x - c i) (c i - a)
      rw [sub_add_sub_cancel, h] at this
      linarith [hin i]
  set C := band (a - R) (a + R) (fun x => -v x) fun x => -u x with hC
  have hmemC : ∀ {z : ℂ}, z ∈ C ↔
      z.im ≤ 0 ∧ ‖z - a‖ ≤ R ∧ ∀ i, ρ i ≤ ‖z - c i‖ := by
    intro z
    have hholes : z.im ≤ 0 → (u z.re ≤ -z.im ↔ ∀ i, ρ i ≤ ‖z - c i‖) := by
      intro him'
      rw [hu, holesArc_le_iff (by linarith)]
      refine forall_congr' fun i => ?_
      rw [neg_sq, ← norm_sub_ofReal_sq, sq_le_sq₀ (le_max_right _ _) (norm_nonneg _), max_le_iff]
      exact and_iff_left (norm_nonneg _)
    constructor
    · intro hz
      have him' : z.im ≤ 0 := hz.2.2.trans (neg_nonpos.2 (hu0 _))
      exact ⟨him', ((mem_halfDisc hR.le).1 ⟨hz.1, hz.2.1, him'⟩).1,
        (hholes him').1 (le_neg.1 hz.2.2)⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨d1, d2, -⟩ := (mem_halfDisc hR.le).2 ⟨h2, h1⟩
      exact ⟨d1, d2, le_neg.1 ((hholes h1).2 h3)⟩
  have hlow : ∀ z : ℂ, z.im ≤ 0 → (g z).im ≤ 0 := by
    intro z hz
    rcases eq_or_lt_of_le hz with h | h
    · have e : conj z = z := Complex.ext (by simp) (by simp [h])
      have := congrArg Complex.im (hconj z)
      rw [e, Complex.conj_im] at this
      linarith
    · have := him (conj z) (by simpa using h)
      rw [hconj, Complex.conj_im] at this
      linarith
  have hlow' : ∀ z : ℂ, (g z).im ≤ 0 → z.im ≤ 0 := fun z h => by
    by_contra hc
    exact (him z (not_le.1 hc)).not_ge h
  have hgC : MapsTo g C C := by
    intro z hz
    rw [hmemC] at hz ⊢
    refine ⟨hlow z hz.1, ?_, fun i => ?_⟩
    · by_contra hc
      have := g.injective (hfix (g z) (Or.inl (not_le.1 hc).le))
      rw [this] at hc
      exact hc hz.2.1
    · by_contra hc
      have := g.injective (hfix (g z) (Or.inr ⟨i, (not_le.1 hc).le⟩))
      rw [this] at hc
      exact hc (hz.2.2 i)
  have hgC' : SurjOn g C C := by
    intro y hy
    obtain ⟨z, rfl⟩ := g.surjective y
    refine ⟨z, ?_, rfl⟩
    rw [hmemC] at hy ⊢
    refine ⟨hlow' z hy.1, ?_, fun i => ?_⟩
    · by_contra hc
      rw [hfix z (Or.inl (not_le.1 hc).le)] at hy
      exact hc hy.2.1
    · by_contra hc
      rw [hfix z (Or.inr ⟨i, (not_le.1 hc).le⟩)] at hy
      exact hc (hy.2.2 i)
  have hbot : ∀ x ∈ Icc (a - R) (a + R), g ⟨x, -v x⟩ = ⟨x, -v x⟩ := by
    intro x hx
    refine hfix _ (Or.inl ?_)
    have hsq := norm_sub_ofReal_sq ⟨x, -v x⟩ a
    have hvs : v x ^ 2 = R ^ 2 - (x - a) ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    simp only [neg_sq] at hsq
    nlinarith [norm_nonneg ((⟨x, -v x⟩ : ℂ) - a)]
  have htopfix : ∀ x, 0 < u x → (⟨x, -u x⟩ : ℂ) ∈ Fix := by
    intro x h
    obtain ⟨i, hρ, he⟩ := exists_holesArc_eq (c := c) (ρ := ρ) (x := x) h
    refine Or.inr ⟨i, ?_⟩
    have hsq := norm_sub_ofReal_sq ⟨x, -u x⟩ (c i)
    simp only [neg_sq] at hsq
    nlinarith [norm_nonneg ((⟨x, -u x⟩ : ℂ) - c i)]
  obtain ⟨f, hfc, hfs, hf0, hf1⟩ := exists_cellFamily hR (continuous_holesArc c ρ) hu0 hle hlt
    (g := g) g.continuous.continuousOn ⟨hgC, g.injective.injOn, hgC'⟩ hbot
    (fun x _ => ⟨fun h => hfix _ (htopfix x h), fun _ => by
      have e : conj (⟨x, 0⟩ : ℂ) = ⟨x, 0⟩ := by apply Complex.ext <;> simp
      have := congrArg Complex.im (hconj ⟨x, 0⟩)
      rw [e, Complex.conj_im] at this
      linarith⟩)
  have hfFix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, z ∈ Fix → f s z = z := by
    intro s hs z hz hzF
    obtain ⟨him', hn, hh⟩ := hmemC.1 hz
    obtain ⟨-, hb, ht, -⟩ := hfs s hs
    rcases hzF with h | ⟨i, h⟩
    · have hsq := norm_sub_ofReal_sq z a
      rw [le_antisymm hn h] at hsq
      have he : z = ⟨z.re, -v z.re⟩ := by
        refine Complex.ext rfl ?_
        show z.im = -√(R ^ 2 - (z.re - a) ^ 2)
        rw [show R ^ 2 - (z.re - a) ^ 2 = (-z.im) ^ 2 by linarith, Real.sqrt_sq (by linarith),
          neg_neg]
      rw [he]; exact hb _ hz.1
    · have hsq := norm_sub_ofReal_sq z (c i)
      rw [le_antisymm h (hh i)] at hsq
      have hρ : 0 ≤ ρ i := (norm_nonneg _).trans h
      have hge : -z.im ≤ u z.re := by
        by_contra hc
        have hlt' : u z.re < -z.im := not_le.1 hc
        have := (holesArc_le_iff (c := c) (ρ := ρ) (x := z.re) (hu0 _)).1 le_rfl i
        rw [max_eq_left hρ] at this
        nlinarith [hu0 z.re]
      have he : z = ⟨z.re, -u z.re⟩ :=
        Complex.ext rfl (le_antisymm hz.2.2 (show -u z.re ≤ z.im by linarith))
      rw [he]
      refine ht _ hz.1 ?_
      rw [← he]
      exact hfix z (Or.inr ⟨i, h⟩)
  -- mirror
  set G : ℝ → ℂ → ℂ := fun s z => if z ∈ C then f s z else
    if conj z ∈ C then conj (f s (conj z)) else z with hG
  have hcC : ∀ z ∈ C, conj z ∈ C → z.im = 0 := fun z h h' => by
    have a1 := (hmemC.1 h).1
    have a2 := (hmemC.1 h').1
    rw [Complex.conj_im] at a2
    linarith
  have hGlow : ∀ s, ∀ z ∈ C, G s z = f s z := fun s z h => if_pos h
  have hGup : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, conj z ∈ C → G s z = conj (f s (conj z)) := by
    intro s hs z h
    simp only [hG]
    split_ifs with h'
    · have h0 := hcC z h' h
      have e : conj z = z := Complex.ext (by simp) (by simp [h0])
      have hr := ((hfs s hs).2.2.2 z h').2 h0
      rw [e]
      exact Complex.ext (by simp) (by simp [hr])
    · rfl
  have hconjFix : ∀ z, conj z ∈ Fix ↔ z ∈ Fix := by
    intro z
    have e : ∀ r : ℝ, ‖conj z - r‖ = ‖z - r‖ := fun r => by
      rw [show conj z - (r : ℂ) = conj (z - (r : ℂ)) by simp, Complex.norm_conj]
    simp only [hFix, mem_ofPred_eq, e]
  have hGFix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Fix, G s z = z := by
    intro s hs z hz
    simp only [hG]
    split_ifs with h h'
    · exact hfFix s hs z h hz
    · rw [hfFix s hs _ h' ((hconjFix z).2 hz), Complex.conj_conj]
    · rfl
  have hcover : ∀ z, z ∈ C ∨ conj z ∈ C ∨ z ∈ Fix := by
    intro z
    by_cases hzF : z ∈ Fix
    · exact Or.inr (Or.inr hzF)
    · have hzF' : conj z ∉ Fix := fun h => hzF ((hconjFix z).1 h)
      simp only [hFix, mem_ofPred_eq, not_or, not_le, not_exists] at hzF hzF'
      rcases le_total z.im 0 with h | h
      · exact Or.inl (hmemC.2 ⟨h, hzF.1.le, fun i => (hzF.2 i).le⟩)
      · exact Or.inr (Or.inl (hmemC.2 ⟨by simpa using h, hzF'.1.le, fun i => (hzF'.2 i).le⟩))
  have hclC : IsClosed C := isClosed_band (continuous_discArc a R).neg (continuous_holesArc c ρ).neg
  have hclF : IsClosed Fix := by
    have h1 : Fix = {z : ℂ | R ≤ ‖z - (a : ℂ)‖} ∪ ⋃ i, {z : ℂ | ‖z - (c i : ℂ)‖ ≤ ρ i} := by
      ext z; simp [hFix]
    rw [h1]
    exact (isClosed_le continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const))).union
      (isClosed_iUnion_of_finite fun i =>
        isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hGc : ContinuousOn (fun q : ℝ × ℂ => G q.1 q.2) (Icc 0 1 ×ˢ univ) := by
    have hcov : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℂ) =
        (Icc (0 : ℝ) 1 ×ˢ C ∪ Icc (0 : ℝ) 1 ×ˢ (conj ⁻¹' C)) ∪ Icc (0 : ℝ) 1 ×ˢ Fix := by
      ext ⟨s, z⟩
      simp only [mem_prod, mem_univ, and_true, mem_union, mem_preimage]
      rcases hcover z with h | h | h <;> tauto
    have hcl2 : IsClosed (Icc (0 : ℝ) 1 ×ˢ (conj ⁻¹' C)) :=
      isClosed_Icc.prod (hclC.preimage Complex.continuous_conj)
    rw [hcov]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod hclC) hcl2) ?_ ((isClosed_Icc.prod hclC).union hcl2)
      (isClosed_Icc.prod hclF)
    · exact hfc.congr fun q hq => hGlow q.1 q.2 hq.2
    · refine (Complex.continuous_conj.comp_continuousOn
        (hfc.comp (f := fun q : ℝ × ℂ => (q.1, conj q.2))
          (continuousOn_fst.prodMk (Complex.continuous_conj.comp_continuousOn continuousOn_snd))
          fun q hq => ⟨hq.1, hq.2⟩)).congr fun q hq => ?_
      exact hGup q.1 hq.1 q.2 hq.2
    · exact continuousOn_snd.congr fun q hq => hGFix q.1 hq.1 q.2 hq.2
  have hGbij : ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective (G s) := by
    intro s hs
    obtain ⟨hb, -, -, hreal⟩ := hfs s hs
    have hupC : ∀ z, conj z ∈ C → G s z ∈ conj ⁻¹' C := fun z h => by
      rw [hGup s hs z h, mem_preimage, Complex.conj_conj]; exact hb.mapsTo h
    have lowup : ∀ {z w}, z ∈ C → conj w ∈ C → G s z = G s w → z = w := by
      intro z w hz hw e
      have h1 : G s z ∈ C := by rw [hGlow s z hz]; exact hb.mapsTo hz
      have h2 : conj (G s z) ∈ C := by rw [e]; exact hupC w hw
      have h0 := hcC _ h1 h2
      have hz0 : z.im = 0 := (hreal z hz).1 (by rw [← hGlow s z hz]; exact h0)
      rw [hGlow s z hz, hGup s hs w hw] at e
      have e' : conj (f s z) = f s (conj w) := by rw [e, Complex.conj_conj]
      have hfz : conj (f s z) = f s z := by
        have := (hreal z hz).2 hz0
        exact Complex.ext (by simp) (by simp [this])
      rw [hfz] at e'
      have := hb.injOn hz hw e'
      rw [this] at hz0
      exact this.trans (Complex.ext (by simp) (by
        rw [Complex.conj_im] at hz0 ⊢; linarith))
    have lowfix : ∀ {z w}, z ∈ C → w ∈ Fix → G s z = G s w → z = w := by
      intro z w hz hw e
      rw [hGlow s z hz, hGFix s hs w hw] at e
      have hwC : w ∈ C := e ▸ hb.mapsTo hz
      exact hb.injOn hz hwC (by rw [hfFix s hs w hwC hw, e])
    have upfix : ∀ {z w}, conj z ∈ C → w ∈ Fix → G s z = G s w → z = w := by
      intro z w hz hw e
      rw [hGup s hs z hz, hGFix s hs w hw] at e
      have e' : f s (conj z) = conj w := by rw [← e, Complex.conj_conj]
      have hwC : conj w ∈ C := e' ▸ hb.mapsTo hz
      exact (starRingEnd ℂ).injective
        (hb.injOn hz hwC (by rw [hfFix s hs _ hwC ((hconjFix w).2 hw), e']))
    refine ⟨fun z w e => ?_, fun y => ?_⟩
    · rcases hcover z with hz | hz | hz <;> rcases hcover w with hw | hw | hw
      · rw [hGlow s z hz, hGlow s w hw] at e; exact hb.injOn hz hw e
      · exact lowup hz hw e
      · exact lowfix hz hw e
      · exact (lowup hw hz e.symm).symm
      · rw [hGup s hs z hz, hGup s hs w hw] at e
        exact (starRingEnd ℂ).injective (hb.injOn hz hw ((starRingEnd ℂ).injective e))
      · exact upfix hz hw e
      · exact (lowfix hw hz e.symm).symm
      · exact (upfix hw hz e.symm).symm
      · rwa [hGFix s hs z hz, hGFix s hs w hw] at e
    · rcases hcover y with hy | hy | hy
      · obtain ⟨z, hz, e⟩ := hb.surjOn hy
        exact ⟨z, (hGlow s z hz).trans e⟩
      · obtain ⟨z, hz, e⟩ := hb.surjOn hy
        refine ⟨conj z, ?_⟩
        rw [hGup s hs _ (by rwa [Complex.conj_conj]), Complex.conj_conj, e, Complex.conj_conj]
      · exact ⟨y, hGFix s hs y hy⟩
  have hts : ∀ t : unitInterval, (1 - (t : ℝ)) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hGcont : Continuous fun q : unitInterval × ℂ => G (1 - (q.1 : ℝ)) q.2 :=
    hGc.comp_continuous ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd) fun q => ⟨hts q.1, mem_univ _⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨_, hGcont⟩, fun z => ?_, fun z => ?_, fun t => ?_⟩
  · show G (1 - ((0 : unitInterval) : ℝ)) z = g z
    rw [Set.Icc.coe_zero, sub_zero]
    rcases hcover z with hz | hz | hz
    · rw [hGlow 1 z hz, hf1 z hz]
    · rw [hGup 1 one z hz, hf1 _ hz, hconj, Complex.conj_conj]
    · rw [hGFix 1 one z hz, hfix z hz]
  · show G (1 - ((1 : unitInterval) : ℝ)) z = z
    rw [Set.Icc.coe_one, sub_self]
    rcases hcover z with hz | hz | hz
    · rw [hGlow 0 z hz, hf0 z hz]
    · rw [hGup 0 zero z hz, hf0 _ hz, Complex.conj_conj]
    · exact hGFix 0 zero z hz
  · obtain ⟨h, hh⟩ := exists_homeo_of_fixed (a := (a : ℂ)) (R := R)
      (hGcont.comp (continuous_const.prodMk continuous_id) : Continuous fun z => G (1 - (t : ℝ)) z)
      (hGbij _ (hts t)) fun z hz => hGFix _ (hts t) z (Or.inl hz)
    exact ⟨h, fun z => congrFun hh z,
      fun z _ hz => (congrFun hh z).trans (hGFix _ (hts t) z hz)⟩

/-- **Axial homeomorphisms of a region of the model are isotopic to the identity.** -/
theorem modelIsotopic_one_of_axial {k : ℕ} {ι : Type*} [Fintype ι] {a R : ℝ} {c ρ : ι → ℝ}
    (hin : ∀ i, |c i - a| + ρ i < R)
    (hW : ∀ z : ℂ, ‖z - a‖ < R → (∀ i, ρ i < ‖z - c i‖) → z ∈ modelRegion k) {g : ℂ ≃ₜ ℂ}
    (hconj : ∀ z, g (conj z) = conj (g z)) (him : ∀ z : ℂ, 0 < z.im → 0 < (g z).im)
    (hfix : ∀ z : ℂ, R ≤ ‖z - a‖ ∨ (∃ i, ‖z - c i‖ ≤ ρ i) → g z = z) :
    ModelIsotopic k g 1 := by
  rw [ModelIsotopic, inv_one, one_mul]
  rcases le_or_gt R 0 with hR | hR
  · have : g = 1 := Homeomorph.ext fun z => hfix z (Or.inl (hR.trans (norm_nonneg _)))
    rw [this]
    exact Homeomorph.IsotopicThrough.refl (one_mem _)
  obtain ⟨F, h0, h1, hF⟩ := exists_axialFamily hR hin hconj him hfix
  refine Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ?_⟩
  obtain ⟨h, hh, hfixed⟩ := hF t
  refine ⟨h, fun z hz => ?_, hh⟩
  have hzF : R ≤ ‖z - (a : ℂ)‖ ∨ ∃ i, ‖z - (c i : ℂ)‖ ≤ ρ i := by
    by_contra hc
    simp only [not_or, not_le, not_exists] at hc
    exact hz (hW z hc.1 hc.2)
  exact hfixed z (hfix z hzF) hzF

end BordismPresentation.GenusZero
