/-
A strip between two boundary circles of a bordered surface, off finitely many points.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.NormalSurfaces.SeifertBase.HalfDisc
import Canon.Lemmas.NormalSurfaces.SeifertBase.PointMoves
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A strip between two boundary circles

Collapse a collared boundary circle `C` to a point `∞`.  A move of the interior takes a half plane
chart at another circle to one that has `∞` above its edge, and a homeomorphism of the plane makes
a small round disc of that chart a round disc of the collapsed collar.  Outside this disc the
collapsed surface is the old one, and the chart shows a strip from the edge to `C`.

## Main results

* `Manifold3.CyclicSurgery.exists_baseStrip`
-/

open Set Topology Metric Function OnePoint
open NormalSurfaces.SeifertBase (HalfPlane exists_homeomorph_apply_eq exists_homeomorph_extend)
open Jordan (dir)
open scoped unitInterval OnePoint

noncomputable section

namespace Manifold3.CyclicSurgery

/-- The parameter of a vertical strip of width less than one. -/
def stripWidth (t : ℝ) : ℝ := t / (1 + |t|)

theorem abs_stripWidth_lt (t : ℝ) : |stripWidth t| < 1 := by
  have h : (0 : ℝ) < 1 + |t| := by positivity
  rw [stripWidth, abs_div, abs_of_pos h, div_lt_one h]
  linarith

theorem continuous_stripWidth : Continuous stripWidth :=
  continuous_id.div (continuous_const.add continuous_abs) fun t => by positivity

/-- A vertical strip of the half plane from the edge to a small circle about `i`, as a chart of
the complement of the open disc. -/
theorem exists_strip_halfPlane {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ st : Icc (-1 : ℝ) 1 × ℝ → {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖},
      IsOpenEmbedding st ∧
      (∀ q, (q.1 : ℝ) = -1 → ((st q : HalfPlane) : ℂ).im = 0) ∧
      (∀ q, (q.1 : ℝ) = 1 → ‖((st q : HalfPlane) : ℂ) - Complex.I‖ = ε) ∧
      ∀ q, -1 < (q.1 : ℝ) → (q.1 : ℝ) < 1 →
        0 < ((st q : HalfPlane) : ℂ).im ∧ ε < ‖((st q : HalfPlane) : ℂ) - Complex.I‖ := by
  let X : ℝ → ℝ := fun t => ε / 2 * stripWidth t
  let H : ℝ → ℝ := fun x => 1 - √(ε ^ 2 - x ^ 2)
  have hX : ∀ t, |X t| < ε / 2 := fun t => by
    have := abs_stripWidth_lt t
    simp only [X, abs_mul, abs_of_pos (half_pos hε)]
    nlinarith [abs_nonneg (stripWidth t)]
  have hrad : ∀ t, 0 < ε ^ 2 - X t ^ 2 := fun t => by
    nlinarith [hX t, sq_abs (X t), abs_nonneg (X t)]
  have hH : ∀ t, 0 < H (X t) ∧ H (X t) < 1 := fun t => by
    have h1 : 0 < √(ε ^ 2 - X t ^ 2) := Real.sqrt_pos.2 (hrad t)
    have h2 : √(ε ^ 2 - X t ^ 2) ≤ ε :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (X t)])).trans_eq (Real.sqrt_sq hε.le)
    constructor <;> simp only [H] <;> linarith
  let f : Icc (-1 : ℝ) 1 × ℝ → HalfPlane := fun q =>
    ⟨⟨X q.2, ((q.1 : ℝ) + 1) / 2 * H (X q.2)⟩,
      mul_nonneg (by linarith [q.1.2.1]) (hH q.2).1.le⟩
  have hdist : ∀ q, ‖(f q : ℂ) - Complex.I‖ ^ 2 = X q.2 ^ 2 + ((f q : ℂ).im - 1) ^ 2 := fun q => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [f]
    ring
  have hout : ∀ q, ε ≤ ‖(f q : ℂ) - Complex.I‖ ∧
      ((q.1 : ℝ) < 1 → ε < ‖(f q : ℂ) - Complex.I‖) ∧
      ((q.1 : ℝ) = 1 → ‖(f q : ℂ) - Complex.I‖ = ε) := by
    intro q
    have hs := Real.sq_sqrt (hrad q.2).le
    have hs0 := Real.sqrt_pos.2 (hrad q.2)
    obtain ⟨hh0, hh1⟩ := hH q.2
    have him : (f q : ℂ).im = ((q.1 : ℝ) + 1) / 2 * H (X q.2) := rfl
    have hdis := hdist q
    have hn := norm_nonneg ((f q : ℂ) - Complex.I)
    have hle : (f q : ℂ).im ≤ H (X q.2) := by
      rw [him]
      nlinarith [q.1.2.2]
    simp only [H] at hle hh1
    refine ⟨?_, fun hlt => ?_, fun he => ?_⟩
    · nlinarith
    · have : (f q : ℂ).im < 1 - √(ε ^ 2 - X q.2 ^ 2) := by
        rw [him]
        simp only [H] at hh0 ⊢
        nlinarith
      nlinarith
    · have : (f q : ℂ).im = 1 - √(ε ^ 2 - X q.2 ^ 2) := by
        rw [him, he]
        simp only [H]
        ring
      refine (sq_eq_sq₀ hn hε.le).1 ?_
      rw [hdis, this]
      nlinarith
  have hfc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    simp only [Complex.mk_eq_add_mul_I]
    have := continuous_stripWidth
    fun_prop
  let st : Icc (-1 : ℝ) 1 × ℝ → {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖} := fun q =>
    ⟨f q, (hout q).1⟩
  let back : {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖} → Icc (-1 : ℝ) 1 × ℝ := fun z =>
    (projIcc (-1) 1 (by norm_num) (2 * (z.1 : ℂ).im / H (z.1 : ℂ).re - 1),
      ((z.1 : ℂ).re / (ε / 2)) / (1 - |(z.1 : ℂ).re / (ε / 2)|))
  set R : Set {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖} :=
    {z | |((z.1 : ℂ)).re| < ε / 2 ∧ ((z.1 : ℂ)).im < 1}
  have hzc : Continuous fun z : {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖} => (z.1 : ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hR : IsOpen R :=
    (isOpen_lt (Complex.continuous_re.comp hzc).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_im.comp hzc) continuous_const)
  have hmem : ∀ q, st q ∈ R := fun q => by
    refine ⟨hX q.2, ?_⟩
    show ((q.1 : ℝ) + 1) / 2 * H (X q.2) < 1
    nlinarith [q.1.2.2, q.1.2.1, (hH q.2).1, (hH q.2).2]
  have hHR : ∀ z ∈ R, 0 < H (z.1 : ℂ).re ∧ ((z.1 : ℂ)).im ≤ H (z.1 : ℂ).re := by
    rintro ⟨⟨⟨x, y⟩, hy⟩, hz⟩ ⟨hx, hy1⟩
    simp only [mem_ofPred_eq] at hz hx hy1 hy
    have hr : 0 < ε ^ 2 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hs := Real.sq_sqrt hr.le
    have hs0 := Real.sqrt_pos.2 hr
    have hsle : √(ε ^ 2 - x ^ 2) ≤ ε :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq (Real.sqrt_sq hε.le)
    have hd : ε ^ 2 ≤ x ^ 2 + (y - 1) ^ 2 := by
      have h2 : ‖(⟨x, y⟩ : ℂ) - Complex.I‖ ^ 2 = x ^ 2 + (y - 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      rw [← h2]
      nlinarith
    constructor <;> simp only [H] <;> nlinarith
  have hleft : ∀ q, back (st q) = q := by
    intro q
    have h1 : 2 * (f q : ℂ).im / H (f q : ℂ).re - 1 = q.1 := by
      show 2 * (((q.1 : ℝ) + 1) / 2 * H (X q.2)) / H (X q.2) - 1 = q.1
      field_simp [(hH q.2).1.ne']
      ring
    refine Prod.ext ?_ ?_
    · exact (congrArg (projIcc (-1 : ℝ) 1 (by norm_num)) h1).trans (projIcc_val _ _)
    · show ((X q.2) / (ε / 2)) / (1 - |(X q.2) / (ε / 2)|) = q.2
      have h2 : X q.2 / (ε / 2) = stripWidth q.2 := by
        simp only [X]
        field_simp
      rw [h2, stripWidth, abs_div, abs_of_pos (show (0 : ℝ) < 1 + |q.2| by positivity)]
      field_simp
      ring
  have hwidth : ∀ u : ℝ, |u| < 1 → stripWidth (u / (1 - |u|)) = u := fun u hu => by
    have h1 : 0 < 1 - |u| := by linarith
    rw [stripWidth, abs_div, abs_of_pos h1]
    field_simp
    ring
  have hrange : range st = R := by
    refine Subset.antisymm (range_subset_iff.2 hmem) fun z hz => ⟨back z, ?_⟩
    obtain ⟨hH0, hle⟩ := hHR z hz
    obtain ⟨hx, -⟩ := hz
    have hu : |(z.1 : ℂ).re / (ε / 2)| < 1 := by
      rw [abs_div, abs_of_pos (half_pos hε), div_lt_one (half_pos hε)]
      exact hx
    have hXe : X (back z).2 = (z.1 : ℂ).re := by
      show ε / 2 * stripWidth _ = _
      rw [show (back z).2 = (z.1 : ℂ).re / (ε / 2) / (1 - |(z.1 : ℂ).re / (ε / 2)|) from rfl,
        hwidth _ hu, mul_div_cancel₀ _ (half_pos hε).ne']
    refine Subtype.ext (Subtype.ext (Complex.ext hXe ?_))
    show (((back z).1 : ℝ) + 1) / 2 * H (X (back z).2) = _
    rw [hXe]
    show ((projIcc (-1 : ℝ) 1 (by norm_num) _ : ℝ) + 1) / 2 * _ = _
    rw [projIcc_of_mem _ ⟨?_, ?_⟩]
    · field_simp
      ring
    · have : 0 ≤ 2 * (z.1 : ℂ).im / H (z.1 : ℂ).re := div_nonneg (by linarith [z.1.2]) hH0.le
      linarith
    · have : 2 * (z.1 : ℂ).im / H (z.1 : ℂ).re ≤ 2 := (div_le_iff₀ hH0).2 (by linarith)
      linarith
  have hbackc : ContinuousOn back R := by
    refine ContinuousOn.prodMk (continuous_projIcc.comp_continuousOn ?_) ?_
    · refine (ContinuousOn.div (by fun_prop) ?_ fun z hz => (hHR z hz).1.ne').sub continuousOn_const
      simp only [H]
      fun_prop
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
      obtain ⟨hx, -⟩ := hz
      rw [abs_div, abs_of_pos (half_pos hε)]
      have := (div_lt_one (half_pos hε)).2 hx
      linarith
  have hstc : Continuous st := hfc.subtype_mk _
  have hemb : IsEmbedding fun q => (⟨st q, hmem q⟩ : R) :=
    IsEmbedding.of_leftInverse (f := R.domRestrict back) (fun q => hleft q)
      (continuousOn_iff_continuous_domRestrict.1 hbackc) (hstc.subtype_mk _)
  exact ⟨st, ⟨IsEmbedding.subtypeVal.comp hemb, hrange ▸ hR⟩,
    fun q hq => by simp [st, f, hq], fun q hq => (hout q).2.2 hq,
    fun q h0 h1 => ⟨mul_pos (by linarith) (hH q.2).1, (hout q).2.1 h1⟩⟩

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]

/-- The closed set collapsed and the chart of the collapsed collar. -/
theorem exists_collapse_chart (k : C(Circle × I, B)) (hk : Injective k)
    (hopen : IsOpen (k '' {p | (p.2 : ℝ) < 1})) :
    ∃ c : ℂ → OnePoint ↥(k '' {p | (p.2 : ℝ) = 0})ᶜ, IsOpenEmbedding c ∧ c 0 = ∞ ∧
      ∀ z : ℂ, z ≠ 0 → ∃ t : I, (t : ℝ) = ‖z‖ / (1 + ‖z‖) ∧ ∃ h,
        c z = ((⟨k (dir z, t), h⟩ : ↥(k '' {p | (p.2 : ℝ) = 0})ᶜ) : OnePoint _) := by
  classical
  set C := k '' {p | (p.2 : ℝ) = 0} with hC
  have hcl : IsClosedEmbedding k := k.continuous.isClosedEmbedding hk
  have hpos : ∀ z : ℂ, 0 < 1 + ‖z‖ := fun z => by positivity
  let τ : ℂ → I := fun z => ⟨‖z‖ / (1 + ‖z‖), div_nonneg (norm_nonneg z) (hpos z).le,
    (div_le_one (hpos z)).2 (by linarith)⟩
  have hτ : Continuous τ := Continuous.subtype_mk
    (continuous_norm.div (continuous_const.add continuous_norm) fun z => (hpos z).ne') _
  have hτ0 : ∀ z : ℂ, z ≠ 0 → 0 < (τ z : ℝ) := fun z hz =>
    div_pos (norm_pos_iff.2 hz) (hpos z)
  have hnot : ∀ z : ℂ, z ≠ 0 → k (dir z, τ z) ∈ Cᶜ := by
    rintro z hz ⟨p, hp, he⟩
    rw [hk he] at hp
    exact (hτ0 z hz).ne' hp
  let c : ℂ → OnePoint ↥Cᶜ := fun z => if h : z = 0 then ∞ else
    ((⟨k (dir z, τ z), hnot z h⟩ : ↥Cᶜ) : OnePoint ↥Cᶜ)
  have hc0 : c 0 = ∞ := dif_pos rfl
  have hcne : ∀ (z : ℂ) (hz : z ≠ 0), c z = ((⟨k (dir z, τ z), hnot z hz⟩ : ↥Cᶜ) : OnePoint _) :=
    fun z hz => dif_neg hz
  have hτinj : ∀ {z w : ℂ}, (τ z : ℝ) = τ w → ‖z‖ = ‖w‖ := fun {z w} h => by
    simp only [τ] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    linarith
  have hpolar : ∀ q : Circle × I, 0 < (q.2 : ℝ) → (q.2 : ℝ) < 1 → ∀ z : ℂ,
      z = ((((q.2 : ℝ) / (1 - q.2) : ℝ) : ℂ) * q.1) → z ≠ 0 ∧ (dir z, τ z) = q := by
    rintro ⟨u, t⟩ ht ht1 z rfl
    have ht' : (t : ℝ) < 1 := ht1
    have hne : (1 : ℝ) - t ≠ 0 := by linarith
    have hr : 0 < (t : ℝ) / (1 - t) := div_pos ht (by linarith)
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero,
      Prod.ext (Jordan.dir_ofReal_mul hr u) (Subtype.ext ?_)⟩
    show ‖_‖ / (1 + ‖_‖) = (t : ℝ)
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    field_simp
    ring
  have hinj : Injective c := by
    intro z w h
    by_cases hz : z = 0
    · by_cases hw : w = 0
      · rw [hz, hw]
      · rw [hz, hc0, hcne w hw] at h
        exact absurd h (infty_ne_coe _)
    · by_cases hw : w = 0
      · rw [hw, hc0, hcne z hz] at h
        exact absurd h (coe_ne_infty _)
      · rw [hcne z hz, hcne w hw, coe_eq_coe] at h
        obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hk (congrArg Subtype.val h))
        rw [← Jordan.norm_mul_dir hz, ← Jordan.norm_mul_dir hw, h1, hτinj (congrArg Subtype.val h2)]
  have hpc : ContinuousOn (fun z => (dir z, τ z)) {0}ᶜ :=
    Jordan.continuousOn_dir.prodMk hτ.continuousOn
  have hcont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, hc0, (OnePoint.hasBasis_nhds_infty (X := ↥Cᶜ)).tendsto_right_iff]
      rintro K ⟨-, hK⟩
      have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
      obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
        (isCompact_singleton (x := (0 : I))) (hK'.isOpen_compl.preimage k.continuous) (by
          rintro ⟨u, t⟩ ⟨-, ht⟩ ⟨y, hy, he⟩
          exact y.2 ⟨(u, t), show (t : ℝ) = 0 by rw [show t = 0 from ht]; rfl, he.symm⟩)
      have hz0 : τ 0 = 0 := Subtype.ext (by simp [τ])
      filter_upwards [hτ.continuousAt.preimage_mem_nhds
        (hV.mem_nhds (hz0.symm ▸ hV0 rfl))] with w hw
      by_cases hw0 : w = 0
      · rw [hw0, hc0]
        exact .inr rfl
      · rw [hcne w hw0]
        exact .inl ⟨_, fun hy => hUV (mk_mem_prod (hU (mem_univ (dir w))) hw) ⟨_, hy, rfl⟩, rfl⟩
    · refine ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hz)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (OnePoint.continuous_coe.comp (Continuous.subtype_mk
        (k.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hpc))
        fun w => hnot w w.2)).congr fun w => (hcne w w.2).symm
  -- open sets of the collar below height one
  have hopenk : ∀ V : Set (Circle × I), IsOpen V → V ⊆ {p | (p.2 : ℝ) < 1} → IsOpen (k '' V) := by
    intro V hV hV1
    obtain ⟨G, hG, hGV⟩ := hcl.isInducing.isOpen_iff.1 hV
    have : k '' V = G ∩ k '' {p | (p.2 : ℝ) < 1} := by
      rw [← hGV] at hV1 ⊢
      exact Subset.antisymm (fun y ⟨p, hp, e⟩ => ⟨(e ▸ hp : y ∈ G), p, hV1 hp, e⟩)
        fun y ⟨hy, p, _, e⟩ => ⟨p, show k p ∈ G by rwa [e], e⟩
    rw [this]
    exact hG.inter hopen
  have hopen' : IsOpenMap c := by
    intro O hO
    set P : Set (Circle × I) := {q | (q.2 : ℝ) < 1 ∧ ((q.2 : ℝ) = 0 ∧ 0 ∈ O ∨ 0 < (q.2 : ℝ) ∧
      ((((q.2 : ℝ) / (1 - q.2) : ℝ) : ℂ) * q.1) ∈ O)}
    have hcoe : ∀ y : ↥Cᶜ, (y : OnePoint ↥Cᶜ) ∈ c '' O ↔ (y : B) ∈ k '' P := by
      intro y
      constructor
      · rintro ⟨z, hz, he⟩
        have hz0 : z ≠ 0 := fun h => by rw [h, hc0] at he; exact infty_ne_coe _ he
        rw [hcne z hz0, coe_eq_coe] at he
        subst he
        have h1 : (τ z : ℝ) < 1 := (div_lt_one (hpos z)).2 (by linarith)
        refine ⟨(dir z, τ z), ⟨h1, .inr ⟨hτ0 z hz0, ?_⟩⟩, rfl⟩
        convert hz using 1
        show ((((τ z : ℝ) / (1 - τ z) : ℝ) : ℂ) * dir z) = z
        conv_rhs => rw [← Jordan.norm_mul_dir hz0]
        congr 2
        have hn : (1 + ‖z‖) ≠ 0 := by positivity
        simp only [τ]
        field_simp
        ring
      · rintro ⟨q, ⟨hq1, hq⟩, he⟩
        rcases hq with ⟨hq0, -⟩ | ⟨hq0, hqO⟩
        · exact absurd ⟨q, hq0, he⟩ y.2
        obtain ⟨hz, hzq⟩ := hpolar q hq0 hq1 _ rfl
        exact ⟨_, hqO, (hcne _ hz).trans (coe_eq_coe.2 (Subtype.ext ((congrArg k hzq).trans he)))⟩
    have hP : IsOpen P := by
      set g : Circle × I → ℂ := fun q => (((q.2 : ℝ) / (1 - q.2) : ℝ) : ℂ) * q.1
      have hg : ContinuousOn g {q | (q.2 : ℝ) < 1} := by
        refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_)) (by fun_prop)
        have : (q.2 : ℝ) < 1 := hq
        linarith
      have : P = {q : Circle × I | (q.2 : ℝ) < 1} ∩ g ⁻¹' O := by
        ext q
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        · rcases h2 with ⟨h0, hO0⟩ | ⟨-, h⟩
          · show g q ∈ O
            simpa [g, h0] using hO0
          · exact h
        · rcases q.2.2.1.eq_or_lt with h0 | h0
          · exact .inl ⟨h0.symm, by simpa [g, ← h0] using (h2 : g q ∈ O)⟩
          · exact .inr ⟨h0, h2⟩
      rw [this]
      exact hg.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const) hO
    have hkP := hopenk P hP fun q hq => hq.1
    by_cases h0 : (0 : ℂ) ∈ O
    · have hinf : ∞ ∈ c '' O := ⟨0, h0, hc0⟩
      rw [OnePoint.isOpen_iff_of_mem hinf]
      have hpre : ((↑) ⁻¹' (c '' O))ᶜ = (Subtype.val ⁻¹' (k '' P)ᶜ : Set ↥Cᶜ) := by
        ext y
        exact not_congr (hcoe y)
      have hsub : (k '' P)ᶜ ⊆ Cᶜ := fun y hy ⟨q, hq, he⟩ => hy ⟨q,
        ⟨by rw [show (q.2 : ℝ) = 0 from hq]; norm_num, .inl ⟨hq, h0⟩⟩, he⟩
      rw [hpre]
      exact ⟨hkP.isClosed_compl.preimage continuous_subtype_val,
        IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hkP.isClosed_compl.isCompact
          (by rwa [Subtype.range_coe])⟩
    · have hinf : ∞ ∉ c '' O := by
        rintro ⟨z, hz, he⟩
        rw [← hc0] at he
        exact h0 (hinj he ▸ hz)
      rw [OnePoint.isOpen_iff_of_notMem hinf]
      have : ((↑) ⁻¹' (c '' O) : Set ↥Cᶜ) = Subtype.val ⁻¹' (k '' P) := Set.ext hcoe
      rw [this]
      exact hkP.preimage continuous_subtype_val
  exact ⟨c, .of_continuous_injective_isOpenMap hcont hinj hopen', hc0,
    fun z hz => ⟨τ z, rfl, _, hcne z hz⟩⟩

/-- **A strip between two boundary circles**: from the edge of a half plane chart to the bottom of
a collared circle, in the surface and off a finite set elsewhere. -/
theorem exists_baseStrip {O : Set B} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hplane : ∀ b : O, ∃ e : OpenPartialHomeomorph O ℂ, b ∈ e.source) {F : Set B} (hF : F.Finite)
    {j : HalfPlane → B} (hj : IsOpenEmbedding j) (him : ∀ z, j z ∈ O ↔ 0 < (z : ℂ).im)
    (hjF : Disjoint (range j) F) (k : C(Circle × I, B)) (hk : Injective k)
    (hopen : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (hkO : ∀ p, k p ∈ O ↔ 0 < (p.2 : ℝ))
    (hjk : ∀ z : HalfPlane, (z : ℂ).im = 0 → j z ∉ range k) (hkF : Disjoint (range k) F) :
    ∃ β : Icc (-1 : ℝ) 1 × ℝ → B, IsOpenEmbedding β ∧ (∀ q, β q ∉ F) ∧
      (∀ q, (q.1 : ℝ) = -1 → β q ∈ j '' {z | (z : ℂ).im = 0}) ∧
      (∀ q, (q.1 : ℝ) = 1 → β q ∈ k '' {p | (p.2 : ℝ) = 0}) ∧
      ∀ q, -1 < (q.1 : ℝ) → (q.1 : ℝ) < 1 → β q ∈ O := by
  classical
  set C := k '' {p | (p.2 : ℝ) = 0} with hC
  have hcl : IsClosedEmbedding k := k.continuous.isClosedEmbedding hk
  have hCcl : IsClosed C :=
    hcl.isClosedMap _ (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hOC : ∀ b ∈ O, b ∈ Cᶜ := fun b hb ⟨p, hp, he⟩ => by
    rw [← he, hkO] at hb
    exact hb.ne' hp
  have : LocallyCompactSpace ↥Cᶜ :=
    hCcl.isOpen_compl.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨c, hc, hc0, hcf⟩ := exists_collapse_chart k hk hopen
  let ι : ↥Cᶜ → OnePoint ↥Cᶜ := (↑)
  -- the value of the chart at a point of the collar
  have hck : ∀ (z : ℂ) (u : Circle) (t : I) (h : k (u, t) ∈ Cᶜ), z ≠ 0 → dir z = u →
      (t : ℝ) = ‖z‖ / (1 + ‖z‖) → c z = ι ⟨k (u, t), h⟩ := by
    rintro z _ t h hz rfl ht
    obtain ⟨t', ht', h', he⟩ := hcf z hz
    rw [he, coe_eq_coe]
    exact Subtype.ext (congrArg (fun s => k (dir z, s)) (Subtype.ext (ht'.trans ht.symm)))
  have hjC : ∀ z, j z ∈ Cᶜ := fun z hz => by
    rcases z.2.eq_or_lt with h | h
    · exact hjk z h.symm (image_subset_range _ _ hz)
    · exact hOC _ ((him z).2 h) hz
  let j₁ : HalfPlane → OnePoint ↥Cᶜ := fun z => ι ⟨j z, hjC z⟩
  have hj₁ : IsOpenEmbedding j₁ := OnePoint.isOpenEmbedding_coe.comp
    ⟨hj.isEmbedding.codRestrict _ hjC, by
      rw [show range (fun z => (⟨j z, hjC z⟩ : ↥Cᶜ)) = Subtype.val ⁻¹' range j from
        Set.ext fun y => ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
          fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩]
      exact hj.isOpen_range.preimage continuous_subtype_val⟩
  -- the surface with the point at infinity
  let ιO : O → OnePoint ↥Cᶜ := fun b => ι ⟨b, hOC b b.2⟩
  have hιO : IsOpenEmbedding ιO := OnePoint.isOpenEmbedding_coe.comp
    ⟨IsEmbedding.subtypeVal.codRestrict _ fun b => hOC b b.2, by
      rw [show range (fun b : O => (⟨b, hOC b b.2⟩ : ↥Cᶜ)) = Subtype.val ⁻¹' O from
        Set.ext fun y => ⟨fun ⟨b, hb⟩ => show (y : B) ∈ O from
          (congrArg Subtype.val hb : (b : B) = y) ▸ b.2,
          fun hy => ⟨⟨y, hy⟩, rfl⟩⟩]
      exact hO.preimage continuous_subtype_val⟩
  set O' := range ιO ∪ range c with hO'
  have hcO : ∀ z ≠ (0 : ℂ), c z ∈ range ιO := fun z hz => by
    obtain ⟨t, ht, h, he⟩ := hcf z hz
    refine ⟨⟨k (dir z, t), (hkO _).2 ?_⟩, he.symm⟩
    show 0 < (t : ℝ)
    rw [ht]
    positivity
  have hO'o : IsOpen O' := hιO.isOpen_range.union hc.isOpen_range
  have hO'c : IsPreconnected O' := IsPreconnected.union _ (hcO 1 one_ne_zero) ⟨1, rfl⟩
    (by
      have := isPreconnected_iff_preconnectedSpace.1 hconn
      exact isPreconnected_range hιO.continuous)
    (isPreconnected_range hc.continuous)
  have hmemO' : ∀ y : ↥Cᶜ, ι y ∈ O' → (y : B) ∈ O := by
    rintro y (⟨b, hb⟩ | ⟨z, hz⟩)
    · exact congrArg Subtype.val (coe_injective hb) ▸ b.2
    · have hz0 : z ≠ 0 := fun h => by rw [h, hc0] at hz; exact infty_ne_coe _ hz
      obtain ⟨b, hb⟩ := hcO z hz0
      exact congrArg Subtype.val (coe_injective (hb.trans hz)) ▸ b.2
  have hchart : ∀ y : O', ∃ e : OpenPartialHomeomorph O' ℂ, y ∈ e.source := by
    rintro ⟨y, ⟨b, rfl⟩ | ⟨z, rfl⟩⟩
    · obtain ⟨e, he⟩ := hplane b
      have : Nonempty O := ⟨b⟩
      let g : O → O' := fun b => ⟨ιO b, .inl (mem_range_self b)⟩
      have hg : IsOpenEmbedding g := IsOpenEmbedding.of_comp g hO'o.isOpenEmbedding_subtypeVal hιO
      exact ⟨(hg.toOpenPartialHomeomorph g).symm.trans e,
        ⟨⟨b, mem_univ _, rfl⟩, by simpa [g, hg.toOpenPartialHomeomorph_left_inv] using he⟩⟩
    · let g : ℂ → O' := fun w => ⟨c w, .inr (mem_range_self w)⟩
      have hg : IsOpenEmbedding g := IsOpenEmbedding.of_comp g hO'o.isOpenEmbedding_subtypeVal hc
      exact ⟨(hg.toOpenPartialHomeomorph g).symm, ⟨z, mem_univ _, rfl⟩⟩
  choose ch hch using hchart
  let : ChartedSpace ℂ O' := ⟨range ch, ch, hch, fun y => mem_range_self y⟩
  set F' := ι '' (Subtype.val ⁻¹' F) with hF'
  have hF'f : F'.Finite := (hF.preimage Subtype.val_injective.injOn).image _
  have hcF : ∀ z, c z ∉ F' := by
    rintro z ⟨y, hy, he⟩
    have hz0 : z ≠ 0 := fun h => by rw [h, hc0] at he; exact coe_ne_infty _ he
    obtain ⟨t, -, h, hct⟩ := hcf z hz0
    rw [hct, coe_eq_coe] at he
    have hy' : (y : B) ∈ F := hy
    exact disjoint_left.1 hkF ⟨_, rfl⟩ ((congrArg Subtype.val he : (y : B) = k (dir z, t)) ▸ hy')
  let p₀ : HalfPlane := ⟨Complex.I, by simp⟩
  obtain ⟨h, hhfix, hh⟩ := exists_homeomorph_apply_eq (a := j₁ p₀) (b := c 0) hO'o hO'c hF'f
    (.inl ⟨⟨j p₀, (him _).2 (by simp [p₀])⟩, rfl⟩)
    (by
      rintro ⟨y, hy, he⟩
      have hy' : (y : B) ∈ F := hy
      refine disjoint_left.1 hjF ⟨p₀, rfl⟩ ?_
      rwa [show (y : B) = j p₀ from congrArg Subtype.val (coe_injective he)] at hy')
    (.inr (mem_range_self 0)) (hcF 0)
  let j₂ : HalfPlane → OnePoint ↥Cᶜ := h ∘ j₁
  have hj₂ : IsOpenEmbedding j₂ := h.isOpenEmbedding.comp hj₁
  -- a small disc about `i`
  obtain ⟨ε, hε, hε1, hball⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ z : HalfPlane, ‖(z : ℂ) - Complex.I‖ ≤ ε → j₂ z ∈ c '' ball 0 1 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1
      ((hc.isOpenMap _ isOpen_ball).preimage hj₂.continuous) p₀ ⟨0, mem_ball_self one_pos, hh.symm⟩
    refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, fun z hz => hb ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    linarith [min_le_left (δ / 2) (1 / 2), show (p₀ : ℂ) = Complex.I from rfl]
  let pt : ℂ → HalfPlane := fun w =>
    ⟨⟨ε * w.re, max 0 (1 + ε * w.im)⟩, le_max_left _ _⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk ?_ _
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hptv : ∀ w ∈ closedBall (0 : ℂ) 1, (pt w : ℂ) - Complex.I = ε * w := fun w hw => by
    have h1 : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
    have h2 : 0 ≤ 1 + ε * w.im := by nlinarith [abs_le.1 h1]
    refine Complex.ext ?_ ?_
    · simp [pt]
    · simp [pt, max_eq_right h2]
  have hptn : ∀ w ∈ closedBall (0 : ℂ) 1, ‖(pt w : ℂ) - Complex.I‖ = ε * ‖w‖ := fun w hw => by
    rw [hptv w hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hptr : ∀ z : HalfPlane, ‖(z : ℂ) - Complex.I‖ ≤ ε →
      ∃ w ∈ closedBall (0 : ℂ) 1, pt w = z ∧ ε * ‖w‖ = ‖(z : ℂ) - Complex.I‖ := fun z hz => by
    have hw : ((z : ℂ) - Complex.I) / ε ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le,
        div_le_one hε]
      exact hz
    refine ⟨_, hw, Subtype.ext (sub_left_injective (b := Complex.I) ?_), ?_⟩
    · show (pt _ : ℂ) - Complex.I = _
      rw [hptv _ hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne')]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_div_cancel₀ _ hε.ne']
  let cp := hc.toOpenPartialHomeomorph c
  let γ : ℂ → ℂ := fun w => cp.symm (j₂ (pt w))
  have hin : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ v ∈ ball (0 : ℂ) 1, c v = j₂ (pt w) := fun w hw => by
    obtain ⟨v, hv, he⟩ := hball (pt w) ((hptn w hw).trans_le
      (mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.1 hw)))
    exact ⟨v, hv, he⟩
  have hγv : ∀ w ∈ closedBall (0 : ℂ) 1, c (γ w) = j₂ (pt w) ∧ γ w ∈ ball (0 : ℂ) 1 := fun w hw => by
    obtain ⟨v, hv, he⟩ := hin w hw
    have : γ w = v := by
      show cp.symm (j₂ (pt w)) = v
      rw [← he]
      exact hc.toOpenPartialHomeomorph_left_inv
    exact ⟨this ▸ he, this ▸ hv⟩
  have hγc : ContinuousOn γ (closedBall 0 1) := cp.continuousOn_symm.comp
    (hj₂.continuous.comp hpt).continuousOn fun w hw => by
      obtain ⟨v, -, he⟩ := hin w hw
      simpa [cp] using ⟨v, he⟩
  have hγi : InjOn γ (closedBall 0 1) := fun w hw w' hw' e => by
    have h1 := hj₂.injective ((hγv w hw).1.symm.trans ((congrArg c e).trans (hγv w' hw').1))
    have h2 := (hptv w hw).symm.trans ((congrArg (fun z : HalfPlane => (z : ℂ) - Complex.I) h1).trans
      (hptv w' hw'))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') h2
  obtain ⟨H, hHfix, hHim⟩ := Jordan.exists_homeomorph_image_ball (γ := γ) (r := 1 / 2) (R := 1)
    (by norm_num) (by norm_num) hγc hγi fun w hw => (hγv w hw).2
  have hHcl : H '' (γ '' closedBall 0 1) = closedBall 0 (1 / 2) := by
    have hcomp : IsCompact (H '' (γ '' closedBall 0 1)) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn hγc).image H.continuous
    refine Subset.antisymm ?_ ?_
    · rw [← closure_ball (0 : ℂ) one_ne_zero, ← closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0),
        ← hHim, image_image, image_image]
      exact ContinuousOn.image_closure (H.continuous.comp_continuousOn
        (by rwa [closure_ball (0 : ℂ) one_ne_zero]))
    · rw [← closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0), ← hHim]
      exact hcomp.isClosed.closure_subset_iff.2 (image_mono (image_mono ball_subset_closedBall))
  let ec : ℂ ≃ₜ range c := hc.isEmbedding.toHomeomorph
  obtain ⟨h₃, hh₃, hh₃out⟩ := exists_homeomorph_extend hc.isOpen_range
    ((isCompact_closedBall (0 : ℂ) 1).image ec.continuous) ((ec.symm.trans H).trans ec) fun y hy => by
      obtain ⟨z, rfl⟩ := ec.surjective y
      have hz : 1 ≤ ‖z‖ := le_of_lt (not_le.1 fun hle => hy ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩)
      show ec (H (ec.symm (ec z))) = ec z
      rw [ec.symm_apply_apply, hHfix z hz]
  have hh₃c : ∀ z, h₃ (c z) = c (H z) := fun z => by
    refine (hh₃ ⟨c z, mem_range_self z⟩).trans ?_
    show (ec (H (ec.symm (ec z))) : OnePoint ↥Cᶜ) = c (H z)
    rw [ec.symm_apply_apply]
    rfl
  let j₃ : HalfPlane → OnePoint ↥Cᶜ := h₃ ∘ j₂
  have hj₃ : IsOpenEmbedding j₃ := h₃.isOpenEmbedding.comp hj₂
  have hdisc : ∀ (s : Set ℝ) (z : HalfPlane), ‖(z : ℂ) - Complex.I‖ / ε ∈ s → s ⊆ Iic 1 →
      j₃ z ∈ c '' (H '' (γ '' {w | ‖w‖ ∈ s})) := by
    intro s z hz hs
    obtain ⟨w, hw, rfl, hwn⟩ := hptr z ((div_le_one hε).1 (hs hz))
    refine ⟨H (γ w), ⟨γ w, ⟨w, ?_, rfl⟩, rfl⟩, ?_⟩
    · show ‖w‖ ∈ s
      rwa [← hwn, mul_div_cancel_left₀ _ hε.ne'] at hz
    · show _ = h₃ (j₂ (pt w))
      rw [← (hγv w hw).1, hh₃c]
  have hinside : ∀ z : HalfPlane, ‖(z : ℂ) - Complex.I‖ < ε → j₃ z ∈ c '' ball 0 (1 / 2) := by
    intro z hz
    rw [← hHim]
    have := hdisc (Iio 1) z ((div_lt_one hε).2 hz) Iio_subset_Iic_self
    rwa [show {w : ℂ | ‖w‖ ∈ Iio (1 : ℝ)} = ball 0 1 by ext; simp] at this
  have houtside : ∀ z : HalfPlane, ε ≤ ‖(z : ℂ) - Complex.I‖ → j₃ z ∉ c '' ball 0 (1 / 2) := by
    intro z hz hz'
    rw [← hHim] at hz'
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩ := hz'
    have hw' : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw
    have hzw : z = pt w := hj₃.injective (he.symm.trans ((hh₃c _).symm.trans
      (congrArg h₃ (hγv w hw').1)))
    rw [hzw, hptn w hw'] at hz
    nlinarith [mem_ball_zero_iff.1 hw]
  have houtside' : ∀ z : HalfPlane, ε < ‖(z : ℂ) - Complex.I‖ →
      j₃ z ∉ c '' closedBall 0 (1 / 2) := by
    intro z hz hz'
    rw [← hHcl] at hz'
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩ := hz'
    have hzw : z = pt w := hj₃.injective (he.symm.trans ((hh₃c _).symm.trans
      (congrArg h₃ (hγv w hw).1)))
    rw [hzw, hptn w hw] at hz
    nlinarith [mem_closedBall_zero_iff.1 hw]
  -- the collapse undone outside the disc
  set C₁ := k '' {p | (p.2 : ℝ) ≤ 1 / 2} with hC₁
  have : Nonempty (Circle × I) := ⟨(1, 0)⟩
  let kinv : B → Circle × I := invFun k
  have hkinv : ∀ p, kinv (k p) = p := leftInverse_invFun hk
  let rad : Circle × I → ℂ := fun p => (((1 / 2 + (p.2 : ℝ) : ℝ)) : ℂ) * p.1
  have hradn : ∀ p, ‖rad p‖ = 1 / 2 + (p.2 : ℝ) := fun p => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [p.2.2.1])]
  let e : B → OnePoint ↥Cᶜ := fun b => if hb : b ∈ C₁ then c (rad (kinv b)) else
    ι ⟨b, fun ⟨p, hp, hpb⟩ => hb ⟨p, by rw [mem_ofPred_eq, show (p.2 : ℝ) = 0 from hp]; norm_num, hpb⟩⟩
  have he₁ : ∀ p : Circle × I, (p.2 : ℝ) ≤ 1 / 2 → e (k p) = c (rad p) := fun p hp => by
    refine (dif_pos (mem_image_of_mem k hp : k p ∈ C₁)).trans ?_
    rw [hkinv]
  have he₂ : ∀ b : ↥Cᶜ, (∀ p : Circle × I, (p.2 : ℝ) < 1 / 2 → k p ≠ b) → e b = ι b := by
    intro b hb
    by_cases h1 : (b : B) ∈ C₁
    · obtain ⟨p, hp, hpb⟩ := h1
      have hp' : (p.2 : ℝ) = 1 / 2 := le_antisymm hp (le_of_not_gt fun hlt => hb p hlt hpb)
      rw [← hpb, he₁ p hp]
      have hr : rad p = (p.1 : ℂ) := by simp [rad, hp']; norm_num
      have hd : dir (rad p) = p.1 := by
        have := Jordan.dir_ofReal_mul one_pos p.1
        rw [Complex.ofReal_one, one_mul] at this
        rw [hr, this]
      rw [hck (rad p) p.1 p.2 (hpb ▸ b.2) (by rw [hr]; exact Circle.coe_ne_zero _) hd
        (by rw [hradn, hp']; norm_num)]
      exact congrArg ι (Subtype.ext hpb)
    · simp only [e, dif_neg h1]
  have hecont : Continuous e := by
    rw [← continuousOn_univ, ← union_compl_self (k '' {p | (p.2 : ℝ) < 1 / 2})]
    refine (ContinuousOn.union_of_isClosed (s := C₁) (t := (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ)
      ?_ ?_ ?_ ?_).mono (union_subset_union_left _ (image_mono fun p (hp : (p.2 : ℝ) < 1 / 2) => hp.le))
    · refine ContinuousOn.congr (f := fun b => c (rad (kinv b))) ?_ fun b hb => by
        simp only [e, dif_pos hb]
      refine hc.continuous.comp_continuousOn ((by fun_prop : Continuous rad).comp_continuousOn ?_)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (fun b : C₁ => kinv b) = fun b : C₁ =>
          hcl.isEmbedding.toHomeomorph.symm ⟨b, image_subset_range _ _ b.2⟩ := funext fun b => by
        obtain ⟨p, -, hpb⟩ := b.2
        rw [show (⟨(b : B), image_subset_range _ _ b.2⟩ : range k) =
          hcl.isEmbedding.toHomeomorph p from Subtype.ext hpb.symm, Homeomorph.symm_apply_apply,
          ← hpb, hkinv]
      show Continuous fun b : C₁ => kinv b
      rw [this]
      exact hcl.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hmem : ∀ b ∈ (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ, b ∈ Cᶜ := fun b hb ⟨p, hp, hpb⟩ =>
        hb ⟨p, by rw [mem_ofPred_eq, show (p.2 : ℝ) = 0 from hp]; norm_num, hpb⟩
      refine (OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk
        fun b : ↥(k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ => hmem b b.2)).congr fun b => ?_
      exact (he₂ ⟨b, hmem b b.2⟩ fun p hp hpb => b.2 ⟨p, hp, hpb⟩).symm
    · exact hcl.isClosedMap _
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    · refine (IsOpen.isClosed_compl ?_)
      obtain ⟨G, hG, hGV⟩ := hcl.isInducing.isOpen_iff.1
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
          IsOpen {p : Circle × I | (p.2 : ℝ) < 1 / 2})
      have : k '' {p | (p.2 : ℝ) < 1 / 2} = G ∩ k '' {p | (p.2 : ℝ) < 1} := by
        refine Subset.antisymm ?_ ?_
        · rintro y ⟨p, hp, rfl⟩
          exact ⟨hGV.symm.subset hp, p,
            show (p.2 : ℝ) < 1 from lt_trans hp (by norm_num), rfl⟩
        · rintro y ⟨hy, p, -, rfl⟩
          exact ⟨p, hGV.subset hy, rfl⟩
      rw [this]
      exact hG.inter hopen
  -- the values of `e` are those outside the disc
  have hfar : ∀ (b : ↥Cᶜ), (b : B) ∉ C₁ → ∀ z, c z = ι b → 1 < ‖z‖ := by
    intro b hb z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, hc0] at hz; exact infty_ne_coe _ hz
    obtain ⟨t, ht, h, hct⟩ := hcf z hz0
    rw [hct, coe_eq_coe] at hz
    by_contra hle
    refine hb ⟨(dir z, t), ?_, congrArg Subtype.val hz⟩
    show (t : ℝ) ≤ 1 / 2
    rw [ht, div_le_iff₀ (by positivity)]
    linarith [not_lt.1 hle]
  have hout₁ : ∀ b ∉ C₁, b ∈ Cᶜ := fun b hb ⟨p, hp, hpb⟩ =>
    hb ⟨p, by rw [mem_ofPred_eq, show (p.2 : ℝ) = 0 from hp]; norm_num, hpb⟩
  have he₂' : ∀ (b : B) (hb : b ∉ C₁), e b = ι ⟨b, hout₁ b hb⟩ := fun b hb => dif_neg hb
  have hcirc : ∀ p : Circle × I, rad p ≠ 0 ∧ dir (rad p) = p.1 := fun p =>
    ⟨fun h => by linarith [hradn p, p.2.2.1, norm_eq_zero.2 h],
      Jordan.dir_ofReal_mul (by linarith [p.2.2.1]) p.1⟩
  have heinj : Injective e := by
    intro a b hab
    by_cases ha : a ∈ C₁ <;> by_cases hb : b ∈ C₁
    · obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      rw [he₁ p hp, he₁ q hq] at hab
      have h1 := hc.injective hab
      refine congrArg k (Prod.ext ?_ (Subtype.ext ?_))
      · rw [← (hcirc p).2, ← (hcirc q).2, h1]
      · linarith [hradn p, hradn q, congrArg norm h1]
    · obtain ⟨p, hp, rfl⟩ := ha
      rw [he₁ p hp, he₂' b hb] at hab
      have := hfar _ hb _ hab
      linarith [hradn p, show (p.2 : ℝ) ≤ 1 / 2 from hp]
    · obtain ⟨q, hq, rfl⟩ := hb
      rw [he₁ q hq, he₂' a ha] at hab
      have := hfar _ ha _ hab.symm
      linarith [hradn q, show (q.2 : ℝ) ≤ 1 / 2 from hq]
    · rw [he₂' a ha, he₂' b hb] at hab
      exact congrArg Subtype.val (coe_injective hab)
  have herange : range e = (c '' ball 0 (1 / 2))ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨b, rfl⟩ ⟨z, hz, hzb⟩
      by_cases hb : b ∈ C₁
      · obtain ⟨p, hp, rfl⟩ := hb
        rw [he₁ p hp] at hzb
        have := congrArg norm (hc.injective hzb)
        linarith [hradn p, p.2.2.1, mem_ball_zero_iff.1 hz]
      · rw [he₂' b hb] at hzb
        linarith [hfar _ hb z hzb, mem_ball_zero_iff.1 hz]
    · by_cases hy' : y ∈ range c
      · obtain ⟨z, rfl⟩ := hy'
        have hz : 1 / 2 ≤ ‖z‖ := le_of_not_gt fun hlt => hy ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
        have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
        by_cases h1 : ‖z‖ ≤ 1
        · refine ⟨k (dir z, ⟨‖z‖ - 1 / 2, by linarith, by linarith⟩), ?_⟩
          rw [he₁ _ (show ‖z‖ - 1 / 2 ≤ 1 / 2 by linarith)]
          refine congrArg c ?_
          show (((1 / 2 + (‖z‖ - 1 / 2) : ℝ)) : ℂ) * dir z = z
          rw [add_sub_cancel, Jordan.norm_mul_dir hz0]
        · obtain ⟨t, ht, h, hct⟩ := hcf z hz0
          refine ⟨k (dir z, t), (he₂ ⟨_, h⟩ fun p hp hpb => h1 ?_).trans hct.symm⟩
          rw [hk hpb] at hp
          simp only at hp
          rw [ht, div_lt_iff₀ (by positivity)] at hp
          linarith
      · induction y using OnePoint.rec with
        | infty => exact absurd ⟨0, hc0⟩ hy'
        | coe b =>
          refine ⟨b, he₂ b fun p hp hpb => hy' ?_⟩
          have hp0 : 0 < (p.2 : ℝ) := p.2.2.1.lt_of_ne fun h => b.2 ⟨p, h.symm, hpb⟩
          have hr : 0 < (p.2 : ℝ) / (1 - p.2) := div_pos hp0 (by linarith)
          refine ⟨(((p.2 : ℝ) / (1 - p.2) : ℝ) : ℂ) * p.1, (hck _ p.1 p.2 (hpb ▸ b.2)
            (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))
            (Jordan.dir_ofReal_mul hr _) ?_).trans (congrArg ι (Subtype.ext hpb))⟩
          rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
          have : (1 : ℝ) - p.2 ≠ 0 := by linarith
          field_simp
          ring
  let E : B ≃ₜ ↥(c '' ball (0 : ℂ) (1 / 2))ᶜ :=
    Continuous.homeoOfEquivCompactToT2
      (f := (Equiv.ofInjective e heinj).trans (Equiv.setCongr herange)) (hecont.subtype_mk _)
  have hEv : ∀ b, (E b : OnePoint ↥Cᶜ) = e b := fun b => rfl
  obtain ⟨st, hst, hst0, hst1, hstm⟩ := exists_strip_halfPlane hε hε1
  have hpre : {z : HalfPlane | ε ≤ ‖(z : ℂ) - Complex.I‖} = j₃ ⁻¹' (c '' ball (0 : ℂ) (1 / 2))ᶜ :=
    Set.ext fun z => ⟨houtside z, fun hz => le_of_not_gt fun hlt => hz (hinside z hlt)⟩
  let g := ((c '' ball (0 : ℂ) (1 / 2))ᶜ.restrictPreimage j₃) ∘ Homeomorph.setCongr hpre
  let β : Icc (-1 : ℝ) 1 × ℝ → B := E.symm ∘ g ∘ st
  have hg : IsOpenEmbedding g :=
    (hj₃.restrictPreimage _).comp (Homeomorph.setCongr hpre).isOpenEmbedding
  have hβe : ∀ q, e (β q) = j₃ (st q) := fun q => by
    rw [← hEv, show E (β q) = g (st q) from E.apply_symm_apply _]
    rfl
  have hfixed : ∀ y, y ∉ O' → h₃ y = y := fun y hy =>
    hh₃out fun hyc => hy (.inr hyc)
  have hpresO : ∀ y ∈ O', h y ∈ O' ∧ h₃ y ∈ O' := fun y hy =>
    ⟨by_contra fun hn => hn ((h.injective (hhfix (.inl hn)) : h y = y).symm ▸ hy),
      by_contra fun hn => hn ((h₃.injective (hfixed _ hn) : h₃ y = y).symm ▸ hy)⟩
  refine ⟨β, E.symm.isOpenEmbedding.comp (hg.comp hst), fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q h0 h1 => ?_⟩
  · have hC₁' : β q ∉ C₁ := fun hb => disjoint_left.1 hkF (image_subset_range _ _ hb) hq
    have hF'q : e (β q) ∈ F' := by
      rw [he₂' _ hC₁']
      exact ⟨_, hq, rfl⟩
    rw [hβe] at hF'q
    have h3 : h₃ (j₃ (st q)) = j₃ (st q) := hh₃out fun ⟨v, hv⟩ => hcF v (hv ▸ hF'q)
    have h2 : j₂ (st q) = j₃ (st q) := (h₃.injective h3).symm
    have h1 : h (j₂ (st q)) = j₂ (st q) := hhfix (.inr (h2 ▸ hF'q))
    have hj₁F : j₁ (st q) ∈ F' := by
      rw [← show j₂ (st q) = j₁ (st q) from h.injective h1, h2]
      exact hF'q
    obtain ⟨y, hy, hye⟩ := hj₁F
    have hy' : (y : B) ∈ F := hy
    exact disjoint_left.1 hjF ⟨_, rfl⟩
      ((congrArg Subtype.val (coe_injective hye) : (y : B) = j (st q)) ▸ hy')
  · refine ⟨(st q : HalfPlane), hst0 q hq, heinj ?_⟩
    have hnO : j₁ (st q : HalfPlane) ∉ O' := fun hm =>
      ((him _).1 (hmemO' _ hm)).ne' (hst0 q hq)
    have hnk : j (st q : HalfPlane) ∉ C₁ := fun hm =>
      hjk _ (hst0 q hq) (image_subset_range _ _ hm)
    rw [he₂' _ hnk, hβe]
    show _ = h₃ (h (j₁ (st q)))
    rw [show h (j₁ (st q)) = j₁ (st q) from hhfix (.inl hnO), hfixed _ hnO]
  · have h1 := hdisc {1} (st q) (by rw [mem_singleton_iff, hst1 q hq, div_self hε.ne']) (by simp)
    obtain ⟨v, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hvj⟩ := h1
    have hv1 : ‖H (γ w)‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 (hHcl.subset
      ⟨_, ⟨w, mem_closedBall_zero_iff.2 (le_of_eq hw), rfl⟩, rfl⟩)
    have hv2 : 1 / 2 ≤ ‖H (γ w)‖ := le_of_not_gt fun hlt => houtside _ (st q).2
      ⟨_, mem_ball_zero_iff.2 hlt, hvj⟩
    have hv0 : H (γ w) ≠ 0 := fun h => by rw [h, norm_zero] at hv2; linarith
    refine ⟨(dir (H (γ w)), 0), rfl, heinj ?_⟩
    rw [he₁ _ (by norm_num), hβe, ← hvj]
    refine congrArg c ?_
    show ((((1 / 2 : ℝ) + ((0 : I) : ℝ) : ℝ)) : ℂ) * dir (H (γ w)) = H (γ w)
    conv_rhs => rw [← Jordan.norm_mul_dir hv0, le_antisymm hv1 hv2]
    simp
  · obtain ⟨him', hout'⟩ := hstm q h0 h1
    by_contra hb
    have hm : j₃ (st q) ∈ O' := (hpresO _ (hpresO _ (.inl ⟨⟨_, (him _).2 him'⟩, rfl⟩)).1).2
    rw [← hβe] at hm
    by_cases hC₁' : β q ∈ C₁
    · obtain ⟨p, hp, hpb⟩ := hC₁'
      have hp0 : (p.2 : ℝ) = 0 :=
        le_antisymm (le_of_not_gt fun hlt => hb (hpb ▸ (hkO p).2 hlt)) p.2.2.1
      refine houtside' _ hout' ⟨rad p, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [hradn, hp0, add_zero]
      · rw [← he₁ p hp, hpb, hβe]
    · rw [he₂' _ hC₁'] at hm
      exact hb (hmemO' _ hm)

end Manifold3.CyclicSurgery
