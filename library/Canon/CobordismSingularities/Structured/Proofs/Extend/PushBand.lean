import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand.Pull
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingRadial

/-!
# Pushing one coordinate of a stratum with a structure in a bundle

A stratum whose graphs have exact bands along a hyperplane of their corners stays a stratum when
the coordinate across the hyperplane is pushed.  The doubles are pulled back along the odd push:
near its segment of constancy this is a translation, as the double is a product there, and
elsewhere a smooth function of rate at least one.

## Main results

* `CobordismSingularities.Extend.isBundleStratum_pushBand`: the pushed graphs form a stratum.
-/

open CategoryTheory Bundle HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {r n j c l m p : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {I : ∀ d : Fin n, IntSimplex (K d) l} {W : ℝ} {d : ExtSimplex l → ℝ}

/-- The coordinate of a padded vector. -/
theorem extendZero_val (v : Fin r → ℝ) (i : Fin r) : extendZero r v i = v i := by
  simp [extendZero]

/-- Replacing a coordinate of a point of a space of positions. -/
theorem toInf_update (x : Total r n l) (i : Fin r) (a : ℝ) :
    Total.toInf (Function.update x.1 i a, x.2) = setPt i a x.toInf :=
  Prod.ext (extendZero_update_fin x.1 i a) rfl

/-- Scaling one coordinate of the vertical vectors. -/
def scaleCoord (i : Fin r) {a : ℝ} (ha : a ≠ 0) :
    ((Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) where
  toFun v := (Function.update v.1 i (a * v.1 i), v.2)
  invFun v := (Function.update v.1 i (v.1 i / a), v.2)
  map_add' v w := Prod.ext (funext fun q => by
    rcases eq_or_ne q i with rfl | hq <;> simp [mul_add, *]) rfl
  map_smul' b v := Prod.ext (funext fun q => by
    rcases eq_or_ne q i with rfl | hq <;> simp [mul_left_comm, *]) rfl
  left_inv v := by simp [mul_div_cancel_left₀ _ ha]
  right_inv v := by simp [mul_div_cancel₀ _ ha]

/-- The odd push takes the segment about the depth into the band. -/
theorem abs_oddPush_lt {a y e : ℝ} (hW : 0 < W) (h0 : 0 ≤ a) (h2 : a ≤ 2 * W) (he : 0 < e)
    (heW : e ≤ W) (h : |y| < a + e) : |oddPush W a y| < e := by
  have key : ∀ u, 0 ≤ u → u < a + e → |push W a u| < e := fun u hu hlt => by
    rw [abs_of_nonneg (push_nonneg _ _ _), push, pushLine_of_le hW (by linarith)]
    exact max_lt he (by linarith)
  rcases le_total 0 y with hy | hy
  · rw [oddPush_of_nonneg hW h0 (by linarith) hy]
    exact key y hy (by rwa [abs_of_nonneg hy] at h)
  · rw [oddPush_of_nonpos hW h0 (by linarith) hy, abs_neg]
    exact key _ (neg_nonneg.2 hy) (by rwa [abs_of_nonpos hy] at h)

/-- In the band the double is a union of segments along the coordinate. -/
theorem mem_update_of_band {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} {i : Fin r}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} (hsym : IsWallSymmetric σ.M c)
    (hG : IsBundleGraph σ c G) (hε : IsExactBand i ε G) (hic : (i : ℕ) < c) {x : Total r n l}
    (hx : x ∈ σ.M) (hxε : |x.1 i| < ε x.2) {a : ℝ} (ha : |a| < ε x.2) :
    (Function.update x.1 i a, x.2) ∈ σ.M := by
  obtain ⟨F, -, -, hGF⟩ := hG
  let x₀ : Total r n l := (fun q => if (q : ℕ) < c then |x.1 q| else x.1 q, x.2)
  have hx₀ : x₀ ∈ σ.M := Excision.mem_of_abs_eq hsym hx _ (fun q hq => if_neg (not_lt.2 hq))
    fun q => by split_ifs <;> simp
  have hi : x₀.1 i = |x.1 i| := if_pos hic
  let q₀ : cornerBundle σ.M c := ⟨(x₀, 0), ⟨hx₀, Submodule.zero_mem _⟩, fun q hq => by
    simp [x₀, hq]⟩
  let z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l :=
    ((x₀.toInf, (extendZero r 0, 0)), F q₀)
  have hz : z ∈ G := hGF ▸ ⟨q₀, rfl⟩
  have h0 := ((hε z (by
    show extendZero r x₀.1 i < _
    rw [extendZero_val, hi]
    exact hxε)).1 hz).2
  have hz' : ((setPt i |a| z.1.1, z.1.2), z.2) ∈ G :=
    (hε _ (by rw [setPt_apply, setPt_snd]; exact ha)).2 ⟨by simp, by simpa using h0⟩
  rw [hGF] at hz'
  obtain ⟨q, hq⟩ := hz'
  have hqx : q.1.1 = (Function.update x₀.1 i |a|, x₀.2) :=
    Total.toInf_injective ((congrArg (fun w => w.1.1) hq).trans (toInf_update x₀ i |a|).symm)
  refine Excision.mem_of_abs_eq hsym (hqx ▸ q.2.1.1 :) _ (fun b hb => ?_) fun b => ?_
  · have hne : b ≠ i := fun e => absurd (e ▸ hic) (not_lt.2 hb)
    simp [x₀, hne, not_lt.2 hb]
  · rcases eq_or_ne b i with rfl | hb
    · simp
    · simp only [x₀, Function.update_of_ne hb]
      split_ifs <;> simp

/-- The double pulled back along the odd push, with its vertical vectors over the half-space. -/
theorem exists_pushed {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} {i : Fin r}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} (hsym : IsWallSymmetric σ.M c)
    (hG : IsBundleGraph σ c G) (hσI : σ.I = I) (hd : IsPushDepth W d)
    (hεc : ContinuousOn ε (boxFamily I)) (hε0 : ∀ q ∈ boxFamily I, 0 < ε q)
    (hε : IsExactBand i ε G) (hic : (i : ℕ) < c) :
    ∃ τ : PBordSimplex r (n - j) n K l, τ.I = I ∧
      τ.M = {x | (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ σ.M} ∧
      ∀ x : Total r n l, (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ σ.M →
        0 ≤ x.1 i → ∀ v, v ∈ verticalSpace τ.M x ↔
          (Function.update v.1 i (pushRate W (d x.2.2) (x.1 i) * v.1 i), v.2) ∈
            verticalSpace σ.M (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) := by
  obtain ⟨τt, hτt, hdτ⟩ := hd.exists_smooth
  have hW := hd.pos
  have hnn : ∀ s, 0 ≤ d s := fun s => (hd.mem s).1
  let ε' : (Fin n → ℝ) × ExtSimplex l → ℝ := fun q => min (ε q) W
  have hbox : ∀ {x : Total r n l} {a : ℝ}, (Function.update x.1 i a, x.2) ∈ σ.M →
      x.2 ∈ boxFamily I := fun {x a} hx => hσI ▸ σ.subset_box (Function.update x.1 i a, x.2) hx
  have hpos : ∀ q ∈ boxFamily I, 0 < ε' q := fun q hq => lt_min (hε0 q hq) hW
  let coord : Ambient r n l →L[ℝ] ℝ := coordV r n l i
  have hds : Continuous fun x : Total r n l => d x.2.2 :=
    (hτt.continuous.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).congr fun x => (hdτ x.2.2).symm
  have hxi : Continuous fun x : Total r n l => x.1 i := (continuous_apply i).comp continuous_fst
  have hφ : Continuous fun x : Total r n l => oddPush W (d x.2.2) (x.1 i) :=
    ((continuous_push W).comp (hds.prodMk hxi)).sub
      ((continuous_push W).comp (hds.prodMk hxi.neg))
  obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box r I
  -- the function of the branch over a point beyond the depth, on either side
  let branch : ℝ → Ambient r n l → ℝ := fun s e => s * pushLine W (τt e.2.2) (s * e.1 i)
  have hbranch : ∀ s, ContDiff ℝ ∞ (branch s) := fun s => contDiff_const.mul
    ((contDiff_pushLine W).comp ((hτt.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_const.mul coord.contDiff)))
  have hbranchd : ∀ (s : ℝ) (x : Total r n l) (v : (Fin r → ℝ) × (Fin n → ℝ)),
      fderiv ℝ (branch s) x.toAmbient (v.1, v.2, 0) =
        s * s * pushRate W (d x.2.2) (s * x.1 i) * v.1 i := fun s x v => by
    refine fderiv_apply_eq_of_hasDerivAt_line (((hbranch s).differentiable (by simp)) _) ?_
    have hline : HasDerivAt (fun t : ℝ => s * (x.1 i + t * v.1 i)) (s * v.1 i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v.1 i)).const_add (x.1 i)).const_mul s
    have h := ((hasDerivAt_pushLine W (d x.2.2) _).comp (0 : ℝ) hline).const_mul s
    refine (h.congr_deriv (by rw [zero_mul, add_zero]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [branch, hdτ, Total.toAmbient]
  have hband : ∀ x : Total r n l,
      (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ σ.M →
      |x.1 i| < d x.2.2 + ε' x.2 →
      ∃ ψ : Ambient r n l → ℝ, ContDiff ℝ ∞ ψ ∧
        ψ x.toAmbient = oddPush W (d x.2.2) (x.1 i) ∧
        (∀ v : (Fin r → ℝ) × (Fin n → ℝ), fderiv ℝ ψ x.toAmbient (v.1, v.2, 0) = v.1 i) ∧
        ∀ᶠ x' in 𝓝 x,
          (Function.update x'.1 i (oddPush W (d x'.2.2) (x'.1 i)), x'.2) ∈ σ.M ↔
            (Function.update x'.1 i (ψ x'.toAmbient), x'.2) ∈ σ.M := by
    intro x hx hlt
    set a := x.1 i - oddPush W (d x.2.2) (x.1 i) with ha
    refine ⟨fun e => coord e - a, coord.contDiff.sub contDiff_const,
      by simp [coord, ha, Total.toAmbient],
      fun v => by rw [fderiv_clm_sub_const]; simp [coord], ?_⟩
    have hb := hbox hx
    have hval : |oddPush W (d x.2.2) (x.1 i)| < ε' x.2 :=
      abs_oddPush_lt hW (hnn _) (hd.mem _).2 (hpos _ hb) (min_le_right _ _) hlt
    have hU : Total.toAmbient ⁻¹' O ∈ 𝓝 x :=
      (hO.preimage Total.continuous_toAmbient).mem_nhds ((hOI x).2 hb)
    have hεc' : ContinuousAt (fun x' : Total r n l => ε' x'.2) x :=
      (((hεc.inf continuousOn_const).comp continuous_snd.continuousOn
        fun x' hx' => (hOI x').1 hx').continuousAt hU)
    filter_upwards [hU, hxi.abs.continuousAt.eventually_lt (hds.continuousAt.add hεc') hlt,
      (hxi.sub continuous_const).abs.continuousAt.eventually_lt hεc'
        (show |x.1 i - a| < ε' x.2 by rwa [ha, sub_sub_cancel])] with x' hx' h1 h2
    have h3 := abs_oddPush_lt hW (hnn x'.2.2) (hd.mem _).2 (hpos _ ((hOI x').1 hx'))
      (min_le_right _ _) h1
    constructor
    · intro hm
      simpa [coord, Total.toAmbient] using mem_update_of_band hsym hG hε hic hm
        (by simpa using h3.trans_le (min_le_left _ _)) (a := x'.1 i - a)
        (h2.trans_le (min_le_left _ _))
    · intro hm
      simpa using mem_update_of_band hsym hG hε hic hm
        (by simpa [coord, Total.toAmbient] using h2.trans_le (min_le_left _ _))
        (a := oddPush W (d x'.2.2) (x'.1 i)) (h3.trans_le (min_le_left _ _))
  have hfar : ∀ (s : ℝ) (x : Total r n l), s * s = 1 → d x.2.2 < s * x.1 i →
      branch s x.toAmbient = oddPush W (d x.2.2) (x.1 i) ∧
      ∀ᶠ x' in 𝓝 x,
        (Function.update x'.1 i (oddPush W (d x'.2.2) (x'.1 i)), x'.2) ∈ σ.M ↔
          (Function.update x'.1 i (branch s x'.toAmbient), x'.2) ∈ σ.M := by
    intro s x hs hlt
    have heq : ∀ x' : Total r n l, d x'.2.2 < s * x'.1 i →
        branch s x'.toAmbient = oddPush W (d x'.2.2) (x'.1 i) := fun x' h => by
      have h0 := hnn x'.2.2
      have h3 := hd.le_three x'.2.2
      show s * pushLine W (τt x'.2.2.1) (s * x'.1 i) = _
      rw [← hdτ, ← push_of_le h0 h.le]
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl
      · simp only [one_mul] at h ⊢
        rw [oddPush_of_nonneg hW h0 h3 (h0.trans h.le)]
      · simp only [neg_one_mul] at h ⊢
        rw [oddPush_of_nonpos hW h0 h3 (by linarith)]
    refine ⟨heq x hlt, ?_⟩
    filter_upwards [hds.continuousAt.eventually_lt (continuous_const.mul hxi).continuousAt hlt]
      with x' hx'
    rw [heq x' hx']
  have hδ : ∀ s : ℝ, s * s = 1 → ∀ x : Total r n l,
      fderiv ℝ (branch s) x.toAmbient (Pi.single i 1, 0, 0) ≠ 0 := fun s hs x => by
    have h := hbranchd s x (Pi.single i 1, 0)
    simp only [hs, one_mul, Pi.single_eq_same, mul_one] at h
    rw [h]
    exact (one_pos.trans_le (one_le_pushRate hW (hnn _) _)).ne'
  have hsides : ∀ x : Total r n l, x.2 ∈ boxFamily I → ¬|x.1 i| < d x.2.2 + ε' x.2 →
      ∃ s : ℝ, s * s = 1 ∧ d x.2.2 < s * x.1 i ∧ (0 ≤ x.1 i → s = 1) := fun x hb hlt => by
    have := hpos _ hb
    rcases le_or_gt 0 (x.1 i) with hy | hy
    · rw [abs_of_nonneg hy] at hlt
      exact ⟨1, one_mul 1, by linarith, fun _ => rfl⟩
    · rw [abs_of_neg hy] at hlt
      exact ⟨-1, by norm_num, by linarith, fun h => absurd h (not_le.2 hy)⟩
  obtain ⟨τ, hτI, hτM, hτV⟩ := exists_pBordSimplex_pull σ i
    (fun x => oddPush W (d x.2.2) (x.1 i)) hφ
    (fun x hx => by
      by_cases hlt : |x.1 i| < d x.2.2 + ε' x.2
      · obtain ⟨ψ, h1, h2, h3, h4⟩ := hband x hx hlt
        exact ⟨ψ, h1, h2, by simp [h3 (Pi.single i 1, 0)], h4⟩
      · obtain ⟨s, hs, hslt, -⟩ := hsides x (hbox hx) hlt
        exact ⟨branch s, hbranch s, (hfar s x hs hslt).1, hδ s hs x, (hfar s x hs hslt).2⟩)
    (by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
      refine isBounded_iff_forall_norm_le.2 ⟨max R (4 * W), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h := hR _ ⟨_, hx, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by linarith))).2 fun q => ?_
      have hq := (norm_le_pi_norm _ q).trans h
      rw [Real.norm_eq_abs] at hq ⊢
      dsimp only at hq
      rcases eq_or_ne q i with rfl | hne
      · rcases le_or_gt (4 * W) |x.1 q| with h4 | h4
        · have h0 := hnn x.2.2
          have h3 := hd.le_three x.2.2
          rw [Function.update_self] at hq
          refine le_trans (le_of_eq ?_) (hq.trans (le_max_left _ _))
          rcases le_total 0 (x.1 q) with hy | hy
          · rw [abs_of_nonneg hy] at h4
            rw [oddPush_of_nonneg hW h0 h3 hy, push_of_ge hW h0 (by linarith) h4]
          · rw [abs_of_nonpos hy] at h4
            rw [oddPush_of_nonpos hW h0 h3 hy, push_of_ge hW h0 (by linarith) h4, neg_neg]
        · exact h4.le.trans (le_max_right _ _)
      · rw [Function.update_of_ne hne] at hq
        exact hq.trans (le_max_left _ _))
  refine ⟨τ, hτI.trans hσI, hτM, fun x hx hy v => ?_⟩
  by_cases hlt : |x.1 i| < d x.2.2 + ε' x.2
  · obtain ⟨ψ, h1, h2, h3, h4⟩ := hband x hx hlt
    rw [hτV x hx ψ h1 h2 (by simp [h3 (Pi.single i 1, 0)]) h4 v, h3 v, pushRate_of_le hW ?_,
      one_mul]
    rw [abs_of_nonneg hy] at hlt
    have := (hd.mem x.2.2).2
    have : ε' x.2 ≤ W := min_le_right _ _
    linarith
  · obtain ⟨s, hs, hslt, hs1⟩ := hsides x (hbox hx) hlt
    rw [hτV x hx (branch s) (hbranch s) (hfar s x hs hslt).1 (hδ s hs x) (hfar s x hs hslt).2 v,
      hbranchd, hs1 hy]
    simp

/-- **The pushed graphs of a stratum form a stratum.** -/
theorem isBundleStratum_pushBand
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (hp : p < c) (hd : IsPushDepth W d)
    (hband : ∀ β, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧ IsExactBand p ε (G β)) :
    IsBundleStratum c I fun β => pushBand p W d (G β) := by
  obtain ⟨r, σ, hr, hdisj, hσ⟩ := exists_witness_ge h (p + 1)
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, (i : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
  choose ε hεc hε0 hε using hband
  have hx := fun β => exists_pushed (hσ β).2.1 (hσ β).2.2 (hσ β).1 hd (hεc β) (hε0 β) (hε β) hp
  choose τ hτI hτM hτV using hx
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨hτI β, ?_, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact (hdisj hne).preimage fun x : Total r n l =>
      ((Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) : Total r n l)
  · intro x hx q hq
    rw [hτM] at hx ⊢
    show (Function.update (Function.update x.1 q (-x.1 q)) i
      (oddPush W (d x.2.2) (Function.update x.1 q (-x.1 q) i)), x.2) ∈ (σ β).M
    have h := (hσ β).2.1 _ hx q hq
    rcases eq_or_ne q i with rfl | hne
    · simpa [oddPush_neg] using h
    · rw [Function.update_of_ne hne.symm, Function.update_comm hne]
      simpa [Function.update_of_ne hne] using h
  obtain ⟨F, hF, hlin, hG⟩ := (hσ β).2.2
  have hmem : ∀ q : cornerBundle (τ β).M c,
      (((Function.update q.1.1.1 i (oddPush W (d q.1.1.2.2) (q.1.1.1 i)), q.1.1.2),
        (Function.update q.1.2.1 i (pushRate W (d q.1.1.2.2) (q.1.1.1 i) * q.1.2.1 i),
          q.1.2.2)) : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) ∈ cornerBundle (σ β).M c :=
    fun q => by
    have hx : q.1.1 ∈ {x : Total r n l |
        (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ (σ β).M} :=
      hτM β ▸ q.2.1.1
    have hi := q.2.2 i hp
    refine ⟨⟨hx, (hτV β _ hx hi _).1 q.2.1.2⟩, fun b hb => ?_⟩
    rcases eq_or_ne b i with rfl | hne
    · simp only [Function.update_self]
      rw [oddPush_of_nonneg hd.pos (hd.mem _).1 (hd.le_three _) hi]
      exact push_nonneg _ _ _
    · simpa [Function.update_of_ne hne] using q.2.2 b hb
  let φ : cornerBundle (τ β).M c → cornerBundle (σ β).M c := fun q => ⟨_, hmem q⟩
  have hφ : Continuous φ := by
    obtain ⟨τt, hτt, hdτ⟩ := hd.exists_smooth
    have hpt : Continuous fun q : cornerBundle (τ β).M c => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hv : Continuous fun q : cornerBundle (τ β).M c => q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hy : Continuous fun q : cornerBundle (τ β).M c => q.1.1.1 i :=
      (continuous_apply i).comp (continuous_fst.comp hpt)
    have hs : Continuous fun q : cornerBundle (τ β).M c => d q.1.1.2.2 :=
      (hτt.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_snd.comp hpt)))).congr fun q => (hdτ _).symm
    have ho : Continuous fun q : cornerBundle (τ β).M c =>
        oddPush W (d q.1.1.2.2) (q.1.1.1 i) :=
      ((continuous_push W).comp (hs.prodMk hy)).sub
        ((continuous_push W).comp (hs.prodMk hy.neg))
    exact Continuous.subtype_mk ((((continuous_fst.comp hpt).update i ho).prodMk
      (continuous_snd.comp hpt)).prodMk (((continuous_fst.comp hv).update i
        (((continuous_pushRate W).comp (hs.prodMk hy)).mul
          ((continuous_apply i).comp (continuous_fst.comp hv)))).prodMk
        (continuous_snd.comp hv))) _
  refine ⟨F ∘ φ, hF.comp hφ, fun x hxτ hpos => ?_, ?_⟩
  · have hx : (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ (σ β).M := by
      rw [hτM] at hxτ
      exact hxτ
    obtain ⟨a, e, he⟩ := hlin _ hx (hmem ⟨(x, 0), ⟨hxτ, Submodule.zero_mem _⟩, hpos⟩).2
    let L : ((Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
      scaleCoord i (one_pos.trans_le (one_le_pushRate hd.pos (hd.mem x.2.2).1 (x.1 i))).ne'
    have hL : (verticalSpace (τ β).M x).map
        (L : ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) =
        verticalSpace (σ β).M (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) := by
      ext u
      rw [Submodule.mem_map_equiv, hτV β x hx (hpos i hp)]
      show L (L.symm u) ∈ _ ↔ _
      rw [L.apply_symm_apply]
    refine ⟨a, (L.ofSubmodules _ _ hL).trans e, fun q hq => ?_⟩
    rw [Function.comp_apply, he (φ q) (by simp [φ, hq])]
    refine congrArg (fun u => (⟨a, e u⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E))
      (Subtype.ext ?_)
    show _ = L q.1.2
    simp [φ, L, scaleCoord, hq]
  · show pushBand i W d (G β) = _
    have hodd : ∀ (b : Total r n l), 0 ≤ b.1 i →
        oddPush W (d b.2.2) (b.1 i) = push W (d b.toInf.2.2) (b.toInf.1 i) := fun b hb => by
      rw [show b.toInf.1 i = b.1 i from extendZero_val b.1 i]
      exact oddPush_of_nonneg hd.pos (hd.mem _).1 (hd.le_three _) hb
    rw [hG]
    ext z
    constructor
    · rintro ⟨h0, q, hq⟩
      let x : Total r n l := (Function.update q.1.1.1 i (z.1.1.1 i), q.1.1.2)
      let v : (Fin r → ℝ) × (Fin n → ℝ) := (Function.update q.1.2.1 i (z.1.2.1 i), q.1.2.2)
      have hq1 : q.1.1.toInf = setPt i (push W (d z.1.1.2.2) (z.1.1.1 i)) z.1.1 :=
        congrArg (fun w => w.1.1) hq
      have hq2 : ((extendZero r q.1.2.1, q.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) =
          (Function.update z.1.2.1 i (pushRate W (d z.1.1.2.2) (z.1.1.1 i) * z.1.2.1 i),
            z.1.2.2) :=
        congrArg (fun w => w.1.2) hq
      have hxz : x.toInf = z.1.1 := by rw [toInf_update, hq1]; simp
      have hvz : ((extendZero r v.1, v.2) : (ℕ → ℝ) × (Fin n → ℝ)) = z.1.2 := by
        refine Prod.ext ?_ (congrArg Prod.snd hq2 :)
        show extendZero r (Function.update _ _ _) = _
        rw [extendZero_update_fin, show extendZero r q.1.2.1 = _ from congrArg Prod.fst hq2]
        simp
      have hxi : 0 ≤ x.1 i := by simpa [x] using h0
      have hxq : ((Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) : Total r n l) =
          q.1.1 :=
        Total.toInf_injective (by rw [toInf_update, hodd x hxi, hxz, hq1])
      have hvq : ((Function.update v.1 i (pushRate W (d x.2.2) (x.1 i) * v.1 i), v.2) :
          (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 := by
        refine Prod.ext (extendZero_injective r ?_) rfl
        show extendZero r (Function.update v.1 i _) = extendZero r q.1.2.1
        rw [extendZero_update_fin, ← extendZero_val v.1 i, ← extendZero_val x.1 i,
          show extendZero r x.1 = z.1.1.1 from congrArg Prod.fst hxz,
          show x.2 = z.1.1.2 from congrArg Prod.snd hxz,
          show extendZero r v.1 = z.1.2.1 from congrArg Prod.fst hvz]
        exact (congrArg Prod.fst hq2).symm
      have hxM : (Function.update x.1 i (oddPush W (d x.2.2) (x.1 i)), x.2) ∈ (σ β).M :=
        hxq ▸ q.2.1.1
      refine ⟨⟨(x, v), ⟨?_, (hτV β x hxM hxi v).2 (by rw [hvq, hxq]; exact q.2.1.2)⟩,
        fun b hb => ?_⟩, ?_⟩
      · rw [hτM]
        exact hxM
      · rcases eq_or_ne b i with rfl | hne
        · exact hxi
        · simpa [x, Function.update_of_ne hne] using q.2.2 b hb
      · refine Prod.ext (Prod.ext hxz hvz) ?_
        exact (congrArg F (Subtype.ext (Prod.ext hxq hvq))).trans (congrArg Prod.snd hq)
    · rintro ⟨q, rfl⟩
      refine ⟨?_, φ q, Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl⟩
      · show 0 ≤ extendZero r q.1.1.1 i
        rw [extendZero_val]
        exact q.2.2 i hp
      · show Total.toInf (Function.update _ _ _, _) = setPt i _ q.1.1.toInf
        rw [toInf_update, hodd _ (q.2.2 i hp)]
      · show extendZero r (Function.update q.1.2.1 i _) = Function.update _ _ _
        rw [extendZero_update_fin]
        simp only [Total.toInf, extendZero_val]

end CobordismSingularities.Extend
