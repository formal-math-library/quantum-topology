/-
Tubes inside the solid tori of a tube, around parallels, and their shapes.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictureGlue
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Tubes around parallels

Around parallels of a tube at places on the real axis lie narrow tubes, squeezed along the real
axis only and running backwards, reflected, for the direction `-1`.  They keep the vector `I` of
the disc, so their shapes are shapes of the big tube with the same points, bases and framing.

## Main definitions and results

* `Lasagna.SubTube.IsSubTube`: the tubes.
* `Lasagna.SubTube.exists_subTube`: they exist, as narrow as wanted.
* `Lasagna.SubTube.hasShape_push`: shapes are pushed to shapes.
* `Lasagna.SubTube.isPlaced_push`: links made of parallels are pushed to such links.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.SubTube

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The place in the disc of the point `z` of the narrow disc about `p`, of width `ε`, reflected
for the direction `-1`. -/
def place (ε δ p : ℝ) (z : ℂ) : ℂ := ((p + δ * (ε * Real.arctan z.re) : ℝ) : ℂ) + z.im * Complex.I

/-- Its differential. -/
def placeDiff (ε δ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((δ * (ε * (1 / (1 + z.re ^ 2)))) • Complex.reCLM) +
    Complex.I • Complex.ofRealCLM.comp Complex.imCLM

theorem re_place (ε δ p : ℝ) (z : ℂ) : (place ε δ p z).re = p + δ * (ε * Real.arctan z.re) := by
  simp only [place, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

theorem im_place (ε δ p : ℝ) (z : ℂ) : (place ε δ p z).im = z.im := by
  simp only [place, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

theorem hasFDerivAt_place (ε δ p : ℝ) (z : ℂ) :
    HasFDerivAt (place ε δ p) (placeDiff ε δ z) z := by
  have h₁ : HasFDerivAt (fun w : ℂ => p + δ * (ε * Real.arctan w.re))
      ((δ * (ε * (1 / (1 + z.re ^ 2)))) • Complex.reCLM) z := by
    have := (((Complex.reCLM.hasFDerivAt (x := z)).arctan.const_mul ε).const_mul δ).const_add p
    refine this.congr_fderiv ?_
    simp only [smul_smul, Complex.reCLM_apply]
  have h₂ : HasFDerivAt (fun w : ℂ => (w.im : ℂ) * Complex.I)
      (Complex.I • Complex.ofRealCLM.comp Complex.imCLM) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).mul_const Complex.I
  exact (Complex.ofRealCLM.hasFDerivAt.comp z h₁).add h₂

/-- The places are smooth. -/
theorem contDiff_place (ε δ p : ℝ) : ContDiff ℝ ∞ (place ε δ p) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
    (contDiff_const.mul (Real.contDiff_arctan.comp Complex.reCLM.contDiff))))).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

theorem re_placeDiff (ε δ : ℝ) (z v : ℂ) :
    (placeDiff ε δ z v).re = δ * (ε * (1 / (1 + z.re ^ 2))) * v.re ∧
      (placeDiff ε δ z v).im = v.im := by
  simp only [placeDiff, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- The differential is injective. -/
theorem placeDiff_injective {ε δ : ℝ} (hε : ε ≠ 0) (hδ : δ * δ = 1) (z : ℂ) :
    Function.Injective (placeDiff ε δ z) := fun v w e => by
  have hd : δ ≠ 0 := fun h0 => by simp [h0] at hδ
  refine Complex.ext ?_ (by rw [← (re_placeDiff ε δ z v).2, ← (re_placeDiff ε δ z w).2, e])
  have := congrArg Complex.re e
  rw [(re_placeDiff ε δ z v).1, (re_placeDiff ε δ z w).1] at this
  exact mul_left_cancel₀ (mul_ne_zero hd (mul_ne_zero hε (one_div_ne_zero (by positivity)))) this

/-- The parameters of the tube about the `j`-th parallel in those of the big tube. -/
def param (ε δ p : ℝ) (q : ℝ × ℂ) : ℝ × ℂ := (δ * q.1, place ε δ p q.2)

variable {m N : ℕ}

/-- **Narrow tubes around parallels** at the places `p` of the components `c`, run in the
directions `δ`. -/
structure IsSubTube {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
    {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) N} (T' : Knot.Tube L') (ε : ℝ) (c : Fin N → Fin m)
    (δ p : Fin N → ℝ) : Prop where
  /-- They have a width. -/
  pos : 0 < ε
  /-- The directions are `1` or `-1`. -/
  dir_sq : ∀ j, δ j * δ j = 1
  /-- They are the tube near the parallels. -/
  eq : ∀ j q, T' j q = T (c j) (param ε (δ j) (p j) q)

/-- **Narrow tubes around parallels exist**, as narrow as wanted. -/
theorem exists_subTube {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (T : Knot.Tube L)
    (c : Fin N → Fin m) (δ p : Fin N → ℝ) (hδ : ∀ j, δ j * δ j = 1)
    (hsep : ∀ j j', c j = c j' → p j = p j' → j = j') {η : ℝ} (hη : 0 < η) :
    ∃ ε < η, ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N) (T' : Knot.Tube L'),
      IsSubTube T.toSphere T'.toSphere ε c δ p := by
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ j j', j ≠ j' → c j = c j' → g ≤ |p j - p j'| := by
    classical
    let S := Finset.univ.filter fun q : Fin N × Fin N => q.1 ≠ q.2 ∧ c q.1 = c q.2
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun j j' h1 h2 => absurd (Finset.mem_filter.2
        ⟨Finset.mem_univ (j, j'), h1, h2⟩) (hS ▸ Finset.notMem_empty _)⟩
    · obtain ⟨q, hq, hmin⟩ := S.exists_min_image (fun q => |p q.1 - p q.2|) hS
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 fun e => h1 (hsep _ _ h2 e)),
        fun j j' h1 h2 => hmin (j, j') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)⟩
  set ε := min (g / Real.pi) η / 2 with hεdef
  have hgπ : 0 < g / Real.pi := div_pos hg Real.pi_pos
  have hε : 0 < ε := half_pos (lt_min hgπ hη)
  have hεη : ε < η := by
    have := min_le_right (g / Real.pi) η
    linarith [lt_min hgπ hη]
  have hεg : ε * Real.pi < g := by
    have := min_le_left (g / Real.pi) η
    rw [← lt_div_iff₀ Real.pi_pos]
    linarith [lt_min hgπ hη]
  have hinj : ∀ (j j' : Fin N) (s t : ℝ) (z w : ℂ),
      T (c j) (param ε (δ j) (p j) (s, z)) = T (c j') (param ε (δ j') (p j') (t, w)) →
        j = j' ∧ z = w ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    intro j j' s t z w e
    obtain ⟨hc, hz, n, hn⟩ := T.injective e
    have er : p j + δ j * (ε * Real.arctan z.re) = p j' + δ j' * (ε * Real.arctan w.re) := by
      simpa only [re_place] using congrArg Complex.re hz
    have ei : z.im = w.im := by simpa only [im_place] using congrArg Complex.im hz
    obtain rfl : j = j' := by
      by_contra hne
      have bound : ∀ (i : Fin N) (x : ℝ), |δ i * (ε * Real.arctan x)| ≤ ε * (Real.pi / 2) :=
        fun i x => by
          have : |δ i| = 1 := by
            rcases mul_self_eq_one_iff.1 (hδ i) with h | h <;> simp [h]
          rw [abs_mul, this, one_mul, abs_mul, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
            hε.le
      have := hgap j j' hne hc
      rw [show p j - p j' = δ j' * (ε * Real.arctan w.re) - δ j * (ε * Real.arctan z.re) by
        linarith] at this
      have h1 := bound j z.re
      have h2 := bound j' w.re
      linarith [abs_sub (δ j' * (ε * Real.arctan w.re)) (δ j * (ε * Real.arctan z.re))]
    have hd : δ j ≠ 0 := fun h0 => by simpa [h0] using hδ j
    refine ⟨rfl, Complex.ext (Real.arctan_injective (mul_left_cancel₀ hε.ne'
      (mul_left_cancel₀ hd (by linarith)))) ei, ?_⟩
    rcases mul_self_eq_one_iff.1 (hδ j) with h | h <;> rw [h] at hn
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩
  let L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N :=
    { toFun := fun j t => T (c j) (δ j * t, place ε (δ j) (p j) 0)
      contMDiff' := fun j => Knot.Tube.contMDiff_comp_curve (T.contMDiff _)
        (contDiff_const.mul contDiff_id) contDiff_const
      periodic' := fun j t => by
        rcases mul_self_eq_one_iff.1 (hδ j) with h | h <;> simp only [h]
        · rw [one_mul, one_mul]
          exact T.periodic _ t _
        · have hp : Function.Periodic (fun u => T (c j) (u, place ε (-1) (p j) 0))
              (2 * Real.pi) := fun u => T.periodic _ u _
          rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]
          exact hp.sub_eq _
      mfderiv_ne_zero' := fun j t => Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _)
        ((hasDerivAt_id t).const_mul (δ j)) (hasDerivAt_const t _)
        (Or.inl fun h0 => by
          have := hδ j
          simp_all) (T.mfderiv_injective _ _)
      injective' := fun j j' s t e => ⟨(hinj j j' s t 0 0 e).1, (hinj j j' s t 0 0 e).2.2⟩ }
  have hpar : ∀ j, ContDiff ℝ ∞ (param ε (δ j) (p j)) := fun j =>
    (contDiff_const.mul contDiff_fst).prodMk ((contDiff_place _ _ _).comp contDiff_snd)
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T (c j) ∘ param ε (δ j) (p j)) := fun j =>
    (T.contMDiff_self _).comp (hpar j).contMDiff
  have hdinj : ∀ j q, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (c j) ∘ param ε (δ j) (p j)) q) := fun j q => by
    have hd : HasFDerivAt (param ε (δ j) (p j))
        ((δ j • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((placeDiff ε (δ j) q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
      (hasFDerivAt_fst.const_mul (δ j)).prodMk
        ((hasFDerivAt_place _ _ _ _).comp q hasFDerivAt_snd)
    rw [mfderiv_comp q ((T.contMDiff_self _).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, hd.hasMFDerivAt.mfderiv]
    refine (T.mfderiv_self_injective _ _).comp ?_
    intro u v huv
    have huv' : ((δ j * u.1, placeDiff ε (δ j) q.2 u.2) : ℝ × ℂ) =
        (δ j * v.1, placeDiff ε (δ j) q.2 v.2) := huv
    have hd0 : δ j ≠ 0 := fun h0 => by simpa [h0] using hδ j
    exact Prod.ext (mul_left_cancel₀ hd0 (Prod.mk.inj huv').1)
      (placeDiff_injective hε.ne' (hδ j) q.2 (Prod.mk.inj huv').2)
  let T' : Knot.Tube L' :=
    { toFun := fun j q => T (c j) (param ε (δ j) (p j) q)
      contMDiff' := fun j => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hsm j
      periodic' := fun j t w => by
        rcases mul_self_eq_one_iff.1 (hδ j) with h | h <;> simp only [param, h]
        · rw [one_mul, one_mul]
          exact T.periodic _ t _
        · have hp : Function.Periodic (fun u => T (c j) (u, place ε (-1) (p j) w))
              (2 * Real.pi) := fun u => T.periodic _ u _
          rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]
          exact hp.sub_eq _
      mfderiv_injective' := fun j q => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hdinj j q
      injective' := fun j j' s t z w e => hinj j j' s t z w e
      core' := fun j t => rfl }
  exact ⟨ε, hεη, L', T', hε, hδ, fun j q => rfl⟩

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) N} {T' : Knot.Tube L'} {ε : ℝ} {c : Fin N → Fin m}
  {δ p : Fin N → ℝ}

/-- The shape of the big tube with the points of a shape of the narrow ones. -/
def push (ε : ℝ) (c : Fin N → Fin m) (δ p : Fin N → ℝ) (S : Shape N) : Shape m :=
  (fun q => (c q.1, (q.2.1.1, place ε (δ q.1) (p q.1) q.2.1.2),
    δ q.1 • (q.2.2.1, placeDiff ε (δ q.1) q.2.1.2 q.2.2.2))) '' S

/-- Pushing commutes with unions. -/
theorem push_union (S S' : Shape N) :
    push ε c δ p (S ∪ S') = push ε c δ p S ∪ push ε c δ p S' :=
  image_union _ _ _

/-- The places of one component of different narrow discs differ. -/
theorem IsSubTube.place_injective (h : IsSubTube T T' ε c δ p) {j j' : Fin N} {z z' : ℂ}
    (hc : c j = c j') (e : place ε (δ j) (p j) z = place ε (δ j') (p j') z') :
    j = j' ∧ z = z' := by
  have e' : T' j (0, z) = T' j' (0, z') := by
    rw [h.eq, h.eq, hc]
    simp [param, e]
  exact ⟨(T'.injective e').1, (T'.injective e').2.1⟩

/-- The shell coordinates of the narrow tubes. -/
theorem IsSubTube.shellMap_eq (h : IsSubTube T T' ε c δ p) (j : Fin N) (q : ℝ × ℝ × ℂ) :
    shellMap T' j q = shellMap T (c j) (q.1, δ j * q.2.1, place ε (δ j) (p j) q.2.2) := by
  simp only [shellMap, BraidShell.chart, h.eq]
  rfl

/-- Their vectors. -/
theorem IsSubTube.shellVector_eq (h : IsSubTube T T' ε c δ p) (j : Fin N) (q : ℝ × ℂ) (t : ℝ)
    (w : ℝ × ℝ × ℂ) : shellVector T' j q t w =
      shellVector T (c j) (q.1, place ε (δ j) (p j) q.2) (δ j * t)
        (w.1, δ j * w.2.1, placeDiff ε (δ j) q.2 w.2.2) := by
  let Ψ : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun x => (x.1, δ j * x.2.1, place ε (δ j) (p j) x.2.2)
  have hΨ : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((δ j • (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).prod
        ((placeDiff ε (δ j) q.2).comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))))) (q.1, t, q.2) := by
    have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℂ => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
        (q.1, t, q.2) := hasFDerivAt_snd
    have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℂ => place ε (δ j) (p j) x.2.2) _ (q.1, t, q.2) :=
      (hasFDerivAt_place ε (δ j) (p j) q.2).comp (f := fun x : ℝ × ℝ × ℂ => x.2.2) (q.1, t, q.2)
        h2.snd
    exact hasFDerivAt_fst.prodMk ((h2.fst.const_mul (δ j)).prodMk h3)
  have hc := (((contDiff_shellMap T (c j)).differentiable (by simp)) (Ψ (q.1, t, q.2))).hasFDerivAt
  have he : shellMap T' j = shellMap T (c j) ∘ Ψ := funext (h.shellMap_eq j)
  refine Bundle.TotalSpace.ext (h.shellMap_eq j _) (heq_of_eq ?_)
  show fderiv ℝ (shellMap T' j) _ w = _
  rw [he, (hc.comp _ hΨ).fderiv]
  rfl

theorem placeDiff_I (ε δ : ℝ) (z : ℂ) : placeDiff ε δ z Complex.I = Complex.I :=
  Complex.ext (by simp [(re_placeDiff ε δ z Complex.I).1]) (re_placeDiff ε δ z Complex.I).2

/-- **Shapes of the narrow tubes are pushed to shapes of the big one.** -/
theorem hasShape_push (h : IsSubTube T T' ε c δ p) {S : Surface (𝓡 4) E4} {s : Shape N}
    (hS : S.HasShape T' s) : S.HasShape T (push ε c δ p s) := by
  have hd : ∀ j u, δ j * (δ j * u) = u := fun j u => by rw [← mul_assoc, h.dir_sq, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.carrier_eq]
    ext x
    constructor
    · rintro ⟨j, q, v, hq, t, rfl⟩
      exact ⟨_, _, _, ⟨(j, q, v), hq, rfl⟩, δ j * t, h.shellMap_eq j _⟩
    · rintro ⟨_, _, _, ⟨⟨j, q, v⟩, hq, e⟩, t, rfl⟩
      cases e
      exact ⟨j, q, v, hq, δ j * t, by rw [h.shellMap_eq, hd]⟩
  · rw [hS.frames_eq]
    ext x
    have key : ∀ (j : Fin N) (q v : ℝ × ℂ) (t a b : ℝ),
        shellVector T' j q t (a * v.1, b, a • v.2) =
          shellVector T (c j) (q.1, place ε (δ j) (p j) q.2) (δ j * t)
            ((δ j * a) * (δ j • (v.1, placeDiff ε (δ j) q.2 v.2)).1, δ j * b,
              (δ j * a) • (δ j • (v.1, placeDiff ε (δ j) q.2 v.2)).2) := fun j q v t a b => by
      rw [h.shellVector_eq, Prod.smul_mk, map_smul, smul_eq_mul, smul_smul]
      congr 2
      · linear_combination (-(a * v.1)) * h.dir_sq j
      · congr 2
        linear_combination (-a) * h.dir_sq j
    constructor
    · rintro ⟨j, q, v, hq, t, a, b, a', b', hdet, rfl⟩
      exact ⟨_, _, _, ⟨(j, q, v), hq, rfl⟩, δ j * t, δ j * a, δ j * b, δ j * a', δ j * b',
        hdet.trans_eq (by linear_combination (-(a * b' - b * a')) * h.dir_sq j),
        Prod.ext (key j q v t a b) (key j q v t a' b')⟩
    · rintro ⟨_, _, _, ⟨⟨j, q, v⟩, hq, e⟩, t, a, b, a', b', hdet, rfl⟩
      cases e
      refine ⟨j, q, v, hq, δ j * t, δ j * a, δ j * b, δ j * a', δ j * b',
        hdet.trans_eq (by linear_combination (-(a * b' - b * a')) * h.dir_sq j), ?_⟩
      rw [key, key]
      simp only [hd]
  · rw [hS.normal_eq]
    ext x
    have key : ∀ (j : Fin N) (q : ℝ × ℂ) (t : ℝ), shellVector T' j q t (0, 0, Complex.I) =
        shellVector T (c j) (q.1, place ε (δ j) (p j) q.2) (δ j * t) (0, 0, Complex.I) :=
      fun j q t => by rw [h.shellVector_eq, mul_zero, placeDiff_I]
    constructor
    · rintro ⟨j, q, v, hq, t, rfl⟩
      exact ⟨_, _, _, ⟨(j, q, v), hq, rfl⟩, δ j * t, key j q t⟩
    · rintro ⟨_, _, _, ⟨⟨j, q, v⟩, hq, e⟩, t, rfl⟩
      cases e
      exact ⟨j, q, v, hq, δ j * t, by rw [key, hd]⟩

/-- **Links made of parallels of the narrow tubes** are made of parallels of the big one. -/
theorem isPlaced_push (h : IsSubTube T T' ε c δ p) {K : SphereLink} {σ : Type}
    {cmp : σ → Fin N} {q : σ → ℂ} {dir : σ → ℝ} (hK : Shape.IsPlaced T' K cmp q dir) :
    Shape.IsPlaced T K (fun a => c (cmp a))
      (fun a => place ε (δ (cmp a)) (p (cmp a)) (q a)) fun a => δ (cmp a) * dir a := by
  have hd : ∀ j u, δ j * (δ j * u) = u := fun j u => by rw [← mul_assoc, h.dir_sq, one_mul]
  refine ⟨fun a => by rw [mul_mul_mul_comm, h.dir_sq, hK.dir_sq, one_mul], fun a b hc e => ?_,
    ?_, ?_⟩
  · obtain ⟨e₁, e₂⟩ := h.place_injective hc e
    exact hK.place_injective a b e₁ e₂
  · rw [hK.tangents_eq]
    have key : ∀ a, (fun s => T' (cmp a) (dir a * s, q a)) = fun s =>
        T (c (cmp a)) (δ (cmp a) * dir a * s, place ε (δ (cmp a)) (p (cmp a)) (q a)) := fun a =>
      funext fun s => by rw [h.eq, param, mul_assoc]
    ext v
    constructor
    · rintro ⟨a, t, r, hr, rfl⟩
      refine ⟨a, t, r, hr, ?_⟩
      rw [← key a, congrFun (key a) t]
    · rintro ⟨a, t, r, hr, rfl⟩
      refine ⟨a, t, r, hr, ?_⟩
      rw [← key a, congrFun (key a) t]
  · rw [hK.framing_eq]
    have key : ∀ a t, T'.parallelField (q a) Complex.I (cmp a) t =
        T.parallelField (place ε (δ (cmp a)) (p (cmp a)) (q a)) Complex.I (c (cmp a))
          (δ (cmp a) * t) := fun a t => by
      set j := cmp a
      have hd' : HasFDerivAt (param ε (δ j) (p j))
          ((δ j • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((placeDiff ε (δ j) (q a)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, q a) :=
        (hasFDerivAt_fst.const_mul (δ j)).prodMk
          ((hasFDerivAt_place _ _ _ _).comp (t, q a) hasFDerivAt_snd)
      have e : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (t, q a) ((0 : ℝ), Complex.I) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (c j)) (param ε (δ j) (p j) (t, q a))
            ((0 : ℝ), Complex.I) := by
        rw [show T' j = T (c j) ∘ param ε (δ j) (p j) from funext (h.eq j),
          mfderiv_comp (t, q a) ((T.contMDiff_self _).mdifferentiableAt (by simp))
          hd'.differentiableAt.mdifferentiableAt, hd'.hasMFDerivAt.mfderiv]
        show mfderiv _ _ _ _ (δ j * 0, placeDiff ε (δ j) (q a) Complex.I) = _
        rw [mul_zero, placeDiff_I]
      rw [Knot.Tube.parallelField, Knot.Tube.parallelField, tangentMap, tangentMap,
        ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact Bundle.TotalSpace.ext (h.eq j _) (heq_of_eq e)
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, _, key a t⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, δ (cmp a) * t, by rw [key, hd]⟩

/-- Motions among the narrow tubes are motions in the big one. -/
theorem isMotion_push (h : IsSubTube T T' ε c δ p) {σ : Type} {cmp : σ → Fin N} {dir : σ → ℝ}
    {P : σ → ℝ → ℂ} (hP : Shape.IsMotion cmp dir P) :
    Shape.IsMotion (fun a => c (cmp a)) (fun a => δ (cmp a) * dir a)
      fun a s => place ε (δ (cmp a)) (p (cmp a)) (P a s) := by
  refine ⟨fun a => (contDiff_place _ _ _).comp (hP.contDiff a),
    fun a => by rw [mul_mul_mul_comm, h.dir_sq, hP.dir_sq, one_mul], fun a b s hs hc e => ?_⟩
  obtain ⟨e₁, e₂⟩ := h.place_injective hc e
  exact hP.injective a b s hs e₁ e₂

/-- Their shapes are pushed to the shapes. -/
theorem push_motionShape (h : IsSubTube T T' ε c δ p) {σ : Type} {cmp : σ → Fin N} {dir : σ → ℝ}
    {P : σ → ℝ → ℂ} (hP : Shape.IsMotion cmp dir P) {r : ℝ} (hr : r < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    push ε c δ p (Shape.motionShape cmp dir P r φ) =
      Shape.motionShape (fun a => c (cmp a)) (fun a => δ (cmp a) * dir a)
        (fun a s => place ε (δ (cmp a)) (p (cmp a)) (P a s)) r φ := by
  rw [Shape.motionShape_eq hP hr hφ, Shape.motionShape_eq (isMotion_push h hP) hr hφ,
    push, image_iUnion]
  refine iUnion_congr fun a => ?_
  set j := cmp a
  have hw : ∀ ρ, deriv ((fun s => place ε (δ j) (p j) (P a s)) ∘ φ) ρ =
      placeDiff ε (δ j) (P a (φ ρ)) (deriv (P a ∘ φ) ρ) := fun ρ =>
    ((hasFDerivAt_place ε (δ j) (p j) _).comp_hasDerivAt ρ
      (((hP.contDiff a).comp hφ).differentiable (by simp) ρ).hasDerivAt).deriv
  have key : ∀ ρ r' : ℝ, δ j • (((r' * dir a) • ((1 : ℝ), deriv (P a ∘ φ) ρ)).1,
      placeDiff ε (δ j) (P a (φ ρ)) ((r' * dir a) • ((1 : ℝ), deriv (P a ∘ φ) ρ)).2) =
      (r' * (δ j * dir a)) • ((1 : ℝ), deriv ((fun s => place ε (δ j) (p j) (P a s)) ∘ φ) ρ) :=
    fun ρ r' => by
      simp only [hw, Prod.smul_mk, map_smul, smul_eq_mul, smul_smul, mul_one]
      refine Prod.ext (by dsimp only; ring) ?_
      dsimp only
      congr 1
      ring
  ext x
  constructor
  · rintro ⟨_, ⟨ρ, hρ, r', hr', rfl⟩, rfl⟩
    exact ⟨ρ, hρ, r', hr', Prod.ext rfl (Prod.ext rfl (key ρ r'))⟩
  · rintro ⟨ρ, hρ, r', hr', rfl⟩
    exact ⟨_, ⟨ρ, hρ, r', hr', rfl⟩, Prod.ext rfl (Prod.ext rfl (key ρ r'))⟩

/-- The parameter of a curve that runs backwards for the direction `-1`. -/
def orientTime (δ u : ℝ) : ℝ := (1 - δ) / 2 + δ * u

/-- Arcs are pushed to arcs, run backwards for the direction `-1`. -/
theorem push_arc (h : IsSubTube T T' ε c δ p) (j : Fin N) {M : ℝ → ℝ × ℂ}
    (hM : Differentiable ℝ M) :
    push ε c δ p (Shape.arc j M (Icc 0 1)) = Shape.arc (c j)
      (fun u => ((M (orientTime (δ j) u)).1,
        place ε (δ j) (p j) (M (orientTime (δ j) u)).2)) (Icc 0 1) := by
  set d := δ j
  have hd : d * d = 1 := h.dir_sq j
  have hinv : ∀ u, orientTime d (orientTime d u) = u := fun u => by
    simp only [orientTime]
    linear_combination (u - 1 / 2) * hd
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, orientTime d u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    rcases mul_self_eq_one_iff.1 hd with e | e <;> simp only [orientTime, e] <;>
      constructor <;> linarith [hu.1, hu.2]
  have hder : ∀ u, deriv (fun v => ((M (orientTime d v)).1,
      place ε d (p j) (M (orientTime d v)).2)) u =
      d • ((deriv M (orientTime d u)).1,
        placeDiff ε d (M (orientTime d u)).2 (deriv M (orientTime d u)).2) := fun u => by
    have ht : HasDerivAt (orientTime d) d u :=
      (((hasDerivAt_id u).const_mul d).const_add ((1 - d) / 2)).congr_deriv (mul_one d)
    have hm : HasDerivAt (M ∘ orientTime d) (d • deriv M (orientTime d u)) u :=
      (hM _).hasDerivAt.scomp u ht
    have h2 : HasDerivAt (fun v => place ε d (p j) (M (orientTime d v)).2)
        (placeDiff ε d (M (orientTime d u)).2 (d • (deriv M (orientTime d u)).2)) u :=
      (hasFDerivAt_place ε d (p j) _).comp_hasDerivAt u
        (ContinuousLinearMap.snd ℝ ℝ ℂ |>.hasFDerivAt.comp_hasDerivAt u hm)
    refine ((ContinuousLinearMap.fst ℝ ℝ ℂ |>.hasFDerivAt.comp_hasDerivAt u hm).prodMk
      h2).deriv.trans ?_
    simp only [map_smul]
    rfl
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, r, hr, rfl⟩, rfl⟩
    refine ⟨orientTime d u, hmem u hu, r, hr, ?_⟩
    rw [hder]
    simp only [hinv, Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [show ((r • (deriv M u).1, r • placeDiff ε d (M u).2 (deriv M u).2) : ℝ × ℂ) =
      r • ((deriv M u).1, placeDiff ε d (M u).2 (deriv M u).2) from rfl, smul_comm r d]
  · rintro ⟨u, hu, r, hr, rfl⟩
    refine ⟨_, ⟨orientTime d u, hmem u hu, r, hr, rfl⟩, ?_⟩
    rw [hder]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [show ((r • (deriv M (orientTime d u)).1,
        r • placeDiff ε d (M (orientTime d u)).2 (deriv M (orientTime d u)).2) : ℝ × ℂ) =
      r • ((deriv M (orientTime d u)).1,
        placeDiff ε d (M (orientTime d u)).2 (deriv M (orientTime d u)).2) from rfl, smul_comm r d]

end Lasagna.SubTube

end
