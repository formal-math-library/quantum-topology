import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.HigherFusion.Ribbon.RawFamily

/-!
# Blocks of curves that move

A translation and a stretching of the square that depend on the parameter move a family of curves
in the box, whose parameter may be reread on the way, to another one.  Two families in disjoint
open parts of the box make one family.

## Main definitions

* `HigherFusion.Ribbon.BlockMove`: translations and stretchings that depend on the parameter.
* `HigherFusion.Ribbon.BlockMove.family`, `HigherFusion.Ribbon.BlockMove.pushField`: a family and
  a field carried along one.

## Main results

* `HigherFusion.Ribbon.BlockMove.isRawFamily`, `HigherFusion.Ribbon.IsRawFamily.union`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

/-- A translation and a stretching of the square at each parameter. -/
structure BlockMove where
  /-- The translation. -/
  shift : ℝ → ℝ × ℝ
  /-- The factors of the stretching. -/
  scale : ℝ → ℝ × ℝ
  smooth_shift : ContDiff ℝ ∞ shift
  smooth_scale : ContDiff ℝ ∞ scale
  scale_pos : ∀ u, 0 < (scale u).1 ∧ 0 < (scale u).2

namespace BlockMove

variable (A : BlockMove) {g : ℝ → ℝ}

/-- The moved point of the square. -/
def apply (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((A.shift u).1 + (A.scale u).1 * p.1, (A.shift u).2 + (A.scale u).2 * p.2)

/-- The point of the square that is moved to `p`. -/
def back (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - (A.shift u).1) / (A.scale u).1, (p.2 - (A.shift u).2) / (A.scale u).2)

/-- The stretching of a vector. -/
def stretch (u : ℝ) (w : EuclideanThree) : EuclideanThree :=
  toBox.symm ((A.scale u).1 * (toBox w).1, (A.scale u).2 * (toBox w).2.1, height w)

/-- The point of the box that is moved to a point, with the parameter read by `g`. -/
def pre (g : ℝ → ℝ) (y : EuclideanThree × ℝ) : EuclideanThree × ℝ :=
  (toBox.symm ((A.back y.2 ((toBox y.1).1, (toBox y.1).2.1)).1,
    (A.back y.2 ((toBox y.1).1, (toBox y.1).2.1)).2, height y.1), g y.2)

/-- The moved family. -/
def family (g : ℝ → ℝ) (M : Set (EuclideanThree × ℝ)) : Set (EuclideanThree × ℝ) :=
  A.pre g ⁻¹' M

/-- A moved field, times a factor. -/
def pushField (g c : ℝ → ℝ) (f : EuclideanThree × ℝ → EuclideanThree) (y : EuclideanThree × ℝ) :
    EuclideanThree :=
  c y.2 • A.stretch y.2 (f (A.pre g y))

/-- Moving back and forth changes nothing. -/
theorem back_apply (u : ℝ) (p : ℝ × ℝ) : A.back u (A.apply u p) = p := by
  obtain ⟨h1, h2⟩ := A.scale_pos u
  simp only [back, apply, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ h1.ne', mul_div_cancel_left₀ _ h2.ne']

/-- Moving forth and back changes nothing. -/
theorem apply_back (u : ℝ) (p : ℝ × ℝ) : A.apply u (A.back u p) = p := by
  obtain ⟨h1, h2⟩ := A.scale_pos u
  simp only [back, apply, mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h2.ne', add_sub_cancel]

/-- The height is kept. -/
theorem height_pre (y : EuclideanThree × ℝ) : height (A.pre g y).1 = height y.1 := by
  rw [← toBox_snd_snd, pre, toBox.apply_symm_apply]

/-- The height of a stretched vector. -/
theorem height_stretch (u : ℝ) (w : EuclideanThree) : height (A.stretch u w) = height w := by
  rw [← toBox_snd_snd, stretch, toBox.apply_symm_apply]

/-- The map back is smooth. -/
theorem contDiff_pre (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (A.pre g) := by
  have hb : ContDiff ℝ ∞ fun y : EuclideanThree × ℝ => toBox y.1 :=
    toBox.contDiff.comp contDiff_fst
  have ha := A.smooth_shift.comp (contDiff_snd (E := EuclideanThree) (F := ℝ))
  have hs := A.smooth_scale.comp (contDiff_snd (E := EuclideanThree) (F := ℝ))
  exact (toBox.symm.contDiff.comp
    (((hb.fst.sub ha.fst).div hs.fst fun y => (A.scale_pos y.2).1.ne').prodMk
      (((hb.snd.fst.sub ha.snd).div hs.snd fun y => (A.scale_pos y.2).2.ne').prodMk
        (height.contDiff.comp contDiff_fst)))).prodMk (hg.comp contDiff_snd)

/-- Along a fixed parameter the map back is affine. -/
theorem pre_add (y : EuclideanThree × ℝ) (w : EuclideanThree) (r : ℝ) :
    A.pre g (y + r • (A.stretch y.2 w, 0)) = A.pre g y + r • (w, 0) := by
  obtain ⟨h1, h2⟩ := A.scale_pos y.2
  refine Prod.ext (toBox.injective ?_) (by simp [pre])
  simp only [pre, stretch, back, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, toBox.apply_symm_apply, smul_eq_mul, mul_zero, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [add_sub_right_comm, add_div, mul_left_comm, mul_div_cancel_left₀ _ h1.ne']
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [add_sub_right_comm, add_div, mul_left_comm, mul_div_cancel_left₀ _ h2.ne']
  · simp [← toBox_snd_snd]

/-- The derivative of the map back. -/
theorem fderiv_pre (hg : ContDiff ℝ ∞ g) (y e : EuclideanThree × ℝ) (w : EuclideanThree) :
    fderiv ℝ (A.pre g) y (A.stretch y.2 w, 0) = (w, 0) ∧
      height (fderiv ℝ (A.pre g) y e).1 = height e.1 ∧
      (fderiv ℝ (A.pre g) y e).2 = fderiv ℝ g y.2 e.2 := by
  have hd := ((A.contDiff_pre hg).differentiable (by simp) y).hasFDerivAt
  have hline : ∀ (p q : EuclideanThree × ℝ), HasDerivAt (fun r : ℝ => p + r • q) q 0 :=
    fun p q => by simpa using (hasDerivAt_id (0 : ℝ)).smul_const q |>.const_add p
  refine ⟨?_, ?_, ?_⟩
  · refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) (hline y _) (by simp)).unique ?_
    exact (hline (A.pre g y) (w, 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => A.pre_add y w r)
  · have h := (height.hasFDerivAt.comp y hd.fst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (A.height_pre (g := g) z).symm :
        (fun z : EuclideanThree × ℝ => height z.1) =ᶠ[𝓝 y] _)
    exact congrArg (fun L => L e) (h.unique (height.hasFDerivAt.comp y hasFDerivAt_fst))
  · exact congrArg (fun L => L e) (hd.snd.unique
      (((hg.differentiable (by simp) y.2).hasFDerivAt).comp y hasFDerivAt_snd))

/-- A local equation is pulled back to one, onto the same values. -/
theorem isSubmersiveOnAt (hg : ContDiff ℝ ∞ g) {M : Set (EuclideanThree × ℝ)}
    {y : EuclideanThree × ℝ}
    (h : IsSubmersiveOnAt 2 M (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).toLinearMap ⊤
      (A.pre g y)) :
    IsSubmersiveOnAt 2 (A.family g M) (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).toLinearMap ⊤
      y := by
  refine h.preimage_contDiff (A.contDiff_pre hg) rfl (fun K hK z => ?_) (fun K hK b _ => ?_)
    fun _ _ => trivial
  · obtain ⟨k, hk, hk'⟩ := hK z.2 trivial
    refine ⟨(A.stretch y.2 (z.1 - k.1), 0), k, hk, ?_⟩
    rw [(A.fderiv_pre hg y y _).1]
    exact Prod.ext (sub_add_cancel _ _).symm (hk'.symm.trans (zero_add _).symm)
  · obtain ⟨k, hk, hk'⟩ := hK (fderiv ℝ g y.2 b) trivial
    set z := fderiv ℝ (A.pre g) y (0, b)
    refine ⟨(0, b) + (A.stretch y.2 (k.1 - z.1), 0), ?_, by simp⟩
    have e : fderiv ℝ (A.pre g) y ((0, b) + (A.stretch y.2 (k.1 - z.1), 0)) = k := by
      rw [map_add, (A.fderiv_pre hg y y _).1]
      exact Prod.ext (add_sub_cancel _ _) ((add_zero _).trans
        ((A.fderiv_pre hg y (0, b) 0).2.2.trans hk'.symm))
    rwa [e]

/-- A local equation is pulled back to one, onto heights and parameters. -/
theorem isSubmersiveOnAt_levelProj (hg : ContDiff ℝ ∞ g) {M : Set (EuclideanThree × ℝ)}
    {y : EuclideanThree × ℝ}
    (h : IsSubmersiveOnAt 2 M (levelProj height).toLinearMap ⊤ (A.pre g y)) :
    IsSubmersiveOnAt 2 (A.family g M) (levelProj height).toLinearMap ⊤ y := by
  refine h.preimage_contDiff (A.contDiff_pre hg) rfl (fun K hK z => ?_) (fun K hK b _ => ?_)
    fun _ _ => trivial
  · obtain ⟨k, hk, hk'⟩ := hK (height z.1, z.2) trivial
    refine ⟨(A.stretch y.2 (z.1 - k.1), 0), k, hk, ?_⟩
    rw [(A.fderiv_pre hg y y _).1]
    exact Prod.ext (sub_add_cancel _ _).symm ((congrArg Prod.snd hk').symm.trans (zero_add _).symm)
  · obtain ⟨k, hk, hk'⟩ := hK (b.1, fderiv ℝ g y.2 b.2) trivial
    set e₀ : EuclideanThree × ℝ := (toBox.symm (0, 0, b.1), b.2)
    set z := fderiv ℝ (A.pre g) y e₀
    obtain ⟨-, hz₁, hz₂⟩ := A.fderiv_pre hg y e₀ 0
    have he₀ : height e₀.1 = b.1 := by rw [← toBox_snd_snd, toBox.apply_symm_apply]
    have hk₁ : height k.1 = b.1 := congrArg Prod.fst hk'
    refine ⟨e₀ + (A.stretch y.2 (k.1 - z.1), 0), ?_, ?_⟩
    · have e : fderiv ℝ (A.pre g) y (e₀ + (A.stretch y.2 (k.1 - z.1), 0)) = k := by
        rw [map_add, (A.fderiv_pre hg y y _).1]
        exact Prod.ext (add_sub_cancel _ _)
          ((add_zero _).trans (hz₂.trans (congrArg Prod.snd hk').symm))
      rwa [e]
    · refine Prod.ext ?_ (add_zero _)
      show height (e₀.1 + A.stretch y.2 (k.1 - z.1)) = b.1
      rw [map_add, A.height_stretch, map_sub, hz₁, he₀, hk₁, sub_self, add_zero]

variable {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree} {c : ℝ → ℝ}

/-- **A moved family is a family in the box**, where its points stay in the square. -/
theorem isRawFamily (hM : IsRawFamily M v ν) (hg : ContDiff ℝ ∞ g) (hc : Continuous c)
    (hc0 : ∀ u, c u ≠ 0)
    (hin : ∀ u p, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 →
      A.apply u p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    IsRawFamily (A.family g M) (A.pushField g c v) (A.pushField g (fun _ => 1) ν) := by
  have hstretch : Continuous fun q : ℝ × EuclideanThree => A.stretch q.1 q.2 := by
    have hs := A.smooth_scale.continuous.comp (continuous_fst (X := ℝ) (Y := EuclideanThree))
    have hb := toBox.continuous.comp (continuous_snd (X := ℝ) (Y := EuclideanThree))
    exact toBox.symm.continuous.comp (((hs.fst).mul hb.fst).prodMk
      (((hs.snd).mul hb.snd.fst).prodMk (height.continuous.comp continuous_snd)))
  have hpush : ∀ {f : EuclideanThree × ℝ → EuclideanThree} {c : ℝ → ℝ}, ContinuousOn f M →
      Continuous c → ContinuousOn (A.pushField g c f) (A.family g M) := fun hf hc =>
    (hc.comp continuous_snd).continuousOn.smul (hstretch.comp_continuousOn
      (continuous_snd.continuousOn.prodMk
        (hf.comp (A.contDiff_pre hg).continuous.continuousOn fun _ hy => hy)))
  have hzero : ∀ u w, A.stretch u w = 0 → w = 0 := fun u w h => by
    obtain ⟨h1, h2⟩ := A.scale_pos u
    have e := congrArg toBox h
    rw [stretch, toBox.apply_symm_apply, map_zero] at e
    refine toBox.injective ((Prod.ext ?_ (Prod.ext ?_ ?_)).trans (map_zero toBox).symm)
    · exact (mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left h1.ne'
    · exact (mul_eq_zero.1 (congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) e)).resolve_left h2.ne'
    · exact (toBox_snd_snd w).trans (congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) e)
  have hlin : ∀ u (r : ℝ) x z, A.stretch u (x - r • z) = A.stretch u x - r • A.stretch u z :=
    fun u r x z => toBox.injective (by
      simp only [stretch, map_sub, map_smul, toBox.apply_symm_apply, Prod.smul_mk, Prod.mk_sub_mk,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring)
  refine
    { family :=
        { lt_left := hM.family.lt_left
          lt := hM.family.lt
          lt_right := hM.family.lt_right
          mem_range := fun y hy => A.height_pre (g := g) y ▸ hM.family.mem_range _ hy
          submersion := fun y hy => A.isSubmersiveOnAt hg (hM.family.submersion _ hy)
          proper := fun c' d' p q hc' hd => ?_
          regular := fun y hy hh =>
            A.isSubmersiveOnAt_levelProj hg (hM.family.regular _ hy (by rwa [A.height_pre])) }
      inside := fun y hy => ?_
      tangent := ⟨hpush hM.tangent.1 hc, fun y hy => ?_⟩
      continuous := hpush hM.continuous continuous_const
      normal := fun y hy t h => ?_ }
  · obtain ⟨a, ha⟩ := (isCompact_Icc (a := p) (b := q)).image hg.continuous |>.bddBelow
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := p) (b := q)).image hg.continuous |>.bddAbove
    let F : (EuclideanThree × ℝ) × ℝ → EuclideanThree × ℝ := fun z =>
      (toBox.symm ((A.apply z.2 ((toBox z.1.1).1, (toBox z.1.1).2.1)).1,
        (A.apply z.2 ((toBox z.1.1).1, (toBox z.1.1).2.1)).2, height z.1.1), z.2)
    have hF : Continuous F := by
      have hb := toBox.continuous.comp
        (continuous_fst.comp (continuous_fst (X := EuclideanThree × ℝ) (Y := ℝ)))
      have ha := A.smooth_shift.continuous.comp (continuous_snd (X := EuclideanThree × ℝ) (Y := ℝ))
      have hs := A.smooth_scale.continuous.comp (continuous_snd (X := EuclideanThree × ℝ) (Y := ℝ))
      exact (toBox.symm.continuous.comp ((ha.fst.add (hs.fst.mul hb.fst)).prodMk
        ((ha.snd.add (hs.snd.mul hb.snd.fst)).prodMk
          (height.continuous.comp (continuous_fst.comp continuous_fst))))).prodMk continuous_snd
    have hK := ((hM.family.proper c' d' a b hc' hd).prod
      (isCompact_Icc (a := p) (b := q))).inter_right
      (isClosed_eq (continuous_snd.comp continuous_fst) (hg.continuous.comp continuous_snd))
    convert hK.image hF using 1
    refine Set.ext fun y => ⟨fun ⟨hy, hh, hu⟩ => ?_, ?_⟩
    · refine ⟨(A.pre g y, y.2), ⟨⟨⟨hy, ?_, ha ⟨_, hu, rfl⟩, hb ⟨_, hu, rfl⟩⟩, hu⟩, rfl⟩, ?_⟩
      · show height (A.pre g y).1 ∈ Icc c' d'
        rwa [A.height_pre]
      · refine Prod.ext (toBox.injective ?_) rfl
        simp only [F, A.height_pre]
        simp only [pre, toBox.apply_symm_apply, Prod.mk.eta, A.apply_back]
        exact Prod.ext rfl (Prod.ext rfl (toBox_snd_snd _).symm)
    · rintro ⟨⟨z, u⟩, ⟨⟨⟨hz, hh, -⟩, hu⟩, hgu⟩, rfl⟩
      have hheight : height (F (z, u)).1 = height z.1 := by
        rw [← toBox_snd_snd]; simp only [F, toBox.apply_symm_apply]
      have e : A.pre g (F (z, u)) = z := by
        refine Prod.ext (toBox.injective ?_) hgu.symm
        simp only [pre, hheight]
        simp only [F, toBox.apply_symm_apply, Prod.mk.eta, A.back_apply]
        exact Prod.ext rfl (Prod.ext rfl (toBox_snd_snd _).symm)
      exact ⟨show A.pre g (F (z, u)) ∈ M by rwa [e],
        show height (F (z, u)).1 ∈ Icc c' d' by rwa [hheight], hu⟩
  · have h := hM.inside _ hy
    have h' := hin y.2 _ (mk_mem_prod h.1 h.2)
    simp only [pre, toBox.apply_symm_apply, Prod.mk.eta, A.apply_back] at h'
    exact h'
  · obtain ⟨hv, htan⟩ := hM.tangent.2 _ hy
    refine ⟨smul_ne_zero (hc0 _) fun h => hv (hzero _ _ h), ?_⟩
    obtain ⟨-, k, G, -, hG, -, hT⟩ := hM.family.submersion _ hy
    have hGeq := hG
    obtain ⟨hGs, hsurj, U, hU, hyU, hMU⟩ := hG
    have hd : fderiv ℝ (G ∘ A.pre g) y =
        (fderiv ℝ G (A.pre g y)).comp (fderiv ℝ (A.pre g) y) :=
      fderiv_comp y (hGs.differentiable (by simp) _)
        ((A.contDiff_pre hg).differentiable (by simp) _)
    have hG' : IsLocalEquation (A.family g M) y (G ∘ A.pre g) := by
      refine ⟨hGs.comp (A.contDiff_pre hg), fun z => ?_, A.pre g ⁻¹' U,
        hU.preimage (A.contDiff_pre hg).continuous, hyU, ?_⟩
      · obtain ⟨e, he⟩ := hsurj z
        obtain ⟨q, hq, hq'⟩ := hT e.2 trivial
        refine ⟨(A.stretch y.2 (e.1 - q.1), 0), ?_⟩
        rw [hd, ContinuousLinearMap.comp_apply, (A.fderiv_pre hg y y _).1, ← he,
          show ((e.1 - q.1, 0) : EuclideanThree × ℝ) = e - q from
            Prod.ext rfl (sub_eq_zero.2 hq'.symm).symm, map_sub, hq, sub_zero]
      · ext z
        have := Set.ext_iff.mp hMU (A.pre g z)
        simpa [BlockMove.family] using this
    refine hG'.isTangent hy ?_
    rw [hd, pushField, show ((c y.2 • A.stretch y.2 (v (A.pre g y)), 0) : EuclideanThree × ℝ) =
      c y.2 • (A.stretch y.2 (v (A.pre g y)), 0) by simp, map_smul, ContinuousLinearMap.comp_apply,
      (A.fderiv_pre hg y y _).1, htan k G hGeq, smul_zero]
  · refine hM.normal _ hy (t * c y.2) (sub_eq_zero.1 (hzero y.2 _ ?_))
    rw [hlin, sub_eq_zero, mul_smul]
    simpa [pushField] using h

end BlockMove

/-- **Two families in disjoint open parts of the box are one.** -/
theorem IsRawFamily.union {M N : Set (EuclideanThree × ℝ)}
    {v ν w μ : EuclideanThree × ℝ → EuclideanThree} (hM : IsRawFamily M v ν)
    (hN : IsRawFamily N w μ) {U V : Set (EuclideanThree × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hMU : M ⊆ U) (hNV : N ⊆ V) [∀ y, Decidable (y ∈ U)] :
    IsRawFamily (M ∪ N) (fun y => if y ∈ U then v y else w y)
      (fun y => if y ∈ U then ν y else μ y) := by
  have eU : (M ∪ N) ∩ U = M ∩ U := by
    ext y
    exact ⟨fun ⟨h, hy⟩ => ⟨h.resolve_right fun h' => hd.notMem_of_mem_left hy (hNV h'), hy⟩,
      fun ⟨h, hy⟩ => ⟨.inl h, hy⟩⟩
  have eV : (M ∪ N) ∩ V = N ∩ V := by
    ext y
    exact ⟨fun ⟨h, hy⟩ => ⟨h.resolve_left fun h' => hd.notMem_of_mem_left (hMU h') hy, hy⟩,
      fun ⟨h, hy⟩ => ⟨.inr h, hy⟩⟩
  have hnot : ∀ y ∈ N, y ∉ U := fun y hy h => hd.notMem_of_mem_left h (hNV hy)
  have hcont : ∀ {f g : EuclideanThree × ℝ → EuclideanThree}, ContinuousOn f M →
      ContinuousOn g N → ContinuousOn (fun y => if y ∈ U then f y else g y) (M ∪ N) := by
    intro f g hf hg y hy
    rcases hy with hy | hy
    · exact (continuousWithinAt_inter (hU.mem_nhds (hMU hy))).1 (((hf y hy).mono
        (eU.subset.trans inter_subset_left)).congr (fun z hz => if_pos hz.2) (if_pos (hMU hy)))
    · exact (continuousWithinAt_inter (hV.mem_nhds (hNV hy))).1 (((hg y hy).mono
        (eV.subset.trans inter_subset_left)).congr
          (fun z hz => if_neg fun h => hd.notMem_of_mem_left h hz.2) (if_neg (hnot y hy)))
  refine
    { family :=
        { lt_left := hM.family.lt_left
          lt := hM.family.lt
          lt_right := hM.family.lt_right
          mem_range := fun y hy => hy.elim (hM.family.mem_range y) (hN.family.mem_range y)
          submersion := fun y hy => hy.elim
            (fun h => (hM.family.submersion y h).congr_inter hU (hMU h) eU.symm)
            (fun h => (hN.family.submersion y h).congr_inter hV (hNV h) eV.symm)
          proper := fun c' d' p q hc hd' => union_inter_distrib_right M N _ ▸
            (hM.family.proper c' d' p q hc hd').union (hN.family.proper c' d' p q hc hd')
          regular := fun y hy hh => hy.elim
            (fun h => (hM.family.regular y h hh).congr_inter hU (hMU h) eU.symm)
            (fun h => (hN.family.regular y h hh).congr_inter hV (hNV h) eV.symm) }
      inside := fun y hy => hy.elim (hM.inside y) (hN.inside y)
      tangent := ⟨hcont hM.tangent.1 hN.tangent.1, fun y hy => ?_⟩
      continuous := hcont hM.continuous hN.continuous
      normal := fun y hy t => ?_ }
  · rcases hy with hy | hy
    · simp only [if_pos (hMU hy)]
      exact ⟨(hM.tangent.2 y hy).1, fun k G hG =>
        (hM.tangent.2 y hy).2 k G (hG.congr_inter hU (hMU hy) eU)⟩
    · simp only [if_neg (hnot y hy)]
      exact ⟨(hN.tangent.2 y hy).1, fun k G hG =>
        (hN.tangent.2 y hy).2 k G (hG.congr_inter hV (hNV hy) eV)⟩
  · rcases hy with hy | hy
    · simpa only [if_pos (hMU hy)] using hM.normal y hy t
    · simpa only [if_neg (hnot y hy)] using hN.normal y hy t

end HigherFusion.Ribbon
