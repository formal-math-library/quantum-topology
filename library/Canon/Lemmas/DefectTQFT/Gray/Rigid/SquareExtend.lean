import Canon.Lemmas.DefectTQFT.Gray.CubeBoundary
import Canon.Lemmas.DefectTQFT.Gray.Rigid.LineTrack

/-!
# Homeomorphisms of the square as homeomorphisms of the plane

An inverse pair of piecewise affine maps of the square which fix the boundary extends by the
identity. An inverse pair which keeps each edge is first corrected: a product with the square
along the middle coordinate undoes the two horizontal edges, bands around the two vertical lines
the other two.

## Main definitions and results

* `DefectTQFT.squareClamp`, `DefectTQFT.exists_squareExtend`.
* `DefectTQFT.exists_edgeCorrection`.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- The nearest point of the unit square. -/
def squareClamp (p : ℝ × ℝ) : ℝ × ℝ := (max 0 (min 1 p.1), max 0 (min 1 p.2))

theorem squareClamp_mem (p : ℝ × ℝ) : squareClamp p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

theorem squareClamp_of_mem {p : ℝ × ℝ} (h : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    squareClamp p = p :=
  Prod.ext (by simp [squareClamp, h.1.1, h.1.2]) (by simp [squareClamp, h.2.1, h.2.2])

theorem isPiecewiseAffine_squareClamp : IsPiecewiseAffine squareClamp :=
  ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.fst)).prodMk
    ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.snd))

/-- A map piecewise affine on the square composed with the clamp is piecewise affine. -/
theorem isPiecewiseAffine_comp_squareClamp {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F) :
    IsPiecewiseAffine fun p => F (squareClamp p) := by
  have h := hF.comp (isPiecewiseAffine_squareClamp.piecewiseAffineOn univ)
    fun p _ => squareClamp_mem p
  obtain ⟨A, hA⟩ := h.exists_finset
  exact ⟨continuousOn_univ.1 h.continuousOn, A, fun p => hA p trivial⟩

/-- Inverse maps of the square that fix its boundary extend to the plane by the identity. -/
theorem exists_squareExtend {F F' : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F)
    (hF' : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F')
    (hm : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hm' : MapsTo F' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F' (F p) = p)
    (h₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (F' p) = p)
    (hfix : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → F p = p) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine g ∧ IsPiecewiseAffine g.symm ∧
      EqOn g F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let ext : (ℝ × ℝ → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun G p => G (squareClamp p) + (p - squareClamp p)
  have hfix' : ∀ p ∈ Q, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → F' p = p := fun p hp h => by
    conv_lhs => rw [← hfix p hp h]
    exact h₁ p hp
  have off : ∀ {G : ℝ × ℝ → ℝ × ℝ}, (∀ p ∈ Q, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → G p = p) →
      ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → ext G p = p := fun {G} hG p hp => by
    simp only [ext]
    rw [hG _ (squareClamp_mem p) ?_, add_sub_cancel]
    refine hp.imp (fun h h' => h ?_) fun h h' => h ?_ <;>
      simp only [squareClamp, mem_Ioo, lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff] at h' <;>
      grind
  have on : ∀ {G : ℝ × ℝ → ℝ × ℝ}, EqOn (ext G) G Q := fun {G} p hp => by
    simp [ext, squareClamp_of_mem hp]
  have inv : ∀ {G G' : ℝ × ℝ → ℝ × ℝ}, MapsTo G Q Q → (∀ p ∈ Q, G' (G p) = p) →
      (∀ p ∈ Q, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → G p = p) →
      (∀ p ∈ Q, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → G' p = p) → ∀ p, ext G' (ext G p) = p :=
    fun {G G'} hG h hf hf' p => by
      by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1
      · have hQ : p ∈ Q := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
        rw [on hQ, on (hG hQ), h p hQ]
      · rw [off hf p (not_and_or.1 hp), off hf' p (not_and_or.1 hp)]
  have pa : ∀ {G}, IsPiecewiseAffineOn Q G → IsPiecewiseAffine (ext G) := fun hG =>
    (isPiecewiseAffine_comp_squareClamp hG).add
      (IsPiecewiseAffine.id.sub isPiecewiseAffine_squareClamp)
  exact ⟨{ toFun := ext F
           invFun := ext F'
           left_inv := inv hm h₁ hfix hfix'
           right_inv := inv hm' h₂ hfix' hfix
           continuous_toFun := (pa hF).continuous
           continuous_invFun := (pa hF').continuous },
    pa hF, pa hF', on, off hfix⟩

/-- A continuous injective map of the unit interval that fixes its ends, continued by the identity
outside, is increasing and onto. -/
theorem strictMono_extend_of_injOn {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hi : InjOn u (Icc 0 1)) (h0 : u 0 = 0) (h1 : u 1 = 1) :
    StrictMono (fun x => u (max 0 (min 1 x)) + (x - max 0 (min 1 x))) ∧
      ∀ x, x ∉ Ioo (0 : ℝ) 1 → u (max 0 (min 1 x)) + (x - max 0 (min 1 x)) = x := by
  have hm : StrictMonoOn u (Icc 0 1) :=
    hu.strictMonoOn_of_injOn_Icc zero_le_one (h0.le.trans (zero_le_one.trans h1.ge)) hi
  refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
  · have hcl : ∀ z : ℝ, max 0 (min 1 z) ∈ Icc (0 : ℝ) 1 := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hc : max 0 (min 1 x) ≤ max 0 (min 1 y) := max_le_max le_rfl (min_le_min le_rfl hxy.le)
    rcases eq_or_lt_of_le hc with h | h
    · simp only [h]
      linarith
    · have := hm (hcl x) (hcl y) h
      have h3 : x - max 0 (min 1 x) ≤ y - max 0 (min 1 y) := by grind
      simp only
      linarith
  · rcases not_and_or.1 hx with h | h
    · simp [not_lt.1 h, h0]
    · simp [not_lt.1 h, h1]

/-- An inverse pair of maps of the square that keep each edge: a product along the middle
coordinate and two bands undo it on the boundary. -/
theorem exists_edgeCorrection {F F' : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F)
    (hF' : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F')
    (hm : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hm' : MapsTo F' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F' (F p) = p)
    (h₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (F' p) = p)
    (hy : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : ℝ, v = 0 ∨ v = 1 →
      (p.1 = v → (F p).1 = v) ∧ (p.2 = v → (F p).2 = v))
    {C : Finset ℝ} (hC : ↑C ⊆ Ioo (0 : ℝ) 1)
    (hlev : ∀ c ∈ C, ∀ v : ℝ, v = 0 ∨ v = 1 → (F (c, v)).1 = c) :
    ∃ (P g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (band : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)),
      (∀ p, (P p).2 = p.2) ∧ (∀ c ∈ C, ∀ y, P (c, y) = (c, y)) ∧
      (∀ e, StrictMono fun x => (P (x, e)).1) ∧
      IsPiecewiseAffine g ∧ IsPiecewiseAffine g.symm ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p) ∧
      IsLineTrack band (↑C ∪ {0, 1}) (-1) 2 T ∧ (∀ p, (band p).1 = p.1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, band (g (P p)) = F p := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have pF := isPiecewiseAffine_comp_squareClamp hF
  have inj : InjOn F Q := fun p hp q hq e => by rw [← h₁ p hp, e, h₁ q hq]
  -- the two horizontal edges
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have clmem : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let α : ℝ → ℝ → ℝ := fun v x => (F (cl x, v)).1 + (x - cl x)
  let β : ℝ → ℝ → ℝ := fun v y => (F (v, cl y)).2 + (y - cl y)
  have e01 : ∀ v : ℝ, v = 0 ∨ v = 1 → v ∈ Icc (0 : ℝ) 1 := by
    rintro v (rfl | rfl) <;> simp
  have pcl : IsPiecewiseAffine cl :=
    (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.id)
  have hα : ∀ v : ℝ, v = 0 ∨ v = 1 → IsPiecewiseAffine (α v) ∧ StrictMono (α v) ∧
      ∀ x, x ∉ Ioo (0 : ℝ) 1 → α v x = x := fun v hv => by
    obtain ⟨hmono, hout⟩ := strictMono_extend_of_injOn (u := fun x => (F (x, v)).1)
      (continuous_fst.comp_continuousOn (hF.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, e01 v hv⟩))
      (fun x hx y hy' e => congrArg Prod.fst (inj (show (x, v) ∈ Q from ⟨hx, e01 v hv⟩)
        (show (y, v) ∈ Q from ⟨hy', e01 v hv⟩) (Prod.ext e
          (((hy _ ⟨hx, e01 v hv⟩ v hv).2 rfl).trans ((hy _ ⟨hy', e01 v hv⟩ v hv).2 rfl).symm))))
      ((hy (0, v) ⟨e01 0 (.inl rfl), e01 v hv⟩ 0 (.inl rfl)).1 rfl)
      ((hy (1, v) ⟨e01 1 (.inr rfl), e01 v hv⟩ 1 (.inr rfl)).1 rfl)
    have h := pF.comp (pcl.prodMk (IsPiecewiseAffine.const v))
    have e : (fun x => F (squareClamp (cl x, v))) = fun x => F (cl x, v) :=
      funext fun x => by rw [squareClamp_of_mem ⟨clmem x, e01 v hv⟩]
    rw [e] at h
    exact ⟨(IsPiecewiseAffine.fst.comp h).add (IsPiecewiseAffine.id.sub pcl), hmono, hout⟩
  have hβ : ∀ v : ℝ, v = 0 ∨ v = 1 → IsPiecewiseAffine (β v) ∧ StrictMono (β v) ∧
      ∀ y, y ∉ Ioo (0 : ℝ) 1 → β v y = y := fun v hv => by
    obtain ⟨hmono, hout⟩ := strictMono_extend_of_injOn (u := fun y => (F (v, y)).2)
      (continuous_snd.comp_continuousOn (hF.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨e01 v hv, hx⟩))
      (fun x hx y hy' e => congrArg Prod.snd (inj (show (v, x) ∈ Q from ⟨e01 v hv, hx⟩)
        (show (v, y) ∈ Q from ⟨e01 v hv, hy'⟩) (Prod.ext
          (((hy _ ⟨e01 v hv, hx⟩ v hv).1 rfl).trans ((hy _ ⟨e01 v hv, hy'⟩ v hv).1 rfl).symm) e)))
      ((hy (v, 0) ⟨e01 v hv, e01 0 (.inl rfl)⟩ 0 (.inl rfl)).2 rfl)
      ((hy (v, 1) ⟨e01 v hv, e01 1 (.inr rfl)⟩ 1 (.inr rfl)).2 rfl)
    have h := pF.comp ((IsPiecewiseAffine.const v).prodMk pcl)
    have e : (fun y => F (squareClamp (v, cl y))) = fun y => F (v, cl y) :=
      funext fun x => by rw [squareClamp_of_mem ⟨e01 v hv, clmem x⟩]
    rw [e] at h
    exact ⟨(IsPiecewiseAffine.snd.comp h).add (IsPiecewiseAffine.id.sub pcl), hmono, hout⟩
  obtain ⟨hα₀, hα₀m, hα₀o⟩ := hα 0 (.inl rfl)
  obtain ⟨hα₁, hα₁m, hα₁o⟩ := hα 1 (.inr rfl)
  have hclof : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → cl x = x := fun hx => by simp [cl, hx.1, hx.2]
  let fP : ℝ × ℝ → ℝ := fun z => blend 1 z.2 (α 0 z.1) (α 1 z.1)
  have pP : IsPiecewiseAffine fP := IsPiecewiseAffine.blend 1 IsPiecewiseAffine.snd
    (hα₀.comp IsPiecewiseAffine.fst) (hα₁.comp IsPiecewiseAffine.fst)
  have mP : ∀ e, StrictMono fun s => fP (s, e) := fun e => blend_strictMono 1 e hα₀m hα₁m
  have oP : ∀ x e, x ∉ Ioo (0 : ℝ) 1 → fP (x, e) = x := fun x e hx => by
    simp only [fP, hα₀o x hx, hα₁o x hx, blend_self]
  have sP : ∀ e, Function.Surjective fun s => fP (s, e) := fun e =>
    (pP.continuous.comp (continuous_id.prodMk continuous_const)).surjective
      (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun x hx =>
        (oP x e fun h => absurd h.2 (not_lt.2 hx)).symm))
      (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun x hx =>
        (oP x e fun h => absurd h.1 (not_lt.2 hx)).symm))
  obtain ⟨P, hP, hP', eP, eP'⟩ := exists_fibreHomeomorph pP mP sP
  have Pedge : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, v = 0 ∨ v = 1 → P (x, v) = F (x, v) := by
    intro x hx v hv
    rw [eP]
    refine Prod.ext ?_ ((hy (x, v) ⟨hx, e01 v hv⟩ v hv).2 rfl).symm
    have hb : |α 0 x - α 1 x| ≤ 1 := by
      have a := (hm (show (x, (0 : ℝ)) ∈ Q from ⟨hx, e01 0 (.inl rfl)⟩)).1
      have b := (hm (show (x, (1 : ℝ)) ∈ Q from ⟨hx, e01 1 (.inr rfl)⟩)).1
      simp only [α, hclof hx, sub_self, add_zero, abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    rcases hv with rfl | rfl
    · simp only [fP, blend_zero hb]
      simp [α, hclof hx]
    · simp only [fP, blend_one]
      simp [α, hclof hx]
  have Pmem : ∀ {p : ℝ × ℝ}, p ∈ Q → P p ∈ Q ∧ P.symm p ∈ Q := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [eP]
      exact ⟨⟨(oP 0 p.2 (by simp)).ge.trans ((mP p.2).monotone hp.1.1),
        ((mP p.2).monotone hp.1.2).trans (oP 1 p.2 (by simp)).le⟩, hp.2⟩
    · have e := eP (P.symm p)
      rw [P.apply_symm_apply] at e
      have h2 := eP' p
      refine ⟨?_, h2.symm ▸ hp.2⟩
      by_contra hn
      have hf : p.1 = (P.symm p).1 := (congrArg Prod.fst e).trans
        (oP _ _ fun h => hn (Ioo_subset_Icc_self h))
      exact hn (hf ▸ hp.1)
  have Pinv : ∀ x, x ∉ Ioo (0 : ℝ) 1 → ∀ y, P.symm (x, y) = (x, y) := fun x hx y => by
    rw [P.symm_apply_eq, eP]
    exact Prod.ext (oP x y hx).symm rfl
  -- the two vertical edges
  obtain ⟨hβ₀, hβ₀m, hβ₀o⟩ := hβ 0 (.inl rfl)
  obtain ⟨hβ₁, hβ₁m, hβ₁o⟩ := hβ 1 (.inr rfl)
  obtain ⟨u, U, hu, hu', hU, hu1, hu0, hufar⟩ := exists_bandTrack hβ₀ hβ₀m hβ₀o
    (a := -1) (b := 2) (c := 0) (w := 1 / 2) (C := ↑C ∪ {0, 1}) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨w, V, hw, hw', hV, hw1, hw0, hwfar⟩ := exists_bandTrack hβ₁ hβ₁m hβ₁o
    (a := -1) (b := 2) (c := 1) (w := 1 / 2) (C := ↑C ∪ {0, 1}) (by norm_num) (by norm_num)
    (by norm_num)
  let band := u.trans w
  have hband : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ y ∈ Icc (0 : ℝ) 1, band (v, y) = F (v, y) := by
    intro v hv y hy'
    show w (u (v, y)) = _
    have hval : (v, β v y) = F (v, y) := by
      refine Prod.ext ((hy (v, y) ⟨e01 v hv, hy'⟩ v hv).1 rfl).symm ?_
      simp [β, hclof hy']
    rcases hv with rfl | rfl
    · rw [hu0, hwfar (0, β 0 y) (by norm_num), hval]
    · rw [hufar (1, y) (by norm_num), hw0, hval]
  have bandFix : ∀ x y, y ∉ Ioo (0 : ℝ) 1 → band (x, y) = (x, y) := fun x y hy' => by
    show w (u (x, y)) = _
    rw [show u (x, y) = (x, y) from (congrArg Prod.fst (hU.stop (x, y) 1 le_rfl)).symm.trans
      (congrArg Prod.fst (hU.outside (x, y) (.inr hy') 1))]
    exact (congrArg Prod.fst (hV.stop (x, y) 1 le_rfl)).symm.trans
      (congrArg Prod.fst (hV.outside (x, y) (.inr hy') 1))
  have band1 : ∀ p, (band p).1 = p.1 := fun p => (hw1 (u p)).trans (hu1 p)
  have band1' : ∀ p, (band.symm p).1 = p.1 := fun p => by
    rw [← band1 (band.symm p), band.apply_symm_apply]
  have pband : IsPiecewiseAffine band := hw.comp hu
  have pband' : IsPiecewiseAffine band.symm := hu'.comp hw'
  have bandMem : ∀ {p : ℝ × ℝ}, p ∈ Q → band p ∈ Q ∧ band.symm p ∈ Q := fun {p} hp => by
    refine ⟨⟨(band1 p).symm ▸ hp.1, ?_⟩, ⟨(band1' p).symm ▸ hp.1, ?_⟩⟩ <;> by_contra hn
    · have e := bandFix (band p).1 (band p).2 fun h => hn (Ioo_subset_Icc_self h)
      rw [Prod.mk.eta] at e
      exact hn (by rw [band.injective e]; exact hp.2)
    · have e := bandFix (band.symm p).1 (band.symm p).2 fun h => hn (Ioo_subset_Icc_self h)
      rw [Prod.mk.eta, band.apply_symm_apply] at e
      exact hn (e ▸ hp.2)
  -- what remains fixes the boundary
  let G : ℝ × ℝ → ℝ × ℝ := fun p => band.symm (F (P.symm p))
  let G' : ℝ × ℝ → ℝ × ℝ := fun p => P (F' (band p))
  have hG : IsPiecewiseAffineOn Q G := (pband'.piecewiseAffineOn univ).comp
    (hF.comp (hP'.piecewiseAffineOn Q) fun p hp => (Pmem hp).2) fun _ _ => trivial
  have hG' : IsPiecewiseAffineOn Q G' := (hP.piecewiseAffineOn univ).comp
    (hF'.comp (pband.piecewiseAffineOn Q) fun p hp => (bandMem hp).1) fun _ _ => trivial
  have fixG : ∀ p ∈ Q, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → G p = p := by
    rintro ⟨x, y⟩ ⟨hx, hy'⟩ h
    show band.symm (F (P.symm (x, y))) = (x, y)
    rw [band.symm_apply_eq]
    by_cases hxo : x ∈ Ioo (0 : ℝ) 1
    · have hv : y = 0 ∨ y = 1 := by
        have h' := h.resolve_left (not_not.2 hxo)
        rcases not_and_or.1 h' with h' | h'
        · exact .inl (le_antisymm (not_lt.1 h') hy'.1)
        · exact .inr (le_antisymm hy'.2 (not_lt.1 h'))
      have hP2 := eP' (x, y)
      rw [bandFix x y (h.resolve_left (not_not.2 hxo)),
        show P.symm (x, y) = ((P.symm (x, y)).1, y) from Prod.ext rfl hP2,
        ← Pedge _ (Pmem (show (x, y) ∈ Q from ⟨hx, hy'⟩)).2.1 y hv,
        show ((P.symm (x, y)).1, y) = P.symm (x, y) from Prod.ext rfl hP2.symm, P.apply_symm_apply]
    · rw [Pinv x hxo y]
      refine (hband x ?_ y hy').symm
      rcases not_and_or.1 hxo with h' | h'
      · exact .inl (le_antisymm (not_lt.1 h') hx.1)
      · exact .inr (le_antisymm hx.2 (not_lt.1 h'))
  obtain ⟨g, hg, hg', hgeq, hgfix⟩ := exists_squareExtend hG hG'
    (fun p hp => (bandMem (hm (Pmem hp).2)).2) (fun p hp => (Pmem (hm' (bandMem hp).1)).1)
    (fun p hp => by
      simp only [G, G', band.apply_symm_apply, h₁ _ (Pmem hp).2, P.apply_symm_apply])
    (fun p hp => by
      simp only [G, G', P.symm_apply_apply, h₂ _ (bandMem hp).1, band.symm_apply_apply])
    fixG
  refine ⟨P, g, band, U.trans V, fun p => by rw [eP], fun c hc y => ?_, fun e _ _ h => ?_,
    hg, hg', hgfix, hU.trans hV, band1, fun p hp => ?_⟩
  · rw [eP]
    refine Prod.ext ?_ rfl
    have hc' := Ioo_subset_Icc_self (hC hc)
    simp only [fP, α, hclof hc', hlev c hc 0 (.inl rfl), hlev c hc 1 (.inr rfl), sub_self,
      add_zero, blend_self]
  · simp only [eP]
    exact mP e h
  · rw [hgeq (Pmem hp).1]
    simp only [G, P.symm_apply_apply, band.apply_symm_apply]

end DefectTQFT

end
