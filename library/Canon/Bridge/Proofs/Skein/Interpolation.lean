/-
Germs with the same cores and nowhere antipodal widths have the same class.
-/
import Canon.Bridge.Proofs.Skein.Retraction
import Canon.Bridge.Proofs.Skein.RetractedFamily
import Canon.Other.Proofs.Skein.FramedLink

/-!
# Interpolating between germs

Two germs with the same cores whose widths are joined linearly by fields independent of the
velocity have the same class: they are interpolated in a normed space near the cores and brought
back by a left inverse.

## Main results

* `Skein.OtherBridge.germClass_squashBand`: squashing the width does not change the class.
* `Skein.OtherBridge.germClass_eq_of_interpolation`: interpolation.
* `Skein.OtherBridge.germClass_eq_of_core_eq`: same cores and widths.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a core is that of the core curve. -/
theorem coreVel_eq_curveVelocity {n : ℕ} {b : Fin n → ℝ × ℝ → M} (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (s : ℝ) :
    coreVel (I := I) b i s = Canon.curveVelocity I (fun r => b i (r, 0)) s := by
  have hl : HasFDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s 0
  have h := ((hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := fun r : ℝ => ((r, 0) : ℝ × ℝ))
    s hl.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

/-- Germs with the same core curve have the same velocity. -/
theorem coreVel_congr {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {b' : Fin n → ℝ × ℝ → M} {i' : Fin n}
    (i : Fin m) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i'))
    (h : ∀ r, b i (r, 0) = b' i' (r, 0)) (s : ℝ) :
    coreVel (I := I) b i s = coreVel (I := I) b' i' s :=
  (coreVel_eq_curveVelocity i hb s).trans
    ((congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ s : E)) (funext h)).trans
      (coreVel_eq_curveVelocity i' hb' s).symm)

/-- The band with its width squashed. -/
def squashBand {n : ℕ} (δ : ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) : M :=
  b i (p.1, squash δ p.2)

/-- A change of the width with derivative one at zero keeps the differential on the core. -/
theorem mfderiv_comp_width {n : ℕ} {b : Fin n → ℝ × ℝ → M} (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) {g : ℝ → ℝ} (hg : HasDerivAt g 1 0) (hg0 : g 0 = 0)
    (s : ℝ) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (q.1, g q.2)) (s, 0) z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) z := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, g q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (s, 0) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ)))).prodMk
      (hg.hasFDerivAt.comp ((s, 0) : ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))))
      ).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    simp
  have h0 : ((s, g 0) : ℝ × ℝ) = (s, 0) := by rw [hg0]
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (s, g 0) from
    hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, g q.2))
      ((s, 0) : ℝ × ℝ) hd.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h z).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, g 0) z = _
  rw [h0]

/-- The cores of a germ form a compact set. -/
theorem isCompact_cores {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    IsCompact (⋃ i, range fun s => b i (s, 0)) := by
  refine isCompact_iUnion fun i => ?_
  have hp : Periodic (fun s => b i (s, 0)) 1 := fun s => hb.2.1 i s 0
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image ((hb.1 i).continuous.comp (by fun_prop))

/-- A change of the width with derivative one at zero keeps germs. -/
theorem isBandGerm_comp_width {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg1 : HasDerivAt g 1 0) (hg0 : g 0 = 0) :
    IsBandGerm I fun i (q : ℝ × ℝ) => b i (q.1, g q.2) := by
  refine ⟨fun i => (hb.1 i).comp (ContDiff.contMDiff (by fun_prop)), fun i s t => hb.2.1 i s _,
    fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · intro z z' h
    refine hb.2.2.1 i s ?_
    exact (mfderiv_comp_width i (hb.1 i) hg1 hg0 s z).symm.trans
      (h.trans (mfderiv_comp_width i (hb.1 i) hg1 hg0 s z'))
  · simp only [hg0] at h
    exact hb.2.2.2.1 i j s s' h
  · show I.IsInteriorPoint (b i (s, g 0))
    rw [hg0]
    exact hb.2.2.2.2 i s

/-- Squashing keeps germs. -/
theorem isBandGerm_squashBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) (δ : ℝ) :
    IsBandGerm I (squashBand δ b) :=
  isBandGerm_comp_width hb (contDiff_squash δ) (hasDerivAt_squash_zero δ) (squash_zero δ)

/-- Squashing keeps the differential along the cores. -/
theorem mfderiv_squashBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (δ s : ℝ) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (squashBand δ b i) (s, 0) z = mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) z :=
  mfderiv_comp_width i hb (hasDerivAt_squash_zero δ) (squash_zero δ) s z

variable [IsManifold I ∞ M] [T2Space M]

/-- Squashing the width does not change the class. -/
theorem germClass_squashBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) (δ : ℝ) :
    germClass (I := I) (squashBand δ b) = germClass b := by
  have hs := contDiff_squash δ
  have key := germClass_eq_of_family (I := I)
    (Φ := fun u i (q : ℝ × ℝ) => b i (q.1, (1 - u) * q.2 + u * squash δ q.2))
    (fun i => (hb.1 i).comp (f := fun p : ℝ × ℝ × ℝ =>
      (p.2.1, (1 - p.1) * p.2.2 + p.1 * squash δ p.2.2)) (ContDiff.contMDiff (by fun_prop)))
    (fun u _ => isBandGerm_comp_width hb (g := fun a => (1 - u) * a + u * squash δ a) (by fun_prop)
      (((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).add
        ((hasDerivAt_squash_zero δ).const_mul u) |>.congr_deriv (by ring)) (by simp))
  refine Eq.trans ?_ (key.symm.trans ?_)
  · congr 1
    funext i q
    simp [squashBand]
  · congr 1
    funext i q
    simp

variable [FiniteDimensional ℝ E]

/-- **Interpolation.**  Germs with the same cores whose widths are joined linearly by fields
independent of the velocity have the same class. -/
theorem germClass_eq_of_interpolation {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hb' : IsBandGerm I b') (hcore : ∀ i s, b i (s, 0) = b' i (s, 0))
    (h : ∀ i s, ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![coreVel (I := I) b i s,
        (1 - u) • coreWidth (I := I) b i s + u • coreWidth (I := I) b' i s]) :
    germClass (I := I) b = germClass b' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · congr 1
    funext i
    exact i.elim0
  have : Nonempty M := ⟨b ⟨0, hn⟩ (0, 0)⟩
  have hKint : ∀ y ∈ ⋃ i, range fun s => b i (s, 0), I.IsInteriorPoint y := by
    intro y hy
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    exact hb.2.2.2.2 i s
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ :=
    exists_embedding_retraction (isCompact_cores hb) hKint
  have hcoreU : ∀ i s, b i (s, 0) ∈ U := fun i s => hKU (mem_iUnion.2 ⟨i, s, rfl⟩)
  -- squash both germs into `U`
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_mem (fun i (p : ℝ × ℝ × ℝ) => b i p.2)
    (fun i => (hb.1 i).continuous.comp continuous_snd) (fun i _ _ s a => hb.2.1 i s a) hU
    (fun i _ _ s => hcoreU i s)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_forall_mem (fun i (p : ℝ × ℝ × ℝ) => b' i p.2)
    (fun i => (hb'.1 i).continuous.comp continuous_snd) (fun i _ _ s a => hb'.2.1 i s a) hU
    (fun i _ _ s => (hcore i s) ▸ hcoreU i s)
  set c : Fin n → ℝ × ℝ → M := squashBand δ₁ b with hc
  set c' : Fin n → ℝ × ℝ → M := squashBand δ₂ b' with hc'
  have hcg : IsBandGerm I c := isBandGerm_squashBand hb δ₁
  have hcg' : IsBandGerm I c' := isBandGerm_squashBand hb' δ₂
  have hcU : ∀ i p, c i p ∈ U := fun i p =>
    h₁ i 0 (left_mem_Icc.2 zero_le_one) p.1 _ (abs_squash_le hδ₁ _)
  have hcU' : ∀ i p, c' i p ∈ U := fun i p =>
    h₂ i 0 (left_mem_Icc.2 zero_le_one) p.1 _ (abs_squash_le hδ₂ _)
  have hc0 : ∀ i s, c i (s, 0) = b i (s, 0) := fun i s => by simp [hc, squashBand]
  have hc0' : ∀ i s, c' i (s, 0) = b i (s, 0) := fun i s => by simp [hc', squashBand, hcore]
  have hjc : ∀ i, ContDiff ℝ ∞ fun p => j (c i p) := fun i => (hj.comp (hcg.1 i)).contDiff
  have hjc' : ∀ i, ContDiff ℝ ∞ fun p => j (c' i p) := fun i => (hj.comp (hcg'.1 i)).contDiff
  obtain ⟨δ, hδ, Φ, hΦeq, -, hΦsm, hΦsm1, hΦper, hΦcore, hΦd⟩ := exists_retracted_family hj hU hW
    hπ hjW hπj (fun i (p : ℝ × ℝ × ℝ) => (1 - p.1) • j (c i p.2) + p.1 • j (c' i p.2))
    (fun i => ((contDiff_const.sub contDiff_fst).smul ((hjc i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hjc' i).comp contDiff_snd)))
    (fun i v _ s a => by simp only [hcg.2.1 i s a, hcg'.2.1 i s a])
    (fun _ i s => b i (s, 0))
    (fun i v _ s => ⟨hcoreU i s, by simp only [hc0, hc0']; module⟩)
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u) := by
    intro u hu
    set v := Real.smoothTransition u with hv
    refine isBandGerm_of_linearIndependent (hΦsm1 u) (hΦper u) (fun i s => ?_)
      (fun i i' s s' he => ?_) (fun i s => ?_)
    · -- the differential on the core
      set Dc : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) with hDc
      set Dc' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) with hDc'
      let J : E →L[ℝ] (Fin N → E × ℝ) := mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (b i (s, 0))
      have hd : ∀ (e : Fin n → ℝ × ℝ → M) (D : ℝ × ℝ →L[ℝ] E), ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (e i) →
          e i (s, 0) = b i (s, 0) →
          (∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (e i) (s, 0) z = D z) →
          HasFDerivAt (fun p => j (e i p)) (J.comp D) (s, 0) := by
        intro e D he h0 hD
        have hm := (hj.mdifferentiableAt (x := e i (s, 0)) (by simp)).hasMFDerivAt.comp
          ((s, 0) : ℝ × ℝ) (he.mdifferentiableAt (by simp)).hasMFDerivAt
        refine hm.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
        show mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (e i (s, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e i) (s, 0) z) = J (D z)
        rw [hD, h0]
        rfl
      have hAder := hΦd u i s ((1 - v) • Dc + v • Dc') (J.comp ((1 - v) • Dc + v • Dc'))
        (fun _ => rfl) (by
          refine ((((hd c Dc (hcg.1 i) (hc0 i s)
              (fun z => mfderiv_squashBand i (hb.1 i) δ₁ s z)).const_smul (1 - v)).add
            ((hd c' Dc' (hcg'.1 i) (hc0' i s)
              (fun z => mfderiv_squashBand i (hb'.1 i) δ₂ s z)).const_smul v))).congr_fderiv ?_
          simp [ContinuousLinearMap.comp_add])
      have hvel : Dc' (1, 0) = Dc (1, 0) :=
        (coreVel_congr i (hb'.1 i) (hb.1 i) (fun r => (hcore i r).symm) s)
      have a1 : coreVel (I := I) (Φ u) i s = ((1 - v) • Dc + v • Dc') ((1 : ℝ), (0 : ℝ)) :=
        hAder ((1 : ℝ), (0 : ℝ))
      have a2 : coreWidth (I := I) (Φ u) i s = ((1 - v) • Dc + v • Dc') ((0 : ℝ), (1 : ℝ)) :=
        hAder ((0 : ℝ), (1 : ℝ))
      rw [a1, a2]
      have e1 : ((1 - v) • Dc + v • Dc') ((1 : ℝ), (0 : ℝ)) = coreVel (I := I) b i s := by
        simp only [add_apply, smul_apply, hvel]
        show (1 - v) • Dc (1, 0) + v • Dc (1, 0) = Dc (1, 0)
        module
      rw [e1]
      exact h i s v ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    · rw [hΦcore, hΦcore] at he
      exact hb.2.2.2.1 i i' s s' he
    · rw [hΦcore]
      exact hb.2.2.2.2 i s
  have key := germClass_eq_of_family hΦsm hgerm
  have h0 : Φ 0 = squashBand δ c := by
    funext i ⟨s, a⟩
    rw [hΦeq]
    simp [squashBand, hπj _ (hcU i (s, squash δ a))]
  have h1 : Φ 1 = squashBand δ c' := by
    funext i ⟨s, a⟩
    rw [hΦeq]
    simp [squashBand, hπj _ (hcU' i (s, squash δ a))]
  rw [h0, h1, germClass_squashBand hcg, germClass_squashBand hcg',
    germClass_squashBand hb, germClass_squashBand hb'] at key
  exact key

/-- Germs with the same cores and the same widths have the same class. -/
theorem germClass_eq_of_core_eq {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hb' : IsBandGerm I b') (hcore : ∀ i s, b i (s, 0) = b' i (s, 0))
    (hw : ∀ i s, coreWidth (I := I) b i s = coreWidth (I := I) b' i s) :
    germClass (I := I) b = germClass b' :=
  germClass_eq_of_interpolation hb hb' hcore fun i s u _ => by
    rw [← hw, ← add_smul, sub_add_cancel, one_smul]
    exact linearIndependent_core hb i s

end Skein.OtherBridge
