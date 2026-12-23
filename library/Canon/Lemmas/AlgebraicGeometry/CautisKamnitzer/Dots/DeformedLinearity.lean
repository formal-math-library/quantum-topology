/-
Linearity of the deformed restrictions in the direction.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.FramedLift

/-!
# Linearity in the direction of deformation

Two deformed chains in directions `c`, `c'` with the same reduction can be combined linearly in
their parts at `ε`, giving a deformed chain in the direction `a c + b c'` with the same frames and
the combined coordinates.  So the part at `ε` of the restriction of deformed functions is linear
in the direction.

## Main results

* `CautisKamnitzer.IsDeformedChain.epsCombination`
* `CautisKamnitzer.snd_deformedRes_combination`
-/

noncomputable section

open DualNumber TrivSqZeroExt Matrix

namespace Submodule

variable {D : Type} [CommRing D] [Algebra ℂ D] {ι κ : Type}

/-- Two submodules over dual numbers, combined linearly in the parts at `ε` above common
reductions. -/
def epsCombination (a b : ℂ) (L L' : Submodule D[ε] (ι → D[ε])) :
    Submodule D[ε] (ι → D[ε]) where
  carrier := {v | ∃ u ∈ L, ∃ u' ∈ L', ∃ x ∈ coordMap (fstHom ℂ D D).toRingHom L,
    fstVec u = fstVec v ∧ fstVec u' = fstVec v ∧
    ∀ p, (v p).snd = a • (u p).snd + b • (u' p).snd + x p}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl, rfl, fun p => by simp⟩
  add_mem' := by
    rintro v v₂ ⟨u, hu, u', hu', x, hx, h, h', hs⟩ ⟨u₂, hu₂, u'₂, hu'₂, y, hy, g, g', gs⟩
    refine ⟨u + u₂, add_mem hu hu₂, u' + u'₂, add_mem hu' hu'₂, x + y, add_mem hx hy,
      funext fun p => ?_, funext fun p => ?_, fun p => ?_⟩
    · have h1 := congrFun h p
      have g1 := congrFun g p
      simp [fstVec] at h1 g1 ⊢
      rw [h1, g1]
    · have h1 := congrFun h' p
      have g1 := congrFun g' p
      simp [fstVec] at h1 g1 ⊢
      rw [h1, g1]
    · simp only [Pi.add_apply, snd_add, hs, gs, smul_add]
      abel
  smul_mem' := by
    rintro r v ⟨u, hu, u', hu', x, hx, h, h', hs⟩
    obtain ⟨r₀, r₁, rfl⟩ : ∃ r₀ r₁ : D, inl r₀ + inl r₁ * ε = r :=
      ⟨_, _, inl_fst_add_inl_snd_mul_eps r⟩
    refine ⟨(inl r₀ : D[ε]) • u, smul_mem _ _ hu, (inl r₀ : D[ε]) • u', smul_mem _ _ hu',
      r₀ • x + r₁ • fstVec u, ?_, ?_, ?_, fun p => ?_⟩
    · refine add_mem (smul_mem _ _ hx) (smul_mem _ _ ?_)
      exact comp_mem_coordMap hu
    · funext p
      have h1 := congrFun h p
      simp [fstVec] at h1 ⊢
      rw [h1]
    · funext p
      have h1 := congrFun h' p
      simp [fstVec] at h1 ⊢
      rw [h1]
    · have h1 := congrFun h p
      simp [fstVec] at h1
      simp [fstVec, hs p, h1, mul_add]
      ring

/-- The combination of flat lifts is a flat lift. -/
theorem IsFlatLift.epsCombination (a b : ℂ) {L L' : Submodule D[ε] (ι → D[ε])}
    {P₀ : Submodule D (ι → D)} (h : IsFlatLift L P₀) (h' : IsFlatLift L' P₀) :
    IsFlatLift (Submodule.epsCombination a b L L') P₀ := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu, _, _, _, _, hfst, -, -⟩ := hv
    exact hfst ▸ h.fst_mem u hu
  · obtain ⟨u, hu, hu₀⟩ := h.exists_lift v hv
    obtain ⟨u', hu', hu₀'⟩ := h'.exists_lift v hv
    have hfst : fstVec (fun q => (inl (v q) + inl (a • (u q).snd + b • (u' q).snd) * ε : D[ε])) =
        v := funext fun q => by simp [fstVec]
    exact ⟨_, ⟨u, hu, u', hu', 0, zero_mem _, hu₀.trans hfst.symm, hu₀'.trans hfst.symm,
      fun q => by simp⟩, hfst⟩
  · obtain ⟨u, hu, u', hu', x, hx, hfst, hfst', hs⟩ := hw
    rw [fstVec_eps_smul] at hfst hfst'
    rw [exists_eq_eps_smul hfst] at hu
    rw [exists_eq_eps_smul hfst'] at hu'
    have h1 := h.mem_of_eps_smul _ hu
    have h1' := h'.mem_of_eps_smul _ hu'
    rw [h.coordMap_fst] at hx
    rw [fstVec_inl] at h1 h1'
    have := add_mem (add_mem ((P₀.restrictScalars ℂ).smul_mem a h1)
      ((P₀.restrictScalars ℂ).smul_mem b h1')) hx
    refine Eq.subst (motive := (· ∈ P₀)) (funext fun q => ?_) this
    simpa [fstVec] using (hs q).symm

end Submodule

namespace CautisKamnitzer

open Submodule Chain

variable {D : Type} [CommRing D] [Algebra ℂ D] {N n : ℕ} {c c' : Fin n → ℂ}
  {L L' : ℕ → Submodule D[ε] (Fin 2 × Fin N → D[ε])}

/-- The part at `ε` of the parameters. -/
theorem snd_deformationParam (c : Fin n → ℂ) (k : ℕ) (hk : k < n) :
    (deformationParam c (ε : D[ε]) k).snd = algebraMap ℂ D (c ⟨k, hk⟩) ∧
      (deformationParam c (ε : D[ε]) k).fst = 0 := by
  rw [deformationParam, dif_pos hk]
  simp [TrivSqZeroExt.algebraMap_eq_inl']

/-- Applying `z - q` to parts. -/
theorem fst_snd_shift_sub (q : D[ε]) (hq : q.fst = 0) (v : Fin 2 × Fin N → D[ε]) :
    fstVec (shift D[ε] N v - q • v) = shift D N (fstVec v) ∧
      ∀ p, ((shift D[ε] N v - q • v) p).snd =
        shift D N (fun i => (v i).snd) p - q.snd * (v p).fst := by
  constructor
  · funext p
    by_cases h : (p.2 : ℕ) + 1 < N <;> simp [fstVec, shift, h, hq]
  · intro p
    by_cases h : (p.2 : ℕ) + 1 < N <;> simp [shift, h, hq]

/-- **A combination of deformed chains** with one reduction is deformed in the combined
direction. -/
theorem IsDeformedChain.epsCombination (a b : ℂ)
    (h : IsDeformedChain n (deformationParam c (ε : D[ε])) L)
    (h' : IsDeformedChain n (deformationParam c' (ε : D[ε])) L') :
    IsDeformedChain n (deformationParam (a • c + b • c') (ε : D[ε]))
      fun k => Submodule.epsCombination a b (L k) (L' k) := by
  refine ⟨eq_bot_iff.2 ?_, fun k hk => ⟨?_, fun v hv => ?_⟩⟩
  · rintro v ⟨u, hu, u', hu', x, hx, hfst, -, hs⟩
    rw [h.1, Submodule.mem_bot] at hu
    rw [h'.1, Submodule.mem_bot] at hu'
    rw [h.1, coordMap_bot, Submodule.mem_bot] at hx
    subst hu hu' hx
    refine (Submodule.mem_bot _).2 (funext fun q => ?_)
    have := (congrFun hfst q).symm
    ext
    · simpa [fstVec] using this
    · simpa using hs q
  · rintro v ⟨u, hu, u', hu', x, hx, hr⟩
    exact ⟨u, (h.2 k hk).1 hu, u', (h'.2 k hk).1 hu', x, coordMap_mono (h.2 k hk).1 hx, hr⟩
  · obtain ⟨u, hu, u', hu', x, hx, hfst, hfst', hs⟩ := hv
    obtain ⟨hc, hc₀⟩ := snd_deformationParam (D := D) c k hk
    obtain ⟨hc', hc₀'⟩ := snd_deformationParam (D := D) c' k hk
    obtain ⟨hd, hd₀⟩ := snd_deformationParam (D := D) (a • c + b • c') k hk
    obtain ⟨e1, e2⟩ := fst_snd_shift_sub _ hc₀ u
    obtain ⟨e1', e2'⟩ := fst_snd_shift_sub _ hc₀' u'
    obtain ⟨f1, f2⟩ := fst_snd_shift_sub _ hd₀ v
    have hx' := ((h.map (fstHom ℂ D D).toRingHom).2 k hk).2 x hx
    have hp : (fstHom ℂ D D).toRingHom (deformationParam c (ε : D[ε]) k) = 0 := hc₀
    simp only [hp, zero_smul, sub_zero] at hx'
    refine ⟨_, (h.2 k hk).2 u hu, _, (h'.2 k hk).2 u' hu', _, hx', ?_, ?_, fun q => ?_⟩
    · rw [e1, f1, hfst]
    · rw [e1', f1, hfst']
    · have hu₀ : (u q).fst = (v q).fst := congrFun hfst q
      have hu₀' : (u' q).fst = (v q).fst := congrFun hfst' q
      rw [f2, e2, e2', hc, hc', hd, hu₀, hu₀',
        show (fun i => (v i).snd) = a • (fun i => (u i).snd) + b • (fun i => (u' i).snd) + x from
          funext hs, map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      simp only [Algebra.smul_def]
      ring

/-- The combination has the stacks of both as frames, and the combined coordinates. -/
theorem hasStepCoords_epsCombination (a b : ℂ) {w : ℕ → Fin 2} {hn : n ≤ N}
    (hf : IsStackFramed w hn L) (hf' : IsStackFramed w hn L')
    (hred : ∀ k ≤ n, coordMap (fstHom ℂ D D).toRingHom (L' k) =
      coordMap (fstHom ℂ D D).toRingHom (L k)) {t t' : Fin n → D[ε]}
    (ht : HasStepCoords w hn L t) (ht' : HasStepCoords w hn L' t') :
    IsStackFramed w hn (fun k => Submodule.epsCombination a b (L k) (L' k)) ∧
      HasStepCoords w hn (fun k => Submodule.epsCombination a b (L k) (L' k))
        fun i => inl (t i).fst + inl (a • (t i).snd + b • (t' i).snd) * ε := by
  refine ⟨fun k hk => ?_, fun i => ?_⟩
  · obtain ⟨M, hM⟩ := hf k hk
    obtain ⟨M', hM'⟩ := hf' k hk
    refine ((IsFlatLift.of_isFrameMatrix hM).epsCombination a b
      (hred k hk ▸ IsFlatLift.of_isFrameMatrix hM')).isFramed ?_
    exact ⟨_, hM.coordMap (fstHom ℂ D D).toRingHom⟩
  · obtain ⟨v, hv, h0, h1, hvt⟩ := ht i
    obtain ⟨v', hv', h0', h1', hvt'⟩ := ht' i
    obtain ⟨M, hM⟩ := hf (i + 1) i.2
    have hsame : fstVec v = fstVec v' := by
      refine sub_eq_zero.1 ((hM.coordMap (fstHom ℂ D D).toRingHom).eq_zero_of_comp
        (sub_mem (comp_mem_coordMap hv) (hred (i + 1) i.2 ▸ comp_mem_coordMap hv'))
        (funext fun l => ?_))
      rw [stack_succ w (i.2.trans_le hn), Function.comp_apply, Pi.sub_apply, Pi.zero_apply]
      refine Fin.lastCases ?_ (fun j => ?_) l
      · simp [fstVec, Fin.snoc_last, h1, h1']
      · simp [fstVec, Fin.snoc_castSucc, show v (stack w _ j) = 0 from congrFun h0 j,
          show v' (stack w _ j) = 0 from congrFun h0' j]
    let v'' : Fin 2 × Fin N → D[ε] := fun q =>
      inl (v q).fst + inl (a • (v q).snd + b • (v' q).snd) * ε
    have hfst : fstVec v'' = fstVec v := funext fun q => by simp [v'', fstVec]
    refine ⟨v'', ⟨v, hv, v', hv', 0, zero_mem _, hfst.symm, hsame.symm.trans hfst.symm,
      fun q => by simp [v'']⟩, funext fun l => ?_, ?_, ?_⟩
    · have e0 := congrFun h0 l
      have e0' := congrFun h0' l
      simp only [Function.comp_apply, Pi.zero_apply] at e0 e0' ⊢
      simp [v'', e0, e0']
    · simp [v'', h1, h1']
    · simp [v'', hvt, hvt']

/-- The map whose part at `ε` is combined from two maps with one reduction. -/
theorem exists_algHom_combination {R : Type} [CommRing R] [Algebra ℂ R] (a b : ℂ)
    (g g' : R[ε] →ₐ[ℂ] D[ε]) (hg : ∀ r, (g' (inl r)).fst = (g (inl r)).fst) :
    ∃ φ : R[ε] →ₐ[ℂ] D[ε], φ ε = ε ∧ ∀ r, φ (inl r) =
      inl (g (inl r)).fst + inl (a • (g (inl r)).snd + b • (g' (inl r)).snd) * ε := by
  let f : R →ₐ[ℂ] D[ε] :=
    { toFun := fun r => inl (g (inl r)).fst + inl (a • (g (inl r)).snd + b • (g' (inl r)).snd) * ε
      map_one' := by ext <;> simp
      map_mul' := fun r s => by
        ext
        · simp
        · simp [hg, Algebra.smul_def]
          ring
      map_zero' := by ext <;> simp
      map_add' := fun r s => by
        ext
        · simp
        · simp [inl_add, smul_add]
          abel
      commutes' := fun z => by
        have h := g.commutes z
        have h' := g'.commutes z
        simp only [TrivSqZeroExt.algebraMap_eq_inl'] at h h' ⊢
        rw [h, h']
        simp }
  exact ⟨DualNumber.extendHom f ε eps_mul_eps, DualNumber.extendHom_eps _ _ _,
    fun r => DualNumber.extendHom_inl _ _ _ r⟩

variable (hn : n < N) (c c' : Fin n → ℂ)

/-- **The part at `ε` of the restriction is linear in the direction.** -/
theorem snd_deformedRes_combination (a b : ℂ) {U V : ChartSet n} (h : U ≤ V)
    (r : chartOverlap hn.le U) :
    (deformedRes hn (a • c + b • c') h (inl r)).snd =
      a • (deformedRes hn c h (inl r)).snd + b • (deformedRes hn c' h (inl r)).snd := by
  let R := chartOverlap hn.le U
  let R' := chartOverlap hn.le V
  let d := a • c + b • c'
  let K := fun k => Submodule.epsCombination a b (chartDeformedChain hn c V k)
    (chartDeformedChain hn c' V k)
  have hu (c : Fin n → ℂ) := isUniversalDeformed_chartDeformedChain hn c
  have hred : ∀ k ≤ n, coordMap (fstHom ℂ R' R').toRingHom (chartDeformedChain hn c' V k) =
      coordMap (fstHom ℂ R' R').toRingHom (chartDeformedChain hn c V k) := fun k hk => by
    rw [coordMap_fst_chartDeformedChain hn c' V hk, coordMap_fst_chartDeformedChain hn c V hk]
  have hwU : stackFrame (chartWord U) hn.le ∈ chartFrames hn.le V :=
    Finset.image_subset_image h (stackFrame_chartWord_mem hn U)
  have hfU (c : Fin n → ℂ) := (hu c V).2.1.isStackFramed hwU
  have hcU (c : Fin n → ℂ) : HasStepCoords (chartWord U) hn.le (chartDeformedChain hn c V)
      fun i => deformedRes hn c h (inl (chartWordCoords hn U i)) := by
    intro i
    obtain ⟨v, hv, h0, h1, ht⟩ :=
      (chartDeformedChain_spec hn c U).2.2.map (deformedRes hn c h).toRingHom i
    exact ⟨v, coordMap_deformedRes hn c h i.2 ▸ hv, h0, h1, ht⟩
  have hK : IsDeformedChain n (deformationParam d ε) K := (hu c V).1.epsCombination a b (hu c' V).1
  have hKV := hasStepCoords_epsCombination a b (chartDeformedChain_spec hn c V).2.1
    (chartDeformedChain_spec hn c' V).2.1 hred (chartDeformedChain_spec hn c V).2.2
    (chartDeformedChain_spec hn c' V).2.2
  have hKeq : ∀ k ≤ n, K k = chartDeformedChain hn d V k := fun k hk => by
    refine hK.eq_of_hasStepCoords (hu d V).1 hKV.1 (chartDeformedChain_spec hn d V).2.1 hKV.2
      ?_ hk
    convert (chartDeformedChain_spec hn d V).2.2 using 2 with i
    ext <;> simp
  have hKU := hasStepCoords_epsCombination a b (hfU c) (hfU c') hred (hcU c) (hcU c')
  obtain ⟨φ, hφε, hφ⟩ := exists_algHom_combination a b (deformedRes hn c h) (deformedRes hn c' h)
    fun r => (fst_deformedRes hn c' h _).trans (fst_deformedRes hn c h _).symm
  have hΦ : φ = deformedRes hn d h := by
    obtain ⟨ψ, hψ, huq⟩ := existsUnique_deformedRes hn d h
    refine (huq φ ⟨hφε, fun k hk => ?_⟩).trans
      (huq _ ⟨deformedRes_eps hn d h, fun k hk => coordMap_deformedRes hn d h hk⟩).symm
    have hd := (hu d U).1.map_algHom φ
    rw [hφε] at hd
    refine hd.eq_of_hasStepCoords (hu d V).1
      (((hu d U).2.1.map φ.toRingHom).isStackFramed (stackFrame_chartWord_mem hn U)) (hfU d)
      ((chartDeformedChain_spec hn d U).2.2.map φ.toRingHom) ?_ hk
    intro i
    obtain ⟨v, hv, h0, h1, ht⟩ := hKU.2 i
    exact ⟨v, hKeq _ i.2 ▸ hv, h0, h1, ht.trans (hφ _).symm⟩
  show ((deformedRes hn d h) (inl r)).snd = _
  rw [← hΦ, hφ r]
  simp

end CautisKamnitzer

end
