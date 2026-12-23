/-
Two surgeries in a row as one surgery on the sum of the links.
-/
import Canon.Lemmas.Manifold3.SurgeryMapDisc
import Canon.Lemmas.Manifold3.SurgeryMapPreimage
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.ChartSurgery

/-!
# Two surgeries in a row

A surgery on a link followed by a surgery on a link in the image of its complement is one surgery
on the sum of the two links; and the solid tori of a surgery map can be made thin.

## Main results

* `FieldTheoryResults.Orbifold.exists_thin_tube`: thinner solid tori for the same surgery map.
* `FieldTheoryResults.Orbifold.exists_surgeryMap_sum`: the surgery on the sum.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Knot (Link Tube)
open Manifold3 (IsSurgeryMap)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      {oM : Manifold.Orientation (𝓡 3) M}
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
      [IsManifold (𝓡 3) ∞ P]
  {oP : Manifold.Orientation (𝓡 3) P} {n k : ℕ}

omit [T2Space M] in
/-- **Thin solid tori.**  A surgery map has solid tori in a compact set that misses a given closed
set off the link. -/
theorem exists_thin_tube {L : Link (𝓡 3) Y n} {T : Tube L} {p q : Fin n → ℤ} {g : Y → M}
    (hg : IsSurgeryMap oY T p q oM g) {C : Set Y} (hC : IsClosed C) (hL : ∀ i t, L i t ∉ C) :
    ∃ (T' : Tube L) (C' : Set Y), IsSurgeryMap oY T' p q oM g ∧ IsCompact C' ∧ Disjoint C' C ∧
      ∀ i x, T' i x ∈ C' := by
  have hr : ∀ i, ∃ r > (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi), ∀ w : ℂ, ‖w‖ ≤ r →
      T i (t, w) ∉ C := by
    intro i
    have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 (2 * Real.pi), T i (t, w) ∉ C := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun z : ℂ × ℝ => T i (z.2, z.1) :=
        (T.contMDiff_self i).continuous.comp (continuous_snd.prodMk continuous_fst)
      exact (hC.isOpen_compl.preimage hc).mem_nhds (x := ((0 : ℂ), t))
        (show T i (t, 0) ∉ C by rw [T.core]; exact hL i t)
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos hr, fun t ht w hw => h (by rw [dist_zero_right]; linarith) t ht⟩
  choose ρ hρ hρC using hr
  obtain ⟨r, hr, hrρ⟩ : ∃ r > 0, ∀ i, r ≤ ρ i := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin n) => o.elim 1 ρ
    refine ⟨o.elim 1 ρ, ?_, fun i => ho (some i)⟩
    cases o with
    | none => exact one_pos
    | some i => exact hρ i
  refine ⟨(T.scale r hr.ne').squash (fun _ => 1) (fun _ => zero_le_one),
    ⋃ i, T i '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 r), ?_, ?_, ?_, fun i x => ?_⟩
  · refine (hg.scale hr).of_univBall (R := fun _ => 1) (fun _ => one_pos) fun i x => ?_
    show T i (x.1, (r : ℂ) * Knot.radialShrink 1 x.2) =
      T i (x.1, (r : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) 1 x.2)
    rw [Kirby.univBall_zero_apply one_pos, Knot.radialShrink, one_mul, one_mul,
      Complex.normSq_eq_norm_sq, Complex.real_smul]
  · exact isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.contMDiff_self i).continuous
  · rw [disjoint_left]
    intro y hy
    obtain ⟨i, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hy
    exact hρC i t ht w ((mem_closedBall_zero_iff.1 hw).trans (hrρ i))
  · obtain ⟨t, w⟩ := x
    refine mem_iUnion.2 ⟨i, (toIcoMod Real.two_pi_pos 0 t, (r : ℂ) * Knot.radialShrink 1 w),
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le
        (Knot.norm_radialShrink_lt one_pos (by simp) _).le
    · show _ = T i (t, (r : ℂ) * Knot.radialShrink 1 w)
      refine T.apply_eq_iff.2 ⟨rfl, rfl, -toIcoDiv Real.two_pi_pos 0 t, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
      rw [zsmul_eq_mul] at h
      push_cast
      linarith

variable {L₀ : Link (𝓡 3) Y n} {T₀ : Tube L₀} {p q : Fin n → ℤ} {g : Y → M}
  {K : Link (𝓡 3) M k} {U : Tube K} {a b : Fin k → ℤ} {g₂ : M → P}

/-- **Two surgeries in a row.**  A surgery followed by a surgery along solid tori in the image of
the complement of its link, whose preimages miss its solid tori, is a surgery on the sum of the
first link and the preimage of the second. -/
theorem exists_surgeryMap_sum (hg : IsSurgeryMap oY T₀ p q oM g)
    (hg₂ : IsSurgeryMap oM U a b oP g₂) (hU : ∀ j x, ∃ y ∈ L₀.complement, g y = U j x)
    (hdisj : ∀ i x j x', T₀ i x ∈ L₀.complement → g (T₀ i x) ≠ U j x') :
    ∃ (L : Link (𝓡 3) Y (n + k)) (T : Tube L),
      IsSurgeryMap oY T (Fin.append p a) (Fin.append q b) oP (g₂ ∘ g) ∧
        (∀ i t, L (Fin.castAdd k i) t = L₀ i t) ∧
        ∀ j t, L (Fin.natAdd n j) t ∈ L₀.complement ∧ g (L (Fin.natAdd n j) t) = K j t := by
  have hsm := fun {x} (hx : x ∈ L₀.complement) => hg.contMDiffAt_preservesAt hx
  have hsm₂ := fun {x} (hx : x ∈ K.complement) => hg₂.contMDiffAt_preservesAt hx
  have hgi := hg.injOn
  have hgi₂ := hg₂.injOn
  have hUo := hg₂.2.1
  -- the solid tori of the second link in the first manifold
  have hpre : ∀ j, ∃ f : ℝ × ℂ → Y, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f ∧
      (∀ x, ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex)).PreservesAt oY f x) ∧ ∀ x, f x ∈ L₀.complement ∧ g
              (f x) = U j x := fun j => by
    obtain ⟨K₁, U₁, hU₁o, hU₁, -⟩ := exists_tube_of_maps (o := oM) (n := 1) (fun _ => U j)
      (fun _ => U.contMDiff_self j) (fun _ => hUo j) (fun _ => U.periodic j)
      fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, (U.injective h).2⟩
    obtain ⟨K', U', hU'o, hU'⟩ := hg.exists_tube_preimage U₁ hU₁o fun x => by
      rw [hU₁]; exact hU j x
    exact ⟨U' 0, U'.contMDiff_self 0, hU'o 0, fun x => by rw [← hU₁ 0 x]; exact hU' x⟩
  choose f hfs hfo hf using hpre
  obtain ⟨-, hT₀o, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  obtain ⟨hP, -, h₂, r₂, s₂, -, -, -, hhs₂, hho₂, hcov₂, hdet₂, hglue₂, hinj₂, hcore₂⟩ := hg₂
  have hne : ∀ i x j x', T₀ i x ≠ f j x' := fun i x j x' e =>
    hdisj i x j x' (e ▸ (hf j x').1) (e ▸ (hf j x').2)
  obtain ⟨L, T, hTo, hT, hL⟩ := exists_tube_of_maps (o := oY) (Fin.append (fun i => T₀ i) f)
    (Fin.addCases (fun i => by rw [Fin.append_left]; exact T₀.contMDiff_self i)
      (fun j => by rw [Fin.append_right]; exact hfs j))
    (Fin.addCases (fun i x => by rw [Fin.append_left]; exact hT₀o i x)
      (fun j x => by rw [Fin.append_right]; exact hfo j x))
    (Fin.addCases (fun i t w => by rw [Fin.append_left]; exact T₀.periodic i t w)
      (fun j t w => by
        rw [Fin.append_right]
        exact hgi (hf j _).1 (hf j _).1 (by rw [(hf j _).2, (hf j _).2, U.periodic])))
    (fun c c' u t w w' e => by
      induction c using Fin.addCases <;> induction c' using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right] at e
      · obtain ⟨e1, e2⟩ := T₀.injective e
        exact ⟨congrArg _ e1, e2⟩
      · exact absurd e (hne _ _ _ _)
      · exact absurd e.symm (hne _ _ _ _)
      · rename_i j j'
        have e' := congrArg g e
        rw [(hf j _).2, (hf j' _).2] at e'
        obtain ⟨e1, e2⟩ := U.injective e'
        exact ⟨congrArg _ e1, e2⟩)
  have hL₀ : ∀ i t, L (Fin.castAdd k i) t = L₀ i t := fun i t => by
    rw [hL, Fin.append_left, T₀.core]
  have hLK : ∀ j t, L (Fin.natAdd n j) t ∈ L₀.complement ∧ g (L (Fin.natAdd n j) t) = K j t :=
    fun j t => by
      rw [hL, Fin.append_right]
      exact ⟨(hf j _).1, (hf j _).2.trans (U.core j t)⟩
  have hmem : ∀ {y}, y ∈ L.complement ↔ y ∈ L₀.complement ∧ g y ∈ K.complement := by
    intro y
    simp only [Knot.Link.mem_complement]
    constructor
    · refine fun hy =>
        ⟨fun i t e => hy _ t (by rw [hL₀, e]), fun j t e => hy (Fin.natAdd n j) t ?_⟩
      refine hgi (hLK j t).1 ?_ ((hLK j t).2.trans e)
      exact (Knot.Link.mem_complement _ _).2 fun i t e => hy _ t (by rw [hL₀, e])
    · rintro ⟨h1, h2⟩
      refine Fin.addCases (fun i t e => h1 i t (by rw [← hL₀, e])) fun j t e => h2 j t ?_
      rw [← (hLK j t).2, e]
  have hexp : ∀ w : ℂ, w ≠ 0 →
      Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := fun w hw => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
      Complex.norm_mul_exp_arg_mul_I]
  have hsep : ∀ i z j x, h i z ≠ U j x := by
    rintro i ⟨t, w⟩ j x e
    rcases eq_or_ne w 0 with rfl | hw
    · exact hcore i t ⟨⟨_, (hf j x).1⟩, (hf j x).2.trans e.symm⟩
    · have hy := T₀.mem_complement i ((q i : ℝ) * w.arg + (s i : ℝ) * t)
        (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
          (((p i : ℝ) * w.arg + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I))
      have e1 := hglue i ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
      rw [hexp w hw] at e1
      exact hdisj i _ j x hy (e1.trans e)
  have hmemK : ∀ i z, h i z ∈ K.complement := fun i z => by
    rw [Knot.Link.mem_complement]
    intro j t e
    rw [← U.core] at e
    exact hsep i z j _ e.symm
  obtain ⟨hemb, hgs, hor⟩ := Manifold3.isOpenEmbedding_of_preservesAt (oY := oY) (oM := oP)
    (U := L.complement) (f := g₂ ∘ g)
    (fun x hx => (hsm₂ (hmem.1 hx).2).1.comp x (hsm (hmem.1 hx).1).1)
    (fun x hx => (hsm₂ (hmem.1 hx).2).2.comp (hsm (hmem.1 hx).1).2
      ((hsm₂ (hmem.1 hx).2).1.mdifferentiableAt (by simp))
      ((hsm (hmem.1 hx).1).1.mdifferentiableAt (by simp)))
    (fun x hx y hy e => hgi (hmem.1 hx).1 (hmem.1 hy).1
      (hgi₂ (hmem.1 hx).2 (hmem.1 hy).2 e))
  refine ⟨L, T, ⟨hP, hTo, Fin.append (fun i => g₂ ∘ h i) h₂, Fin.append r r₂, Fin.append s s₂,
    hemb, hgs, hor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hL₀, hLK⟩
  · refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact fun z => (hsm₂ (hmemK i z)).1.comp z (hhs i z)
    · rw [Fin.append_right]
      exact hhs₂ j
  · refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact fun z => (hsm₂ (hmemK i z)).2.comp (hho i z)
        ((hsm₂ (hmemK i z)).1.mdifferentiableAt (by simp))
        ((hhs i).mdifferentiableAt (by simp))
    · rw [Fin.append_right]
      exact hho₂ j
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov₂ ▸ mem_univ x : x ∈ _) with ⟨⟨m, hm⟩, rfl⟩ | hx
    · rcases (hcov ▸ mem_univ m : m ∈ _) with ⟨⟨y, hy⟩, rfl⟩ | hy
      · exact Or.inl ⟨⟨y, hmem.2 ⟨hy, hm⟩⟩, rfl⟩
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨Fin.castAdd k i, z, by simp⟩)
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨Fin.natAdd n j, z, by simp⟩)
  · refine Fin.addCases (fun i => ?_) fun j => ?_
    · simpa using hdet i
    · simpa using hdet₂ j
  · refine Fin.addCases (fun i y t u θ hy => ?_) fun j y t u θ hy => ?_
    · simp only [Fin.append_left, hT] at hy ⊢
      exact congrArg g₂ (hglue i ⟨y, (hmem.1 y.2).1⟩ t u θ hy)
    · simp only [Fin.append_right, hT] at hy ⊢
      refine hglue₂ j ⟨g y, (hmem.1 y.2).2⟩ t u θ ?_
      rw [← (hf j _).2, ← hy]
  · have hmix : ∀ i z j t w, g₂ (h i z) ≠ h₂ j (t, w) := by
      intro i z j t w e
      rcases eq_or_ne w 0 with rfl | hw
      · exact hcore₂ j t ⟨⟨_, hmemK i z⟩, e⟩
      · have hy := U.mem_complement j ((b j : ℝ) * w.arg + (s₂ j : ℝ) * t)
          (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
            (((a j : ℝ) * w.arg + (r₂ j : ℝ) * t : ℝ) : ℂ) * Complex.I))
        have e1 := hglue₂ j ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
        rw [hexp w hw] at e1
        exact hsep i z j _ (hgi₂ (hmemK i z) hy (e.trans e1.symm))
    intro c c' t t' w w' e
    induction c using Fin.addCases <;> induction c' using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, comp_apply] at e
    · obtain ⟨h1, h2⟩ := hinj _ _ _ _ _ _ (hgi₂ (hmemK _ _) (hmemK _ _) e)
      exact ⟨congrArg _ h1, h2⟩
    · exact absurd e (hmix _ _ _ _ _)
    · exact absurd e.symm (hmix _ _ _ _ _)
    · obtain ⟨h1, h2⟩ := hinj₂ _ _ _ _ _ _ e
      exact ⟨congrArg _ h1, h2⟩
  · refine Fin.addCases (fun i t => ?_) fun j t => ?_
    · rw [Fin.append_left]
      rintro ⟨y, e⟩
      exact hcore i t ⟨⟨y, (hmem.1 y.2).1⟩, hgi₂ (hmem.1 y.2).2 (hmemK i _) e⟩
    · rw [Fin.append_right]
      rintro ⟨y, e⟩
      exact hcore₂ j t ⟨⟨_, (hmem.1 y.2).2⟩, e⟩

end FieldTheoryResults.Orbifold

end
