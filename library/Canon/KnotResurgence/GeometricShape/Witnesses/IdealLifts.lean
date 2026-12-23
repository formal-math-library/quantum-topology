/-
The shapes of tetrahedra lifted with parabolic ideal vertices.
-/
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Links3.ThreeDIndex.EdgeHolonomy
import Canon.Lemmas.FurtherNotions.UnorderedGluing.OpenLifts
import Canon.Lemmas.FurtherProofs.StokesIntegrality.LiftedHolonomy
import Canon.Lemmas.FurtherProofs.StokesIntegrality.ParabolicLoops

/-!
# Tetrahedra lifted with parabolic ideal vertices

In a complete hyperbolic structure, let every open tetrahedron of an ideal triangulation have a lift
that tends to four different points at infinity, and let the elements of the group that fix one of
these points be parabolic.  Then the shapes of the four points solve the gluing and completeness
equations, and their developing map has the holonomy of the structure.  The lifts need not be
straight, and the ideal tetrahedra may be flat or negative.

## Main results

* `TuraevViro.GluedTetrahedra.IdealLifts.isCompleteShape_of_parabolic`: the equations.
* `TuraevViro.GluedTetrahedra.IdealLifts.exists_holonomy_of_tendsto`: the equations and the
  holonomy, from lifts with limits at infinity.
-/

noncomputable section

open Filter Function Hyperbolic Published3 Published3.IdealShapes Topology
open FurtherNotions.UnorderedGluing FurtherProofs.StokesIntegrality TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint

namespace TuraevViro.GluedTetrahedra.IdealLifts

attribute [local instance] sphereMoebiusAction

/-- A matrix of trace `± 2` that fixes two points at infinity acts trivially. -/
theorem coe_eq_one_of_fix {A : SL(2, ℂ)} (h : (A 0 0 + A 1 1) ^ 2 = 4) {p q : OnePoint ℂ}
    (hpq : p ≠ q) (hp : moebiusAtInfinity A p = p) (hq : moebiusAtInfinity A q = q) :
    (A : PSL(2, ℂ)) = 1 := by
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq p
  set C := G⁻¹ * A * G with hC
  have hfix : ∀ r, moebiusAtInfinity A r = r → moebiusAtInfinity C (moebiusAtInfinity G⁻¹ r) =
      moebiusAtInfinity G⁻¹ r := fun r hr => by
    rw [hC, moebiusAtInfinity_mul, ← moebiusAtInfinity_mul G, mul_inv_cancel, moebiusAtInfinity_one,
      moebiusAtInfinity_mul, hr]
  have h10 : C 1 0 = 0 := by
    have := hfix p hp
    rw [← hG, moebiusAtInfinity_inv_apply] at this
    exact OnePoint.smul_infty_eq_self_iff.1 this
  have hd : C 0 0 = C 1 1 :=
    diagonal_eq_of_trace_sq h10 ((congrArg (· ^ 2) (trace_conj G A)).trans h)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (c : OnePoint ℂ) = moebiusAtInfinity G⁻¹ q :=
    OnePoint.ne_infty_iff_exists.1 fun e => hpq (by
      rw [← hG, ← e, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one])
  have hdet := C.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : C 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have h01 : C 0 1 = 0 := by
    have e : Matrix.SpecialLinearGroup.toGL C • (c : OnePoint ℂ) = c := by
      have := hfix q hq
      rwa [← hc] at this
    rw [OnePoint.smul_some_eq_ite] at e
    simp [h10, h11, hd] at e
    rw [div_eq_iff h11] at e
    linear_combination e
  have hC1 : (C : PSL(2, ℂ)) = 1 := by
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨C 1 1, ?_, ?_⟩
    · rw [Fintype.card_fin, pow_two]
      exact (congrArg (· * C 1 1) hd).symm.trans hdet
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h01, hd]
  rw [show A = G * C * G⁻¹ by rw [hC]; group, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hC1,
    mul_one, ← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {Γ : Subgroup SL(2, ℂ)}

/-- The group element of a side has a matrix in the group. -/
theorem exists_coe_eq_sideHolonomy {A : T.Face → SL(2, ℂ)} (hA : ∀ f, A f ∈ Γ) (t : T.Tet)
    (b : Fin 4) : ∃ D ∈ Γ, (D : PSL(2, ℂ)) = sideHolonomy (fun f => (A f : PSL(2, ℂ))) t b := by
  rw [sideHolonomy]
  split_ifs
  exacts [⟨_, Γ.inv_mem (hA _), QuotientGroup.mk_inv _ _⟩, ⟨_, hA _, rfl⟩]

/-- Ideal tetrahedra that are glued by elements of a group with parabolic vertices close up around
every edge. -/
theorem deckHolonomy_eq_one_of_parabolic (hq : ∀ t, Injective (q t)) {A : T.Face → SL(2, ℂ)}
    (hA : ∀ f, A f ∈ Γ) (hglue : ∀ f, ∀ b ≠ (T.side (f, false)).2,
      (A f : PSL(2, ℂ)) • q (T.side (f, true)).1 (T.perm f b) = q (T.side (f, false)).1 b)
    (hpar : ∀ A ∈ Γ, ∀ t a, moebiusAtInfinity A (q t a) = q t a → (A 0 0 + A 1 1) ^ 2 = 4)
    (x : T.Tet × Equiv.Perm (Fin 4)) :
    deckHolonomy (fun f => (A f : PSL(2, ℂ))) x = 1 := by
  set deck : T.Face → PSL(2, ℂ) := fun f => A f
  have key : ∀ n, ∃ B ∈ Γ, (B : PSL(2, ℂ)) = ((List.range n).map fun i =>
      sideHolonomy deck ((turnAtEdge T)^[i] x).1 (((turnAtEdge T)^[i] x).2 2)).prod ∧
      ∀ c : Fin 2, (B : PSL(2, ℂ)) • q ((turnAtEdge T)^[n] x).1
        (((turnAtEdge T)^[n] x).2 (c.castLE (by decide))) = q x.1 (x.2 (c.castLE (by decide))) := by
    intro n
    induction n with
    | zero => exact ⟨1, Γ.one_mem, rfl, fun c => one_smul _ _⟩
    | succ n ih =>
      obtain ⟨B, hB, hBn, hfix⟩ := ih
      obtain ⟨D, hD, hDn⟩ :=
        exists_coe_eq_sideHolonomy hA ((turnAtEdge T)^[n] x).1 (((turnAtEdge T)^[n] x).2 2)
      refine ⟨B * D, Γ.mul_mem hB hD, ?_, fun c => ?_⟩
      · rw [List.prod_range_succ, QuotientGroup.mk_mul, hBn, hDn]
      · rw [iterate_succ_apply', QuotientGroup.mk_mul, mul_smul, hDn, ← hfix c]
        fin_cases c
        exacts [congrArg _ (sideHolonomy_smul hglue _ (a := ((turnAtEdge T)^[n] x).2 0)
          (((turnAtEdge T)^[n] x).2.injective.ne (by decide))),
          congrArg _ (sideHolonomy_smul hglue _ (a := ((turnAtEdge T)^[n] x).2 1)
            (((turnAtEdge T)^[n] x).2.injective.ne (by decide)))]
  obtain ⟨B, hB, hBn, hfix⟩ := key (minimalPeriod (turnAtEdge T) x)
  rw [iterate_minimalPeriod] at hfix
  rw [deckHolonomy, ← hBn]
  exact coe_eq_one_of_fix (hpar B hB _ _ (hfix 0)) ((hq x.1).ne (x.2.injective.ne (by decide)))
    (hfix 0) (hfix 1)

/-- **Ideal tetrahedra that are glued by elements of a group with parabolic vertices have complete
shapes.**  They may have any orientation and may be flat. -/
theorem isCompleteShape_of_parabolic (hT : T.IsOrientedIdeal) (hq : ∀ t, Injective (q t))
    (hface : ∀ f, ∃ A ∈ Γ, ∀ b ≠ (T.side (f, false)).2,
      moebiusAtInfinity A (q (T.side (f, false)).1 b) = q (T.side (f, true)).1 (T.perm f b))
    (hpar : ∀ A ∈ Γ, ∀ t a, moebiusAtInfinity A (q t a) = q t a → (A 0 0 + A 1 1) ^ 2 = 4) :
    T.IsCompleteShape fun t => shapeParameter (q t) := by
  choose A hA hAq using hface
  have hglue : ∀ f, ∀ b ≠ (T.side (f, false)).2, ((A f)⁻¹ : PSL(2, ℂ)) •
      q (T.side (f, true)).1 (T.perm f b) = q (T.side (f, false)).1 b := fun f b hb =>
    inv_smul_eq_iff.2 (hAq f b hb).symm
  have hdeck := deckHolonomy_eq_one_of_parabolic hq (A := fun f => (A f)⁻¹)
    (fun f => Γ.inv_mem (hA f)) hglue hpar
  choose g hg using fun t => exists_moebius_eq_infty_zero_one (q t) ((hq t).ne (by decide))
    ((hq t).ne (by decide)) ((hq t).ne (by decide)) ((hq t).ne (by decide))
  have hg' : ∀ t a, moebiusAtInfinity (g t)⁻¹ (idealVertices (shapeParameter (q t)) a) = q t a :=
    fun t a => by
      rw [← moebiusAtInfinity_inv_apply (g t) (q t a)]
      exact congrArg _ (congrFun (hg t) a).symm
  have hi : ∀ t, Injective (idealVertices (shapeParameter (q t))) := fun t a b e =>
    hq t ((hg' t a).symm.trans ((congrArg _ e).trans (hg' t b)))
  have h0 : ∀ t, shapeParameter (q t) ≠ 0 := fun t e =>
    (hi t).ne (show (3 : Fin 4) ≠ 1 by decide) (congrArg ((↑) : ℂ → OnePoint ℂ) e)
  have h1 : ∀ t, shapeParameter (q t) ≠ 1 := fun t e =>
    (hi t).ne (show (3 : Fin 4) ≠ 2 by decide) (congrArg ((↑) : ℂ → OnePoint ℂ) e)
  refine ⟨hT, fun t => ⟨h0 t, h1 t⟩, (deckHolonomy_eq_one_iff hT hq hglue).1 hdeck, fun L =>
    holonomy_eq_one_of_parabolic (g := fun t => (g t)⁻¹) (Γ := Γ) hT h0 h1 (fun t b => ?_)
      (fun B hB t a h => ?_) L⟩
  · obtain ⟨B, hB, e⟩ := exists_coe_eq_sideHolonomy (fun f => Γ.inv_mem (hA f)) t b
    refine ⟨B, hB, fun a ha => ?_⟩
    rw [moebiusAtInfinity_mul, hg', hg']
    exact (congrArg (· • q _ _) e).trans (sideHolonomy_smul hglue t ha)
  · rw [moebiusAtInfinity_mul, hg'] at h
    exact hpar B hB t a h

variable {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace}

/-- Points of the side opposite to one vertex that tend to the truncation triangle at another. -/
theorem exists_tendsto_side {a b : Fin 4} (hab : b ≠ a) :
    ∃ (y : Fin 4 → ℝ) (x : ℕ → OpenTruncated), y ∈ stdSimplex ℝ (Fin 4) ∧ y b = 2 / 3 ∧
      (∀ n, (x n).1 a = 0) ∧ Tendsto (fun n => (x n).1) atTop (𝓝 y) := by
  let p : ℝ → Fin 4 → ℝ := fun s c => if c = a then 0 else if c = b then 2 / 3 - s / 3 else
    1 / 6 + s / 6
  have hp : ∀ s, 0 ≤ s → s ≤ 1 → p s ∈ stdSimplex ℝ (Fin 4) := fun s h0 h1 => by
    refine ⟨fun c => ?_, ?_⟩
    · simp only [p]
      split_ifs <;> linarith
    · fin_cases a <;> fin_cases b <;> simp [p, Fin.sum_univ_four] at hab ⊢ <;> ring
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
  refine ⟨p 0, fun n => ⟨p (1 / ((n : ℝ) + 1)), hp _ (hn n).1.le (hn n).2, fun c => ?_⟩,
    hp 0 le_rfl zero_le_one, by simp [p, hab], fun n => by simp [p], ?_⟩
  · have := hn n
    simp only [p]
    split_ifs <;> linarith
  · have hc : Continuous p := continuous_pi fun c => by
      simp only [p]
      split_ifs <;> fun_prop
    exact (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Lifts of the open tetrahedra with ideal vertices are glued by elements of the group. -/
theorem isLifted_of_tendsto (hS : S.Γ ≤ orientationPreserving) (hstr : ∀ t, Continuous (str t))
    (hproj : ∀ t x, S.proj (str t x) = interiorPoint hI t x)
    (hlim : ∀ t a, ∀ y ∈ stdSimplex ℝ (Fin 4), y a = 2 / 3 →
      Tendsto (str t) (comap Subtype.val (𝓝 y)) (idealNhds (q t a))) : IsLifted hI S str q := by
  refine ⟨hstr, hproj, fun f => ?_⟩
  set t := (T.side (f, false)).1
  set a := (T.side (f, false)).2
  set t' := (T.side (f, true)).1
  have hglue : ∀ x : OpenTruncated, x.1 a = 0 →
      interiorPoint hI t x = interiorPoint hI t' (permTruncated (T.perm f) x) := fun x hx =>
    (interiorPoint_eq_iff hI).2 (.rel _ _ ⟨f, rfl, hx, rfl, rfl⟩)
  have ha1 : (sidePoint a 1).1 a = 0 := by simp [sidePoint, towardsSide]
  obtain ⟨κ, hκ, hκe⟩ := S.proj_eq_iff_exists_mem.1
    (show S.proj (str t (sidePoint a 1)) =
        S.proj (str t' (permTruncated (T.perm f) (sidePoint a 1))) by
      rw [hproj, hproj, hglue _ ha1])
  obtain ⟨A, rfl⟩ := hS hκ
  have hmap : ∀ x : OpenTruncated, x.1 a = 0 →
      moebius A (str t x) = str t' (permTruncated (T.perm f) x) := fun x hx =>
    S.proj_isQuotientCoveringMap.isCoveringMap.eqOn_of_comp_eqOn (isPreconnected_side a)
      ((moebius A).continuous.comp (hstr t)).continuousOn
      ((hstr t').comp (continuous_permTruncated (T.perm f))).continuousOn
      (fun y hy => by
        show S.proj (moebius A (str t y)) = S.proj (str t' (permTruncated (T.perm f) y))
        rw [S.proj_apply_of_mem hκ, hproj, hproj, hglue y hy]) ha1 hκe hx
  refine ⟨A, hκ, hmap, fun b hb => ?_⟩
  obtain ⟨y, x, hy, hyb, hxa, hx⟩ := exists_tendsto_side hb
  have h1 := (tendsto_smul_idealNhds A (q t b)).comp
    ((hlim t b y hy hyb).comp (tendsto_comap_iff.2 hx))
  have hx' : Tendsto (fun n => (permTruncated (T.perm f) (x n)).1) atTop
      (𝓝 (y ∘ (T.perm f).symm)) :=
    ((continuous_pi fun c => continuous_apply ((T.perm f).symm c)).tendsto y).comp hx
  have h2 := (hlim t' (T.perm f b) (y ∘ (T.perm f).symm) ⟨fun _ => hy.1 _,
    (Equiv.sum_comp (T.perm f).symm y).trans hy.2⟩ (by simpa using hyb)).comp
      (tendsto_comap_iff.2 hx')
  exact eq_of_tendsto_idealNhds h1 (h2.congr fun n => (hmap (x n) (hxa n)).symm)

/-- **Lifts with parabolic ideal vertices have the shapes of the structure**: these solve all the
equations and develop with the holonomy of the structure. -/
theorem exists_holonomy_of_tendsto (hT : T.IsOrientedIdeal) (hS : S.Γ ≤ orientationPreserving)
    (hstr : ∀ t, Continuous (str t)) (hproj : ∀ t x, S.proj (str t x) = interiorPoint hI t x)
    (hlim : ∀ t a, ∀ y ∈ stdSimplex ℝ (Fin 4), y a = 2 / 3 →
      Tendsto (str t) (comap Subtype.val (𝓝 y)) (idealNhds (q t a)))
    (hq : ∀ t, Injective (q t)) (hpar : ∀ A : SL(2, ℂ), moebius A ∈ S.Γ → ∀ t a,
      moebiusAtInfinity A (q t a) = q t a → (A 0 0 + A 1 1) ^ 2 = 4) :
    T.IsCompleteShape (fun t => shapeParameter (q t)) ∧ ∃ (x₀ : InteriorSpace T)
      (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)) ∧
        T.HasDevelopingHolonomy (fun t => shapeParameter (q t)) ρ := by
  have hL := isLifted_of_tendsto hS hstr hproj hlim
  have hz := isCompleteShape_of_parabolic (Γ := S.Γ.comap moebius) hT hq
    (fun f => (hL.face f).imp fun A h => ⟨h.1, h.2.2⟩) hpar
  choose g hg using fun t => exists_moebius_eq_infty_zero_one (q t) ((hq t).ne (by decide))
    ((hq t).ne (by decide)) ((hq t).ne (by decide)) ((hq t).ne (by decide))
  have hg' : ∀ t a, moebiusAtInfinity (g t)⁻¹ (idealVertices (shapeParameter (q t)) a) = q t a :=
    fun t a => by
      rw [← moebiusAtInfinity_inv_apply (g t) (q t a)]
      exact congrArg _ (congrFun (hg t) a).symm
  refine ⟨hz, exists_hasDevelopingHolonomy_of_lifts (hI := hI) (g := fun t => (g t)⁻¹) hS hstr hproj
    hz.2.1 fun f => ?_⟩
  obtain ⟨A, hA, hx, hb⟩ := hL.face f
  exact ⟨A, hA, hx, fun b h => by rw [moebiusAtInfinity_mul, hg', hg', hb b h]⟩

end TuraevViro.GluedTetrahedra.IdealLifts

end
