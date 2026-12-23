/-
A leg that is straightened in a short window is a leg of a piece.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.RayReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.SquareChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.StraightRun
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Reading

/-!
# Straightened legs as legs of pieces

A ribbon of a graph is read in a tetrahedron as the trace of a leg from the square of a coupon.
When the ribbon is straightened in a window at the coupon that is short enough, the straightened
ribbon is read as a leg of a piece on the square with rows run anew, and outside the window as
before.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.targetPath`: the path in the square to a port.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_window_leg`: the leg of the piece.
-/

open Set Filter Function RibbonGraphB DGGPR DefectTQFT DefectTQFT.DualModel
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The place along each row of the path to the port of the leg `j` in a square with rows run by
`h`, the rows read in the other order when `pos` is false. -/
def targetPath (h : ℝ × ℝ → ℝ) (pos : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  h (port j, if pos then t else 1 - t)

/-- The side of a leg of a tetrahedron: the base of the coupon at which it starts. -/
theorem rowFlip_level (pos : Bool) (j : Fin 4) (x z : ℝ) :
    rowFlip pos (x, level (pos == isUpper j), z) = (x, level (isUpper j), z) := by
  cases pos <;> cases isUpper j <;> simp [rowFlip, level]

/-- Differences of flipped points. -/
theorem rowFlip_sub (pos : Bool) (x y : ℝ × ℝ × ℝ) :
    rowFlip pos x - rowFlip pos y =
      ((x - y).1, (if pos then 1 else -1) * (x - y).2.1, (x - y).2.2) := by
  cases pos <;> simp [rowFlip, Prod.ext_iff]

/-- The flip of vectors is the differential of the flip of rows. -/
theorem fderiv_rowFlip (pos : Bool) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (rowFlip pos) x v = (v.1, (if pos then 1 else -1) * v.2.1, v.2.2) := by
  rw [(hasFDerivAt_rowFlip pos x).fderiv]
  cases pos <;> simp [outward]

/-- A change of the vectors by positive factors and multiples of the velocity keeps directions. -/
theorem pointRays_rescale {C : Type u} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ : ℝ × ℝ × ℝ → X} {p v f : ℝ × ℝ × ℝ}
    (col : C) {o μ b : ℝ} (c : ℝ) (ho : o ≠ 0) (hμ : 0 < μ) (hb : 0 < b) :
    pointRays φ p (o • μ • v) (b • f + c • v) col = pointRays φ p (o • v) f col := by
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p
  refine pointRays_eq col hμ hb (c := c / o) rfl ?_ ?_
  · show D (o • μ • v) = μ • D (o • v)
    rw [smul_comm, map_smul]
  · show D (b • f + c • v) = b • D f + (c / o) • D (o • v)
    rw [map_add, map_smul, map_smul, map_smul, smul_smul, div_mul_cancel₀ c ho]

variable {C : Type u} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {φ ψ : ℝ × ℝ × ℝ → X} {N₀ O : Set (ℝ × ℝ × ℝ)} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {h : ℝ × ℝ → ℝ}
  {j : Fin 4} {pos : Bool} {γ f : ℝ → ℝ × ℝ × ℝ} {S F : ℝ → ℝ × ℝ × ℝ} {θ : ℝ → ℝ} {b ρ₀ : ℝ}
  {col : C}

/-- **A ribbon straightened in a short window is read as a leg of a piece.** -/
theorem exists_window_leg (hκ : ContDiff ℝ ∞ κ) (hh : IsRowMap h) (hN₀ : IsOpen N₀)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ψ N₀)
    (hmemO : (targetPath h pos j (level (pos == isUpper j)), level (pos == isUpper j), (0 : ℝ)) ∈ O)
    (hlocal : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ
      (prism κ (rowFlip pos x)))
    (hview : ∀ x ∈ O, ∀ q ∈ unitSquare, frontView (prism κ (rowFlip pos x)) = frontView (κ q) →
      q = ((rowFlip pos x).1, (rowFlip pos x).2.1))
    (hγ : ContDiff ℝ ∞ γ) (hf : ContDiff ℝ ∞ f) (htr : IsLegTrace (κ '' unitSquare) j 1 γ f)
    (hfin : ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u)
    (hport : γ 0 = κ (rowMap h (portPoint j))) (hS : ContDiff ℝ ∞ S)
    (hS0 : S 0 ∈ N₀) (hθc : ContinuousOn θ (Icc 0 1)) (hθm : StrictMonoOn θ (Icc 0 1))
    (hθ0 : θ 0 = 0)
    (hshown : ∀ u ∈ Ico (0 : ℝ) 1,
      pointRays ψ (S (θ u)) (outward (pos == isUpper j) • deriv S (θ u)) (F (θ u)) col =
        pointRays φ (γ u) (outward (pos == isUpper j) • deriv γ u) (f u) col)
    (hb : 0 < b)
    (htan : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (S 0) (deriv S 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      b • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun x => φ (prism κ (rowFlip pos x)))
        (targetPath h pos j (level (pos == isUpper j)), level (pos == isUpper j), 0)
        (outward (pos == isUpper j) * deriv (targetPath h pos j) (level (pos == isUpper j)),
          outward (pos == isUpper j), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))))
    (hρ₀ : ∃ β > (0 : ℝ), ∃ c : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (S 0) (F 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      β • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun x => φ (prism κ (rowFlip pos x)))
          (targetPath h pos j (level (pos == isUpper j)), level (pos == isUpper j), 0)
          (ρ₀, (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) +
        c • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun x => φ (prism κ (rowFlip pos x)))
          (targetPath h pos j (level (pos == isUpper j)), level (pos == isUpper j), 0)
          (outward (pos == isUpper j) * deriv (targetPath h pos j) (level (pos == isUpper j)),
            outward (pos == isUpper j), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) :
    ∃ ε > (0 : ℝ), ∀ (S' F' : ℝ → ℝ × ℝ × ℝ) (w : ℝ), ContDiff ℝ ∞ S' → ContDiff ℝ ∞ F' →
      w ∈ Ioo 0 ε → S' 0 = S 0 →
      (∀ l ∈ Icc 0 (θ 1), w < l → S' =ᶠ[𝓝 l] S ∧ F' =ᶠ[𝓝 l] F) →
      (∀ l ∈ Icc 0 w, S' l ∈ N₀) →
      Germs.IsReadStraight ψ (fun x => φ (prism κ (rowFlip pos x))) O (pos == isUpper j)
        (targetPath h pos j) b ρ₀ ε w S' F' →
      ∃ (γ' f' : ℝ → ℝ × ℝ × ℝ) (θ' : ℝ → ℝ), IsPieceLeg (κ ∘ rowMap h) j γ' f' ∧
        ContinuousOn θ' (Icc 0 1) ∧ StrictMonoOn θ' (Icc 0 1) ∧ θ' 0 = 0 ∧ θ' 1 = θ 1 ∧
        ∀ u ∈ Ico (0 : ℝ) 1,
          pointRays ψ (S' (θ' u)) (outward (pos == isUpper j) • deriv S' (θ' u)) (F' (θ' u)) col =
            pointRays φ (γ' u) (outward (pos == isUpper j) • deriv γ' u) (f' u) col ∧
          γ' u ∈ γ '' Ico 0 1 ∪ (fun x => prism κ (rowFlip pos x)) '' O := by
  set top := pos == isUpper j with htop
  set η := targetPath h pos j with hηdef
  set o := outward top with hodef
  set σ : ℝ := if pos then 1 else -1 with hσdef
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => prism κ (rowFlip pos x) with hPdef
  set x₀ : ℝ × ℝ × ℝ := (η (level top), level top, 0) with hx₀
  set t₀ : ℝ × ℝ × ℝ := (o * deriv η (level top), o, 0) with ht₀
  have ho1 : o = 1 ∨ o = -1 := by
    simp only [hodef, outward]
    split_ifs <;> simp
  have ho2 : o * o = 1 := by rcases ho1 with e | e <;> rw [e] <;> norm_num
  have ho : o ≠ 0 := left_ne_zero_of_mul_eq_one ho2
  have hou : σ * o = outward (isUpper j) := by
    simp only [hσdef, hodef, htop]
    cases pos <;> cases isUpper j <;> simp [outward]
  have hσ : σ ≠ 0 ∧ |σ| = 1 := by cases pos <;> simp [hσdef]
  have hPs : ContDiff ℝ ∞ P := (contDiff_prism hκ).comp (contDiff_rowFlip pos)
  have hDP : ∀ x v, fderiv ℝ P x v =
      fderiv ℝ (prism κ) (rowFlip pos x) (v.1, σ * v.2.1, v.2.2) := fun x v => by
    rw [show P = prism κ ∘ rowFlip pos from rfl,
      fderiv_comp x ((contDiff_prism hκ).differentiable (by simp) _)
        ((contDiff_rowFlip pos).differentiable (by simp) x), ContinuousLinearMap.comp_apply,
      fderiv_rowFlip]
  have hχ : ∀ x ∈ O, ∀ v,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun x => φ (P x)) x v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (P x) (fderiv ℝ P x v) := fun x hx v => by
    rw [show (fun x => φ (P x)) = φ ∘ P from rfl, mfderiv_comp x (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      ((hlocal x hx).mdifferentiableAt (by simp))
      (hPs.differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  set m₀ : ℝ × ℝ × ℝ := (h (portPoint j), level (isUpper j), 0) with hm₀
  have hm₀x : rowFlip pos x₀ = m₀ := by
    rw [hx₀, htop, rowFlip_level, hm₀, hηdef, targetPath]
    simp only [Prod.mk.injEq, and_true]
    rw [portPoint]
    congr 2
    cases pos <;> cases isUpper j <;> simp [level]
  have hP₀ : P x₀ = γ 0 := by
    show prism κ (rowFlip pos x₀) = γ 0
    rw [hm₀x, hport]
    simp [prism, hm₀, rowMap, portPoint]
  set d₀ : ℝ × ℝ × ℝ := b • (t₀.1, σ * t₀.2.1, t₀.2.2) with hd₀
  -- the reading at the port
  have h0 := hshown 0 (left_mem_Ico.2 zero_lt_one)
  obtain ⟨he0, -⟩ := exists_of_pointRays_eq h0
  rw [hθ0] at he0
  obtain ⟨Ω, V, R, hΩ, hγΩ, hΩinj, hinj, hV, hSV, hVN, hVmem, hR, hread⟩ :=
    exists_rayReading (hP₀ ▸ hlocal x₀ hmemO) hN₀ hψ hS0 he0
  let A : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun z =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z
  let B : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun z =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ z
  have hinjA : ∀ z ∈ Ω, Injective (A z) := hinj
  have hAB : ∀ y ∈ V, ∀ v, B y v = A (R y) (fderiv ℝ R y v) := fun y hy => (hread y hy).2.2
  have hcomp : ∀ (S : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ S → ∀ l, S l ∈ V →
      HasDerivAt (R ∘ S) (fderiv ℝ R (S l) (deriv S l)) l := fun S hS l hl =>
    ((hR.contDiffAt (hV.mem_nhds hl)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l
      (hS.differentiable (by simp) l).hasDerivAt
  have hoo : ∀ v : ℝ × ℝ × ℝ, o • o • v = v := fun v => by
    rw [smul_smul, ho2, one_smul]
  -- the old leg read in the tetrahedron
  have hrel : ∀ u ∈ Ico (0 : ℝ) 1, S (θ u) ∈ V → γ u ∈ Ω → γ u = R (S (θ u)) ∧
      ∃ μ > (0 : ℝ), ∃ b' > (0 : ℝ), ∃ c : ℝ,
        fderiv ℝ R (S (θ u)) (deriv S (θ u)) = μ • deriv γ u ∧
        fderiv ℝ R (S (θ u)) (F (θ u)) = b' • f u + c • deriv γ u := fun u hu hSu hγu => by
    obtain ⟨hp, μ, hμ, b', hb', c, hv, hn⟩ :=
      exists_of_pointRays_eq (pointRays_scale ho (hshown u hu))
    simp only [hoo] at hv hn
    obtain ⟨hRΩ, hRψ, -⟩ := hread _ hSu
    have e : γ u = R (S (θ u)) := hΩinj hγu hRΩ (hp.symm.trans hRψ.symm)
    refine ⟨e, μ, hμ, b', hb', c, hinjA _ hRΩ ?_, hinjA _ hRΩ ?_⟩
    · rw [← hAB _ hSu, map_smul]
      rw [← e]
      exact hv
    · rw [← hAB _ hSu, map_add, map_smul, map_smul]
      rw [← e]
      exact hn
  have hθt : Tendsto θ (𝓝[≥] 0) (𝓝 0) := by
    have := (hθc 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rwa [hθ0, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at this
  have hI : IsOpen (S ⁻¹' V) := hV.preimage hS.continuous
  have hI0 : (0 : ℝ) ∈ S ⁻¹' V := hSV
  have hγap : ∀ u ∈ Icc (0 : ℝ) 1, ((legVector j).symm (deriv γ u)).2.2 < 0 := fun u hu => by
    have hc : ContDiff ℝ ∞ fun v => legCoord j (γ v) := (contDiff_legCoord j).comp hγ
    rw [← deriv_legCoord_comp j (hγ.differentiable (by simp) u),
      ← (hc.differentiable (by simp) u).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
    exact htr.approach u hu
  have hG : ∀ (γ : ℝ → ℝ × ℝ × ℝ) v l, HasDerivAt γ v l →
      HasDerivAt (fun x => (legCoord j (γ x)).2.2) ((legVector j).symm v).2.2 l := fun γ v l hd =>
    ((hasFDerivAt_legCoord j (γ l)).comp_hasDerivAt l hd).snd.snd
  have hgood : ∀ᶠ u in 𝓝[≥] (0 : ℝ), u ∈ Ico (0 : ℝ) 1 ∧ S (θ u) ∈ V ∧ γ u ∈ Ω :=
    (Eventually.and (Ico_mem_nhdsGE zero_lt_one) ((hθt.eventually (hI.mem_nhds hI0)).and
      (nhdsWithin_le_nhds (hγ.continuous.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hγΩ)))))
  obtain ⟨e00, μ₀, hμ₀, b₀, hb₀, c₀, hg0, hn0⟩ :=
    hrel 0 (left_mem_Ico.2 zero_lt_one) (by rwa [hθ0]) hγΩ
  rw [hθ0] at e00 hg0 hn0
  have hG0 : deriv (fun l => (legCoord j (R (S l))).2.2) 0 < 0 := by
    rw [show deriv (fun l => (legCoord j (R (S l))).2.2) 0 = _ from
      (hG _ _ 0 (hcomp S hS 0 hSV)).deriv, hg0, map_smul]
    exact mul_neg_of_pos_of_neg hμ₀ (hγap 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ϑ, hϑ, hϑ0, hϑ', hϑθ⟩ := exists_reparametrisation
    (G := fun l => (legCoord j (R (S l))).2.2) (H := fun u => (legCoord j (γ u)).2.2) hI hI0
    (((contDiff_legCoord j).snd.snd).comp_contDiffOn
      (hR.comp hS.contDiffOn fun l hl => hl))
    ((contDiff_legCoord j).comp hγ).snd.snd hG0
    (by
      rw [(hG γ _ 0 (hγ.differentiable (by simp) 0).hasDerivAt).deriv]
      exact hγap 0 ⟨le_rfl, zero_le_one⟩) hθt
    (hgood.mono fun u hu => by rw [(hrel u hu.1 hu.2.1 hu.2.2).1])
  obtain ⟨u₂, hu₂, hu₂s⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hgood.and (hϑθ.and
    (nhdsWithin_le_nhds ((hϑ.continuous_deriv (by simp)).continuousAt.eventually_const_lt hϑ'))))
  replace hu₂ : 0 < u₂ := hu₂
  have hu₂1 : u₂ < 1 := (hu₂s ⟨hu₂.le, le_rfl⟩).1.1.2
  have hsm : ∀ u ∈ Icc 0 u₂, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hu₂1.le⟩
  -- the data at the port
  have hA0 : ∀ v, B (S 0) v = A (γ 0) (fderiv ℝ R (S 0) v) := fun v => by rw [hAB _ hSV, e00]
  have hgd₀ : μ₀ • deriv γ 0 = fderiv ℝ (prism κ) m₀ d₀ := by
    refine hinjA _ hγΩ ?_
    have e := (hχ x₀ hmemO t₀).symm
    rw [hP₀] at e
    have e' : b • A (γ 0) (fderiv ℝ P x₀ t₀) = A (γ 0) (μ₀ • deriv γ 0) := by
      rw [← hg0]
      exact ((congrArg (b • ·) e).trans htan.symm).trans (hA0 _)
    rw [← e', ← map_smul, hDP, hm₀x, ← map_smul (fderiv ℝ (prism κ) m₀) b, hd₀]
  have hfr0 := htr.framed 0 ⟨le_rfl, zero_lt_one⟩
  have hdw0 : derivWithin (fun v => legCoord j (γ v)) (Icc 0 1) 0 =
      (legVector j).symm (deriv γ 0) :=
    ((((contDiff_legCoord j).comp hγ).differentiable (by simp) 0).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)).trans
        (deriv_legCoord_comp j (hγ.differentiable (by simp) 0))
  rw [hdw0, (hasFDerivAt_legCoord j _).fderiv, ContinuousLinearEquiv.coe_coe] at hfr0
  have hup0 := htr.frontUp
  rw [hdw0] at hup0
  obtain ⟨β, hβ, c₁, hρ⟩ := hρ₀
  have hn₀ : b₀ • f 0 + c₀ • deriv γ 0 =
      β • fderiv ℝ (prism κ) m₀ (ρ₀, 0, 1) + (c₁ / b) • fderiv ℝ (prism κ) m₀ d₀ := by
    refine hinjA _ hγΩ ?_
    have e1 := hχ x₀ hmemO (ρ₀, 0, 1)
    have e2 := hχ x₀ hmemO t₀
    rw [hP₀] at e1 e2
    have e' : B (S 0) (F 0) = β • A (γ 0) (fderiv ℝ P x₀ (ρ₀, 0, 1)) +
        c₁ • A (γ 0) (fderiv ℝ P x₀ t₀) :=
      hρ.trans (congrArg₂ (fun a b => β • a + c₁ • b) e1 e2)
    rw [← hn0, ← hA0, e', map_add, map_smul, map_smul, hDP, hDP, hm₀x, hd₀,
      map_smul, map_smul, smul_smul (c₁ / b), div_mul_cancel₀ c₁ hb.ne']
    simp
  have happ₀ : ((legVector j).symm (fderiv ℝ (prism κ) m₀ d₀)).2.2 < 0 := by
    rw [← hgd₀, map_smul]
    exact mul_neg_of_pos_of_neg hμ₀ (hγap 0 ⟨le_rfl, zero_le_one⟩)
  have hprism₀ : prism κ m₀ = γ 0 := by
    rw [← hP₀, ← hm₀x]
  obtain ⟨ε₁, hε₁, hnear⟩ := exists_near_port hκ (j := j) (m₀ := m₀) (d₀ := d₀) (ρ₀ := ρ₀)
    (hprism₀ ▸ htr.mem 0 ⟨le_rfl, zero_lt_one⟩)
    (hprism₀ ▸ htr.quarter 0 ⟨le_rfl, zero_le_one⟩) happ₀
    (by
      rw [← hgd₀, map_smul]
      refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hμ₀ hup0)
      simp [det3]
      ring)
    (by
      have e : fderiv ℝ (prism κ) m₀ (ρ₀, 0, 1) =
          (b₀ / β) • f 0 + ((c₀ - c₁ / b * μ₀) / β) • deriv γ 0 := by
        have := congrArg (fun v => β⁻¹ • v) hn₀
        rw [← hgd₀] at this
        rw [← sub_eq_zero] at this ⊢
        rw [← neg_eq_zero, ← this]
        match_scalars <;> field_simp
      rw [e, ← hgd₀, map_smul, map_add, map_smul, map_smul, det3_rescale, mul_left_comm]
      exact mul_neg_of_pos_of_neg (mul_pos hμ₀ (div_pos hb₀ hβ)) hfr0)
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 (hΩ.preimage hPs.continuous) x₀
    (show P x₀ ∈ Ω by rw [hP₀]; exact hγΩ)
  set u₁ := u₂ / 3 with hu₁
  have hθu₁ : 0 < θ u₁ := hθ0 ▸ hθm ⟨le_rfl, zero_le_one⟩ (hsm u₁ ⟨by positivity, by
    rw [hu₁]; linarith⟩) (by positivity)
  refine ⟨min (min ε₁ δ) (min (θ u₁) b), lt_min (lt_min hε₁ hδ) (lt_min hθu₁ hb),
    fun S' F' w hS' hF' hw hS'0 hagree hS'N hstraight => ?_⟩
  obtain ⟨⟨hε1, hεδ⟩, hεθ, hεb⟩ :
      (min (min ε₁ δ) (min (θ u₁) b) ≤ ε₁ ∧ min (min ε₁ δ) (min (θ u₁) b) ≤ δ) ∧
      min (min ε₁ δ) (min (θ u₁) b) ≤ θ u₁ ∧ min (min ε₁ δ) (min (θ u₁) b) ≤ b :=
    ⟨⟨min_le_of_left_le (min_le_left _ _), min_le_of_left_le (min_le_right _ _)⟩,
      min_le_of_right_le (min_le_left _ _), min_le_of_right_le (min_le_right _ _)⟩
  obtain ⟨N, hN, hwin, e, he, hew, k, hk, hfront⟩ := hstraight
  -- the new ribbon in the window
  have hwindow : ∀ l ∈ Icc 0 w, S' l ∈ V ∧ R (S' l) = P (N l) ∧ P (N l) ∈ Ω := fun l hl => by
    obtain ⟨hmO, hφl, -, hn1, -⟩ := hwin l hl
    have hPΩ : P (N l) ∈ Ω := hδΩ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hn1.trans_le hεδ)
    have hSV' : S' l ∈ V := hVmem _ (hS'N l hl) ⟨_, hPΩ, hφl.symm⟩
    obtain ⟨hRΩ, hRψ, -⟩ := hread _ hSV'
    exact ⟨hSV', hΩinj hRΩ hPΩ (hRψ.trans hφl), hPΩ⟩
  have hW : IsOpen (ϑ ⁻¹' (S' ⁻¹' V)) := (hV.preimage hS'.continuous).preimage hϑ.continuous
  have hθϑ : ∀ u ∈ Icc 0 u₂, θ u = ϑ u ∧ ϑ u ∈ Icc 0 (θ 1) ∧ γ u = R (S (ϑ u)) ∧ 0 < deriv ϑ u :=
    fun u hu => by
    obtain ⟨⟨hu1, hSu, hγu⟩, hθu, hd⟩ := hu₂s hu
    refine ⟨hθu, hθu ▸ ⟨hθ0 ▸ hθm.monotoneOn ⟨le_rfl, zero_le_one⟩ (hsm u hu) hu.1,
      hθm.monotoneOn (hsm u hu) ⟨zero_le_one, le_rfl⟩ (hsm u hu).2⟩, ?_, hd⟩
    rw [← hθu]
    exact (hrel u hu1 hSu hγu).1
  have hWI : Icc 0 u₂ ⊆ ϑ ⁻¹' (S' ⁻¹' V) := fun u hu => by
    show S' (ϑ u) ∈ V
    obtain ⟨hθu, hm, -, -⟩ := hθϑ u hu
    rcases le_or_gt (ϑ u) w with hle | hlt
    · exact (hwindow _ ⟨hm.1, hle⟩).1
    · rw [(hagree _ hm hlt).1.self_of_nhds, ← hθu]
      exact (hu₂s hu).1.2.1
  have hRϑ : ContDiffOn ℝ ∞ (fun u => R (S' (ϑ u))) (ϑ ⁻¹' (S' ⁻¹' V)) :=
    hR.comp (hS'.comp hϑ).contDiffOn fun u hu => hu
  have hnϑ : ContDiffOn ℝ ∞ (fun u => fderiv ℝ R (S' (ϑ u)) (F' (ϑ u)))
      (ϑ ⁻¹' (S' ⁻¹' V)) :=
    ((hR.fderiv_of_isOpen hV (by simp)).comp (hS'.comp hϑ).contDiffOn fun u hu => hu).clm_apply
      (hF'.comp hϑ).contDiffOn
  obtain ⟨g', hg's, hg'e⟩ := Germs.exists_extension hW hRϑ isCompact_Icc hWI
  obtain ⟨n', hn's, hn'e⟩ := Germs.exists_extension hW hnϑ isCompact_Icc hWI
  have hg'ev : ∀ u ∈ Icc 0 u₂, g' =ᶠ[𝓝 u] fun u => R (S' (ϑ u)) := fun u hu =>
    Filter.Eventually.filter_mono (nhds_le_nhdsSet hu) hg'e
  have hn'ev : ∀ u ∈ Icc 0 u₂, n' u = fderiv ℝ R (S' (ϑ u)) (F' (ϑ u)) := fun u hu =>
    (hn'e.self_of_nhdsSet u hu)
  set cut : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((u - u₁) / u₁) with hcut
  have hcuts : ContDiff ℝ ∞ cut :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hu₁pos : 0 < u₁ := by positivity
  have hcut1 : ∀ u ≤ u₁, cut u = 1 := fun u hu => by
    simp only [hcut]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hu₁pos.le), sub_zero]
  have hcut0 : ∀ u, 2 * u₁ ≤ u → cut u = 0 := fun u hu => by
    simp only [hcut]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hu₁pos).2 (by linarith)), sub_self]
  have hcutI : ∀ u, cut u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  set z : ℝ → ℝ × ℝ × ℝ := fun u => cut u • g' u + (1 - cut u) • γ u with hz
  set ν : ℝ → ℝ × ℝ × ℝ := fun u => cut u • n' u + (1 - cut u) • f u with hν
  have hzs : ContDiff ℝ ∞ z := (hcuts.smul hg's).add ((contDiff_const.sub hcuts).smul hγ)
  have hνs : ContDiff ℝ ∞ ν := (hcuts.smul hn's).add ((contDiff_const.sub hcuts).smul hf)
  -- in the window
  have hin : ∀ u ∈ Icc 0 u₂, ϑ u ≤ w → u < u₁ ∧ z u = P (N (ϑ u)) ∧
      deriv z u = deriv ϑ u • fderiv ℝ P (N (ϑ u)) (deriv N (ϑ u)) ∧
      fderiv ℝ R (S' (ϑ u)) (deriv S' (ϑ u)) = fderiv ℝ P (N (ϑ u)) (deriv N (ϑ u)) ∧
      ν u = fderiv ℝ R (S' (ϑ u)) (F' (ϑ u)) := fun u hu hle => by
    obtain ⟨hθu, hm, -, -⟩ := hθϑ u hu
    have hu1 : u < u₁ := by
      by_contra! hge
      have h1 := hθm.monotoneOn (hsm u₁ ⟨hu₁pos.le, by rw [hu₁]; linarith⟩) (hsm u hu) hge
      linarith [hw.2]
    have hev : z =ᶠ[𝓝 u] fun u => R (S' (ϑ u)) := by
      filter_upwards [hg'ev u hu, eventually_le_nhds hu1] with x hx hx'
      simp [hz, hcut1 x hx', hx]
    obtain ⟨hSV', hRN, hPΩ⟩ := hwindow _ ⟨hm.1, hle⟩
    obtain ⟨hNO, -, -, -, -, hvel, -⟩ := hwin _ ⟨hm.1, hle⟩
    have hvec : fderiv ℝ R (S' (ϑ u)) (deriv S' (ϑ u)) =
        fderiv ℝ P (N (ϑ u)) (deriv N (ϑ u)) := by
      refine hinjA _ (hread _ hSV').1 ?_
      rw [← hAB _ hSV', hRN]
      exact hvel.trans (hχ _ hNO _)
    refine ⟨hu1, hev.self_of_nhds.trans hRN, ?_, hvec, ?_⟩
    · rw [hev.deriv_eq, ← hvec]
      exact ((hcomp S' hS' _ hSV').scomp u (hϑ.differentiable (by simp) u).hasDerivAt).deriv
    · simp [hν, hcut1 u hu1.le, hn'ev u hu]
  -- beyond the window
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, (u ≤ u₂ → w < ϑ u) → 0 < u ∧ w < θ u ∧ z =ᶠ[𝓝 u] γ ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, ν u = b • f u + c • deriv γ u := fun u hu hor => by
    rcases le_or_gt u₂ u with hge | hlt
    · have h2 : 2 * u₁ < u := by rw [hu₁]; linarith
      have hθ : w < θ u := hw.2.trans_le (hεθ.trans (hθm.monotoneOn
        (hsm u₁ ⟨hu₁pos.le, by rw [hu₁]; linarith⟩) hu (by linarith)))
      refine ⟨by linarith, hθ, ?_, 1, one_pos, 0, ?_⟩
      · filter_upwards [eventually_ge_nhds h2] with x hx
        simp [hz, hcut0 x hx]
      · simp [hν, hcut0 u h2.le]
    have hu' : u ∈ Icc 0 u₂ := ⟨hu.1, hlt.le⟩
    have hw' := hor hlt.le
    obtain ⟨hθu, hm, hγu, -⟩ := hθϑ u hu'
    have hpos : 0 < u := lt_of_le_of_ne hu.1 fun e => by
      rw [← e, hϑ0] at hw'
      linarith [hw.1]
    obtain ⟨hS'e, hF'e⟩ := hagree _ hm hw'
    have hg'γ : g' =ᶠ[𝓝 u] γ := by
      filter_upwards [hg'ev u hu', hϑ.continuous.continuousAt.eventually hS'e,
        Ioo_mem_nhds hpos hlt] with x hx hx' hxI
      rw [hx, hx']
      exact (hθϑ x (Ioo_subset_Icc_self hxI)).2.2.1.symm
    obtain ⟨⟨hu1, hSu, hγΩu⟩, -⟩ := hu₂s hu'
    obtain ⟨-, μ, -, b', hb', c, -, hn⟩ := hrel u hu1 hSu hγΩu
    rw [hθu] at hn
    refine ⟨hpos, hθu ▸ hw', ?_, cut u * b' + (1 - cut u), ?_, cut u * c, ?_⟩
    · filter_upwards [hg'γ] with x hx
      simp only [hz, hx]
      module
    · rcases (hcutI u).1.eq_or_lt with h | h
      · rw [← h]; simp
      · linarith [mul_pos h hb', (hcutI u).2]
    · simp only [hν, hn'ev u hu', hS'e.self_of_nhds, hF'e.self_of_nhds, hn]
      module
  have hflip : ∀ x y : ℝ × ℝ × ℝ, ‖rowFlip pos x - rowFlip pos y‖ = ‖x - y‖ := fun x y => by
    simp only [rowFlip_sub, ← hσdef, Prod.norm_def, norm_mul, Real.norm_eq_abs, hσ.2, one_mul,
      Prod.fst_sub, Prod.snd_sub]
  have hfl : ∀ x : ℝ × ℝ × ℝ, (rowFlip pos x).2.1 = level (isUpper j) +
      σ * (x.2.1 - level top) := fun x => by
    simp only [rowFlip, hσdef, htop]
    cases pos <;> cases isUpper j <;> simp [level]
    ring
  have hrun : IsLegRun (κ ∘ rowMap h) j z ν 1 := by
    refine isLegRun_of_window hh hγ htr hfin hzs hνs ?_ ?_ ?_ fun u hu => ?_
    · filter_upwards [eventually_ge_nhds (show 2 * u₁ < 1 by rw [hu₁]; linarith)] with u hu
      simp [hz, hν, hcut0 u hu]
    · -- the straight start
      set p : ℝ → ℝ := fun u => o * ((N (ϑ u)).2.1 - level top) * (6 / 17) with hp
      have hN2 : ContDiff ℝ ∞ fun l => (N l).2.1 := hN.snd.fst
      have hN0 : (N 0).2.1 = level top := by
        obtain ⟨hm, -, -, -⟩ := hwin 0 ⟨le_rfl, hw.1.le⟩
        obtain ⟨-, hRN, -⟩ := hwindow 0 ⟨le_rfl, hw.1.le⟩
        rw [hS'0, ← e00, hport] at hRN
        have := hview _ hm _ (hh.rowMap_mem (portPoint_mem j)) (congrArg frontView hRN.symm)
        have h2 : level (isUpper j) = (rowFlip pos (N 0)).2.1 := congrArg Prod.snd this
        rw [hfl, eq_comm, add_eq_left, mul_eq_zero, sub_eq_zero] at h2
        exact h2.resolve_left hσ.1
      refine ⟨p, (contDiff_const.mul ((hN2.comp hϑ).sub contDiff_const)).mul contDiff_const,
        by simp [hp, hϑ0, hN0], ?_, ?_⟩
      · have hd := ((((hN2.differentiable (by simp) (ϑ 0)).hasDerivAt.comp (0 : ℝ)
          (hϑ.differentiable (by simp) 0).hasDerivAt).sub_const (level top)).const_mul o).mul_const
            (6 / 17 : ℝ)
        rw [show deriv p 0 = _ from hd.deriv, hϑ0]
        obtain ⟨-, -, -, -, hn2, -⟩ := hwin 0 ⟨le_rfl, hw.1.le⟩
        have hd2' : HasDerivAt (fun l => (N l).2.1) (deriv N 0).2.1 0 :=
          (hN.differentiable (by simp) 0).hasDerivAt.snd.fst
        have hd2 : deriv (fun l => (N l).2.1) 0 = (deriv N 0).2.1 := hd2'.deriv
        have hbo : |(deriv N 0).2.1 - b * o| < b := by
          refine lt_of_le_of_lt ?_ (hn2.trans_le hεb)
          refine le_trans ?_ ((norm_fst_le _).trans (norm_snd_le _))
          simp [Real.norm_eq_abs, hodef]
        rw [hd2]
        refine mul_pos ?_ (by norm_num)
        rw [← mul_assoc]
        refine mul_pos ?_ hϑ'
        rw [abs_lt] at hbo
        rcases ho1 with h1 | h1 <;>
          rw [h1] at hbo ⊢ <;> linarith
      · filter_upwards [Icc_mem_nhdsGE hu₂, nhdsWithin_le_nhds
          (hϑ.continuous.continuousAt.eventually (eventually_le_nhds (hϑ0.symm ▸ he)))]
          with u hu hue
        obtain ⟨-, hm, -, -⟩ := hθϑ u hu
        obtain ⟨hu1, hzu, hdz, -, hνu⟩ := hin u hu (hue.trans hew)
        obtain ⟨h1, h3, hF''⟩ := hfront (ϑ u) ⟨hm.1, hue⟩
        obtain ⟨hNO, -⟩ := hwin (ϑ u) ⟨hm.1, hue.trans hew⟩
        obtain ⟨hSV', hRN, -⟩ := hwindow (ϑ u) ⟨hm.1, hue.trans hew⟩
        refine ⟨?_, k, hk, 0, ?_⟩
        · rw [hzu]
          have hy : level (isUpper j) + outward (isUpper j) * (17 / 6 * p u) =
              (rowFlip pos (N (ϑ u))).2.1 := by
            rw [hfl, hp, ← hou]
            linear_combination σ * ((N (ϑ u)).2.1 - level top) * ho2
          show prism κ (rowFlip pos (N (ϑ u))) = _
          have hy1 : (rowFlip pos (N (ϑ u))).1 = h (port j, (rowFlip pos (N (ϑ u))).2.1) := by
            show (N (ϑ u)).1 = _
            rw [h1]
            rfl
          simp only [prism, portLine, hy, comp_apply, rowMap, zero_smul, ← hy1]
          rw [show (rowFlip pos (N (ϑ u))).2.2 = 0 from h3, zero_smul]
        · rw [zero_smul, add_zero, hνu]
          refine hinjA _ (hread _ hSV').1 ?_
          rw [← hAB _ hSV', map_smul, hRN]
          refine hF''.trans (congrArg (k • ·) ((hχ _ hNO _).trans (congrArg (A _) ?_)))
          rw [hDP, fderiv_prism hκ]
          simp [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl]
    · obtain ⟨-, hzu, hdz, -, -⟩ := hin 0 ⟨le_rfl, hu₂.le⟩ (by rw [hϑ0]; exact hw.1.le)
      obtain ⟨-, -, -, hn1, hn2, -, θ', hθ', r, hr, -⟩ := hwin 0 ⟨le_rfl, hw.1.le⟩
      rw [hdz, hϑ0, hDP]
      exact (hnear _ _ r θ' hθ' (by rw [← hm₀x, hflip]; exact hn1.trans_le hε1)
        (by
          refine lt_of_eq_of_lt ?_ (hn2.trans_le hε1)
          rw [hd₀]
          simp only [Prod.norm_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
            smul_eq_mul, Real.norm_eq_abs, ← mul_sub, mul_left_comm b σ, abs_mul σ, hσ.2, one_mul,
            ht₀, hodef])
        (hr.trans_le hε1) _ ((hθϑ 0 ⟨le_rfl, hu₂.le⟩).2.2.2) 1 one_pos 0).2.2.2.2
    · by_cases hwin' : u ≤ u₂ ∧ ϑ u ≤ w
      · have hu' : u ∈ Icc 0 u₂ := ⟨hu.1, hwin'.1⟩
        obtain ⟨hθu, hm, -, hd⟩ := hθϑ u hu'
        obtain ⟨hu1, hzu, hdz, -, hνu⟩ := hin u hu' hwin'.2
        obtain ⟨hNO, hφl, hbey, hn1, hn2, -, θ', hθ', r, hr, β', hβ', κ', hν'⟩ :=
          hwin _ ⟨hm.1, hwin'.2⟩
        obtain ⟨hSV', hRN, -⟩ := hwindow _ ⟨hm.1, hwin'.2⟩
        have hνv : ν u = β' • fderiv ℝ P (N (ϑ u)) (r, 0, 1) +
            κ' • fderiv ℝ P (N (ϑ u)) (deriv N (ϑ u)) := by
          rw [hνu]
          refine hinjA _ (hread _ hSV').1 ?_
          rw [← hAB _ hSV', map_add, map_smul, map_smul, hRN]
          exact hν'.trans (congrArg₂ (fun a b => β' • a + κ' • b) (hχ _ hNO _) (hχ _ hNO _))
        obtain ⟨h1, h2, h3, h4, -⟩ := hnear (rowFlip pos (N (ϑ u)))
          ((deriv N (ϑ u)).1, σ * (deriv N (ϑ u)).2.1, (deriv N (ϑ u)).2.2) r θ' hθ'
          (by rw [← hm₀x, hflip]; exact hn1.trans_le hε1)
          (by
            refine lt_of_eq_of_lt ?_ (hn2.trans_le hε1)
            rw [hd₀]
            simp only [Prod.norm_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
              smul_eq_mul, Real.norm_eq_abs, ← mul_sub, mul_left_comm b σ, abs_mul σ, hσ.2,
              one_mul, ht₀, hodef])
          (hr.trans_le hε1) _ hd β' hβ' κ'
        rw [hzu, hdz, hνv, hDP, hDP, mul_zero]
        refine Or.inr ⟨h1, h2, h3, h4, fun q hq he => ?_⟩
        have hq' := hview _ hNO q hq he
        have h0 : u = 0 := by
          by_contra hne
          have hθpos : 0 < ϑ u := hθu ▸ hθ0 ▸ hθm ⟨le_rfl, zero_le_one⟩ hu
            (lt_of_le_of_ne hu.1 (Ne.symm hne))
          have h5 := hbey hθpos
          have h6 : q.2 = (rowFlip pos (N (ϑ u))).2.1 := congrArg Prod.snd hq'
          rw [hfl] at h6
          obtain ⟨ha, hb⟩ := hq.2
          simp only [toEnd, hσdef, htop] at h5 h6
          revert h5 h6
          cases pos <;> cases isUpper j <;> simp [level, outward] <;> intros <;> linarith
        refine ⟨h0, ?_⟩
        obtain ⟨hS, hR', -⟩ := hwindow 0 ⟨le_rfl, hw.1.le⟩
        subst h0
        rw [hS'0, ← e00, hport] at hR'
        rw [hϑ0] at hq'
        exact hq'.trans (hview _ (hwin 0 ⟨le_rfl, hw.1.le⟩).1 _
          (hh.rowMap_mem (portPoint_mem j)) (congrArg frontView hR'.symm)).symm
      · push Not at hwin'
        obtain ⟨h1, -, h3, h4⟩ := hout u hu hwin'
        exact Or.inl ⟨h1, h3, h4⟩
  obtain ⟨γ', f', θ₂, hleg, hpts, hθ₂c, hθ₂m, hθ₂0, hθ₂1⟩ := hrun.exists_isPieceLeg
  have hmaps : MapsTo θ₂ (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨hθ₂0 ▸ hθ₂m.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1,
      hθ₂1 ▸ hθ₂m.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  refine ⟨γ', f', θ ∘ θ₂, hleg, hθc.comp hθ₂c hmaps, hθm.comp hθ₂m hmaps,
    by simp [hθ₂0, hθ0], by simp [hθ₂1], fun u hu => ?_⟩
  obtain ⟨hv, hγ'v, ⟨μ, hμ, hdγ'⟩, b', hb', c, hf'⟩ := hpts u hu
  rw [hγ'v, hdγ', hf', pointRays_rescale col c ho hμ hb']
  show pointRays ψ (S' (θ (θ₂ u))) (o • deriv S' (θ (θ₂ u))) (F' (θ (θ₂ u))) col = _ ∧ _
  set v := θ₂ u
  by_cases hwin' : v ≤ u₂ ∧ ϑ v ≤ w
  · have hv' : v ∈ Icc 0 u₂ := ⟨hv.1, hwin'.1⟩
    obtain ⟨hθv, hm, -, hd⟩ := hθϑ v hv'
    obtain ⟨-, hzv, hdz, hvec, hνv⟩ := hin v hv' hwin'.2
    obtain ⟨hSV', hRN, -⟩ := hwindow _ ⟨hm.1, hwin'.2⟩
    refine ⟨?_, Or.inr ⟨_, (hwin _ ⟨hm.1, hwin'.2⟩).1, hzv.symm⟩⟩
    rw [hθv, hzv, hdz, hνv, ← hRN]
    refine pointRays_eq col (inv_pos.2 hd) one_pos (c := 0) (hread _ hSV').2.1.symm ?_ ?_
    · show B _ (o • deriv S' (ϑ v)) = (deriv ϑ v)⁻¹ • A _ _
      rw [map_smul, map_smul, hAB _ hSV', hvec, map_smul]
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    · show B _ (F' (ϑ v)) = (1 : ℝ) • A _ _ + (0 : ℝ) • A _ _
      rw [one_smul, zero_smul, add_zero, hAB _ hSV']
  · push Not at hwin'
    obtain ⟨-, hwθ, hev, b'', hb'', c', hνv⟩ := hout v (Ico_subset_Icc_self hv) hwin'
    have hθv : θ v ∈ Icc 0 (θ 1) :=
      ⟨hθ0 ▸ hθm.monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hv) hv.1,
        hθm.monotoneOn (Ico_subset_Icc_self hv) ⟨zero_le_one, le_rfl⟩ hv.2.le⟩
    obtain ⟨hSe, hFe⟩ := hagree _ hθv hwθ
    refine ⟨?_, Or.inl ⟨v, hv, hev.self_of_nhds.symm⟩⟩
    rw [hSe.self_of_nhds, hSe.deriv_eq, hFe.self_of_nhds, hshown v hv, hev.self_of_nhds,
      hev.deriv_eq, hνv, ← one_smul ℝ (deriv γ v), smul_smul c', mul_one, one_smul]
    exact ((congrArg (fun x => pointRays φ (γ v) (o • x) (b'' • f v + c' • deriv γ v) col)
      (one_smul ℝ (deriv γ v)).symm).trans (pointRays_rescale col c' ho one_pos hb'')).symm

end FieldTheoryResults.Orbifold.Rigidity

end
