import Canon.Bridge.Proofs.Gauge.GaugeInvariance
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.AngleTriple
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.BlockLoops
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Value
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification

/-!
# The Chern–Simons values of the classes

For each class the glued model is a flat connection with that class and the value `csValue` of
the class modulo the integers; by the classification and gauge invariance every irreducible flat
connection of the class has this value modulo the integers.

## Main results

* `Gauge.exists_hasFibreData_chernSimons`.
* `Gauge.exists_int_chernSimons_eq_csValue`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Manifold3 Manifold3.SeifertBlocks
open Matrix (specialUnitaryGroup)
open Gauge.SeifertLeadingTerm (classes csValue halfTrace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

omit [T2Space M] [CompactSpace M] in
/-- A connection carried to a copy, on the lines on the tori, from the model in the shells. -/
theorem apply_torusLine {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Canon.ManifoldOrientation (𝓡 3) N}
    (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΨ : o.Preserves (Manifold.Orientation.ofOther oN) Ψ)
    (B : SeifertBlocks o α β a b) {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
    {AN : Canon.MatrixOneForm (𝓡 3) N 2}
    (hAB : ∀ x v, A x ![v] = AN (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v))
    {v : Matrix (Fin 2) (Fin 2) ℂ} {m : ℤ} {l : ℝ} (i : Fin 3)
    (hS : ∀ p ∈ shellDomain, ∀ w,
      AN.pullback (shellChart (B.map Ψ hΨ) i) p w = torusModel m l v p w) (x y s : ℝ) :
    A (B.torusLine i x y s) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (B.torusLine i x y) s 1] =
      (2 * Real.pi * (m * x + l * y)) • conjAxis v := by
  set ℓ : ℝ → Fin 3 → ℝ := fun s => ![1, x * s, y * s]
  have hℓ : HasDerivAt ℓ ![0, x, y] s := by
    rw [hasDerivAt_pi]
    intro j
    fin_cases j
    · simpa [ℓ] using hasDerivAt_const s (1 : ℝ)
    · simpa [ℓ] using (hasDerivAt_id' s).const_mul x
    · simpa [ℓ] using (hasDerivAt_id' s).const_mul y
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (B.torusLine i x y) s :=
    (contMDiff_torusLine B i x y).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart (B.map Ψ hΨ) i) (ℓ s) :=
    (contMDiff_shellChart _ i).mdifferentiableAt (by simp)
  have hcomp : Ψ ∘ B.torusLine i x y = shellChart (B.map Ψ hΨ) i ∘ ℓ := rfl
  have h1 := mfderiv_comp s (Ψ.mdifferentiable (by simp) (B.torusLine i x y s)) hc
  have h2 := mfderiv_comp s hg hℓ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  rw [hcomp, h2] at h1
  have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h1.symm
  rw [hAB]
  refine (congrArg (AN (Ψ (B.torusLine i x y s))) (h3.trans ?_)).trans
    ((hS (ℓ s) ⟨by simp [ℓ], by simp [ℓ]⟩ ![0, x, y]).trans ?_)
  · rw [hℓ.hasFDerivAt.hasMFDerivAt.mfderiv]
    refine congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart (B.map Ψ hΨ) i) (ℓ s)) ?_
    exact one_smul ℝ _
  · rw [torusModel_outer _ _ _ (show (1 : ℝ) / 2 < ℓ s 0 by norm_num [ℓ])]
    simp [conjAxis]

/-- **Each class has a flat connection with the value of the class.** -/
theorem exists_hasFibreData_chernSimons (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) :
    ∃ A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ B.HasFibreData A d ∧ ∃ n : ℤ, chernSimons o A =
        (csValue (fun i => (β i).toNat) (fun i => -α i) d + n : ℝ) := by
  obtain ⟨-, hv, htri⟩ := Gauge.SeifertLeadingTerm.mem_classes.1 hd
  obtain ⟨N, _, _, _, _, _, oN, Ψ, hΨ⟩ := exists_otherModel o
  set η : Fin 3 → ℝ := fun i => -((d.2 i : ℝ) * α i) / (2 * β i)
  have hp : ∀ i, (((β i).toNat : ℕ) : ℝ) = β i := fun i => by
    exact_mod_cast Int.toNat_of_nonneg (hβ i).le
  have hβ0 : ∀ i, (β i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hβ i).ne'
  have hcos : ∀ i, Real.cos (2 * Real.pi * η i) =
      halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i := fun i => by
    rw [halfTrace]
    congr 1
    simp only [η, hp, Int.cast_neg]
    field_simp
  have hs : ∀ i, ∃ s : ℤ, (d.1 : ℤ) - d.2 i = 2 * s := fun i => by
    have := (hv i).2.2
    exact ⟨((d.1 : ℤ) - d.2 i) / 2, by omega⟩
  choose s hs using hs
  set m : Fin 3 → ℤ := fun i => α i * s i
  have hsR : ∀ i, (d.1 : ℝ) - d.2 i = 2 * s i := fun i => by exact_mod_cast hs i
  have hm : ∀ i, η i * β i + ((d.1 : ℤ) : ℝ) / 2 * α i = m i := fun i => by
    have e : η i * β i = -((d.2 i : ℝ) * α i) / 2 := by
      simp only [η]
      field_simp [hβ0 i]
    rw [e]
    push_cast [m]
    linear_combination (α i : ℝ) / 2 * hsR i
  obtain ⟨u₁, u₂, u₃, h₁, h₂, h₃, hrel⟩ :=
    exists_conjRotation_triple (α₁ := -η 1) (α₂ := -η 2) (α₃ := η 0) (by
      simp only [mul_neg, Real.cos_neg, hcos]
      simp only [Fin.sum_univ_three, Fin.prod_univ_three] at htri
      linarith)
  obtain ⟨G, γ, v, g, hE, -, -, -, hI⟩ := exists_endModel (d.1 : ℤ) h₁ h₂ h₃ hrel
  rw [show (![η 0, - -η 1, - -η 2] : Fin 3 → ℝ) = η by
    funext i
    fin_cases i <;> simp] at hE
  set BN := B.map Ψ hΨ
  obtain ⟨AN, hAN, hflat, hP, hS, hC⟩ := exists_flat_on_blocks BN hE m hm
  obtain ⟨A, hAB⟩ := exists_connection_of_other Ψ hAN
  have hA : A.IsFlat := (A.isFlat_iff_other Ψ hAN hAB).2 hflat
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  have hline := fun i x y t => apply_torusLine Ψ hΨ B hAB i (hS i) x y t
  refine ⟨A, hA, ⟨τ, hτ, fun z hz => ?_, fun i => ?_⟩, ?_⟩
  · rw [transport_fibreLoop B (m := fun i => (m i : ℝ))
        (l := longitudeWeight (d.1 : ℤ) η a b) hA hτ hE.mem hline (k := (d.1 : ℤ)) ?_ hz,
      zpow_natCast]
    · rcases Nat.even_or_odd d.1 with he | he <;> simp [he.neg_one_pow]
    · have hd0 : (α 0 : ℝ) * b 0 - β 0 * a 0 = 1 := mod_cast B.det 0
      simp only [longitudeWeight, ← hm 0]
      linear_combination ((d.1 : ℤ) : ℝ) * hd0
  · have hdi : (α i : ℝ) * b i - β i * a i = 1 := mod_cast B.det i
    rw [trace_ringLoop B (m := fun i => (m i : ℝ)) (l := longitudeWeight (d.1 : ℤ) η a b)
      hA hτ hE.mem hline i, ← hcos]
    congr 3
    simp only [longitudeWeight, ← hm i]
    linear_combination (2 * Real.pi * η i) * hdi
  · obtain ⟨S, hSI⟩ := (Canon.existsUnique_isChernSimonsInvariant oN
      finrank_euclideanSpace_fin le_rfl hAN).exists
    refine ⟨∑ i, α i * a i * s i ^ 2, ?_⟩
    rw [chernSimons_eq_of_other Ψ hΨ hAB hSI, chernSimons_blocks_eq BN hE (by
        rw [hI]
        simp only [Fin.sum_univ_three]
        ring) (fun i => (hβ i).ne') m hm hflat hP hS hC hSI]
    congr 1
    simp only [csValue, hp, ← Finset.sum_neg_distrib, Int.cast_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdi : (α i : ℝ) * b i - β i * a i = 1 := mod_cast B.det i
    have hv' : (d.2 i : ℝ) = d.1 - 2 * s i := by linarith [hsR i]
    have := hβ0 i
    push_cast [m, hv']
    field_simp
    linear_combination (4 * (α i : ℝ) * (s i : ℝ) ^ 2) * hdi

/-- **The value of every irreducible flat connection of a class.** -/
theorem exists_int_chernSimons_eq_csValue [ConnectedSpace M] {B : SeifertBlocks o α β a b}
    {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}
    (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsFlat)
    (hi : A.IsIrreducible) (d : ℕ × (Fin 3 → ℕ))
    (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) (hAd : B.HasFibreData A d) :
    ∃ n : ℤ, chernSimons o A =
      (csValue (fun i => (β i).toNat) (fun i => -α i) d + n : ℝ) := by
  obtain ⟨A₁, h₁, hd₁, n, hn⟩ := exists_hasFibreData_chernSimons B hβ hd
  obtain ⟨j, hj⟩ := (P.gaugeEquivalent hβ hA hi h₁ hAd hd₁).exists_int_chernSimons le_rfl o
  refine ⟨n - j, ?_⟩
  rw [eq_sub_of_add_eq hj.symm, hn]
  push_cast
  ring

end Gauge

end
