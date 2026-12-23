import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CoreScalar
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.JoinValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.KeptValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.KnotValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SurgeryBall

/-!
# The surgery formula

Where surgery of the 3-sphere on framed solid tori with non-zero linking determinant gives the
sphere back, the values of the knot with the cores in the map `ι_n` are a non-zero number times
the modified integral of the knot after the surgery, up to the degree `n`.

## Main results

* `SkeinStructure.NullType.exists_scalar_isSphereValue`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function Jacobi Canon.FiniteType Canon.FiniteType.LMO

namespace SkeinStructure.NullType

/-- **The surgery formula.**  The sphere values of a balanced knot with cores of non-zero linking
determinant are, in every degree up to `n`, one non-zero multiple of the modified integral of any
Morse knot that represents the knot in the surgered sphere. -/
theorem exists_scalar_isSphereValue {k m : ℕ} (hm : m + 1 = k + 2) (n : ℕ) {ι : Type*}
    {κ ν : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hs : Clasper.IsFramedSurgery (Manifold.sphereOrientation 3) κ
      (Manifold.sphereOrientation 3) g ν)
    (e : Fin m ≃ ι) {f : Fin m → ℤ}
    (hfr : ∀ (i : Fin m) (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (w : ℂ), 0 < ‖w‖ → ‖w‖ < 1 → (∀ t, P 0 t = κ (e i) (t, 0)) →
      (∀ t, P 1 t = κ (e i) (t, w)) → P.sphereLinkingNumber 0 1 = f i)
    {K K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsOffCores κ K)
    (hK₁ : ∀ t, K₁ 0 t = g (K 0 t))
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hL : IsCoreLink κ e f K L) (hbal : IsBalanced L) (hdet : (coreMatrix L).det ≠ 0)
    {k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk' : k'.IsMorse) (hiso : K₁.IsotopicB k'.toSphere) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ d ≤ n, ∀ v, IsSphereValue (seriesValue (keptMap k n d)) L 0 v →
      v (d + n * m) =
        c • ofChordSpace ℂ (LMO.modifiedIntegral ⟨k', 0⟩ d : ChordDiagram.Space ℂ 1) := by
  obtain rfl : m = k + 1 := by omega
  obtain ⟨K₀, k₀, p, r, hr, hr1, hK₀, hin, hout, hk₀, hK₁k₀, hk₀K₀⟩ :=
    exists_knot_mem_ball hs hK K₁
  -- the values of the knot are those of the knot in the ball
  have hvals : ∀ d ≤ n, offCoreValues (seriesValue (keptMap k n d)) κ e f K =
      offCoreValues (seriesValue (keptMap k n d)) κ e f K₀ := fun d hd =>
    eq_of_isotopicB_regluing hs
      (F := offCoreValues (seriesValue (keptMap k n d)) κ e f)
      (fun _ _ h => offCoreValues_eq_of_isotopicOff h)
      (fun _ _ h₁ _ h => offCoreValues_eq_of_isPass hs.1 hfr hm
        (isDoublingInvariant_keptMap k hd) (isSymmetricBeside_keptMap k n d)
        (isReversalCompatible_keptMap k n d) h₁ h)
      hK hK₀ hK₁ hk₀ hK₁k₀
  -- the framed link of the knot in the ball
  obtain ⟨Φ, -, hΦ⟩ := hL.exists_family (G := fun _ => K₀)
    ((K₀.contMDiff 0).comp contMDiff_snd) fun _ => hK₀
  let L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1 + 1) :=
    ⟨Φ 0, Fin.cases 0 f⟩
  have hL₀ : IsCoreLink κ e f K₀ L₀ :=
    ⟨(hΦ 0).1, fun a t => (congrFun ((hΦ 0).2 a) t).trans (hL.core a t), fun _ => rfl⟩
  have hin₀ : ∀ t, dist (L₀.toLink 0 t) p < r := fun t => by rw [hL₀.knot]; exact hin t
  have hout₀ : ∀ (j : Fin (k + 1)) t, r < dist (L₀.toLink j.succ t) p := fun j t => by
    rw [hL₀.core]
    exact hout _ t
  have hlk := coreLinking_eq_zero_of_mem_ball L₀.toLink hr1 hin₀ hout₀
  have hb₀ : IsBalanced L₀ := isBalanced_of_linking_eq_zero rfl fun a => congrFun hlk a
  -- the two sides
  obtain ⟨A, B, h, q, a, b, hA, hB, hq, -, hAi, hAf, hBi, hBf, hval⟩ :=
    exists_join_isMarkedValue hb₀ hr hr1 hin₀ hout₀
  obtain ⟨ψ, -, hMA, hMB, -, -⟩ := exists_isHeightUnion_stage h hA hB
  obtain ⟨JA, hJA⟩ := (A.stage ψ 1).exists_isModifiedKontsevichIntegral hMA
  obtain ⟨JB, hJB⟩ := (B.stage ψ 1).exists_isModifiedKontsevichIntegral hMB
  have hdet₀ : coreMatrix L₀ = coreMatrix L := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [coreMatrix_apply_self, coreMatrix_apply_self, hL.framing]
      rfl
    · rw [coreMatrix_apply_of_ne _ hij, coreMatrix_apply_of_ne _ hij]
      exact Kirby.sphereLinkingNumber_eq_of_eq (fun e => hij (Fin.succ_injective _ e))
        ((hΦ 0).2 i) ((hΦ 0).2 j)
  rw [← hdet₀] at hdet
  have hA' := isIsotopicVia_stage A ψ
  refine ⟨_, emptyCoefficient_ne_zero n hdet a hAi hAf hA'.symm.isIsotopic hJA a.symm,
    fun d hd v hv => ?_⟩
  obtain ⟨L₁, hL₁, hb₁, hv₁⟩ := (hvals d hd).subset ⟨L, hL, hbal, hv⟩
  obtain rfl := hL₀.eq_of_coreLinking_eq_zero hL₁ hb₀ hb₁ hlk
  obtain ⟨w, hw, hwd⟩ := exists_isMarkedValue_keptMap_join (n := n) (d := d) h hA hB a b
    hA'.symm.isIsotopic hJA a.symm (isIsotopicVia_stage B ψ) hJB
  rw [← hq] at hw
  obtain rfl := IsMarkedValue.unique (isSymmetricBeside_keptMap k n d) (hval hv₁) hw
  rw [hwd, ofFramed_eq_modifiedIntegral_of_isotopicB (isIsotopicVia_stage B ψ) hMB hJB b hBi hk'
    ((hiso.symm.trans hK₁k₀).trans (hk₀K₀.trans ?_)) hBf d]
  · rw [show L₀.toLink.component 0 = K₀ from Knot.Link.ext fun c t => by
      rw [Subsingleton.elim c 0]; exact congrFun hL₀.knot t]
    exact Knot.Link.IsotopicB.refl _

end SkeinStructure.NullType

end
