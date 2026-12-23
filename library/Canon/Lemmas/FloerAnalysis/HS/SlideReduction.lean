/-
A handleslide compares ranks through the diagrams of a quadruple.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleAssembly
import Canon.Lemmas.FloerAnalysis.HS.RankComparison

/-!
# From the quadruple to the two diagrams of a handleslide

The diagram before a handleslide is equivalent to the pair `(0, 1)` of a quadruple, the one after
it to the pair `(0, 2)`, by isotopies.  If for some generic paths the quadruple has the cycles,
the small map and the passage of classes, then the ranks do not drop along the slide, and the two
diagrams are equivalent as soon as they do not grow either.

## Main results

* `FloerAnalysis.HS.QuadrupleFacts`: what is needed of one choice of structures.
* `FloerAnalysis.HS.exists_rankLE_of_quadruple`: the comparison for generic paths.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace FloerAnalysis.HS

open HeegaardFloer Set

variable {Q : MultiDiagram 4}

/-- The paths `J` and families `K` of a quadruple with the cycle `θ` serve a handleslide for the
points `u`: the differentials of the pairs `(0, 1)` and `(0, 2)` square to zero; the equations
hold for no levels and, when `u` filters, for compatible levels; classes pass along the triangles
with `θ`, whose multiplicities at `u` are integers. -/
structure QuadrupleFacts (Q : MultiDiagram 4) (u : Finset Q.Surface)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    (θ : Q.Generator 1 2) : Prop where
  /-- The first differential squares to zero. -/
  sq₁ : (Q.pair 0 1 (by decide)).hatDifferential (J 0 1) ∘ₗ
    (Q.pair 0 1 (by decide)).hatDifferential (J 0 1) = 0
  /-- The second differential squares to zero. -/
  sq₂ : (Q.pair 0 2 (by decide)).hatDifferential (J 0 2) ∘ₗ
    (Q.pair 0 2 (by decide)).hatDifferential (J 0 2) = 0
  /-- The equations for no levels. -/
  plain : QuadrupleMaps ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1))
    ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2))
    ((Q.pair 0 3 (by decide)).hatDifferential (J 0 3)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ : Q.Generator 1 2 => 0) (fun _ : Q.Generator 1 3 => 0)
    (fun _ : Q.Generator 2 3 => 0) (tri Q K 0 1 2) θ
  /-- Classes of discs pass. -/
  pass : ∀ x x' y y', TopJoined Q K θ x x' → TopJoined Q K θ y y' →
    PassesClasses (Q.pair 0 1 (by decide)) (Q.pair 0 2 (by decide)) rfl ∅ ∅ (fun _ => 0)
        (fun _ => 0) x y x' y' ∧
      PassesClasses (Q.pair 0 2 (by decide)) (Q.pair 0 1 (by decide)) rfl ∅ ∅ (fun _ => 0)
        (fun _ => 0) x' y' x y
  /-- The equations for compatible levels and the passage of classes with their multiplicities. -/
  filtered : (Q.pair 0 1 (by decide)).VanishesOnPeriodic u →
    ∃ A : ∀ i j, Q.Generator i j → ℚ,
      Q.IsLevelSystem u A ∧
      QuadrupleMaps ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1))
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2))
        ((Q.pair 0 3 (by decide)).hatDifferential (J 0 3)) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3)
        (A 2 3) (tri Q K 0 1 2) θ ∧
      (∀ x x', TopJoined Q K θ x x' → ∃ m : ℤ, (m : ℚ) = A 0 1 x + A 1 2 θ - A 0 2 x') ∧
      ∀ x x' y y', TopJoined Q K θ x x' → TopJoined Q K θ y y' →
        PassesClasses (Q.pair 0 1 (by decide)) (Q.pair 0 2 (by decide)) rfl u u (A 0 1) (A 0 2)
            x y x' y' ∧
          PassesClasses (Q.pair 0 2 (by decide)) (Q.pair 0 1 (by decide)) rfl u u (A 0 2) (A 0 1)
            x' y' x y

/-- Ranks do not drop from the pair `(0, 1)` to the pair `(0, 2)`, and if they do not grow
either, the two hat complexes are equivalent. -/
theorem QuadrupleFacts.conditional {u : Finset Q.Surface}
    {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {θ : Q.Generator 1 2} (h : QuadrupleFacts Q u J K θ)
    (hvan : (Q.pair 0 1 (by decide)).VanishesOnPeriodic u ↔
      (Q.pair 0 2 (by decide)).VanishesOnPeriodic u) :
    RankLE (Q.pair 0 1 (by decide)) (J 0 1) u (Q.pair 0 2 (by decide)) (J 0 2) u ∧
      (RankLE (Q.pair 0 2 (by decide)) (J 0 2) u (Q.pair 0 1 (by decide)) (J 0 1) u →
        AreHatEquivalent (Q.pair 0 1 (by decide)) (J 0 1) u (Q.pair 0 2 (by decide)) (J 0 2) u) := by
  have := (Q.pair 0 2 (by decide)).finite_generator
  refine ⟨⟨h.plain.finrank_le (fun _ _ _ => by simp) (fun _ _ _ => by simp), hvan,
    fun hv B B' hB hB' => ?_⟩, fun hrev => areEquivalent_of_quadruple h.sq₁ h.sq₂ h.plain h.pass
      hrev.1 hvan h.filtered fun hv B B' hB hB' => hrev.2.2 (hvan.1 hv) B' B hB' hB⟩
  obtain ⟨A, hA, hq, -, -⟩ := h.filtered hv
  exact hq.finrank_le
    (fun x y hy => cast_sub_eq_of_mem_support (i := 0) (j := 1) (by decide) hA
      (fun p hp => hv.mem_offCurves hp) hB hy)
    (fun x y hy => cast_sub_eq_of_mem_support (i := 0) (j := 2) (by decide) hA
      (fun p hp => (hvan.1 hv).mem_offCurves hp) hB' hy)

/-- **One direction of a handleslide.**  If the diagrams `D` and `D'` are equivalent for generic
paths to the pairs `(0, 1)` and `(0, 2)` of a quadruple, and the facts hold for some paths in any
two generic sets of these pairs, then for generic paths ranks do not drop from `D` to `D'`, and
if they do not grow either, the hat complexes are equivalent. -/
theorem exists_rankLE_of_quadruple {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} {data : AnalyticData D} {data' : AnalyticData D'}
    (Δ : MultiAnalyticData Q) {u : Finset Q.Surface}
    (h₁ : AreHatEquivalentForGenericPaths data z (Δ.pairData 0 1 (by decide)) u)
    (h₂ : AreHatEquivalentForGenericPaths data' z' (Δ.pairData 0 2 (by decide)) u)
    (hvan : (Q.pair 0 1 (by decide)).VanishesOnPeriodic u ↔
      (Q.pair 0 2 (by decide)).VanishesOnPeriodic u)
    (hfacts : ∀ P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁ →
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂ →
        ∃ J K θ, P₁ (J 0 1) ∧ P₂ (J 0 2) ∧ QuadrupleFacts Q u J K θ) :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → RankLE D J z D' J' z' ∧
        (RankLE D' J' z' D J z → AreHatEquivalent D J z D' J' z') := by
  obtain ⟨P, P₁, hP, hP₁, e₁⟩ := h₁
  obtain ⟨P', P₂, hP', hP₂, e₂⟩ := h₂
  obtain ⟨I, K, θ, hI₁, hI₂, hf⟩ := hfacts P₁ P₂ hP₁ hP₂
  exact ⟨P, P', hP, hP', fun J J' hJ hJ' => conditional_of_areEquivalent (hf.conditional hvan).1
    (hf.conditional hvan).2 (e₁ J (I 0 1) hJ hI₁) (e₂ J' (I 0 2) hJ' hI₂)⟩

end FloerAnalysis.HS
